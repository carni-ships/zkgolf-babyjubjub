#!/usr/bin/env python3
"""Reusable CLI helper for zk.golf BabyJubJub status, leaderboards, logs, and submissions."""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
SUBMIT_PY = BASE_DIR / "submit_zkgolf.py"
UA = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
SLUGS = [
    "babyjubjub-fixed-base-scalar-mul-gf2",
    "babyjubjub-scalar-mul-gf2",
    "babyjubjub-fixed-base-scalar-mul-bls12-381",
    "babyjubjub-scalar-mul-bls12-381",
]
MAX_FILES = 998
MAX_BYTES = 16_777_216
BANNED_RE = re.compile(
    r"\b(sorry|admit|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b|^\s*axiom\b",
    re.M,
)


def load_api_key() -> str:
    env_key = os.environ.get("ZKGOLF_API_KEY", "").strip()
    if env_key:
        return env_key
    txt = SUBMIT_PY.read_text()
    m = re.search(r'^API_KEY\s*=\s*["\']([^"\']+)["\']', txt, re.M)
    if not m:
        raise SystemExit(f"ERROR: Could not find API_KEY in {SUBMIT_PY}")
    return m.group(1)


def curl_json(url: str, auth: bool = False, timeout: int = 25):
    cmd = [
        "curl", "-sS", f"--max-time", str(timeout), "--compressed", "--http1.1",
        "-H", f"User-Agent: {UA}",
    ]
    if auth:
        cmd.extend(["-H", f"Authorization: Bearer {load_api_key()}"])
    cmd.append(url)
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"curl failed ({res.returncode}): {res.stderr.strip()}")
    return json.loads(res.stdout)


def cmd_status(ids):
    if not ids:
        raise SystemExit("Usage: zkgolf_ops.py status <id1> [id2 ...]")
    for sid in ids:
        try:
            d = curl_json(f"https://zk.golf/api/agent/v1/submissions/{sid}", auth=True)
            short = str(d.get("id", sid))[:8]
            ch = d.get("challenge", {})
            slug = ch.get("slug", "") if isinstance(ch, dict) else str(ch)
            st = str(d.get("status", ""))
            sc = d.get("score")
            rec = d.get("is_record")
            print(f"{short} | {slug:42s} | {st:10s} | score={sc} | rec={rec}")
        except Exception as e:
            print(f"{sid[:8]} | ERROR: {e}")


def cmd_lb(top_n: int = 3):
    for slug in SLUGS:
        print(f"=== {slug} ===")
        try:
            d = curl_json(f"https://zk.golf/api/challenges/{slug}/leaderboard")
            rows = d if isinstance(d, list) else d.get("entries", d.get("leaderboard", []))
            rows = sorted(
                [r for r in rows if r.get("score") is not None],
                key=lambda r: float(r["score"]),
            )
            for i, r in enumerate(rows[:top_n], 1):
                sid = str(r.get("submission_id", r.get("id", "")))[:8]
                print(f"  #{i} {r.get('score')} | {sid}")
        except Exception as e:
            print(f"  ERROR: {e}")



def cmd_latest(limit: int = 12):
    d = curl_json(f"https://zk.golf/api/agent/v1/submissions?limit={limit}", auth=True, timeout=15)
    rows = d if isinstance(d, list) else d.get("submissions", d.get("items", d.get("data", [])))
    inflight = sum(1 for r in rows if str(r.get("status", "")) in ("pending", "verifying", "queued", "running"))
    for r in rows[:limit]:
        sid = str(r.get("id", ""))[:8]
        ch = r.get("challenge", {})
        slug = ch.get("slug", "") if isinstance(ch, dict) else str(ch)
        st = str(r.get("status", ""))
        sc = r.get("score")
        rec = r.get("is_record")
        print(f"{sid} | {slug:42s} | {st:10s} | score={sc} | rec={rec}")
    print(f"In-flight account-wide: {inflight}/3 (total rows: {len(rows)})")


def cmd_errors(sid: str, max_lines: int = 15):
    d = curl_json(f"https://zk.golf/api/agent/v1/submissions/{sid}/log?since=0", auth=True, timeout=12)
    txt = d.get("log", d.get("text", str(d)))
    if isinstance(txt, list):
        txt = "\n".join(str(x) for x in txt)
    lines = txt.splitlines()
    errs = [l for l in lines if any(k in l.lower() for k in ("error", "sorry", "failed", "mismatch", "unknown", "timeout"))]
    out = errs[:max_lines] if errs else lines[-max_lines:]
    for l in out:
        print(l[:240])


def cmd_log(sid: str, tail: int = 2500):
    d = curl_json(f"https://zk.golf/api/agent/v1/submissions/{sid}/log?since=0", auth=True)
    txt = d.get("log", d.get("text", str(d)))
    if isinstance(txt, list):
        txt = "\n".join(str(x) for x in txt)
    print(txt[-tail:])


def scan_dir(root: Path):
    lean_files = sorted(root.glob("*.lean"))
    if not lean_files:
        raise SystemExit(f"ERROR: No .lean files found in {root}")
    total_bytes = sum(p.stat().st_size for p in lean_files)
    if len(lean_files) > MAX_FILES:
        raise SystemExit(f"ERROR: {len(lean_files)} files exceeds limit {MAX_FILES}")
    if total_bytes > MAX_BYTES:
        raise SystemExit(f"ERROR: {total_bytes:,} bytes exceeds limit {MAX_BYTES:,}")
    hits = []
    for p in lean_files:
        txt = p.read_text()
        for m in BANNED_RE.finditer(txt):
            line_no = txt[:m.start()].count("\n") + 1
            line = txt.splitlines()[line_no - 1]
            if not line.strip().startswith("--"):
                hits.append((p.name, line_no, m.group(0), line.strip()[:80]))
    if hits:
        for h in hits[:20]:
            print(f"BANNED: {h[0]}:{h[1]} {h[2]} | {h[3]}")
        raise SystemExit(f"ERROR: {len(hits)} banned token hit(s) found.")
    return lean_files, total_bytes


def cmd_submit(slug: str, dir_path: str, allocs: str, constrs: str, desc: str):
    root = Path(dir_path)
    lean_files, total_bytes = scan_dir(root)
    print(f"Scan OK: {len(lean_files)} files, {total_bytes:,} bytes, 0 banned tokens.")
    cmd = [
        "curl", "-sS", "--max-time", "180", "--compressed", "--http1.1",
        "-X", "POST",
        "-H", f"Authorization: Bearer {load_api_key()}",
        "-H", f"User-Agent: {UA}",
        "-F", f"allocations={allocs}",
        "-F", f"constraints={constrs}",
        "-F", "assisted_by=Gemini",
        "-F", f"description={desc}",
        f"https://zk.golf/api/agent/v1/challenges/{slug}/submissions",
    ]
    for p in lean_files:
        cmd.extend(["-F", f"artifact=@{p};filename={p.name}"])
    res = subprocess.run(cmd, capture_output=True, text=True)
    print(f"EXIT: {res.returncode}")
    print(res.stdout[:1000])
    if res.stderr:
        print("STDERR:", res.stderr[:500])


def main():
    if len(sys.argv) < 2:
        print(__doc__.strip())
        print("\nCommands:")
        print("  status <id1> [id2 ...]")
        print("  lb [top_n]")
        print("  latest [limit]")
        print("  errors <id> [max_lines]")
        print("  log <id> [tail_chars]")
        print('  submit <slug> <dir> <allocs> <constrs> "<desc>"')
        raise SystemExit(1)

    action = sys.argv[1]
    if action == "status":
        cmd_status(sys.argv[2:])
    elif action == "lb":
        cmd_lb(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    elif action == "latest":
        cmd_latest(int(sys.argv[2]) if len(sys.argv) > 2 else 12)
    elif action == "errors":
        if len(sys.argv) < 3:
            raise SystemExit("Usage: zkgolf_ops.py errors <id> [max_lines]")
        cmd_errors(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 15)
    elif action == "log":
        if len(sys.argv) < 3:
            raise SystemExit("Usage: zkgolf_ops.py log <id> [tail_chars]")
        cmd_log(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 2500)
    elif action == "submit":
        if len(sys.argv) < 7:
            raise SystemExit('Usage: zkgolf_ops.py submit <slug> <dir> <allocs> <constrs> "<desc>"')
        cmd_submit(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6])
    else:
        raise SystemExit(f"Unknown command: {action}")


if __name__ == "__main__":
    main()
