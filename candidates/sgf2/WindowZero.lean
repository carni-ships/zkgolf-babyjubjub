import Mathlib.Tactic

theorem window_zero (e L d D J α β a b : ℤ)
    (hL : 0 < L) (hD : 0 < D) (hd : 0 < d) (hdiv : L ∣ e)
    (hlo : α*D ≤ J*D-d*e) (hhi : J*D-d*e ≤ β*D)
    (ha : a ≤ J) (hb : J ≤ b)
    (gap1 : (b-α)*D < d*L) (gap2 : (β-a)*D < d*L) : e=0 := by
  have hupper : d*e < d*L := by nlinarith
  have hlower : -d*L < d*e := by nlinarith
  obtain ⟨k, hk⟩ := hdiv
  by_contra h
  have hkne : k ≠ 0 := by intro heq; subst k; simp at hk; exact h hk
  have hkcase : k ≤ -1 ∨ 1 ≤ k := by omega
  rcases hkcase with hkneg | hkpos
  · have : d * (L*k) ≤ -d*L := by nlinarith
    rw [hk] at hlower
    omega
  · have : d*L ≤ d*(L*k) := by nlinarith
    rw [hk] at hupper
    omega
