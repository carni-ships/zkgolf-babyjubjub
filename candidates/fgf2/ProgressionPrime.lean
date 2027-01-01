import Challenge.Specs.BabyJubJub

/-!
Lucas primality certificates for the BabyJubJub subgroup order and the large
prime divisors occurring recursively in its predecessor. The certificates use
the same Lucas criterion as the base field proof in Challenge.Specs.BabyJubJub.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Progression

open Specs.BabyJubJub

private theorem p10206821 : Nat.Prime 10206821 := by
  apply lucas_primality 10206821 (2 : ZMod 10206821)
  · reduce_mod_char
  intro r hr hd
  have hfac : 10206821 - 1 = 2 ^ 2 * 5 * 13 * 37 * 1061 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p81654569 : Nat.Prime 81654569 := by
  apply lucas_primality 81654569 (3 : ZMod 81654569)
  · reduce_mod_char
  intro r hr hd
  have hfac : 81654569 - 1 = 2 ^ 3 * 10206821 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p10206821
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p25485742523 : Nat.Prime 25485742523 := by
  apply lucas_primality 25485742523 (2 : ZMod 25485742523)
  · reduce_mod_char
  intro r hr hd
  have hfac : 25485742523 - 1 = 2 * 43189 * 295049 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p202795150404015601 : Nat.Prime 202795150404015601 := by
  apply lucas_primality 202795150404015601 (7 : ZMod 202795150404015601)
  · reduce_mod_char
  intro r hr hd
  have hfac : 202795150404015601 - 1 = 2 ^ 4 * 3 * 5 ^ 2 * 19 * 349 * 25485742523 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p25485742523
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p431548080059745198929 : Nat.Prime 431548080059745198929 := by
  apply lucas_primality 431548080059745198929 (3 : ZMod 431548080059745198929)
  · reduce_mod_char
  intro r hr hd
  have hfac : 431548080059745198929 - 1 = 2 ^ 4 * 7 * 19 * 202795150404015601 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p202795150404015601
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p27892051421815855583579 : Nat.Prime 27892051421815855583579 := by
  apply lucas_primality 27892051421815855583579 (2 : ZMod 27892051421815855583579)
  · reduce_mod_char
  intro r hr hd
  have hfac : 27892051421815855583579 - 1 = 2 * 23 * 521 * 27743 * 513749 * 81654569 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p81654569
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p32151195060611136810608359 : Nat.Prime 32151195060611136810608359 := by
  apply lucas_primality 32151195060611136810608359 (3 : ZMod 32151195060611136810608359)
  · reduce_mod_char
  intro r hr hd
  have hfac : 32151195060611136810608359 - 1 = 2 * 3 ^ 2 * 4139 * 431548080059745198929 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p431548080059745198929
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p1863691091902891838383581623 : Nat.Prime 1863691091902891838383581623 := by
  apply lucas_primality 1863691091902891838383581623 (5 : ZMod 1863691091902891838383581623)
  · reduce_mod_char
  intro r hr hd
  have hfac : 1863691091902891838383581623 - 1 = 2 * 33409 * 27892051421815855583579 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p27892051421815855583579
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

private theorem p178259130663561045147472537592047227885001 : Nat.Prime 178259130663561045147472537592047227885001 := by
  apply lucas_primality 178259130663561045147472537592047227885001 (14 : ZMod 178259130663561045147472537592047227885001)
  · reduce_mod_char
  intro r hr hd
  have hfac : 178259130663561045147472537592047227885001 - 1 = 2 ^ 3 * 3 ^ 2 * 5 ^ 4 * 6323 * 336157 * 1863691091902891838383581623 := by norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p1863691091902891838383581623
        | norm_num)).mp hd
    subst r
    reduce_mod_char
    decide

theorem order_prime : Nat.Prime order := by
  apply lucas_primality order (31 : ZMod order)
  · unfold order; reduce_mod_char
  intro r hr hd
  have hfac : order - 1 =
      2 ^ 4 * 3 * 5 * 11 ^ 2 * 17 * 967 * 32151195060611136810608359 * 178259130663561045147472537592047227885001 := by
    unfold order; norm_num
  rw [hfac] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
  all_goals
    first | replace hd := hr.dvd_of_dvd_pow hd | skip
    have := (Nat.prime_dvd_prime_iff_eq hr (by
      first
        | exact p32151195060611136810608359
        | exact p178259130663561045147472537592047227885001
        | norm_num)).mp hd
    subst r
    unfold order
    reduce_mod_char
    decide

end Solution.BabyJubJubScalarMulFixedBaseGF2.Progression
