module

/- Source paper attribution (adapted work):
Title: On some results on Practical Numbers
Authors: Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
Source: arXiv:2212.03673 (staged source dated 2022-12-07), https://arxiv.org/abs/2212.03673
Copyright: Copyright (c) 2022 Sai Teja Somu, Ting Hon Stanford Li, Andrzej Kukla
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart

public import Papers.arxiv_2212_03673.Basic

/-!
# Sums of a Square and a Practical Number (`arXiv:2212.03673`, Section 3)

Formalization of Section 3 of Sai Teja Somu, Ting Hon Stanford Li, and Andrzej Kukla,
*On some results on Practical Numbers* (`main.tex`,
`arXiv:2212.03673`), characterizing residue classes modulo `8` in which every natural number is
a sum of a square and a practical number.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2212_03673`:

- `Papers.arxiv_2212_03673.isPractical_two_pow_mul`: practicality of `2 ^ k * m` for `1 ≤ k`
  and `1 ≤ m ≤ 2 ^ (k + 1)`.
- `Papers.arxiv_2212_03673.exists_sq_modEq_two_pow_add_two`: lifting solutions
  `1 ≤ x ≤ 2 ^ k - 1` to `x ^ 2 ≡ m [MOD 2 ^ (k + 2)]` when `m ≡ 1 [MOD 8]` and `1 ≤ k`.
- `Papers.arxiv_2212_03673.exists_sq_add_isPractical_eight_mul_add_one`: every natural number
  `8 * k + 1` is a sum of a square and a practical number.
- `Papers.arxiv_2212_03673.infinite_not_exists_sq_add_isPractical`: for every `j < 8` with
  `j ≠ 1`, infinitely many natural numbers `8 * k + j` are not a sum of a square and a practical
  number.
- `Papers.arxiv_2212_03673.square_plus_practical_mod_eight`: combined classification across all
  residue classes modulo `8`.

## Source correspondence

- `main.tex`, Section 3 (`main.tex` lines 148–204):
  - Lemma 3.1 (`main.tex` lines 150–152): `Papers.arxiv_2212_03673.isPractical_two_pow_mul`.
  - Lemma 3.2 (`main.tex` lines 156–158):
    `Papers.arxiv_2212_03673.exists_sq_modEq_two_pow_add_two`.
  - Theorem 3.3 (`main.tex` lines 172–174):
    `Papers.arxiv_2212_03673.exists_sq_add_isPractical_eight_mul_add_one`,
    `Papers.arxiv_2212_03673.infinite_not_exists_sq_add_isPractical`,
    `Papers.arxiv_2212_03673.square_plus_practical_mod_eight`.

## Formalization Notes

- In the proof of Theorem 3.3 (`main.tex` lines 187, 190, 199), the progressions `24 * n + 2`
  (with `24 * n + 1` non-square), `24 * n + 11`, and `24 * n + 14` omit the practical number
  `p = 2` (for instance `146 = 24 * 6 + 2 = 12 ^ 2 + 2`, `11 = 24 * 0 + 11 = 3 ^ 2 + 2`, and
  `38 = 24 * 1 + 14 = 6 ^ 2 + 2`). The theorem statement holds as written; adding the
  congruence `m ≡ 4 [MOD 5]` (taking `120 * t + 74`, `120 * t + 59`, and `120 * t + 14` for
  `j = 2, 3, 6`, respectively) rules out both `p = 1` and `p = 2` modulo `5`.
-/

public section

namespace Papers.arxiv_2212_03673

open Nat
open scoped ArithmeticFunction.sigma

/-! ### Practicality of `2 ^ k * m` and Hensel Lifting Modulo Powers of Two -/

/-- For `k ≥ 1` and `1 ≤ m ≤ 2 ^ (k + 1)`, the product `2 ^ k * m` is practical. -/
theorem isPractical_two_pow_mul {k m : ℕ} (hk : 1 ≤ k) (hm0 : 1 ≤ m) (hm : m ≤ 2 ^ (k + 1)) :
    (2 ^ k * m).IsPractical := by
  have hσ : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]
    have h := geom_sum_mul_add (1 : ℕ) (k + 1)
    norm_num at h
    omega
  have hpow : 4 ≤ 2 ^ (k + 1) :=
    calc 4 = 2 ^ (1 + 1) := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hk 1)
  have hm_le : m ≤ 1 + σ 1 (2 ^ k) := by omega
  exact (PaperLib.Nat.IsPractical.two_pow k).mul_of_le_one_add_sigma hm0 hm_le

/-- If `m ≡ 1 [MOD 8]` and `1 ≤ k`, there exists `1 ≤ x ≤ 2 ^ k - 1` satisfying
`x ^ 2 ≡ m [MOD 2 ^ (k + 2)]`. -/
theorem exists_sq_modEq_two_pow_add_two {m k : ℕ} (hm : m ≡ 1 [MOD 8]) (hk : 1 ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2 ^ k - 1 ∧ x ^ 2 ≡ m [MOD 2 ^ (k + 2)] := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, le_rfl, by decide, ?_⟩
    simpa using hm.symm
  | succ s hs ih =>
    rcases ih with ⟨x, hx1, hx_le, hx_mod⟩
    have hpow_le : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hmod : x ^ 2 ≡ m [MOD 2 ^ (s + 3)]
    · exact ⟨x, hx1, by omega, hmod⟩
    · refine ⟨2 ^ (s + 1) - x, ?_, ?_, ?_⟩
      · have h2s : 2 ≤ 2 ^ s := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
        rw [pow_succ']
        omega
      · omega
      · have hx_lt : x ≤ 2 ^ (s + 1) := by omega
        have h8_dvd : 8 ∣ 2 ^ (s + 2) := by
          rw [show (8 : ℕ) = 2 ^ 3 by decide]
          exact Nat.pow_dvd_pow 2 (by omega)
        have hx_mod8 : x ^ 2 ≡ 1 [MOD 8] := (hx_mod.of_dvd h8_dvd).trans hm
        have hx_mod2 : x ^ 2 ≡ 1 [MOD 2] := hx_mod8.of_dvd (by decide)
        have hx_odd : x % 2 = 1 := by
          have hsq : x ^ 2 % 2 = 1 := by simpa [Nat.ModEq] using hx_mod2
          rw [sq, Nat.mul_mod] at hsq
          rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1_mod
          · simp [hx0] at hsq
          · exact hx1_mod
        have h_dvd_x : (2 : ℤ) ∣ 1 - (x : ℤ) := by
          refine ⟨-((x / 2 : ℕ) : ℤ), ?_⟩
          have hdiv : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
          omega
        have h_dvd_mod : ((2 ^ (s + 2) : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - (m : ℤ) := by
          simpa [neg_sub] using dvd_neg.mpr hx_mod.dvd
        rcases h_dvd_mod with ⟨q, hq⟩
        have hpow_succ : ((2 ^ (s + 3) : ℕ) : ℤ) = ((2 ^ (s + 2) : ℕ) : ℤ) * 2 := by
          push_cast [pow_succ]; ring
        have hq_odd : q % 2 = 1 := by
          by_contra hq0
          have hq2 : (2 : ℤ) ∣ q := by omega
          rcases hq2 with ⟨r, rfl⟩
          apply hmod
          rw [Nat.modEq_iff_dvd]
          refine ⟨-r, ?_⟩
          calc (m : ℤ) - ((x ^ 2 : ℕ) : ℤ)
              = -((x : ℤ) ^ 2 - (m : ℤ)) := by push_cast; ring
            _ = -(((2 ^ (s + 2) : ℕ) : ℤ) * (2 * r)) := by rw [hq]
            _ = ((2 ^ (s + 2) : ℕ) : ℤ) * 2 * -r := by ring
            _ = ((2 ^ (s + 3) : ℕ) : ℤ) * -r := by rw [hpow_succ]
        have h_dvd_q : (2 : ℤ) ∣ q - (x : ℤ) := by
          have h1 : (2 : ℤ) ∣ q - 1 := by omega
          simpa using dvd_add h1 h_dvd_x
        rcases h_dvd_q with ⟨u, hu⟩
        have h2s_exp : ((2 ^ (2 * s + 2) : ℕ) : ℤ) =
            ((2 ^ (s + 3) : ℕ) : ℤ) * ((2 ^ (s - 1) : ℕ) : ℤ) := by
          norm_cast
          rw [← pow_add]
          congr 1
          omega
        have hpow_sq : ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 = ((2 ^ (2 * s + 2) : ℕ) : ℤ) := by
          norm_cast
          rw [← pow_mul]
          congr 1
          omega
        have hpow_two_mul : 2 * ((2 ^ (s + 1) : ℕ) : ℤ) = ((2 ^ (s + 2) : ℕ) : ℤ) := by
          push_cast [pow_succ']; ring
        rw [Nat.modEq_iff_dvd]
        refine ⟨-((2 ^ (s - 1) : ℕ) : ℤ) - u, ?_⟩
        push_cast [Nat.cast_sub hx_lt]
        calc (m : ℤ) - ((2 ^ (s + 1) : ℕ) - (x : ℤ)) ^ 2
            = -((x : ℤ) ^ 2 - (m : ℤ)) - ((2 ^ (s + 1) : ℕ) : ℤ) ^ 2 +
                2 * ((2 ^ (s + 1) : ℕ) : ℤ) * (x : ℤ) := by ring
          _ = -(((2 ^ (s + 2) : ℕ) : ℤ) * q) - ((2 ^ (2 * s + 2) : ℕ) : ℤ) +
                ((2 ^ (s + 2) : ℕ) : ℤ) * (x : ℤ) := by rw [hq, hpow_sq, hpow_two_mul]
          _ = -((2 ^ (s + 3) : ℕ) : ℤ) * ((2 ^ (s - 1) : ℕ) : ℤ) -
                ((2 ^ (s + 2) : ℕ) : ℤ) * (q - (x : ℤ)) := by rw [h2s_exp]; ring
          _ = ((2 ^ (s + 3) : ℕ) : ℤ) * (-((2 ^ (s - 1) : ℕ) : ℤ) - u) := by
                rw [hu, hpow_succ]; ring

/-! ### Numbers of the Form `8 * k + 1` -/

/-- Every natural number of the form `8 * k + 1` can be expressed as `x ^ 2 + p` for some `x : ℕ`
and practical number `p : ℕ`. -/
theorem exists_sq_add_isPractical_eight_mul_add_one (k : ℕ) :
    ∃ x p : ℕ, p.IsPractical ∧ 8 * k + 1 = x ^ 2 + p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, 1, PaperLib.Nat.isPractical_one, by norm_num⟩
  · set n : ℕ := 8 * k + 1
    set l : ℕ := Nat.log 2 n
    set m : ℕ := l / 2
    have hn_ge : 4 ≤ n := by omega
    have hl_ge : 2 ≤ l := Nat.le_log_of_pow_le (by decide) hn_ge
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m ≤ l := Nat.mul_div_le l 2
    have hl_le : l + 1 ≤ 2 * m + 2 := by omega
    have hpow_le_n : 2 ^ (2 * m) ≤ n :=
      (Nat.pow_le_pow_right (by decide) h2m_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hn_lt_pow : n < 2 ^ (2 * m + 2) :=
      (Nat.lt_pow_succ_log_self (by decide) n).trans_le (Nat.pow_le_pow_right (by decide) hl_le)
    have hn_mod8 : n ≡ 1 [MOD 8] := by simp [n, Nat.ModEq]
    rcases exists_sq_modEq_two_pow_add_two hn_mod8 hm1 with ⟨x, _, hx_le, hx_mod⟩
    have hx_lt_pow : x < 2 ^ m := by
      have hpow_pos : 0 < 2 ^ m := by positivity
      omega
    have hx2_lt : x ^ 2 < n := by
      have hsq : x ^ 2 < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left hx_lt_pow (by decide)
      have h2m : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by
        rw [← pow_mul, mul_comm m 2]
      omega
    set p : ℕ := n - x ^ 2
    have hp_pos : 0 < p := by omega
    have hp_dvd : 2 ^ (m + 2) ∣ p := (Nat.modEq_iff_dvd' hx2_lt.le).mp hx_mod
    rcases hp_dvd with ⟨s, hs⟩
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp at hs; omega
      · exact hs_pos
    have hs_lt : s < 2 ^ m := by
      have hmul : 2 ^ (m + 2) * s < 2 ^ (m + 2) * 2 ^ m := by
        rw [← hs, ← pow_add, show m + 2 + m = 2 * m + 2 by omega]
        exact lt_of_le_of_lt (Nat.sub_le n (x ^ 2)) hn_lt_pow
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hs_le : s ≤ 2 ^ (m + 2 + 1) :=
      hs_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp_prac : p.IsPractical := by
      rw [hs]
      exact isPractical_two_pow_mul (by omega) hs1 hs_le
    exact ⟨x, p, hp_prac, by omega⟩

/-! ### Modular Obstructions for `8 * k + j` (`j ≠ 1`) -/

private lemma add_mul_modEq {m₀ D t M r : ℕ} (hMD : M ∣ D) (hm₀ : m₀ ≡ r [MOD M]) :
    m₀ + D * t ≡ r [MOD M] := by
  have hD : D * t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hMD t)
  simpa using hm₀.add hD

private lemma not_dvd_of_add_mul_modEq {m₀ D t x p d r : ℕ}
    (h : m₀ + D * t = x ^ 2 + p) (hdD : d ∣ D) (hm₀ : m₀ ≡ r [MOD d])
    (hnsq : ∀ z : ZMod d, z ^ 2 ≠ (r : ZMod d)) : ¬ d ∣ p := by
  intro hd
  apply hnsq (x : ZMod d)
  have hm_eq : ((m₀ + D * t : ℕ) : ZMod d) = (r : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff (m₀ + D * t) r d).mpr (add_mul_modEq hdD hm₀)
  have hp_eq : (p : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff p d).mpr hd
  have hcast : ((m₀ + D * t : ℕ) : ZMod d) = (x : ZMod d) ^ 2 + (p : ZMod d) := by
    simpa using congrArg ((↑) : ℕ → ZMod d) h
  rw [hm_eq, hp_eq, add_zero] at hcast
  exact hcast.symm

private lemma false_of_add_mul_modEq_of_forall_sq_add_ne {m₀ D t x p M r : ℕ}
    (h : m₀ + D * t = x ^ 2 + p) (hMD : M ∣ D) (hm₀ : m₀ ≡ r [MOD M])
    (hnsq : ∀ z : ZMod M, z ^ 2 + (p : ZMod M) ≠ (r : ZMod M)) : False := by
  apply hnsq (x : ZMod M)
  have hm_eq : ((m₀ + D * t : ℕ) : ZMod M) = (r : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff (m₀ + D * t) r M).mpr (add_mul_modEq hMD hm₀)
  have hcast : ((m₀ + D * t : ℕ) : ZMod M) = (x : ZMod M) ^ 2 + (p : ZMod M) := by
    simpa using congrArg ((↑) : ℕ → ZMod M) h
  rw [hm_eq] at hcast
  exact hcast.symm

private lemma pow_dvd_prod {s : Finset ℕ} {e : ℕ → ℕ} {q : ℕ} (hq : q ∈ s) :
    q ^ e q ∣ ∏ p ∈ s, p ^ e p := by
  convert Finset.dvd_prod_of_mem (fun p ↦ p ^ e p) hq

private lemma infinite_not_exists_sq_add_isPractical_of_prog {j m₀ D : ℕ}
    (hD : 0 < D) (h8D : 8 ∣ D) (hm₀ : m₀ % 8 = j)
    (hno : ∀ t : ℕ, ¬ ∃ x p : ℕ, p.IsPractical ∧ m₀ + D * t = x ^ 2 + p) :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + j = x ^ 2 + p}.Infinite := by
  rcases h8D with ⟨q, hDq⟩
  have hq : 0 < q := by nlinarith
  let f : ℕ → ℕ := fun t ↦ m₀ / 8 + q * t
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    dsimp [f] at ht
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  refine Set.infinite_of_injective_forall_mem hf_inj fun t ↦ ?_
  have hmod : 8 * f t + j = m₀ + D * t := by
    dsimp [f]
    have hdiv : 8 * (m₀ / 8) + m₀ % 8 = m₀ := Nat.div_add_mod m₀ 8
    rw [hm₀] at hdiv
    rw [hDq]
    linarith
  rw [Set.mem_ofPred_eq, hmod]
  exact hno t

private lemma infinite_not_exists_sq_add_isPractical_mod_120 {j m₀ : ℕ}
    (hm8 : m₀ % 8 = j)
    (hm4 : ∀ z : ZMod 4, z ^ 2 ≠ (m₀ : ZMod 4))
    (hm3 : m₀ % 3 = 2)
    (hm5 : m₀ % 5 = 4) :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + j = x ^ 2 + p}.Infinite := by
  refine infinite_not_exists_sq_add_isPractical_of_prog (D := 120)
    (by decide) (by decide) hm8 ?_
  rintro t ⟨x, p, hp, h⟩
  have h4 : ¬ 2 ^ 2 ∣ p :=
    not_dvd_of_add_mul_modEq h (by decide) Nat.ModEq.rfl (by simpa using hm4)
  have hm3_mod : m₀ ≡ 2 [MOD 3] := hm3
  have hm5_mod : m₀ ≡ 4 [MOD 5] := hm5
  have h3 : ¬ 3 ∣ p := not_dvd_of_add_mul_modEq h (by decide) hm3_mod (by decide)
  have hodd_cases : ∀ q ∈ Finset.Ioc 2 4, q.Prime → q = 3 := by decide
  have hodd : ∀ q : ℕ, q.Prime → 2 < q → q ≤ 2 ^ 2 → ¬ q ∣ p := fun q hq h2q hq4 ↦ by
    obtain rfl := hodd_cases q (Finset.mem_Ioc.mpr ⟨h2q, hq4⟩) hq
    exact h3
  rcases exists_eq_two_pow_of_not_two_pow_dvd hp (by decide : 1 ≤ 2) h4 hodd with
    ⟨i, hi, rfl⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h (by decide) hm5_mod (by decide)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h (by decide) hm5_mod (by decide)

private lemma infinite_not_exists_sq_add_isPractical_of_odd_primes_16 {j e2 r2 M4 : ℕ}
    (he2 : 4 ≤ e2) (hr8 : r2 % 8 = j) (hM4 : M4 ∣ 2 ^ e2)
    (h16 : ∀ z : ZMod 16, z ^ 2 ≠ (r2 : ZMod 16))
    (hp1 : ∀ z : ZMod 16, z ^ 2 + (1 : ZMod 16) ≠ (r2 : ZMod 16))
    (hp2 : ∀ z : ZMod 16, z ^ 2 + (2 : ZMod 16) ≠ (r2 : ZMod 16))
    (hp4 : ∀ z : ZMod M4, z ^ 2 + (4 : ZMod M4) ≠ (r2 : ZMod M4)) :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + j = x ^ 2 + p}.Infinite := by
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hs : ∀ q ∈ s, q.Prime := by decide
  let e : ℕ → ℕ := fun q ↦ if q = 2 then e2 else 1
  let r : ℕ → ℕ := fun q ↦
    if q = 2 then r2
    else if q = 7 then 6
    else if q = 11 then 10
    else 2
  rcases exists_modEq_finset_prime_pow s hs e r with ⟨m₀, hm₀⟩
  let D : ℕ := ∏ q ∈ s, q ^ e q
  have hD_pos : 0 < D := Finset.prod_pos fun q hq ↦ pow_pos (hs q hq).pos _
  have h2_mem : (2 : ℕ) ∈ s := by decide
  have h2_dvd_D : 2 ^ e2 ∣ D := by
    simpa [D, e] using pow_dvd_prod (s := s) (e := e) h2_mem
  have h8_dvd_D : 8 ∣ D := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3 ≤ e2)) h2_dvd_D
  have hm₀_2 : m₀ ≡ r2 [MOD 2 ^ e2] := by
    simpa [e, r] using hm₀ 2 h2_mem
  have hm₀_8 : m₀ % 8 = j := by
    have hm8 : m₀ ≡ r2 [MOD 8] := hm₀_2.of_dvd (Nat.pow_dvd_pow 2 (by omega : 3 ≤ e2))
    rw [Nat.ModEq] at hm8
    omega
  refine infinite_not_exists_sq_add_isPractical_of_prog hD_pos h8_dvd_D hm₀_8 ?_
  rintro t ⟨x, p, hp, h⟩
  have h16_dvd_2e2 : 16 ∣ 2 ^ e2 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide]
    exact Nat.pow_dvd_pow 2 he2
  have h16_dvd_D : 16 ∣ D := dvd_trans h16_dvd_2e2 h2_dvd_D
  have hm₀_16 : m₀ ≡ r2 [MOD 16] := hm₀_2.of_dvd h16_dvd_2e2
  have h16_ndvd : ¬ 2 ^ 4 ∣ p :=
    not_dvd_of_add_mul_modEq h h16_dvd_D hm₀_16 (by simpa using h16)
  have hodd_cases :
      ∀ q ∈ Finset.Ioc 2 16, q.Prime → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by decide
  have hodd : ∀ q : ℕ, q.Prime → 2 < q → q ≤ 2 ^ 4 → ¬ q ∣ p := fun q hq h2q hq16 ↦ by
    have hq_mem_s : q ∈ s := by
      rcases hodd_cases q (Finset.mem_Ioc.mpr ⟨h2q, hq16⟩) hq with
        rfl | rfl | rfl | rfl | rfl <;> decide
    have hq_ne2 : q ≠ 2 := by omega
    have heq : e q = 1 := by simp [e, hq_ne2]
    have hq_dvd_D : q ∣ D := by
      simpa [D, heq] using pow_dvd_prod (s := s) (e := e) hq_mem_s
    have hm₀_q : m₀ ≡ r q [MOD q] := by
      simpa [heq] using hm₀ q hq_mem_s
    rcases hodd_cases q (Finset.mem_Ioc.mpr ⟨h2q, hq16⟩) hq with
      rfl | rfl | rfl | rfl | rfl <;>
      exact not_dvd_of_add_mul_modEq h hq_dvd_D hm₀_q (by norm_num [r]; decide)
  rcases exists_eq_two_pow_of_not_two_pow_dvd hp (by decide : 1 ≤ 4) h16_ndvd hodd with
    ⟨i, hi, rfl⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h h16_dvd_D hm₀_16 (by simpa using hp1)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h h16_dvd_D hm₀_16 (by simpa using hp2)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h (dvd_trans hM4 h2_dvd_D)
      (hm₀_2.of_dvd hM4) (by simpa using hp4)
  · have h7_dvd_D : 7 ∣ D := by
      simpa [D, e] using pow_dvd_prod (s := s) (e := e) (by decide : (7 : ℕ) ∈ s)
    have hm₀_7 : m₀ ≡ 6 [MOD 7] := by
      simpa [e, r] using hm₀ 7 (by decide : (7 : ℕ) ∈ s)
    exact false_of_add_mul_modEq_of_forall_sq_add_ne h h7_dvd_D hm₀_7 (by decide)

private lemma infinite_not_exists_sq_add_isPractical_five :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + 5 = x ^ 2 + p}.Infinite := by
  let s : Finset ℕ := {2, 3, 5, 7}
  have hs : ∀ q ∈ s, q.Prime := by decide
  let e : ℕ → ℕ := fun q ↦ if q = 2 then 3 else 1
  let r : ℕ → ℕ := fun q ↦ if q = 2 then 5 else if q = 7 then 6 else 2
  rcases exists_modEq_finset_prime_pow s hs e r with ⟨m₀, hm₀⟩
  let D : ℕ := ∏ q ∈ s, q ^ e q
  have hD_pos : 0 < D := Finset.prod_pos fun q hq ↦ pow_pos (hs q hq).pos _
  have h8_dvd_D : 8 ∣ D := by
    simpa [D, e] using pow_dvd_prod (s := s) (e := e) (by decide : (2 : ℕ) ∈ s)
  have hm₀_8 : m₀ ≡ 5 [MOD 8] := by
    simpa [e, r] using hm₀ 2 (by decide : (2 : ℕ) ∈ s)
  have hm₀_mod8 : m₀ % 8 = 5 := by simpa [Nat.ModEq] using hm₀_8
  refine infinite_not_exists_sq_add_isPractical_of_prog hD_pos h8_dvd_D hm₀_mod8 ?_
  rintro t ⟨x, p, hp, h⟩
  have h8_ndvd : ¬ 2 ^ 3 ∣ p :=
    not_dvd_of_add_mul_modEq h h8_dvd_D hm₀_8 (by decide)
  have h3_dvd_D : 3 ∣ D := by
    simpa [D, e] using pow_dvd_prod (s := s) (e := e) (by decide : (3 : ℕ) ∈ s)
  have h5_dvd_D : 5 ∣ D := by
    simpa [D, e] using pow_dvd_prod (s := s) (e := e) (by decide : (5 : ℕ) ∈ s)
  have h7_dvd_D : 7 ∣ D := by
    simpa [D, e] using pow_dvd_prod (s := s) (e := e) (by decide : (7 : ℕ) ∈ s)
  have hm₀_3 : m₀ ≡ 2 [MOD 3] := by
    simpa [e, r] using hm₀ 3 (by decide : (3 : ℕ) ∈ s)
  have hm₀_5 : m₀ ≡ 2 [MOD 5] := by
    simpa [e, r] using hm₀ 5 (by decide : (5 : ℕ) ∈ s)
  have hm₀_7 : m₀ ≡ 6 [MOD 7] := by
    simpa [e, r] using hm₀ 7 (by decide : (7 : ℕ) ∈ s)
  have hodd_cases : ∀ q ∈ Finset.Ioc 2 8, q.Prime → q = 3 ∨ q = 5 ∨ q = 7 := by decide
  have hodd : ∀ q : ℕ, q.Prime → 2 < q → q ≤ 2 ^ 3 → ¬ q ∣ p := fun q hq h2q hq8 ↦ by
    rcases hodd_cases q (Finset.mem_Ioc.mpr ⟨h2q, hq8⟩) hq with rfl | rfl | rfl
    · exact not_dvd_of_add_mul_modEq h h3_dvd_D hm₀_3 (by decide)
    · exact not_dvd_of_add_mul_modEq h h5_dvd_D hm₀_5 (by decide)
    · exact not_dvd_of_add_mul_modEq h h7_dvd_D hm₀_7 (by decide)
  rcases exists_eq_two_pow_of_not_two_pow_dvd hp (by decide : 1 ≤ 3) h8_ndvd hodd with
    ⟨i, hi, rfl⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h h7_dvd_D hm₀_7 (by decide)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h h8_dvd_D hm₀_8 (by decide)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne h h5_dvd_D hm₀_5 (by decide)

private lemma infinite_not_exists_sq_add_isPractical_seven :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + 7 = x ^ 2 + p}.Infinite := by
  refine infinite_not_exists_sq_add_isPractical_of_prog (m₀ := 23) (D := 24)
    (by decide) (by decide) (by decide) ?_
  rintro t ⟨x, p, hp, h⟩
  have h4 : ¬ 2 ^ 2 ∣ p :=
    not_dvd_of_add_mul_modEq (r := 3) h (by decide) (by decide) (by decide)
  have h3 : ¬ 3 ∣ p :=
    not_dvd_of_add_mul_modEq (r := 2) h (by decide) (by decide) (by decide)
  have hodd_cases : ∀ q ∈ Finset.Ioc 2 4, q.Prime → q = 3 := by decide
  have hodd : ∀ q : ℕ, q.Prime → 2 < q → q ≤ 2 ^ 2 → ¬ q ∣ p := fun q hq h2q hq4 ↦ by
    obtain rfl := hodd_cases q (Finset.mem_Ioc.mpr ⟨h2q, hq4⟩) hq
    exact h3
  rcases exists_eq_two_pow_of_not_two_pow_dvd hp (by decide : 1 ≤ 2) h4 hodd with
    ⟨i, hi, rfl⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne (M := 8) (r := 7) h
      (by decide) (by decide) (by decide)
  · exact false_of_add_mul_modEq_of_forall_sq_add_ne (M := 8) (r := 7) h
      (by decide) (by decide) (by decide)

/-- For every `j < 8` with `j ≠ 1`, there exist infinitely many natural numbers `k` such that
`8 * k + j` cannot be written as `x ^ 2 + p` with `p` practical. -/
theorem infinite_not_exists_sq_add_isPractical {j : ℕ} (hj : j < 8) (hj1 : j ≠ 1) :
    {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + j = x ^ 2 + p}.Infinite := by
  rcases (by omega : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact infinite_not_exists_sq_add_isPractical_of_odd_primes_16 (e2 := 5) (r2 := 24) (M4 := 32)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact infinite_not_exists_sq_add_isPractical_mod_120 (m₀ := 74)
      (by decide) (by decide) (by decide) (by decide)
  · exact infinite_not_exists_sq_add_isPractical_mod_120 (m₀ := 59)
      (by decide) (by decide) (by decide) (by decide)
  · exact infinite_not_exists_sq_add_isPractical_of_odd_primes_16 (e2 := 4) (r2 := 12) (M4 := 16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact infinite_not_exists_sq_add_isPractical_five
  · exact infinite_not_exists_sq_add_isPractical_mod_120 (m₀ := 14)
      (by decide) (by decide) (by decide) (by decide)
  · exact infinite_not_exists_sq_add_isPractical_seven

/-- Every natural number of the form `8 * k + 1` is a sum of a square and a practical number,
whereas for each `j ∈ {0, 2, 3, 4, 5, 6, 7}`, infinitely many natural numbers `8 * k + j` are
not of this form. -/
theorem square_plus_practical_mod_eight :
    (∀ k : ℕ, ∃ x p : ℕ, p.IsPractical ∧ 8 * k + 1 = x ^ 2 + p) ∧
      (∀ j ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        {k : ℕ | ¬ ∃ x p : ℕ, p.IsPractical ∧ 8 * k + j = x ^ 2 + p}.Infinite) := by
  refine ⟨exists_sq_add_isPractical_eight_mul_add_one, fun j hj ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  exact infinite_not_exists_sq_add_isPractical (by omega) (by omega)

end Papers.arxiv_2212_03673
