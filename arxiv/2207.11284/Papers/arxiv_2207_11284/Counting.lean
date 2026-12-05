module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Grosof, Naifeng Zhang, Marijn J. H.
   Heule, "Towards the shortest DRAT proof of the Pigeonhole Principle", arXiv:2207.11284,
   https://arxiv.org/abs/2207.11284. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2207_11284.AMOProof
public import Papers.arxiv_2207_11284.CookProof
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Clause Counts and Asymptotic Comparison

This module formalizes the closed-form clause-count formulas in Section 5 (`sec:counting-clauses`,
`main.tex:764-775`, `809-815`) and the analytical comparison results in Section 6 (`sec:empirical`,
`main.tex:952-961`) of Grosof, Zhang, and Heule, *Towards the shortest DRAT proof of the Pigeonhole
Principle* (`arXiv:2207.11284`).

## Main results

* `Papers.arxiv_2207_11284.eight_mul_amoDRATProof_length`,
  `amoDRATProof_length_even_rat`, `amoDRATProof_length_odd_rat`,
  `amoDRATProof_length_even_real`, `amoDRATProof_length_odd_real`: exact closed-form proof length
  `(5/2) n³ - (35/8) n² + (11/4) n + 2` (even `n > 1`) and
  `(5/2) n³ - (35/8) n² + 3 n + 15/8` (odd `n > 1`) (`main.tex:769-773`).
* `Papers.arxiv_2207_11284.twelve_mul_cookDRATProof_length`,
  `cookDRATProof_length_rat`, `cookDRATProof_length_real`: exact closed-form proof length
  `(1/4) n⁴ + (7/6) n³ + (1/4) n² - (2/3) n` of Cook's proof (`main.tex:812-813`).
* `Papers.arxiv_2207_11284.amoDRATProof_shorter_than_cook`: for all `n > 1`, our proof is
  strictly shorter than Cook's proof (`main.tex:952`).
* `Papers.arxiv_2207_11284.amoDRATProof_length_100`, `cookDRATProof_length_100`,
  `cook_div_amo_100_bounds`: exact `n = 100` clause counts `2,456,527` vs `26,169,100` and ratio
  bounds (`main.tex:958-961`).
* `Papers.arxiv_2207_11284.tendsto_amoDRATProof_length_div_cube`,
  `tendsto_cookDRATProof_length_div_fourth`, `tendsto_cook_div_amo_div_n`: asymptotic limits
  `5/2`, `1/4`, and `1/10` (`main.tex:96`, `184`, `953-957`, `992`).
-/

public section

namespace Papers.arxiv_2207_11284

open Filter

/-! ### Section 5.1: Closed-Form Length of Grosof–Zhang–Heule's Proof (`main.tex:764-775`) -/

/-- Cleared-denominator exact clause count of `amoDRATProof n` for all `n ≥ 2`
(`main.tex:767-774`):
* even `n`: `8 * L(n) + 35 n² = 20 n³ + 22 n + 16`;
* odd `n`: `8 * L(n) + 35 n² = 20 n³ + 24 n + 15`. -/
theorem eight_mul_amoDRATProof_length {n : ℕ} (hn : 2 ≤ n) :
    8 * dratProofLength (amoDRATProof n) + 35 * n ^ 2 =
      if n % 2 = 0 then 20 * n ^ 3 + 22 * n + 16 else 20 * n ^ 3 + 24 * n + 15 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        have h2 : dratProofLength (amoDRATProof 2) = 10 := by
          rw [amoDRATProof_length_succ (m := 1) le_rfl, length_amoIterClauses_one,
            amoDRATProof_length_one]
        simp [h2]
      | succ k =>
        have hm2 : 2 ≤ k + 2 := by omega
        have hstep := amoDRATProof_length_succ (m := k + 2) (by omega)
        have hiter := length_amoIterClauses hm2
        have hprev := ih hm2
        rw [hstep, Nat.mul_add, hiter]
        by_cases heven : (k + 2) % 2 = 0
        · obtain ⟨t, ht⟩ : ∃ t, k + 2 = 2 * t := ⟨(k + 2) / 2, by omega⟩
          have hdiv : 7 * (k + 2) / 2 = 7 * t := by omega
          have hodd : (k + 2 + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_left heven] at hprev
          rw [ite_eq_right hodd, hdiv]
          have ht1 : 1 ≤ t := by omega
          have h1 : 7 * t - 4 + 4 = 7 * t := by omega
          have hsub : 2 * t * (7 * t - 4) + 8 * t = 14 * t ^ 2 := by
            have : 2 * t * (7 * t - 4) + 2 * t * 4 = 2 * t * (7 * t) := by
              rw [← Nat.mul_add, h1]
            linarith
          have hprev' : 8 * dratProofLength (amoDRATProof (2 * t)) + 35 * (2 * t) ^ 2 =
              20 * (2 * t) ^ 3 + 22 * (2 * t) + 16 := by
            have : k + 1 + 1 = 2 * t := by omega
            rwa [this] at hprev
          rw [ht]
          linarith
        · obtain ⟨t, ht⟩ : ∃ t, k + 2 = 2 * t + 1 := ⟨(k + 2) / 2, by omega⟩
          have hdiv : 7 * (k + 2) / 2 = 7 * t + 3 := by omega
          have hev_next : (k + 2 + 1) % 2 = 0 := by omega
          rw [ite_eq_right heven] at hprev
          rw [ite_eq_left hev_next, hdiv]
          have ht1 : 1 ≤ t := by omega
          have h1 : 7 * t + 3 - 4 + 1 = 7 * t := by omega
          have hsub : (2 * t + 1) * (7 * t + 3 - 4) + (2 * t + 1) = (2 * t + 1) * (7 * t) := by
            have : (2 * t + 1) * (7 * t + 3 - 4) + (2 * t + 1) * 1 = (2 * t + 1) * (7 * t) := by
              rw [← Nat.mul_add, h1]
            linarith
          have hprev' : 8 * dratProofLength (amoDRATProof (2 * t + 1)) + 35 * (2 * t + 1) ^ 2 =
              20 * (2 * t + 1) ^ 3 + 24 * (2 * t + 1) + 15 := by
            have : k + 1 + 1 = 2 * t + 1 := by omega
            rwa [this] at hprev
          rw [ht]
          linarith

/-- **Exact clause count of Grosof–Zhang–Heule's proof for even `n > 1`** in `ℚ`
(`main.tex:769-770`): `(5/2) n³ - (35/8) n² + (11/4) n + 2`. -/
theorem amoDRATProof_length_even_rat {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (dratProofLength (amoDRATProof n) : ℚ) =
      5 / 2 * (n : ℚ) ^ 3 - 35 / 8 * (n : ℚ) ^ 2 + 11 / 4 * (n : ℚ) + 2 := by
  have h := eight_mul_amoDRATProof_length hn
  rw [ite_eq_left heven] at h
  have hq : (8 * dratProofLength (amoDRATProof n) + 35 * n ^ 2 : ℚ) =
      (20 * n ^ 3 + 22 * n + 16 : ℚ) := by exact_mod_cast h
  linarith

/-- **Exact clause count of Grosof–Zhang–Heule's proof for odd `n > 1`** in `ℚ`
(`main.tex:771-773`): `(5/2) n³ - (35/8) n² + 3 n + 15/8`. -/
theorem amoDRATProof_length_odd_rat {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (dratProofLength (amoDRATProof n) : ℚ) =
      5 / 2 * (n : ℚ) ^ 3 - 35 / 8 * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 15 / 8 := by
  have h := eight_mul_amoDRATProof_length hn
  rw [ite_eq_right (by omega)] at h
  have hq : (8 * dratProofLength (amoDRATProof n) + 35 * n ^ 2 : ℚ) =
      (20 * n ^ 3 + 24 * n + 15 : ℚ) := by exact_mod_cast h
  linarith

/-- Exact clause count of Grosof–Zhang–Heule's proof for even `n > 1` in `ℝ`. -/
theorem amoDRATProof_length_even_real {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (dratProofLength (amoDRATProof n) : ℝ) =
      5 / 2 * (n : ℝ) ^ 3 - 35 / 8 * (n : ℝ) ^ 2 + 11 / 4 * (n : ℝ) + 2 := by
  have h := eight_mul_amoDRATProof_length hn
  rw [ite_eq_left heven] at h
  have hr : (8 * dratProofLength (amoDRATProof n) + 35 * n ^ 2 : ℝ) =
      (20 * n ^ 3 + 22 * n + 16 : ℝ) := by exact_mod_cast h
  linarith

/-- Exact clause count of Grosof–Zhang–Heule's proof for odd `n > 1` in `ℝ`. -/
theorem amoDRATProof_length_odd_real {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (dratProofLength (amoDRATProof n) : ℝ) =
      5 / 2 * (n : ℝ) ^ 3 - 35 / 8 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 15 / 8 := by
  have h := eight_mul_amoDRATProof_length hn
  rw [ite_eq_right (by omega)] at h
  have hr : (8 * dratProofLength (amoDRATProof n) + 35 * n ^ 2 : ℝ) =
      (20 * n ^ 3 + 24 * n + 15 : ℝ) := by exact_mod_cast h
  linarith

/-! ### Section 5.2: Closed-Form Length of Cook's Proof (`main.tex:809-815`) -/

/-- Cleared-denominator exact clause count of Cook's proof for all `n ≥ 1` (`main.tex:812-813`):
`12 * L_Cook(n) + 8 n = 3 n⁴ + 14 n³ + 3 n²`. -/
theorem twelve_mul_cookDRATProof_length {n : ℕ} (hn : 1 ≤ n) :
    12 * dratProofLength (cookDRATProof n) + 8 * n =
      3 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [cookDRATProof_length_one]
    | succ k =>
      have hm1 : 1 ≤ k + 1 := by omega
      have hstep := cookDRATProof_length_succ hm1
      have hiter := length_cookIterClauses (k + 1)
      have hprev := ih hm1
      rw [hstep, hiter]
      linarith

/-- **Exact clause count of Cook's proof** in `ℚ` (`main.tex:812-813`):
`(1/4) n⁴ + (7/6) n³ + (1/4) n² - (2/3) n` for all `n ≥ 1`. -/
theorem cookDRATProof_length_rat {n : ℕ} (hn : 1 ≤ n) :
    (dratProofLength (cookDRATProof n) : ℚ) =
      1 / 4 * (n : ℚ) ^ 4 + 7 / 6 * (n : ℚ) ^ 3 + 1 / 4 * (n : ℚ) ^ 2 - 2 / 3 * (n : ℚ) := by
  have h := twelve_mul_cookDRATProof_length hn
  have hq : (12 * dratProofLength (cookDRATProof n) + 8 * n : ℚ) =
      (3 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 : ℚ) := by exact_mod_cast h
  linarith

/-- Exact clause count of Cook's proof in `ℝ` for all `n ≥ 1`. -/
theorem cookDRATProof_length_real {n : ℕ} (hn : 1 ≤ n) :
    (dratProofLength (cookDRATProof n) : ℝ) =
      1 / 4 * (n : ℝ) ^ 4 + 7 / 6 * (n : ℝ) ^ 3 + 1 / 4 * (n : ℝ) ^ 2 - 2 / 3 * (n : ℝ) := by
  have h := twelve_mul_cookDRATProof_length hn
  have hr : (12 * dratProofLength (cookDRATProof n) + 8 * n : ℝ) =
      (3 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 : ℝ) := by exact_mod_cast h
  linarith

/-! ### Section 6: Comparison, `n = 100` Benchmarks, and Asymptotics (`main.tex:952-961`) -/

/-- **For all `n > 1`, Grosof–Zhang–Heule's proof is strictly shorter than Cook's proof**
(`main.tex:952`). -/
theorem amoDRATProof_shorter_than_cook {n : ℕ} (hn : 2 ≤ n) :
    dratProofLength (amoDRATProof n) < dratProofLength (cookDRATProof n) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiff :
      (dratProofLength (amoDRATProof n) : ℝ) < (dratProofLength (cookDRATProof n) : ℝ) := by
    rw [cookDRATProof_length_real (by omega)]
    by_cases heven : n % 2 = 0
    · rw [amoDRATProof_length_even_real hn heven]
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    · rw [amoDRATProof_length_odd_real hn (by omega)]
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
  exact_mod_cast hdiff

/-- Exact clause count of Grosof–Zhang–Heule's proof for `n = 100`: `2,456,527`
(`main.tex:959`). -/
theorem amoDRATProof_length_100 : dratProofLength (amoDRATProof 100) = 2456527 := by
  have h := eight_mul_amoDRATProof_length (n := 100) (by omega)
  norm_num at h
  omega

/-- Exact clause count of Cook's proof for `n = 100`: `26,169,100` (`main.tex:960`). -/
theorem cookDRATProof_length_100 : dratProofLength (cookDRATProof 100) = 26169100 := by
  have h := twelve_mul_cookDRATProof_length (n := 100) (by omega)
  norm_num at h
  omega

/-- Ratio check at `n = 100` (`main.tex:961`): Cook's proof is between `10.65` and `10.66` times
longer than Grosof–Zhang–Heule's proof. -/
theorem cook_div_amo_100_bounds :
    (10.65 : ℝ) <
        (dratProofLength (cookDRATProof 100) : ℝ) / (dratProofLength (amoDRATProof 100) : ℝ) ∧
      (dratProofLength (cookDRATProof 100) : ℝ) / (dratProofLength (amoDRATProof 100) : ℝ) <
        10.66 := by
  rw [amoDRATProof_length_100, cookDRATProof_length_100]
  norm_num

private theorem tendsto_inv_nat_pow (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ p) atTop (nhds (0 ^ p)) :=
    h1.pow p
  rw [zero_pow (by omega)] at hpow
  exact hpow.congr fun n ↦ by rw [inv_pow]

/-- **Asymptotic leading term of Grosof–Zhang–Heule's proof** (`main.tex:96`, `184`, `956`):
`dratProofLength (amoDRATProof n) / n³ → 5/2` as `n → ∞`. -/
theorem tendsto_amoDRATProof_length_div_cube :
    Tendsto (fun n : ℕ ↦ (dratProofLength (amoDRATProof n) : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds (5 / 2)) := by
  have hlo : Tendsto (fun n : ℕ ↦
      5 / 2 - 35 / 8 * ((n : ℝ) ^ 1)⁻¹ + 11 / 4 * ((n : ℝ) ^ 2)⁻¹ + 15 / 8 * ((n : ℝ) ^ 3)⁻¹)
      atTop (nhds (5 / 2)) := by
    have h := (((tendsto_const_nhds (x := (5 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (35 / 8 : ℝ))).mul (tendsto_inv_nat_pow 1 le_rfl))).add
      ((tendsto_const_nhds (x := (11 / 4 : ℝ))).mul (tendsto_inv_nat_pow 2 (by omega)))).add
      ((tendsto_const_nhds (x := (15 / 8 : ℝ))).mul (tendsto_inv_nat_pow 3 (by omega)))
    simpa using h
  have hhi : Tendsto (fun n : ℕ ↦
      5 / 2 - 35 / 8 * ((n : ℝ) ^ 1)⁻¹ + 3 * ((n : ℝ) ^ 2)⁻¹ + 2 * ((n : ℝ) ^ 3)⁻¹)
      atTop (nhds (5 / 2)) := by
    have h := (((tendsto_const_nhds (x := (5 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (35 / 8 : ℝ))).mul (tendsto_inv_nat_pow 1 le_rfl))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_nat_pow 2 (by omega)))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_nat_pow 3 (by omega)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases heven : n % 2 = 0
    · rw [amoDRATProof_length_even_real hn heven]
      field_simp
      nlinarith
    · rw [amoDRATProof_length_odd_real hn (by omega)]
      field_simp
      nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases heven : n % 2 = 0
    · rw [amoDRATProof_length_even_real hn heven]
      field_simp
      nlinarith
    · rw [amoDRATProof_length_odd_real hn (by omega)]
      field_simp
      nlinarith

/-- **Asymptotic leading term of Cook's proof** (`main.tex:957`):
`dratProofLength (cookDRATProof n) / n⁴ → 1/4` as `n → ∞`. -/
theorem tendsto_cookDRATProof_length_div_fourth :
    Tendsto (fun n : ℕ ↦ (dratProofLength (cookDRATProof n) : ℝ) / (n : ℝ) ^ 4)
      atTop (nhds (1 / 4)) := by
  have hlim : Tendsto (fun n : ℕ ↦
      1 / 4 + 7 / 6 * ((n : ℝ) ^ 1)⁻¹ + 1 / 4 * ((n : ℝ) ^ 2)⁻¹ - 2 / 3 * ((n : ℝ) ^ 3)⁻¹)
      atTop (nhds (1 / 4)) := by
    have h := (((tendsto_const_nhds (x := (1 / 4 : ℝ))).add
      ((tendsto_const_nhds (x := (7 / 6 : ℝ))).mul (tendsto_inv_nat_pow 1 le_rfl))).add
      ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (tendsto_inv_nat_pow 2 (by omega)))).sub
      ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (tendsto_inv_nat_pow 3 (by omega)))
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [cookDRATProof_length_real hn]
  field_simp

/-- **Asymptotic speedup ratio over Cook's proof** (`main.tex:953-957`, `992`):
`(L_Cook(n) / L_ours(n)) / n → 1/10` as `n → ∞` (i.e., the ratio `L_Cook(n) / L_ours(n)` is
asymptotically `n / 10`). -/
theorem tendsto_cook_div_amo_div_n :
    Tendsto (fun n : ℕ ↦
        ((dratProofLength (cookDRATProof n) : ℝ) / (dratProofLength (amoDRATProof n) : ℝ)) /
          (n : ℝ))
      atTop (nhds (1 / 10)) := by
  have hdiv : Tendsto (fun n : ℕ ↦
      ((dratProofLength (cookDRATProof n) : ℝ) / (n : ℝ) ^ 4) /
        ((dratProofLength (amoDRATProof n) : ℝ) / (n : ℝ) ^ 3))
      atTop (nhds ((1 / 4 : ℝ) / (5 / 2))) :=
    tendsto_cookDRATProof_length_div_fourth.div tendsto_amoDRATProof_length_div_cube (by norm_num)
  have hten : (1 / 4 : ℝ) / (5 / 2) = 1 / 10 := by norm_num
  rw [hten] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  field_simp

end Papers.arxiv_2207_11284
