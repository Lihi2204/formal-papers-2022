module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Derȩgowska, Matthew Fickus, Simon
   Foucart, Barbara Lewandowska, "On the value of the fifth maximal projection constant",
   arXiv:2206.01596v2, https://arxiv.org/abs/2206.01596v2, DOI:
   https://doi.org/10.1016/j.jfa.2022.109634. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01596.Construction
public import Papers.arxiv_2206_01596.LowerBound

import Mathlib.Analysis.Matrix.Spectrum

/-!
# The Fifth Maximal Projection Constant and Hyperbolic Family Lower Bounds

This module formalizes Section 4 (Epilogue: the fifth maximal projection constant) and the lower
bounds from the Section 3 examples of `main.tex`:

1. **Exact hyperbolic-family closed forms (`s ≥ 2`)**: closed-form evaluations of
   `etfProjectionBound` ($\delta_{m, k}$ and $\delta_{m, l}$) and `muetfLowerBound`
   ($\gamma_{m, k, l}$) for $m = (2^{2s} - 1) / 3$, $k = 2^{s - 1}(2^s - 1)$, and
   $l = 2^{s - 1}(2^s + 1)$, yielding the explicit lower bound on
   `NormedSpace.maxRelProjConst m (4 ^ s)` and `NormedSpace.maxProjConst m`.
2. **Necessary optimality conditions and MUETF test verification**: consolidated first-order
   spectral conditions for arbitrary Chalmers–Lewicki maximizers `(t, U)` and verification that
   the optimal hyperbolic MUETF test pair satisfies both eigenvalue equations, both maximizing
   optimality inequalities, and the combined diagonal identity.
3. **Evaluation at `s = 2` (`m = 5`, `n = 16`) and `s = 3` (`m = 21`)**: the main lower bound
   $5(11 + 6\sqrt{5})/59 \le \lambda(5, 16) \le \lambda(5)$, the decimal enclosure
   $2.069185 < 5(11 + 6\sqrt{5})/59 < 2.069195$, the strict Kadec–Snobar gap
   $5(11 + 6\sqrt{5})/59 < \sqrt{5}$, the open conjecture `FifthMaximalProjectionConstantConjecture`
   ($\lambda(5) = 5(11 + 6\sqrt{5})/59$), an explicit unconditional Taylor unitary two-graph
   construction of a real `(21, 126)` unit-norm equiangular tight frame, and the unconditional
   `s = 3` strict inequality $\gamma_{21, 28, 36} < \lambda(21)$.
4. **Section 3 Hadamard and flat real ETF lower bounds**: the Hadamard MUETF bound
   $(1 + \sqrt{m})/2 \le \lambda(m, 2m) \le \lambda(m)$, the general flat real ETF bound
   $(m - \delta_{m, l})/(2\sqrt{m} - 1 - \delta_{m, l}) \le \lambda(m, m + l)$, and the concrete
   $(m, l) = (6, 16)$ evaluation $\gamma_{6, 6, 16} = 15/(8\sqrt{6} - 13) \approx 2.27416 \le
   \lambda(6, 22) \le \lambda(6)$.

## Main declarations

- `Papers.«arxiv-2206.01596».etfProjectionBound_hyperbolic_k`,
  `Papers.«arxiv-2206.01596».etfProjectionBound_hyperbolic_l`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_hyperbolic_eq`,
  `Papers.«arxiv-2206.01596».hyperbolic_family_le_maxRelProjConst`,
  `Papers.«arxiv-2206.01596».hyperbolic_family_le_maxProjConst`: closed-form hyperbolic family
  bounds for `s ≥ 2`.
- `Papers.«arxiv-2206.01596».chalmersLewicki_maximizer_necessary_conditions`,
  `Papers.«arxiv-2206.01596».hyperbolic_muetfTest_satisfies_necessary_conditions`: necessary
  optimality conditions for Chalmers–Lewicki maximizers and verification on the hyperbolic MUETF
  test pair (including both spectral equations, both maximizing optimality inequalities, and the
  diagonal identity).
- `Papers.«arxiv-2206.01596».etfProjectionBound_five_six`,
  `Papers.«arxiv-2206.01596».etfProjectionBound_five_ten`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_five_six_ten`,
  `Papers.«arxiv-2206.01596».fifth_maxRelProjConst_sixteen_ge`,
  `Papers.«arxiv-2206.01596».fifth_maxProjConst_ge`,
  `Papers.«arxiv-2206.01596».five_mul_eleven_add_six_sqrt_five_div_59_le_maxProjConst_five`,
  `Papers.«arxiv-2206.01596».fifthLowerBound_approx`,
  `Papers.«arxiv-2206.01596».five_mul_eleven_add_six_sqrt_five_div_59_lt_sqrt_five`: exact and
  numerical bounds at `m = 5`.
- `Papers.«arxiv-2206.01596».FifthMaximalProjectionConstantConjecture`,
  `Papers.«arxiv-2206.01596».fifthMaximalProjectionConstantConjecture_def`,
  `Papers.«arxiv-2206.01596».fifthMaximalProjectionConstantConjecture_iff`,
  `Papers.«arxiv-2206.01596».fifthMaximalProjectionConstantConjecture_iff_le`,
  `Papers.«arxiv-2206.01596».maxRelProjConst_five_eq_of_conjecture`: open conjecture predicate for
  $\lambda(5)$ under standard Lean axioms and its conditional consequences.
- `Papers.«arxiv-2206.01596».exists_unit_isETF_21_126`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_21_28_36`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_21_28_36_approx`,
  `Papers.«arxiv-2206.01596».etfProjectionBound_21_126`,
  `Papers.«arxiv-2206.01596».maxRelProjConst_21_126`,
  `Papers.«arxiv-2206.01596».four_point_three_three_three_lt_etfProjectionBound_21_126`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_21_28_36_lt_etfProjectionBound_21_126`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_21_28_36_lt_maxProjConst_21`:
  explicit Taylor unitary two-graph `(21, 126)` real unit-norm ETF construction, exact evaluation
  $\lambda(21, 126) = 13 / 3$, and unconditional separation $\gamma_{21, 28, 36} < \lambda(21)$ at
  `s = 3` (`m = 21`).
- `Papers.«arxiv-2206.01596».hadamard_lowerBound_le_maxProjConst`,
  `Papers.«arxiv-2206.01596».flat_etf_lowerBound_le_maxRelProjConst`,
  `Papers.«arxiv-2206.01596».etfProjectionBound_six_sixteen`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_six_sixteen`,
  `Papers.«arxiv-2206.01596».sixth_flat_etf_maxProjConst_ge`,
  `Papers.«arxiv-2206.01596».sixth_flat_etf_lowerBound_approx`:
  lower bounds from the Section 3 Hadamard and flat real ETF examples, including the `6 × 16`
  flat ETF bound $15 / (8\sqrt{6} - 13) \le \lambda(6, 22) \le \lambda(6)$.

## Source correspondence

From `main.tex` (Sections 3 and 4):

- Section 3 Hadamard example (`main.tex` lines 619–625): `hadamard_lowerBound_le_maxProjConst`.
- Section 3 flat real ETF example and `6 × 16` evaluation (`main.tex` lines 626–638):
  `flat_etf_lowerBound_le_maxRelProjConst`, `etfProjectionBound_six_sixteen`,
  `muetfLowerBound_six_sixteen`, `sixth_flat_etf_maxProjConst_ge`,
  `sixth_flat_etf_lowerBound_approx`.
- `\eqref{LBFam}`: `etfProjectionBound_hyperbolic_k`, `etfProjectionBound_hyperbolic_l`,
  `muetfLowerBound_hyperbolic_eq`, `hyperbolic_family_le_maxRelProjConst`,
  `hyperbolic_family_le_maxProjConst`.
- `\eqref{NecCond1}`, `\eqref{NecCond2}`, `\label{RkCombine2NedCond}`, `\eqref{Forti2=}`:
  `chalmersLewicki_maximizer_necessary_conditions`,
  `hyperbolic_muetfTest_satisfies_necessary_conditions`.
- `s = 3` comparison (`m = 21`, `k = 28`, `l = 36`, `n = 126`, lines 879–881):
  `exists_unit_isETF_21_126`, `muetfLowerBound_21_28_36`, `muetfLowerBound_21_28_36_approx`,
  `etfProjectionBound_21_126`, `maxRelProjConst_21_126`,
  `four_point_three_three_three_lt_etfProjectionBound_21_126`,
  `muetfLowerBound_21_28_36_lt_etfProjectionBound_21_126`,
  `muetfLowerBound_21_28_36_lt_maxProjConst_21`.
- Concluding `Theorem (and Conjecture)` (`s = 2`, lines 890–896):
  `etfProjectionBound_five_six`, `etfProjectionBound_five_ten`, `muetfLowerBound_five_six_ten`,
  `fifth_maxRelProjConst_sixteen_ge`, `fifth_maxProjConst_ge`,
  `five_mul_eleven_add_six_sqrt_five_div_59_le_maxProjConst_five`, `fifthLowerBound_approx`,
  `FifthMaximalProjectionConstantConjecture`, `fifthMaximalProjectionConstantConjecture_def`,
  `fifthMaximalProjectionConstantConjecture_iff`, `fifthMaximalProjectionConstantConjecture_iff_le`.

## Formalization notes

In `main.tex` (Section 4):

1. Line 856 prints "eignevalues" for "eigenvalues", and line 869 prints
   $\bar{T} \mathrm{sgn}(\bar{U}^\top \bar{U} \bar{T}) \bar{U}^\top = \bar{U}^\top \bar{D}$
   instead of
   $\bar{T} \mathrm{sgn}(\bar{U}^\top \bar{U}) \bar{T} \bar{U}^\top = \bar{U}^\top \bar{D}$
   (immediately corrected on the next line).
-/

public section

namespace Papers.arxiv_2206_01596

open NormedSpace
open scoped Matrix

/-! ### Private hyperbolic parameter arithmetic helpers -/

section PrivateHelpers

private lemma hyperbolic_dim_cast (s : ℕ) :
    (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) = ((2 : ℝ) ^ (2 * s) - 1) / 3 := by
  have h1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by omega)
  have hmul : ((2 ^ (2 * s) - 1) / 3) * 3 = 2 ^ (2 * s) - 1 :=
    Nat.div_mul_cancel (Matrix.three_dvd_two_pow_two_mul_sub_one s)
  have hcast := congrArg (Nat.cast (R := ℝ)) hmul
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  linarith

private lemma hyperbolic_pow_identities {s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) ∧
      (2 : ℝ) ^ (2 * s) = 4 * ((2 : ℝ) ^ (s - 1)) ^ 2 ∧
      (2 : ℝ) ^ (2 * s - 1) = 2 * ((2 : ℝ) ^ (s - 1)) ^ 2 ∧
      (2 : ℝ) ^ (3 * s) = 8 * ((2 : ℝ) ^ (s - 1)) ^ 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨by rw [pow_succ]; ring, ?_, ?_, ?_⟩
  · rw [show 2 * (r + 1) = (r + r) + 2 by omega, pow_add, pow_add]; ring
  · rw [show 2 * (r + 1) - 1 = (r + r) + 1 by omega, pow_add, pow_add, pow_one]; ring
  · rw [show 3 * (r + 1) = (r + r + r) + 3 by omega, pow_add, pow_add, pow_add]; ring

private lemma hyperbolic_t_ge_two {s : ℕ} (hs : 2 ≤ s) : (2 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
  have hnat : 2 ≤ 2 ^ (s - 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hnat

private lemma hyperbolic_dim_le_four_pow {s : ℕ} (hs : 2 ≤ s) :
    (2 ^ (2 * s) - 1) / 3 ≤ 4 ^ s := by
  calc (2 ^ (2 * s) - 1) / 3 ≤ 2 ^ (s - 1) * (2 ^ s - 1) := hyperbolic_dim_le_k s
    _ ≤ 2 ^ (s - 1) * (2 ^ s - 1) + 2 ^ (s - 1) * (2 ^ s + 1) := Nat.le_add_right _ _
    _ = 4 ^ s := hyperbolic_card_add_eq (by omega)

end PrivateHelpers

/-! ### Exact closed forms for the hyperbolic MUETF family (`s ≥ 2`) -/

section HyperbolicFamilyClosedForms

/-- Closed-form evaluation of `etfProjectionBound` at the first frame size
`k = 2 ^ (s - 1) * (2 ^ s - 1)` of the hyperbolic family (`2 ≤ s`):
`δ_{m, k} = (2 ^ s + 1) / 3`. -/
theorem etfProjectionBound_hyperbolic_k {s : ℕ} (hs : 2 ≤ s) :
    etfProjectionBound ((2 ^ (2 * s) - 1) / 3) (2 ^ (s - 1) * (2 ^ s - 1)) =
      ((2 : ℝ) ^ s + 1) / 3 := by
  set t : ℝ := (2 : ℝ) ^ (s - 1)
  have ht2 : 2 ≤ t := hyperbolic_t_ge_two hs
  obtain ⟨hs1, hs2, _, _⟩ := hyperbolic_pow_identities (by omega : 1 ≤ s)
  have hs1' : (2 : ℝ) ^ s = 2 * t := hs1
  have hs2' : (2 : ℝ) ^ (2 * s) = 4 * t ^ 2 := hs2
  have hm_cast : (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) = (4 * t ^ 2 - 1) / 3 := by
    rw [hyperbolic_dim_cast, hs2']
  have h1s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
  have hk_cast : ((2 ^ (s - 1) * (2 ^ s - 1) : ℕ) : ℝ) = t * (2 * t - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub h1s]
    push_cast
    rw [hs1']
  have hm_ne : (4 * t ^ 2 - 1) / 3 ≠ 0 := by nlinarith
  have hrad : ((((2 ^ (s - 1) * (2 ^ s - 1) : ℕ) : ℝ) - 1) *
      (((2 ^ (s - 1) * (2 ^ s - 1) : ℕ) : ℝ) -
        (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ))) /
      (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) = (t - 1) ^ 2 := by
    rw [hk_cast, hm_cast, div_eq_iff hm_ne]
    ring
  rw [etfProjectionBound_def, hrad, Real.sqrt_sq (by linarith), hk_cast, hm_cast, hs1']
  have hk_ne : t * (2 * t - 1) ≠ 0 := by nlinarith
  have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
  rw [div_mul_eq_mul_div, div_eq_div_iff hk_ne h3_ne, mul_right_comm, div_mul_cancel₀ _ h3_ne]
  ring

/-- Closed-form evaluation of `etfProjectionBound` at the second frame size
`l = 2 ^ (s - 1) * (2 ^ s + 1)` of the hyperbolic family (`2 ≤ s`):
`δ_{m, l} = ((2 ^ s - 1) * (2 ^ (s - 1) + 2)) / (3 * 2 ^ (s - 1))`. -/
theorem etfProjectionBound_hyperbolic_l {s : ℕ} (hs : 2 ≤ s) :
    etfProjectionBound ((2 ^ (2 * s) - 1) / 3) (2 ^ (s - 1) * (2 ^ s + 1)) =
      (((2 : ℝ) ^ s - 1) * ((2 : ℝ) ^ (s - 1) + 2)) / (3 * (2 : ℝ) ^ (s - 1)) := by
  set t : ℝ := (2 : ℝ) ^ (s - 1)
  have ht2 : 2 ≤ t := hyperbolic_t_ge_two hs
  obtain ⟨hs1, hs2, _, _⟩ := hyperbolic_pow_identities (by omega : 1 ≤ s)
  have hs1' : (2 : ℝ) ^ s = 2 * t := hs1
  have hs2' : (2 : ℝ) ^ (2 * s) = 4 * t ^ 2 := hs2
  have hm_cast : (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) = (4 * t ^ 2 - 1) / 3 := by
    rw [hyperbolic_dim_cast, hs2']
  have hl_cast : ((2 ^ (s - 1) * (2 ^ s + 1) : ℕ) : ℝ) = t * (2 * t + 1) := by
    rw [Nat.cast_mul]
    push_cast
    rw [hs1']
  have hm_ne : (4 * t ^ 2 - 1) / 3 ≠ 0 := by nlinarith
  have hrad : ((((2 ^ (s - 1) * (2 ^ s + 1) : ℕ) : ℝ) - 1) *
      (((2 ^ (s - 1) * (2 ^ s + 1) : ℕ) : ℝ) -
        (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ))) /
      (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ) = (t + 1) ^ 2 := by
    rw [hl_cast, hm_cast, div_eq_iff hm_ne]
    ring
  rw [etfProjectionBound_def, hrad, Real.sqrt_sq (by linarith), hl_cast, hm_cast, hs1']
  have hl_ne : t * (2 * t + 1) ≠ 0 := by nlinarith
  have h3t_ne : 3 * t ≠ 0 := by linarith
  have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
  rw [div_mul_eq_mul_div, div_eq_div_iff hl_ne h3t_ne, ← mul_assoc,
    mul_right_comm ((4 * t ^ 2 - 1) / 3), div_mul_cancel₀ _ h3_ne]
  ring

/-- Exact closed-form evaluation of `muetfLowerBound` on the hyperbolic family parameters for
`2 ≤ s`. -/
theorem muetfLowerBound_hyperbolic_eq {s : ℕ} (hs : 2 ≤ s) :
    muetfLowerBound ((2 ^ (2 * s) - 1) / 3) (2 ^ (s - 1) * (2 ^ s - 1))
        (2 ^ (s - 1) * (2 ^ s + 1)) =
      (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * (2 : ℝ) ^ (s - 1) + 1)) *
        (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 +
          (2 : ℝ) ^ (s - 1) * Real.sqrt (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) := by
  let m : ℕ := (2 ^ (2 * s) - 1) / 3
  let k : ℕ := 2 ^ (s - 1) * (2 ^ s - 1)
  let l : ℕ := 2 ^ (s - 1) * (2 ^ s + 1)
  set t : ℝ := (2 : ℝ) ^ (s - 1)
  let sm : ℝ := Real.sqrt (m : ℝ)
  have ht2 : 2 ≤ t := hyperbolic_t_ge_two hs
  obtain ⟨hs1, hs2, hs21, hs3⟩ := hyperbolic_pow_identities (by omega : 1 ≤ s)
  have hden_pos : 0 < 2 * sm - etfProjectionBound m k - etfProjectionBound m l :=
    muetfLowerBound_denom_pos (one_lt_hyperbolic_dim hs) (hyperbolic_dim_le_k s)
      (hyperbolic_dim_le_l s)
  rw [etfProjectionBound_hyperbolic_k hs, etfProjectionBound_hyperbolic_l hs] at hden_pos
  have hden_pos' : 0 < 2 * sm - (2 * t + 1) / 3 - ((2 * t - 1) * (t + 2)) / (3 * t) := by
    simpa [t, hs1] using hden_pos
  have hm_cast : (m : ℝ) = (4 * t ^ 2 - 1) / 3 := by
    dsimp [m]; rw [hyperbolic_dim_cast, hs2]
  have hsm2 : sm ^ 2 = (4 * t ^ 2 - 1) / 3 := by
    dsimp [sm]; rw [Real.sq_sqrt (Nat.cast_nonneg m), hm_cast]
  have hcubic : 8 * t ^ 3 - 3 * t + 1 ≠ 0 := by nlinarith
  have ht0 : t ≠ 0 := by linarith
  have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
  have h9t_ne : 9 * t ≠ 0 := by linarith
  rw [muetfLowerBound_def, etfProjectionBound_hyperbolic_k hs, etfProjectionBound_hyperbolic_l hs]
  change ((m : ℝ) - ((2 : ℝ) ^ s + 1) / 3 *
      (((2 : ℝ) ^ s - 1) * (t + 2) / (3 * t))) /
      (2 * sm - ((2 : ℝ) ^ s + 1) / 3 - (((2 : ℝ) ^ s - 1) * (t + 2)) / (3 * t)) =
    (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * t + 1)) *
      (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 + t * sm)
  rw [hm_cast, hs1, hs2, hs21, hs3]
  have hnum_lhs :
      (4 * t ^ 2 - 1) / 3 - (2 * t + 1) / 3 * ((2 * t - 1) * (t + 2) / (3 * t)) =
        ((4 * t ^ 2 - 1) * (3 * t) - (2 * t + 1) * ((2 * t - 1) * (t + 2))) / (9 * t) := by
    rw [div_mul_div_comm, show (3 : ℝ) * (3 * t) = 9 * t by ring, div_sub_div _ _ h3_ne h9t_ne]
    ring
  have hden_lhs :
      2 * sm - (2 * t + 1) / 3 - (2 * t - 1) * (t + 2) / (3 * t) =
        (3 * (6 * t * sm - (2 * t + 1) * t - (2 * t - 1) * (t + 2))) / (9 * t) := by
    rw [eq_div_iff h9t_ne]
    field_simp
    ring
  have hnum_rhs :
      (4 * t ^ 2 - 1) / (8 * t ^ 3 - 3 * t + 1) * ((2 * t ^ 2 + 2 * t - 1) / 3 + t * sm) =
        ((4 * t ^ 2 - 1) * (2 * t ^ 2 + 2 * t - 1 + 3 * t * sm)) /
          (3 * (8 * t ^ 3 - 3 * t + 1)) := by
    rw [div_add' _ _ _ h3_ne, div_mul_div_comm]
    ring
  have hden_lhs_num_ne : 6 * t * sm - (2 * t + 1) * t - (2 * t - 1) * (t + 2) ≠ 0 := by
    intro h0
    have h1 : (3 * (6 * t * sm - (2 * t + 1) * t - (2 * t - 1) * (t + 2))) / (9 * t) = 0 := by
      simp [h0]
    rw [← hden_lhs] at h1
    linarith
  rw [hnum_lhs, hden_lhs, hnum_rhs, div_div_div_cancel_right₀ h9t_ne]
  rw [div_eq_div_iff (mul_ne_zero h3_ne hden_lhs_num_ne) (mul_ne_zero h3_ne hcubic)]
  have hdiff :
      ((4 * t ^ 2 - 1) * (3 * t) - (2 * t + 1) * ((2 * t - 1) * (t + 2))) *
          (3 * (8 * t ^ 3 - 3 * t + 1)) -
        ((4 * t ^ 2 - 1) * (2 * t ^ 2 + 2 * t - 1 + 3 * t * sm)) *
          (3 * (6 * t * sm - (2 * t + 1) * t - (2 * t - 1) * (t + 2))) =
        18 * t ^ 2 * (4 * t ^ 2 - 1) * ((4 * t ^ 2 - 1) - 3 * sm ^ 2) := by
    ring
  have hzero : (4 * t ^ 2 - 1) - 3 * sm ^ 2 = 0 := by linarith [hsm2]
  rw [hzero, mul_zero] at hdiff
  linarith

/-- **Hyperbolic family lower bound on the maximal relative projection constant (`s ≥ 2`).** For
every `s ≥ 2`, writing `m = (2 ^ (2 * s) - 1) / 3`, the closed-form hyperbolic MUETF bound bounds
`NormedSpace.maxRelProjConst m (4 ^ s)` from below. -/
theorem hyperbolic_family_le_maxRelProjConst {s : ℕ} (hs : 2 ≤ s) :
    (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * (2 : ℝ) ^ (s - 1) + 1)) *
        (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 +
          (2 : ℝ) ^ (s - 1) * Real.sqrt (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) ≤
      NormedSpace.maxRelProjConst ((2 ^ (2 * s) - 1) / 3) (4 ^ s) := by
  obtain ⟨V, W, A₁, a₁, A₂, a₂, hV, hW, hμ⟩ := exists_muetf_hyperbolic_family hs
  have hlb := muetfLowerBound_le_maxRelProjConst (one_lt_hyperbolic_dim hs) hV hW hμ
  rwa [muetfLowerBound_hyperbolic_eq hs, hyperbolic_card_add_eq (by omega)] at hlb

/-- **Hyperbolic family lower bound on the maximal absolute projection constant (`s ≥ 2`).** For
every `s ≥ 2`, writing `m = (2 ^ (2 * s) - 1) / 3`, the closed-form hyperbolic MUETF bound bounds
`NormedSpace.maxProjConst m` from below. -/
theorem hyperbolic_family_le_maxProjConst {s : ℕ} (hs : 2 ≤ s) :
    (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * (2 : ℝ) ^ (s - 1) + 1)) *
        (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 +
          (2 : ℝ) ^ (s - 1) * Real.sqrt (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) ≤
      NormedSpace.maxProjConst ((2 ^ (2 * s) - 1) / 3) :=
  (hyperbolic_family_le_maxRelProjConst hs).trans
    (NormedSpace.maxRelProjConst_le_maxProjConst (hyperbolic_dim_le_four_pow hs))

end HyperbolicFamilyClosedForms

/-! ### Necessary optimality conditions and verification on hyperbolic MUETF test pairs -/

section NecessaryOptimality

private lemma reindex_test_pair {m n₀ n₁ : ℕ} (e : Fin n₀ ≃ Fin n₁)
    (t₀ : Fin n₀ → ℝ) (U₀ : Matrix (Fin m) (Fin n₀) ℝ) :
    let t : Fin n₁ → ℝ := fun i ↦ t₀ (e.symm i)
    let U : Matrix (Fin m) (Fin n₁) ℝ := Matrix.of fun r i ↦ U₀ r (e.symm i)
    (∀ i j, (Uᵀ * U) i j = (U₀ᵀ * U₀) (e.symm i) (e.symm j)) ∧
    U * Uᵀ = U₀ * U₀ᵀ ∧
    (∑ i : Fin n₁, (t i) ^ 2 = ∑ p : Fin n₀, (t₀ p) ^ 2) ∧
    chalmersLewickiObjective t U = chalmersLewickiObjective t₀ U₀ ∧
    (∀ i : Fin n₁,
      ((Matrix.of fun a b ↦ |(Uᵀ * U) a b|) *ᵥ t) i =
        ((Matrix.of fun p q ↦ |(U₀ᵀ * U₀) p q|) *ᵥ t₀) (e.symm i)) ∧
    (∀ (i : Fin n₁) (r : Fin m),
      ((Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
          Matrix.diagonal t) * Uᵀ) i r =
        ((Matrix.diagonal t₀ * (Matrix.of fun p q ↦ Real.sign ((U₀ᵀ * U₀) p q)) *
            Matrix.diagonal t₀) * U₀ᵀ) (e.symm i) r) ∧
    (∀ (c : ℝ) (i : Fin n₁),
      (Uᵀ * (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * U) i i =
        (U₀ᵀ * Matrix.diagonal (fun _ : Fin m ↦ c) * U₀) (e.symm i) (e.symm i)) ∧
    (∀ v : Fin n₁ → ℝ,
      let v₀ : Fin n₀ → ℝ := fun p ↦ v (e p)
      (∑ p : Fin n₀, (v₀ p) ^ 2 = ∑ i : Fin n₁, (v i) ^ 2) ∧
        dotProduct v ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ v) =
          dotProduct v₀ ((Matrix.of fun p q ↦ |(U₀ᵀ * U₀) p q|) *ᵥ v₀)) ∧
    (∀ U' : Matrix (Fin m) (Fin n₁) ℝ,
      let U'₀ : Matrix (Fin m) (Fin n₀) ℝ := Matrix.of fun r p ↦ U' r (e p)
      U'₀ * U'₀ᵀ = U' * U'ᵀ ∧
        (U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
            Matrix.diagonal t) * U'ᵀ).trace =
          (U'₀ * (Matrix.diagonal t₀ * (Matrix.of fun p q ↦ Real.sign ((U₀ᵀ * U₀) p q)) *
              Matrix.diagonal t₀) * U'₀ᵀ).trace) := by
  intro t U
  have hgram : ∀ i j, (Uᵀ * U) i j = (U₀ᵀ * U₀) (e.symm i) (e.symm j) := fun i j ↦ rfl
  refine ⟨hgram, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U]
    exact Equiv.sum_comp e.symm fun p ↦ U₀ r p * U₀ s p
  · exact Equiv.sum_comp e.symm fun p ↦ (t₀ p) ^ 2
  · rw [chalmersLewickiObjective_def, chalmersLewickiObjective_def]
    have hinner : ∀ p : Fin n₀,
        ∑ j : Fin n₁, t₀ p * t j * |(Uᵀ * U) (e p) j| =
          ∑ q : Fin n₀, t₀ p * t₀ q * |(U₀ᵀ * U₀) p q| := fun p ↦ by
      simpa [t, hgram] using
        Equiv.sum_comp e.symm fun q ↦ t₀ p * t₀ q * |(U₀ᵀ * U₀) p q|
    calc ∑ i : Fin n₁, ∑ j : Fin n₁, t i * t j * |(Uᵀ * U) i j|
        = ∑ p : Fin n₀, ∑ j : Fin n₁, t₀ p * t j * |(Uᵀ * U) (e p) j| := by
            simpa [t] using
              Equiv.sum_comp e.symm fun p ↦ ∑ j : Fin n₁, t₀ p * t j * |(Uᵀ * U) (e p) j|
      _ = ∑ p : Fin n₀, ∑ q : Fin n₀, t₀ p * t₀ q * |(U₀ᵀ * U₀) p q| :=
            Finset.sum_congr rfl fun p _ ↦ hinner p
  · intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    simpa [t, hgram] using
      Equiv.sum_comp e.symm fun q ↦ |(U₀ᵀ * U₀) (e.symm i) q| * t₀ q
  · intro i r
    have hA (a b : Fin n₁) :
        (Matrix.diagonal t * (Matrix.of fun p q ↦ Real.sign ((Uᵀ * U) p q)) *
          Matrix.diagonal t) a b = t a * Real.sign ((Uᵀ * U) a b) * t b := by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hA₀ (a b : Fin n₀) :
        (Matrix.diagonal t₀ * (Matrix.of fun p q ↦ Real.sign ((U₀ᵀ * U₀) p q)) *
          Matrix.diagonal t₀) a b = t₀ a * Real.sign ((U₀ᵀ * U₀) a b) * t₀ b := by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp_rw [hA, hA₀, Matrix.transpose_apply, hgram]
    simpa [t, U] using
      Equiv.sum_comp e.symm fun q ↦
        t₀ (e.symm i) * Real.sign ((U₀ᵀ * U₀) (e.symm i) q) * t₀ q * U₀ r q
  · intro c i
    have hdiag : c • (1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal (fun _ : Fin m ↦ c) := by
      ext r s; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag]
    rfl
  · intro v v₀
    refine ⟨Equiv.sum_comp e fun i ↦ (v i) ^ 2, ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, v₀]
    have hinner : ∀ p : Fin n₀,
        ∑ j : Fin n₁, |(Uᵀ * U) (e p) j| * v j = ∑ q : Fin n₀, |(U₀ᵀ * U₀) p q| * v (e q) :=
      fun p ↦ by
        simpa [hgram] using (Equiv.sum_comp e fun j ↦ |(Uᵀ * U) (e p) j| * v j).symm
    calc ∑ i : Fin n₁, v i * ∑ j : Fin n₁, |(Uᵀ * U) i j| * v j
        = ∑ p : Fin n₀, v (e p) * ∑ j : Fin n₁, |(Uᵀ * U) (e p) j| * v j :=
            (Equiv.sum_comp e fun i ↦ v i * ∑ j : Fin n₁, |(Uᵀ * U) i j| * v j).symm
      _ = ∑ p : Fin n₀, v (e p) * ∑ q : Fin n₀, |(U₀ᵀ * U₀) p q| * v (e q) :=
            Finset.sum_congr rfl fun p _ ↦ congrArg (v (e p) * ·) (hinner p)
  · intro U' U'₀
    refine ⟨?_, ?_⟩
    · ext r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U'₀]
      exact Equiv.sum_comp e fun i ↦ U' r i * U' s i
    · simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hinner : ∀ q : Fin n₀,
          (∑ i : Fin n₁, U' r i *
              (Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
                Matrix.diagonal t) i (e q)) * U' r (e q) =
          (∑ p : Fin n₀, U' r (e p) *
              (Matrix.diagonal t₀ * (Matrix.of fun a b ↦ Real.sign ((U₀ᵀ * U₀) a b)) *
                Matrix.diagonal t₀) p q) * U' r (e q) := fun q ↦ by
        congr 1
        simpa [t, hgram, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply] using
          (Equiv.sum_comp e fun i ↦ U' r i *
            (Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
              Matrix.diagonal t) i (e q)).symm
      calc ((U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
              Matrix.diagonal t) * U'ᵀ) r r)
          = ∑ j : Fin n₁,
              (∑ i : Fin n₁, U' r i *
                (Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
                  Matrix.diagonal t) i j) * U' r j := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ q : Fin n₀,
              (∑ i : Fin n₁, U' r i *
                (Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
                  Matrix.diagonal t) i (e q)) * U' r (e q) :=
              (Equiv.sum_comp e fun j ↦
                (∑ i : Fin n₁, U' r i *
                  (Matrix.diagonal t * (Matrix.of fun a b ↦ Real.sign ((Uᵀ * U) a b)) *
                    Matrix.diagonal t) i j) * U' r j).symm
        _ = ∑ q : Fin n₀,
              (∑ p : Fin n₀, U' r (e p) *
                (Matrix.diagonal t₀ * (Matrix.of fun a b ↦ Real.sign ((U₀ᵀ * U₀) a b)) *
                  Matrix.diagonal t₀) p q) * U' r (e q) :=
              Finset.sum_congr rfl fun q _ ↦ hinner q
        _ = ((U'₀ * (Matrix.diagonal t₀ * (Matrix.of fun p q ↦ Real.sign ((U₀ᵀ * U₀) p q)) *
              Matrix.diagonal t₀) * U'₀ᵀ) r r) := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U'₀]

/-- **Necessary optimality conditions for Chalmers–Lewicki maximizers.** Any feasible pair `(t, U)`
maximizing `chalmersLewickiObjective` at `NormedSpace.maxRelProjConst m n` satisfies:
(a) `t` is an eigenvector of `|Uᵀ * U|` with eigenvalue `maxRelProjConst m n` maximizing the
quadratic form;
(b) after an orthogonal `m × m` rotation `Q`, the rows of `Q * U` are eigenvectors for the top `m`
eigenvalues `μ` of `diag t * sgn(Uᵀ * U) * diag t` summing to `maxRelProjConst m n`; and
(c) the combined diagonal identity
`((Q * U)ᵀ * diag μ * (Q * U)) i i = maxRelProjConst m n * (t i) ^ 2` holds for every `i`. -/
theorem chalmersLewicki_maximizer_necessary_conditions {m n : ℕ}
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1)
    (hmax : chalmersLewickiObjective t U = NormedSpace.maxRelProjConst m n) :
    ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t =
        NormedSpace.maxRelProjConst m n • t ∧
      ∀ s : Fin n → ℝ, (∑ i : Fin n, (s i) ^ 2 = 1) →
        dotProduct s ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ s) ≤
          NormedSpace.maxRelProjConst m n) ∧
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Antitone μ ∧
      (Q * U) * (Q * U)ᵀ = 1 ∧ (Q * U)ᵀ * (Q * U) = Uᵀ * U ∧
      (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * (Q * U)ᵀ = (Q * U)ᵀ * Matrix.diagonal μ ∧
      (∑ k : Fin m, μ k) = NormedSpace.maxRelProjConst m n ∧
      (∀ U' : Matrix (Fin m) (Fin n) ℝ, U' * U'ᵀ = 1 →
        (U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * U'ᵀ).trace ≤ ∑ k : Fin m, μ k) ∧
      ∀ i : Fin n,
        ((Q * U)ᵀ * Matrix.diagonal μ * (Q * U)) i i =
          NormedSpace.maxRelProjConst m n * (t i) ^ 2 := by
  have habs := chalmersLewicki_maximizer_abs_gram_mulVec ht hU hmax
  refine ⟨⟨habs, fun s hs ↦ chalmersLewicki_maximizer_abs_gram_le hU s hs⟩, ?_⟩
  obtain ⟨Q, μ, hQQt, hQtQ, hμ, hQU_row, hQU_gram, hQU_eig, hsum_μ, hkyfan⟩ :=
    exists_orthogonal_chalmersLewicki_maximizer_eigen ht hU hmax
  refine ⟨Q, μ, hQQt, hQtQ, hμ, hQU_row, hQU_gram, hQU_eig, hsum_μ, hkyfan, fun i ↦ ?_⟩
  have habsQU : (Matrix.of fun p q ↦ |((Q * U)ᵀ * (Q * U)) p q|) *ᵥ t =
      NormedSpace.maxRelProjConst m n • t := by
    simpa only [hQU_gram] using habs
  have heigQU : (Matrix.diagonal t * (Matrix.of fun p q ↦ Real.sign (((Q * U)ᵀ * (Q * U)) p q)) *
      Matrix.diagonal t) * (Q * U)ᵀ = (Q * U)ᵀ * Matrix.diagonal μ := by
    simpa only [hQU_gram] using hQU_eig
  exact chalmersLewicki_maximizer_diag_eq habsQU heigQU i

/-- **Verification of the necessary spectral optimality conditions on the hyperbolic MUETF test
pair (`s ≥ 2`).** For every `s ≥ 2`, with `m = (2 ^ (2 * s) - 1) / 3` and `n = 4 ^ s`, there
exists an explicit feasible pair `(t, U)` with `t ≥ 0` achieving the closed-form lower bound `γ`,
satisfying both spectral equations `|Uᵀ * U| *ᵥ t = γ • t` and
`(diag t * sgn(Uᵀ * U) * diag t) * Uᵀ = (γ / m) • Uᵀ`, both maximizing optimality inequalities
`vᵀ |Uᵀ * U| v ≤ γ` and `tr(U' diag t sgn(Uᵀ * U) diag t U'ᵀ) ≤ γ`, and obeying the diagonal
identity `(Uᵀ * ((γ / m) • 1) * U) i i = γ * (t i) ^ 2`. -/
theorem hyperbolic_muetfTest_satisfies_necessary_conditions {s : ℕ} (hs : 2 ≤ s) :
    ∃ (t : Fin (4 ^ s) → ℝ)
      (U : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (4 ^ s)) ℝ) (γ : ℝ),
      γ = (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * (2 : ℝ) ^ (s - 1) + 1)) *
        (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 +
          (2 : ℝ) ^ (s - 1) * Real.sqrt (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) ∧
      (∀ i, 0 ≤ t i) ∧
      (∑ i : Fin (4 ^ s), (t i) ^ 2 = 1) ∧
      U * Uᵀ = 1 ∧
      chalmersLewickiObjective t U = γ ∧
      (Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t = γ • t ∧
      (∀ v : Fin (4 ^ s) → ℝ, (∑ i : Fin (4 ^ s), (v i) ^ 2 = 1) →
        dotProduct v ((Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ v) ≤ γ) ∧
      (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * Uᵀ =
        (γ / (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) • Uᵀ ∧
      (∀ U' : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin (4 ^ s)) ℝ, U' * U'ᵀ = 1 →
        (U' * (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
          Matrix.diagonal t) * U'ᵀ).trace ≤ γ) ∧
      ∀ i : Fin (4 ^ s),
        (Uᵀ * ((γ / (((2 ^ (2 * s) - 1) / 3 : ℕ) : ℝ)) •
            (1 : Matrix (Fin ((2 ^ (2 * s) - 1) / 3)) (Fin ((2 ^ (2 * s) - 1) / 3)) ℝ)) *
          U) i i = γ * (t i) ^ 2 := by
  let m : ℕ := (2 ^ (2 * s) - 1) / 3
  let k : ℕ := 2 ^ (s - 1) * (2 ^ s - 1)
  let l : ℕ := 2 ^ (s - 1) * (2 ^ s + 1)
  have hm : 1 < m := one_lt_hyperbolic_dim hs
  have hmk : m ≤ k := hyperbolic_dim_le_k s
  have hml : m ≤ l := hyperbolic_dim_le_l s
  have hkl : k + l = 4 ^ s := hyperbolic_card_add_eq (by omega)
  obtain ⟨V, W, A₁, a₁, A₂, a₂, hV, hW, hμ⟩ := exists_muetf_hyperbolic_family hs
  let θ : ℝ := muetfOptimalAngle m k l
  have hθ_mem := muetfOptimalAngle_mem_Icc hm hmk hml
  have hθ := cos_two_mul_muetfOptimalAngle hm hmk hml
  let t₀ : Fin (k + l) → ℝ := muetfTestVec k l θ
  let U₀ : Matrix (Fin m) (Fin (k + l)) ℝ := muetfTestMatrix V W θ
  let e : Fin (k + l) ≃ Fin (4 ^ s) := finCongr hkl
  let t : Fin (4 ^ s) → ℝ := fun i ↦ t₀ (e.symm i)
  let U : Matrix (Fin m) (Fin (4 ^ s)) ℝ := Matrix.of fun r i ↦ U₀ r (e.symm i)
  obtain ⟨_, hUU, ht_sum, hobj, habs_t, heig_U, hdiag_U, hquad_v, htr_U'⟩ :=
    reindex_test_pair e t₀ U₀
  have hγ_eq : muetfLowerBound m k l =
      (((2 : ℝ) ^ (2 * s) - 1) / ((2 : ℝ) ^ (3 * s) - 3 * (2 : ℝ) ^ (s - 1) + 1)) *
        (((2 : ℝ) ^ (2 * s - 1) + (2 : ℝ) ^ s - 1) / 3 +
          (2 : ℝ) ^ (s - 1) * Real.sqrt (m : ℝ)) :=
    muetfLowerBound_hyperbolic_eq hs
  have h1 := muetfTest_abs_gram_mulVec hm hV hW hμ hθ_mem hθ
  have h2 := muetfTest_sign_eigen hm hV hW hμ hθ_mem hθ
  refine ⟨t, U, muetfLowerBound m k l, hγ_eq,
    fun i ↦ muetfTestVec_nonneg hθ_mem (e.symm i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht_sum]; exact sum_sq_muetfTestVec (by omega) (by omega) θ
  · rw [hUU]; exact muetfTestMatrix_mul_transpose hm.le hV hW θ
  · rw [hobj]; exact chalmersLewickiObjective_muetfTest_optimal hm hV hW hμ
  · ext i
    rw [habs_t i, h1, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
  · intro v hv
    obtain ⟨hv₀_sum, hv_quad⟩ := hquad_v v
    rw [hv_quad]
    exact muetfTest_abs_gram_le hm hV hW hμ hθ_mem hθ (fun p ↦ v (e p)) (hv₀_sum.trans hv)
  · ext i r
    rw [heig_U i r, h2]
    rfl
  · intro U' hU'
    obtain ⟨hU'₀_row, hU'_tr⟩ := htr_U' U'
    rw [hU'_tr]
    exact muetfTest_sign_trace_le hm hV hW hμ hθ_mem hθ
      (Matrix.of fun r p ↦ U' r (e p)) (hU'₀_row.trans hU')
  · intro i
    rw [hdiag_U (muetfLowerBound m k l / (m : ℝ)) i]
    exact muetfTest_diagonal_eigen_diag_eq hm hV hW hμ hθ_mem hθ (e.symm i)

end NecessaryOptimality

/-! ### The fifth maximal projection constant (`s = 2`, `m = 5`, `n = 16`) -/

section FifthProjectionConstant

/-- Exact evaluation `etfProjectionBound 5 6 = 5 / 3`. -/
theorem etfProjectionBound_five_six : etfProjectionBound 5 6 = 5 / 3 := by
  have h := etfProjectionBound_hyperbolic_k (s := 2) (by omega)
  norm_num at h
  exact h

/-- Exact evaluation `etfProjectionBound 5 10 = 2`. -/
theorem etfProjectionBound_five_ten : etfProjectionBound 5 10 = 2 := by
  have h := etfProjectionBound_hyperbolic_l (s := 2) (by omega)
  norm_num at h
  exact h

/-- Exact evaluation `muetfLowerBound 5 6 10 = 5 * (11 + 6 * √5) / 59`. -/
theorem muetfLowerBound_five_six_ten :
    muetfLowerBound 5 6 10 = 5 * (11 + 6 * Real.sqrt 5) / 59 := by
  have h := muetfLowerBound_hyperbolic_eq (s := 2) (by omega)
  norm_num at h
  linarith

/-- Lower bound `5 * (11 + 6 * √5) / 59 ≤ NormedSpace.maxRelProjConst 5 16`. -/
theorem fifth_maxRelProjConst_sixteen_ge :
    (5 : ℝ) * (11 + 6 * Real.sqrt 5) / 59 ≤ NormedSpace.maxRelProjConst 5 16 := by
  obtain ⟨V, W, A₁, a₁, A₂, a₂, hV, hW, hμ⟩ := exists_unit_muetf_five_six_ten
  have hlb := muetfLowerBound_le_maxRelProjConst (by omega : 1 < 5) hV hW hμ
  rw [muetfLowerBound_five_six_ten] at hlb
  simpa using hlb

/-- Lower bound chain for the fifth maximal projection constant:
`5 * (11 + 6 * √5) / 59 ≤ λ(5, 16) ≤ λ(5)`. -/
theorem fifth_maxProjConst_ge :
    (5 : ℝ) * (11 + 6 * Real.sqrt 5) / 59 ≤ NormedSpace.maxRelProjConst 5 16 ∧
      NormedSpace.maxRelProjConst 5 16 ≤ NormedSpace.maxProjConst 5 :=
  ⟨fifth_maxRelProjConst_sixteen_ge, NormedSpace.maxRelProjConst_le_maxProjConst (by decide)⟩

/-- Headline lower bound `5 * (11 + 6 * √5) / 59 ≤ NormedSpace.maxProjConst 5`. -/
theorem five_mul_eleven_add_six_sqrt_five_div_59_le_maxProjConst_five :
    (5 : ℝ) * (11 + 6 * Real.sqrt 5) / 59 ≤ NormedSpace.maxProjConst 5 :=
  fifth_maxProjConst_ge.1.trans fifth_maxProjConst_ge.2

/-- Decimal enclosure `2.069185 < 5 * (11 + 6 * √5) / 59 < 2.069195` justifying `≈ 2.06919`. -/
theorem fifthLowerBound_approx :
    (2.069185 : ℝ) < 5 * (11 + 6 * Real.sqrt 5) / 59 ∧
      5 * (11 + 6 * Real.sqrt 5) / 59 < 2.069195 := by
  have hlo : (2.236067 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 5 < (2.236068 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Strict Kadec–Snobar gap at `m = 5`: `5 * (11 + 6 * √5) / 59 < √5`. -/
theorem five_mul_eleven_add_six_sqrt_five_div_59_lt_sqrt_five :
    (5 : ℝ) * (11 + 6 * Real.sqrt 5) / 59 < Real.sqrt 5 := by
  have h : (55 : ℝ) < 29 * Real.sqrt 5 := by
    have hsq : ((55 : ℝ) / 29) ^ 2 < 5 := by norm_num
    linarith [Real.lt_sqrt_of_sq_lt hsq]
  linarith

/-- **Fifth maximal projection constant conjecture** (open problem formulated as a `Prop` in Lean
with standard axioms): the maximal real absolute projection constant of `5`-dimensional normed
spaces equals `5 * (11 + 6 * √5) / 59`. -/
def FifthMaximalProjectionConstantConjecture : Prop :=
  NormedSpace.maxProjConst 5 = 5 * (11 + 6 * Real.sqrt 5) / 59

/-- Defining equation for `FifthMaximalProjectionConstantConjecture`. -/
theorem fifthMaximalProjectionConstantConjecture_def :
    FifthMaximalProjectionConstantConjecture =
      (NormedSpace.maxProjConst 5 = 5 * (11 + 6 * Real.sqrt 5) / 59) := by
  rfl

/-- Logical equivalence unfolding `FifthMaximalProjectionConstantConjecture`. -/
theorem fifthMaximalProjectionConstantConjecture_iff :
    FifthMaximalProjectionConstantConjecture ↔
      NormedSpace.maxProjConst 5 = 5 * (11 + 6 * Real.sqrt 5) / 59 := by
  exact Iff.rfl

/-- Unconditional reduction of `FifthMaximalProjectionConstantConjecture` to the upper bound
`NormedSpace.maxProjConst 5 ≤ 5 * (11 + 6 * √5) / 59`. -/
theorem fifthMaximalProjectionConstantConjecture_iff_le :
    FifthMaximalProjectionConstantConjecture ↔
      NormedSpace.maxProjConst 5 ≤ 5 * (11 + 6 * Real.sqrt 5) / 59 :=
  ⟨fun h ↦ h.le,
    fun h ↦ le_antisymm h
      five_mul_eleven_add_six_sqrt_five_div_59_le_maxProjConst_five⟩

/-- Conditional consequence of `FifthMaximalProjectionConstantConjecture`: for every `n ≥ 16`,
`NormedSpace.maxRelProjConst 5 n = 5 * (11 + 6 * √5) / 59`. -/
theorem maxRelProjConst_five_eq_of_conjecture
    (h : FifthMaximalProjectionConstantConjecture) {n : ℕ} (hn : 16 ≤ n) :
    NormedSpace.maxRelProjConst 5 n = 5 * (11 + 6 * Real.sqrt 5) / 59 := by
  have hle : NormedSpace.maxRelProjConst 5 n ≤ 5 * (11 + 6 * Real.sqrt 5) / 59 :=
    (NormedSpace.maxRelProjConst_le_maxProjConst (by omega)).trans_eq
      (fifthMaximalProjectionConstantConjecture_iff.mp h)
  have hge : 5 * (11 + 6 * Real.sqrt 5) / 59 ≤ NormedSpace.maxRelProjConst 5 n :=
    fifth_maxRelProjConst_sixteen_ge.trans
      (NormedSpace.maxRelProjConst_mono (by decide) hn)
  exact le_antisymm hle hge

end FifthProjectionConstant

/-! ### Taylor unitary two-graph `(21, 126)` ETF and unconditional separation at `s = 3` -/

section TwentyOneDimensionalComparison

private abbrev F25 : Type := ZMod 5 × ZMod 5
private abbrev UnitalAff : Type := ZMod 5 × ZMod 5 × ZMod 5
private abbrev UnitalIdx : Type := Option UnitalAff
private def f25Mul (x y : F25) : F25 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def f25Conj (x : F25) : F25 := (x.1, -x.2)
private def f25Norm (x : F25) : ZMod 5 := x.1 ^ 2 - 2 * x.2 ^ 2
private def f25Inv (x : F25) : F25 := ((f25Norm x) ^ 3 * x.1, -((f25Norm x) ^ 3 * x.2))
private def f25Chi (x : F25) : ℤ :=
  if x = (0, 0) then 0 else if (f25Norm x) ^ 2 = 1 then 1 else -1
private def unitalA (p : UnitalAff) : F25 := (2 * (p.2.1 ^ 2 - 2 * p.2.2 ^ 2), p.1)
private def unitalB (p : UnitalAff) : F25 := (p.2.1, p.2.2)
private def unitalHerm (p q : UnitalAff) : F25 :=
  unitalA p + f25Conj (unitalA q) + f25Mul (unitalB p) (f25Conj (unitalB q))
private def taylorSeidelEntry : UnitalIdx → UnitalIdx → ℤ
  | none, none => 0
  | none, some _ | some _, none => 1
  | some p, some q => if p = q then 0 else f25Chi (unitalHerm p q)
private def taylorSeidelInt : Matrix UnitalIdx UnitalIdx ℤ := Matrix.of taylorSeidelEntry
private def unitalHeisAct (p₀ p : UnitalAff) : UnitalAff :=
  ((unitalA p - f25Mul (f25Conj (unitalB p₀)) (unitalB p) + unitalA p₀).2,
    (unitalB p + unitalB p₀).1, (unitalB p + unitalB p₀).2)
private def unitalHeisInv (p₀ : UnitalAff) : UnitalAff :=
  ((-(unitalA p₀) - f25Mul (f25Conj (unitalB p₀)) (-unitalB p₀)).2, -p₀.2.1, -p₀.2.2)

private lemma unitalHeisAct_inv (p₀ p : UnitalAff) :
    unitalHeisAct (unitalHeisInv p₀) (unitalHeisAct p₀ p) = p ∧
      unitalHeisAct p₀ (unitalHeisAct (unitalHeisInv p₀) p) = p := by
  rcases p₀ with ⟨u₀, v₀, w₀⟩; rcases p with ⟨u, v, w⟩
  constructor <;> ext <;> simp only [unitalHeisAct, unitalHeisInv, unitalA, unitalB, f25Mul,
    f25Conj, Prod.fst_add, Prod.snd_add, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> ring

private def unitalHeisEquiv (p₀ : UnitalAff) : UnitalIdx ≃ UnitalIdx :=
  Equiv.optionCongr ⟨unitalHeisAct p₀, unitalHeisAct (unitalHeisInv p₀),
    fun p ↦ (unitalHeisAct_inv p₀ p).1, fun p ↦ (unitalHeisAct_inv p₀ p).2⟩

private lemma unitalHeisAct_origin (p₀ : UnitalAff) : unitalHeisAct p₀ (0, 0, 0) = p₀ := by
  rcases p₀ with ⟨u₀, v₀, w₀⟩
  ext <;> simp only [unitalHeisAct, unitalA, unitalB, f25Mul, f25Conj,
    Prod.fst_add, Prod.snd_add, Prod.snd_sub] <;> ring

private lemma unitalHerm_heisAct (p₀ p q : UnitalAff) :
    unitalHerm (unitalHeisAct p₀ p) (unitalHeisAct p₀ q) = unitalHerm p q := by
  rcases p₀ with ⟨u₀, v₀, w₀⟩; rcases p with ⟨u₁, v₁, w₁⟩; rcases q with ⟨u₂, v₂, w₂⟩
  have hchar : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  ext <;> simp only [unitalHerm, unitalHeisAct, unitalA, unitalB, f25Mul, f25Conj,
    Prod.fst_add, Prod.snd_add, Prod.snd_sub]
  · linear_combination (v₁ * v₀ + v₀ * v₂ + v₀ ^ 2 - 2 * w₁ * w₀ - 2 * w₀ * w₂ - 2 * w₀ ^ 2) * hchar
  · ring

private lemma taylorSeidelEntry_heisEquiv (p₀ : UnitalAff) (x y : UnitalIdx) :
    taylorSeidelEntry (unitalHeisEquiv p₀ x) (unitalHeisEquiv p₀ y) = taylorSeidelEntry x y := by
  cases x <;> cases y <;> try rfl
  rename_i p q
  have hinj : (unitalHeisAct p₀ p = unitalHeisAct p₀ q) ↔ (p = q) :=
    ⟨fun h ↦ by
      simpa [(unitalHeisAct_inv p₀ p).1, (unitalHeisAct_inv p₀ q).1] using
        congrArg (unitalHeisAct (unitalHeisInv p₀)) h, congrArg _⟩
  simp only [unitalHeisEquiv, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk,
    taylorSeidelEntry, hinj, unitalHerm_heisAct]

private def unitalDiagAct (lam : F25) (p : UnitalAff) : UnitalAff :=
  (f25Norm lam * p.1, (f25Mul (f25Conj lam) (unitalB p)).1, (f25Mul (f25Conj lam) (unitalB p)).2)

private lemma f25_props :
    (∀ x : F25, x ≠ (0, 0) →
      f25Norm (f25Inv x) * f25Norm x = 1 ∧ f25Norm x * f25Norm (f25Inv x) = 1 ∧
      f25Mul (f25Conj (f25Inv x)) (f25Conj x) = (1, 0) ∧
      f25Mul (f25Conj x) (f25Conj (f25Inv x)) = (1, 0) ∧ f25Conj (f25Inv x) ≠ (0, 0) ∧
      f25Mul (f25Conj (f25Conj (f25Inv x))) x = (1, 0)) ∧
    (∀ lam z : F25, lam ≠ (0, 0) →
      f25Chi (f25Norm lam * z.1, f25Norm lam * z.2) = f25Chi z) ∧
    (∀ u : ZMod 5, u ≠ 0 → ∃ lam : F25, lam ≠ (0, 0) ∧ f25Norm lam * u = 1) := by decide

private lemma unitalDiagAct_mul (l₁ l₂ : F25) (p : UnitalAff)
    (hn : f25Norm l₁ * f25Norm l₂ = 1) (hm : f25Mul (f25Conj l₁) (f25Conj l₂) = (1, 0)) :
    unitalDiagAct l₁ (unitalDiagAct l₂ p) = p := by
  rcases p with ⟨u, v, w⟩
  have hb : f25Mul (f25Conj l₁) (f25Mul (f25Conj l₂) (v, w)) = (v, w) := by
    have hassoc : f25Mul (f25Conj l₁) (f25Mul (f25Conj l₂) (v, w)) =
        f25Mul (f25Mul (f25Conj l₁) (f25Conj l₂)) (v, w) := by
      rcases l₁ with ⟨a₁, b₁⟩; rcases l₂ with ⟨a₂, b₂⟩; ext <;> simp [f25Mul, f25Conj] <;> ring
    rw [hassoc, hm]; ext <;> simp [f25Mul]
  dsimp only [unitalDiagAct, unitalB]; rw [Prod.mk.eta, hb, ← mul_assoc, hn, one_mul]

private def unitalDiagEquiv (lam : F25) (hlam : lam ≠ (0, 0)) : UnitalIdx ≃ UnitalIdx :=
  Equiv.optionCongr ⟨unitalDiagAct lam, unitalDiagAct (f25Inv lam),
    fun p ↦ unitalDiagAct_mul _ _ p (f25_props.1 lam hlam).1 (f25_props.1 lam hlam).2.2.1,
    fun p ↦ unitalDiagAct_mul _ _ p (f25_props.1 lam hlam).2.1 (f25_props.1 lam hlam).2.2.2.1⟩

private lemma unitalHerm_diagAct (lam : F25) (p q : UnitalAff) :
    unitalHerm (unitalDiagAct lam p) (unitalDiagAct lam q) =
      (f25Norm lam * (unitalHerm p q).1, f25Norm lam * (unitalHerm p q).2) := by
  rcases lam with ⟨c, d⟩; rcases p with ⟨u₁, v₁, w₁⟩; rcases q with ⟨u₂, v₂, w₂⟩
  ext <;> simp only [unitalHerm, unitalDiagAct, unitalA, unitalB, f25Norm, f25Mul, f25Conj,
    Prod.fst_add, Prod.snd_add] <;> ring

private lemma taylorSeidelEntry_diagEquiv (lam : F25) (hlam : lam ≠ (0, 0)) (x y : UnitalIdx) :
    taylorSeidelEntry (unitalDiagEquiv lam hlam x) (unitalDiagEquiv lam hlam y) =
      taylorSeidelEntry x y := by
  cases x <;> cases y <;> try rfl
  rename_i p q
  have hinj : (unitalDiagAct lam p = unitalDiagAct lam q) ↔ (p = q) :=
    ⟨fun h ↦ by
      have hL := fun r ↦ unitalDiagAct_mul _ _ r
        (f25_props.1 lam hlam).1 (f25_props.1 lam hlam).2.2.1
      simpa [hL p, hL q] using congrArg (unitalDiagAct (f25Inv lam)) h, congrArg _⟩
  simp only [unitalDiagEquiv, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk,
    taylorSeidelEntry, hinj, unitalHerm_diagAct, f25_props.2.1 lam _ hlam]

private lemma unitalDiagAct_origin (lam : F25) : unitalDiagAct lam (0, 0, 0) = (0, 0, 0) := by
  ext <;> simp [unitalDiagAct, unitalB, f25Mul]

private lemma unital_orbit_rep (p : UnitalAff) (hp : p ≠ (0, 0, 0)) :
    ∃ lam : F25, ∃ _ : lam ≠ (0, 0),
      unitalDiagAct lam p = (1, 0, 0) ∨ ∃ u : ZMod 5, unitalDiagAct lam p = (u, 1, 0) := by
  rcases p with ⟨u, v, w⟩
  by_cases hvw : (v, w) = ((0, 0) : F25)
  · rcases Prod.mk.inj hvw with ⟨rfl, rfl⟩
    obtain ⟨lam, hlam, hnu⟩ := f25_props.2.2 u (fun h ↦ hp (by simp [h]))
    exact ⟨lam, hlam, Or.inl (by ext <;> simp [unitalDiagAct, unitalB, f25Mul, hnu])⟩
  · refine ⟨f25Conj (f25Inv (v, w)), (f25_props.1 (v, w) hvw).2.2.2.2.1,
      Or.inr ⟨f25Norm (f25Conj (f25Inv (v, w))) * u, ?_⟩⟩
    simp only [unitalDiagAct, unitalB, (f25_props.1 (v, w) hvw).2.2.2.2.2]

private lemma taylorSeidelEntry_symm (x y : UnitalIdx) :
    taylorSeidelEntry x y = taylorSeidelEntry y x := by
  have hchi_conj : ∀ z : F25, f25Chi (f25Conj z) = f25Chi z := by decide
  cases x with
  | none => cases y <;> rfl
  | some p => cases y with
    | none => rfl
    | some q =>
      simp only [taylorSeidelEntry]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hherm : unitalHerm q p = f25Conj (unitalHerm p q) := by
          rcases p with ⟨u₁, v₁, w₁⟩; rcases q with ⟨u₂, v₂, w₂⟩
          ext <;> simp [unitalHerm, unitalA, unitalB, f25Mul, f25Conj] <;> ring
        simp [hpq, Ne.symm hpq, hherm, hchi_conj]

private lemma taylorSeidelEntry_diag (x : UnitalIdx) : taylorSeidelEntry x x = 0 := by
  cases x <;> simp [taylorSeidelEntry]

private lemma taylorSeidelEntry_sq_of_ne {x y : UnitalIdx} (hxy : x ≠ y) :
    (taylorSeidelEntry x y) ^ 2 = 1 := by
  have hherm0 : ∀ (u v w : ZMod 5), (u, v, w) ≠ (0, 0, 0) →
      unitalHerm (u, v, w) (0, 0, 0) ≠ (0, 0) := by decide
  cases x with
  | none => cases y with | none => exact absurd rfl hxy | some _ => rfl
  | some p => cases y with
    | none => rfl
    | some q =>
      have hpq : p ≠ q := fun h ↦ hxy (congrArg some h)
      let r := unitalHeisAct (unitalHeisInv q) p
      have hr : r ≠ (0, 0, 0) := fun h ↦ hpq <| by
        simpa [r, (unitalHeisAct_inv q p).2, unitalHeisAct_origin] using
          congrArg (unitalHeisAct q) h
      have heq := unitalHerm_heisAct q r (0, 0, 0)
      simp only [r, (unitalHeisAct_inv q p).2, unitalHeisAct_origin] at heq
      have hne : unitalHerm p q ≠ (0, 0) := heq ▸ hherm0 r.1 r.2.1 r.2.2 hr
      simp only [taylorSeidelEntry, hpq, ite_false, f25Chi, hne]; split_ifs <;> norm_num

private lemma taylorSeidelInt_mul_self_congr (σ : UnitalIdx ≃ UnitalIdx)
    (hS : ∀ x y, taylorSeidelEntry (σ x) (σ y) = taylorSeidelEntry x y) (x y : UnitalIdx) :
    (taylorSeidelInt * taylorSeidelInt) (σ x) (σ y) = (taylorSeidelInt * taylorSeidelInt) x y := by
  simp only [taylorSeidelInt, Matrix.mul_apply, Matrix.of_apply]; rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [hS x z, hS z y]

private def taylorRowDot (x : UnitalIdx) : ℤ :=
  taylorSeidelEntry x none * taylorSeidelEntry none (some (0, 0, 0)) +
    ∑ u : ZMod 5, ∑ v : ZMod 5, ∑ w : ZMod 5,
      taylorSeidelEntry x (some (u, v, w)) * taylorSeidelEntry (some (u, v, w)) (some (0, 0, 0))

private lemma taylorSeidelInt_apply_origin (x : UnitalIdx) :
    (taylorSeidelInt * taylorSeidelInt) x (some (0, 0, 0)) = taylorRowDot x := by
  simp [taylorSeidelInt, Matrix.mul_apply, taylorRowDot, Fintype.sum_option, Fintype.sum_prod_type]

private lemma taylorRowDot_orbit_checks :
    taylorRowDot none = 20 * taylorSeidelEntry none (some (0, 0, 0)) ∧
    taylorRowDot (some (1, 0, 0)) = 20 * taylorSeidelEntry (some (1, 0, 0)) (some (0, 0, 0)) ∧
    ∀ u : ZMod 5, taylorRowDot (some (u, 1, 0)) =
      20 * taylorSeidelEntry (some (u, 1, 0)) (some (0, 0, 0)) := by decide

private lemma card_unitalIdx : Fintype.card UnitalIdx = 126 := by simp [UnitalIdx, UnitalAff]

private lemma taylorSeidelInt_sq_eq :
    taylorSeidelInt * taylorSeidelInt =
      (20 : ℤ) • taylorSeidelInt + (125 : ℤ) • (1 : Matrix UnitalIdx UnitalIdx ℤ) := by
  obtain ⟨hnone, h100, hu10⟩ := taylorRowDot_orbit_checks
  have h10 (p : UnitalAff) : (taylorSeidelInt * taylorSeidelInt) none (some p) =
      20 * taylorSeidelEntry none (some p) := by
    have heq := taylorSeidelInt_mul_self_congr (unitalHeisEquiv p)
      (taylorSeidelEntry_heisEquiv p) none (some (0, 0, 0))
    have hS := taylorSeidelEntry_heisEquiv p none (some (0, 0, 0))
    simp only [unitalHeisEquiv, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
      Equiv.coe_fn_mk, unitalHeisAct_origin] at heq hS
    rw [heq, hS, taylorSeidelInt_apply_origin, hnone]
  ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
      mul_one, taylorSeidelInt, Matrix.mul_apply, Matrix.of_apply, taylorSeidelEntry_diag,
      mul_zero, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), taylorSeidelEntry_diag, mul_zero, zero_add]
    have h1 : ∀ z ∈ Finset.univ.erase x, taylorSeidelEntry x z * taylorSeidelEntry z x = 1 :=
      fun z hz ↦ by rw [taylorSeidelEntry_symm z x, ← sq,
        taylorSeidelEntry_sq_of_ne (Ne.symm (Finset.ne_of_mem_erase hz))]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, card_unitalIdx]; rfl
  · have hrhs : ((20 : ℤ) • taylorSeidelInt + (125 : ℤ) • (1 : Matrix UnitalIdx UnitalIdx ℤ)) x y =
        20 * taylorSeidelEntry x y := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hxy, ite_false,
        smul_eq_mul, mul_zero, add_zero, taylorSeidelInt, Matrix.of_apply]
    rw [hrhs]; cases x with
    | none => cases y with | none => exact absurd rfl hxy | some q => exact h10 q
    | some p => cases y with
      | none =>
        have hsym : (taylorSeidelInt * taylorSeidelInt) (some p) none =
            (taylorSeidelInt * taylorSeidelInt) none (some p) := by
          simp only [taylorSeidelInt, Matrix.mul_apply, Matrix.of_apply]
          exact Finset.sum_congr rfl fun z _ ↦ by
            rw [taylorSeidelEntry_symm (some p) z, taylorSeidelEntry_symm z none, mul_comm]
        rw [hsym, taylorSeidelEntry_symm (some p) none, h10 p]
      | some q =>
        let r := unitalHeisAct (unitalHeisInv q) p
        have hr0 : r ≠ (0, 0, 0) := fun hr ↦ hxy <| congrArg some <| by
          simpa [r, (unitalHeisAct_inv q p).2, unitalHeisAct_origin] using
            congrArg (unitalHeisAct q) hr
        have hheis := taylorSeidelInt_mul_self_congr (unitalHeisEquiv q)
          (taylorSeidelEntry_heisEquiv q) (some r) (some (0, 0, 0))
        have hheisS := taylorSeidelEntry_heisEquiv q (some r) (some (0, 0, 0))
        simp only [unitalHeisEquiv, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk,
          (unitalHeisAct_inv q p).2, unitalHeisAct_origin, r] at hheis hheisS
        obtain ⟨lam, hlam, hrep⟩ := unital_orbit_rep r hr0
        have hdiag := taylorSeidelInt_mul_self_congr (unitalDiagEquiv lam hlam)
          (taylorSeidelEntry_diagEquiv lam hlam) (some r) (some (0, 0, 0))
        have hdiagS := taylorSeidelEntry_diagEquiv lam hlam (some r) (some (0, 0, 0))
        simp only [unitalDiagEquiv, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_fn_mk,
          unitalDiagAct_origin] at hdiag hdiagS
        rw [hheis, hheisS, ← hdiag, ← hdiagS]
        rcases hrep with h1 | ⟨u, hu⟩
        · rw [h1, taylorSeidelInt_apply_origin, h100]
        · rw [hu, taylorSeidelInt_apply_origin, hu10 u]

/-- **Unconditional existence of a real `(21, 126)` unit-norm equiangular tight frame**,
constructed explicitly via the Taylor unitary two-graph on the `126` isotropic `1`-spaces of the
Hermitian unital over `𝔽_25`. -/
theorem exists_unit_isETF_21_126 :
    ∃ (V : Matrix (Fin 21) (Fin 126) ℝ) (A a : ℝ), Matrix.IsETF V A 1 a := by
  classical
  let S : Matrix UnitalIdx UnitalIdx ℝ := taylorSeidelInt.map (Int.cast : ℤ → ℝ)
  let G : Matrix UnitalIdx UnitalIdx ℝ := (1 / 5 : ℝ) • (S + (5 : ℝ) • 1)
  have hS_symm : Sᵀ = S := by ext x y; simp [S, taylorSeidelInt, taylorSeidelEntry_symm y x]
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [G, Matrix.transpose_smul, Matrix.transpose_add, hS_symm]
  have hS_sq : S * S = (20 : ℝ) • S + (125 : ℝ) • (1 : Matrix UnitalIdx UnitalIdx ℝ) := by
    ext x y; have hxy := congrFun (congrFun taylorSeidelInt_sq_eq x) y
    rw [show (S * S) x y = ((taylorSeidelInt * taylorSeidelInt) x y : ℝ) by
      simp [S, Matrix.mul_apply], hxy]
    simp only [S, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    by_cases h : x = y <;> simp [h]
  have hG_idem : G * G = (6 : ℝ) • G := by
    have hexp : G * G = (1 / 25 : ℝ) • (S * S + ((5 : ℝ) • S + ((5 : ℝ) • S +
        ((5 : ℝ) • (1 : Matrix UnitalIdx UnitalIdx ℝ)) *
          ((5 : ℝ) • (1 : Matrix UnitalIdx UnitalIdx ℝ))))) := by
      dsimp only [G]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_assoc]
      norm_num
    rw [hexp, hS_sq]; ext x y
    simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_eq_mul]; ring
  have hG_diag (x : UnitalIdx) : G x x = 1 := by
    simp [G, S, taylorSeidelInt, taylorSeidelEntry_diag]
  have hG_off {x y : UnitalIdx} (hxy : x ≠ y) : |G x y| = 1 / 5 := by
    have hsq : (S x y) ^ 2 = 1 := by
      dsimp [S, taylorSeidelInt]; exact_mod_cast taylorSeidelEntry_sq_of_ne hxy
    have hSxy : |S x y| = 1 := (sq_eq_one_iff.mp hsq).elim (by simp +contextual)
      (by simp +contextual)
    simp only [G, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hxy, ite_false,
      smul_eq_mul, mul_zero, add_zero, abs_mul, hSxy, mul_one]; norm_num
  have heig_dich (j : UnitalIdx) : hG_herm.eigenvalues j = 0 ∨ hG_herm.eigenvalues j = 6 := by
    let v := hG_herm.eigenvectorBasis j
    have hv1 : G *ᵥ ⇑v = (hG_herm.eigenvalues j) • ⇑v := hG_herm.mulVec_eigenvectorBasis j
    have hdiff : ((hG_herm.eigenvalues j) ^ 2 - 6 * hG_herm.eigenvalues j) •
        (⇑v : UnitalIdx → ℝ) = 0 := by
      rw [sub_smul, show ((hG_herm.eigenvalues j) ^ 2 : ℝ) • (⇑v : UnitalIdx → ℝ) =
        (G * G) *ᵥ ⇑v by rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, sq],
        hG_idem, Matrix.smul_mulVec, hv1, smul_smul, sub_self]
    have hvne : (⇑v : UnitalIdx → ℝ) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : ‖v‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.1 j
      rwa [show v = 0 from PiLp.ext fun k ↦ congrFun h0 k, norm_zero] at h1
    exact (mul_eq_zero.mp (show hG_herm.eigenvalues j * (hG_herm.eigenvalues j - 6) = 0 by
      linarith [(smul_eq_zero.mp hdiff).resolve_right hvne])).imp id sub_eq_zero.mp
  let E : Finset UnitalIdx := Finset.univ.filter fun j ↦ hG_herm.eigenvalues j = 6
  have hsum_eigs : ∑ j : UnitalIdx, hG_herm.eigenvalues j = (E.card : ℝ) * 6 := by
    have hite (j : UnitalIdx) : hG_herm.eigenvalues j = if j ∈ E then 6 else 0 := by
      rcases heig_dich j with h | h <;> simp [E, h]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hEcard : E.card = 21 := by
    have htr_eigs : (126 : ℝ) = ∑ j : UnitalIdx, hG_herm.eigenvalues j := by
      simpa [Matrix.trace, hG_diag] using hG_herm.trace_eq_sum_eigenvalues
    exact Nat.cast_injective (R := ℝ) (by norm_num; linarith)
  let eRow : Fin 21 ≃ E := (Fintype.equivFinOfCardEq (by simp [hEcard])).symm
  let eCol : Fin 126 ≃ UnitalIdx := (Fintype.equivFinOfCardEq card_unitalIdx).symm
  let U : Matrix.unitaryGroup UnitalIdx ℝ := hG_herm.eigenvectorUnitary
  let V : Matrix (Fin 21) (Fin 126) ℝ :=
    Matrix.of fun k j ↦ Real.sqrt 6 * (U.1ᵀ) (eRow k).1 (eCol j)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hU_unit : U.1ᵀ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hV_tight : V * Vᵀ = (6 : ℝ) • (1 : Matrix (Fin 21) (Fin 21) ℝ) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm (j : Fin 126) : V k₁ j * (Vᵀ) j k₂ =
        6 * ((U.1ᵀ) (eRow k₁).1 (eCol j) * U.1 (eCol j) (eRow k₂).1) := by
      simp only [V, Matrix.transpose_apply, Matrix.of_apply]; linear_combination
        (U.1 (eCol j) (eRow k₁).1 * U.1 (eCol j) (eRow k₂).1) * hsq6
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Equiv.sum_comp eCol fun x ↦ (U.1ᵀ) (eRow k₁).1 x * U.1 x (eRow k₂).1]
    have hU_entry := congrFun (congrFun hU_unit (eRow k₁).1) (eRow k₂).1
    rw [Matrix.mul_apply] at hU_entry; rw [hU_entry]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk, show (eRow k₁).1 ≠ (eRow k₂).1 from fun h ↦ hk (eRow.injective (Subtype.ext h))]
  have hV_gram (j₁ j₂ : Fin 126) : (Vᵀ * V) j₁ j₂ = G (eCol j₁) (eCol j₂) := by
    have hspec : G = U.1 * Matrix.diagonal hG_herm.eigenvalues * U.1ᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hG_herm.spectral_theorem
    rw [Matrix.mul_apply]
    have hlhs : ∑ k : Fin 21, (Vᵀ) j₁ k * V k j₂ =
        ∑ s ∈ E, U.1 (eCol j₁) s * (6 * (U.1ᵀ) s (eCol j₂)) := by
      have hterm (k : Fin 21) : (Vᵀ) j₁ k * V k j₂ =
          U.1 (eCol j₁) (eRow k).1 * (6 * (U.1ᵀ) (eRow k).1 (eCol j₂)) := by
        simp only [V, Matrix.transpose_apply, Matrix.of_apply]; linear_combination
          (U.1 (eCol j₁) (eRow k).1 * U.1 (eCol j₂) (eRow k).1) * hsq6
      simp_rw [hterm, ← Finset.sum_attach E]
      exact Equiv.sum_comp eRow fun s : E ↦ U.1 (eCol j₁) s.1 * (6 * (U.1ᵀ) s.1 (eCol j₂))
    have hrhs : G (eCol j₁) (eCol j₂) =
        ∑ s : UnitalIdx, U.1 (eCol j₁) s * (hG_herm.eigenvalues s * (U.1ᵀ) s (eCol j₂)) := by
      rw [congrFun (congrFun hspec (eCol j₁)) (eCol j₂), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.mul_diagonal]; simp [mul_assoc]
    rw [hlhs, hrhs, ← Finset.sum_subset (Finset.subset_univ E)]
    · exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    · intro s _ hsE
      simp [(heig_dich s).resolve_right fun h ↦ hsE (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)]
  refine ⟨V, 6, 1 / 5, ?_⟩
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨by norm_num, by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_tight⟩,
    zero_lt_one, by norm_num, fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hV_gram j j, hG_diag]
  · rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Real.norm_eq_abs, hV_gram j₁ j₂]; exact hG_off (eCol.injective.ne hj)

/-- Exact evaluation `muetfLowerBound 21 28 36 = 21 * (13 + 4 * √21) / 167`. -/
theorem muetfLowerBound_21_28_36 :
    muetfLowerBound 21 28 36 = 21 * (13 + 4 * Real.sqrt 21) / 167 := by
  have h := muetfLowerBound_hyperbolic_eq (s := 3) (by omega); norm_num at h; linarith

/-- Decimal enclosure `3.939 < muetfLowerBound 21 28 36 < 3.940` justifying `≈ 3.9397`. -/
theorem muetfLowerBound_21_28_36_approx :
    (3.939 : ℝ) < muetfLowerBound 21 28 36 ∧ muetfLowerBound 21 28 36 < 3.940 := by
  rw [muetfLowerBound_21_28_36]
  have hlo : (4.582 : ℝ) < Real.sqrt 21 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 21 < (4.583 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- Exact evaluation `etfProjectionBound 21 126 = 13 / 3`. -/
theorem etfProjectionBound_21_126 : etfProjectionBound 21 126 = 13 / 3 := by
  rw [etfProjectionBound_def]
  have hrad : ((((126 : ℕ) : ℝ) - 1) * (((126 : ℕ) : ℝ) - ((21 : ℕ) : ℝ))) / ((21 : ℕ) : ℝ) =
      25 ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num

/-- Unconditional exact evaluation `NormedSpace.maxRelProjConst 21 126 = 13 / 3`. -/
theorem maxRelProjConst_21_126 :
    NormedSpace.maxRelProjConst 21 126 = 13 / 3 := by
  rw [(maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF
      (by omega : 1 ≤ 21) (by omega : 21 ≤ 126)).mpr exists_unit_isETF_21_126,
    etfProjectionBound_21_126]

/-- Strict numerical lower bound `4.333 < etfProjectionBound 21 126`. -/
theorem four_point_three_three_three_lt_etfProjectionBound_21_126 :
    (4.333 : ℝ) < etfProjectionBound 21 126 := by rw [etfProjectionBound_21_126]; norm_num

/-- At `s = 3` (`m = 21`, `k = 28`, `l = 36`), the hyperbolic MUETF lower bound is strictly
smaller than the `(21, 126)` ETF projection bound `etfProjectionBound 21 126`. -/
theorem muetfLowerBound_21_28_36_lt_etfProjectionBound_21_126 :
    muetfLowerBound 21 28 36 < etfProjectionBound 21 126 :=
  muetfLowerBound_21_28_36_approx.2.trans <|
    (by norm_num : (3.940 : ℝ) < 4.333).trans
      four_point_three_three_three_lt_etfProjectionBound_21_126

/-- **Unconditional separation at `s = 3` (`m = 21`).** Because a real `(21, 126)` unit-norm
equiangular tight frame exists (`exists_unit_isETF_21_126`),
`muetfLowerBound 21 28 36 < NormedSpace.maxProjConst 21`, demonstrating unconditionally that the
hyperbolic MUETF lower bound does not coincide with `NormedSpace.maxProjConst m` in general. -/
theorem muetfLowerBound_21_28_36_lt_maxProjConst_21 :
    muetfLowerBound 21 28 36 < NormedSpace.maxProjConst 21 :=
  muetfLowerBound_21_28_36_lt_etfProjectionBound_21_126.trans_le <|
    (etfProjectionBound_21_126.trans maxRelProjConst_21_126.symm).le.trans
      (NormedSpace.maxRelProjConst_le_maxProjConst (by decide))

end TwentyOneDimensionalComparison

/-! ### Lower bounds from Section 3 Hadamard and flat real ETF examples -/

section SectionThreeExamples

/-- Lower bound
`(1 + √m) / 2 ≤ NormedSpace.maxRelProjConst m (2 * m) ≤ NormedSpace.maxProjConst m`
from pairing the canonical basis of `ℝ^m` with a normalized `m × m` Hadamard matrix (`1 < m`). -/
theorem hadamard_lowerBound_le_maxProjConst {m : ℕ} (hm : 1 < m)
    {H : Matrix (Fin m) (Fin m) ℝ}
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1) (hH : H * Hᵀ = (m : ℝ) • 1) :
    (1 + Real.sqrt m) / 2 ≤ NormedSpace.maxRelProjConst m (2 * m) ∧
      NormedSpace.maxRelProjConst m (2 * m) ≤ NormedSpace.maxProjConst m := by
  obtain ⟨hV, hW, hμ⟩ := exists_unit_muetf_of_hadamard hm.le hpm hH
  have hlb := muetfLowerBound_le_maxRelProjConst hm hV hW hμ
  rw [muetfLowerBound_self hm, ← two_mul] at hlb
  exact ⟨hlb, NormedSpace.maxRelProjConst_le_maxProjConst (by omega)⟩

/-- Lower bound
`((m : ℝ) - etfProjectionBound m l) / (2 * √m - 1 - etfProjectionBound m l) ≤`
`NormedSpace.maxRelProjConst m (m + l)` from pairing the canonical basis of `ℝ^m` with a flat real
unit-norm equiangular tight frame (`1 < m`). -/
theorem flat_etf_lowerBound_le_maxRelProjConst {m l : ℕ} (hm : 1 < m)
    {W : Matrix (Fin m) (Fin l) ℝ} {A a : ℝ} (hW : Matrix.IsETF W A 1 a)
    (hflat : ∀ i j, |W i j| = 1 / Real.sqrt m) :
    ((m : ℝ) - etfProjectionBound m l) / (2 * Real.sqrt m - 1 - etfProjectionBound m l) ≤
      NormedSpace.maxRelProjConst m (m + l) := by
  obtain ⟨hV, hμ⟩ := isMutuallyUnbiased_one_of_flat_etf hm.le hW hflat
  have hlb := muetfLowerBound_le_maxRelProjConst hm hV hW hμ
  rw [muetfLowerBound_def, etfProjectionBound_self hm.le, one_mul] at hlb
  exact hlb

/-- Exact evaluation `etfProjectionBound 6 16 = 9 / 4`. -/
theorem etfProjectionBound_six_sixteen : etfProjectionBound 6 16 = 9 / 4 := by
  rw [etfProjectionBound_def]
  have hrad : ((((16 : ℕ) : ℝ) - 1) * (((16 : ℕ) : ℝ) - ((6 : ℕ) : ℝ))) / ((6 : ℕ) : ℝ) =
      5 ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact evaluation `muetfLowerBound 6 6 16 = 15 / (8 * √6 - 13)`. -/
theorem muetfLowerBound_six_sixteen :
    muetfLowerBound 6 6 16 = 15 / (8 * Real.sqrt 6 - 13) := by
  have hden_gt : 0 < 8 * Real.sqrt 6 - 13 := by
    have hsq : ((13 : ℝ) / 8) ^ 2 < 6 := by norm_num
    have hgt := Real.lt_sqrt_of_sq_lt hsq
    linarith
  rw [muetfLowerBound_def, etfProjectionBound_self (by omega : 1 ≤ 6),
    etfProjectionBound_six_sixteen]
  norm_num
  rw [div_eq_div_iff (by linarith) hden_gt.ne']
  ring

/-- Lower bound chain
`15 / (8 * √6 - 13) ≤ NormedSpace.maxRelProjConst 6 22 ≤ NormedSpace.maxProjConst 6`
obtained from the explicit `6 × 16` flat real unit-norm equiangular tight frame. -/
theorem sixth_flat_etf_maxProjConst_ge :
    (15 : ℝ) / (8 * Real.sqrt 6 - 13) ≤ NormedSpace.maxRelProjConst 6 22 ∧
      NormedSpace.maxRelProjConst 6 22 ≤ NormedSpace.maxProjConst 6 := by
  obtain ⟨V, W, hV, hW, hμ⟩ := exists_flat_unit_muetf_six_sixteen
  have hlb := muetfLowerBound_le_maxRelProjConst (by omega : 1 < 6) hV hW hμ
  rw [muetfLowerBound_six_sixteen] at hlb
  exact ⟨by simpa using hlb, NormedSpace.maxRelProjConst_le_maxProjConst (by decide)⟩

/-- Decimal enclosure `2.2741 < 15 / (8 * √6 - 13) < 2.2742` justifying `≈ 2.2741`. -/
theorem sixth_flat_etf_lowerBound_approx :
    (2.2741 : ℝ) < 15 / (8 * Real.sqrt 6 - 13) ∧ 15 / (8 * Real.sqrt 6 - 13) < 2.2742 := by
  have hlo : (2.44948 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 6 < (2.4495 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < 8 * Real.sqrt 6 - 13 := by linarith
  refine ⟨(lt_div_iff₀ hden_pos).mpr (by linarith), (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

end SectionThreeExamples

end Papers.arxiv_2206_01596
