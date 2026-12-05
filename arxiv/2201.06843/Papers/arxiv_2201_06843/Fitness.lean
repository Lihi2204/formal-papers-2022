module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohitash Chandra, Yash Vardhan Sharma,
   "Surrogate-assisted distributed swarm optimisation for computationally expensive
   geoscientific models", arXiv:2201.06843, https://arxiv.org/abs/2201.06843, DOI:
   https://doi.org/10.1007/s10596-023-10223-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_06843.PSO

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root Mean Squared Error and Landscape Evolution Model Fitness Functions

Formalizes the surrogate prediction Root Mean Squared Error (Section 3.2.3, `main.tex:280`),
the surrogate residual decomposition `F = F_hat + e` (`main.tex:234`), the Badlands topography
and sediment fitness functions (Section 4.1, Equations (4)–(5), `main.tex:571-583`), and the
Continental-Margin 6D parameter box and true parameter vector (Table 1, `main.tex:515-536`)
of Chandra and Sharma (`arXiv:2201.06843`).

## Main definitions

- `Papers.arxiv_2201_06843.rmse`: Root Mean Squared Error (`main.tex:280`).
- `Papers.arxiv_2201_06843.topographyFitness`: Equation (4) topography fitness `F_topo`.
- `Papers.arxiv_2201_06843.sedimentFitness`: literal Equation (5) sediment fitness `F_sed`
  with denominator `T + J`.
- `Papers.arxiv_2201_06843.sedimentFitnessNormalized`: standard 2D RMSE normalization of
  Equation (5) with denominator `T * J`.
- `Papers.arxiv_2201_06843.badlandsCmBox`, `badlandsCmTrueVector`: Table 1 Continental-Margin
  parameter bounds and ground-truth parameter vector.

## Main results

- `Papers.arxiv_2201_06843.rmse_eq_norm_div_sqrt`, `rmse_triangle`, `rmse_eq_zero_iff`:
  `rmse` coincides with the scaled Euclidean `L²` metric on `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2201_06843.topographyFitness_synthetic_global_min`: exact recovery of the
  ground-truth parameter vector attains the global minimum `0` of `topographyFitness`.
- `Papers.arxiv_2201_06843.sedimentFitness_eq_mul_normalized`,
  `sedimentFitness_exceeds_constant_error_witness`: exact scaling comparison between literal
  Equation (5) (`1 / (T + J)`) and standard 2D RMSE (`1 / (T * J)`).
- `Papers.arxiv_2201_06843.badlandsCmTrueVector_strict_interior`: the Table 1 ground-truth
  parameter vector lies strictly inside the 6D Continental-Margin search box.
-/

public section

namespace Papers.arxiv_2201_06843

/-- Root Mean Squared Error between true values `truth` and predicted values `pred` across `N`
evaluations (`main.tex:280`): `RMSE = sqrt((1 / N) * ∑ i, (truth i - pred i)^2)`. -/
noncomputable def rmse {N : ℕ} (truth pred : Fin N → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ i : Fin N, (truth i - pred i) ^ 2)

/-- `rmse` is always nonnegative. -/
theorem rmse_nonneg {N : ℕ} (truth pred : Fin N → ℝ) : 0 ≤ rmse truth pred :=
  Real.sqrt_nonneg _

/-- `rmse` equals the `EuclideanSpace ℝ (Fin N)` distance divided by `√N`. -/
theorem rmse_eq_norm_div_sqrt {N : ℕ} (truth pred : Fin N → ℝ) :
    rmse truth pred =
      ‖(EuclideanSpace.equiv (Fin N) ℝ).symm truth -
        (EuclideanSpace.equiv (Fin N) ℝ).symm pred‖ / Real.sqrt (N : ℝ) := by
  have hnorm :
      ‖(EuclideanSpace.equiv (Fin N) ℝ).symm truth -
        (EuclideanSpace.equiv (Fin N) ℝ).symm pred‖ =
      Real.sqrt (∑ i : Fin N, (truth i - pred i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, rmse, one_div, inv_mul_eq_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- `rmse` is symmetric in its arguments. -/
theorem rmse_symm {N : ℕ} (truth pred : Fin N → ℝ) :
    rmse truth pred = rmse pred truth := by
  unfold rmse
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `rmse` vanishes when predictions match the ground truth identically. -/
@[simp]
theorem rmse_self {N : ℕ} (truth : Fin N → ℝ) : rmse truth truth = 0 := by
  simp [rmse]

/-- For positive sample size `0 < N`, `rmse` vanishes if and only if every prediction matches
the true value. -/
theorem rmse_eq_zero_iff {N : ℕ} (hN : 0 < N) (truth pred : Fin N → ℝ) :
    rmse truth pred = 0 ↔ truth = pred := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [rmse_eq_norm_div_sqrt, div_eq_zero_iff]
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  simp only [hsqrt_ne, or_false, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    funext i
    exact congr_arg (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) h
  · intro h
    subst h
    rfl

/-- `rmse` satisfies the triangle inequality. -/
theorem rmse_triangle {N : ℕ} (u v w : Fin N → ℝ) :
    rmse u w ≤ rmse u v + rmse v w := by
  rw [rmse_eq_norm_div_sqrt, rmse_eq_norm_div_sqrt, rmse_eq_norm_div_sqrt, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- A uniform pointwise bound `|truth i - pred i| ≤ ε` implies `rmse truth pred ≤ ε`. -/
theorem rmse_le_of_abs_sub_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    {truth pred : Fin N → ℝ} (hbound : ∀ i : Fin N, |truth i - pred i| ≤ ε) :
    rmse truth pred ≤ ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold rmse
  rw [Real.sqrt_le_left hε]
  have hsum : ∑ i : Fin N, (truth i - pred i) ^ 2 ≤ (N : ℝ) * ε ^ 2 := by
    calc ∑ i : Fin N, (truth i - pred i) ^ 2
        ≤ ∑ _i : Fin N, ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (truth i - pred i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
      _ = (N : ℝ) * ε ^ 2 := by simp
  calc (1 / (N : ℝ)) * ∑ i : Fin N, (truth i - pred i) ^ 2
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε ^ 2 := by field_simp [hNpos.ne']

/-- Surrogate residual form of `rmse` (`main.tex:234`, `F = F_hat + e`). -/
theorem rmse_surrogate_residual {N : ℕ} (pred err : Fin N → ℝ) :
    rmse (fun i ↦ pred i + err i) pred =
      Real.sqrt ((1 / (N : ℝ)) * ∑ i : Fin N, (err i) ^ 2) := by
  unfold rmse
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Topography fitness function `F_topo(θ)` at final time `t = T` (Equation (4),
`main.tex:571-573`). -/
noncomputable def topographyFitness {d N : ℕ} (groundTruth : Fin N → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rmse groundTruth (sim θ)

/-- `topographyFitness` is always nonnegative. -/
theorem topographyFitness_nonneg {d N : ℕ} (groundTruth : Fin N → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ topographyFitness groundTruth sim θ :=
  rmse_nonneg _ _

/-- For `0 < N`, `topographyFitness` vanishes if and only if the simulated final topography
matches `groundTruth` at every spatial coordinate. -/
theorem topographyFitness_eq_zero_iff {d N : ℕ} (hN : 0 < N) (groundTruth : Fin N → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    topographyFitness groundTruth sim θ = 0 ↔ sim θ = groundTruth := by
  rw [topographyFitness, rmse_eq_zero_iff hN, eq_comm]

/-- For synthetic ground-truth data `D = sim θStar` (`main.tex:457`), the true parameter vector
`θStar` attains the global minimum `0` of `topographyFitness`. -/
theorem topographyFitness_synthetic_global_min {d N : ℕ}
    (sim : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    topographyFitness (sim θStar) sim θStar = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d),
        topographyFitness (sim θStar) sim θStar ≤ topographyFitness (sim θStar) sim θ := by
  refine ⟨rmse_self _, fun θ ↦ ?_⟩
  rw [topographyFitness, rmse_self]
  exact topographyFitness_nonneg _ _ _

/-- Literal sediment erosion/deposition fitness `F_sed(θ)` from Equation (5) (`main.tex:581-583`),
which prints denominator `T + J`. -/
noncomputable def sedimentFitness {d T J : ℕ} (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((1 / ((T + J : ℕ) : ℝ)) *
    ∑ t : Fin T, ∑ j : Fin J, (groundTruth t j - sim θ t j) ^ 2)

/-- Standard 2D RMSE normalization of sediment fitness with denominator `T * J`, matching the
`T * J` summands in the double sum of Equation (5). -/
noncomputable def sedimentFitnessNormalized {d T J : ℕ} (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((1 / ((T * J : ℕ) : ℝ)) *
    ∑ t : Fin T, ∑ j : Fin J, (groundTruth t j - sim θ t j) ^ 2)

/-- `sedimentFitness` is always nonnegative. -/
theorem sedimentFitness_nonneg {d T J : ℕ} (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sedimentFitness groundTruth sim θ :=
  Real.sqrt_nonneg _

/-- `sedimentFitnessNormalized` is always nonnegative. -/
theorem sedimentFitnessNormalized_nonneg {d T J : ℕ} (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sedimentFitnessNormalized groundTruth sim θ :=
  Real.sqrt_nonneg _

/-- For `0 < T + J`, `sedimentFitness` vanishes if and only if `sim θ = groundTruth`. -/
theorem sedimentFitness_eq_zero_iff {d T J : ℕ} (hTJ : 0 < T + J)
    (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sedimentFitness groundTruth sim θ = 0 ↔ sim θ = groundTruth := by
  have hpos : (0 : ℝ) < ((T + J : ℕ) : ℝ) := Nat.cast_pos.mpr hTJ
  have hsum_nonneg :
      0 ≤ ∑ t : Fin T, ∑ j : Fin J, (groundTruth t j - sim θ t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sedimentFitness, Real.sqrt_eq_zero (mul_nonneg (by positivity) hsum_nonneg),
    mul_eq_zero]
  have hinv : (1 / ((T + J : ℕ) : ℝ)) ≠ 0 := by positivity
  simp only [hinv, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext t j
    have ht := h t (Finset.mem_univ t)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at ht
    have hsq := ht j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h t _
    subst h
    simp

/-- Exact scaling relationship between literal Equation (5) (`1 / (T + J)`) and standard 2D RMSE
(`1 / (T * J)`) for `0 < T` and `0 < J`. -/
theorem sedimentFitness_eq_mul_normalized {d T J : ℕ} (hT : 0 < T) (hJ : 0 < J)
    (groundTruth : Fin T → Fin J → ℝ)
    (sim : EuclideanSpace ℝ (Fin d) → Fin T → Fin J → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sedimentFitness groundTruth sim θ =
      Real.sqrt (((T * J : ℕ) : ℝ) / ((T + J : ℕ) : ℝ)) *
        sedimentFitnessNormalized groundTruth sim θ := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hmul_pos : (0 : ℝ) < ((T * J : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hT hJ
  have hadd_pos : (0 : ℝ) < ((T + J : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hT J
  rw [sedimentFitness, sedimentFitnessNormalized, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hmul_pos.ne', hadd_pos.ne']

/-- Concrete witness for the denominator discrepancy in Equation (5) (`main.tex:582`): on a
`3 × 3` grid with constant unit residual, `sedimentFitnessNormalized = 1` whereas the literal
`1 / (T + J)` formula evaluates to `√(3 / 2) > 1`. -/
theorem sedimentFitness_exceeds_constant_error_witness :
    let z : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let g : EuclideanSpace ℝ (Fin 1) → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
    sedimentFitnessNormalized z g 0 = 1 ∧
      sedimentFitness z g 0 = Real.sqrt (3 / 2) ∧
      1 < sedimentFitness z g 0 := by
  intro z g
  have hnorm : sedimentFitnessNormalized z g 0 = 1 := by
    unfold sedimentFitnessNormalized
    simp only [z, g, sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  have hlit : sedimentFitness z g 0 = Real.sqrt (3 / 2) := by
    unfold sedimentFitness
    simp only [z, g, sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  refine ⟨hnorm, hlit, ?_⟩
  rw [hlit]
  have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Lower parameter bounds for the 6D Continental-Margin (CM) Badlands problem from Table 1
(`main.tex:527-528`): `[0, 3.0e-6, 0, 0, 0.3, 0.6]`. -/
noncomputable def badlandsCmLower : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 3 / 1000000, 0, 0, 3 / 10, 3 / 5]

/-- Upper parameter bounds for the 6D Continental-Margin (CM) Badlands problem from Table 1
(`main.tex:527-528`): `[3.0, 7.0e-6, 2.0, 2.0, 0.7, 1.0]`. -/
noncomputable def badlandsCmUpper : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![3, 7 / 1000000, 2, 2, 7 / 10, 1]

/-- The 6D Continental-Margin search box from Table 1 (`main.tex:515-536`). -/
noncomputable def badlandsCmBox : SearchBox 6 where
  lower := badlandsCmLower
  upper := badlandsCmUpper
  lower_le := by
    intro j
    fin_cases j <;> (dsimp [badlandsCmLower, badlandsCmUpper]; norm_num)

/-- The 6D ground-truth Continental-Margin parameter vector from Table 1 (`main.tex:525`):
`(1.5, 5.0e-6, 1.0, 0.5, 0.5, 0.8)`. -/
noncomputable def badlandsCmTrueVector : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![3 / 2, 5 / 1000000, 1, 1 / 2, 1 / 2, 4 / 5]

/-- Every coordinate of the Table 1 Continental-Margin true parameter vector lies strictly inside
its corresponding search interval. -/
theorem badlandsCmTrueVector_strict_interior :
    ∀ j : Fin 6,
      badlandsCmBox.lower j < badlandsCmTrueVector j ∧
        badlandsCmTrueVector j < badlandsCmBox.upper j := by
  intro j
  fin_cases j <;> constructor <;>
    (dsimp [badlandsCmBox, badlandsCmLower, badlandsCmUpper, badlandsCmTrueVector]; norm_num)

/-- The Table 1 Continental-Margin true parameter vector is feasible in `badlandsCmBox`. -/
theorem badlandsCmTrueVector_memBox : badlandsCmBox.MemBox badlandsCmTrueVector := by
  rw [SearchBox.memBox_iff]
  intro j
  obtain ⟨hlo, hhi⟩ := badlandsCmTrueVector_strict_interior j
  exact ⟨hlo.le, hhi.le⟩

end Papers.arxiv_2201_06843

end
