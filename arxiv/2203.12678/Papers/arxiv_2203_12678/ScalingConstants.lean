module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Laura De Carli, Tin T.
   Tran, "Piecewise scalable frames", arXiv:2203.12678, https://arxiv.org/abs/2203.12678, DOI:
   https://doi.org/10.1016/j.laa.2024.04.008. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12678.Defs

/-!
# Scaling Constants of Piecewise Scalable Frames and 2D Sharpness Witnesses

Quantitative properties of scaling constants for scalable and piecewise scalable unit-norm finite
frames over real Hilbert spaces under standard Lean axioms, together with explicit two-dimensional
unbounded-scaling, hierarchy-separation, and frame-hypothesis sharpness witnesses:

- **Unit-norm scalable frame bounds**: For a unit-norm frame scaled by nonzero scalars `c` to a
  Parseval frame, `c i ^ 2 ≤ 1` for all `i`, `∑ i, c i ^ 2 = finrank ℝ E` (so
  `max_i c_i^2 ≤ 1 = (∑_i c_i^2) / n` when `n > 0`), and `|c i| = 1` holds if and only if `Φ i`
  is orthogonal to every `Φ j` with `j ≠ i`.
- **Piecewise scaling lower and pointwise bounds**: If
  `fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is a Parseval frame for a unit-norm family `Φ`,
  then `finrank ℝ E ≤ ∑ i, max (a i ^ 2) (b i ^ 2)`. More generally, whenever
  `fun i ↦ a i • projToRange P (Φ i)` and `fun i ↦ b i • projToRange (1 - P) (Φ i)` are Parseval
  frames on `range P` and `range (1 - P)`, every index satisfies
  `|a i * b i| ≤ √(a i ^ 2 + b i ^ 2)` and `min |a i| |b i| ≤ √2`.
- **Arbitrarily large piecewise scaling constants**: The parameterized unit-norm two-vector family
  `unboundedScalingPair ε` on `EuclideanSpace ℝ (Fin 2)` (`0 < ε < √2 / 2`) is piecewise scalable
  with respect to `canonicalProj ℝ {0}` via `a = ![ε⁻¹, 0]` and `b = ![0, √2]`, making `a 0 = ε⁻¹`
  arbitrarily large.
- **Separation and sharpness witnesses**: `nonOrthoPairFinTwo` is piecewise scalable yet not
  scalable, while `repeatedDiagPairFinTwo = ![(1, 1), (1, 1)]` admits a Parseval piecewise
  combination under `canonicalProj ℝ {0}` despite failing to be a frame.

## Main declarations

- **Unit-norm scalable bounds**:
  `univ_nonempty_of_isFrame`, `scaling_sq_le_one`, `c_sq_le_one_and_sum_eq_finrank`,
  `sup_scaling_sq_le_one_eq_sum_div_finrank`, `abs_scaling_eq_one_iff_ortho`,
  `sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho`,
  `sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho_euclideanSpace`.
- **Piecewise scaling bounds**:
  `norm_piecewise_smul_sq_eq`, `norm_piecewise_smul_sq_le_max_mul`,
  `norm_piecewise_smul_sq_le_max`, `finrank_le_sum_max_scaling_sq`,
  `dim_le_sum_max_scaling_sq_euclideanSpace`, `abs_mul_le_sqrt_and_min_abs_le_sqrt_two`,
  `isParseval_projToRange_of_isParseval_piecewise`,
  `abs_mul_le_sqrt_and_min_abs_le_sqrt_two_of_isParseval`.
- **Unbounded scaling & 2D witnesses**:
  `unboundedScalingPair`, `norm_unboundedScalingPair`, `isFrame_unboundedScalingPair`,
  `isParseval_piecewiseScaled_unboundedScalingPair`,
  `isPiecewiseScalableWith_unboundedScalingPair`, `exists_unbounded_piecewise_scaling`,
  `isPiecewiseScalableWith_nonOrthoPairFinTwo`, `isPiecewiseScalable_nonOrthoPairFinTwo`,
  `repeatedDiagPairFinTwo`, `not_isFrame_repeatedDiagPairFinTwo`,
  `not_isPiecewiseScalable_repeatedDiagPairFinTwo`,
  `isParseval_canonicalProj_repeatedDiagPairFinTwo`.

## Source correspondence

Corresponds to Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`):
- Section 1, separation of piecewise scalable from scalable frames and non-redundancy of the frame
  condition (`lines 165–177`).
- Section 5, Proposition  (`lines 757–776`), unlabelled Propositions 5.2 and
  5.3 (`lines 780–812`), and Example  (`lines 815–822`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_12678

open ContinuousLinearMap FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

/-! ### Scaling Constants of Unit-Norm Scalable Frames -/

section ScalableConstants

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Any finite frame on a positive-dimensional real inner product space has a nonempty index
type. -/
theorem univ_nonempty_of_isFrame (hn : 0 < finrank ℝ E) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) :
    (Finset.univ : Finset ι).Nonempty := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨A, _, hA, _, hBds⟩ := hΦ
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle := (hBds x).1
  rw [hemp, Finset.sum_empty] at hle
  have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith

/-- If a unit-norm family `Φ` is scaled by `c : ι → ℝ` to a Parseval frame, every scaling constant
satisfies `c i ^ 2 ≤ 1`. -/
theorem scaling_sq_le_one {Φ : ι → E} (hunit : ∀ i, ‖Φ i‖ = 1) {c : ι → ℝ}
    (hp : IsParseval ℝ (fun i ↦ c i • Φ i)) (i : ι) : c i ^ 2 ≤ 1 := by
  have hle : ‖c i • Φ i‖ ≤ 1 := norm_le_one_of_isParseval hp i
  rw [norm_smul, Real.norm_eq_abs, hunit i, mul_one] at hle
  have hsq : |c i| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg (c i)) hle 2
  simpa only [sq_abs, one_pow] using hsq

/-- For a unit-norm family `Φ` scaled by `c : ι → ℝ` to a Parseval frame on a finite-dimensional
real Hilbert space `E`, every `c i ^ 2` is at most `1` and `∑ i, c i ^ 2 = finrank ℝ E`. -/
theorem c_sq_le_one_and_sum_eq_finrank [FiniteDimensional ℝ E] {Φ : ι → E}
    (hunit : ∀ i, ‖Φ i‖ = 1) {c : ι → ℝ} (hp : IsParseval ℝ (fun i ↦ c i • Φ i)) :
    (∀ i, c i ^ 2 ≤ 1) ∧ ∑ i, c i ^ 2 = (finrank ℝ E : ℝ) :=
  ⟨scaling_sq_le_one hunit hp,
    IsParseval.sum_scaling_sq_eq_finrank (𝕜 := ℝ) hunit (by simpa using hp)⟩

/-- On a positive-dimensional real Hilbert space `E`, if a unit-norm frame `Φ` is scaled by
`c : ι → ℝ` to a Parseval frame, then
`max_i c_i^2 ≤ 1 = (∑_i c_i^2) / finrank ℝ E`. -/
theorem sup_scaling_sq_le_one_eq_sum_div_finrank [FiniteDimensional ℝ E]
    (hn : 0 < finrank ℝ E) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {c : ι → ℝ} (hp : IsParseval ℝ (fun i ↦ c i • Φ i)) :
    Finset.univ.sup' (univ_nonempty_of_isFrame hn hΦ) (fun i ↦ c i ^ 2) ≤ 1 ∧
      (1 : ℝ) = (∑ i, c i ^ 2) / (finrank ℝ E : ℝ) := by
  obtain ⟨hle, hsum⟩ := c_sq_le_one_and_sum_eq_finrank hunit hp
  have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨Finset.sup'_le _ _ fun i _ ↦ hle i, ?_⟩
  rw [hsum, div_self hn_ne]

/-- For a unit-norm family `Φ` scaled by nonzero scalars `c j ≠ 0` to a Parseval frame,
`|c i| = 1` holds if and only if `Φ i` is orthogonal to `Φ j` for every `j ≠ i`. -/
theorem abs_scaling_eq_one_iff_ortho {Φ : ι → E} (hunit : ∀ j, ‖Φ j‖ = 1) {c : ι → ℝ}
    (hc : ∀ j, c j ≠ 0) (hp : IsParseval ℝ (fun j ↦ c j • Φ j)) (i : ι) :
    |c i| = 1 ↔ ∀ j, j ≠ i → ⟪Φ i, Φ j⟫_ℝ = 0 := by
  rw [IsParseval.abs_scaling_eq_one_iff_inner_eq_zero (𝕜 := ℝ) hunit hc (by simpa using hp) i]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [real_inner_comm]

/-- Complete characterization of unit-norm Parseval scaling constants: for a unit-norm frame `Φ`
on a positive-dimensional real Hilbert space `E` scaled by nonzero scalars `c` to a Parseval
frame, `max_i c_i^2 ≤ 1 = (∑_i c_i^2) / finrank ℝ E`, and `|c i| = 1` holds if and only if `Φ i`
is orthogonal to every `Φ j` (`j ≠ i`). -/
theorem sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho [FiniteDimensional ℝ E]
    (hn : 0 < finrank ℝ E) {Φ : ι → E} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hp : IsParseval ℝ (fun i ↦ c i • Φ i)) :
    (Finset.univ.sup' (univ_nonempty_of_isFrame hn hΦ) (fun i ↦ c i ^ 2) ≤ 1 ∧
      (1 : ℝ) = (∑ i, c i ^ 2) / (finrank ℝ E : ℝ)) ∧
      ∀ i : ι, |c i| = 1 ↔ ∀ j, j ≠ i → ⟪Φ i, Φ j⟫_ℝ = 0 :=
  ⟨sup_scaling_sq_le_one_eq_sum_div_finrank hn hΦ hunit hp,
    abs_scaling_eq_one_iff_ortho hunit hc hp⟩

/-- Specialization of `sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho` to
`EuclideanSpace ℝ (Fin n)` for `0 < n`. -/
theorem sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho_euclideanSpace {n : ℕ} (hn : 0 < n)
    {Φ : ι → EuclideanSpace ℝ (Fin n)} (hΦ : IsFrame ℝ Φ) (hunit : ∀ i, ‖Φ i‖ = 1)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hp : IsParseval ℝ (fun i ↦ c i • Φ i)) :
    (Finset.univ.sup'
        (univ_nonempty_of_isFrame (by simpa [finrank_euclideanSpace_fin] using hn) hΦ)
        (fun i ↦ c i ^ 2) ≤ 1 ∧
      (1 : ℝ) = (∑ i, c i ^ 2) / (n : ℝ)) ∧
      ∀ i : ι, |c i| = 1 ↔ ∀ j, j ≠ i → ⟪Φ i, Φ j⟫_ℝ = 0 := by
  have hmain := sup_scaling_sq_le_one_and_abs_eq_one_iff_ortho
    (by simpa [finrank_euclideanSpace_fin] using hn) hΦ hunit hc hp
  simpa [finrank_euclideanSpace_fin] using hmain

end ScalableConstants

/-! ### Sum-of-Max-Squares Lower Bound for Piecewise Scaling Constants -/

section SumMaxScalingBound

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Pythagorean norm expansion `‖a • P x + b • (1 - P) x‖^2 = a^2 ‖P x‖^2 + b^2 ‖(1 - P) x‖^2`
for an orthogonal projection `P`. -/
theorem norm_piecewise_smul_sq_eq [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (a b : ℝ) (x : E) :
    ‖a • P x + b • (1 - P) x‖ ^ 2 = a ^ 2 * ‖P x‖ ^ 2 + b ^ 2 * ‖(1 - P) x‖ ^ 2 := by
  have horth : ⟪a • P x, b • (1 - P) x⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_proj_one_sub_eq_zero (𝕜 := ℝ) hP x x]
    simp
  have hpyth := norm_add_sq_real (a • P x) (b • (1 - P) x)
  rw [horth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at hpyth
  linarith

/-- Pointwise upper bound `‖a • P x + b • (1 - P) x‖^2 ≤ max (a^2) (b^2) * ‖x‖^2` for an
orthogonal projection `P`. -/
theorem norm_piecewise_smul_sq_le_max_mul [CompleteSpace E] {P : E →L[ℝ] E}
    (hP : IsStarProjection P) (a b : ℝ) (x : E) :
    ‖a • P x + b • (1 - P) x‖ ^ 2 ≤ max (a ^ 2) (b ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_piecewise_smul_sq_eq hP a b x, ← norm_proj_sq_add_norm_one_sub_sq (𝕜 := ℝ) hP x,
    mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- For a unit vector `‖x‖ = 1` and orthogonal projection `P`,
`‖a • P x + b • (1 - P) x‖^2 ≤ max (a^2) (b^2)`. -/
theorem norm_piecewise_smul_sq_le_max [CompleteSpace E] {P : E →L[ℝ] E} (hP : IsStarProjection P)
    (a b : ℝ) {x : E} (hx : ‖x‖ = 1) :
    ‖a • P x + b • (1 - P) x‖ ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  simpa [hx] using norm_piecewise_smul_sq_le_max_mul hP a b x

/-- If `Φ : ι → E` is a unit-norm family on a finite-dimensional real Hilbert space `E`, `P` is an
orthogonal projection, and `fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is a Parseval frame, then
`finrank ℝ E ≤ ∑ i, max (a i ^ 2) (b i ^ 2)`. -/
theorem finrank_le_sum_max_scaling_sq [FiniteDimensional ℝ E] {Φ : ι → E}
    (hunit : ∀ i, ‖Φ i‖ = 1) {P : E →L[ℝ] E} (hP : IsStarProjection P) {a b : ι → ℝ}
    (hp : IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i))) :
    (finrank ℝ E : ℝ) ≤ ∑ i : ι, max (a i ^ 2) (b i ^ 2) := by
  rw [← hp.sum_norm_sq_eq_finrank]
  exact Finset.sum_le_sum fun i _ ↦ norm_piecewise_smul_sq_le_max hP (a i) (b i) (hunit i)

/-- Specialization of `finrank_le_sum_max_scaling_sq` to `EuclideanSpace ℝ (Fin n)`: if `Φ` is a
unit-norm family and `fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is a Parseval frame for an
orthogonal projection `P`, then `n ≤ ∑ i, max (a i ^ 2) (b i ^ 2)`. -/
theorem dim_le_sum_max_scaling_sq_euclideanSpace {n : ℕ} {Φ : ι → EuclideanSpace ℝ (Fin n)}
    (hunit : ∀ i, ‖Φ i‖ = 1) {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hP : IsStarProjection P) {a b : ι → ℝ}
    (hp : IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i))) :
    (n : ℝ) ≤ ∑ i : ι, max (a i ^ 2) (b i ^ 2) := by
  simpa [finrank_euclideanSpace_fin] using finrank_le_sum_max_scaling_sq hunit hP hp

end SumMaxScalingBound

/-! ### Pointwise Product and Minimum Bounds on Subspace Parseval Scalings -/

section SubspaceParsevalBounds

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι]

/-- If `Φ` is a unit-norm family, `P` is an orthogonal projection, and
`fun i ↦ a i • projToRange P (Φ i)` and `fun i ↦ b i • projToRange (1 - P) (Φ i)` are Parseval
frames on `LinearMap.range P` and `LinearMap.range (1 - P)` respectively, then every index `i`
satisfies `|a i * b i| ≤ √(a i ^ 2 + b i ^ 2)` and `min |a i| |b i| ≤ √2`. -/
theorem abs_mul_le_sqrt_and_min_abs_le_sqrt_two {Φ : ι → E} (hunit : ∀ i, ‖Φ i‖ = 1)
    {P : E →L[ℝ] E} (hP : IsStarProjection P) {a b : ι → ℝ}
    (hpP : IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)))
    (hpQ : IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i))) (i : ι) :
    |a i * b i| ≤ Real.sqrt (a i ^ 2 + b i ^ 2) ∧ min |a i| |b i| ≤ Real.sqrt 2 := by
  have ha_norm : ‖a i • projToRange P (Φ i)‖ ≤ 1 := norm_le_one_of_isParseval hpP i
  rw [norm_smul, Real.norm_eq_abs, norm_projToRange] at ha_norm
  have ha_sq : a i ^ 2 * ‖P (Φ i)‖ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ha_norm 2
    rwa [mul_pow, sq_abs, one_pow] at hsq
  have hb_norm : ‖b i • projToRange (1 - P) (Φ i)‖ ≤ 1 := norm_le_one_of_isParseval hpQ i
  rw [norm_smul, Real.norm_eq_abs, norm_projToRange] at hb_norm
  have hb_sq : b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hb_norm 2
    rwa [mul_pow, sq_abs, one_pow] at hsq
  have hpyth : ‖P (Φ i)‖ ^ 2 + ‖(1 - P) (Φ i)‖ ^ 2 = 1 := by
    rw [norm_proj_sq_add_norm_one_sub_sq (𝕜 := ℝ) hP (Φ i), hunit i, one_pow]
  refine ⟨?_, ?_⟩
  · have h1 : a i ^ 2 * b i ^ 2 * ‖P (Φ i)‖ ^ 2 ≤ b i ^ 2 := by
      calc a i ^ 2 * b i ^ 2 * ‖P (Φ i)‖ ^ 2
          = b i ^ 2 * (a i ^ 2 * ‖P (Φ i)‖ ^ 2) := by ring
        _ ≤ b i ^ 2 * 1 := mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
        _ = b i ^ 2 := mul_one _
    have h2 : a i ^ 2 * b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 ≤ a i ^ 2 := by
      calc a i ^ 2 * b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2
          = a i ^ 2 * (b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2) := by ring
        _ ≤ a i ^ 2 * 1 := mul_le_mul_of_nonneg_left hb_sq (sq_nonneg _)
        _ = a i ^ 2 := mul_one _
    have hprod_sq : (a i * b i) ^ 2 ≤ a i ^ 2 + b i ^ 2 := by
      calc (a i * b i) ^ 2
          = a i ^ 2 * b i ^ 2 * (‖P (Φ i)‖ ^ 2 + ‖(1 - P) (Φ i)‖ ^ 2) := by
            rw [hpyth, mul_one, mul_pow]
        _ = a i ^ 2 * b i ^ 2 * ‖P (Φ i)‖ ^ 2 +
            a i ^ 2 * b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 := by ring
        _ ≤ b i ^ 2 + a i ^ 2 := add_le_add h1 h2
        _ = a i ^ 2 + b i ^ 2 := add_comm _ _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hprod_sq
  · rcases le_total |a i| |b i| with hab | hba
    · rw [min_eq_left hab, ← Real.sqrt_sq_eq_abs]
      have hab_sq : a i ^ 2 ≤ b i ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      refine Real.sqrt_le_sqrt ?_
      calc a i ^ 2 = a i ^ 2 * (‖P (Φ i)‖ ^ 2 + ‖(1 - P) (Φ i)‖ ^ 2) := by rw [hpyth, mul_one]
        _ = a i ^ 2 * ‖P (Φ i)‖ ^ 2 + a i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 := mul_add _ _ _
        _ ≤ a i ^ 2 * ‖P (Φ i)‖ ^ 2 + b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_right hab_sq (sq_nonneg _)) _
        _ ≤ 1 + 1 := add_le_add ha_sq hb_sq
        _ = 2 := by norm_num
    · rw [min_eq_right hba, ← Real.sqrt_sq_eq_abs]
      have hba_sq : b i ^ 2 ≤ a i ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hba 2
      refine Real.sqrt_le_sqrt ?_
      calc b i ^ 2 = b i ^ 2 * (‖P (Φ i)‖ ^ 2 + ‖(1 - P) (Φ i)‖ ^ 2) := by rw [hpyth, mul_one]
        _ = b i ^ 2 * ‖P (Φ i)‖ ^ 2 + b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 := mul_add _ _ _
        _ ≤ a i ^ 2 * ‖P (Φ i)‖ ^ 2 + b i ^ 2 * ‖(1 - P) (Φ i)‖ ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_right hba_sq (sq_nonneg _)) _
        _ ≤ 1 + 1 := add_le_add ha_sq hb_sq
        _ = 2 := by norm_num

/-- If `fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i)` is an ambient Parseval frame for an
orthogonal projection `P`, then `fun i ↦ a i • projToRange P (Φ i)` and
`fun i ↦ b i • projToRange (1 - P) (Φ i)` are Parseval frames in `LinearMap.range P` and
`LinearMap.range (1 - P)` respectively. -/
theorem isParseval_projToRange_of_isParseval_piecewise {Φ : ι → E} {P : E →L[ℝ] E}
    (hP : IsStarProjection P) {a b : ι → ℝ}
    (hp : IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i))) :
    IsParseval ℝ (fun i ↦ a i • projToRange P (Φ i)) ∧
      IsParseval ℝ (fun i ↦ b i • projToRange (1 - P) (Φ i)) := by
  have aux : ∀ {Q : E →L[ℝ] E} (hQ : IsStarProjection Q) (c d : ι → ℝ),
      IsParseval ℝ (fun i ↦ c i • Q (Φ i) + d i • (1 - Q) (Φ i)) →
        IsParseval ℝ (fun i ↦ c i • projToRange Q (Φ i)) := by
    intro Q hQ c d hpQ
    refine (isParseval_smul_projToRange_iff (𝕜 := ℝ) hQ c Φ).mpr fun x ↦ ?_
    have hqx := isParseval_iff.mp hpQ (Q x)
    have hterm : ∀ i, ⟪c i • Q (Φ i) + d i • (1 - Q) (Φ i), Q x⟫_ℝ = ⟪c i • Q (Φ i), x⟫_ℝ :=
      fun i ↦ by
        have hsym : ⟪Q (c i • Q (Φ i)), x⟫_ℝ = ⟪c i • Q (Φ i), Q x⟫_ℝ :=
          hQ.isSelfAdjoint.isSymmetric (c i • Q (Φ i)) x
        have hQQ : Q (Q (Φ i)) = Q (Φ i) := DFunLike.congr_fun hQ.isIdempotentElem.eq (Φ i)
        rw [inner_add_left, inner_smul_left (x := (1 - Q) (Φ i)),
          inner_one_sub_proj_eq_zero (𝕜 := ℝ) hQ (Φ i) x, mul_zero, add_zero, ← hsym, map_smul,
          hQQ]
    simpa only [hterm, RCLike.ofReal_real_eq_id, id_eq] using hqx
  refine ⟨aux hP a b hp, aux hP.one_sub b a ?_⟩
  convert hp using 1
  ext i
  rw [sub_sub_cancel, add_comm]

/-- Pointwise product and minimum bounds for any ambient piecewise Parseval scaling of a unit-norm
family `Φ`. -/
theorem abs_mul_le_sqrt_and_min_abs_le_sqrt_two_of_isParseval {Φ : ι → E}
    (hunit : ∀ i, ‖Φ i‖ = 1) {P : E →L[ℝ] E} (hP : IsStarProjection P) {a b : ι → ℝ}
    (hp : IsParseval ℝ (fun i ↦ a i • P (Φ i) + b i • (1 - P) (Φ i))) (i : ι) :
    |a i * b i| ≤ Real.sqrt (a i ^ 2 + b i ^ 2) ∧ min |a i| |b i| ≤ Real.sqrt 2 := by
  obtain ⟨hpP, hpQ⟩ := isParseval_projToRange_of_isParseval_piecewise hP hp
  exact abs_mul_le_sqrt_and_min_abs_le_sqrt_two hunit hP hpP hpQ i

end SubspaceParsevalBounds

/-! ### Arbitrarily Large Piecewise Scaling Constants in Dimension Two -/

section UnboundedScalingWitness

/-- Two-vector family `((ε, √(1 - ε²)), (√2 / 2, √2 / 2))` on `EuclideanSpace ℝ (Fin 2)` whose
piecewise scaling constant along the first coordinate grows as `ε⁻¹` as `ε → 0⁺`. -/
def unboundedScalingPair (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[ε, Real.sqrt (1 - ε ^ 2)], !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]]

/-- Definitional equation for `unboundedScalingPair`. -/
theorem unboundedScalingPair_def (ε : ℝ) :
    unboundedScalingPair ε =
      ![!₂[ε, Real.sqrt (1 - ε ^ 2)], !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]] := by rfl

@[simp, grind =]
theorem unboundedScalingPair_zero (ε : ℝ) :
    unboundedScalingPair ε 0 = !₂[ε, Real.sqrt (1 - ε ^ 2)] := by rfl

@[simp, grind =]
theorem unboundedScalingPair_one (ε : ℝ) :
    unboundedScalingPair ε 1 = !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by rfl

/-- Projection of `unboundedScalingPair ε 0` onto the first coordinate axis. -/
theorem canonicalProj_unboundedScalingPair_zero (ε : ℝ) :
    canonicalProj ℝ ({0} : Finset (Fin 2)) (unboundedScalingPair ε 0) = !₂[ε, 0] := by
  ext j
  fin_cases j <;> simp

/-- Complementary projection of `unboundedScalingPair ε 0` onto the second coordinate axis. -/
theorem one_sub_canonicalProj_unboundedScalingPair_zero (ε : ℝ) :
    (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (unboundedScalingPair ε 0) =
      !₂[0, Real.sqrt (1 - ε ^ 2)] := by
  ext j
  fin_cases j <;> simp

/-- Projection of `unboundedScalingPair ε 1` onto the first coordinate axis. -/
theorem canonicalProj_unboundedScalingPair_one (ε : ℝ) :
    canonicalProj ℝ ({0} : Finset (Fin 2)) (unboundedScalingPair ε 1) =
      !₂[Real.sqrt 2 / 2, 0] := by
  ext j
  fin_cases j <;> simp

/-- Complementary projection of `unboundedScalingPair ε 1` onto the second coordinate axis. -/
theorem one_sub_canonicalProj_unboundedScalingPair_one (ε : ℝ) :
    (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (unboundedScalingPair ε 1) =
      !₂[0, Real.sqrt 2 / 2] := by
  ext j
  fin_cases j <;> simp

/-- For `0 ≤ ε ≤ 1`, both vectors of `unboundedScalingPair ε` have unit Euclidean norm. -/
theorem norm_unboundedScalingPair {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin 2) :
    ‖unboundedScalingPair ε i‖ = 1 := by
  have hsq : ‖unboundedScalingPair ε i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i
    · have h1 : 0 ≤ 1 - ε ^ 2 := by nlinarith
      simp [Real.sq_sqrt h1]
    · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [Fin.mk_one, Fin.isValue, unboundedScalingPair_one, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
  nlinarith [norm_nonneg (unboundedScalingPair ε i)]

private lemma sub_sqrt_one_sub_sq_ne_zero {ε : ℝ} (hne : ε ≠ Real.sqrt 2 / 2) :
    ε - Real.sqrt (1 - ε ^ 2) ≠ 0 := by
  intro hsub
  have hε_eq : ε = Real.sqrt (1 - ε ^ 2) := sub_eq_zero.mp hsub
  have hε0 : 0 ≤ ε := hε_eq.symm ▸ Real.sqrt_nonneg _
  have h1 : 0 ≤ 1 - ε ^ 2 := by
    by_contra hneg
    push Not at hneg
    have hs0 : Real.sqrt (1 - ε ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    rw [hs0] at hε_eq
    norm_num [hε_eq] at hneg
  have hsq : ε ^ 2 = 1 / 2 := by
    have hsq' : ε ^ 2 = Real.sqrt (1 - ε ^ 2) ^ 2 := congrArg (· ^ 2) hε_eq
    rw [Real.sq_sqrt h1] at hsq'
    linarith
  have hr_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  exact hne ((sq_eq_sq₀ hε0 hr0).mp (hsq.trans hr_sq.symm))

/-- Whenever `ε ≠ √2 / 2`, `unboundedScalingPair ε` spans `EuclideanSpace ℝ (Fin 2)` and is
therefore a finite frame. -/
theorem isFrame_unboundedScalingPair {ε : ℝ} (hne : ε ≠ Real.sqrt 2 / 2) :
    IsFrame ℝ (unboundedScalingPair ε) := by
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]
  intro y _
  let s : ℝ := Real.sqrt (1 - ε ^ 2)
  let r : ℝ := Real.sqrt 2 / 2
  have hdiff : ε - s ≠ 0 := sub_sqrt_one_sub_sq_ne_zero hne
  have hr : r ≠ 0 := by dsimp only [r]; positivity
  let c₀ : ℝ := (y 0 - y 1) / (ε - s)
  let c₁ : ℝ := (y 0 - c₀ * ε) / r
  have hy : y = c₀ • unboundedScalingPair ε 0 + c₁ • unboundedScalingPair ε 1 := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        unboundedScalingPair_zero, unboundedScalingPair_one, Matrix.cons_val_zero, smul_eq_mul]
      change y 0 = c₀ * ε + c₁ * r
      dsimp only [c₁]
      rw [div_mul_cancel₀ _ hr]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        unboundedScalingPair_zero, unboundedScalingPair_one, Matrix.cons_val_one, smul_eq_mul]
      change y 1 = c₀ * s + c₁ * r
      dsimp only [c₁]
      rw [div_mul_cancel₀ _ hr]
      have hc₀ : c₀ * (ε - s) = y 0 - y 1 := div_mul_cancel₀ _ hdiff
      linarith
  rw [hy]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩))

/-- For `ε ≠ 0`, piecewise scaling `unboundedScalingPair ε` with `P = canonicalProj ℝ {0}`,
`a = ![ε⁻¹, 0]`, and `b = ![0, √2]` yields the standard orthonormal basis
`EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem piecewiseScaled_unboundedScalingPair_eq_basisFun {ε : ℝ} (hε : ε ≠ 0) :
    (fun i : Fin 2 ↦
      (![ε⁻¹, 0] i : ℝ) •
        canonicalProj ℝ ({0} : Finset (Fin 2)) (unboundedScalingPair ε i) +
      (![0, Real.sqrt 2] i : ℝ) •
        (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (unboundedScalingPair ε i)) =
      ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
  ext i j
  have h2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply, inv_mul_cancel₀ hε, h2]

/-- For `ε ≠ 0`, `unboundedScalingPair ε` scaled by `a = ![ε⁻¹, 0]` and `b = ![0, √2]` along
`canonicalProj ℝ {0}` and `1 - canonicalProj ℝ {0}` forms a Parseval frame. -/
theorem isParseval_piecewiseScaled_unboundedScalingPair {ε : ℝ} (hε : ε ≠ 0) :
    IsParseval ℝ (fun i : Fin 2 ↦
      (![ε⁻¹, 0] i : ℝ) •
        canonicalProj ℝ ({0} : Finset (Fin 2)) (unboundedScalingPair ε i) +
      (![0, Real.sqrt 2] i : ℝ) •
        (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (unboundedScalingPair ε i)) := by
  rw [piecewiseScaled_unboundedScalingPair_eq_basisFun hε]
  exact isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- Whenever `ε ≠ √2 / 2`, `unboundedScalingPair ε` is piecewise scalable with respect to
`canonicalProj ℝ {0}`. -/
theorem isPiecewiseScalableWith_unboundedScalingPair {ε : ℝ} (hne : ε ≠ Real.sqrt 2 / 2) :
    IsPiecewiseScalableWith ℝ (canonicalProj ℝ ({0} : Finset (Fin 2)))
      (unboundedScalingPair ε) := by
  refine isPiecewiseScalableWith_of_finTwo (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    (isFrame_unboundedScalingPair hne) (isStarProjection_canonicalProj ℝ _) ?_ ?_
  · intro h0
    have he := congrArg (fun T ↦ T (!₂[1, 0]) 0) h0
    simp at he
  · intro h1
    have he := congrArg (fun T ↦ T (!₂[0, 1]) 1) h1
    simp at he

/-- Unlike ordinary Parseval scaling constants of unit-norm frames (which satisfy `|c i| ≤ 1`),
piecewise scaling constants of unit-norm frames can be arbitrarily large: for every `M : ℝ`,
there exist `0 < ε < √2 / 2` and scaling vectors `a b : Fin 2 → ℝ` making
`unboundedScalingPair ε` a unit-norm frame whose piecewise scaling along `canonicalProj ℝ {0}`
is Parseval with `M < a 0`. -/
theorem exists_unbounded_piecewise_scaling (M : ℝ) :
    ∃ (ε : ℝ) (a b : Fin 2 → ℝ),
      0 < ε ∧ ε < Real.sqrt 2 / 2 ∧
        (∀ i, ‖unboundedScalingPair ε i‖ = 1) ∧
        IsFrame ℝ (unboundedScalingPair ε) ∧
        IsParseval ℝ (fun i ↦
          a i • canonicalProj ℝ ({0} : Finset (Fin 2)) (unboundedScalingPair ε i) +
            b i • (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (unboundedScalingPair ε i)) ∧
        M < a 0 := by
  let B : ℝ := max M 2 + 1
  have hB_gt_two : 2 < B := by dsimp only [B]; linarith [le_max_right M 2]
  have hB_pos : 0 < B := by linarith
  let ε : ℝ := B⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hB_pos
  have hε_lt_half : ε < 1 / 2 := by
    dsimp only [ε]; rw [inv_lt_comm₀ hB_pos (by norm_num)]; linarith
  have hhalf_lt_sqrt : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hε_lt : ε < Real.sqrt 2 / 2 := hε_lt_half.trans hhalf_lt_sqrt
  have hε_le_one : ε ≤ 1 := by linarith
  refine ⟨ε, ![ε⁻¹, 0], ![0, Real.sqrt 2], hε_pos, hε_lt,
    norm_unboundedScalingPair hε_pos.le hε_le_one, isFrame_unboundedScalingPair hε_lt.ne,
    isParseval_piecewiseScaled_unboundedScalingPair hε_pos.ne', ?_⟩
  simp only [Fin.isValue, Matrix.cons_val_zero, ε, inv_inv]
  dsimp only [B]
  linarith [le_max_left M 2]

end UnboundedScalingWitness

/-! ### Two-Dimensional Separation and Frame-Condition Sharpness Witnesses -/

section SeparationAndSharpnessWitnesses

/-- `nonOrthoPairFinTwo` (`((1, 0), (1, 1))`) is piecewise scalable with respect to
`canonicalProj ℝ {0}` via `a = ![1, 0]` and `b = ![0, 1]`. -/
theorem isPiecewiseScalableWith_nonOrthoPairFinTwo :
    IsPiecewiseScalableWith ℝ (canonicalProj ℝ ({0} : Finset (Fin 2))) nonOrthoPairFinTwo := by
  rw [isPiecewiseScalableWith_iff]
  refine ⟨isFrame_nonOrthoPairFinTwo, isStarProjection_canonicalProj ℝ _, ![1, 0], ![0, 1], ?_⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h0 : nonOrthoPairFinTwo 0 = !₂[1, 0] := rfl
  have h1 : nonOrthoPairFinTwo 1 = !₂[1, 1] := rfl
  have heq :
      (fun i : Fin 2 ↦
        (![1, 0] i : ℝ) • canonicalProj ℝ ({0} : Finset (Fin 2)) (nonOrthoPairFinTwo i) +
          (![0, 1] i : ℝ) •
            (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (nonOrthoPairFinTwo i)) =
        ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- `nonOrthoPairFinTwo` is piecewise scalable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPiecewiseScalable_nonOrthoPairFinTwo : IsPiecewiseScalable ℝ nonOrthoPairFinTwo :=
  isPiecewiseScalableWith_nonOrthoPairFinTwo.isPiecewiseScalable

/-- Strict separation of `IsPiecewiseScalable` from `IsScalable`: `nonOrthoPairFinTwo` is
piecewise scalable on `EuclideanSpace ℝ (Fin 2)` but not scalable. -/
theorem isPiecewiseScalable_and_not_isScalable_nonOrthoPairFinTwo :
    IsPiecewiseScalable ℝ nonOrthoPairFinTwo ∧ ¬ IsScalable ℝ nonOrthoPairFinTwo :=
  ⟨isPiecewiseScalable_nonOrthoPairFinTwo, not_isScalable_nonOrthoPairFinTwo⟩

/-- Repeated diagonal pair `((1, 1), (1, 1))` on `EuclideanSpace ℝ (Fin 2)`, whose span has
dimension `1` yet projects onto the standard basis under `canonicalProj ℝ {0}` and its
complement. -/
def repeatedDiagPairFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 1], !₂[1, 1]]

/-- Definitional equation for `repeatedDiagPairFinTwo`. -/
theorem repeatedDiagPairFinTwo_def :
    repeatedDiagPairFinTwo = ![!₂[1, 1], !₂[1, 1]] := by rfl

@[simp, grind =]
theorem repeatedDiagPairFinTwo_apply (i : Fin 2) :
    repeatedDiagPairFinTwo i = !₂[1, 1] := by
  rw [repeatedDiagPairFinTwo_def]
  fin_cases i <;> rfl

/-- `repeatedDiagPairFinTwo` is not a frame on `EuclideanSpace ℝ (Fin 2)` because `(1, -1)` is
orthogonal to both vectors. -/
theorem not_isFrame_repeatedDiagPairFinTwo : ¬ IsFrame ℝ repeatedDiagPairFinTwo := by
  rintro ⟨A, _, hA, _, hBds⟩
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hinner : ∀ i : Fin 2, ⟪repeatedDiagPairFinTwo i, v⟫_ℝ = 0 := fun i ↦ by
    rw [repeatedDiagPairFinTwo_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [v]
  have hle := (hBds v).1
  simp only [hinner, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, hv_sq] at hle
  linarith

/-- `repeatedDiagPairFinTwo` is not piecewise scalable because it is not a frame. -/
theorem not_isPiecewiseScalable_repeatedDiagPairFinTwo :
    ¬ IsPiecewiseScalable ℝ repeatedDiagPairFinTwo :=
  fun h ↦ not_isFrame_repeatedDiagPairFinTwo h.isFrame

/-- Sharpness of the `IsFrame` condition in `IsPiecewiseScalableWith`: with
`P = canonicalProj ℝ {0}`, `a = ![1, 0]`, and `b = ![0, 1]`, the piecewise combination
`fun i ↦ a i • P (repeatedDiagPairFinTwo i) + b i • (1 - P) (repeatedDiagPairFinTwo i)` equals
the standard orthonormal basis and is therefore a Parseval frame even though
`repeatedDiagPairFinTwo` is not a frame. -/
theorem isParseval_canonicalProj_repeatedDiagPairFinTwo :
    IsParseval ℝ (fun i : Fin 2 ↦
      (![1, 0] i : ℝ) • canonicalProj ℝ ({0} : Finset (Fin 2)) (repeatedDiagPairFinTwo i) +
        (![0, 1] i : ℝ) •
          (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (repeatedDiagPairFinTwo i)) := by
  have heq :
      (fun i : Fin 2 ↦
        (![1, 0] i : ℝ) • canonicalProj ℝ ({0} : Finset (Fin 2)) (repeatedDiagPairFinTwo i) +
          (![0, 1] i : ℝ) •
            (1 - canonicalProj ℝ ({0} : Finset (Fin 2))) (repeatedDiagPairFinTwo i)) =
        ⇑(EuclideanSpace.basisFun (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  exact isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

end SeparationAndSharpnessWitnesses

end Papers.arxiv_2203_12678
