module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TraceRatio
public import Papers.arxiv_2211_08120.FisherDiscriminant
public import Papers.arxiv_2211_08120.ScatterMatrices

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trace Ratio Optimization, Existence, Metric Constraints, and Algorithm 1

Trace ratio optimization identities for projected multigroup scatter matrices, one-dimensional
equivalence with Fisher's discriminant analysis, existence under the within-scatter rank
threshold, equivalence of convex-combination metric constraints with the generalized
eigenproblem, and convergence, spectral-gap uniqueness, and right-orthogonal classifier
invariance of Algorithm 1, formalized in `namespace Papers.«arxiv-2211.08120»` under standard
Lean axioms.

## Main declarations
- **Projected scatter & `k = 1` equivalence**: `sum_proj_between_norm_sq_eq`,
  `sum_proj_within_norm_sq_eq`, `traceRatio_classical_eq`, `traceRatio_finOne_eq_fisherRayleigh`,
  `isTraceRatioMax_first_genEigenvector_normalized`, `traceRatioOpt_one_eq_genEigenvalues_zero`,
  `isTraceRatioMax_finOne_iff_isMax_fisherRayleigh`, `isPencilEigenpair_of_isTraceRatioMax_finOne`.
- **Rank existence & convex-combination constraints**: `exists_traceRatioMax_of_rank_ge`,
  `posDef_convexComb_of_posSemidef_posDef`, `trace_within_of_convexComb_orth`,
  `trace_within_pos_of_convexComb_orth`, `traceRatio_le_iff_trace_between_le_of_convexComb_orth`,
  `isMaxOn_traceRatio_convexComb_iff`, `isPencilEigenpair_convexComb_of_isPencilEigenpair`,
  `isPencilEigenpair_of_isPencilEigenpair_convexComb`, `genEigenvalues_convexComb_eq`,
  `isMaxOn_traceRatio_convexComb_firstCols`.
- **Algorithm 1 & TR classification rule**: `tendsto_traceRatioIter_of_posDef`,
  `exists_orth_mul_of_isTraceRatioMax_of_gap_posDef`, `trClassifierScore`,
  `trClassifierScore_def`, `norm_toLp_transpose_mul_orth_sq`, `trClassifierScore_mul_orth`,
  `isMinOn_trClassifierScore_mul_orth_iff`, `trClassifierScore_eq_of_isTraceRatioMax_of_gap`.

## Source correspondence
Corresponds to `arXiv:2211.08120v2` (`RobTRatios_v2.tex`), Section 2.3:
- `\label{Sec:TR optimization}`, `\label{eq:TR.MaxProblem}`: `sum_proj_between_norm_sq_eq`,
  `sum_proj_within_norm_sq_eq`, `traceRatio_classical_eq`, `traceRatio_finOne_eq_fisherRayleigh`,
  `isTraceRatioMax_first_genEigenvector_normalized`, `traceRatioOpt_one_eq_genEigenvalues_zero`,
  `isTraceRatioMax_finOne_iff_isMax_fisherRayleigh`, `isPencilEigenpair_of_isTraceRatioMax_finOne`
- `\label{prop:rank}`: `exists_traceRatioMax_of_rank_ge`
- Section 2.3 convex-combination constraint remark: `posDef_convexComb_of_posSemidef_posDef`,
  `trace_within_of_convexComb_orth`, `trace_within_pos_of_convexComb_orth`,
  `traceRatio_le_iff_trace_between_le_of_convexComb_orth`, `isMaxOn_traceRatio_convexComb_iff`,
  `isPencilEigenpair_convexComb_of_isPencilEigenpair`,
  `isPencilEigenpair_of_isPencilEigenpair_convexComb`, `genEigenvalues_convexComb_eq`,
  `isMaxOn_traceRatio_convexComb_firstCols`
- Section 2.3 Algorithm 1 & TR classifier: `tendsto_traceRatioIter_of_posDef`,
  `exists_orth_mul_of_isTraceRatioMax_of_gap_posDef`, `trClassifierScore`,
  `trClassifierScore_mul_orth`, `isMinOn_trClassifierScore_mul_orth_iff`,
  `trClassifierScore_eq_of_isTraceRatioMax_of_gap`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma norm_toLp_transpose_mulVec_sq_eq_trace_vecMulVec {p k : ℕ}
    (V : Matrix (Fin p) (Fin k) ℝ) (u : Fin p → ℝ) :
    ‖WithLp.toLp 2 (Vᵀ *ᵥ u)‖ ^ 2 = (Vᵀ * vecMulVec u u * V).trace := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma trace_finOne_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin 1) ℝ) :
    (Vᵀ * M * V).trace = (fun i ↦ V i 0) ⬝ᵥ M *ᵥ (fun i ↦ V i 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stiefel_finOne_col_ne_zero {p : ℕ} {V : Matrix (Fin p) (Fin 1) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin p) (Fin 1)) : (fun i ↦ V i 0) ≠ 0 := fun h0 ↦ by
  have h1 := congr_fun₂ (isOrthonormalCols_iff.mp hV) 0 0
  have hcol : ∀ i : Fin p, V i 0 = 0 := fun i ↦ congr_fun h0 i
  simp [Matrix.mul_apply, hcol] at h1

private lemma normalize_finOne_mem_stiefel {p : ℕ} {v : Fin p → ℝ} (hv : v ≠ 0) :
    (Matrix.of fun i (_ : Fin 1) ↦ (‖WithLp.toLp 2 v‖⁻¹) * v i) ∈
      stiefelMatrixSet (Fin p) (Fin 1) := by
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h0 ↦ hv (by
    ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp i) h0)
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
  have hsq : ∑ x : Fin p, v x ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm
  calc ∑ x : Fin p, (‖WithLp.toLp 2 v‖⁻¹ * v x) * (‖WithLp.toLp 2 v‖⁻¹ * v x)
      = (‖WithLp.toLp 2 v‖⁻¹) ^ 2 * ∑ x : Fin p, v x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne')]

private lemma sqrt_isSymm_aux {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

end PrivateHelpers

/-! ### 1. Projected Scatter Trace Identities and `k = 1` Equivalence -/

section ProjectedScatterAndDimOne

/-- **Projected between-class scatter identity**: for `N = ∑ j, n j > 0` and
`V ∈ ℝ^{p × k}`, `∑ j, n_j ‖Vᵀ (x̄_j - x̄)‖₂² = N * tr(Vᵀ B V)`. -/
theorem sum_proj_between_norm_sq_eq {g p k : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hN : 0 < ∑ j : Fin g, n j)
    (V : Matrix (Fin p) (Fin k) ℝ) :
    ∑ j : Fin g, (n j : ℝ) *
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (sampleGroupMean x j - sampleOverallMean x))‖ ^ 2 =
      ((∑ j : Fin g, n j : ℕ) : ℝ) * (Vᵀ * classicalBetweenScatter x * V).trace := by
  have hN_ne : ((∑ j : Fin g, n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [classicalBetweenScatter_def, ← Nat.cast_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, Matrix.mul_sum, Matrix.sum_mul,
    trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    norm_toLp_transpose_mulVec_sq_eq_trace_vecMulVec]

/-- **Projected within-class scatter identity**: for `N = ∑ j, n j > 0` and
`V ∈ ℝ^{p × k}`, `∑ j, ∑ h, ‖Vᵀ (x_{jh} - x̄_j)‖₂² = N * tr(Vᵀ W V)`. -/
theorem sum_proj_within_norm_sq_eq {g p k : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hN : 0 < ∑ j : Fin g, n j)
    (V : Matrix (Fin p) (Fin k) ℝ) :
    ∑ j : Fin g, ∑ h : Fin (n j),
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (x j h - sampleGroupMean x j))‖ ^ 2 =
      ((∑ j : Fin g, n j : ℕ) : ℝ) * (Vᵀ * classicalWithinScatter x * V).trace := by
  have hN_ne : ((∑ j : Fin g, n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [classicalWithinScatter_def, ← Nat.cast_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, Matrix.mul_sum, Matrix.sum_mul,
    trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun h _ ↦ norm_toLp_transpose_mulVec_sq_eq_trace_vecMulVec V _

/-- **Classical trace-ratio objective identity**: the ratio of projected between-class and
within-class Euclidean sums of squares equals
`Matrix.traceRatio (classicalBetweenScatter x) (classicalWithinScatter x) V`. -/
theorem traceRatio_classical_eq {g p k : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hN : 0 < ∑ j : Fin g, n j)
    (V : Matrix (Fin p) (Fin k) ℝ) :
    (∑ j : Fin g, (n j : ℝ) *
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (sampleGroupMean x j - sampleOverallMean x))‖ ^ 2) /
      (∑ j : Fin g, ∑ h : Fin (n j),
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (x j h - sampleGroupMean x j))‖ ^ 2) =
      Matrix.traceRatio (classicalBetweenScatter x) (classicalWithinScatter x) V := by
  have hN_ne : ((∑ j : Fin g, n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_proj_between_norm_sq_eq x hN V, sum_proj_within_norm_sq_eq x hN V,
    mul_div_mul_left _ _ hN_ne, Matrix.traceRatio_def]

/-- For `k = 1`, `Matrix.traceRatio B W V` coincides with `fisherRayleigh B W` evaluated on the
sole column of `V`. -/
theorem traceRatio_finOne_eq_fisherRayleigh {p : ℕ} (B W : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin 1) ℝ) :
    Matrix.traceRatio B W V = fisherRayleigh B W (fun i ↦ V i 0) := by
  rw [Matrix.traceRatio_def, fisherRayleigh_def, trace_finOne_eq_dotProduct,
    trace_finOne_eq_dotProduct]

/-- **One-dimensional FDA–TR coincidence (attainment)**: scaling the first generalized eigenvector
`v₀` of `(B, W)` to unit Euclidean norm produces a `Fin p × Fin 1` trace-ratio maximizer attaining
the largest generalized eigenvalue `genEigenvalues hB hW ⟨0, hp⟩`. -/
theorem isTraceRatioMax_first_genEigenvector_normalized {p : ℕ} (hp : 0 < p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    let v₀ : Fin p → ℝ := fun m ↦ genEigenvectorMat hB hW m ⟨0, hp⟩
    let V₁ : Matrix (Fin p) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ (‖WithLp.toLp 2 v₀‖⁻¹) * v₀ i
    Matrix.IsTraceRatioMax B W V₁ ∧
      Matrix.traceRatio B W V₁ = genEigenvalues hB hW ⟨0, hp⟩ := by
  intro v₀ V₁
  obtain ⟨hv₀, hray₀, hmax₀⟩ := isMax_fisherRayleigh_first_genEigenvector hp hB hW
  have hnorm_ne : (‖WithLp.toLp 2 v₀‖⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (norm_pos_iff.mpr fun h0 ↦ hv₀ (by
      ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp i) h0)).ne'
  have hcol : (fun i ↦ V₁ i 0) = (‖WithLp.toLp 2 v₀‖⁻¹) • v₀ := by
    ext i; simp [V₁, Pi.smul_apply, smul_eq_mul]
  have hval : Matrix.traceRatio B W V₁ = genEigenvalues hB hW ⟨0, hp⟩ := by
    rw [traceRatio_finOne_eq_fisherRayleigh, hcol, fisherRayleigh_smul B W hnorm_ne, hray₀]
  refine ⟨(isTraceRatioMax_iff B W V₁).mpr ⟨normalize_finOne_mem_stiefel hv₀, fun U hU ↦ ?_⟩, hval⟩
  change Matrix.traceRatio B W U ≤ Matrix.traceRatio B W V₁
  rw [hval, traceRatio_finOne_eq_fisherRayleigh]
  exact hmax₀ (fun i ↦ U i 0) (stiefel_finOne_col_ne_zero hU)

/-- **One-dimensional optimal trace ratio**: for `p > 0`, symmetric `B`, and SPD `W`,
`Matrix.traceRatioOpt B W 1 = genEigenvalues hB hW ⟨0, hp⟩`. -/
theorem traceRatioOpt_one_eq_genEigenvalues_zero {p : ℕ} (hp : 0 < p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    Matrix.traceRatioOpt B W 1 = genEigenvalues hB hW ⟨0, hp⟩ := by
  obtain ⟨hmax, hval⟩ := isTraceRatioMax_first_genEigenvector_normalized hp hB hW
  rw [← hmax.traceRatio_eq_traceRatioOpt, hval]

/-- **One-dimensional characterization**: a matrix `V ∈ ℝ^{p × 1}` is a trace-ratio maximizer for
`(B, W)` if and only if `V` has unit Euclidean column norm and its column globally maximizes
`fisherRayleigh B W` over all nonzero vectors. -/
theorem isTraceRatioMax_finOne_iff_isMax_fisherRayleigh {p : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} (V : Matrix (Fin p) (Fin 1) ℝ) :
    Matrix.IsTraceRatioMax B W V ↔
      V ∈ stiefelMatrixSet (Fin p) (Fin 1) ∧
        ∀ v : Fin p → ℝ, v ≠ 0 →
          fisherRayleigh B W v ≤ fisherRayleigh B W (fun i ↦ V i 0) := by
  rw [isTraceRatioMax_iff]
  refine ⟨fun ⟨hV, hmax⟩ ↦ ⟨hV, fun v hv ↦ ?_⟩, fun ⟨hV, hmax⟩ ↦ ⟨hV, fun U hU ↦ ?_⟩⟩
  · let U : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ ↦ (‖WithLp.toLp 2 v‖⁻¹) * v i
    have hnorm_ne : (‖WithLp.toLp 2 v‖⁻¹ : ℝ) ≠ 0 :=
      inv_ne_zero (norm_pos_iff.mpr fun h0 ↦ hv (by
        ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp i) h0)).ne'
    have hle := hmax (normalize_finOne_mem_stiefel hv)
    change Matrix.traceRatio B W U ≤ Matrix.traceRatio B W V at hle
    rw [traceRatio_finOne_eq_fisherRayleigh, traceRatio_finOne_eq_fisherRayleigh] at hle
    have hcol : (fun i ↦ U i 0) = (‖WithLp.toLp 2 v‖⁻¹) • v := by
      ext i; simp [U, Pi.smul_apply, smul_eq_mul]
    rwa [hcol, fisherRayleigh_smul B W hnorm_ne] at hle
  · change Matrix.traceRatio B W U ≤ Matrix.traceRatio B W V
    rw [traceRatio_finOne_eq_fisherRayleigh, traceRatio_finOne_eq_fisherRayleigh]
    exact hmax (fun i ↦ U i 0) (stiefel_finOne_col_ne_zero hU)

/-- Every `k = 1` trace-ratio maximizer of a symmetric-SPD pencil `(B, W)` is a generalized
eigenvector of `(B, W)` for the largest generalized eigenvalue `genEigenvalues hB hW ⟨0, hp⟩`. -/
theorem isPencilEigenpair_of_isTraceRatioMax_finOne {p : ℕ} (hp : 0 < p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {V : Matrix (Fin p) (Fin 1) ℝ} (hV : Matrix.IsTraceRatioMax B W V) :
    IsPencilEigenpair B W (genEigenvalues hB hW ⟨0, hp⟩) (fun i ↦ V i 0) := by
  let v : Fin p → ℝ := fun i ↦ V i 0
  let ρ : ℝ := genEigenvalues hB hW ⟨0, hp⟩
  let H : Matrix (Fin p) (Fin p) ℝ := B - ρ • W
  have hv : v ≠ 0 := stiefel_finOne_col_ne_zero hV.mem_stiefelMatrixSet
  have hH_symm : H.IsSymm := by
    rw [IsSymm, transpose_sub, transpose_smul, hB.eq, hW.isHermitian.isSymm.eq]
  have hρ_eq : fisherRayleigh B W v = ρ := by
    rw [← traceRatio_finOne_eq_fisherRayleigh, hV.traceRatio_eq_traceRatioOpt,
      traceRatioOpt_one_eq_genEigenvalues_zero hp hB hW]
  have hmax : ∀ u : Fin p → ℝ, u ⬝ᵥ H *ᵥ u ≤ 0 := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hle := ((isTraceRatioMax_finOne_iff_isMax_fisherRayleigh V).mp hV).2 u hu
      rw [hρ_eq, fisherRayleigh_def, div_le_iff₀ (by
        simpa only [star_trivial] using hW.dotProduct_mulVec_pos hu)] at hle
      simpa only [H, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonpos] using hle
  have hvH : v ⬝ᵥ H *ᵥ v = 0 := by
    have hden : 0 < v ⬝ᵥ W *ᵥ v := by
      simpa only [star_trivial] using hW.dotProduct_mulVec_pos hv
    rw [fisherRayleigh_def, div_eq_iff hden.ne'] at hρ_eq
    simp only [H, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hρ_eq,
      sub_self]
  let w : Fin p → ℝ := H *ᵥ v
  have hw_symm : v ⬝ᵥ H *ᵥ w = w ⬝ᵥ H *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH_symm.eq, dotProduct_comm]
  let a : ℝ := w ⬝ᵥ w
  let b : ℝ := w ⬝ᵥ H *ᵥ w
  have hb : b ≤ 0 := hmax w
  let t : ℝ := a / (1 - b)
  have hquad := hmax (v + t • w)
  have hexp : (v + t • w) ⬝ᵥ H *ᵥ (v + t • w) = 2 * t * a + t ^ 2 * b := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hvH, hw_symm]
    change 0 + t * a + t * (a + t * b) = 2 * t * a + t ^ 2 * b
    ring
  have h1b : 0 < 1 - b := by linarith
  have h2b : 0 < 2 - b := by linarith
  have hcomb : 2 * t * a + t ^ 2 * b = a ^ 2 * (2 - b) / (1 - b) ^ 2 := by
    dsimp only [t]; field_simp [h1b.ne']; ring
  have ha0 : a = 0 := by
    have hle0 : a ^ 2 * (2 - b) / (1 - b) ^ 2 ≤ 0 := by linarith
    have hmul : a ^ 2 * (2 - b) ≤ 0 := by
      have h' := (div_le_iff₀ (sq_pos_of_pos h1b)).mp hle0
      linarith
    have ha_sq : a ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hmul h2b
    exact sq_eq_zero_iff.mp (le_antisymm ha_sq (sq_nonneg a))
  have hw0 : w = 0 := by
    ext i
    have hsum : ∑ j : Fin p, w j ^ 2 = 0 := by
      simpa only [a, dotProduct, sq] using ha0
    exact sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  rw [isPencilEigenpair_iff]
  refine ⟨hv, ?_⟩
  have hsub0 : B *ᵥ v - ρ • (W *ᵥ v) = 0 := by
    simpa only [w, H, sub_mulVec, smul_mulVec] using hw0
  exact sub_eq_zero.mp hsub0

end ProjectedScatterAndDimOne

/-! ### 2. Rank Existence (Proposition 4) and Convex-Combination Constraints -/

section RankAndConvexConstraint

/-- **Proposition 4 (Existence under the within-scatter rank bound)**: if `W ⪰ 0`, `1 ≤ k ≤ p`,
and `p - k + 1 ≤ W.rank`, then the trace ratio problem for `(B, W)` admits a finite maximum on
`Matrix.stiefelMatrixSet (Fin p) (Fin k)` (not even requiring symmetry of `B`). -/
theorem exists_traceRatioMax_of_rank_ge {p k : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hrank : p - k + 1 ≤ W.rank) :
    ∃ V : Matrix (Fin p) (Fin k) ℝ,
      Matrix.IsTraceRatioMax B W V ∧ Matrix.traceRatio B W V = Matrix.traceRatioOpt B W k := by
  obtain ⟨V, hV⟩ := Matrix.exists_isTraceRatioMax_of_rank_ge B hW hk1 (by simpa using hkp)
    (by simpa using hrank)
  exact ⟨V, hV, hV.traceRatio_eq_traceRatioOpt⟩

/-- If `B ⪰ 0`, `W ≻ 0`, and `0 < γ₁ ≤ 1`, then the convex combination
`C = (1 - γ₁) • B + γ₁ • W` is automatically symmetric positive definite. -/
theorem posDef_convexComb_of_posSemidef_posDef {p : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁_le : γ₁ ≤ 1) :
    ((1 - γ₁) • B + γ₁ • W).PosDef := by
  have h1 : ((1 - γ₁) • B).PosSemidef := hB.smul (sub_nonneg.mpr hγ₁_le)
  have h2 : (γ₁ • W).PosDef := hW.smul hγ₁
  have hsymm : ((1 - γ₁) • B + γ₁ • W).IsHermitian := h1.isHermitian.add h2.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg v) (h2.dotProduct_mulVec_pos hv)

/-- Under the convex-combination constraint `Vᵀ ((1 - γ₁) B + γ₁ W) V = I_k` (`γ₁ ≠ 0`),
`tr(Vᵀ W V) = (k - (1 - γ₁) tr(Vᵀ B V)) / γ₁`. -/
theorem trace_within_of_convexComb_orth {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ} {γ₁ : ℝ}
    (hγ₁ : γ₁ ≠ 0) {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : Vᵀ * ((1 - γ₁) • B + γ₁ • W) * V = 1) :
    (Vᵀ * W * V).trace = ((k : ℝ) - (1 - γ₁) * (Vᵀ * B * V).trace) / γ₁ := by
  have htr : (Vᵀ * ((1 - γ₁) • B + γ₁ • W) * V).trace = (k : ℝ) := by
    rw [hV, trace_one, Fintype.card_fin]
  rw [Matrix.mul_add, Matrix.add_mul, trace_add, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, smul_eq_mul] at htr
  exact (eq_div_iff hγ₁).mpr (by linarith)

/-- For any `W ≻ 0`, `1 ≤ k`, and `V ∈ ℝ^{p × k}` satisfying `Vᵀ C V = I_k` for some matrix `C`,
the compressed within-scatter trace `tr(Vᵀ W V)` is strictly positive. -/
theorem trace_within_pos_of_convexComb_orth {p k : ℕ} {C W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hk1 : 1 ≤ k) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * C * V = 1) :
    0 < (Vᵀ * W * V).trace := by
  have hinj : Function.Injective V.mulVec := fun u₁ u₂ h ↦ by
    have h' : (Vᵀ * C * V) *ᵥ u₁ = (Vᵀ * C * V) *ᵥ u₂ := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h]
    rwa [hV, one_mulVec, one_mulVec] at h'
  have hrank : V.rank = k := by
    simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective V).mpr hinj
  have hpd : (Vᵀ * W * V).PosDef := posDef_transpose_mul_of_rank_eq hW hrank
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1⟩⟩
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hei : (Pi.single i (1 : ℝ) : Fin k → ℝ) ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun h0 i
    exact one_ne_zero h1
  have hpos := hpd.dotProduct_mulVec_pos hei
  simpa only [star_trivial, Matrix.diag_apply, single_dotProduct, mulVec_single,
    op_smul_eq_smul, one_smul, col_apply, one_mul] using hpos

/-- **Monotone order equivalence under convex-combination constraint**: for `W ≻ 0`, `0 < γ₁`, and
`1 ≤ k`, on `{V | Vᵀ ((1 - γ₁) B + γ₁ W) V = I_k}` comparing `Matrix.traceRatio B W` is equivalent
to comparing `tr(Vᵀ B V)`. -/
theorem traceRatio_le_iff_trace_between_le_of_convexComb_orth {p k : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hk1 : 1 ≤ k)
    {V₁ V₂ : Matrix (Fin p) (Fin k) ℝ}
    (hV₁ : V₁ᵀ * ((1 - γ₁) • B + γ₁ • W) * V₁ = 1)
    (hV₂ : V₂ᵀ * ((1 - γ₁) • B + γ₁ • W) * V₂ = 1) :
    Matrix.traceRatio B W V₁ ≤ Matrix.traceRatio B W V₂ ↔
      (V₁ᵀ * B * V₁).trace ≤ (V₂ᵀ * B * V₂).trace := by
  have hd₁ : 0 < (V₁ᵀ * W * V₁).trace := trace_within_pos_of_convexComb_orth hW hk1 hV₁
  have hd₂ : 0 < (V₂ᵀ * W * V₂).trace := trace_within_pos_of_convexComb_orth hW hk1 hV₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  rw [Matrix.traceRatio_def, Matrix.traceRatio_def, div_le_div_iff₀ hd₁ hd₂,
    trace_within_of_convexComb_orth hγ₁.ne' hV₁, trace_within_of_convexComb_orth hγ₁.ne' hV₂]
  have hid :
      (V₁ᵀ * B * V₁).trace * (((k : ℝ) - (1 - γ₁) * (V₂ᵀ * B * V₂).trace) / γ₁) -
        (V₂ᵀ * B * V₂).trace * (((k : ℝ) - (1 - γ₁) * (V₁ᵀ * B * V₁).trace) / γ₁) =
      ((k : ℝ) / γ₁) * ((V₁ᵀ * B * V₁).trace - (V₂ᵀ * B * V₂).trace) := by
    field_simp [hγ₁.ne']; ring
  constructor
  · intro hle
    have hnonpos : ((k : ℝ) / γ₁) * ((V₁ᵀ * B * V₁).trace - (V₂ᵀ * B * V₂).trace) ≤ 0 := by
      linarith
    have hdiff := nonpos_of_mul_nonpos_right hnonpos (div_pos hk_pos hγ₁)
    linarith
  · intro hle
    have hnonpos : ((k : ℝ) / γ₁) * ((V₁ᵀ * B * V₁).trace - (V₂ᵀ * B * V₂).trace) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos hk_pos hγ₁).le (sub_nonpos.mpr hle)
    linarith

/-- Maximizing `Matrix.traceRatio B W` over `{V | Vᵀ ((1 - γ₁) B + γ₁ W) V = I_k}` is equivalent
to maximizing `tr(Vᵀ B V)` over the same constraint set. -/
theorem isMaxOn_traceRatio_convexComb_iff {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hk1 : 1 ≤ k) {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : Vᵀ * ((1 - γ₁) • B + γ₁ • W) * V = 1) :
    IsMaxOn (Matrix.traceRatio B W)
        {U : Matrix (Fin p) (Fin k) ℝ | Uᵀ * ((1 - γ₁) • B + γ₁ • W) * U = 1} V ↔
      IsMaxOn (fun U : Matrix (Fin p) (Fin k) ℝ ↦ (Uᵀ * B * U).trace)
        {U : Matrix (Fin p) (Fin k) ℝ | Uᵀ * ((1 - γ₁) • B + γ₁ • W) * U = 1} V :=
  ⟨fun h _ hU ↦ (traceRatio_le_iff_trace_between_le_of_convexComb_orth hW hγ₁ hk1 hU hV).mp (h hU),
   fun h _ hU ↦ (traceRatio_le_iff_trace_between_le_of_convexComb_orth hW hγ₁ hk1 hU hV).mpr (h hU)⟩

/-- Forward generalized eigenpair transfer: every eigenpair `(λ, v)` of `(B, W)` with
`(1 - γ₁) λ + γ₁ ≠ 0` is an eigenpair of `(B, (1 - γ₁) B + γ₁ W)` with eigenvalue
`λ / ((1 - γ₁) λ + γ₁)`. -/
theorem isPencilEigenpair_convexComb_of_isPencilEigenpair {p : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} {γ₁ lam : ℝ} {v : Fin p → ℝ}
    (h : IsPencilEigenpair B W lam v) (hden : (1 - γ₁) * lam + γ₁ ≠ 0) :
    IsPencilEigenpair B ((1 - γ₁) • B + γ₁ • W) (lam / ((1 - γ₁) * lam + γ₁)) v := by
  rw [isPencilEigenpair_iff]
  refine ⟨h.ne_zero, ?_⟩
  rw [add_mulVec, smul_mulVec, smul_mulVec, h.mulVec_eq, smul_smul, ← add_smul, smul_smul,
    div_mul_cancel₀ _ hden]

/-- Reverse generalized eigenpair transfer: every eigenpair `(μ, v)` of
`(B, (1 - γ₁) B + γ₁ W)` with `γ₁ ≠ 0` and `1 - (1 - γ₁) μ ≠ 0` is an eigenpair of `(B, W)`
with eigenvalue `(μ * γ₁) / (1 - (1 - γ₁) μ)`. -/
theorem isPencilEigenpair_of_isPencilEigenpair_convexComb {p : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} {γ₁ μ : ℝ} {v : Fin p → ℝ}
    (h : IsPencilEigenpair B ((1 - γ₁) • B + γ₁ • W) μ v) (hden : 1 - (1 - γ₁) * μ ≠ 0) :
    IsPencilEigenpair B W ((μ * γ₁) / (1 - (1 - γ₁) * μ)) v := by
  rw [isPencilEigenpair_iff]
  refine ⟨h.ne_zero, ?_⟩
  have heq : B *ᵥ v = (μ * (1 - γ₁)) • (B *ᵥ v) + (μ * γ₁) • (W *ᵥ v) := by
    simpa only [add_mulVec, smul_mulVec, smul_add, smul_smul] using h.mulVec_eq
  have hsub : (1 - (1 - γ₁) * μ) • (B *ᵥ v) = (μ * γ₁) • (W *ᵥ v) := by
    rw [sub_smul, one_smul, mul_comm (1 - γ₁) μ]
    exact sub_eq_of_eq_add' heq
  have hmul := congrArg ((1 - (1 - γ₁) * μ)⁻¹ • ·) hsub
  simpa only [smul_smul, inv_mul_cancel₀ hden, one_smul, div_eq_inv_mul] using hmul

private lemma genEigenvalues_eq_of_isPencilEigenbasis_antitone {p : ℕ}
    {B C V : Matrix (Fin p) (Fin p) ℝ} {μ : Fin p → ℝ}
    (hB : B.IsSymm) (hC : C.PosDef) (hbasis : IsPencilEigenbasis B C V μ)
    (hμ : Antitone μ) (i : Fin p) :
    genEigenvalues hB hC i = μ i := by
  let R : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt C
  have hR_symm : Rᵀ = R := sqrt_isSymm_aux C
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hR_det : IsUnit R.det :=
    (isUnit_iff_isUnit_det R).mp (IsStrictlyPositive.isUnit_cfcSqrt C hC.isStrictlyPositive)
  let U : Matrix (Fin p) (Fin p) ℝ := R * V
  have hUtU : Uᵀ * U = 1 := by
    calc Uᵀ * U = Vᵀ * (R * R) * V := by
          simp only [U, transpose_mul, hR_symm, Matrix.mul_assoc]
      _ = 1 := by rw [hR_sq, (isPencilEigenbasis_iff.mp hbasis).1]
  have hU_orth : Orthonormal ℝ (fun j : Fin p ↦ WithLp.toLp 2 (U.col j)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab := congr_fun₂ hUtU a b
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      transpose_apply, Matrix.one_apply, Matrix.col_apply, mul_comm] using hab
  have : Nonempty (Fin p) := ⟨i⟩
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hU_orth.linearIndependent
    finrank_euclideanSpace.symm
  let b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    b₀.toOrthonormalBasis (by simpa only [b₀, coe_basisOfLinearIndependentOfCardEqFinrank] using
      hU_orth)
  have hb_apply : ∀ j : Fin p, b j = WithLp.toLp 2 (U.col j) := fun j ↦ by
    have h1 := congrFun (Module.Basis.coe_toOrthonormalBasis b₀ (by
      simpa only [b₀, coe_basisOfLinearIndependentOfCardEqFinrank] using hU_orth)) j
    simpa only [b₀, coe_basisOfLinearIndependentOfCardEqFinrank] using h1
  have hM := isHermitian_whitenedMat hB hC
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  have hRU : R⁻¹ * U = V := by
    dsimp only [U]; rw [← Matrix.mul_assoc, nonsing_inv_mul R hR_det, Matrix.one_mul]
  have hMU : whitenedMat B hC * U = U * diagonal μ := by
    have hV_eig : B * V = C * V * diagonal μ := hbasis.mul_eq_mul_diagonal
    calc whitenedMat B hC * U
        = R⁻¹ * (B * (R⁻¹ * U)) := by rw [whitenedMat_def]; simp only [R, Matrix.mul_assoc]
      _ = R⁻¹ * (C * V * diagonal μ) := by rw [hRU, hV_eig]
      _ = (R⁻¹ * R) * R * V * diagonal μ := by rw [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = U * diagonal μ := by rw [nonsing_inv_mul R hR_det, Matrix.one_mul]
  have heig : ∀ j : Fin p, (whitenedMat B hC).toEuclideanLin (b j) = μ j • b j := fun j ↦ by
    rw [hb_apply j]
    ext a
    have hentry := congr_fun₂ hMU a j
    rw [mul_diagonal] at hentry
    simpa only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.mul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using hentry
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT finrank_euclideanSpace_fin
    b hμ heig
  have hcast := LinearMap.IsSymmetric.eigenvalues_cast hT finrank_euclideanSpace
    finrank_euclideanSpace_fin (Fintype.card_fin p) (Fin.cast (Fintype.card_fin p).symm i)
  have hcast_i : Fin.cast (Fintype.card_fin p) (Fin.cast (Fintype.card_fin p).symm i) = i :=
    Fin.ext rfl
  rw [genEigenvalues_def, IsHermitian.eigenvalues₀, hcast, hcast_i, congrFun heq i]

/-- **Exact generalized eigenvalue map for convex-combination metrics**: for symmetric `B`, SPD `W`,
`0 < γ₁`, and SPD `C = (1 - γ₁) B + γ₁ W`, the sorted generalized eigenvalues of `(B, C)` are
`λ_i(B, C) = λ_i(B, W) / ((1 - γ₁) λ_i(B, W) + γ₁)` in the exact same order. -/
theorem genEigenvalues_convexComb_eq {p : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hC : ((1 - γ₁) • B + γ₁ • W).PosDef) (i : Fin p) :
    genEigenvalues hB hC i =
      genEigenvalues hB hW i / ((1 - γ₁) * genEigenvalues hB hW i + γ₁) := by
  let C := (1 - γ₁) • B + γ₁ • W
  let V₀ := genEigenvectorMat hB hW
  let lam := genEigenvalues hB hW
  let c : Fin p → ℝ := fun j ↦ (1 - γ₁) * lam j + γ₁
  let μ : Fin p → ℝ := fun j ↦ lam j / c j
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hV₀W, hV₀B⟩ := isPencilEigenbasis_iff.mp hbasis
  have hV₀C : V₀ᵀ * C * V₀ = diagonal c := by
    calc V₀ᵀ * C * V₀
        = (1 - γ₁) • (V₀ᵀ * B * V₀) + γ₁ • (V₀ᵀ * W * V₀) := by
            simp only [C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 - γ₁) • diagonal lam + γ₁ • (1 : Matrix (Fin p) (Fin p) ℝ) := by rw [hV₀B, hV₀W]
      _ = diagonal c := by
            ext a b; by_cases hab : a = b
            · subst hab; simp [c]
            · simp [hab]
  have hc_pos : ∀ j : Fin p, 0 < c j := fun j ↦ by
    have hv : (fun m ↦ V₀ m j) ≠ 0 := hbasis.col_ne_zero j
    have hq : (fun m ↦ V₀ m j) ⬝ᵥ C *ᵥ (fun m ↦ V₀ m j) = c j := by
      have hentry := congr_fun₂ hV₀C j j
      rw [Matrix.mul_assoc, diagonal_apply_eq] at hentry
      simpa only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using hentry
    rw [← hq]; simpa only [star_trivial] using hC.dotProduct_mulVec_pos hv
  let D : Matrix (Fin p) (Fin p) ℝ := diagonal fun j ↦ (Real.sqrt (c j))⁻¹
  let VC : Matrix (Fin p) (Fin p) ℝ := V₀ * D
  have hD_sq : ∀ j : Fin p, (Real.sqrt (c j))⁻¹ * c j * (Real.sqrt (c j))⁻¹ = 1 := fun j ↦ by
    have hs : Real.sqrt (c j) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos j)).ne'
    have hsq : Real.sqrt (c j) ^ 2 = c j := Real.sq_sqrt (hc_pos j).le
    field_simp [hs]
    linarith
  have hVC_C : VCᵀ * C * VC = 1 := by
    calc VCᵀ * C * VC
        = D * (V₀ᵀ * C * V₀) * D := by
            simp only [VC, D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = D * diagonal c * D := by rw [hV₀C]
      _ = 1 := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [hD_sq]
            · simp [hab]
  have hVC_B : VCᵀ * B * VC = diagonal μ := by
    calc VCᵀ * B * VC
        = D * (V₀ᵀ * B * V₀) * D := by
            simp only [VC, D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = D * diagonal lam * D := by rw [hV₀B]
      _ = diagonal μ := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab
              simp only [diagonal_apply_eq, μ]
              have hs : Real.sqrt (c a) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos a)).ne'
              have hsq : Real.sqrt (c a) ^ 2 = c a := Real.sq_sqrt (hc_pos a).le
              calc (Real.sqrt (c a))⁻¹ * lam a * (Real.sqrt (c a))⁻¹
                  = lam a / (Real.sqrt (c a) ^ 2) := by field_simp [hs]
                _ = lam a / c a := by rw [hsq]
            · simp [hab]
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    have hlam : lam b ≤ lam a := genEigenvalues_antitone hB hW hab
    dsimp only [μ]
    rw [div_le_div_iff₀ (hc_pos b) (hc_pos a)]
    have hdiff : lam a * c b - lam b * c a = γ₁ * (lam a - lam b) := by dsimp only [c]; ring
    nlinarith
  exact genEigenvalues_eq_of_isPencilEigenbasis_antitone hB hC
    (isPencilEigenbasis_iff.mpr ⟨hVC_C, hVC_B⟩) hμ_anti i

/-- **Convex-combination constraint renders FDA**: for symmetric `B`, SPD `W`, `0 < γ₁`, SPD
`C = (1 - γ₁) B + γ₁ W`, and `1 ≤ k ≤ p`, scaling the first `k` generalized eigenvectors of
`(B, W)` to be `C`-orthonormal produces a matrix spanning the exact same `k`-dimensional FDA
subspace that globally maximizes `Matrix.traceRatio B W` over `{U | Uᵀ C U = I_k}`. -/
theorem isMaxOn_traceRatio_convexComb_firstCols {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef) {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hC : ((1 - γ₁) • B + γ₁ • W).PosDef) :
    let C := (1 - γ₁) • B + γ₁ • W
    let V_C : Matrix (Fin p) (Fin k) ℝ :=
      (genEigenvectorMat hB hW).submatrix id (Fin.castLE hkp) *
        diagonal (fun i : Fin k ↦
          (Real.sqrt ((1 - γ₁) * genEigenvalues hB hW (Fin.castLE hkp i) + γ₁))⁻¹)
    V_Cᵀ * C * V_C = 1 ∧
      LinearMap.range V_C.mulVecLin =
        LinearMap.range ((genEigenvectorMat hB hW).submatrix id (Fin.castLE hkp)).mulVecLin ∧
      IsMaxOn (Matrix.traceRatio B W)
        {U : Matrix (Fin p) (Fin k) ℝ | Uᵀ * C * U = 1} V_C := by
  intro C V_C
  let V₀ := genEigenvectorMat hB hW
  let lam := genEigenvalues hB hW
  let c : Fin k → ℝ := fun i ↦ (1 - γ₁) * lam (Fin.castLE hkp i) + γ₁
  let V_FDA : Matrix (Fin p) (Fin k) ℝ := V₀.submatrix id (Fin.castLE hkp)
  let D : Matrix (Fin k) (Fin k) ℝ := diagonal fun i ↦ (Real.sqrt (c i))⁻¹
  have hbasis := isPencilEigenbasis_genEigenvectorMat hB hW
  obtain ⟨hV₀W, hV₀B⟩ := isPencilEigenbasis_iff.mp hbasis
  have hsubW : V_FDAᵀ * W * V_FDA = 1 :=
    hbasis.transpose_submatrix_mul_mul_eq_one (Fin.castLE_injective hkp)
  have hsubB : V_FDAᵀ * B * V_FDA = diagonal (fun i ↦ lam (Fin.castLE hkp i)) := by
    ext a b
    have h1 : (V_FDAᵀ * B * V_FDA) a b =
        (V₀ᵀ * B * V₀) (Fin.castLE hkp a) (Fin.castLE hkp b) := by
      simp [V_FDA, Matrix.mul_apply]
    rw [h1, hV₀B, diagonal_apply, diagonal_apply]
    simp [lam, (Fin.castLE_injective hkp).eq_iff]
  have hsubC : V_FDAᵀ * C * V_FDA = diagonal c := by
    calc V_FDAᵀ * C * V_FDA
        = (1 - γ₁) • (V_FDAᵀ * B * V_FDA) + γ₁ • (V_FDAᵀ * W * V_FDA) := by
            simp only [C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = diagonal c := by
            rw [hsubB, hsubW]; ext a b; by_cases hab : a = b
            · subst hab; simp [c]
            · simp [hab]
  have hc_pos : ∀ i : Fin k, 0 < c i := fun i ↦ by
    have hv : (fun m ↦ V₀ m (Fin.castLE hkp i)) ≠ 0 := hbasis.col_ne_zero _
    have hq :
        (fun m ↦ V₀ m (Fin.castLE hkp i)) ⬝ᵥ C *ᵥ (fun m ↦ V₀ m (Fin.castLE hkp i)) = c i := by
      have hentry := congr_fun₂ hsubC i i
      rw [Matrix.mul_assoc, diagonal_apply_eq] at hentry
      simpa only [V_FDA, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, mulVec,
        dotProduct] using hentry
    rw [← hq]; simpa only [star_trivial] using hC.dotProduct_mulVec_pos hv
  have hVC_C : V_Cᵀ * C * V_C = 1 := by
    change (V_FDA * D)ᵀ * C * (V_FDA * D) = 1
    calc (V_FDA * D)ᵀ * C * (V_FDA * D)
        = D * (V_FDAᵀ * C * V_FDA) * D := by
            simp only [D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = D * diagonal c * D := by rw [hsubC]
      _ = 1 := by
            rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab
              simp only [diagonal_apply_eq, Matrix.one_apply_eq]
              have hs : Real.sqrt (c a) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos a)).ne'
              have hsq : Real.sqrt (c a) ^ 2 = c a := Real.sq_sqrt (hc_pos a).le
              field_simp [hs]
              linarith
            · simp [hab]
  have hVC_B : (V_Cᵀ * B * V_C).trace =
      ∑ i : Fin k, genEigenvalues hB hC (Fin.castLE hkp i) := by
    have hmat :
        V_Cᵀ * B * V_C = diagonal (fun i : Fin k ↦ genEigenvalues hB hC (Fin.castLE hkp i)) := by
      change (V_FDA * D)ᵀ * B * (V_FDA * D) = _
      calc (V_FDA * D)ᵀ * B * (V_FDA * D)
          = D * (V_FDAᵀ * B * V_FDA) * D := by
              simp only [D, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
        _ = D * diagonal (fun i ↦ lam (Fin.castLE hkp i)) * D := by rw [hsubB]
        _ = diagonal (fun i : Fin k ↦ genEigenvalues hB hC (Fin.castLE hkp i)) := by
              rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
              ext a b; by_cases hab : a = b
              · subst hab
                simp only [diagonal_apply_eq, genEigenvalues_convexComb_eq hB hW hγ₁ hC]
                have hs : Real.sqrt (c a) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos a)).ne'
                have hsq : Real.sqrt (c a) ^ 2 = c a := Real.sq_sqrt (hc_pos a).le
                change (Real.sqrt (c a))⁻¹ * lam (Fin.castLE hkp a) * (Real.sqrt (c a))⁻¹ =
                  lam (Fin.castLE hkp a) / c a
                calc (Real.sqrt (c a))⁻¹ * lam (Fin.castLE hkp a) * (Real.sqrt (c a))⁻¹
                    = lam (Fin.castLE hkp a) / (Real.sqrt (c a) ^ 2) := by field_simp [hs]
                  _ = lam (Fin.castLE hkp a) / c a := by rw [hsq]
              · simp [hab]
    rw [hmat, trace_diagonal]
  have hrange : LinearMap.range V_C.mulVecLin = LinearMap.range V_FDA.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨D *ᵥ u, by
        change V_FDA *ᵥ (D *ᵥ u) = (V_FDA * D) *ᵥ u
        rw [mulVec_mulVec]⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨diagonal (fun i ↦ Real.sqrt (c i)) *ᵥ u, ?_⟩
      change (V_FDA * D) *ᵥ (diagonal (fun i ↦ Real.sqrt (c i)) *ᵥ u) = V_FDA *ᵥ u
      rw [mulVec_mulVec, Matrix.mul_assoc, diagonal_mul_diagonal]
      have hDI : diagonal (fun i ↦ (Real.sqrt (c i))⁻¹ * Real.sqrt (c i)) = 1 := by
        ext a b; by_cases hab : a = b
        · subst hab; simp [(Real.sqrt_pos.mpr (hc_pos a)).ne']
        · simp [hab]
      rw [hDI, Matrix.mul_one]
  refine ⟨hVC_C, hrange, (isMaxOn_traceRatio_convexComb_iff hW hγ₁ hk1 hVC_C).mpr fun U hU ↦ ?_⟩
  change (Uᵀ * B * U).trace ≤ (V_Cᵀ * B * V_C).trace
  rw [hVC_B]
  exact trace_transpose_mul_le_sum_genEigenvalues_of_orth hkp hB hC hU

end RankAndConvexConstraint

/-! ### 3. Algorithm 1 Convergence, Spectral-Gap Uniqueness, and TR Classifier Invariance -/

section AlgorithmAndClassifier

/-- **Global convergence of Algorithm 1** on `Fin p`: for SPD `W` and `1 ≤ k ≤ p`, the objective
values `Matrix.traceRatio B W (V t)` of any trace-ratio iteration converge to
`Matrix.traceRatioOpt B W k`. -/
theorem tendsto_traceRatioIter_of_posDef {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hk1 : 1 ≤ k) (hkp : k ≤ p) {V : ℕ → Matrix (Fin p) (Fin k) ℝ}
    (hV : Matrix.IsTraceRatioIter B W V) :
    Filter.Tendsto (fun t ↦ Matrix.traceRatio B W (V t)) Filter.atTop
      (nhds (Matrix.traceRatioOpt B W k)) :=
  hV.tendsto_traceRatioOpt (by simpa using hkp) fun _ hU ↦
    Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hU

/-- **Uniqueness up to right orthogonal rotation under a spectral gap** on `Fin p`: if `B` is
symmetric, `W ≻ 0`, `1 ≤ k < p`, and `B - ρ* W` has a strict gap between its `k`-th and
`(k + 1)`-st largest eigenvalues, then any two trace-ratio maximizers `V₁, V₂` satisfy
`V₂ = V₁ * Q` for some `Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)`. -/
theorem exists_orth_mul_of_isTraceRatioMax_of_gap_posDef {p k : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    (hk1 : 1 ≤ k) (hk : k < p)
    (hgap : ((isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
          ⟨k, by simpa using hk⟩ <
      ((isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
          ⟨k - 1, by simpa using Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩)
    {V₁ V₂ : Matrix (Fin p) (Fin k) ℝ}
    (hV₁ : Matrix.IsTraceRatioMax B W V₁) (hV₂ : Matrix.IsTraceRatioMax B W V₂) :
    ∃ Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k), V₂ = V₁ * Q :=
  Matrix.exists_orth_mul_of_isTraceRatioMax_of_gap (isHermitian_iff_isSymm.mpr hB) hW.isHermitian
    hk1 (by simpa using hk) (fun _ hU ↦ Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hU)
    hgap hV₁ hV₂

/-- Trace-ratio Euclidean classification score `‖Vᵀ (x - μ_i)‖₂² - 2 log w_i` for assigning
`x ∈ ℝ^p` to group `i` under projection matrix `V ∈ ℝ^{p × k}` and class proportions `w`. -/
def trClassifierScore {g p k : ℕ} (w : Fin g → ℝ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μ : Fin g → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin g) : ℝ :=
  ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - μ i))‖ ^ 2 - 2 * Real.log (w i)

/-- Definitional unfolding of `trClassifierScore`. -/
theorem trClassifierScore_def {g p k : ℕ} (w : Fin g → ℝ) (V : Matrix (Fin p) (Fin k) ℝ)
    (μ : Fin g → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin g) :
    trClassifierScore w V μ x i =
      ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - μ i))‖ ^ 2 - 2 * Real.log (w i) := by rfl

/-- Right multiplication of a projection matrix `V` by a square orthogonal matrix `Q` preserves
projected Euclidean squared norms `‖(V Q)ᵀ u‖₂² = ‖Vᵀ u‖₂²`. -/
theorem norm_toLp_transpose_mul_orth_sq {p k : ℕ} (V : Matrix (Fin p) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    (u : Fin p → ℝ) :
    ‖WithLp.toLp 2 ((V * Q)ᵀ *ᵥ u)‖ ^ 2 = ‖WithLp.toLp 2 (Vᵀ *ᵥ u)‖ ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (isOrthonormalCols_iff.mp hQ)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hdot (z : Fin k → ℝ) : ∑ j : Fin k, z j ^ 2 = z ⬝ᵥ z :=
    Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hdot, hdot, transpose_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, hQQt, one_mulVec]

/-- Right orthogonal invariance of `trClassifierScore`: multiplying `V` on the right by
`Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)` leaves every group score unchanged. -/
theorem trClassifierScore_mul_orth {g p k : ℕ} (w : Fin g → ℝ) (V : Matrix (Fin p) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    (μ : Fin g → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin g) :
    trClassifierScore w (V * Q) μ x i = trClassifierScore w V μ x i := by
  rw [trClassifierScore_def, trClassifierScore_def, norm_toLp_transpose_mul_orth_sq V hQ]

/-- Right orthogonal invariance of the TR classification rule (`argmin_i trClassifierScore`). -/
theorem isMinOn_trClassifierScore_mul_orth_iff {g p k : ℕ} (w : Fin g → ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k))
    (μ : Fin g → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin g) :
    IsMinOn (trClassifierScore w (V * Q) μ x) Set.univ i ↔
      IsMinOn (trClassifierScore w V μ x) Set.univ i := by
  have heq : trClassifierScore w (V * Q) μ x = trClassifierScore w V μ x :=
    funext fun j ↦ trClassifierScore_mul_orth w V hQ μ x j
  rw [heq]

/-- Under a spectral gap of `B - ρ* W`, every trace-ratio maximizer yields the exact same
`trClassifierScore` (and hence the same classifier). -/
theorem trClassifierScore_eq_of_isTraceRatioMax_of_gap {g p k : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    (hk1 : 1 ≤ k) (hk : k < p)
    (hgap : ((isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
          ⟨k, by simpa using hk⟩ <
      ((isHermitian_iff_isSymm.mpr hB).sub
        (hW.isHermitian.smul (IsSelfAdjoint.all (Matrix.traceRatioOpt B W k)))).eigenvalues₀
          ⟨k - 1, by simpa using Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩)
    {V₁ V₂ : Matrix (Fin p) (Fin k) ℝ}
    (hV₁ : Matrix.IsTraceRatioMax B W V₁) (hV₂ : Matrix.IsTraceRatioMax B W V₂)
    (w : Fin g → ℝ) (μ : Fin g → Fin p → ℝ) (x : Fin p → ℝ) (i : Fin g) :
    trClassifierScore w V₂ μ x i = trClassifierScore w V₁ μ x i := by
  obtain ⟨Q, hQ, rfl⟩ :=
    exists_orth_mul_of_isTraceRatioMax_of_gap_posDef hB hW hk1 hk hgap hV₁ hV₂
  exact trClassifierScore_mul_orth w V₁ hQ μ x i

end AlgorithmAndClassifier

end Papers.arxiv_2211_08120
