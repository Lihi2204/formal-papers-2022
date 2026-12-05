module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v1,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TraceRatio
public import Papers.arxiv_2211_08120.FisherDiscriminant

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced-Dimension Monotonicity, Subspace Non-Nesting, and Conjecture 1

Subspace nesting and monotonicity of Fisher's discriminant analysis across reduced dimensions
(Proposition 5), an exact rational `3 × 3` witness of non-nesting for trace-ratio subspaces,
non-increasing optimal trace ratios as a function of reduced dimension (Proposition 6) with a
tight diagonal witness, and Corollary 1 conditional on the canonical open conjecture
`Matrix.TraceRatioNumeratorMonotoneConjecture` (with a non-unique decrease counterexample),
formalized in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Main declarations
- **FDA nesting & Proposition 5**: `fdaCols`, `fdaCols_def`, `fdaCols_apply`,
  `range_fdaCols_le_of_le`, `range_fdaCols_le_succ`, `trace_fdaCols_between_eq`,
  `trace_fdaCols_within_eq`, `trace_fdaCols_between_mono`,
  `trace_fdaCols_between_strictMono_of_le_rank`, `trace_fdaCols_within_strictMono`,
  `traceRatio_fdaCols_eq`, `traceRatio_fdaCols_succ_le`, `traceRatio_fdaCols_antitone`.
- **Non-nesting witness & Proposition 6**: `exists_traceRatioMax_not_nested_fin_three`,
  `traceRatioOpt_succ_le_of_forall_pos`, `traceRatioOpt_antitone_of_posDef`,
  `traceRatioOpt_antitone_of_rank_ge`, `traceRatioOpt_diag_two_four_eq`.
- **Conjecture 1 & Corollary 1**: `trace_within_ratio_ge_between_ratio`,
  `trace_within_mono_of_conjecture`, `exists_nonunique_traceRatioMax_numerator_decrease`
  (using `Matrix.HasUniqueTraceRatioSubspace` and `Matrix.TraceRatioNumeratorMonotoneConjecture`
  from `PaperLib.Analysis.Matrix.TraceRatio`).

## Source correspondence
Corresponds to `arXiv:2211.08120v1` (`RobTRatios_v2.tex`), Section 2.4:
- Section 2.4 FDA nesting & Proposition 5 (unlabelled): `fdaCols`, `range_fdaCols_le_of_le`,
  `range_fdaCols_le_succ`, `trace_fdaCols_between_eq`, `trace_fdaCols_within_eq`,
  `trace_fdaCols_between_mono`, `trace_fdaCols_between_strictMono_of_le_rank`,
  `trace_fdaCols_within_strictMono`, `traceRatio_fdaCols_eq`, `traceRatio_fdaCols_succ_le`,
  `traceRatio_fdaCols_antitone`
- Section 2.4 non-nesting of TR subspaces: `exists_traceRatioMax_not_nested_fin_three`
- `\label{Decrease_of_rho}` (Proposition 6) & remark: `traceRatioOpt_succ_le_of_forall_pos`,
  `traceRatioOpt_antitone_of_posDef`, `traceRatioOpt_antitone_of_rank_ge`,
  `traceRatioOpt_diag_two_four_eq`
- `\label{conj:1}` (Conjecture 1) & Corollary 1: `Matrix.TraceRatioNumeratorMonotoneConjecture`,
  `trace_within_ratio_ge_between_ratio`, `trace_within_mono_of_conjecture`,
  `exists_nonunique_traceRatioMax_numerator_decrease`

## Formalization notes
- `RobTRatios_v2.tex` (`\label{conj:1}`, lines 585–588, and Corollary 1, lines 592–601): the
  stated conjecture and corollary treat `V_TR^{(k)}` as uniquely determined without assuming
  uniqueness of the trace-ratio maximizer subspace. When uniqueness fails (for instance
  `B = diag(20, 2, 2) = 2 W` with `W = diag(10, 1, 1)`), both `tr(Vᵀ B V)` and `tr(Vᵀ W V)` can
  strictly decrease from `k = 1` to `k = 2` (`exists_nonunique_traceRatioMax_numerator_decrease`).
  The formalized conjecture `Matrix.TraceRatioNumeratorMonotoneConjecture` and conditional
  corollary `trace_within_mono_of_conjecture` therefore explicitly assume
  `Matrix.HasUniqueTraceRatioSubspace` at dimensions `k` and `k + 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma trace_finOne_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin 1) ℝ) :
    (Vᵀ * M * V).trace = (fun i ↦ V i 0) ⬝ᵥ M *ᵥ (fun i ↦ V i 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_sub_smul_aux {p k : ℕ} (B W : Matrix (Fin p) (Fin p) ℝ) (ρ : ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) :
    (Vᵀ * (B - ρ • W) * V).trace = (Vᵀ * B * V).trace - ρ * (Vᵀ * W * V).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul]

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

end PrivateHelpers

/-! ### 1. FDA Subspace Nesting and Proposition 5 -/

section FDADimension

/-- The `p × k` matrix `V_FDA^{(k)}` consisting of the first `k` `W`-orthonormal generalized
eigenvectors of `(B, W)`. -/
def fdaCols {p : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {k : ℕ} (hk : k ≤ p) : Matrix (Fin p) (Fin k) ℝ :=
  (genEigenvectorMat hB hW).submatrix id (Fin.castLE hk)

/-- Definitional unfolding of `fdaCols`. -/
theorem fdaCols_def {p : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {k : ℕ} (hk : k ≤ p) :
    fdaCols hB hW hk = (genEigenvectorMat hB hW).submatrix id (Fin.castLE hk) := by rfl

/-- Entrywise evaluation of `fdaCols`. -/
@[simp, grind =]
theorem fdaCols_apply {p : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) (hW : W.PosDef)
    {k : ℕ} (hk : k ≤ p) (i : Fin p) (j : Fin k) :
    fdaCols hB hW hk i j = genEigenvectorMat hB hW i (Fin.castLE hk j) := by rfl

/-- **Nesting of FDA subspaces**: for `k₁ ≤ k₂ ≤ p`, the column space of `fdaCols hB hW` at
dimension `k₁` is contained in that at dimension `k₂`. -/
theorem range_fdaCols_le_of_le {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ p) :
    LinearMap.range (fdaCols hB hW (hk₁₂.trans hk₂)).mulVecLin ≤
      LinearMap.range (fdaCols hB hW hk₂).mulVecLin := by
  rintro _ ⟨u, rfl⟩
  refine ⟨fun j : Fin k₂ ↦ if h : (j : ℕ) < k₁ then u ⟨j.1, h⟩ else 0, ?_⟩
  ext i
  simp only [mulVecLin_apply, mulVec, dotProduct, fdaCols_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin k₂ ↦ (j : ℕ) < k₁)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun j : Fin k₂ ↦ ¬ (j : ℕ) < k₁),
      genEigenvectorMat hB hW i (Fin.castLE hk₂ x) *
        (if h : (x : ℕ) < k₁ then u ⟨x.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hzero, add_zero]
  refine (Finset.sum_nbij (fun j : Fin k₁ ↦ Fin.castLE hk₁₂ j) ?_ ?_ ?_ ?_).symm
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro _ _ _ _ h; exact Fin.castLE_injective hk₁₂ h
  · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; simp only [Fin.val_castLE, j.2, ↓reduceDIte]; rfl

/-- One-step nesting of FDA subspaces: `span(V_FDA^{(k)}) ⊆ span(V_FDA^{(k + 1)})`. -/
theorem range_fdaCols_le_succ {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk1 : k + 1 ≤ p) :
    LinearMap.range (fdaCols hB hW (Nat.le_of_succ_le hk1)).mulVecLin ≤
      LinearMap.range (fdaCols hB hW hk1).mulVecLin :=
  range_fdaCols_le_of_le hB hW (Nat.le_succ k) hk1

/-- **Proposition 5 (FDA between-class trace)**:
`tr((V_FDA^{(k)})ᵀ B V_FDA^{(k)}) = ∑ i : Fin k, λ_i(B, W)`. -/
theorem trace_fdaCols_between_eq {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk : k ≤ p) :
    ((fdaCols hB hW hk)ᵀ * B * fdaCols hB hW hk).trace =
      ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i) :=
  (trace_transpose_mul_eq_sum_genEigenvalues_firstCols hk hB hW).2

/-- **Proposition 5 (FDA within-class trace)**:
`tr((V_FDA^{(k)})ᵀ W V_FDA^{(k)}) = k`. -/
theorem trace_fdaCols_within_eq {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk : k ≤ p) :
    ((fdaCols hB hW hk)ᵀ * W * fdaCols hB hW hk).trace = (k : ℝ) := by
  rw [fdaCols_def, (trace_transpose_mul_eq_sum_genEigenvalues_firstCols hk hB hW).1, trace_one,
    Fintype.card_fin]

/-- **Proposition 5 (nondecreasing FDA between-class trace)**: for `B ⪰ 0` and `W ≻ 0`,
`k ↦ tr((V_FDA^{(k)})ᵀ B V_FDA^{(k)})` is nondecreasing for `k₁ ≤ k₂ ≤ p`. -/
theorem trace_fdaCols_between_mono {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ p) :
    ((fdaCols hB.isHermitian.isSymm hW (hk₁₂.trans hk₂))ᵀ * B *
        fdaCols hB.isHermitian.isSymm hW (hk₁₂.trans hk₂)).trace ≤
      ((fdaCols hB.isHermitian.isSymm hW hk₂)ᵀ * B *
        fdaCols hB.isHermitian.isSymm hW hk₂).trace := by
  rw [trace_fdaCols_between_eq, trace_fdaCols_between_eq]
  have hmap :
      ∑ i : Fin k₁, genEigenvalues hB.isHermitian.isSymm hW (Fin.castLE (hk₁₂.trans hk₂) i) =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk₁₂),
        genEigenvalues hB.isHermitian.isSymm hW (Fin.castLE hk₂ j) := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ genEigenvalues_nonneg hB hW _

/-- **Proposition 5 (strictly increasing FDA between-class trace up to `rank B`)**: for `B ⪰ 0`,
`W ≻ 0`, and `k + 1 ≤ B.rank`, adding the `(k + 1)`-st generalized eigenvector strictly increases
`tr((V_FDA^{(k)})ᵀ B V_FDA^{(k)})`. -/
theorem trace_fdaCols_between_strictMono_of_le_rank {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hW : W.PosDef) (hkr : k + 1 ≤ B.rank) :
    have hkp : k + 1 ≤ p := hkr.trans (by simpa [Fintype.card_fin] using B.rank_le_height)
    ((fdaCols hB.isHermitian.isSymm hW (Nat.le_of_succ_le hkp))ᵀ * B *
        fdaCols hB.isHermitian.isSymm hW (Nat.le_of_succ_le hkp)).trace <
      ((fdaCols hB.isHermitian.isSymm hW hkp)ᵀ * B *
        fdaCols hB.isHermitian.isSymm hW hkp).trace := by
  dsimp only
  have hkp : k + 1 ≤ p := hkr.trans (by simpa [Fintype.card_fin] using B.rank_le_height)
  rw [trace_fdaCols_between_eq, trace_fdaCols_between_eq, Fin.sum_univ_castSucc]
  have hpos : 0 < genEigenvalues hB.isHermitian.isSymm hW (Fin.castLE hkp (Fin.last k)) :=
    (genEigenvalues_pos_iff_lt_rank hB hW _).mpr (by simpa using Nat.lt_of_succ_le hkr)
  have hcast : ∀ i : Fin k,
      Fin.castLE hkp i.castSucc = Fin.castLE (Nat.le_of_succ_le hkp) i := fun _ ↦ rfl
  simp_rw [hcast]
  linarith

/-- **Proposition 5 (strictly increasing FDA within-class trace)**: for `k₁ < k₂ ≤ p`,
`tr((V_FDA^{(k₁)})ᵀ W V_FDA^{(k₁)}) < tr((V_FDA^{(k₂)})ᵀ W V_FDA^{(k₂)})`. -/
theorem trace_fdaCols_within_strictMono {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ p) :
    ((fdaCols hB hW (hk₁₂.le.trans hk₂))ᵀ * W * fdaCols hB hW (hk₁₂.le.trans hk₂)).trace <
      ((fdaCols hB hW hk₂)ᵀ * W * fdaCols hB hW hk₂).trace := by
  rw [trace_fdaCols_within_eq, trace_fdaCols_within_eq]
  exact_mod_cast hk₁₂

/-- **Proposition 5 (FDA trace ratio formula)**:
`Matrix.traceRatio B W (fdaCols hB hW hk) = (∑ i : Fin k, λ_i(B, W)) / k`. -/
theorem traceRatio_fdaCols_eq {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk : k ≤ p) :
    Matrix.traceRatio B W (fdaCols hB hW hk) =
      (∑ i : Fin k, genEigenvalues hB hW (Fin.castLE hk i)) / (k : ℝ) := by
  rw [Matrix.traceRatio_def, trace_fdaCols_between_eq, trace_fdaCols_within_eq]

/-- **Proposition 5 (one-step nonincreasing FDA trace ratio)**: for `1 ≤ k` and `k + 1 ≤ p`,
`ρ(V_FDA^{(k + 1)}) ≤ ρ(V_FDA^{(k)})`. -/
theorem traceRatio_fdaCols_succ_le {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p) :
    Matrix.traceRatio B W (fdaCols hB hW hkp) ≤
      Matrix.traceRatio B W (fdaCols hB hW (Nat.le_of_succ_le hkp)) := by
  rw [traceRatio_fdaCols_eq, traceRatio_fdaCols_eq, Fin.sum_univ_castSucc]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [div_le_div_iff₀ hk1_pos hk_pos, Nat.cast_add, Nat.cast_one]
  have hcast : ∀ i : Fin k,
      Fin.castLE hkp i.castSucc = Fin.castLE (Nat.le_of_succ_le hkp) i := fun _ ↦ rfl
  simp_rw [hcast]
  have hle_sum : (k : ℝ) * genEigenvalues hB hW (Fin.castLE hkp (Fin.last k)) ≤
      ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE (Nat.le_of_succ_le hkp) i) := by
    calc (k : ℝ) * genEigenvalues hB hW (Fin.castLE hkp (Fin.last k))
        = ∑ _i : Fin k, genEigenvalues hB hW (Fin.castLE hkp (Fin.last k)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, genEigenvalues hB hW (Fin.castLE (Nat.le_of_succ_le hkp) i) :=
            Finset.sum_le_sum fun i _ ↦
              genEigenvalues_antitone hB hW (Fin.mk_le_mk.mpr (Nat.le_of_lt i.2))
  nlinarith

/-- **Proposition 5 (nonincreasing FDA trace ratio)**: for `1 ≤ k₁ ≤ k₂ ≤ p`,
`ρ(V_FDA^{(k₂)}) ≤ ρ(V_FDA^{(k₁)})`. -/
theorem traceRatio_fdaCols_antitone {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ p) :
    Matrix.traceRatio B W (fdaCols hB hW hk₂) ≤
      Matrix.traceRatio B W (fdaCols hB hW (hk₁₂.trans hk₂)) := by
  induction k₂, hk₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      exact (traceRatio_fdaCols_succ_le hB hW (hk₁.trans hm) hk₂).trans
        (ih (Nat.le_of_succ_le hk₂))

end FDADimension

/-! ### 2. Exact Rational `3 × 3` Witness of Non-Nesting of TR Subspaces -/

section NonNestingWitness

private def witnessB3 : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec (![1, 2, 0] : Fin 3 → ℝ) ![1, 2, 0]

private def witnessW3 : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal (![1, 4, 1] : Fin 3 → ℝ)

private lemma witnessB3_quad (v : Fin 3 → ℝ) :
    v ⬝ᵥ witnessB3 *ᵥ v = (v 0 + 2 * v 1) ^ 2 := by
  simp only [witnessB3, mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma witnessW3_quad (v : Fin 3 → ℝ) :
    v ⬝ᵥ witnessW3 *ᵥ v = v 0 ^ 2 + 4 * v 1 ^ 2 + v 2 ^ 2 := by
  simp only [witnessW3, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma witness3_trace_finTwo (M : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 2) ℝ) :
    (Vᵀ * M * V).trace =
      (fun i ↦ V i 0) ⬝ᵥ M *ᵥ (fun i ↦ V i 0) + (fun i ↦ V i 1) ⬝ᵥ M *ᵥ (fun i ↦ V i 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, Matrix.mul_apply,
    transpose_apply, mulVec, dotProduct]
  congr 1 <;> (
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma witness3_h2_quad (v : Fin 3 → ℝ) :
    v ⬝ᵥ (witnessB3 - (13 / 10 : ℝ) • witnessW3) *ᵥ v =
      (13 / 410 : ℝ) * (5 * v 0 + 4 * v 1) ^ 2 - (13 / 10 : ℝ) * v 2 ^ 2 -
        (28 / 410 : ℝ) * (4 * v 0 - 5 * v 1) ^ 2 := by
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, witnessB3_quad,
    witnessW3_quad]; ring

private lemma witness3_h2_trace_le {V : Matrix (Fin 3) (Fin 2) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin 3) (Fin 2)) :
    let c₁ : ℝ := ((5 * V 0 0 + 4 * V 1 0) ^ 2 + (5 * V 0 1 + 4 * V 1 1) ^ 2) / 41
    let c₃ : ℝ := ((4 * V 0 0 - 5 * V 1 0) ^ 2 + (4 * V 0 1 - 5 * V 1 1) ^ 2) / 41
    c₁ ≤ 1 ∧ (Vᵀ * (witnessB3 - (13 / 10 : ℝ) • witnessW3) * V).trace =
      -(13 / 5 : ℝ) * (1 - c₁) - (3 / 2 : ℝ) * c₃ := by
  intro c₁ c₃
  have h41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  let u₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ ((Real.sqrt 41)⁻¹) * (![5, 4, 0] : Fin 3 → ℝ) i)
  have hcol_norm (j : Fin 2) : V 0 j ^ 2 + V 1 j ^ 2 + V 2 j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three,
      Fin.isValue, sq] using congr_fun₂ (isOrthonormalCols_iff.mp hV) j j
  have horth : Orthonormal ℝ (fun j : Fin 2 ↦ WithLp.toLp 2 (V.col j)) := by
    rw [orthonormal_iff_ite]; intro a b
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      transpose_apply, Matrix.one_apply, Matrix.col_apply, mul_comm] using
      congr_fun₂ (isOrthonormalCols_iff.mp hV) a b
  have hu₁_norm : ‖u₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [u₁, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_pow two_ne_zero, add_zero]
    rw [show ((Real.sqrt 41)⁻¹ * 5) ^ 2 + ((Real.sqrt 41)⁻¹ * 4) ^ 2 =
      (Real.sqrt 41 ^ 2)⁻¹ * 41 by ring, h41]; norm_num
  have hc₁_eq : ∑ j : Fin 2, ‖⟪WithLp.toLp 2 (V.col j), u₁⟫_ℝ‖ ^ 2 = c₁ := by
    have hterm (j : Fin 2) :
        ‖⟪WithLp.toLp 2 (V.col j), u₁⟫_ℝ‖ ^ 2 = (5 * V 0 j + 4 * V 1 j) ^ 2 / 41 := by
      rw [Real.norm_eq_abs, sq_abs]
      simp only [u₁, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.col_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_mul, add_zero]
      rw [show ((Real.sqrt 41)⁻¹ * 5 * V 0 j + (Real.sqrt 41)⁻¹ * 4 * V 1 j) ^ 2 =
        (5 * V 0 j + 4 * V 1 j) ^ 2 / (Real.sqrt 41 ^ 2) by
          rw [div_eq_mul_inv, ← inv_pow]; ring, h41]
    rw [Fin.sum_univ_two, hterm 0, hterm 1]; dsimp only [c₁]; ring
  refine ⟨by rw [← hc₁_eq, ← hu₁_norm]; exact horth.sum_inner_products_le (s := Finset.univ) u₁,
    ?_⟩
  rw [witness3_trace_finTwo, witness3_h2_quad, witness3_h2_quad]
  have h0 := hcol_norm 0; have h1 := hcol_norm 1
  dsimp only [c₁, c₃]
  linarith [show V 2 0 ^ 2 + V 2 1 ^ 2 = 2 - (V 0 0 ^ 2 + V 1 0 ^ 2 + V 0 1 ^ 2 + V 1 1 ^ 2)
    by linarith]

/-- **Non-nesting of trace-ratio subspaces (exact rational `3 × 3` witness)**: for
`B = [1, 2, 0][1, 2, 0]ᵀ ⪰ 0` and `W = diag(1, 4, 1) ≻ 0`, we have `ρ*(B, W, 1) = 2` and
`ρ*(B, W, 2) = 13 / 10`, maximizers exist at both dimensions, and for EVERY 1D maximizer `V₁` and
EVERY 2D maximizer `V₂`, `col(V₁) ⊄ col(V₂)`. -/
theorem exists_traceRatioMax_not_nested_fin_three :
    ∃ (B W : Matrix (Fin 3) (Fin 3) ℝ), B.PosSemidef ∧ W.PosDef ∧
      Matrix.traceRatioOpt B W 1 = 2 ∧ Matrix.traceRatioOpt B W 2 = 13 / 10 ∧
      (∃ V₁ : Matrix (Fin 3) (Fin 1) ℝ, Matrix.IsTraceRatioMax B W V₁) ∧
      (∃ V₂ : Matrix (Fin 3) (Fin 2) ℝ, Matrix.IsTraceRatioMax B W V₂) ∧
      ∀ (V₁ : Matrix (Fin 3) (Fin 1) ℝ) (V₂ : Matrix (Fin 3) (Fin 2) ℝ),
        Matrix.IsTraceRatioMax B W V₁ → Matrix.IsTraceRatioMax B W V₂ →
        ¬ (LinearMap.range V₁.mulVecLin ≤ LinearMap.range V₂.mulVecLin) := by
  have hB : witnessB3.PosSemidef := by
    simpa only [witnessB3, star_trivial] using
      posSemidef_vecMulVec_self_star (![1, 2, 0] : Fin 3 → ℝ)
  have hW : witnessW3.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h41_sq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  let V1₀ : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ (Real.sqrt 5)⁻¹ * (![2, 1, 0] : Fin 3 → ℝ) i
  have hV1₀_st : V1₀ ∈ stiefelMatrixSet (Fin 3) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [V1₀, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero]
    rw [show (Real.sqrt 5)⁻¹ * 2 * ((Real.sqrt 5)⁻¹ * 2) +
      (Real.sqrt 5)⁻¹ * 1 * ((Real.sqrt 5)⁻¹ * 1) = (Real.sqrt 5 ^ 2)⁻¹ * 5 by ring, h5_sq]
    norm_num
  have hV1₀_rho : Matrix.traceRatio witnessB3 witnessW3 V1₀ = 2 := by
    rw [Matrix.traceRatio_def, trace_finOne_eq_dotProduct, trace_finOne_eq_dotProduct,
      witnessB3_quad, witnessW3_quad]
    simp only [V1₀, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero]
    have hne : (Real.sqrt 5 ^ 2)⁻¹ ≠ 0 := by rw [h5_sq]; norm_num
    rw [show ((Real.sqrt 5)⁻¹ * 2 + 2 * ((Real.sqrt 5)⁻¹ * 1)) ^ 2 =
          (Real.sqrt 5 ^ 2)⁻¹ * 16 by ring,
      show ((Real.sqrt 5)⁻¹ * 2) ^ 2 + 4 * ((Real.sqrt 5)⁻¹ * 1) ^ 2 + 0 ^ 2 =
        (Real.sqrt 5 ^ 2)⁻¹ * 8 by ring, mul_div_mul_left _ _ hne]; norm_num
  have hV1₀_max : Matrix.IsTraceRatioMax witnessB3 witnessW3 V1₀ :=
    (isTraceRatioMax_iff _ _ _).mpr ⟨hV1₀_st, fun U hU ↦ by
      change Matrix.traceRatio witnessB3 witnessW3 U ≤ Matrix.traceRatio witnessB3 witnessW3 V1₀
      rw [hV1₀_rho, Matrix.traceRatio_def,
        div_le_iff₀ (Matrix.trace_transpose_mul_pos_of_posDef hW le_rfl hU),
        trace_finOne_eq_dotProduct, trace_finOne_eq_dotProduct, witnessB3_quad, witnessW3_quad]
      nlinarith [sq_nonneg (U 0 0 - 2 * U 1 0), sq_nonneg (U 2 0)]⟩
  have hopt1 : Matrix.traceRatioOpt witnessB3 witnessW3 1 = 2 := by
    rw [← hV1₀_max.traceRatio_eq_traceRatioOpt, hV1₀_rho]
  let V2₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (Real.sqrt 41)⁻¹ * (![5, 4, 0] : Fin 3 → ℝ) i else (![0, 0, 1] : Fin 3 → ℝ) i
  have hV2₀_st : V2₀ ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a <;> fin_cases b
    · simp only [V2₀, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
        Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      rw [show (Real.sqrt 41)⁻¹ * 5 * ((Real.sqrt 41)⁻¹ * 5) +
        (Real.sqrt 41)⁻¹ * 4 * ((Real.sqrt 41)⁻¹ * 4) = (Real.sqrt 41 ^ 2)⁻¹ * 41 by ring, h41_sq]
      norm_num
    all_goals simp [V2₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hV2₀_rho : Matrix.traceRatio witnessB3 witnessW3 V2₀ = 13 / 10 := by
    rw [Matrix.traceRatio_def,
      div_eq_iff (Matrix.trace_transpose_mul_pos_of_posDef hW (by decide) hV2₀_st).ne']
    have hsub0 : (V2₀ᵀ * (witnessB3 - (13 / 10 : ℝ) • witnessW3) * V2₀).trace = 0 := by
      rw [witness3_trace_finTwo, witness3_h2_quad, witness3_h2_quad]
      simp only [V2₀, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
      rw [show (5 * ((Real.sqrt 41)⁻¹ * 5) + 4 * ((Real.sqrt 41)⁻¹ * 4)) ^ 2 =
            (Real.sqrt 41 ^ 2)⁻¹ * 41 ^ 2 by ring,
        show 4 * ((Real.sqrt 41)⁻¹ * 5) - 5 * ((Real.sqrt 41)⁻¹ * 4) = 0 by ring, h41_sq]
      norm_num
    rw [trace_sub_smul_aux] at hsub0; linarith
  have hV2₀_max : Matrix.IsTraceRatioMax witnessB3 witnessW3 V2₀ :=
    (isTraceRatioMax_iff _ _ _).mpr ⟨hV2₀_st, fun U hU ↦ by
      change Matrix.traceRatio witnessB3 witnessW3 U ≤ Matrix.traceRatio witnessB3 witnessW3 V2₀
      rw [hV2₀_rho, Matrix.traceRatio_def,
        div_le_iff₀ (Matrix.trace_transpose_mul_pos_of_posDef hW (by decide) hU)]
      obtain ⟨hc₁_le, hid⟩ := witness3_h2_trace_le hU
      rw [trace_sub_smul_aux] at hid
      have : 0 ≤ ((4 * U 0 0 - 5 * U 1 0) ^ 2 + (4 * U 0 1 - 5 * U 1 1) ^ 2) / 41 := by positivity
      linarith⟩
  have hopt2 : Matrix.traceRatioOpt witnessB3 witnessW3 2 = 13 / 10 := by
    rw [← hV2₀_max.traceRatio_eq_traceRatioOpt, hV2₀_rho]
  refine ⟨witnessB3, witnessW3, hB, hW, hopt1, hopt2, ⟨V1₀, hV1₀_max⟩, ⟨V2₀, hV2₀_max⟩, ?_⟩
  intro V₁ V₂ hV₁ hV₂ hsub
  have heq1 : (V₁ᵀ * witnessB3 * V₁).trace = 2 * (V₁ᵀ * witnessW3 * V₁).trace := by
    have h := hV₁.traceRatio_eq_traceRatioOpt
    rwa [hopt1, Matrix.traceRatio_def,
      div_eq_iff (Matrix.trace_transpose_mul_pos_of_posDef hW le_rfl hV₁.mem_stiefelMatrixSet).ne']
      at h
  rw [trace_finOne_eq_dotProduct, trace_finOne_eq_dotProduct, witnessB3_quad,
    witnessW3_quad] at heq1
  have hv1_rel : V₁ 0 0 = 2 * V₁ 1 0 ∧ V₁ 2 0 = 0 := by
    have hsq : (V₁ 0 0 - 2 * V₁ 1 0) ^ 2 + 2 * V₁ 2 0 ^ 2 = 0 := by linarith
    have h1 : V₁ 0 0 - 2 * V₁ 1 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (V₁ 2 0)])
    have h2 : V₁ 2 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (V₁ 0 0 - 2 * V₁ 1 0)])
    exact ⟨by linarith, h2⟩
  have hv1_ne : V₁ 1 0 ≠ 0 := fun h0 ↦ stiefel_finOne_col_ne_zero hV₁.mem_stiefelMatrixSet (by
    ext i; fin_cases i <;> simp [hv1_rel.1, hv1_rel.2, h0])
  have heq2 : (V₂ᵀ * (witnessB3 - (13 / 10 : ℝ) • witnessW3) * V₂).trace = 0 := by
    have h := hV₂.traceRatio_eq_traceRatioOpt
    rw [hopt2, Matrix.traceRatio_def, div_eq_iff
      (Matrix.trace_transpose_mul_pos_of_posDef hW (by decide) hV₂.mem_stiefelMatrixSet).ne'] at h
    rw [trace_sub_smul_aux]; linarith
  obtain ⟨hc₁_le, hid2⟩ := witness3_h2_trace_le hV₂.mem_stiefelMatrixSet
  have hc₃_zero : ((4 * V₂ 0 0 - 5 * V₂ 1 0) ^ 2 + (4 * V₂ 0 1 - 5 * V₂ 1 1) ^ 2) / 41 = 0 := by
    have : 0 ≤ ((4 * V₂ 0 0 - 5 * V₂ 1 0) ^ 2 + (4 * V₂ 0 1 - 5 * V₂ 1 1) ^ 2) / 41 := by positivity
    linarith
  have hv2_orth0 : 4 * V₂ 0 0 - 5 * V₂ 1 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (4 * V₂ 0 1 - 5 * V₂ 1 1)])
  have hv2_orth1 : 4 * V₂ 0 1 - 5 * V₂ 1 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (4 * V₂ 0 0 - 5 * V₂ 1 0)])
  obtain ⟨u, hu⟩ : (fun i ↦ V₁ i 0) ∈ LinearMap.range V₂.mulVecLin :=
    hsub ⟨fun _ ↦ 1, by ext i; simp [mulVec, dotProduct]⟩
  have hu0 : V₁ 0 0 = V₂ 0 0 * u 0 + V₂ 0 1 * u 1 := by
    simpa [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hu 0).symm
  have hu1 : V₁ 1 0 = V₂ 1 0 * u 0 + V₂ 1 1 * u 1 := by
    simpa [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hu 1).symm
  have hcontra : 4 * V₁ 0 0 - 5 * V₁ 1 0 = 0 := by
    rw [hu0, hu1]; linear_combination u 0 * hv2_orth0 + u 1 * hv2_orth1
  rw [hv1_rel.1] at hcontra; exact hv1_ne (by linarith)

end NonNestingWitness

/-! ### 3. Monotonicity of Optimal Trace Ratio (Proposition 6) -/

section PropositionSix

/-- **Proposition 6 (weakened positive-denominator form)**: for symmetric `B, W`, `1 ≤ k`,
`k + 1 ≤ p`, and strictly positive denominators `tr(Vᵀ W V) > 0` on both `S_{p, k}` and
`S_{p, k + 1}`, the optimal trace ratio satisfies `ρ*(B, W, k + 1) ≤ ρ*(B, W, k)`. -/
theorem traceRatioOpt_succ_le_of_forall_pos {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.IsSymm) (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p)
    (hWk : ∀ V ∈ Matrix.stiefelMatrixSet (Fin p) (Fin k), 0 < (Vᵀ * W * V).trace)
    (hWk1 : ∀ V ∈ Matrix.stiefelMatrixSet (Fin p) (Fin (k + 1)), 0 < (Vᵀ * W * V).trace) :
    Matrix.traceRatioOpt B W (k + 1) ≤ Matrix.traceRatioOpt B W k := by
  let ρ := Matrix.traceRatioOpt B W k
  have hBh : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  have hWh : W.IsHermitian := isHermitian_iff_isSymm.mpr hW
  let hH : (B - ρ • W).IsHermitian := hBh.sub (hWh.smul (IsSelfAdjoint.all ρ))
  have hk_le : k ≤ Fintype.card (Fin p) := by simpa using Nat.le_of_succ_le hkp
  have hk1_le : k + 1 ≤ Fintype.card (Fin p) := by simpa using hkp
  have hroot : Matrix.dinkelbachVal B W k ρ = 0 :=
    (Matrix.dinkelbachVal_eq_zero_iff hk_le hWk ρ).mpr rfl
  have hsum_zero : ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk_le i) = 0 := by
    rw [← Matrix.dinkelbachVal_eq_sum_top_eigenvalues₀ hBh hWh hk_le ρ, hroot]
  have hlam_nonpos : hH.eigenvalues₀ (Fin.castLE hk1_le (Fin.last k)) ≤ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    have hmul_le : (k : ℝ) * hH.eigenvalues₀ (Fin.castLE hk1_le (Fin.last k)) ≤ 0 := by
      rw [← hsum_zero]
      calc (k : ℝ) * hH.eigenvalues₀ (Fin.castLE hk1_le (Fin.last k))
          = ∑ _i : Fin k, hH.eigenvalues₀ (Fin.castLE hk1_le (Fin.last k)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk_le i) :=
              Finset.sum_le_sum fun i _ ↦
                hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt i.2))
    exact nonpos_of_mul_nonpos_right hmul_le hk_pos
  have hdink_nonpos : Matrix.dinkelbachVal B W (k + 1) ρ ≤ 0 := by
    rw [Matrix.dinkelbachVal_eq_sum_top_eigenvalues₀ hBh hWh hk1_le ρ, Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk1_le i.castSucc) =
        ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE hk_le i) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcast, hsum_zero, zero_add]
    exact hlam_nonpos
  obtain ⟨V₁, hV₁⟩ := Matrix.exists_isTraceRatioMax_of_forall_pos (B := B) hk1_le hWk1
  have htr_le : (V₁ᵀ * (B - ρ • W) * V₁).trace ≤ 0 :=
    (Matrix.trace_sub_smul_le_dinkelbachVal B W ρ hV₁.mem_stiefelMatrixSet).trans hdink_nonpos
  rw [trace_sub_smul_aux] at htr_le
  rw [← hV₁.traceRatio_eq_traceRatioOpt, Matrix.traceRatio_def,
    div_le_iff₀ (hWk1 V₁ hV₁.mem_stiefelMatrixSet)]
  linarith

/-- **Proposition 6 (SPD denominator)**: for symmetric `B`, SPD `W`, and `1 ≤ k₁ ≤ k₂ ≤ p`,
`Matrix.traceRatioOpt B W k₂ ≤ Matrix.traceRatioOpt B W k₁`. -/
theorem traceRatioOpt_antitone_of_posDef {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ p) :
    Matrix.traceRatioOpt B W k₂ ≤ Matrix.traceRatioOpt B W k₁ := by
  induction k₂, hk₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      have hstep :=
        traceRatioOpt_succ_le_of_forall_pos hB hW.isHermitian.isSymm (hk₁.trans hm) hk₂
          (fun _ hU ↦ Matrix.trace_transpose_mul_pos_of_posDef hW (hk₁.trans hm) hU)
          (fun _ hU ↦ Matrix.trace_transpose_mul_pos_of_posDef hW
            (Nat.succ_le_succ (Nat.zero_le m)) hU)
      exact hstep.trans (ih (Nat.le_of_succ_le hk₂))

/-- **Proposition 6 (rank-bound positive-semidefinite denominator)**: for symmetric `B`, `W ⪰ 0`,
`1 ≤ k₁ ≤ k₂ ≤ p`, and `p - k₁ + 1 ≤ W.rank`,
`Matrix.traceRatioOpt B W k₂ ≤ Matrix.traceRatioOpt B W k₁`. -/
theorem traceRatioOpt_antitone_of_rank_ge {p k₁ k₂ : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosSemidef) (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ p)
    (hrank : p - k₁ + 1 ≤ W.rank) :
    Matrix.traceRatioOpt B W k₂ ≤ Matrix.traceRatioOpt B W k₁ := by
  induction k₂, hk₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
      have hstep :=
        traceRatioOpt_succ_le_of_forall_pos hB hW.isHermitian.isSymm (hk₁.trans hm) hk₂
          (fun _ hU ↦ Matrix.trace_transpose_mul_pos_of_rank_ge hW (hk₁.trans hm)
            (by simpa using Nat.le_of_succ_le hk₂)
            (by simpa using (by omega : p - m + 1 ≤ W.rank)) hU)
          (fun _ hU ↦ Matrix.trace_transpose_mul_pos_of_rank_ge hW (by omega)
            (by simpa using hk₂)
            (by simpa using (by omega : p - (m + 1) + 1 ≤ W.rank)) hU)
      exact hstep.trans (ih (Nat.le_of_succ_le hk₂))

/-- **Non-strict monotonicity witness**: for `B = diag(2, 4)` and `W = diag(1, 2)`,
`ρ*(B, W, 1) = ρ*(B, W, 2) = 2`. -/
theorem traceRatioOpt_diag_two_four_eq :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    Matrix.traceRatioOpt B W 1 = 2 ∧ Matrix.traceRatioOpt B W 2 = 2 := by
  intro B W
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBW : B = (2 : ℝ) • W := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, W]; norm_num
  have hconst (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : Matrix.traceRatioOpt B W k = 2 := by
    obtain ⟨V, hV⟩ := Matrix.exists_isTraceRatioMax_of_posDef B hW hk1 (by simpa using hk2)
    have hden : 0 < (Vᵀ * W * V).trace :=
      Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hV.mem_stiefelMatrixSet
    rw [← hV.traceRatio_eq_traceRatioOpt, Matrix.traceRatio_def, hBW, Matrix.mul_smul,
      Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ hden.ne']
  exact ⟨hconst 1 le_rfl (by decide), hconst 2 (by decide) le_rfl⟩

end PropositionSix

/-! ### 4. Conjecture 1 and Corollary 1 -/

section ConjectureAndCorollary

private lemma exists_quad_pos_of_posSemidef_ne_zero {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hBne : B ≠ 0) : ∃ u : Fin p → ℝ, 0 < u ⬝ᵥ B *ᵥ u := by
  by_contra! hle
  have hzero : ∀ v : Fin p → ℝ, v ⬝ᵥ B *ᵥ v = 0 := fun v ↦
    le_antisymm (hle v) (by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg v)
  have hsymm : B.IsSymm := hB.isHermitian.isSymm
  have hbilin : ∀ x y : Fin p → ℝ, x ⬝ᵥ B *ᵥ y = 0 := fun x y ↦ by
    have hxy : y ⬝ᵥ B *ᵥ x = x ⬝ᵥ B *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    have hexp : (x + y) ⬝ᵥ B *ᵥ (x + y) =
        x ⬝ᵥ B *ᵥ x + 2 * (x ⬝ᵥ B *ᵥ y) + y ⬝ᵥ B *ᵥ y := by
      simp only [mulVec_add, dotProduct_add, add_dotProduct, hxy]; ring
    linarith [hzero (x + y), hzero x, hzero y]
  apply hBne; ext i j
  simpa only [single_dotProduct, mulVec_single, op_smul_eq_smul, one_smul, col_apply, one_mul,
    Matrix.zero_apply] using hbilin (Pi.single i 1) (Pi.single j 1)

private lemma ne_zero_of_hasUniqueTraceRatioSubspace {p k : ℕ}
    {B W : Matrix (Fin p) (Fin p) ℝ} (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p)
    (hU : HasUniqueTraceRatioSubspace B W k) : B ≠ 0 := by
  intro hB0; subst hB0
  let shiftMat (s : ℕ) : Matrix (Fin p) (Fin k) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + s then 1 else 0
  have hshift (s : ℕ) (hs : k + s ≤ p) : shiftMat s ∈ stiefelMatrixSet (Fin p) (Fin k) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    simp only [shiftMat, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single ⟨a.1 + s, by omega⟩]
      · simp
      · intro x _ hx; have : (x : ℕ) ≠ (a : ℕ) + s := fun h ↦ hx (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxa : (x : ℕ) = (a : ℕ) + s
        · have hab' : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
          simp [hxa, hab']
        · simp [hxa]
  have hmax (s : ℕ) (hs : k + s ≤ p) :
      Matrix.IsTraceRatioMax (0 : Matrix (Fin p) (Fin p) ℝ) W (shiftMat s) :=
    (isTraceRatioMax_iff 0 W (shiftMat s)).mpr ⟨hshift s hs, fun U _ ↦ by
      change Matrix.traceRatio 0 W U ≤ Matrix.traceRatio 0 W (shiftMat s); simp⟩
  have hproj := congr_fun₂
    ((hasUniqueTraceRatioSubspace_iff 0 W k).mp hU (shiftMat 0) (shiftMat 1)
      (hmax 0 (by omega)) (hmax 1 hkp))
    ⟨0, by omega⟩ ⟨0, by omega⟩
  simp only [orthonormalProjMat_def, shiftMat, Matrix.mul_apply, transpose_apply, Matrix.of_apply,
    add_zero] at hproj
  have hlhs : ∑ j : Fin k, (if (0 : ℕ) = (j : ℕ) then (1 : ℝ) else 0) *
      (if (0 : ℕ) = (j : ℕ) then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj; have : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : ∑ j : Fin k, (if (0 : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) *
      (if (0 : ℕ) = (j : ℕ) + 1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [hlhs, hrhs] at hproj; exact one_ne_zero hproj

/-- **Corollary 1 (pointwise ratio & implication form)**: for nonzero `B ⪰ 0`, `W ≻ 0`, `1 ≤ k`,
`k + 1 ≤ p`, and trace-ratio maximizers `V₁ ∈ ℝ^{p × k}` and `V₂ ∈ ℝ^{p × (k + 1)}`:
1. `0 < tr(V₁ᵀ B V₁)`,
2. `tr(V₂ᵀ B V₂) / tr(V₁ᵀ B V₁) ≤ tr(V₂ᵀ W V₂) / tr(V₁ᵀ W V₁)`,
3. if `tr(V₁ᵀ B V₁) ≤ tr(V₂ᵀ B V₂)` then `tr(V₁ᵀ W V₁) ≤ tr(V₂ᵀ W V₂)`. -/
theorem trace_within_ratio_ge_between_ratio {p k : ℕ} {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) (hBne : B ≠ 0) (hW : W.PosDef) (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p)
    {V₁ : Matrix (Fin p) (Fin k) ℝ} {V₂ : Matrix (Fin p) (Fin (k + 1)) ℝ}
    (hV₁ : Matrix.IsTraceRatioMax B W V₁) (hV₂ : Matrix.IsTraceRatioMax B W V₂) :
    0 < (V₁ᵀ * B * V₁).trace ∧
      (V₂ᵀ * B * V₂).trace / (V₁ᵀ * B * V₁).trace ≤
        (V₂ᵀ * W * V₂).trace / (V₁ᵀ * W * V₁).trace ∧
      ((V₁ᵀ * B * V₁).trace ≤ (V₂ᵀ * B * V₂).trace →
        (V₁ᵀ * W * V₁).trace ≤ (V₂ᵀ * W * V₂).trace) := by
  have hW₁ : 0 < (V₁ᵀ * W * V₁).trace :=
    Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hV₁.mem_stiefelMatrixSet
  have hW₂ : 0 < (V₂ᵀ * W * V₂).trace :=
    Matrix.trace_transpose_mul_pos_of_posDef hW (Nat.succ_le_succ (Nat.zero_le k))
      hV₂.mem_stiefelMatrixSet
  have hB₁_pos : 0 < (V₁ᵀ * B * V₁).trace := by
    obtain ⟨u, hu⟩ := exists_quad_pos_of_posSemidef_ne_zero hB hBne
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    let U₁ : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ ↦ (‖WithLp.toLp 2 u‖⁻¹) * u i
    have hnorm_pos : 0 < ‖WithLp.toLp 2 u‖ := norm_pos_iff.mpr fun h0 ↦ hu_ne (by
      ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp i) h0)
    have hU₁_pos : 0 < (U₁ᵀ * B * U₁).trace := by
      rw [trace_finOne_eq_dotProduct]
      have hcol : (fun i ↦ U₁ i 0) = (‖WithLp.toLp 2 u‖⁻¹) • u := by
        ext i; simp [U₁, Pi.smul_apply, smul_eq_mul]
      rw [hcol, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      positivity
    have h1_le : 1 ≤ Fintype.card (Fin p) := by simpa using Nat.le_trans hk1 (Nat.le_of_succ_le hkp)
    have hlam0_pos : 0 < hB.isHermitian.eigenvalues₀ ⟨0, h1_le⟩ := by
      have hle := Matrix.trace_transpose_mul_le_sum_eigenvalues₀_top hB.isHermitian h1_le
        (normalize_finOne_mem_stiefel hu_ne)
      rw [Fin.sum_univ_one] at hle; exact lt_of_lt_of_le hU₁_pos hle
    have hk_le : k ≤ Fintype.card (Fin p) := by simpa using Nat.le_of_succ_le hkp
    obtain ⟨U, hU_st, hU_tr⟩ :=
      Matrix.exists_stiefel_trace_eq_sum_eigenvalues₀_top hB.isHermitian hk_le
    have hU_Bpos : 0 < (Uᵀ * B * U).trace := by
      rw [hU_tr]
      refine lt_of_lt_of_le hlam0_pos ?_
      exact Finset.single_le_sum
        (f := fun i : Fin k ↦ hB.isHermitian.eigenvalues₀ (Fin.castLE hk_le i))
        (fun _ _ ↦ hB.eigenvalues₀_nonneg _)
        (Finset.mem_univ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1⟩)
    have htr_pos : 0 < Matrix.traceRatio B W V₁ := by
      refine lt_of_lt_of_le ?_ (hV₁.traceRatio_le hU_st)
      rw [Matrix.traceRatio_def]
      exact div_pos hU_Bpos (Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hU_st)
    rwa [Matrix.traceRatio_def, div_pos_iff_of_pos_right hW₁] at htr_pos
  have hrho_le : Matrix.traceRatio B W V₂ ≤ Matrix.traceRatio B W V₁ := by
    rw [hV₁.traceRatio_eq_traceRatioOpt, hV₂.traceRatio_eq_traceRatioOpt]
    exact traceRatioOpt_antitone_of_posDef hB.isHermitian.isSymm hW hk1 (Nat.le_succ k) hkp
  rw [Matrix.traceRatio_def, Matrix.traceRatio_def, div_le_div_iff₀ hW₂ hW₁] at hrho_le
  have hratio : (V₂ᵀ * B * V₂).trace / (V₁ᵀ * B * V₁).trace ≤
      (V₂ᵀ * W * V₂).trace / (V₁ᵀ * W * V₁).trace := by
    rw [div_le_div_iff₀ hB₁_pos hW₁]; linarith
  exact ⟨hB₁_pos, hratio, fun hB_le ↦
    (one_le_div hW₁).mp (((one_le_div hB₁_pos).mpr hB_le).trans hratio)⟩

/-- **Corollary 1 (global conditional form)**: assuming
`Matrix.TraceRatioNumeratorMonotoneConjecture`, for any `B ⪰ 0` and `W ≻ 0` with unique
trace-ratio subspaces at dimensions `k` and `k + 1` (`1 ≤ k`, `k + 1 ≤ p`),
`tr(V₁ᵀ W V₁) ≤ tr(V₂ᵀ W V₂)`. -/
theorem trace_within_mono_of_conjecture (hconj : Matrix.TraceRatioNumeratorMonotoneConjecture)
    {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k + 1 ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (hW : W.PosDef)
    (hU₁ : Matrix.HasUniqueTraceRatioSubspace B W k)
    (hU₂ : Matrix.HasUniqueTraceRatioSubspace B W (k + 1))
    {V₁ : Matrix (Fin p) (Fin k) ℝ} {V₂ : Matrix (Fin p) (Fin (k + 1)) ℝ}
    (hV₁ : Matrix.IsTraceRatioMax B W V₁) (hV₂ : Matrix.IsTraceRatioMax B W V₂) :
    (V₁ᵀ * W * V₁).trace ≤ (V₂ᵀ * W * V₂).trace :=
  (trace_within_ratio_ge_between_ratio hB
      (ne_zero_of_hasUniqueTraceRatioSubspace hk1 hkp hU₁) hW hk1 hkp hV₁ hV₂).2.2
    (Matrix.traceRatioNumeratorMonotoneConjecture_def.mp hconj
      p k hk1 hkp B W hB hW hU₁ hU₂ V₁ V₂ hV₁ hV₂)

/-- **Necessity of subspace uniqueness in Conjecture 1**: for `B = diag(20, 2, 2)` and
`W = diag(10, 1, 1)` (`B = 2 W`), `Matrix.HasUniqueTraceRatioSubspace B W 1` fails, and there exist
trace-ratio maximizers `V₁ ∈ ℝ^{3 × 1}` and `V₂ ∈ ℝ^{3 × 2}` with both
`tr(V₂ᵀ B V₂) = 4 < 20 = tr(V₁ᵀ B V₁)` and `tr(V₂ᵀ W V₂) = 2 < 10 = tr(V₁ᵀ W V₁)`. -/
theorem exists_nonunique_traceRatioMax_numerator_decrease :
    ∃ (B W : Matrix (Fin 3) (Fin 3) ℝ) (V₁ : Matrix (Fin 3) (Fin 1) ℝ)
      (V₂ : Matrix (Fin 3) (Fin 2) ℝ),
      B.PosSemidef ∧ W.PosDef ∧ ¬ Matrix.HasUniqueTraceRatioSubspace B W 1 ∧
        Matrix.IsTraceRatioMax B W V₁ ∧ Matrix.IsTraceRatioMax B W V₂ ∧
        (V₂ᵀ * B * V₂).trace < (V₁ᵀ * B * V₁).trace ∧
        (V₂ᵀ * W * V₂).trace < (V₁ᵀ * W * V₁).trace := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![20, 2, 2]
  let W : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![10, 1, 1]
  have hB : B.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBW : B = (2 : ℝ) • W := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, W]; norm_num
  have hmax_of_st {k : ℕ} (hk1 : 1 ≤ k) {V : Matrix (Fin 3) (Fin k) ℝ}
      (hV : V ∈ stiefelMatrixSet (Fin 3) (Fin k)) : Matrix.IsTraceRatioMax B W V := by
    have hconst {U : Matrix (Fin 3) (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet (Fin 3) (Fin k)) :
        Matrix.traceRatio B W U = 2 := by
      have hden := Matrix.trace_transpose_mul_pos_of_posDef hW hk1 hU
      rw [Matrix.traceRatio_def, hBW, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
        mul_div_cancel_right₀ _ hden.ne']
    exact (isTraceRatioMax_iff B W V).mpr ⟨hV, fun U hU ↦ by
      change Matrix.traceRatio B W U ≤ Matrix.traceRatio B W V; rw [hconst hU, hconst hV]⟩
  let V₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V₁' : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let V₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  have hmax₁ := hmax_of_st (V := V₁) le_rfl (by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [V₁, Matrix.mul_apply])
  have hmax₁' := hmax_of_st (V := V₁') le_rfl (by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [V₁', Matrix.mul_apply])
  have hmax₂ := hmax_of_st (V := V₂) (by decide) (by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b; fin_cases a <;> fin_cases b <;> simp [V₂, Matrix.mul_apply, Fin.sum_univ_three])
  have hnotU : ¬ Matrix.HasUniqueTraceRatioSubspace B W 1 := fun hU ↦ by
    have h00 := congr_fun₂ ((hasUniqueTraceRatioSubspace_iff B W 1).mp hU V₁ V₁' hmax₁ hmax₁') 0 0
    simp [orthonormalProjMat_def, V₁, V₁', Matrix.mul_apply] at h00
  have hB1 : (V₁ᵀ * B * V₁).trace = 20 := by simp [B, V₁, Matrix.trace, Matrix.mul_apply]
  have hB2 : (V₂ᵀ * B * V₂).trace = 4 := by
    simp [B, V₂, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hW1 : (V₁ᵀ * W * V₁).trace = 10 := by simp [W, V₁, Matrix.trace, Matrix.mul_apply]
  have hW2 : (V₂ᵀ * W * V₂).trace = 2 := by
    simp [W, V₂, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  exact ⟨B, W, V₁, V₂, hB, hW, hnotU, hmax₁, hmax₂, by linarith, by linarith⟩

end ConjectureAndCorollary

end Papers.arxiv_2211_08120
