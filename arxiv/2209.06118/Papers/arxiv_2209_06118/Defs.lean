module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Reduced relative quantum
   entropy", arXiv:2209.06118 (v1), https://arxiv.org/abs/2209.06118. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.Exponential.Log

import PaperLib.Analysis.Matrix.EpsteinConcavity
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Definitions and Analytic Foundations for Reduced Relative Quantum Entropy

This module defines the reduced relative quantum entropy `reducedRelativeEntropy` from
`arXiv:2209.06118v1` and establishes the foundational matrix-analytic ingredients used throughout
its formalization:

- `reducedRelativeEntropy H A B = RCLike.re (A * cfc Real.log A - A).trace -
  RCLike.re (Hᴴ * A * H * cfc Real.log B - B).trace`, its trace-sum expression when `m = n`,
  and its specialization at `H = 1` to the unnormalized relative quantum entropy `S(A | B)`.
- Contraction equivalences `‖H‖ ≤ 1 ↔ Hᴴ * H ≤ 1 ↔ H * Hᴴ ≤ 1` in `Matrix.Norms.L2Operator` and
  Loewner order.
- Diagonal two-block positive definiteness, `cfc Real.log`, and fractional power formulas.
- Rectangular Lieb power concavity `(A, B) ↦ RCLike.re (H * B ^ p * Hᴴ * A ^ (1 - p)).trace`
  for `p ∈ [0, 1]` and rectangular `H : Matrix m n 𝕜`.
- Operator convexity of `A ↦ A * cfc Real.log A` on `{A | A.PosDef}` (from Loewner–Bendat–Sherman
  convexity of `A ↦ A ^ (1 + h)` as `h → 0⁺`) and trace monotonicity against positive semidefinite
  weights.

## Main declarations

- `Papers.«arxiv-2209.06118».reducedRelativeEntropy`
- `Papers.«arxiv-2209.06118».reducedRelativeEntropy_one_nonneg`
- `Papers.«arxiv-2209.06118».conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one`
- `Papers.«arxiv-2209.06118».mul_conjTranspose_le_one_iff_l2_opNorm_le_one`
- `Papers.«arxiv-2209.06118».posSemidef_one_sub_mul_conjTranspose_of_l2_opNorm_le_one`
- `Papers.«arxiv-2209.06118».posDef_fromBlocks_diagonal`
- `Papers.«arxiv-2209.06118».cfc_log_fromBlocks_diagonal`
- `Papers.«arxiv-2209.06118».rpow_fromBlocks_diagonal`
- `Papers.«arxiv-2209.06118».concaveOn_re_trace_mul_rpow_rect`
- `Papers.«arxiv-2209.06118».convexOn_mul_cfc_log`
- `Papers.«arxiv-2209.06118».re_trace_mul_le_of_le`

## Source correspondence

- `main.tex:80-87`: `reducedRelativeEntropy`, `reducedRelativeEntropy_one_eq`,
  `reducedRelativeEntropy_one_eq_relativeEntropy`, `reducedRelativeEntropy_one_nonneg`.
- `main.tex:95-98`: `concaveOn_re_trace_mul_rpow_rect`, `jointConcave_re_trace_mul_rpow_rect`.
- `main.tex:126-127`: `mul_conjTranspose_le_one_iff_l2_opNorm_le_one`, `convexOn_mul_cfc_log`,
  `re_trace_mul_le_of_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06118

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Reduced Relative Quantum Entropy -/

section ReducedEntropyDef

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Reduced relative quantum entropy `S_H(A | B) = Re Tr(A log A - A) - Re Tr(Hᴴ A H log B - B)`
for general rectangular `H : Matrix m n 𝕜`, `A : Matrix m m 𝕜`, and `B : Matrix n n 𝕜`. -/
def reducedRelativeEntropy (H : Matrix m n 𝕜) (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (A * cfc Real.log A - A).trace -
    RCLike.re (Hᴴ * A * H * cfc Real.log B - B).trace

theorem reducedRelativeEntropy_def (H : Matrix m n 𝕜) (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    reducedRelativeEntropy H A B =
      RCLike.re (A * cfc Real.log A - A).trace -
        RCLike.re (Hᴴ * A * H * cfc Real.log B - B).trace := by
  rw [reducedRelativeEntropy]

@[simp, grind =]
theorem reducedRelativeEntropy_apply (H : Matrix m n 𝕜) (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    reducedRelativeEntropy H A B =
      RCLike.re (A * cfc Real.log A).trace -
        RCLike.re (Hᴴ * A * H * cfc Real.log B).trace -
        RCLike.re A.trace + RCLike.re B.trace := by
  rw [reducedRelativeEntropy_def, trace_sub, trace_sub, map_sub, map_sub]
  ring

/-- When `m = n`, `reducedRelativeEntropy H A B` combines into a single trace
`Re Tr(A log A - Hᴴ A H log B - A + B)`. -/
theorem reducedRelativeEntropy_eq_re_trace (H A B : Matrix n n 𝕜) :
    reducedRelativeEntropy H A B =
      RCLike.re (A * cfc Real.log A - Hᴴ * A * H * cfc Real.log B - A + B).trace := by
  simp only [reducedRelativeEntropy_apply, trace_add, trace_sub, map_add, map_sub]

/-- Specialization at `H = 1` recovers the unnormalized relative quantum entropy
`Re Tr(A log A - A log B - A + B)`. -/
theorem reducedRelativeEntropy_one_eq (A B : Matrix n n 𝕜) :
    reducedRelativeEntropy (1 : Matrix n n 𝕜) A B =
      RCLike.re (A * cfc Real.log A - A * cfc Real.log B - A + B).trace := by
  rw [reducedRelativeEntropy_eq_re_trace, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Comparison with `TauCeti`'s `Matrix.relativeEntropy`: for positive definite `B`,
`S_1(A | B) = S_Umegaki(A | B) - Re Tr(A - B)`. -/
theorem reducedRelativeEntropy_one_eq_relativeEntropy (A : Matrix n n 𝕜) {B : Matrix n n 𝕜}
    (hB : B.PosDef) :
    (reducedRelativeEntropy (1 : Matrix n n 𝕜) A B : EReal) =
      Matrix.relativeEntropy A B - ((RCLike.re (A.trace - B.trace) : ℝ) : EReal) := by
  rw [Matrix.relativeEntropy_of_posDef hB, reducedRelativeEntropy_one_eq, ← EReal.coe_sub]
  congr 1
  simp only [mul_sub, trace_add, trace_sub, map_add, map_sub]
  ring

/-- Non-negativity of the unnormalized relative quantum entropy `S_1(A | B)` for positive
semidefinite matrices `A, B` with `B.PosDef`. -/
theorem reducedRelativeEntropy_one_nonneg {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    0 ≤ reducedRelativeEntropy (1 : Matrix n n 𝕜) A B := by
  have h := Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy hA hB.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hB, EReal.coe_le_coe_iff] at h
  rw [reducedRelativeEntropy_one_eq]
  simp only [mul_sub, trace_add, trace_sub, map_add, map_sub] at h ⊢
  linarith

/-- Equality characterization `S_1(A | B) = 0 ↔ A = B` on positive semidefinite `A` and
positive definite `B`. -/
theorem reducedRelativeEntropy_one_eq_zero_iff {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    reducedRelativeEntropy (1 : Matrix n n 𝕜) A B = 0 ↔ A = B := by
  have heq := Matrix.PosSemidef.re_trace_sub_trace_eq_relativeEntropy_iff hA hB.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hB, EReal.coe_eq_coe_iff] at heq
  rw [reducedRelativeEntropy_one_eq]
  simp only [mul_sub, trace_add, trace_sub, map_add, map_sub] at heq ⊢
  constructor
  · intro h
    exact heq.mp (by linarith)
  · intro h
    linarith [heq.mpr h]

end ReducedEntropyDef

/-! ### Contraction Equivalences -/

section Contraction

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Contraction equivalence in Loewner order: `Hᴴ * H ≤ 1 ↔ ‖H‖ ≤ 1`. -/
theorem conjTranspose_mul_self_le_one_iff_l2_opNorm_le_one [DecidableEq n] (H : Matrix m n 𝕜) :
    Hᴴ * H ≤ 1 ↔ ‖H‖ ≤ 1 := by
  classical
  rw [Matrix.le_iff, Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]

/-- Dual contraction equivalence in Loewner order: `H * Hᴴ ≤ 1 ↔ ‖H‖ ≤ 1`. -/
theorem mul_conjTranspose_le_one_iff_l2_opNorm_le_one [DecidableEq m] [DecidableEq n]
    (H : Matrix m n 𝕜) :
    H * Hᴴ ≤ 1 ↔ ‖H‖ ≤ 1 := by
  classical
  have h := Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one Hᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  rw [Matrix.le_iff, h]

/-- If `‖H‖ ≤ 1`, then `1 - H * Hᴴ` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_conjTranspose_of_l2_opNorm_le_one [DecidableEq m] [DecidableEq n]
    {H : Matrix m n 𝕜} (hH : ‖H‖ ≤ 1) : (1 - H * Hᴴ).PosSemidef :=
  Matrix.le_iff.mp ((mul_conjTranspose_le_one_iff_l2_opNorm_le_one H).mpr hH)

end Contraction

/-! ### Diagonal Block Matrix Formulas -/

section FromBlocks

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- A two-block diagonal matrix `fromBlocks A 0 0 D` is positive semidefinite if both diagonal
blocks `A` and `D` are positive semidefinite. -/
theorem posSemidef_fromBlocks_diagonal [Finite m] [Finite n] {A : Matrix m m 𝕜} {D : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hherm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    simp only [Matrix.IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hD.isHermitian.eq,
      conjTranspose_zero]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hsum : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Function.comp_apply, Pi.star_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [hsum]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- A two-block diagonal matrix `fromBlocks A 0 0 D` is positive definite if both diagonal
blocks `A` and `D` are positive definite. -/
theorem posDef_fromBlocks_diagonal [Finite m] [Finite n] {A : Matrix m m 𝕜} {D : Matrix n n 𝕜}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hherm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    simp only [Matrix.IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hD.isHermitian.eq,
      conjTranspose_zero]
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Function.comp_apply, Pi.star_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [hsum]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (funext fun i ↦ match i with
      | Sum.inl a => congr_fun h1 a
      | Sum.inr b => congr_fun h2 b)
    have hq1 : star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) = 0 := by simp [h1]
    rw [hq1, zero_add]
    exact hD.dotProduct_mulVec_pos h2
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- Matrix logarithm commutes with two-block diagonal formation on positive definite matrices. -/
theorem cfc_log_fromBlocks_diagonal [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef) :
    cfc Real.log (Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) := by
  let _ : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hherm : (Matrix.fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)).IsHermitian := by
    have h1 : (cfc Real.log A).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have h2 : (cfc Real.log D).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    simp only [Matrix.IsHermitian, fromBlocks_conjTranspose, h1.eq, h2.eq, conjTranspose_zero]
  have hexp : exp (Matrix.fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)) =
      Matrix.fromBlocks A 0 0 D := by
    rw [Matrix.exp_fromBlocks_diagonal, hA.exp_cfc_log, hD.exp_cfc_log]
  rw [← hexp, hherm.cfc_log_exp]

/-- Real matrix powers commute with two-block diagonal formation on positive definite matrices. -/
theorem rpow_fromBlocks_diagonal [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef) (s : ℝ) :
    (Matrix.fromBlocks A 0 0 D) ^ s = Matrix.fromBlocks (A ^ s) 0 0 (D ^ s) := by
  let _ : NormedAlgebra ℝ (Matrix (m ⊕ n) (m ⊕ n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [(posDef_fromBlocks_diagonal hA hD).rpow_eq_exp_smul_cfc_log,
    cfc_log_fromBlocks_diagonal hA hD]
  simp only [fromBlocks_smul, smul_zero, Matrix.exp_fromBlocks_diagonal,
    ← hA.rpow_eq_exp_smul_cfc_log, ← hD.rpow_eq_exp_smul_cfc_log]

end FromBlocks

/-! ### Rectangular Lieb Power Concavity -/

section RectLieb

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Rectangular Lieb power concavity (`p ∈ [0, 1]`, convex combination form):** for any
rectangular `H : Matrix m n 𝕜` and `p ∈ [0, 1]`,
`(A, B) ↦ RCLike.re (H * B ^ p * Hᴴ * A ^ (1 - p)).trace` is jointly concave on
`{A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef}`. -/
theorem jointConcave_re_trace_mul_rpow_rect (H : Matrix m n 𝕜) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A₁ A₂ : Matrix m m 𝕜} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {B₁ B₂ : Matrix n n 𝕜} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (H * B₁ ^ p * Hᴴ * A₁ ^ (1 - p)).trace +
        b * RCLike.re (H * B₂ ^ p * Hᴴ * A₂ ^ (1 - p)).trace ≤
      RCLike.re (H * (a • B₁ + b • B₂) ^ p * Hᴴ * (a • A₁ + b • A₂) ^ (1 - p)).trace := by
  have hA : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hB : (a • B₁ + b • B₂).PosDef := TauCeti.convex_setOfPred_posDef hB₁ hB₂ ha hb hab
  rcases hp.1.eq_or_lt with rfl | hp0
  · rw [sub_zero, CFC.rpow_zero _ hB₁.posSemidef.nonneg,
      CFC.rpow_zero _ hB₂.posSemidef.nonneg, CFC.rpow_zero _ hB.posSemidef.nonneg,
      CFC.rpow_one _ hA₁.posSemidef.nonneg, CFC.rpow_one _ hA₂.posSemidef.nonneg,
      CFC.rpow_one _ hA.posSemidef.nonneg]
    simp only [Matrix.mul_one, mul_add, Matrix.mul_smul, trace_add, trace_smul, map_add,
      RCLike.smul_re, le_refl]
  rcases hp.2.eq_or_lt with rfl | hp1
  · rw [sub_self, CFC.rpow_zero _ hA₁.posSemidef.nonneg,
      CFC.rpow_zero _ hA₂.posSemidef.nonneg, CFC.rpow_zero _ hA.posSemidef.nonneg,
      CFC.rpow_one _ hB₁.posSemidef.nonneg, CFC.rpow_one _ hB₂.posSemidef.nonneg,
      CFC.rpow_one _ hB.posSemidef.nonneg]
    simp only [Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      trace_add, trace_smul, map_add, RCLike.smul_re, le_refl]
  set K : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks 0 0 Hᴴ 0
  have hlift (X : Matrix m m 𝕜) (hX : X.PosDef) (Y : Matrix n n 𝕜) (hY : Y.PosDef) :
      RCLike.re (Kᴴ * (Matrix.fromBlocks (1 : Matrix m m 𝕜) 0 0 Y) ^ p * K *
        (Matrix.fromBlocks X 0 0 (1 : Matrix n n 𝕜)) ^ (1 - p)).trace =
        RCLike.re (H * Y ^ p * Hᴴ * X ^ (1 - p)).trace := by
    rw [rpow_fromBlocks_diagonal PosDef.one hY p, rpow_fromBlocks_diagonal hX PosDef.one (1 - p),
      CFC.one_rpow, CFC.one_rpow]
    have hKH : Kᴴ = Matrix.fromBlocks 0 H 0 0 := by
      simp only [K, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose]
    rw [hKH, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
      Matrix.trace, Matrix.diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Finset.sum_const_zero]
  have hX₁ := posDef_fromBlocks_diagonal (PosDef.one (R := 𝕜) (n := m)) hB₁
  have hX₂ := posDef_fromBlocks_diagonal (PosDef.one (R := 𝕜) (n := m)) hB₂
  have hY₁ := posDef_fromBlocks_diagonal hA₁ (PosDef.one (R := 𝕜) (n := n))
  have hY₂ := posDef_fromBlocks_diagonal hA₂ (PosDef.one (R := 𝕜) (n := n))
  have hlieb := Matrix.jointConcave_re_trace_rpow_mul_rpow K ⟨hp0, hp1⟩ hX₁ hX₂ hY₁ hY₂ ha hb hab
  have hcomb1 : a • Matrix.fromBlocks (1 : Matrix m m 𝕜) 0 0 B₁ +
      b • Matrix.fromBlocks (1 : Matrix m m 𝕜) 0 0 B₂ =
      Matrix.fromBlocks (1 : Matrix m m 𝕜) 0 0 (a • B₁ + b • B₂) := by
    simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, ← add_smul, hab, one_smul]
  have hcomb2 : a • Matrix.fromBlocks A₁ 0 0 (1 : Matrix n n 𝕜) +
      b • Matrix.fromBlocks A₂ 0 0 (1 : Matrix n n 𝕜) =
      Matrix.fromBlocks (a • A₁ + b • A₂) 0 0 (1 : Matrix n n 𝕜) := by
    simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, ← add_smul, hab, one_smul]
  rw [hcomb1, hcomb2, hlift A₁ hA₁ B₁ hB₁, hlift A₂ hA₂ B₂ hB₂, hlift _ hA _ hB] at hlieb
  exact hlieb

/-- **Rectangular Lieb power concavity (`ConcaveOn` form):** for any rectangular
`H : Matrix m n 𝕜` and `p ∈ [0, 1]`,
`(A, B) ↦ RCLike.re (H * B ^ p * Hᴴ * A ^ (1 - p)).trace` is jointly concave on
`{A | A.PosDef} ×ˢ {B | B.PosDef}`. -/
theorem concaveOn_re_trace_mul_rpow_rect (H : Matrix m n 𝕜) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ ({A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
      (fun q : Matrix m m 𝕜 × Matrix n n 𝕜 ↦
        RCLike.re (H * q.2 ^ p * Hᴴ * q.1 ^ (1 - p)).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hA₁, hB₁⟩ ⟨_, _⟩ ⟨hA₂, hB₂⟩ _ _ ha hb hab ↦
      jointConcave_re_trace_mul_rpow_rect H hp hA₁ hA₂ hB₁ hB₂ ha hb hab⟩

end RectLieb

/-! ### Operator Convexity of `A ↦ A log A` and Positive Semidefinite Trace Monotonicity -/

section OperatorConvexity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- Non-negativity of `RCLike.re (P * Q).trace` for positive semidefinite matrices `P, Q`. -/
theorem re_trace_mul_nonneg_of_posSemidef {P Q : Matrix m m 𝕜} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : 0 ≤ RCLike.re (P * Q).trace := by
  classical
  rw [show P * Q = cfc (fun x : ℝ ↦ x) P * cfc (fun y : ℝ ↦ y) Q by
    rw [cfc_id' ℝ P hP.isHermitian.isSelfAdjoint, cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint],
    hP.isHermitian.re_trace_cfc_mul_cfc hQ.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hP.eigenvalues_nonneg i) (hQ.eigenvalues_nonneg j)) (sq_nonneg _)

/-- Trace Loewner monotonicity against a positive semidefinite weight `P`: if `C ≤ D`, then
`RCLike.re (P * C).trace ≤ RCLike.re (P * D).trace`. -/
theorem re_trace_mul_le_of_le {P C D : Matrix m m 𝕜} (hP : P.PosSemidef)
    (hCD : C ≤ D) : RCLike.re (P * C).trace ≤ RCLike.re (P * D).trace := by
  have h := re_trace_mul_nonneg_of_posSemidef hP (Matrix.le_iff.mp hCD)
  rw [mul_sub, trace_sub, map_sub, sub_nonneg] at h
  exact h

private lemma tendsto_rpow_one_add_sub_div_cfc [DecidableEq m] {X : Matrix m m 𝕜} (hX : X.PosDef) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (X ^ (1 + h) - X)) (𝓝[>] 0) (𝓝 (X * cfc Real.log X)) := by
  have hfin := X.finite_real_spectrum
  have hlim_fun : ∀ x : ℝ, Tendsto (fun h : ℝ ↦ if 0 < x then (x ^ (1 + h) - x) / h else
      x * Real.log x) (𝓝[>] 0) (𝓝 (x * Real.log x)) := by
    intro x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      have hd : HasDerivAt (fun h : ℝ ↦ x ^ (1 + h)) (x * Real.log x) 0 := by
        have hpow := (hasDerivAt_const (0 : ℝ) x).rpow ((hasDerivAt_id' (0 : ℝ)).const_add 1) hx
        simpa only [zero_mul, zero_div, add_zero, Real.rpow_one, mul_one, zero_add,
          one_mul] using hpow
      have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
      refine hs.congr' (eventually_mem_nhdsWithin.mono fun h _ ↦ ?_)
      simp only [slope_def_field, add_zero, Real.rpow_one, sub_zero, div_eq_inv_mul]
    · simp only [hx, ↓reduceIte, tendsto_const_nhds]
  have hcfc_lim := TauCeti.tendsto_matrix_cfc_fun hlim_fun X
  rw [← cfc_congr (f := fun x ↦ x * Real.log x) (g := fun x ↦ x * Real.log x) (a := X)
    (fun _ _ ↦ rfl), ← hX.isHermitian.mul_cfc] at hcfc_lim
  refine hcfc_lim.congr' (eventually_mem_nhdsWithin.mono fun h _ ↦ ?_)
  dsimp only
  have hsub : cfc (fun x : ℝ ↦ x ^ (1 + h)) X - X =
      cfc (fun x : ℝ ↦ x ^ (1 + h) - x) X := by
    rw [cfc_sub _ _ X (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_id' ℝ X hX.isHermitian.isSelfAdjoint]
  rw [CFC.rpow_eq_cfc_real hX.posSemidef.nonneg, hsub,
    ← cfc_const_mul h⁻¹ _ X (hfin.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  have hxpos : 0 < hX.isHermitian.eigenvalues i := Matrix.PosDef.eigenvalues_pos hX i
  simp only [hxpos, ↓reduceIte]
  ring

/-- Operator convexity of `A ↦ A * cfc Real.log A` on `{A : Matrix m m 𝕜 | A.PosDef}`: for
positive definite `A, B` and `t ∈ [0, 1]`,
`((1 - t) • A + t • B) * cfc Real.log ((1 - t) • A + t • B) ≤
  (1 - t) • (A * cfc Real.log A) + t • (B * cfc Real.log B)`. -/
theorem mul_cfc_log_one_sub_smul_add_smul_le [DecidableEq m] {A B : Matrix m m 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B) * cfc Real.log ((1 - t) • A + t • B) ≤
      (1 - t) • (A * cfc Real.log A) + t • (B * cfc Real.log B) := by
  set M := (1 - t) • A + t • B
  have hM : M.PosDef := hA.one_sub_smul_add_smul hB ht
  have hherm : ((1 - t) • (A * cfc Real.log A) + t • (B * cfc Real.log B) -
      M * cfc Real.log M).IsHermitian := by
    have hmul_herm : ∀ {P : Matrix m m 𝕜}, P.PosDef → (P * cfc Real.log P).IsHermitian :=
      fun hP ↦ hP.isHermitian.mul_cfc Real.log ▸
        isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    exact (((hmul_herm hA).smul (IsSelfAdjoint.all (1 - t))).add
      ((hmul_herm hB).smul (IsSelfAdjoint.all t))).sub (hmul_herm hM)
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hherm.im_star_dotProduct_mulVec_self v⟩
  let q : Matrix m m 𝕜 → ℝ := fun X ↦ RCLike.re (star v ⬝ᵥ X *ᵥ v)
  have hq_cont : Continuous q := by
    dsimp only [q, dotProduct, mulVec]
    fun_prop
  have hlim : Tendsto (fun h : ℝ ↦ q ((1 - t) • (h⁻¹ • (A ^ (1 + h) - A)) +
      t • (h⁻¹ • (B ^ (1 + h) - B)) - h⁻¹ • (M ^ (1 + h) - M))) (𝓝[>] 0)
      (𝓝 (q ((1 - t) • (A * cfc Real.log A) + t • (B * cfc Real.log B) -
        M * cfc Real.log M))) :=
    hq_cont.continuousAt.tendsto.comp
      ((((tendsto_rpow_one_add_sub_div_cfc hA).const_smul (1 - t)).add
        ((tendsto_rpow_one_add_sub_div_cfc hB).const_smul t)).sub
        (tendsto_rpow_one_add_sub_div_cfc hM))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  have hp : 1 + h ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlbs := hA.posSemidef.rpow_one_sub_smul_add_smul_le hp hB.posSemidef ht
  have hrearr : h⁻¹ • (((1 - t) • A ^ (1 + h) + t • B ^ (1 + h)) - M ^ (1 + h)) =
      (1 - t) • (h⁻¹ • (A ^ (1 + h) - A)) + t • (h⁻¹ • (B ^ (1 + h) - B)) -
        h⁻¹ • (M ^ (1 + h) - M) := by
    dsimp only [M]
    module
  have hpsd : (h⁻¹ • (((1 - t) • A ^ (1 + h) + t • B ^ (1 + h)) - M ^ (1 + h))).PosSemidef :=
    (Matrix.le_iff.mp hlbs).smul (inv_nonneg.mpr hh.1.le)
  rw [hrearr] at hpsd
  exact (Matrix.le_iff.mp (Matrix.le_iff.mpr hpsd)).re_dotProduct_nonneg v

/-- `ConvexOn` form of operator convexity of `A ↦ A * cfc Real.log A` on `{A | A.PosDef}`. -/
theorem convexOn_mul_cfc_log [DecidableEq m] :
    ConvexOn ℝ {A : Matrix m m 𝕜 | A.PosDef} (fun A ↦ A * cfc Real.log A) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  exact mul_cfc_log_one_sub_smul_add_smul_le hA hB ⟨hb, by linarith⟩

end OperatorConvexity

end Papers.arxiv_2209_06118

end
