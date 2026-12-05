module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Block Compact Operators and Calderón Second-Kind Operator Calculus

This module formalizes the operator-theoretic foundations of Giunzioni, Ortiz G., Merlini,
Adrian, and Andriulli, *On a Calderón preconditioner for the symmetric formulation of the
electroencephalography forward problem without barycentric refinements* (`arXiv:2211.01967`):

1. **`ℓ²`-direct sum norm identities**: Pythagorean norm identities on binary `ℓ²`-direct sums
   `WithLp 2 (X × Y)` and finite `ℓ²`-direct sums `PiLp 2 X` of real normed spaces.
2. **`2 × 2` block continuous linear operators and compactness**: diagonal, off-diagonal, and
   general `2 × 2` block operators on `WithLp 2 (X × Y)`, their additive decomposition, and
   necessary and sufficient compactness criteria in terms of their operator blocks without
   finite-dimensionality restrictions.
3. **Finite `ι × κ` and `N × N` block operators and band decomposition**: general finite block
   operators `piBlockCLM` on `PiLp 2`, diagonal/subdiagonal/superdiagonal band operators
   `piBandBlockCLM` indexed by integer offset `d ∈ [-N + 1, N - 1]`, and equivalence of
   block-operator compactness with entrywise block compactness.
4. **Second-kind operators and Calderón operator-algebraic calculus**: operators of the form
   `c • id + K` with `K` compact (`IsSecondKindWith`), rank-one perturbations via
   `ContinuousLinearMap.smulRight`, Calkin-algebra left cancellation for principal parts, the
   three-space Sobolev-scale Calderón product expansion and `1 / 4` accumulation theorem for
   `N_three ∘ Δ_hat⁻¹ ∘ N_pos`, and compactness of triple operator compositions containing at
   least one compact factor.
5. **Infinite-dimensional non-vacuity benchmarks**: concrete infinite-rank compact diagonal and
   Calderón second-kind operator witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`, confirming non-vacuity
   and strict separation between nonzero-principal-part second-kind operators and compact
   operators in infinite dimensions.

## Main declarations

* `norm_withLp_two_prod_sq`, `norm_withLp_two_prod_eq_sqrt`,
  `norm_piLp_two_eq_sqrt_sum_norm_sq`, `norm_piLp_two_sq`:
  `ℓ²`-direct sum norm identities on `WithLp 2 (X × Y)` and `PiLp 2 X`.
* `diagBlockCLM`, `isCompactOperator_diagBlockCLM`,
  `isCompactOperator_diagBlockCLM_iff`, `offDiagBlockCLM`,
  `isCompactOperator_offDiagBlockCLM`,
  `isCompactOperator_offDiagBlockCLM_iff`, `twoByTwoBlockCLM`,
  `twoByTwoBlockCLM_eq_add`, `isCompactOperator_twoByTwoBlockCLM`,
  `isCompactOperator_twoByTwoBlockCLM_iff`: diagonal, off-diagonal, and general
  `2 × 2` block operators on `WithLp 2 (X × Y)` and their compactness characterizations.
* `piBlockCLM`, `isCompactOperator_piBlockCLM`,
  `isCompactOperator_piBlockCLM_iff`, `piBandBlockCLM`,
  `piBlockCLM_eq_sum_piBandBlockCLM`,
  `card_bandIcc_eq_two_mul_sub_one`, `natCast_card_bandIcc`,
  `isCompactOperator_piBandBlockCLM`,
  `isCompactOperator_piBandBlockCLM_iff`: finite `ι × κ` block operators on
  `PiLp 2` and `Fin N` band decomposition into `2 N - 1` bands.
* `IsSecondKindWith`, `isSecondKindWith_iff`,
  `isCompactOperator_smulRight`, `IsSecondKindWith.add_compact`,
  `IsSecondKindWith.sub_compact`,
  `IsSecondKindWith.add_smulRight`,
  `IsSecondKindWith.sub_smulRight`: second-kind operators with scalar principal
  part `c` and stability under compact and rank-one perturbations.
* `isSecondKindWith_of_comp_left`,
  `isSecondKindWith_sixteenth_of_calderon_scale`,
  `isSecondKindWith_quarter_of_calderon_scale`,
  `isSecondKindWith_sixteenth_of_calderon`,
  `isSecondKindWith_quarter_of_calderon`: Calkin cancellation and three-space
  plus single-space Calderón operator-algebraic proof for `N ∘ Δ_hat⁻¹ ∘ N`.
* `isCompactOperator_comp_comp_of_right`,
  `isCompactOperator_comp_comp_of_left`,
  `isCompactOperator_comp_comp_of_both`,
  `isCompactOperator_comp_comp_of_or`,
  `isCompactOperator_calderon_triple_products`: compactness of triple operator
  products with a compact factor.
* `not_isCompactOperator_of_isSecondKindWith_ne_zero`,
  `not_finiteDimensional_lp_nat_two`, `harmonicSeqCompactCLM`,
  `isCompactOperator_twoByTwoBlock_lp_nat_two`,
  `isSecondKindWith_quarter_calderon_lp_nat_two`: infinite-dimensional
  non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

* Section 4.1 (`\label{sec:POC}`, lines 610–618): `isCompactOperator_smulRight`,
  `IsSecondKindWith.add_smulRight`, `IsSecondKindWith.sub_smulRight`.
* Section 4.3, Proposition 2 & Eq. `\label{eqn:NLN_proof}` (lines 896–912):
  `isSecondKindWith_of_comp_left`, `isSecondKindWith_sixteenth_of_calderon_scale`,
  `isSecondKindWith_quarter_of_calderon_scale`, `isSecondKindWith_sixteenth_of_calderon`,
  `isSecondKindWith_quarter_of_calderon`.
* Section 4.3, Proposition 3 (`\label{prop_compactnessDLD}`, lines 933–945) & Eq.
  `\label{eqn:compact_offdiag_operators}` (lines 1020–1029):
  `isCompactOperator_comp_comp_of_right`, `isCompactOperator_comp_comp_of_left`,
  `isCompactOperator_comp_comp_of_both`, `isCompactOperator_comp_comp_of_or`,
  `isCompactOperator_calderon_triple_products`.
* Appendix A (`\label{sec:proof_blockcompact}`, lines 1148–1284):
  `norm_withLp_two_prod_sq`, `norm_piLp_two_eq_sqrt_sum_norm_sq` (line 1154); Proposition 4:
  `diagBlockCLM`, `isCompactOperator_diagBlockCLM`,
  `isCompactOperator_diagBlockCLM_iff`; Proposition 5: `offDiagBlockCLM`,
  `isCompactOperator_offDiagBlockCLM`, `isCompactOperator_offDiagBlockCLM_iff`; Theorem 1:
  `twoByTwoBlockCLM`, `twoByTwoBlockCLM_eq_add`, `isCompactOperator_twoByTwoBlockCLM`,
  `isCompactOperator_twoByTwoBlockCLM_iff`; Corollary 1: `piBlockCLM`, `piBandBlockCLM`,
  `piBlockCLM_eq_sum_piBandBlockCLM`, `card_bandIcc_eq_two_mul_sub_one`,
  `isCompactOperator_piBlockCLM`, `isCompactOperator_piBlockCLM_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_01967

/-! ### 1. `ℓ²`-Direct Sum Norm Identities -/

section DirectSumNorm

/-- Squared `ℓ²`-norm identity `‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2` on the binary direct
sum `WithLp 2 (X × Y)` of normed groups. -/
theorem norm_withLp_two_prod_sq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : WithLp 2 (X × Y)) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Explicit square-root formula `‖u‖ = √(‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2)` for the norm on the
binary `ℓ²`-direct sum `WithLp 2 (X × Y)`. -/
theorem norm_withLp_two_prod_eq_sqrt {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : WithLp 2 (X × Y)) :
    ‖u‖ = Real.sqrt (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2) :=
  WithLp.prod_norm_eq_of_L2 u

/-- Direct-sum `ℓ²`-norm formula `‖x‖ = √(∑ i, ‖x i‖ ^ 2)` on a finite product `PiLp 2 X` of
normed groups. -/
theorem norm_piLp_two_eq_sqrt_sum_norm_sq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) :
    ‖x‖ = Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
  PiLp.norm_eq_of_L2 x

/-- Squared `ℓ²`-norm formula `‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2` on a finite product `PiLp 2 X` of
normed groups. -/
theorem norm_piLp_two_sq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] (x : PiLp 2 X) :
    ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 X x

end DirectSumNorm

/-! ### 2. `2 × 2` Block Continuous Linear Operators on `WithLp 2 (X × Y)` -/

section TwoByTwoBlock

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Private left coordinate injection `x ↦ (x, 0)` into `WithLp 2 (X × Y)` as a continuous
linear map. -/
private noncomputable def inlWithLpTwo : X →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ X Y)

/-- Private right coordinate injection `y ↦ (0, y)` into `WithLp 2 (X × Y)` as a continuous
linear map. -/
private noncomputable def inrWithLpTwo : Y →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ X Y)

@[simp]
private lemma inlWithLpTwo_fst (x : X) : (inlWithLpTwo (Y := Y) x).fst = x := rfl

@[simp]
private lemma inlWithLpTwo_snd (x : X) : (inlWithLpTwo (Y := Y) x).snd = 0 := rfl

@[simp]
private lemma inrWithLpTwo_fst (y : Y) : (inrWithLpTwo (X := X) y).fst = 0 := rfl

@[simp]
private lemma inrWithLpTwo_snd (y : Y) : (inrWithLpTwo (X := X) y).snd = y := rfl

/-- Diagonal `2 × 2` block continuous linear operator `diag(K₁₁, K₂₂)` acting on the `ℓ²`-direct
sum `WithLp 2 (X × Y)` via `(x, y) ↦ (K₁₁ x, K₂₂ y)`. -/
noncomputable def diagBlockCLM (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    ((K₁₁.comp (WithLp.fstL 2 ℝ X Y)).prod (K₂₂.comp (WithLp.sndL 2 ℝ X Y)))

/-- Definitional characterization of `diagBlockCLM`. -/
theorem diagBlockCLM_def (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) :
    diagBlockCLM K₁₁ K₂₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        ((K₁₁.comp (WithLp.fstL 2 ℝ X Y)).prod (K₂₂.comp (WithLp.sndL 2 ℝ X Y))) := by rfl

/-- Pointwise action of `diagBlockCLM` in `WithLp.toLp` coordinates. -/
theorem diagBlockCLM_apply (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    diagBlockCLM K₁₁ K₂₂ u = WithLp.toLp 2 (K₁₁ u.ofLp.1, K₂₂ u.ofLp.2) := by rfl

@[simp, grind =]
theorem diagBlockCLM_fst (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (diagBlockCLM K₁₁ K₂₂ u).fst = K₁₁ u.fst := by rfl

@[simp, grind =]
theorem diagBlockCLM_snd (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (diagBlockCLM K₁₁ K₂₂ u).snd = K₂₂ u.snd := by rfl

@[grind =]
theorem fst_ofLp_diagBlockCLM (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (diagBlockCLM K₁₁ K₂₂ u).ofLp.1 = K₁₁ u.ofLp.1 := by rfl

@[grind =]
theorem snd_ofLp_diagBlockCLM (K₁₁ : X →L[ℝ] X) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (diagBlockCLM K₁₁ K₂₂ u).ofLp.2 = K₂₂ u.ofLp.2 := by rfl

/-- If `K₁₁ : X →L[ℝ] X` and `K₂₂ : Y →L[ℝ] Y` are compact operators, then the diagonal `2 × 2`
block operator `diagBlockCLM K₁₁ K₂₂` on `WithLp 2 (X × Y)` is compact. -/
theorem isCompactOperator_diagBlockCLM {K₁₁ : X →L[ℝ] X} {K₂₂ : Y →L[ℝ] Y}
    (hK₁₁ : IsCompactOperator K₁₁) (hK₂₂ : IsCompactOperator K₂₂) :
    IsCompactOperator (diagBlockCLM K₁₁ K₂₂) := by
  have hdecomp : diagBlockCLM K₁₁ K₂₂ =
      inlWithLpTwo.comp (K₁₁.comp (WithLp.fstL 2 ℝ X Y)) +
        inrWithLpTwo.comp (K₂₂.comp (WithLp.sndL 2 ℝ X Y)) := by
    ext u : 1
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  rw [hdecomp, FunLike.coe_add]
  exact ((hK₁₁.comp_clm (WithLp.fstL 2 ℝ X Y)).clm_comp inlWithLpTwo).add
    ((hK₂₂.comp_clm (WithLp.sndL 2 ℝ X Y)).clm_comp inrWithLpTwo)

/-- The diagonal `2 × 2` block operator `diagBlockCLM K₁₁ K₂₂` is compact if and only if both
diagonal blocks `K₁₁` and `K₂₂` are compact. -/
@[simp, grind =]
theorem isCompactOperator_diagBlockCLM_iff {K₁₁ : X →L[ℝ] X} {K₂₂ : Y →L[ℝ] Y} :
    IsCompactOperator (diagBlockCLM K₁₁ K₂₂) ↔
      IsCompactOperator K₁₁ ∧ IsCompactOperator K₂₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ isCompactOperator_diagBlockCLM h₁ h₂⟩
  · have h₁ : K₁₁ = (WithLp.fstL 2 ℝ X Y).comp ((diagBlockCLM K₁₁ K₂₂).comp inlWithLpTwo) := by
      ext x; simp
    rw [h₁, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inlWithLpTwo).clm_comp (WithLp.fstL 2 ℝ X Y)
  · have h₂ : K₂₂ = (WithLp.sndL 2 ℝ X Y).comp ((diagBlockCLM K₁₁ K₂₂).comp inrWithLpTwo) := by
      ext y; simp
    rw [h₂, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inrWithLpTwo).clm_comp (WithLp.sndL 2 ℝ X Y)

/-- Off-diagonal `2 × 2` block continuous linear operator acting on `WithLp 2 (X × Y)` via
`(x, y) ↦ (K₁₂ y, K₂₁ x)`. -/
noncomputable def offDiagBlockCLM (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    ((K₁₂.comp (WithLp.sndL 2 ℝ X Y)).prod (K₂₁.comp (WithLp.fstL 2 ℝ X Y)))

/-- Definitional characterization of `offDiagBlockCLM`. -/
theorem offDiagBlockCLM_def (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) :
    offDiagBlockCLM K₁₂ K₂₁ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        ((K₁₂.comp (WithLp.sndL 2 ℝ X Y)).prod (K₂₁.comp (WithLp.fstL 2 ℝ X Y))) := by rfl

/-- Pointwise action of `offDiagBlockCLM` in `WithLp.toLp` coordinates. -/
theorem offDiagBlockCLM_apply (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    offDiagBlockCLM K₁₂ K₂₁ u = WithLp.toLp 2 (K₁₂ u.ofLp.2, K₂₁ u.ofLp.1) := by rfl

@[simp, grind =]
theorem offDiagBlockCLM_fst (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (offDiagBlockCLM K₁₂ K₂₁ u).fst = K₁₂ u.snd := by rfl

@[simp, grind =]
theorem offDiagBlockCLM_snd (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (offDiagBlockCLM K₁₂ K₂₁ u).snd = K₂₁ u.fst := by rfl

@[grind =]
theorem fst_ofLp_offDiagBlockCLM (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (offDiagBlockCLM K₁₂ K₂₁ u).ofLp.1 = K₁₂ u.ofLp.2 := by rfl

@[grind =]
theorem snd_ofLp_offDiagBlockCLM (K₁₂ : Y →L[ℝ] X) (K₂₁ : X →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (offDiagBlockCLM K₁₂ K₂₁ u).ofLp.2 = K₂₁ u.ofLp.1 := by rfl

/-- If `K₁₂ : Y →L[ℝ] X` and `K₂₁ : X →L[ℝ] Y` are compact operators, then the off-diagonal
`2 × 2` block operator `offDiagBlockCLM K₁₂ K₂₁` on `WithLp 2 (X × Y)` is compact. -/
theorem isCompactOperator_offDiagBlockCLM {K₁₂ : Y →L[ℝ] X} {K₂₁ : X →L[ℝ] Y}
    (hK₁₂ : IsCompactOperator K₁₂) (hK₂₁ : IsCompactOperator K₂₁) :
    IsCompactOperator (offDiagBlockCLM K₁₂ K₂₁) := by
  have hdecomp : offDiagBlockCLM K₁₂ K₂₁ =
      inlWithLpTwo.comp (K₁₂.comp (WithLp.sndL 2 ℝ X Y)) +
        inrWithLpTwo.comp (K₂₁.comp (WithLp.fstL 2 ℝ X Y)) := by
    ext u : 1
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  rw [hdecomp, FunLike.coe_add]
  exact ((hK₁₂.comp_clm (WithLp.sndL 2 ℝ X Y)).clm_comp inlWithLpTwo).add
    ((hK₂₁.comp_clm (WithLp.fstL 2 ℝ X Y)).clm_comp inrWithLpTwo)

/-- The off-diagonal `2 × 2` block operator `offDiagBlockCLM K₁₂ K₂₁` is compact if and only if
both off-diagonal blocks `K₁₂` and `K₂₁` are compact. -/
@[simp, grind =]
theorem isCompactOperator_offDiagBlockCLM_iff {K₁₂ : Y →L[ℝ] X} {K₂₁ : X →L[ℝ] Y} :
    IsCompactOperator (offDiagBlockCLM K₁₂ K₂₁) ↔
      IsCompactOperator K₁₂ ∧ IsCompactOperator K₂₁ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁₂, h₂₁⟩ ↦ isCompactOperator_offDiagBlockCLM h₁₂ h₂₁⟩
  · have h₁₂ : K₁₂ = (WithLp.fstL 2 ℝ X Y).comp ((offDiagBlockCLM K₁₂ K₂₁).comp inrWithLpTwo) := by
      ext y; simp
    rw [h₁₂, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inrWithLpTwo).clm_comp (WithLp.fstL 2 ℝ X Y)
  · have h₂₁ : K₂₁ = (WithLp.sndL 2 ℝ X Y).comp ((offDiagBlockCLM K₁₂ K₂₁).comp inlWithLpTwo) := by
      ext x; simp
    rw [h₂₁, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inlWithLpTwo).clm_comp (WithLp.sndL 2 ℝ X Y)

/-- Full `2 × 2` block continuous linear operator acting on `WithLp 2 (X × Y)` via
`(x, y) ↦ (K₁₁ x + K₁₂ y, K₂₁ x + K₂₂ y)`. -/
noncomputable def twoByTwoBlockCLM (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) :
    WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    ((K₁₁.comp (WithLp.fstL 2 ℝ X Y) + K₁₂.comp (WithLp.sndL 2 ℝ X Y)).prod
      (K₂₁.comp (WithLp.fstL 2 ℝ X Y) + K₂₂.comp (WithLp.sndL 2 ℝ X Y)))

/-- Definitional characterization of `twoByTwoBlockCLM`. -/
theorem twoByTwoBlockCLM_def (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) :
    twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        ((K₁₁.comp (WithLp.fstL 2 ℝ X Y) + K₁₂.comp (WithLp.sndL 2 ℝ X Y)).prod
          (K₂₁.comp (WithLp.fstL 2 ℝ X Y) + K₂₂.comp (WithLp.sndL 2 ℝ X Y))) := by rfl

/-- Pointwise action of `twoByTwoBlockCLM` in `WithLp.toLp` coordinates. -/
theorem twoByTwoBlockCLM_apply (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ u =
      WithLp.toLp 2 (K₁₁ u.ofLp.1 + K₁₂ u.ofLp.2, K₂₁ u.ofLp.1 + K₂₂ u.ofLp.2) := by rfl

@[simp, grind =]
theorem twoByTwoBlockCLM_fst (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ u).fst = K₁₁ u.fst + K₁₂ u.snd := by rfl

@[simp, grind =]
theorem twoByTwoBlockCLM_snd (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ u).snd = K₂₁ u.fst + K₂₂ u.snd := by rfl

@[grind =]
theorem fst_ofLp_twoByTwoBlockCLM (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ u).ofLp.1 = K₁₁ u.ofLp.1 + K₁₂ u.ofLp.2 := by rfl

@[grind =]
theorem snd_ofLp_twoByTwoBlockCLM (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) (u : WithLp 2 (X × Y)) :
    (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ u).ofLp.2 = K₂₁ u.ofLp.1 + K₂₂ u.ofLp.2 := by rfl

/-- Additive splitting of a `2 × 2` block operator into its diagonal and off-diagonal block parts:
`twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ = diagBlockCLM K₁₁ K₂₂ + offDiagBlockCLM K₁₂ K₂₁`. -/
theorem twoByTwoBlockCLM_eq_add (K₁₁ : X →L[ℝ] X) (K₁₂ : Y →L[ℝ] X)
    (K₂₁ : X →L[ℝ] Y) (K₂₂ : Y →L[ℝ] Y) :
    twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂ =
      diagBlockCLM K₁₁ K₂₂ + offDiagBlockCLM K₁₂ K₂₁ := by
  ext u : 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [add_comm]

/-- A `2 × 2` block continuous linear operator on `WithLp 2 (X × Y)` whose four blocks `K₁₁`,
`K₁₂`, `K₂₁`, `K₂₂` are compact operators is compact. -/
theorem isCompactOperator_twoByTwoBlockCLM {K₁₁ : X →L[ℝ] X} {K₁₂ : Y →L[ℝ] X}
    {K₂₁ : X →L[ℝ] Y} {K₂₂ : Y →L[ℝ] Y}
    (hK₁₁ : IsCompactOperator K₁₁) (hK₁₂ : IsCompactOperator K₁₂)
    (hK₂₁ : IsCompactOperator K₂₁) (hK₂₂ : IsCompactOperator K₂₂) :
    IsCompactOperator (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂) := by
  rw [twoByTwoBlockCLM_eq_add, FunLike.coe_add]
  exact (isCompactOperator_diagBlockCLM hK₁₁ hK₂₂).add
    (isCompactOperator_offDiagBlockCLM hK₁₂ hK₂₁)

/-- A `2 × 2` block continuous linear operator on `WithLp 2 (X × Y)` is compact if and only if
all four blocks `K₁₁`, `K₁₂`, `K₂₁`, and `K₂₂` are compact operators. -/
@[simp, grind =]
theorem isCompactOperator_twoByTwoBlockCLM_iff {K₁₁ : X →L[ℝ] X} {K₁₂ : Y →L[ℝ] X}
    {K₂₁ : X →L[ℝ] Y} {K₂₂ : Y →L[ℝ] Y} :
    IsCompactOperator (twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂) ↔
      IsCompactOperator K₁₁ ∧ IsCompactOperator K₁₂ ∧
        IsCompactOperator K₂₁ ∧ IsCompactOperator K₂₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ ↦ isCompactOperator_twoByTwoBlockCLM h₁₁ h₁₂ h₂₁ h₂₂⟩
  · have h₁₁ : K₁₁ = (WithLp.fstL 2 ℝ X Y).comp
        ((twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂).comp inlWithLpTwo) := by ext x; simp
    rw [h₁₁, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inlWithLpTwo).clm_comp (WithLp.fstL 2 ℝ X Y)
  · have h₁₂ : K₁₂ = (WithLp.fstL 2 ℝ X Y).comp
        ((twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂).comp inrWithLpTwo) := by ext y; simp
    rw [h₁₂, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inrWithLpTwo).clm_comp (WithLp.fstL 2 ℝ X Y)
  · have h₂₁ : K₂₁ = (WithLp.sndL 2 ℝ X Y).comp
        ((twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂).comp inlWithLpTwo) := by ext x; simp
    rw [h₂₁, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inlWithLpTwo).clm_comp (WithLp.sndL 2 ℝ X Y)
  · have h₂₂ : K₂₂ = (WithLp.sndL 2 ℝ X Y).comp
        ((twoByTwoBlockCLM K₁₁ K₁₂ K₂₁ K₂₂).comp inrWithLpTwo) := by ext y; simp
    rw [h₂₂, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (h.comp_clm inrWithLpTwo).clm_comp (WithLp.sndL 2 ℝ X Y)

end TwoByTwoBlock

/-! ### 3. Finite `ι × κ` and `N × N` Block Operators on `PiLp 2` -/

section PiBlock

/-- Finite sum of compact continuous linear operators is compact. -/
private lemma isCompactOperator_finset_sum {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset α) (f : α → E →L[ℝ] F) (hf : ∀ a ∈ s, IsCompactOperator (f a)) :
    IsCompactOperator (∑ a ∈ s, f a : E →L[ℝ] F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, FunLike.coe_zero]
    exact isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Private coordinate inclusion `v ↦ PiLp.single 2 j v` as a continuous linear map into
`PiLp 2 X`. -/
private noncomputable def piLpSingleCLM {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : κ → Type*} [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)] (j : κ) :
    X j →L[ℝ] PiLp 2 X :=
  LinearMap.mkContinuous
    { toFun := PiLp.single 2 j
      map_add' := fun _ _ ↦ PiLp.single_add 2 j
      map_smul' := fun c a ↦ by
        ext k
        by_cases h : k = j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h] }
    1
    (fun v ↦ by simp [PiLp.norm_single])

@[simp]
private lemma piLpSingleCLM_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : κ → Type*} [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    (j : κ) (v : X j) :
    piLpSingleCLM j v = PiLp.single 2 j v :=
  rfl

/-- Finite `ι × κ` block continuous linear operator `K : PiLp 2 X →L[ℝ] PiLp 2 Y` with `(i, j)`
block `K i j : X j →L[ℝ] Y i`, acting coordinatewise via `(piBlockCLM K x) i = ∑ j, K i j (x j)`. -/
noncomputable def piBlockCLM {ι κ : Type*} [Fintype κ]
    {X : κ → Type*} {Y : ι → Type*}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (K : ∀ i j, X j →L[ℝ] Y i) : PiLp 2 X →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ∑ j, (K i j).comp (PiLp.proj 2 X j))

/-- Definitional characterization of `piBlockCLM`. -/
theorem piBlockCLM_def {ι κ : Type*} [Fintype κ] {X : κ → Type*} {Y : ι → Type*}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (K : ∀ i j, X j →L[ℝ] Y i) :
    piBlockCLM K =
      (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ ∑ j, (K i j).comp (PiLp.proj 2 X j)) := by rfl

@[simp, grind =]
theorem piBlockCLM_apply {ι κ : Type*} [Fintype κ] {X : κ → Type*} {Y : ι → Type*}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (K : ∀ i j, X j →L[ℝ] Y i) (x : PiLp 2 X) (i : ι) :
    piBlockCLM K x i = ∑ j, K i j (x j) := by simp [piBlockCLM_def]

/-- Every finite `ι × κ` block continuous linear operator `piBlockCLM K` on `PiLp 2` whose blocks
`K i j` are compact operators is compact. -/
theorem isCompactOperator_piBlockCLM {ι κ : Type*} [Finite ι] [Fintype κ]
    {X : κ → Type*} {Y : ι → Type*}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {K : ∀ i j, X j →L[ℝ] Y i} (hK : ∀ i j, IsCompactOperator (K i j)) :
    IsCompactOperator (piBlockCLM K) := by
  rw [piBlockCLM_def]
  let row : ∀ i : ι, PiLp 2 X →L[ℝ] Y i := fun i ↦ ∑ j, (K i j).comp (PiLp.proj 2 X j)
  have hrow : ∀ i : ι, IsCompactOperator (row i) := fun i ↦
    isCompactOperator_finset_sum Finset.univ (fun j ↦ (K i j).comp (PiLp.proj 2 X j))
      fun j _ ↦ (hK i j).comp_clm (PiLp.proj 2 X j)
  exact (IsCompactOperator.pi hrow).clm_comp
    (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap

/-- A finite `ι × κ` block operator `piBlockCLM K` on `PiLp 2` is compact if and only if every
block `K i j` is compact. -/
@[simp, grind =]
theorem isCompactOperator_piBlockCLM_iff {ι κ : Type*} [Finite ι] [Fintype κ]
    {X : κ → Type*} {Y : ι → Type*}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    {K : ∀ i j, X j →L[ℝ] Y i} :
    IsCompactOperator (piBlockCLM K) ↔ ∀ i j, IsCompactOperator (K i j) := by
  refine ⟨fun h i₀ j₀ ↦ ?_, isCompactOperator_piBlockCLM⟩
  classical
  have hentry :
      K i₀ j₀ = (PiLp.proj 2 Y i₀).comp ((piBlockCLM K).comp (piLpSingleCLM j₀)) := by
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply,
      piLpSingleCLM_apply, piBlockCLM_apply]
    rw [Fintype.sum_eq_single j₀]
    · simp
    · intro j hj; simp [Pi.single_eq_of_ne hj]
  simpa [hentry, ContinuousLinearMap.coe_comp] using
    (h.comp_clm (piLpSingleCLM j₀)).clm_comp (PiLp.proj 2 Y i₀)

section BandBlock

variable {N : ℕ} {X Y : Fin N → Type*}
  [∀ j, NormedAddCommGroup (X j)] [∀ j, NormedSpace ℝ (X j)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Single diagonal, subdiagonal, or superdiagonal band of an `N × N` block operator on `PiLp 2`
indexed by integer offset `d : ℤ`, retaining blocks `K i j` where `(i : ℤ) - (j : ℤ) = d` and
setting all other blocks to `0`. -/
noncomputable def piBandBlockCLM (K : ∀ i j : Fin N, X j →L[ℝ] Y i) (d : ℤ) :
    PiLp 2 X →L[ℝ] PiLp 2 Y :=
  piBlockCLM fun (i j : Fin N) ↦ if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d then K i j else 0

/-- Definitional characterization of `piBandBlockCLM`. -/
theorem piBandBlockCLM_def (K : ∀ i j : Fin N, X j →L[ℝ] Y i) (d : ℤ) :
    piBandBlockCLM K d =
      piBlockCLM fun (i j : Fin N) ↦
        if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d then K i j else 0 := by rfl

@[simp, grind =]
theorem piBandBlockCLM_apply (K : ∀ i j : Fin N, X j →L[ℝ] Y i) (d : ℤ)
    (x : PiLp 2 X) (i : Fin N) :
    piBandBlockCLM K d x i =
      ∑ j : Fin N, if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d then K i j (x j) else 0 := by
  rw [piBandBlockCLM_def, piBlockCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

/-- The `d`-th band operator `piBandBlockCLM K d` is compact if and only if every block `K i j`
lying on the `d`-th band `(i : ℤ) - (j : ℤ) = d` is compact. -/
@[simp, grind =]
theorem isCompactOperator_piBandBlockCLM_iff {K : ∀ i j : Fin N, X j →L[ℝ] Y i} {d : ℤ} :
    IsCompactOperator (piBandBlockCLM K d) ↔
      ∀ i j : Fin N, ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d → IsCompactOperator (K i j) := by
  rw [piBandBlockCLM_def, isCompactOperator_piBlockCLM_iff]
  refine ⟨fun h i j hij ↦ by simpa [hij] using h i j, fun h i j ↦ ?_⟩
  by_cases hij : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d
  · simpa [hij] using h i j hij
  · simp [hij, isCompactOperator_zero]

/-- If every block `K i j` on the `d`-th band is compact, then `piBandBlockCLM K d` is compact. -/
theorem isCompactOperator_piBandBlockCLM {K : ∀ i j : Fin N, X j →L[ℝ] Y i} {d : ℤ}
    (hK : ∀ i j : Fin N, ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = d → IsCompactOperator (K i j)) :
    IsCompactOperator (piBandBlockCLM K d) :=
  isCompactOperator_piBandBlockCLM_iff.mpr hK

/-- Band decomposition of an `N × N` block operator on `PiLp 2` as the sum over integer offsets
`d ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)` of its diagonal, subdiagonal, and superdiagonal
bands `piBandBlockCLM K d`. -/
theorem piBlockCLM_eq_sum_piBandBlockCLM (K : ∀ i j : Fin N, X j →L[ℝ] Y i) :
    piBlockCLM K = ∑ d ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1), piBandBlockCLM K d := by
  ext x i
  rw [piBlockCLM_apply, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [piBandBlockCLM_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    rw [Finset.mem_Icc]; have hi := i.isLt; have hj := j.isLt; omega
  rw [Finset.sum_ite_eq _ _ (fun _ ↦ K i j (x j)), ite_eq_left hmem]

end BandBlock

/-- For `1 ≤ N`, the integer band index interval `Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)` has
exact cardinality `2 * N - 1`. -/
theorem card_bandIcc_eq_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).card = 2 * N - 1 := by
  rw [Int.card_Icc]; omega

/-- Cast-to-`ℤ` form of the band-count identity `(Finset.Icc (-N + 1) (N - 1)).card = 2 N - 1`
for `1 ≤ N`. -/
theorem natCast_card_bandIcc {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).card : ℤ) = 2 * (N : ℤ) - 1 := by
  rw [card_bandIcc_eq_two_mul_sub_one hN]; omega

end PiBlock

/-! ### 4. Second-Kind Operators and Calderón Operator-Algebraic Calculus -/

section SecondKindAndCalderon

/-- Every separable rank-at-most-one operator `f.smulRight y : E →L[ℝ] F` (`x ↦ f x • y`) between
real normed spaces is compact. -/
theorem isCompactOperator_smulRight {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] ℝ) (y : F) :
    IsCompactOperator (f.smulRight y) := by
  have hfac : f.smulRight y = (ContinuousLinearMap.toSpanSingleton ℝ y).comp f := by ext x; simp
  rw [hfac]
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ y)).comp_clm f

section SingleSpaceSecondKind

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear endomorphism `T : E →L[ℝ] E` on a real normed space is a second-kind
operator with scalar principal part `c : ℝ` if `T = c • id + K` for some compact continuous
linear operator `K : E →L[ℝ] E`. -/
def IsSecondKindWith (c : ℝ) (T : E →L[ℝ] E) : Prop :=
  ∃ K : E →L[ℝ] E, IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ E + K

/-- Definitional existential unfolding of `IsSecondKindWith`. -/
theorem isSecondKindWith_def (c : ℝ) (T : E →L[ℝ] E) :
    IsSecondKindWith c T ↔
      ∃ K : E →L[ℝ] E, IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ E + K :=
  Iff.rfl

/-- An endomorphism `T : E →L[ℝ] E` satisfies `IsSecondKindWith c T` if and only if the
difference `T - c • id` is a compact operator. -/
@[simp, grind =]
theorem isSecondKindWith_iff (c : ℝ) (T : E →L[ℝ] E) :
    IsSecondKindWith c T ↔ IsCompactOperator (T - c • ContinuousLinearMap.id ℝ E) := by
  rw [isSecondKindWith_def]
  refine ⟨fun ⟨K, hK, hT⟩ ↦ ?_, fun h ↦ ⟨T - c • ContinuousLinearMap.id ℝ E, h, by abel⟩⟩
  have hsub : T - c • ContinuousLinearMap.id ℝ E = K := by rw [hT]; abel
  rwa [hsub]

/-- Adding a compact continuous linear operator preserves `IsSecondKindWith c`. -/
theorem IsSecondKindWith.add_compact {c : ℝ} {T K : E →L[ℝ] E}
    (hT : IsSecondKindWith c T) (hK : IsCompactOperator K) :
    IsSecondKindWith c (T + K) := by
  rw [isSecondKindWith_iff] at hT ⊢
  have heq : T + K - c • ContinuousLinearMap.id ℝ E =
      (T - c • ContinuousLinearMap.id ℝ E) + K := by abel
  rw [heq, FunLike.coe_add]
  exact hT.add hK

/-- Subtracting a compact continuous linear operator preserves `IsSecondKindWith c`. -/
theorem IsSecondKindWith.sub_compact {c : ℝ} {T K : E →L[ℝ] E}
    (hT : IsSecondKindWith c T) (hK : IsCompactOperator K) :
    IsSecondKindWith c (T - K) := by
  rw [sub_eq_add_neg]
  refine hT.add_compact ?_
  rw [FunLike.coe_neg]
  exact hK.neg

/-- Perturbing a second-kind operator by `+ f.smulRight y` preserves its principal scalar `c`. -/
theorem IsSecondKindWith.add_smulRight {c : ℝ} {T : E →L[ℝ] E}
    (hT : IsSecondKindWith c T) (f : E →L[ℝ] ℝ) (y : E) :
    IsSecondKindWith c (T + f.smulRight y) :=
  hT.add_compact (isCompactOperator_smulRight f y)

/-- Perturbing a second-kind operator by `- f.smulRight y` preserves its principal scalar `c`. -/
theorem IsSecondKindWith.sub_smulRight {c : ℝ} {T : E →L[ℝ] E}
    (hT : IsSecondKindWith c T) (f : E →L[ℝ] ℝ) (y : E) :
    IsSecondKindWith c (T - f.smulRight y) :=
  hT.sub_compact (isCompactOperator_smulRight f y)

/-- Calkin-algebra left cancellation for second-kind operators: if `A : E →L[ℝ] E` is second-kind
with nonzero scalar `a ≠ 0` and `A.comp B` is second-kind with scalar `a * b`, then `B` is
second-kind with scalar `b`. -/
theorem isSecondKindWith_of_comp_left {a b : ℝ} {A B : E →L[ℝ] E} (ha : a ≠ 0)
    (hA : IsSecondKindWith a A) (hAB : IsSecondKindWith (a * b) (A.comp B)) :
    IsSecondKindWith b B := by
  obtain ⟨KA, hKA, rfl⟩ := hA
  obtain ⟨KAB, hKAB, hAB_eq⟩ := hAB
  rw [isSecondKindWith_iff]
  have hrel : a • (B - b • ContinuousLinearMap.id ℝ E) = KAB - KA.comp B := by
    calc
      a • (B - b • ContinuousLinearMap.id ℝ E)
          = ((a • ContinuousLinearMap.id ℝ E + KA).comp B - KA.comp B) -
              (a * b) • ContinuousLinearMap.id ℝ E := by
            ext x; simp [mul_smul, sub_eq_add_neg, add_assoc]
      _ = KAB - KA.comp B := by rw [hAB_eq]; abel
  have hB : B - b • ContinuousLinearMap.id ℝ E = a⁻¹ • (KAB - KA.comp B) := by
    rw [← hrel, inv_smul_smul₀ ha]
  rw [hB, FunLike.coe_smul]
  refine IsCompactOperator.smul ?_ a⁻¹
  rw [FunLike.coe_sub]
  exact hKAB.sub (hKA.comp_clm B)

end SingleSpaceSecondKind

section CalderonScale

variable {H_pos H_neg H_three : Type*}
  [NormedAddCommGroup H_pos] [NormedSpace ℝ H_pos]
  [NormedAddCommGroup H_neg] [NormedSpace ℝ H_neg]
  [NormedAddCommGroup H_three] [NormedSpace ℝ H_three]

/-- Three-space Sobolev-scale Calderón product identity: if `-S_pos ∘ N_three` on `H_three` and
`-S_neg ∘ N_pos` on `H_pos` are second-kind operators with principal scalar `1 / 4` and
`Δ_hat : H_three ≃L[ℝ] H_neg` is a continuous linear equivalence, then the six-factor product
`(S_neg ∘ Δ_hat ∘ S_pos) ∘ (N_three ∘ Δ_hat⁻¹ ∘ N_pos)` is second-kind on `H_pos` with principal
scalar `1 / 16`. -/
theorem isSecondKindWith_sixteenth_of_calderon_scale
    {S_neg : H_neg →L[ℝ] H_pos} {S_pos : H_pos →L[ℝ] H_three} {Δ_hat : H_three ≃L[ℝ] H_neg}
    {N_pos : H_pos →L[ℝ] H_neg} {N_three : H_three →L[ℝ] H_pos}
    (hSN_three : IsSecondKindWith (1 / 4) (-S_pos.comp N_three))
    (hSN_pos : IsSecondKindWith (1 / 4) (-S_neg.comp N_pos)) :
    IsSecondKindWith (1 / 16)
      ((S_neg.comp (Δ_hat.toContinuousLinearMap.comp S_pos)).comp
        (N_three.comp (Δ_hat.symm.toContinuousLinearMap.comp N_pos))) := by
  obtain ⟨K₁, hK₁, hK₁_eq⟩ := hSN_three
  obtain ⟨K₂, hK₂, hK₂_eq⟩ := hSN_pos
  have hSN₃ : S_pos.comp N_three = -(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ H_three - K₁ := by
    calc
      S_pos.comp N_three = -(-S_pos.comp N_three) := by abel
      _ = -(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ H_three - K₁ := by
        rw [hK₁_eq]; ext x; simp [sub_eq_add_neg, add_comm]
  have hSN₁ : -(1 / 4 : ℝ) • (S_neg.comp N_pos) =
      (1 / 16 : ℝ) • ContinuousLinearMap.id ℝ H_pos + (1 / 4 : ℝ) • K₂ := by
    calc
      -(1 / 4 : ℝ) • (S_neg.comp N_pos) = (1 / 4 : ℝ) • (-S_neg.comp N_pos) := by ext x; simp
      _ = (1 / 16 : ℝ) • ContinuousLinearMap.id ℝ H_pos + (1 / 4 : ℝ) • K₂ := by
        rw [hK₂_eq, smul_add, smul_smul]; norm_num
  set R : H_pos →L[ℝ] H_pos :=
    (S_neg.comp Δ_hat.toContinuousLinearMap).comp
      (K₁.comp (Δ_hat.symm.toContinuousLinearMap.comp N_pos))
  refine ⟨(1 / 4 : ℝ) • K₂ - R, ?_, ?_⟩
  · rw [FunLike.coe_sub, FunLike.coe_smul]
    exact (hK₂.smul (1 / 4 : ℝ)).sub
      ((hK₁.comp_clm (Δ_hat.symm.toContinuousLinearMap.comp N_pos)).clm_comp
        (S_neg.comp Δ_hat.toContinuousLinearMap))
  · have hassoc :
        (S_neg.comp (Δ_hat.toContinuousLinearMap.comp S_pos)).comp
            (N_three.comp (Δ_hat.symm.toContinuousLinearMap.comp N_pos)) =
          (S_neg.comp Δ_hat.toContinuousLinearMap).comp
            ((S_pos.comp N_three).comp (Δ_hat.symm.toContinuousLinearMap.comp N_pos)) := by
      ext x; rfl
    have hexpand :
        (S_neg.comp Δ_hat.toContinuousLinearMap).comp
            ((-(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ H_three - K₁).comp
              (Δ_hat.symm.toContinuousLinearMap.comp N_pos)) =
          -(1 / 4 : ℝ) • (S_neg.comp N_pos) - R := by
      ext x; simp [R, sub_eq_add_neg]
    rw [hassoc, hSN₃, hexpand, hSN₁]
    abel

/-- Three-space Sobolev-scale Calderón regularization theorem: given real normed spaces `H_pos`,
`H_neg`, `H_three`, continuous linear maps `S_neg : H_neg →L[ℝ] H_pos`,
`S_pos : H_pos →L[ℝ] H_three`, `N_pos : H_pos →L[ℝ] H_neg`, `N_three : H_three →L[ℝ] H_pos`, and
a continuous linear equivalence `Δ_hat : H_three ≃L[ℝ] H_neg`, if `-S_pos ∘ N_three`,
`-S_neg ∘ N_pos`, and `S_neg ∘ Δ_hat ∘ S_pos` are second-kind with scalar `1 / 4`, then
`N_three ∘ Δ_hat⁻¹ ∘ N_pos` is second-kind on `H_pos` with scalar `1 / 4`. -/
theorem isSecondKindWith_quarter_of_calderon_scale
    {S_neg : H_neg →L[ℝ] H_pos} {S_pos : H_pos →L[ℝ] H_three} {Δ_hat : H_three ≃L[ℝ] H_neg}
    {N_pos : H_pos →L[ℝ] H_neg} {N_three : H_three →L[ℝ] H_pos}
    (hSN_three : IsSecondKindWith (1 / 4) (-S_pos.comp N_three))
    (hSN_pos : IsSecondKindWith (1 / 4) (-S_neg.comp N_pos))
    (hSΔS : IsSecondKindWith (1 / 4) (S_neg.comp (Δ_hat.toContinuousLinearMap.comp S_pos))) :
    IsSecondKindWith (1 / 4)
      (N_three.comp (Δ_hat.symm.toContinuousLinearMap.comp N_pos)) := by
  have hprod := isSecondKindWith_sixteenth_of_calderon_scale (Δ_hat := Δ_hat) hSN_three hSN_pos
  have hmul : (1 / 4 : ℝ) * (1 / 4 : ℝ) = 1 / 16 := by norm_num
  rw [← hmul] at hprod
  exact isSecondKindWith_of_comp_left (by norm_num : (1 / 4 : ℝ) ≠ 0) hSΔS hprod

end CalderonScale

/-- Single-space specialization of the six-factor Calderón product identity: if `-S ∘ N` is
second-kind with scalar `1 / 4` and `Δ_hat : E ≃L[ℝ] E`, then
`(S ∘ Δ_hat ∘ S) ∘ (N ∘ Δ_hat⁻¹ ∘ N)` is second-kind with scalar `1 / 16`. -/
theorem isSecondKindWith_sixteenth_of_calderon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S N : E →L[ℝ] E} {Δ_hat : E ≃L[ℝ] E}
    (hSN : IsSecondKindWith (1 / 4) (-S.comp N)) :
    IsSecondKindWith (1 / 16)
      ((S.comp (Δ_hat.toContinuousLinearMap.comp S)).comp
        (N.comp (Δ_hat.symm.toContinuousLinearMap.comp N))) :=
  isSecondKindWith_sixteenth_of_calderon_scale hSN hSN

/-- Single-space specialization of the Calderón `1 / 4` theorem: if `-S ∘ N` and
`S ∘ Δ_hat ∘ S` are second-kind operators on `E` with principal scalar `1 / 4`, then
`N ∘ Δ_hat⁻¹ ∘ N` is second-kind on `E` with principal scalar `1 / 4`. -/
theorem isSecondKindWith_quarter_of_calderon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S N : E →L[ℝ] E} {Δ_hat : E ≃L[ℝ] E}
    (hSN : IsSecondKindWith (1 / 4) (-S.comp N))
    (hSΔS : IsSecondKindWith (1 / 4) (S.comp (Δ_hat.toContinuousLinearMap.comp S))) :
    IsSecondKindWith (1 / 4) (N.comp (Δ_hat.symm.toContinuousLinearMap.comp N)) :=
  isSecondKindWith_quarter_of_calderon_scale hSN hSN hSΔS

/-! ### 5. Compactness of Calderón Triple Operator Compositions -/

section TripleProducts

variable {E₁ E₂ E₃ E₄ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]

/-- A triple composition `N_three ∘ Δ_inv ∘ D_star` of continuous linear maps is compact whenever
the rightmost factor `D_star` is compact. -/
theorem isCompactOperator_comp_comp_of_right
    (N_three : E₃ →L[ℝ] E₄) (Δ_inv : E₂ →L[ℝ] E₃) {D_star : E₁ →L[ℝ] E₂}
    (hD_star : IsCompactOperator D_star) :
    IsCompactOperator (N_three.comp (Δ_inv.comp D_star)) :=
  (hD_star.clm_comp Δ_inv).clm_comp N_three

/-- A triple composition `D_op ∘ Δ_inv' ∘ N_pos` of continuous linear maps is compact whenever
the leftmost factor `D_op` is compact. -/
theorem isCompactOperator_comp_comp_of_left
    {D_op : E₃ →L[ℝ] E₄} (Δ_inv' : E₂ →L[ℝ] E₃) (N_pos : E₁ →L[ℝ] E₂)
    (hD_op : IsCompactOperator D_op) :
    IsCompactOperator (D_op.comp (Δ_inv'.comp N_pos)) :=
  hD_op.comp_clm (Δ_inv'.comp N_pos)

/-- A triple composition `D_op ∘ Δ_inv' ∘ D_star` with compact outer factors is compact. -/
theorem isCompactOperator_comp_comp_of_both
    {D_op : E₃ →L[ℝ] E₄} (Δ_inv' : E₂ →L[ℝ] E₃) {D_star : E₁ →L[ℝ] E₂}
    (hD_op : IsCompactOperator D_op) :
    IsCompactOperator (D_op.comp (Δ_inv'.comp D_star)) :=
  isCompactOperator_comp_comp_of_left Δ_inv' D_star hD_op

/-- Any triple composition `A ∘ B ∘ C` of continuous linear maps in which at least one of the
three factors `A`, `B`, or `C` is compact is itself a compact operator (covering off-diagonal
multi-compartment Calderón products where `i ≠ j` or `j ≠ k`). -/
theorem isCompactOperator_comp_comp_of_or {A : E₃ →L[ℝ] E₄} {B : E₂ →L[ℝ] E₃} {C : E₁ →L[ℝ] E₂}
    (h : IsCompactOperator A ∨ IsCompactOperator B ∨ IsCompactOperator C) :
    IsCompactOperator (A.comp (B.comp C)) := by
  rcases h with hA | hB | hC
  · exact hA.comp_clm (B.comp C)
  · exact (hB.comp_clm C).clm_comp A
  · exact (hC.clm_comp B).clm_comp A

end TripleProducts

/-- Joint compactness of the three double-layer preconditioned products
`N_three ∘ Δ_inv ∘ D_star`, `D_op ∘ Δ_inv' ∘ N_pos`, and `D_op ∘ Δ_inv' ∘ D_star` whenever the
double-layer operator `D_op` and adjoint double-layer operator `D_star` are compact. -/
theorem isCompactOperator_calderon_triple_products
    {H_pos H_pos' H_neg H_neg' H_three H_dom H_cod : Type*}
    [NormedAddCommGroup H_pos] [NormedSpace ℝ H_pos] [NormedAddCommGroup H_pos']
    [NormedSpace ℝ H_pos'] [NormedAddCommGroup H_neg] [NormedSpace ℝ H_neg]
    [NormedAddCommGroup H_neg'] [NormedSpace ℝ H_neg'] [NormedAddCommGroup H_three]
    [NormedSpace ℝ H_three] [NormedAddCommGroup H_dom] [NormedSpace ℝ H_dom]
    [NormedAddCommGroup H_cod] [NormedSpace ℝ H_cod]
    (N_three : H_three →L[ℝ] H_pos) (Δ_inv : H_neg →L[ℝ] H_three)
    (N_pos : H_pos' →L[ℝ] H_neg) (Δ_inv' : H_neg →L[ℝ] H_dom)
    {D_op : H_dom →L[ℝ] H_cod} {D_star : H_neg' →L[ℝ] H_neg}
    (hD_op : IsCompactOperator D_op) (hD_star : IsCompactOperator D_star) :
    IsCompactOperator (N_three.comp (Δ_inv.comp D_star)) ∧
      IsCompactOperator (D_op.comp (Δ_inv'.comp N_pos)) ∧
        IsCompactOperator (D_op.comp (Δ_inv'.comp D_star)) :=
  ⟨isCompactOperator_comp_comp_of_right N_three Δ_inv hD_star,
    isCompactOperator_comp_comp_of_left Δ_inv' N_pos hD_op,
    isCompactOperator_comp_comp_of_both Δ_inv' hD_op⟩

end SecondKindAndCalderon

/-! ### 6. Infinite-Dimensional Non-Vacuity Witnesses on `ℓ²(ℕ, ℝ)` -/

section InfiniteDimensionalWitness

/-- On an infinite-dimensional real normed space `E`, no operator `T` satisfying
`IsSecondKindWith c T` with `c ≠ 0` is compact. -/
theorem not_isCompactOperator_of_isSecondKindWith_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {c : ℝ} (hc : c ≠ 0) {T : E →L[ℝ] E}
    (hT : IsSecondKindWith c T) : ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨R, hR, rfl⟩ := hT
  have hcid : IsCompactOperator (c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
    have hsub : (c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) =
        (c • ContinuousLinearMap.id ℝ E + R) - R := by abel
    rw [hsub, FunLike.coe_sub]; exact hK.sub hR
  have hid : IsCompactOperator (id : E → E) := by
    simpa [inv_smul_smul₀ hc] using hcid.smul c⁻¹
  exact hinf (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) hid)

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦
  hfin.not_linearIndependent_of_infinite (fun i : ℕ ↦ lp.single 2 i (1 : ℝ))
    (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 2))

private lemma antitone_harmonicNNReal : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by gcongr)

/-- Concrete nonzero compact diagonal operator `(xₙ) ↦ ((n + 1)⁻¹ xₙ)` on the infinite-dimensional
Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def harmonicSeqCompactCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ antitone_harmonicNNReal)

@[simp, grind =]
theorem harmonicSeqCompactCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicSeqCompactCLM x n = ((n : ℝ) + 1)⁻¹ * x n := by
  rw [harmonicSeqCompactCLM, lp.diagonalCLM_apply, lp.ofAntitone_apply]; push_cast; rfl

/-- `harmonicSeqCompactCLM` is nonzero (`harmonicSeqCompactCLM e₀ = e₀ ≠ 0`). -/
theorem harmonicSeqCompactCLM_ne_zero : harmonicSeqCompactCLM ≠ 0 := by
  intro hzero
  have heval : harmonicSeqCompactCLM (lp.single 2 0 (1 : ℝ)) 0 = 0 := by rw [hzero]; rfl
  have hval : harmonicSeqCompactCLM (lp.single 2 0 (1 : ℝ)) 0 = 1 := by simp
  linarith

/-- `harmonicSeqCompactCLM` is a compact operator on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompactOperator_harmonicSeqCompactCLM : IsCompactOperator harmonicSeqCompactCLM := by
  rw [harmonicSeqCompactCLM]
  apply lp.isCompactOperator_diagonalCLM
  rw [Nat.cofinite_eq_atTop]
  refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [lp.norm_ofAntitone_apply]; push_cast; rw [one_div]

/-- Non-vacuous infinite-dimensional witness for `isCompactOperator_twoByTwoBlockCLM`: the `2 × 2`
block operator on `WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)` with all four blocks
equal to `harmonicSeqCompactCLM` is compact. -/
theorem isCompactOperator_twoByTwoBlock_lp_nat_two :
    IsCompactOperator (twoByTwoBlockCLM harmonicSeqCompactCLM harmonicSeqCompactCLM
      harmonicSeqCompactCLM harmonicSeqCompactCLM) :=
  isCompactOperator_twoByTwoBlockCLM isCompactOperator_harmonicSeqCompactCLM
    isCompactOperator_harmonicSeqCompactCLM isCompactOperator_harmonicSeqCompactCLM
    isCompactOperator_harmonicSeqCompactCLM

/-- The `2 × 2` block witness on `lp (fun _ : ℕ ↦ ℝ) 2` is nonzero. -/
theorem twoByTwoBlock_lp_nat_two_ne_zero :
    twoByTwoBlockCLM harmonicSeqCompactCLM harmonicSeqCompactCLM
      harmonicSeqCompactCLM harmonicSeqCompactCLM ≠ 0 := by
  intro hzero; apply harmonicSeqCompactCLM_ne_zero; ext x : 1
  have h := congrArg WithLp.fst
    (DFunLike.congr_fun hzero (WithLp.toLp 2 (x, (0 : lp (fun _ : ℕ ↦ ℝ) 2))))
  simpa using h

/-- Concrete single-layer model operator `(1 / 2) • id + harmonicSeqCompactCLM` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def calderonSingleLayerSeqCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + harmonicSeqCompactCLM

/-- Definitional characterization of `calderonSingleLayerSeqCLM`. -/
theorem calderonSingleLayerSeqCLM_def :
    calderonSingleLayerSeqCLM =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + harmonicSeqCompactCLM := by
  rfl

@[simp, grind =]
theorem calderonSingleLayerSeqCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    calderonSingleLayerSeqCLM x = (1 / 2 : ℝ) • x + harmonicSeqCompactCLM x := by rfl

/-- Concrete hypersingular model operator `-(1 / 2) • id + harmonicSeqCompactCLM` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def calderonHypersingularSeqCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + harmonicSeqCompactCLM

/-- Definitional characterization of `calderonHypersingularSeqCLM`. -/
theorem calderonHypersingularSeqCLM_def :
    calderonHypersingularSeqCLM =
      -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + harmonicSeqCompactCLM := by
  rfl

@[simp, grind =]
theorem calderonHypersingularSeqCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    calderonHypersingularSeqCLM x = -(1 / 2 : ℝ) • x + harmonicSeqCompactCLM x := by rfl

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2` instantiating the Calderón
hypotheses with nonzero compact perturbations and verifying both `IsSecondKindWith (1 / 4)` and
non-compactness of the resulting second-kind operator. -/
theorem isSecondKindWith_quarter_calderon_lp_nat_two :
    let Δ_hat := ContinuousLinearEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    IsSecondKindWith (1 / 4) (-calderonSingleLayerSeqCLM.comp calderonHypersingularSeqCLM) ∧
      IsSecondKindWith (1 / 4)
        (calderonSingleLayerSeqCLM.comp
          (Δ_hat.toContinuousLinearMap.comp calderonSingleLayerSeqCLM)) ∧
      IsSecondKindWith (1 / 4)
        (calderonHypersingularSeqCLM.comp
          (Δ_hat.symm.toContinuousLinearMap.comp calderonHypersingularSeqCLM)) ∧
      ¬ IsCompactOperator
        (calderonHypersingularSeqCLM.comp
          (Δ_hat.symm.toContinuousLinearMap.comp calderonHypersingularSeqCLM)) := by
  intro Δ_hat
  have hK : IsCompactOperator harmonicSeqCompactCLM := isCompactOperator_harmonicSeqCompactCLM
  have hK2 : IsCompactOperator (harmonicSeqCompactCLM.comp harmonicSeqCompactCLM) :=
    hK.comp_clm harmonicSeqCompactCLM
  have hSN :
      IsSecondKindWith (1 / 4) (-calderonSingleLayerSeqCLM.comp calderonHypersingularSeqCLM) := by
    rw [isSecondKindWith_iff]
    have heq : -calderonSingleLayerSeqCLM.comp calderonHypersingularSeqCLM -
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) =
        -(harmonicSeqCompactCLM.comp harmonicSeqCompactCLM) := by
      ext x : 1
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply,
        ContinuousLinearMap.comp_apply, calderonSingleLayerSeqCLM_apply,
        calderonHypersingularSeqCLM_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul]
      module
    rw [heq, FunLike.coe_neg]; exact hK2.neg
  have hSΔS : IsSecondKindWith (1 / 4)
      (calderonSingleLayerSeqCLM.comp
        (Δ_hat.toContinuousLinearMap.comp calderonSingleLayerSeqCLM)) := by
    rw [isSecondKindWith_iff]
    have heq : calderonSingleLayerSeqCLM.comp
        (Δ_hat.toContinuousLinearMap.comp calderonSingleLayerSeqCLM) -
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) =
        harmonicSeqCompactCLM + harmonicSeqCompactCLM.comp harmonicSeqCompactCLM := by
      ext x : 1
      change calderonSingleLayerSeqCLM (calderonSingleLayerSeqCLM x) - (1 / 4 : ℝ) • x =
        harmonicSeqCompactCLM x + harmonicSeqCompactCLM (harmonicSeqCompactCLM x)
      simp only [calderonSingleLayerSeqCLM_apply, map_add, map_smul]; module
    rw [heq, FunLike.coe_add]; exact hK.add hK2
  have hNΔN := isSecondKindWith_quarter_of_calderon (Δ_hat := Δ_hat) hSN hSΔS
  exact ⟨hSN, hSΔS, hNΔN, not_isCompactOperator_of_isSecondKindWith_ne_zero
    not_finiteDimensional_lp_nat_two (by norm_num : (1 / 4 : ℝ) ≠ 0) hNΔN⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2211_01967
