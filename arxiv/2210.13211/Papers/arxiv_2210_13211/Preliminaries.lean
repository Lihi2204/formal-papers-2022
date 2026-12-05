module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam
   Johnson, "Controlled continuous $g$-frames and their duals in Hilbert spaces",
   arXiv:2210.13211, https://arxiv.org/abs/2210.13211. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ContinuousFrame.Defs
public import PaperLib.Analysis.ContinuousFrame.Operators
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Controlled Continuous $g$-Frames: Preliminaries and Definitions

This module formalizes the Section 1 preliminaries and definitions of Mohamed Rossafi, Fakhr-dine
Nhari, and P. Sam Johnson, *"Controlled continuous $g$-frames and their duals in Hilbert spaces"*
(`arXiv:2210.13211`, Section 1).

## Main declarations

- `exists_isMeasurableFiberSeq_closedSubspaces`: Dixmier measurable fiber sequence induced by
  orthogonal projections onto closed subspaces of a second-countable Hilbert space.
- `isStrictlyPositive_iff_isPositive_and_isUnit`, `exists_loewner_bounds_iff_cfcSqrt_bounds`,
  `exists_loewner_bounds_iff_isPositive_and_isUnit`, `lemma_1_1_tfae`: equivalences between
  two-sided Loewner bounds, positive square-root bounds, and positive invertibility.
- `cfcSqrt_comp_eq_of_commute`, `invSqrt_comp_eq_of_commute`,
  `smul_one_le_and_le_smul_one_of_similar`: commuting positive square-root calculus and similarity
  bounds.
- `IsControlledContinuousFrameWithBounds`, `IsControlledContinuousFrame`,
  `IsBiControlledContinuousFrameWithBounds`, `IsBiControlledContinuousFrame`: $P$-controlled and
  $(P, Q)$-controlled continuous vector frames.
- `existsUnique_contGFrameCLM`: unique existence, positivity, and invertibility of the continuous
  $g$-frame operator.
- `IsControlledContinuousGBesselWithBound`, `IsControlledContinuousGBessel`,
  `IsControlledContinuousGFrameWithBounds`, `IsControlledContinuousGFrame`,
  `isControlledContinuousGFrameWithBounds_scalarGFamily_iff`: $(P, Q)$-controlled continuous
  $g$-Bessel families and $g$-frames.

## Source correspondence

- `main.tex` L115–127 (closed subspaces and $\ell^2(\{H_w\}_w)$):
  `exists_isMeasurableFiberSeq_closedSubspaces`.
- `main.tex` L129–139 (Lemma 1.1): `lemma_1_1_tfae`.
- `main.tex` L141–146 (Definition 1.2): `IsControlledContinuousFrameWithBounds`,
  `IsControlledContinuousFrame`.
- `main.tex` L147–166 (Definition 1.3): `existsUnique_contGFrameCLM`.
- `main.tex` L167–175 (Definition 1.4): `IsControlledContinuousGBesselWithBound`,
  `IsControlledContinuousGBessel`, `IsControlledContinuousGFrameWithBounds`,
  `IsControlledContinuousGFrame`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for controlled operator and example
notes in later sections).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2210_13211

/-! ### Closed Subspaces of a Separable Hilbert Space -/

section ClosedSubspaces

variable {𝕜 L Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
  [MeasurableSpace Ω]

/-- Any family `S : Ω → Submodule 𝕜 L` of closed subspaces of a second-countable Hilbert space `L`
whose orthogonal projections `w ↦ (S w).starProjection x` are measurable admits a Dixmier
measurable fiber sequence `e : ℕ → ∀ w : Ω, S w`. -/
theorem exists_isMeasurableFiberSeq_closedSubspaces (S : Ω → Submodule 𝕜 L)
    [∀ w : Ω, CompleteSpace (S w)] [MeasurableSpace L] [OpensMeasurableSpace L]
    [SecondCountableTopology L]
    (hmeas : ∀ x : L, Measurable fun w : Ω ↦ ((S w).starProjection x : L)) :
    ∃ e : ℕ → ∀ w : Ω, S w, InnerProductSpace.IsMeasurableFiberSeq 𝕜 e := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense L
  obtain ⟨d, hd_range⟩ := hD_count.exists_eq_range hD_dense.nonempty
  have hd_dense : DenseRange d := by simpa [DenseRange, hd_range] using hD_dense
  refine ⟨fun n w ↦ (S w).orthogonalProjectionOnto (d n), fun w ↦ ?_, fun m n ↦ ?_⟩
  · have hproj_surj : Function.Surjective (S w).orthogonalProjectionOnto := fun y ↦
      ⟨(y : L), Subtype.ext (by simp)⟩
    have hrange_dense :
        DenseRange (fun n : ℕ ↦ (S w).orthogonalProjectionOnto (d n)) :=
      hproj_surj.denseRange.comp hd_dense (S w).orthogonalProjectionOnto.continuous
    refine hrange_dense.mono ?_
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n, rfl⟩
  · have heq :
        (fun w : Ω ↦
          ⟪(S w).orthogonalProjectionOnto (d m), (S w).orthogonalProjectionOnto (d n)⟫_𝕜) =
        fun w : Ω ↦ ⟪((S w).starProjection (d m) : L), ((S w).starProjection (d n) : L)⟫_𝕜 := by
      ext w
      rfl
    rw [heq]
    exact (hmeas (d m)).inner (hmeas (d n))

end ClosedSubspaces

/-! ### Lemma 1.1: Positive Invertible Operators and Loewner Interval Bounds -/

section LemmaOneOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma real_smul_one_eq_ofReal [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (c : ℝ) :
    c • (1 : H →L[𝕜] H) = (c : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]

lemma real_smul_one_le_real_smul_one [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : H →L[𝕜] H) ≤ b • (1 : H →L[𝕜] H) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', ← sub_smul]
  have hsa : IsSelfAdjoint ((b - a) • (1 : H →L[𝕜] H)) := by
    rw [real_smul_one_eq_ofReal, IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      star_one]
  refine ⟨hsa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, real_smul_one_eq_ofReal, smul_apply, one_apply_eq_self,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  exact mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg ‖x‖)

/-- On a Hilbert space, `IsStrictlyPositive T ↔ T.IsPositive ∧ IsUnit T`. -/
theorem isStrictlyPositive_iff_isPositive_and_isUnit (T : H →L[𝕜] H) :
    _root_.IsStrictlyPositive T ↔ T.IsPositive ∧ IsUnit T := by
  rw [_root_.IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive]

variable [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- Characterization of two-sided Loewner bounds `A • 1 ≤ T ≤ B • 1` (`0 < A ≤ B`) via positivity
and quadratic norm bounds for `CFC.sqrt T`. -/
theorem exists_loewner_bounds_iff_cfcSqrt_bounds (T : H →L[𝕜] H) :
    (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        A • (1 : H →L[𝕜] H) ≤ T ∧ T ≤ B • (1 : H →L[𝕜] H)) ↔
      (T.IsPositive ∧ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        ∀ f : H, A * ‖f‖ ^ 2 ≤ ‖CFC.sqrt T f‖ ^ 2 ∧ ‖CFC.sqrt T f‖ ^ 2 ≤ B * ‖f‖ ^ 2) := by
  constructor
  · rintro ⟨A, B, hA, hAB, hlo, hhi⟩
    have h0 : 0 ≤ A • (1 : H →L[𝕜] H) := by
      simpa only [zero_smul] using real_smul_one_le_real_smul_one (𝕜 := 𝕜) (H := H) hA.le
    have hT0 : 0 ≤ T := h0.trans hlo
    have hpos : T.IsPositive := nonneg_iff_isPositive.mp hT0
    have hfb := (smul_one_le_and_le_smul_one_iff_formBounds hpos.isSelfAdjoint A B).mp ⟨hlo, hhi⟩
    refine ⟨hpos, A, B, hA, hAB, fun f ↦ ?_⟩
    have hnorm_sq : ‖CFC.sqrt T f‖ ^ 2 = RCLike.re ⟪T f, f⟫_𝕜 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hT0 f f, inner_re_symm]
    rw [hnorm_sq]
    exact ⟨(ContinuousLinearMap.lowerFormBoundOn_iff T ⊤ A).mp hfb.1 f Submodule.mem_top,
      (ContinuousLinearMap.upperFormBoundOn_iff T ⊤ B).mp hfb.2 f Submodule.mem_top⟩
  · rintro ⟨hpos, A, B, hA, hAB, hfb⟩
    have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hpos
    refine ⟨A, B, hA, hAB,
      (smul_one_le_and_le_smul_one_iff_formBounds hpos.isSelfAdjoint A B).mpr ⟨?_, ?_⟩⟩
    · rw [ContinuousLinearMap.lowerFormBoundOn_iff]
      intro f _
      have hnorm_sq : ‖CFC.sqrt T f‖ ^ 2 = RCLike.re ⟪T f, f⟫_𝕜 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hT0 f f,
          inner_re_symm]
      simpa only [hnorm_sq] using (hfb f).1
    · rw [ContinuousLinearMap.upperFormBoundOn_iff]
      intro f _
      have hnorm_sq : ‖CFC.sqrt T f‖ ^ 2 = RCLike.re ⟪T f, f⟫_𝕜 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_apply_eq_inner_cfcSqrt hT0 f f,
          inner_re_symm]
      simpa only [hnorm_sq] using (hfb f).2

/-- Characterization of two-sided Loewner bounds `A • 1 ≤ T ≤ B • 1` (`0 < A ≤ B`) as
positivity and invertibility (`T.IsPositive ∧ IsUnit T`). -/
theorem exists_loewner_bounds_iff_isPositive_and_isUnit (T : H →L[𝕜] H) :
    (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        A • (1 : H →L[𝕜] H) ≤ T ∧ T ≤ B • (1 : H →L[𝕜] H)) ↔
      (T.IsPositive ∧ IsUnit T) := by
  rw [← isStrictlyPositive_iff_isPositive_and_isUnit]
  constructor
  · rintro ⟨A, _, hA, _, hlo, _⟩
    have h0 : 0 ≤ A • (1 : H →L[𝕜] H) := by
      simpa only [zero_smul] using real_smul_one_le_real_smul_one (𝕜 := 𝕜) (H := H) hA.le
    have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp (h0.trans hlo)).isSelfAdjoint
    exact isStrictlyPositive_of_smul_one_le hsa hA hlo
  · intro hsp
    obtain ⟨_, A, hA, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
    have hsa : IsSelfAdjoint T := hsp.nonneg.isSelfAdjoint
    have hlo : A • (1 : H →L[𝕜] H) ≤ T :=
      (smul_one_le_iff_lowerFormBoundOn hsa).mpr
        ((ContinuousLinearMap.lowerFormBoundOn_iff T ⊤ A).mpr fun x _ ↦ by
          rw [inner_re_symm]
          exact hcoer x)
    have hle_norm : T ≤ ‖T‖ • (1 : H →L[𝕜] H) :=
      (opNorm_le_iff_le_smul_one_of_nonneg hsp.nonneg (norm_nonneg T)).mp le_rfl
    refine ⟨A, max A ‖T‖, hA, le_max_left _ _, hlo, ?_⟩
    exact hle_norm.trans (real_smul_one_le_real_smul_one (le_max_right _ _))

/-- Three-way equivalence for a bounded linear operator `T : H →L[𝕜] H` on a Hilbert space:
two-sided Loewner bounds `A • 1 ≤ T ≤ B • 1` (`0 < A ≤ B`), positivity with quadratic
`CFC.sqrt T` bounds, and `T.IsPositive ∧ IsUnit T` (`T ∈ GL⁺(H)`). -/
theorem lemma_1_1_tfae (T : H →L[𝕜] H) :
    [∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        A • (1 : H →L[𝕜] H) ≤ T ∧ T ≤ B • (1 : H →L[𝕜] H),
      T.IsPositive ∧ ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
        ∀ f : H, A * ‖f‖ ^ 2 ≤ ‖CFC.sqrt T f‖ ^ 2 ∧ ‖CFC.sqrt T f‖ ^ 2 ≤ B * ‖f‖ ^ 2,
      T.IsPositive ∧ IsUnit T].TFAE := by
  tfae_have 1 ↔ 2 := exists_loewner_bounds_iff_cfcSqrt_bounds T
  tfae_have 1 ↔ 3 := exists_loewner_bounds_iff_isPositive_and_isUnit T
  tfae_finish

end LemmaOneOne

/-! ### Commuting Positive Operator Square Roots and Similarity Spectrum Bounds -/

section PositiveCalculus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- If `P` commutes with `A`, then `CFC.sqrt P` commutes with `A`. -/
theorem commute_cfcSqrt_left {P A : H →L[𝕜] H} (hPA : Commute P A) :
    Commute (CFC.sqrt P) A := by
  by_cases hP : 0 ≤ P
  · rw [CFC.sqrt_eq_real_sqrt P hP, cfcₙ_eq_cfc]
    exact _root_.Commute.cfc_real hPA Real.sqrt
  · rw [CFC.sqrt_of_not_nonneg hP]
    exact Commute.zero_left A

/-- If `A` commutes with `P`, then `A` commutes with `CFC.sqrt P`. -/
theorem commute_cfcSqrt_right {A P : H →L[𝕜] H} (hAP : Commute A P) :
    Commute A (CFC.sqrt P) :=
  (commute_cfcSqrt_left hAP.symm).symm

/-- If `P` commutes with `A`, then `invSqrt P` commutes with `A`. -/
theorem commute_invSqrt_left {P A : H →L[𝕜] H} (hPA : Commute P A) :
    Commute (invSqrt P) A := by
  rw [invSqrt_def]
  exact _root_.Commute.cfc_real hPA fun t : ℝ ↦ (Real.sqrt t)⁻¹

/-- If `A` commutes with `P`, then `A` commutes with `invSqrt P`. -/
theorem commute_invSqrt_right {A P : H →L[𝕜] H} (hAP : Commute A P) :
    Commute A (invSqrt P) :=
  (commute_invSqrt_left hAP.symm).symm

/-- For `0 ≤ P`, `CFC.sqrt (P ∘L P) = P`. -/
theorem cfcSqrt_comp_self_eq {P : H →L[𝕜] H} (hP : 0 ≤ P) :
    CFC.sqrt (P ∘L P) = P := by
  have hsq : 0 ≤ P ∘L P := by
    have heq : P ∘L P = P.adjoint ∘L P := by
      rw [(nonneg_iff_isPositive.mp hP).isSelfAdjoint.adjoint_eq]
    rw [heq]
    exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self P)
  exact ((eq_cfcSqrt_iff hsq).mpr ⟨hP, rfl⟩).symm

/-- If `P` and `Q` are strictly positive and commute, then `P ∘L Q` is strictly positive. -/
theorem isStrictlyPositive_comp {P Q : H →L[𝕜] H} (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) :
    _root_.IsStrictlyPositive (P ∘L Q) :=
  (_root_.IsStrictlyPositive.commute_iff hP hQ).mp hPQ

/-- If `0 ≤ P`, `0 ≤ Q`, and `Commute P Q`, then `CFC.sqrt (P ∘L Q) = CFC.sqrt P ∘L CFC.sqrt Q`. -/
theorem cfcSqrt_comp_eq_of_commute {P Q : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : Commute P Q) :
    CFC.sqrt (P ∘L Q) = CFC.sqrt P ∘L CFC.sqrt Q := by
  have hPQ0 : 0 ≤ P ∘L Q := _root_.Commute.mul_nonneg hP hQ hPQ
  have hcomm_sqrt : Commute (CFC.sqrt P) (CFC.sqrt Q) :=
    commute_cfcSqrt_left (commute_cfcSqrt_right hPQ)
  have hprod_nonneg : 0 ≤ CFC.sqrt P ∘L CFC.sqrt Q :=
    _root_.Commute.mul_nonneg (CFC.sqrt_nonneg P) (CFC.sqrt_nonneg Q) hcomm_sqrt
  have hprod_sq : (CFC.sqrt P ∘L CFC.sqrt Q) ∘L (CFC.sqrt P ∘L CFC.sqrt Q) = P ∘L Q := by
    calc (CFC.sqrt P ∘L CFC.sqrt Q) ∘L (CFC.sqrt P ∘L CFC.sqrt Q)
        = CFC.sqrt P ∘L (CFC.sqrt Q ∘L CFC.sqrt P) ∘L CFC.sqrt Q := by simp only [comp_assoc]
      _ = CFC.sqrt P ∘L (CFC.sqrt P ∘L CFC.sqrt Q) ∘L CFC.sqrt Q := by
          rw [show CFC.sqrt Q ∘L CFC.sqrt P = CFC.sqrt P ∘L CFC.sqrt Q from hcomm_sqrt.symm.eq]
      _ = (CFC.sqrt P ∘L CFC.sqrt P) ∘L (CFC.sqrt Q ∘L CFC.sqrt Q) := by simp only [comp_assoc]
      _ = P ∘L Q := by rw [cfcSqrt_comp_cfcSqrt hP, cfcSqrt_comp_cfcSqrt hQ]
  exact ((eq_cfcSqrt_iff hPQ0).mpr ⟨hprod_nonneg, hprod_sq⟩).symm

/-- If `P` and `Q` are strictly positive and commute, then
`invSqrt (P ∘L Q) = invSqrt P ∘L invSqrt Q`. -/
theorem invSqrt_comp_eq_of_commute {P Q : H →L[𝕜] H} (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) :
    invSqrt (P ∘L Q) = invSqrt P ∘L invSqrt Q := by
  have hPQsp := isStrictlyPositive_comp hP hQ hPQ
  have hcomm_inv : Commute (invSqrt P) (invSqrt Q) :=
    commute_invSqrt_left (commute_invSqrt_right hPQ)
  have hcomm_QP : Commute Q (invSqrt P) := commute_invSqrt_right hPQ.symm
  have hprod_nonneg : 0 ≤ invSqrt P ∘L invSqrt Q :=
    _root_.Commute.mul_nonneg (invSqrt_nonneg P) (invSqrt_nonneg Q) hcomm_inv
  have hconj : (invSqrt P ∘L invSqrt Q) ∘L (P ∘L Q) ∘L (invSqrt P ∘L invSqrt Q) = 1 := by
    calc (invSqrt P ∘L invSqrt Q) ∘L (P ∘L Q) ∘L (invSqrt P ∘L invSqrt Q)
        = (invSqrt Q ∘L invSqrt P) ∘L (P ∘L (Q ∘L invSqrt P)) ∘L invSqrt Q := by
          nth_rw 1 [show invSqrt P ∘L invSqrt Q = invSqrt Q ∘L invSqrt P from hcomm_inv.eq]
          simp only [comp_assoc]
      _ = invSqrt Q ∘L ((invSqrt P ∘L P ∘L invSqrt P) ∘L Q) ∘L invSqrt Q := by
          rw [show Q ∘L invSqrt P = invSqrt P ∘L Q from hcomm_QP.eq]
          simp only [comp_assoc]
      _ = invSqrt Q ∘L Q ∘L invSqrt Q := by
          rw [invSqrt_comp_self_comp_invSqrt hP, one_def, id_comp]
      _ = 1 := invSqrt_comp_self_comp_invSqrt hQ
  exact ((eq_invSqrt_iff hPQsp).mpr ⟨hprod_nonneg, hconj⟩).symm

/-- If a self-adjoint operator `S : H →L[𝕜] H` is similar via an invertible operator `u` to an
operator whose real quadratic form lies in `[a, b]`, then `a • 1 ≤ S ∧ S ≤ b • 1`. -/
theorem smul_one_le_and_le_smul_one_of_similar {S : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    (u : (H →L[𝕜] H)ˣ) {a b : ℝ}
    (hbounds : ∀ f : H,
      a * ‖f‖ ^ 2 ≤ RCLike.re ⟪(((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ∘L S ∘L
        ((u : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) f, f⟫_𝕜 ∧
      RCLike.re ⟪(((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ∘L S ∘L
        ((u : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) f, f⟫_𝕜 ≤ b * ‖f‖ ^ 2) :
    a • (1 : H →L[𝕜] H) ≤ S ∧ S ≤ b • (1 : H →L[𝕜] H) := by
  let uCLM : H →L[𝕜] H := u
  let uInvCLM : H →L[𝕜] H := (u⁻¹ : (H →L[𝕜] H)ˣ)
  let T : H →L[𝕜] H := uInvCLM ∘L S ∘L uCLM
  have hu_inv : uCLM ∘L uInvCLM = 1 := u.mul_inv
  have hinv_u : uInvCLM ∘L uCLM = 1 := u.inv_mul
  let e : H ≃L[𝕜] H := ContinuousLinearEquiv.equivOfInverse' uInvCLM uCLM hinv_u hu_inv
  have he_conj : e.conjContinuousAlgEquiv.toAlgEquiv S = T := by
    ext x
    simp only [ContinuousAlgEquiv.coe_toAlgEquiv,
      ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.equivOfInverse'_apply, ContinuousLinearEquiv.symm_equivOfInverse',
      comp_apply, e, T, uCLM, uInvCLM]
  have hspec_eq : spectrum ℝ S = spectrum ℝ T := by
    rw [← he_conj]
    exact (AlgEquiv.spectrum_eq (e.conjContinuousAlgEquiv.toAlgEquiv.restrictScalars ℝ) S).symm
  have hspec_sub : spectrum ℝ T ⊆ Set.Icc a b := by
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hgap : 0 < a - t := sub_pos.mpr hlt
      have hunit : IsUnit (T - t • (1 : H →L[𝕜] H)) := by
        refine ContinuousLinearMap.isUnit_of_coercive _ hgap fun x ↦ ?_
        have hx := (hbounds x).1
        rw [sub_apply, inner_sub_left, map_sub, inner_re_symm (T x) x,
          real_smul_one_eq_ofReal, smul_apply, one_apply_eq_self, inner_smul_left,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, inner_re_symm]
        nlinarith
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_ofReal,
        ← real_smul_one_eq_ofReal t] at ht
      have hunit' : IsUnit (t • (1 : H →L[𝕜] H) - T) := by
        simpa only [neg_sub] using hunit.neg
      exact ht hunit'
    · by_contra hgt
      push Not at hgt
      have hgap : 0 < t - b := sub_pos.mpr hgt
      have hunit : IsUnit (t • (1 : H →L[𝕜] H) - T) := by
        refine ContinuousLinearMap.isUnit_of_coercive _ hgap fun x ↦ ?_
        have hx := (hbounds x).2
        rw [sub_apply, inner_sub_left, map_sub,
          real_smul_one_eq_ofReal, smul_apply, one_apply_eq_self, inner_smul_left,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
        nlinarith
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_ofReal,
        ← real_smul_one_eq_ofReal t] at ht
      exact ht hunit
  exact (smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc hS a b).mpr (hspec_eq ▸ hspec_sub)

end PositiveCalculus

/-! ### Definition 1.2: Controlled Continuous Vector Frames -/

section ControlledVectorFrames

variable (𝕜 : Type*) [RCLike 𝕜]
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [MeasurableSpace Ω]

/-- A vector family `F : Ω → H` is a **`P`-controlled continuous frame** with bounds `0 < A ≤ B`
over `(Ω, μ)` if `0 < A ≤ B` and, for every `f : H`, `w ↦ ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜` is
`μ`-integrable with real integral lying in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
def IsControlledContinuousFrameWithBounds (μ : Measure Ω) (P : H →L[𝕜] H) (F : Ω → H)
    (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun w ↦ ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜) μ ∧
      RCLike.im (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) = 0 ∧
      A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsControlledContinuousFrameWithBounds`. -/
theorem isControlledContinuousFrameWithBounds_def (μ : Measure Ω) (P : H →L[𝕜] H) (F : Ω → H)
    (A B : ℝ) :
    IsControlledContinuousFrameWithBounds 𝕜 μ P F A B =
      (0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

variable {𝕜}

/-- Characterization of `IsControlledContinuousFrameWithBounds`. -/
@[simp, grind =]
theorem isControlledContinuousFrameWithBounds_iff {μ : Measure Ω} {P : H →L[𝕜] H} {F : Ω → H}
    {A B : ℝ} :
    IsControlledContinuousFrameWithBounds 𝕜 μ P F A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪F w, f⟫_𝕜 * ⟪f, P (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

variable (𝕜) in
/-- A vector family `F : Ω → H` is a **`P`-controlled continuous frame** over `(Ω, μ)` if `P` is
invertible (`IsUnit P`) and `F` admits controlled continuous frame bounds `0 < A ≤ B`. -/
def IsControlledContinuousFrame (μ : Measure Ω) (P : H →L[𝕜] H) (F : Ω → H) : Prop :=
  IsUnit P ∧ ∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ P F A B

variable (𝕜) in
/-- Definitional equation for `IsControlledContinuousFrame`. -/
theorem isControlledContinuousFrame_def (μ : Measure Ω) (P : H →L[𝕜] H) (F : Ω → H) :
    IsControlledContinuousFrame 𝕜 μ P F =
      (IsUnit P ∧ ∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ P F A B) := rfl

/-- Characterization of `IsControlledContinuousFrame`. -/
@[simp, grind =]
theorem isControlledContinuousFrame_iff {μ : Measure Ω} {P : H →L[𝕜] H} {F : Ω → H} :
    IsControlledContinuousFrame 𝕜 μ P F ↔
      IsUnit P ∧ ∃ A B, IsControlledContinuousFrameWithBounds 𝕜 μ P F A B := Iff.rfl

variable (𝕜) in
/-- A vector family `F : Ω → H` is a **`(P, Q)`-controlled continuous vector frame** with bounds
`0 < A ≤ B` over `(Ω, μ)` if `0 < A ≤ B` and, for every `f : H`,
`w ↦ ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜` is `μ`-integrable with real integral in
`[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
def IsBiControlledContinuousFrameWithBounds (μ : Measure Ω) (P Q : H →L[𝕜] H) (F : Ω → H)
    (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun w ↦ ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜) μ ∧
      RCLike.im (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) = 0 ∧
      A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsBiControlledContinuousFrameWithBounds`. -/
theorem isBiControlledContinuousFrameWithBounds_def (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (F : Ω → H) (A B : ℝ) :
    IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B =
      (0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsBiControlledContinuousFrameWithBounds`. -/
@[simp, grind =]
theorem isBiControlledContinuousFrameWithBounds_iff {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {F : Ω → H} {A B : ℝ} :
    IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- `(1, P)`-bicontrolled continuous vector frames coincide with `P`-controlled continuous
frames. -/
theorem isBiControlledContinuousFrameWithBounds_one_left_iff {μ : Measure Ω} {P : H →L[𝕜] H}
    {F : Ω → H} {A B : ℝ} :
    IsBiControlledContinuousFrameWithBounds 𝕜 μ 1 P F A B ↔
      IsControlledContinuousFrameWithBounds 𝕜 μ P F A B := by
  simp only [isBiControlledContinuousFrameWithBounds_iff,
    isControlledContinuousFrameWithBounds_iff, one_apply_eq_self]

variable (𝕜) in
/-- A vector family `F : Ω → H` is a **`(P, Q)`-controlled continuous vector frame** over `(Ω, μ)`
if `P, Q` are invertible (`IsUnit P`, `IsUnit Q`) and `F` admits bounds `0 < A ≤ B`. -/
def IsBiControlledContinuousFrame (μ : Measure Ω) (P Q : H →L[𝕜] H) (F : Ω → H) : Prop :=
  IsUnit P ∧ IsUnit Q ∧ ∃ A B, IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B

variable (𝕜) in
/-- Definitional equation for `IsBiControlledContinuousFrame`. -/
theorem isBiControlledContinuousFrame_def (μ : Measure Ω) (P Q : H →L[𝕜] H) (F : Ω → H) :
    IsBiControlledContinuousFrame 𝕜 μ P Q F =
      (IsUnit P ∧ IsUnit Q ∧ ∃ A B, IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B) := rfl

/-- Characterization of `IsBiControlledContinuousFrame`. -/
@[simp, grind =]
theorem isBiControlledContinuousFrame_iff {μ : Measure Ω} {P Q : H →L[𝕜] H} {F : Ω → H} :
    IsBiControlledContinuousFrame 𝕜 μ P Q F ↔
      IsUnit P ∧ IsUnit Q ∧ ∃ A B, IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B := Iff.rfl

/-- `(1, P)`-bicontrolled continuous frames coincide with `P`-controlled continuous frames. -/
theorem isBiControlledContinuousFrame_one_left_iff {μ : Measure Ω} {P : H →L[𝕜] H}
    {F : Ω → H} :
    IsBiControlledContinuousFrame 𝕜 μ 1 P F ↔ IsControlledContinuousFrame 𝕜 μ P F := by
  simp only [isBiControlledContinuousFrame_iff, isControlledContinuousFrame_iff,
    isBiControlledContinuousFrameWithBounds_one_left_iff, isUnit_one, true_and]

end ControlledVectorFrames

/-! ### Definition 1.3: Uniqueness of the Continuous $g$-Frame Operator -/

section FrameOperatorUniqueness

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)] {e : ℕ → ∀ w : Ω, K w}

/-- For a weakly measurable continuous $g$-frame `Λ`, there exists a unique bounded linear operator
`S : H →L[𝕜] H` satisfying `⟪S f, g⟫_𝕜 = ∫ w, ⟪Λ w f, Λ w g⟫_𝕜 ∂μ` for all `f, g : H`, namely
`InnerProductSpace.contGFrameCLM he μ Λ` (which is positive and invertible). -/
theorem existsUnique_contGFrameCLM (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure Ω} {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hmeas : InnerProductSpace.IsMeasurableGFamily e μ Λ)
    (hframe : InnerProductSpace.IsContinuousGFrame μ Λ) :
    (∃! S : H →L[𝕜] H, ∀ f g : H, ⟪S f, g⟫_𝕜 = ∫ w, ⟪Λ w f, Λ w g⟫_𝕜 ∂μ) ∧
      (InnerProductSpace.contGFrameCLM he μ Λ).IsPositive ∧
      IsUnit (InnerProductSpace.contGFrameCLM he μ Λ) := by
  have hbess := hframe.isContinuousGBessel
  refine ⟨⟨InnerProductSpace.contGFrameCLM he μ Λ, fun f g ↦ ?_, fun S hS ↦ ?_⟩,
    InnerProductSpace.isPositive_contGFrameCLM he μ Λ,
    (InnerProductSpace.isContinuousGFrame_iff_isUnit_contGFrameCLM he hmeas).mp hframe⟩
  · rw [InnerProductSpace.inner_contGFrameCLM_left,
      InnerProductSpace.inner_contGAnalysisCLM_apply he hmeas hbess hmeas hbess]
  · refine ContinuousLinearMap.ext fun f ↦ ext_inner_right 𝕜 fun g ↦ ?_
    rw [hS f g, InnerProductSpace.inner_contGFrameCLM_left,
      InnerProductSpace.inner_contGAnalysisCLM_apply he hmeas hbess hmeas hbess]

end FrameOperatorUniqueness

/-! ### Definition 1.4: $(P, Q)$-Controlled Continuous $g$-Bessel Families and $g$-Frames -/

section ControlledGFrames

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)]

/-- An operator family `Λ : ∀ w : Ω, H →L[𝕜] K w` is a **`(P, Q)`-controlled continuous
`B`-$g$-Bessel family** over `(Ω, μ)` if `Λ` is a continuous $g$-Bessel family, `0 ≤ B`, and for
every `f : H`, `w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜` is `μ`-integrable with real integral at most
`B * ‖f‖ ^ 2`. -/
def IsControlledContinuousGBesselWithBound (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) (B : ℝ) : Prop :=
  InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 ≤ B ∧ ∀ f : H,
    Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
      RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
      RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsControlledContinuousGBesselWithBound`. -/
theorem isControlledContinuousGBesselWithBound_def (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) (B : ℝ) :
    IsControlledContinuousGBesselWithBound μ P Q Λ B =
      (InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
          RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsControlledContinuousGBesselWithBound`. -/
@[simp, grind =]
theorem isControlledContinuousGBesselWithBound_iff {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} :
    IsControlledContinuousGBesselWithBound μ P Q Λ B ↔
      InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
          RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Underlying continuous $g$-Bessel property of a `(P, Q)`-controlled continuous
`B`-$g$-Bessel family. -/
theorem IsControlledContinuousGBesselWithBound.isContinuousGBessel {μ : Measure Ω}
    {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B) :
    InnerProductSpace.IsContinuousGBessel μ Λ := hΛ.1

/-- Nonnegativity of the bound `B` for a `(P, Q)`-controlled continuous `B`-$g$-Bessel family. -/
theorem IsControlledContinuousGBesselWithBound.nonneg {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B) :
    0 ≤ B := hΛ.2.1

/-- Integrability of `w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜` for a `(P, Q)`-controlled continuous
`B`-$g$-Bessel family. -/
theorem IsControlledContinuousGBesselWithBound.integrable {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B)
    (f : H) : Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ := (hΛ.2.2 f).1

/-- Zero imaginary part of `∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ` for a `(P, Q)`-controlled
continuous `B`-$g$-Bessel family. -/
theorem IsControlledContinuousGBesselWithBound.im_eq_zero {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B)
    (f : H) : RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 := (hΛ.2.2 f).2.1

/-- Upper bound `RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2`. -/
theorem IsControlledContinuousGBesselWithBound.integral_le {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B)
    (f : H) : RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := (hΛ.2.2 f).2.2

/-- Monotonicity of the controlled Bessel bound `B ≤ B'`. -/
theorem IsControlledContinuousGBesselWithBound.mono {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {B B' : ℝ}
    (hΛ : IsControlledContinuousGBesselWithBound μ P Q Λ B) (hBB' : B ≤ B') :
    IsControlledContinuousGBesselWithBound μ P Q Λ B' :=
  ⟨hΛ.isContinuousGBessel, hΛ.nonneg.trans hBB', fun f ↦
    ⟨hΛ.integrable f, hΛ.im_eq_zero f,
      (hΛ.integral_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- When `P` is invertible (`IsUnit P`), if `w ↦ ‖Λ w (P f)‖ ^ 2` is `μ`-integrable with integral
at most `B * ‖f‖ ^ 2` (`0 ≤ B`), then `Λ` is automatically a `(P, P)`-controlled continuous
`B`-$g$-Bessel family (and hence a continuous $g$-Bessel family). -/
theorem isControlledContinuousGBesselWithBound_sq_of_bound {μ : Measure Ω} {P : H →L[𝕜] H}
    (hP : IsUnit P) {Λ : ∀ w : Ω, H →L[𝕜] K w} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ f : H, Integrable (fun w ↦ ‖Λ w (P f)‖ ^ 2) μ ∧
      (∫ w, ‖Λ w (P f)‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2) :
    IsControlledContinuousGBesselWithBound μ P P Λ B := by
  have hbess_comp : InnerProductSpace.IsContinuousGBesselWithBound μ (fun w ↦ (Λ w).comp P) B :=
    ⟨hB0, hB⟩
  obtain ⟨u, rfl⟩ := hP
  let Pinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hbess_Λ : InnerProductSpace.IsContinuousGBessel μ Λ := by
    have heq : Λ = fun w ↦ ((Λ w).comp (u : H →L[𝕜] H)).comp Pinv := by
      ext w f
      have hid : (u : H →L[𝕜] H) (Pinv f) = f := DFunLike.congr_fun u.mul_inv f
      simp [hid]
    rw [heq]
    exact (hbess_comp.comp_right Pinv).isContinuousGBessel
  refine ⟨hbess_Λ, hB0, fun f ↦ ?_⟩
  have heq_int : (fun w ↦ ⟪Λ w ((u : H →L[𝕜] H) f), Λ w ((u : H →L[𝕜] H) f)⟫_𝕜) =
      fun w ↦ ((‖Λ w ((u : H →L[𝕜] H) f)‖ ^ 2 : ℝ) : 𝕜) := by
    ext w
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [heq_int]
  have hint_real : Integrable (fun w ↦ ‖Λ w ((u : H →L[𝕜] H) f)‖ ^ 2) μ := (hB f).1
  have hcomm := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm hint_real
  change ∫ w, ((‖Λ w ((u : H →L[𝕜] H) f)‖ ^ 2 : ℝ) : 𝕜) ∂μ =
    ((∫ w, ‖Λ w ((u : H →L[𝕜] H) f)‖ ^ 2 ∂μ : ℝ) : 𝕜) at hcomm
  refine ⟨(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integrable_comp hint_real, ?_, ?_⟩
  · rw [hcomm, RCLike.ofReal_im]
  · rw [hcomm, RCLike.ofReal_re]
    exact (hB f).2

/-- An operator family `Λ : ∀ w : Ω, H →L[𝕜] K w` is a **`(P, Q)`-controlled continuous
$g$-Bessel family** over `(Ω, μ)` if it admits some bound `B ≥ 0`. -/
def IsControlledContinuousGBessel (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) : Prop :=
  ∃ B, IsControlledContinuousGBesselWithBound μ P Q Λ B

/-- Definitional equation for `IsControlledContinuousGBessel`. -/
theorem isControlledContinuousGBessel_def (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    IsControlledContinuousGBessel μ P Q Λ =
      ∃ B, IsControlledContinuousGBesselWithBound μ P Q Λ B := rfl

/-- Characterization of `IsControlledContinuousGBessel`. -/
@[simp, grind =]
theorem isControlledContinuousGBessel_iff {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} :
    IsControlledContinuousGBessel μ P Q Λ ↔
      ∃ B, IsControlledContinuousGBesselWithBound μ P Q Λ B := Iff.rfl

/-- Every `(P, Q)`-controlled continuous $g$-Bessel family is a continuous $g$-Bessel family. -/
theorem IsControlledContinuousGBessel.isContinuousGBessel {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} (hΛ : IsControlledContinuousGBessel μ P Q Λ) :
    InnerProductSpace.IsContinuousGBessel μ Λ :=
  let ⟨_, hB⟩ := hΛ; hB.isContinuousGBessel

/-- An operator family `Λ : ∀ w : Ω, H →L[𝕜] K w` is a **`(P, Q)`-controlled continuous
`(A, B)`-$g$-frame** over `(Ω, μ)` if `Λ` is a continuous $g$-Bessel family, `0 < A ≤ B`, and
for every `f : H`, `w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜` is `μ`-integrable with real integral in
`[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]`. -/
def IsControlledContinuousGFrameWithBounds (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) (A B : ℝ) : Prop :=
  InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
      RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
      A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ∧
      RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsControlledContinuousGFrameWithBounds`. -/
theorem isControlledContinuousGFrameWithBounds_def (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) (A B : ℝ) :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B =
      (InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2) := rfl

/-- Characterization of `IsControlledContinuousGFrameWithBounds`. -/
@[simp, grind =]
theorem isControlledContinuousGFrameWithBounds_iff {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      InnerProductSpace.IsContinuousGBessel μ Λ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
        Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ ∧
          RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 ∧
          A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ∧
          RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := Iff.rfl

/-- Underlying continuous $g$-Bessel property of a `(P, Q)`-controlled continuous
`(A, B)`-$g$-frame. -/
theorem IsControlledContinuousGFrameWithBounds.isContinuousGBessel {μ : Measure Ω}
    {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) :
    InnerProductSpace.IsContinuousGBessel μ Λ := hΛ.1

/-- Positivity of the lower bound `A` for a `(P, Q)`-controlled continuous `(A, B)`-$g$-frame. -/
theorem IsControlledContinuousGFrameWithBounds.lower_pos {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) : 0 < A := hΛ.2.1

/-- Ordering `A ≤ B` of controlled continuous $g$-frame bounds. -/
theorem IsControlledContinuousGFrameWithBounds.le {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) : A ≤ B := hΛ.2.2.1

/-- Positivity of the upper bound `B` for a `(P, Q)`-controlled continuous `(A, B)`-$g$-frame. -/
theorem IsControlledContinuousGFrameWithBounds.upper_pos {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) : 0 < B :=
  hΛ.lower_pos.trans_le hΛ.le

/-- Integrability of `w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜` for a `(P, Q)`-controlled continuous
`(A, B)`-$g$-frame. -/
theorem IsControlledContinuousGFrameWithBounds.integrable {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) (f : H) :
    Integrable (fun w ↦ ⟪Λ w (Q f), Λ w (P f)⟫_𝕜) μ := (hΛ.2.2.2 f).1

/-- Zero imaginary part of `∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ` for a `(P, Q)`-controlled
continuous `(A, B)`-$g$-frame. -/
theorem IsControlledContinuousGFrameWithBounds.im_eq_zero {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) (f : H) :
    RCLike.im (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = 0 := (hΛ.2.2.2 f).2.1

/-- Lower inequality `A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ)`. -/
theorem IsControlledContinuousGFrameWithBounds.lower_le {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) := (hΛ.2.2.2 f).2.2.1

/-- Upper inequality `RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2`. -/
theorem IsControlledContinuousGFrameWithBounds.le_upper {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) (f : H) :
    RCLike.re (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) ≤ B * ‖f‖ ^ 2 := (hΛ.2.2.2 f).2.2.2

/-- Every `(P, Q)`-controlled continuous `(A, B)`-$g$-frame is a `(P, Q)`-controlled continuous
`B`-$g$-Bessel family. -/
theorem IsControlledContinuousGFrameWithBounds.isControlledContinuousGBesselWithBound
    {μ : Measure Ω} {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) :
    IsControlledContinuousGBesselWithBound μ P Q Λ B :=
  ⟨hΛ.isContinuousGBessel, hΛ.upper_pos.le, fun f ↦
    ⟨hΛ.integrable f, hΛ.im_eq_zero f, hΛ.le_upper f⟩⟩

/-- Widening controlled continuous $g$-frame bounds to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsControlledContinuousGFrameWithBounds.mono {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B A' B' : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A' B' :=
  ⟨hΛ.isContinuousGBessel, hA', hAA'.trans (hΛ.le.trans hBB'), fun f ↦
    ⟨hΛ.integrable f, hΛ.im_eq_zero f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (hΛ.lower_le f),
      (hΛ.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- `(1, 1)`-controlled continuous `(A, B)`-$g$-frames coincide with ordinary continuous
`(A, B)`-$g$-frames. -/
theorem isControlledContinuousGFrameWithBounds_one_iff {μ : Measure Ω}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ 1 1 Λ A B ↔
      InnerProductSpace.IsContinuousGFrameWithBounds μ Λ A B := by
  constructor
  · intro h
    refine ⟨h.lower_pos, h.le, fun f ↦ ?_⟩
    have hint_real : Integrable (fun w ↦ ‖Λ w f‖ ^ 2) μ := by
      have hint := h.integrable f
      have heq : (fun w ↦ ‖Λ w f‖ ^ 2) =
          fun w ↦ RCLike.re ⟪Λ w ((1 : H →L[𝕜] H) f), Λ w ((1 : H →L[𝕜] H) f)⟫_𝕜 := by
        ext w
        simp
      rw [heq]
      exact (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integrable_comp hint
    have hcomm := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm hint_real
    have heq_inner : (fun w ↦ ⟪Λ w ((1 : H →L[𝕜] H) f), Λ w ((1 : H →L[𝕜] H) f)⟫_𝕜) =
        fun w ↦ ((‖Λ w f‖ ^ 2 : ℝ) : 𝕜) := by
      ext w
      simp [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    have hlo := h.lower_le f
    have hhi := h.le_upper f
    change ∫ w, ((‖Λ w f‖ ^ 2 : ℝ) : 𝕜) ∂μ = ((∫ w, ‖Λ w f‖ ^ 2 ∂μ : ℝ) : 𝕜) at hcomm
    rw [heq_inner, hcomm, RCLike.ofReal_re] at hlo hhi
    exact ⟨hint_real, hlo, hhi⟩
  · intro h
    refine ⟨h.isContinuousGFrame.isContinuousGBessel, h.lower_pos, h.le, fun f ↦ ?_⟩
    have heq : (fun w ↦ ⟪Λ w ((1 : H →L[𝕜] H) f), Λ w ((1 : H →L[𝕜] H) f)⟫_𝕜) =
        fun w ↦ ((‖Λ w f‖ ^ 2 : ℝ) : 𝕜) := by
      ext w
      simp [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    rw [heq]
    have hcomm := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm (h.integrable f)
    change ∫ w, ((‖Λ w f‖ ^ 2 : ℝ) : 𝕜) ∂μ = ((∫ w, ‖Λ w f‖ ^ 2 ∂μ : ℝ) : 𝕜) at hcomm
    refine ⟨(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integrable_comp (h.integrable f), ?_, ?_, ?_⟩
    · rw [hcomm, RCLike.ofReal_im]
    · rw [hcomm, RCLike.ofReal_re]; exact h.lower_le f
    · rw [hcomm, RCLike.ofReal_re]; exact h.le_upper f

/-- An operator family `Λ : ∀ w : Ω, H →L[𝕜] K w` is a **`(P, Q)`-controlled continuous
$g$-frame** over `(Ω, μ)` if it admits controlled continuous $g$-frame bounds `0 < A ≤ B`. -/
def IsControlledContinuousGFrame (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) : Prop :=
  ∃ A B, IsControlledContinuousGFrameWithBounds μ P Q Λ A B

/-- Definitional equation for `IsControlledContinuousGFrame`. -/
theorem isControlledContinuousGFrame_def (μ : Measure Ω) (P Q : H →L[𝕜] H)
    (Λ : ∀ w : Ω, H →L[𝕜] K w) :
    IsControlledContinuousGFrame μ P Q Λ =
      ∃ A B, IsControlledContinuousGFrameWithBounds μ P Q Λ A B := rfl

/-- Characterization of `IsControlledContinuousGFrame`. -/
@[simp, grind =]
theorem isControlledContinuousGFrame_iff {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} :
    IsControlledContinuousGFrame μ P Q Λ ↔
      ∃ A B, IsControlledContinuousGFrameWithBounds μ P Q Λ A B := Iff.rfl

/-- Every `(P, Q)`-controlled continuous $g$-frame is a continuous $g$-Bessel family. -/
theorem IsControlledContinuousGFrame.isContinuousGBessel {μ : Measure Ω} {P Q : H →L[𝕜] H}
    {Λ : ∀ w : Ω, H →L[𝕜] K w} (hΛ : IsControlledContinuousGFrame μ P Q Λ) :
    InnerProductSpace.IsContinuousGBessel μ Λ :=
  let ⟨_, _, hAB⟩ := hΛ; hAB.isContinuousGBessel

/-- Every `(P, Q)`-controlled continuous $g$-frame is a `(P, Q)`-controlled continuous
$g$-Bessel family. -/
theorem IsControlledContinuousGFrame.isControlledContinuousGBessel {μ : Measure Ω}
    {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}
    (hΛ : IsControlledContinuousGFrame μ P Q Λ) :
    IsControlledContinuousGBessel μ P Q Λ :=
  let ⟨_, B, hAB⟩ := hΛ; ⟨B, hAB.isControlledContinuousGBesselWithBound⟩

/-- `(1, 1)`-controlled continuous $g$-frames coincide with ordinary continuous $g$-frames. -/
theorem isControlledContinuousGFrame_one_iff {μ : Measure Ω} {Λ : ∀ w : Ω, H →L[𝕜] K w} :
    IsControlledContinuousGFrame μ 1 1 Λ ↔ InnerProductSpace.IsContinuousGFrame μ Λ := by
  simp only [isControlledContinuousGFrame_iff, InnerProductSpace.isContinuousGFrame_iff,
    isControlledContinuousGFrameWithBounds_one_iff]

/-- Scalar $g$-family bridge: for self-adjoint `P, Q` on a Hilbert space `H`, `scalarGFamily 𝕜 F`
is a `(P, Q)`-controlled continuous `(A, B)`-$g$-frame if and only if `F` is a continuous Bessel
family and a `(P, Q)`-controlled continuous `(A, B)`-vector frame. -/
theorem isControlledContinuousGFrameWithBounds_scalarGFamily_iff [CompleteSpace H]
    {μ : Measure Ω} {P Q : H →L[𝕜] H} (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    {F : Ω → H} {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q (InnerProductSpace.scalarGFamily 𝕜 F) A B ↔
      InnerProductSpace.IsContinuousBessel 𝕜 μ F ∧
        IsBiControlledContinuousFrameWithBounds 𝕜 μ P Q F A B := by
  have heq : ∀ f : H,
      (fun w ↦ ⟪InnerProductSpace.scalarGFamily 𝕜 F w (Q f),
        InnerProductSpace.scalarGFamily 𝕜 F w (P f)⟫_𝕜) =
      fun w ↦ ⟪P (F w), f⟫_𝕜 * ⟪f, Q (F w)⟫_𝕜 := by
    intro f
    ext w
    have hQfw : ⟪Q f, F w⟫_𝕜 = ⟪f, Q (F w)⟫_𝕜 := hQ.isSymmetric f (F w)
    have hPfw : ⟪F w, P f⟫_𝕜 = ⟪P (F w), f⟫_𝕜 := (hP.isSymmetric (F w) f).symm
    rw [InnerProductSpace.scalarGFamily_apply, InnerProductSpace.scalarGFamily_apply,
      RCLike.inner_apply, inner_conj_symm, hQfw, hPfw, mul_comm]
  have hbess_iff :
      InnerProductSpace.IsContinuousGBessel μ (InnerProductSpace.scalarGFamily 𝕜 F) ↔
        InnerProductSpace.IsContinuousBessel 𝕜 μ F := by
    simp only [InnerProductSpace.isContinuousGBessel_iff, InnerProductSpace.isContinuousBessel_iff,
      InnerProductSpace.isContinuousGBesselWithBound_scalarGFamily_iff]
  simp only [isControlledContinuousGFrameWithBounds_iff,
    isBiControlledContinuousFrameWithBounds_iff, hbess_iff, heq]

end ControlledGFrames

end Papers.arxiv_2210_13211
