module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.ReducingHardyModel

/-!
# Scalar Basic-Tuple Rigidity and Single-Generator Frame-Set Characterization

Formalizes the scalar unilateral basic-tuple rigidity theorem (`\label{similar_basic_tuples}`,
`main.tex:706–713`, proof `828–864`) and the single-generator unilateral frame-set
characterization (`\label{characterization_vectors}`, `main.tex:687–692`, proof `892–940`) from
Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits of two operators that commute*
(`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.eq_of_equiv_intertwining_scalarUnilateralBasic`: rigidity of
  intertwined scalar unilateral basic tuples on $L^2(\mathbb{T}, H^2)$.
* `Papers.arxiv_2206_11660.unilateralFrameSet`: the set $\mathcal{V}$ of single generators of
  unilateral frame-tuples for $(T, L)$.
* `Papers.arxiv_2206_11660.mem_unilateralFrameSet_iff_areSimilar`,
  `Papers.arxiv_2206_11660.mem_unilateralFrameSet_iff_exists_commutingEquiv`,
  `Papers.arxiv_2206_11660.unilateralFrameSet_eq_commutingEquiv_orbit`: single-generator
  unilateral frame-set characterization.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{similar_basic_tuples}` (`main.tex:706–713`, proof `828–864`):
    `Papers.arxiv_2206_11660.eq_of_equiv_intertwining_scalarUnilateralBasic`.
  * `\label{characterization_vectors}` (`main.tex:687–692`, proof `892–940`):
    `Papers.arxiv_2206_11660.unilateralFrameSet`,
    `Papers.arxiv_2206_11660.mem_unilateralFrameSet_iff_areSimilar`,
    `Papers.arxiv_2206_11660.mem_unilateralFrameSet_iff_exists_commutingEquiv`,
    `Papers.arxiv_2206_11660.unilateralFrameSet_eq_commutingEquiv_orbit`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open RangeFunction HardyModel
open scoped ComplexConjugate ENNReal InnerProductSpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma commute_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E →L[ℂ] E} (h : Commute A B) (x : E) : A (B x) = B (A x) :=
  congrArg (· x) h.eq

/-! ### 1. Rigidity of Intertwined Scalar Basic Tuples -/

section BasicTupleRigidity

private def extendByZero {N₁ N₂ : ClosedSubmodule ℂ L2Hardy} (Ψ : N₁ →L[ℂ] N₂) :
    L2Hardy →L[ℂ] L2Hardy :=
  N₂.toSubmodule.subtypeL ∘L Ψ ∘L N₁.toSubmodule.orthogonalProjectionOnto

private lemma eq_coe_intertwine_apply {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    {A₁ : N₁ →L[ℂ] N₁} {A₂ : N₂ →L[ℂ] N₂} {Ψ : N₁ →L[ℂ] N₂}
    (h : Ψ ∘L A₁ = A₂ ∘L Ψ) (x : N₁) : (Ψ (A₁ x) : L2Hardy) = (A₂ (Ψ x) : L2Hardy) :=
  congrArg Subtype.val (ContinuousLinearMap.ext_iff.mp h x)

private lemma commute_extendByZero_bilateralShift {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hN₁ : IsUnilateralBasicSubspaceScalar N₁) (hN₂ : IsUnilateralBasicSubspaceScalar N₂)
    (Ψ : N₁ →L[ℂ] N₂)
    (hU : Ψ ∘L scalarUnilateralBasicShift N₁ hN₁ = scalarUnilateralBasicShift N₂ hN₂ ∘L Ψ) :
    Commute (extendByZero Ψ) (bilateralShift (K := HardySpace)) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hP : N₁.toSubmodule.orthogonalProjectionOnto (bilateralShift f) =
      scalarUnilateralBasicShift N₁ hN₁ (N₁.toSubmodule.orthogonalProjectionOnto f) :=
    Subtype.ext ((commute_apply ((Submodule.isReducing_coe_iff_commute_starProjection).mp
      hN₁.isReducing) f).trans (coe_scalarUnilateralBasicShift_apply N₁ hN₁ _).symm)
  exact (congrArg (· f) (ContinuousLinearMap.mul_def (extendByZero Ψ)
    (bilateralShift (K := HardySpace)))).trans (((congrArg (fun x : N₁ ↦ (Ψ x : L2Hardy))
      hP).trans (eq_coe_intertwine_apply hU _)).trans ((coe_scalarUnilateralBasicShift_apply
        N₂ hN₂ _).trans (congrArg (· f) (ContinuousLinearMap.mul_def
          (bilateralShift (K := HardySpace)) (extendByZero Ψ))).symm))

private abbrev compressedShiftSymbol (J : UnitAddCircle → ClosedSubmodule ℂ HardySpace)
    (t : UnitAddCircle) : HardySpace →L[ℂ] HardySpace :=
  (J t).toSubmodule.starProjection ∘L hardyShift

private lemma isOperatorValuedSymbol_compressedShiftSymbol
    {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace} (hJ : IsMeasurableRangeFunction J) :
    IsOperatorValuedSymbol (compressedShiftSymbol J) := by
  have _ := separableSpace_scalarHardySpace
  exact (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ).comp
    (isOperatorValuedSymbol_const hardyShift)

private lemma scalarUnilateralBasicCompression_eq_opValuedMul
    (N : ClosedSubmodule ℂ L2Hardy) {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hNJ : N.toSubmodule = rangeFunctionSubmodule J)
    (f : N) :
    (scalarUnilateralBasicCompression N f : L2Hardy) =
      opValuedMul (compressedShiftSymbol J) (f : L2Hardy) := by
  have _ := separableSpace_scalarHardySpace
  have hP := IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ
  rw [coe_scalarUnilateralBasicCompression_apply,
    opValuedMul_comp hP (isOperatorValuedSymbol_const hardyShift),
    ContinuousLinearMap.comp_apply, ← scalarPointwiseShift_eq_opValuedMul]
  exact Lp.ext <| (starProjection_reducingBilateralShift_ae hJ hNJ _).mp
    ((opValuedMul_ae hP _).mono fun _ h2 h1 ↦ h1.trans h2.symm)

private lemma ae_hardyBackwardShift_mem_of_scalarBasic
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N)
    {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hNJ : N.toSubmodule = rangeFunctionSubmodule J) :
    ∀ᵐ t ∂μT, ∀ x ∈ J t, hardyBackwardShift x ∈ J t :=
  ae_op_mem_of_opValuedMul_const_invariant hardyBackwardShift hJ hNJ fun g hg ↦ by
    rw [← adjoint_scalarPointwiseShift_eq_opValuedMul]
    exact hN.adjoint_scalarPointwiseShift_mem hg

private lemma exists_symbol_intertwining_scalarBasic
    {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hN₁ : IsUnilateralBasicSubspaceScalar N₁) (hN₂ : IsUnilateralBasicSubspaceScalar N₂)
    (Ψ : N₁ ≃L[ℂ] N₂)
    (hU : Ψ.toContinuousLinearMap ∘L scalarUnilateralBasicShift N₁ hN₁ =
      scalarUnilateralBasicShift N₂ hN₂ ∘L Ψ.toContinuousLinearMap) :
    ∃ F : UnitAddCircle → (HardySpace →L[ℂ] HardySpace), IsOperatorValuedSymbol F ∧
      ∀ f : N₁, (Ψ f : L2Hardy) = opValuedMul F f := by
  have _ := separableSpace_scalarHardySpace
  obtain ⟨F, hF, hWF⟩ := (commute_bilateralShift_iff_exists_opValuedMul
    (extendByZero Ψ.toContinuousLinearMap)).mp
    (commute_extendByZero_bilateralShift hN₁ hN₂ Ψ.toContinuousLinearMap hU)
  refine ⟨F, hF, fun f ↦ ?_⟩
  have h0 := congrArg (· (f : L2Hardy)) hWF
  have hproj : N₁.toSubmodule.orthogonalProjectionOnto (f : L2Hardy) = f :=
    Subtype.ext (N₁.toSubmodule.starProjection_eq_self_iff.mpr f.2)
  change (Ψ (N₁.toSubmodule.orthogonalProjectionOnto (f : L2Hardy)) : L2Hardy) =
    opValuedMul F f at h0
  rwa [hproj] at h0

private lemma ae_rangeFunction_eq_of_intertwining
    {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hN₁ : IsUnilateralBasicSubspaceScalar N₁) (hN₂ : IsUnilateralBasicSubspaceScalar N₂)
    {J₁ J₂ : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ₁ : IsMeasurableRangeFunction J₁) (hN₁_eq : N₁.toSubmodule = rangeFunctionSubmodule J₁)
    (hJ₂ : IsMeasurableRangeFunction J₂) (hN₂_eq : N₂.toSubmodule = rangeFunctionSubmodule J₂)
    (Ψ : N₁ ≃L[ℂ] N₂)
    (hA : Ψ.toContinuousLinearMap ∘L scalarUnilateralBasicCompression N₁ =
      scalarUnilateralBasicCompression N₂ ∘L Ψ.toContinuousLinearMap)
    {F : UnitAddCircle → (HardySpace →L[ℂ] HardySpace)} (hF : IsOperatorValuedSymbol F)
    (hΨ_op : ∀ f : N₁, (Ψ f : L2Hardy) = opValuedMul F f) :
    ∀ᵐ t ∂μT, J₁ t = J₂ t := by
  have _ := separableSpace_scalarHardySpace
  have h_inv₁ := ae_hardyBackwardShift_mem_of_scalarBasic hN₁ hJ₁ hN₁_eq
  have h_inv₂ := ae_hardyBackwardShift_mem_of_scalarBasic hN₂ hJ₂ hN₂_eq
  have hG₁ := isOperatorValuedSymbol_compressedShiftSymbol hJ₁
  have hG₂ := isOperatorValuedSymbol_compressedShiftSymbol hJ₂
  let FG₁ : UnitAddCircle → (HardySpace →L[ℂ] HardySpace) :=
    fun t ↦ F t ∘L compressedShiftSymbol J₁ t
  let GF₂ : UnitAddCircle → (HardySpace →L[ℂ] HardySpace) :=
    fun t ↦ compressedShiftSymbol J₂ t ∘L F t
  have hFG₁ : IsOperatorValuedSymbol FG₁ := hF.comp hG₁
  have hGF₂ : IsOperatorValuedSymbol GF₂ := hG₂.comp hF
  have hH_zero : ∀ f ∈ N₁, opValuedMul (FG₁ - GF₂) f = 0 := fun f hf ↦ by
    let f₀ : N₁ := ⟨f, hf⟩
    have h1 : opValuedMul FG₁ f = (Ψ (scalarUnilateralBasicCompression N₁ f₀) : L2Hardy) :=
      (congrArg (· f) (opValuedMul_comp hF hG₁)).trans
        ((congrArg (opValuedMul F)
          (scalarUnilateralBasicCompression_eq_opValuedMul N₁ hJ₁ hN₁_eq f₀).symm).trans
          (hΨ_op _).symm)
    have h2 : opValuedMul GF₂ f = (scalarUnilateralBasicCompression N₂ (Ψ f₀) : L2Hardy) :=
      (congrArg (· f) (opValuedMul_comp hG₂ hF)).trans
        ((congrArg (opValuedMul (compressedShiftSymbol J₂)) (hΨ_op f₀).symm).trans
          (scalarUnilateralBasicCompression_eq_opValuedMul N₂ hJ₂ hN₂_eq (Ψ f₀)).symm)
    exact (congrArg (· f) (opValuedMul_sub hFG₁ hGF₂)).trans
      ((congrArg₂ (· - ·) h1 h2).trans (sub_eq_zero.mpr (eq_coe_intertwine_apply hA f₀)))
  filter_upwards [h_inv₁, h_inv₂, opValuedMul_ae_exists_equiv hJ₁ hN₁_eq hJ₂ hN₂_eq hF Ψ hΨ_op,
    opValuedMul_ae_eq_zero_of_eqOn_zero hJ₁ hN₁_eq (hFG₁.sub hGF₂) hH_zero] with
    t ht1 ht2 ⟨e, he⟩ ht_comm
  refine HardyModel.eq_of_equiv_intertwining_compressedShift ht1 ht2 e
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hcomm := sub_eq_zero.mp (ht_comm x.1 x.2)
  change F t (compressedShiftSymbol J₁ t x.1) = compressedShiftSymbol J₂ t (F t x.1) at hcomm
  rw [he _, coe_compressedShift_apply (J₁ t) x]
  change F t (compressedShiftSymbol J₁ t x.1) = (compressedShift (J₂ t) (e x) : HardySpace)
  rw [hcomm, ContinuousLinearMap.comp_apply, coe_compressedShift_apply (J₂ t) (e x), ← he x]

/-- **Rigidity of scalar unilateral basic tuples**: if two
$U$-reducing, $\widehat{S}^*$-invariant subspaces $\mathcal{N}_1, \mathcal{N}_2$ admit
$\Psi : \mathcal{N}_1 \simeq_L \mathcal{N}_2$ intertwining
$P_{\mathcal{N}_i}\widehat{S}|_{\mathcal{N}_i}$ and $U|_{\mathcal{N}_i}$, then
$\mathcal{N}_1 = \mathcal{N}_2$ and
$P_{\mathcal{N}_1}\widehat{S}|_{\mathcal{N}_1} =
P_{\mathcal{N}_2}\widehat{S}|_{\mathcal{N}_2}$. -/
theorem eq_of_equiv_intertwining_scalarUnilateralBasic
    {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hN₁ : IsUnilateralBasicSubspaceScalar N₁) (hN₂ : IsUnilateralBasicSubspaceScalar N₂)
    (hSim : ∃ Ψ : N₁ ≃L[ℂ] N₂,
      Ψ.toContinuousLinearMap ∘L scalarUnilateralBasicCompression N₁ =
        scalarUnilateralBasicCompression N₂ ∘L Ψ.toContinuousLinearMap ∧
      Ψ.toContinuousLinearMap ∘L scalarUnilateralBasicShift N₁ hN₁ =
        scalarUnilateralBasicShift N₂ hN₂ ∘L Ψ.toContinuousLinearMap) :
    N₁ = N₂ ∧
      HEq (scalarUnilateralBasicCompression N₁) (scalarUnilateralBasicCompression N₂) := by
  have _ := separableSpace_scalarHardySpace
  obtain ⟨Ψ, hA, hU⟩ := hSim
  obtain ⟨J₁, hJ₁, hN₁_eq⟩ :=
    (reducingBilateralShift_iff_exists_rangeFunction N₁).mp hN₁.isReducing
  obtain ⟨J₂, hJ₂, hN₂_eq⟩ :=
    (reducingBilateralShift_iff_exists_rangeFunction N₂).mp hN₂.isReducing
  obtain ⟨F, hF, hΨ_op⟩ := exists_symbol_intertwining_scalarBasic hN₁ hN₂ Ψ hU
  have hJ_ae :=
    ae_rangeFunction_eq_of_intertwining hN₁ hN₂ hJ₁ hN₁_eq hJ₂ hN₂_eq Ψ hA hF hΨ_op
  have hEq : N₁ = N₂ := ClosedSubmodule.toSubmodule_injective <| hN₁_eq.trans
    (((reducingBilateralShift_rangeFunction_unique_ae hJ₁ hJ₂).mpr hJ_ae).trans hN₂_eq.symm)
  exact ⟨hEq, by subst hEq; exact HEq.rfl⟩

end BasicTupleRigidity

/-! ### 2. Single-Generator Unilateral Frame-Set Characterization -/

section UnilateralFrameSet

/-- The set $\mathcal{V}$ of single generators $v \in \mathcal{H}$ for which
$(\mathcal{H}, T, L, v)$ is a unilateral frame-tuple. -/
def unilateralFrameSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) : Set H :=
  { v : H | IsUnilateralFrame T hT L (fun _ : Fin 1 ↦ v) }

theorem unilateralFrameSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) :
    unilateralFrameSet T hT L = { v : H | IsUnilateralFrame T hT L (fun _ : Fin 1 ↦ v) } := by
  rfl

@[simp, grind =]
theorem mem_unilateralFrameSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {v : H} :
    v ∈ unilateralFrameSet T hT L ↔ IsUnilateralFrame T hT L (fun _ : Fin 1 ↦ v) :=
  Iff.rfl

private lemma equiv_intertwining_from_similar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    {S₁ : N₁ →L[ℂ] N₁} {S₂ : N₂ →L[ℂ] N₂}
    (C₁ : H ≃L[ℂ] N₁) (C₂ : H ≃L[ℂ] N₂)
    (h1 : S₁ ∘L C₁.toContinuousLinearMap = C₁.toContinuousLinearMap ∘L A)
    (h2 : S₂ ∘L C₂.toContinuousLinearMap = C₂.toContinuousLinearMap ∘L A) :
    (C₁.symm.trans C₂).toContinuousLinearMap ∘L S₁ =
      S₂ ∘L (C₁.symm.trans C₂).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  have hx1 : C₁.symm (S₁ x) = A (C₁.symm x) := by
    simpa using congrArg (fun M : H →L[ℂ] N₁ ↦ C₁.symm (M (C₁.symm x))) h1
  have hx2 := congrArg (fun M : H →L[ℂ] N₂ ↦ M (C₁.symm x)) h2
  change C₂ (C₁.symm (S₁ x)) = S₂ (C₂ (C₁.symm x))
  rw [hx1]
  exact hx2.symm

/-- **Single-generator unilateral frame characterization**:
if $w \in \mathcal{V}$, then $v \in \mathcal{V}$ iff $(\mathcal{H}, T, L, v)$ is similar to
$(\mathcal{H}, T, L, w)$. -/
theorem mem_unilateralFrameSet_iff_areSimilar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} (hComm : Commute T L)
    {w v : H} (hw : w ∈ unilateralFrameSet T hT L) :
    v ∈ unilateralFrameSet T hT L ↔
      AreSimilar T L (fun _ : Fin 1 ↦ v) T L (fun _ : Fin 1 ↦ w) := by
  constructor
  · intro hv
    obtain ⟨N₁, hN₁, hSim₁⟩ :=
      (isUnilateralFrame_single_iff_exists_scalarBasic T hT L hComm w).mp
        (mem_unilateralFrameSet_iff.mp hw)
    obtain ⟨N₂, hN₂, hSim₂⟩ :=
      (isUnilateralFrame_single_iff_exists_scalarBasic T hT L hComm v).mp
        (mem_unilateralFrameSet_iff.mp hv)
    rcases areSimilar_iff.mp hSim₁ with ⟨C₁, _, hT₁, hL₁⟩
    rcases areSimilar_iff.mp hSim₂ with ⟨C₂, _, hT₂, hL₂⟩
    obtain ⟨rfl, -⟩ := eq_of_equiv_intertwining_scalarUnilateralBasic hN₁ hN₂
      ⟨C₁.symm.trans C₂,
        equiv_intertwining_from_similar C₁ C₂ hL₁ hL₂,
        equiv_intertwining_from_similar C₁ C₂ hT₁ hT₂⟩
    exact hSim₂.trans hSim₁.symm
  · intro hSim
    rw [mem_unilateralFrameSet_iff]
    exact (hSim.isUnilateralFrame_iff (hT₁ := hT) (hT₂ := hT)).mpr
      (mem_unilateralFrameSet_iff.mp hw)

/-- Explicit commuting-invertible-operator orbit form of `\label{characterization_vectors}`:
for $w \in \mathcal{V}$, $v \in \mathcal{V}$ iff $v = B w$ for some invertible
$B \in \mathcal{B}(\mathcal{H})$ commuting with both $T$ and $L$. -/
theorem mem_unilateralFrameSet_iff_exists_commutingEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} (hComm : Commute T L)
    {w v : H} (hw : w ∈ unilateralFrameSet T hT L) :
    v ∈ unilateralFrameSet T hT L ↔
      ∃ B : H ≃L[ℂ] H, Commute B.toContinuousLinearMap T ∧
        Commute B.toContinuousLinearMap L ∧ B w = v := by
  rw [mem_unilateralFrameSet_iff_areSimilar hComm hw]
  constructor
  · intro hSim
    rcases areSimilar_iff.mp hSim.symm with ⟨B, hBw, hBT, hBL⟩
    refine ⟨B, ?_, ?_, hBw 0⟩
    · rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact hBT.symm
    · rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact hBL.symm
  · rintro ⟨B, hBT, hBL, hBw⟩
    refine AreSimilar.symm (areSimilar_iff.mpr ⟨B, fun _ ↦ hBw, ?_, ?_⟩)
    · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact hBT.eq.symm
    · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact hBL.eq.symm

/-- Set-equality form of `\label{characterization_vectors}`: $\mathcal{V}$ equals the orbit of
any $w \in \mathcal{V}$ under bounded linear automorphisms of $\mathcal{H}$ commuting with $T$
and $L$. -/
theorem unilateralFrameSet_eq_commutingEquiv_orbit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} (hComm : Commute T L)
    {w : H} (hw : w ∈ unilateralFrameSet T hT L) :
    unilateralFrameSet T hT L =
      { v : H | ∃ B : H ≃L[ℂ] H, Commute B.toContinuousLinearMap T ∧
        Commute B.toContinuousLinearMap L ∧ B w = v } :=
  Set.ext fun _ ↦ mem_unilateralFrameSet_iff_exists_commutingEquiv hComm hw

end UnilateralFrameSet

end Papers.arxiv_2206_11660
