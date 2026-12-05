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

public import Papers.arxiv_2206_11660.UnilateralCharacterization
public import Papers.arxiv_2206_11660.UnilateralScalarModel

/-!
# Single-Generator Scalar Basic-Tuple Characterization

Formalizes Corollary 3.7 (`\label{cor:forward 1generator}`, L603–607) together with the Parseval,
frame, and similarity rigidity results for scalar unilateral basic tuples on $L^2(\mathbb{T}, H^2)$
in Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits of two operators that commute*
(`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.IsUnilateralBasicSubspaceScalar.isUnilateralParseval`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspaceScalar.isUnilateralFrame`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspaceScalar.eq_of_areSimilar`: Parseval, frame,
  and similarity-equality properties of scalar unilateral basic tuples.
* `Papers.arxiv_2206_11660.isUnilateralFrame_single_iff_exists_scalarBasic`,
  `Papers.arxiv_2206_11660.eq_of_areSimilar_scalarUnilateralBasic_right`,
  `Papers.arxiv_2206_11660.isUnilateralFrame_single_iff_existsUnique_scalarBasic`:
  single-generator unilateral frame-tuple characterization on $L^2(\mathbb{T}, H^2)$.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{basic-frame-tuple}` & `\label{thm:similar-basic-equal}` specialized to $|I| = 1$:
    `IsUnilateralBasicSubspaceScalar.isUnilateralParseval`,
    `IsUnilateralBasicSubspaceScalar.isUnilateralFrame`,
    `IsUnilateralBasicSubspaceScalar.eq_of_areSimilar`.
  * `\label{cor:forward 1generator}` (L605–607):
    `isUnilateralFrame_single_iff_exists_scalarBasic`,
    `eq_of_areSimilar_scalarUnilateralBasic_right`,
    `isUnilateralFrame_single_iff_existsUnique_scalarBasic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

section ScalarProperties

private def closedSubmoduleMapIsometry {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (N : ClosedSubmodule ℂ H₁) :
    N ≃ₗᵢ[ℂ] (N.mapEquiv e.toContinuousLinearEquiv) where
  toFun x := ⟨e x.1, (ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (ClosedSubmodule.mem_mapEquiv_iff _ _ _).mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
  norm_map' x := e.norm_map x.1

private lemma isReducing_mapEquiv_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) {A₁ : H₁ →L[ℂ] H₁} {A₂ : H₂ →L[ℂ] H₂}
    (hA : ∀ x, e (A₁ x) = A₂ (e x)) (N : ClosedSubmodule ℂ H₁) :
    (N.mapEquiv e.toContinuousLinearEquiv).toSubmodule.IsReducing (A₂ : Module.End ℂ _) ↔
      N.toSubmodule.IsReducing (A₁ : Module.End ℂ _) := by
  have hmem_orth : ∀ y : H₂,
      y ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ ↔
        e.symm y ∈ N.toSubmoduleᗮ := fun y ↦ by
    rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
    · have hin := e.inner_map_map u (e.symm y); rw [e.apply_symm_apply] at hin
      exact hin.symm.trans (h (e u) ((ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hu))
    · exact (e.symm.inner_map_map v y).symm.trans
        (h (e.symm v) ((ClosedSubmodule.mem_mapEquiv_iff _ _ _).mp hv))
  rw [Submodule.isReducing_iff, Submodule.isReducing_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨(Module.End.mem_invtSubmodule _).mpr fun x hx ↦ ?_,
    (Module.End.mem_invtSubmodule _).mpr fun x hx ↦ ?_⟩
  · have hA1 : A₂ (e x) ∈ N.mapEquiv e.toContinuousLinearEquiv :=
      h1 ((ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hx)
    rw [← hA x] at hA1; exact (ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mp hA1
  · have hA1 : A₂ (e x) ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ :=
      h2 ((hmem_orth (e x)).mpr (by simpa using hx))
    rw [← hA x, hmem_orth, e.symm_apply_apply] at hA1; exact hA1
  · have hAx := h1 ((ClosedSubmodule.mem_mapEquiv_iff _ _ _).mp hx)
    have hA2 : A₂ x = e (A₁ (e.symm x)) := by simpa [e.apply_symm_apply] using (hA (e.symm x)).symm
    change A₂ x ∈ N.mapEquiv e.toContinuousLinearEquiv
    rw [hA2]; exact (ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hAx
  · have hAx := h2 ((hmem_orth x).mp hx)
    have hA2 : A₂ x = e (A₁ (e.symm x)) := by simpa [e.apply_symm_apply] using (hA (e.symm x)).symm
    change A₂ x ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ
    rw [hA2, hmem_orth, e.symm_apply_apply]; exact hAx

/-- `scalarHardSeqEquiv` preserves unilateral basic subspaces between
$L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\;1)})$ and $L^2(\mathbb{T}, H^2)$. -/
theorem isUnilateralBasicSubspaceScalar_map_iff
    (N : ClosedSubmodule ℂ (L2HardSeq (Fin 1))) :
    IsUnilateralBasicSubspaceScalar (N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv) ↔
      IsUnilateralBasicSubspace N :=
  isUnilateralBasicSubspaceScalar_iff.trans <| (and_congr
    (isReducing_mapEquiv_iff scalarHardSeqEquiv scalarHardSeqEquiv_bilateralShift N)
    ⟨fun h f hf ↦ (ClosedSubmodule.mem_mapEquiv_iff' scalarHardSeqEquiv.toContinuousLinearEquiv N
        ((pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2)).adjoint f)).mp
      (Eq.mp (congrArg (fun g : L2Hardy ↦
        g ∈ N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv)
        (scalarHardSeqEquiv_adjoint_pointwiseShift f).symm)
        (h _ ((ClosedSubmodule.mem_mapEquiv_iff' scalarHardSeqEquiv.toContinuousLinearEquiv N f).mpr
          hf))),
     fun h f hf ↦ (ClosedSubmodule.mem_mapEquiv_iff scalarHardSeqEquiv.toContinuousLinearEquiv N
        (scalarPointwiseShift.adjoint f)).mpr
      (Eq.mp (congrArg (fun g : L2HardSeq (Fin 1) ↦ g ∈ N)
        (scalarHardSeqEquiv_symm_adjoint_scalarPointwiseShift f).symm)
        (h _ ((ClosedSubmodule.mem_mapEquiv_iff scalarHardSeqEquiv.toContinuousLinearEquiv N f).mp
          hf)))⟩).trans
    isUnilateralBasicSubspace_iff.symm

private lemma areUnitarilyEquivalent_scalarHardSeqEquiv
    (N : ClosedSubmodule ℂ (L2HardSeq (Fin 1))) (hN : IsUnilateralBasicSubspace N) :
    AreUnitarilyEquivalent
      (unilateralBasicShift N hN) (unilateralBasicCompression N) (unilateralBasicGen N)
      (scalarUnilateralBasicShift (N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv)
        ((isUnilateralBasicSubspaceScalar_map_iff N).mpr hN))
      (scalarUnilateralBasicCompression (N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv))
      (fun _ : Fin 1 ↦
        scalarUnilateralBasicGen (N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv)) := by
  let M := N.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv
  let hM : IsUnilateralBasicSubspaceScalar M := (isUnilateralBasicSubspaceScalar_map_iff N).mpr hN
  let W : N ≃ₗᵢ[ℂ] M := closedSubmoduleMapIsometry scalarHardSeqEquiv N
  refine areUnitarilyEquivalent_iff.mpr ⟨W, fun i ↦ ?_, ?_, ?_⟩
  · apply Subtype.ext; rw [Fin.eq_zero i]
    have hL : (W (unilateralBasicGen N 0) : L2Hardy) =
        scalarHardSeqEquiv (N.toSubmodule.starProjection
          (constHardyCircleLp (seqBasis (Fin 1) 0))) :=
      congrArg scalarHardSeqEquiv (coe_unilateralBasicGen_apply N 0)
    have hR : (scalarUnilateralBasicGen M : L2Hardy) =
        M.toSubmodule.starProjection (constCircleLp (hardyBasis 0)) :=
      coe_scalarUnilateralBasicGen_apply M
    have hmap := Submodule.starProjection_map_apply scalarHardSeqEquiv N.toSubmodule
      (constCircleLp (hardyBasis 0))
    change M.toSubmodule.starProjection (constCircleLp (hardyBasis 0)) =
      scalarHardSeqEquiv (N.toSubmodule.starProjection
        (scalarHardSeqEquiv.symm (constCircleLp (hardyBasis 0)))) at hmap
    exact hL.trans (((congrArg (fun x ↦ scalarHardSeqEquiv (N.toSubmodule.starProjection x))
      scalarHardSeqEquiv_symm_constCircleLp.symm).trans hmap.symm).trans hR.symm)
  · apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change (scalarUnilateralBasicShift M hM (W x) : L2Hardy) =
      scalarHardSeqEquiv (unilateralBasicShift N hN x : L2HardSeq (Fin 1))
    exact (coe_scalarUnilateralBasicShift_apply M hM (W x)).trans
      ((scalarHardSeqEquiv_bilateralShift x.1).symm.trans
        (congrArg scalarHardSeqEquiv (coe_unilateralBasicShift_apply N hN x).symm))
  · apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change (scalarUnilateralBasicCompression M (W x) : L2Hardy) =
      scalarHardSeqEquiv (unilateralBasicCompression N x : L2HardSeq (Fin 1))
    have hL : (scalarUnilateralBasicCompression M (W x) : L2Hardy) =
        M.toSubmodule.starProjection (scalarPointwiseShift (scalarHardSeqEquiv x.1)) :=
      coe_scalarUnilateralBasicCompression_apply M (W x)
    have hR : scalarHardSeqEquiv (unilateralBasicCompression N x : L2HardSeq (Fin 1)) =
        scalarHardSeqEquiv (N.toSubmodule.starProjection
          (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) x.1)) :=
      congrArg scalarHardSeqEquiv (coe_unilateralBasicCompression_apply N x)
    have hmap := Submodule.starProjection_map_apply scalarHardSeqEquiv N.toSubmodule
      (scalarPointwiseShift (scalarHardSeqEquiv x.1))
    change M.toSubmodule.starProjection (scalarPointwiseShift (scalarHardSeqEquiv x.1)) =
      scalarHardSeqEquiv (N.toSubmodule.starProjection
        (scalarHardSeqEquiv.symm (scalarPointwiseShift (scalarHardSeqEquiv x.1)))) at hmap
    have hsym : scalarHardSeqEquiv.symm (scalarPointwiseShift (scalarHardSeqEquiv x.1)) =
        pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) x.1 :=
      (scalarHardSeqEquiv_symm_scalarPointwiseShift (scalarHardSeqEquiv x.1)).trans
        (congrArg (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2))
          (LinearIsometryEquiv.symm_apply_apply scalarHardSeqEquiv x.1))
    exact hL.trans (hmap.trans ((congrArg (fun y ↦ scalarHardSeqEquiv
      (N.toSubmodule.starProjection y)) hsym).trans hR.symm))

private lemma mapEquiv_scalarHardSeqEquiv_symm (N : ClosedSubmodule ℂ L2Hardy) :
    (N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv).mapEquiv
      scalarHardSeqEquiv.toContinuousLinearEquiv = N := by ext x; simp

private lemma isUnilateralBasicSubspace_mapEquiv_symm
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N) :
    IsUnilateralBasicSubspace (N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv) :=
  (isUnilateralBasicSubspaceScalar_map_iff _).mp
    ((congrArg IsUnilateralBasicSubspaceScalar (mapEquiv_scalarHardSeqEquiv_symm N)).mpr hN)

private lemma isUnilateralParseval_scalar_congr {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hEq : N₁ = N₂) (h₁ : IsUnilateralBasicSubspaceScalar N₁)
    (h₂ : IsUnilateralBasicSubspaceScalar N₂)
    (hp : IsUnilateralParseval (scalarUnilateralBasicShift N₁ h₁)
      (isUnit_scalarUnilateralBasicShift N₁ h₁) (scalarUnilateralBasicCompression N₁)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₁)) :
    IsUnilateralParseval (scalarUnilateralBasicShift N₂ h₂)
      (isUnit_scalarUnilateralBasicShift N₂ h₂) (scalarUnilateralBasicCompression N₂)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₂) := by subst hEq; exact hp

private lemma areSimilar_vector_scalar_congr
    {N₀ : ClosedSubmodule ℂ (L2HardSeq (Fin 1))} {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hEq : N₁ = N₂) (h₀ : IsUnilateralBasicSubspace N₀)
    (h₁ : IsUnilateralBasicSubspaceScalar N₁) (h₂ : IsUnilateralBasicSubspaceScalar N₂)
    (hSim : AreSimilar (unilateralBasicShift N₀ h₀) (unilateralBasicCompression N₀)
      (unilateralBasicGen N₀) (scalarUnilateralBasicShift N₁ h₁)
      (scalarUnilateralBasicCompression N₁) (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₁)) :
    AreSimilar (unilateralBasicShift N₀ h₀) (unilateralBasicCompression N₀)
      (unilateralBasicGen N₀) (scalarUnilateralBasicShift N₂ h₂)
      (scalarUnilateralBasicCompression N₂)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₂) := by subst hEq; exact hSim

/-- Every scalar unilateral basic tuple on $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$ is a
unilateral Parseval-tuple. -/
theorem IsUnilateralBasicSubspaceScalar.isUnilateralParseval
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N) :
    IsUnilateralParseval (scalarUnilateralBasicShift N hN)
      (isUnit_scalarUnilateralBasicShift N hN) (scalarUnilateralBasicCompression N)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N) := by
  let N₀ := N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv
  have hN₀ : IsUnilateralBasicSubspace N₀ := isUnilateralBasicSubspace_mapEquiv_symm hN
  let M := N₀.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv
  have hM : IsUnilateralBasicSubspaceScalar M :=
    (isUnilateralBasicSubspaceScalar_map_iff N₀).mpr hN₀
  exact isUnilateralParseval_scalar_congr (mapEquiv_scalarHardSeqEquiv_symm N) hM hN <|
    ((areUnitarilyEquivalent_scalarHardSeqEquiv N₀ hN₀).isUnilateralParseval_iff
      (hT₁ := isUnit_unilateralBasicShift N₀ hN₀)
      (hT₂ := isUnit_scalarUnilateralBasicShift M hM)).mp hN₀.isUnilateralParseval

/-- Every scalar unilateral basic tuple on $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$ is a
unilateral frame-tuple. -/
theorem IsUnilateralBasicSubspaceScalar.isUnilateralFrame
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N) :
    IsUnilateralFrame (scalarUnilateralBasicShift N hN)
      (isUnit_scalarUnilateralBasicShift N hN) (scalarUnilateralBasicCompression N)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N) :=
  isUnilateralFrame_iff.mpr
    ⟨1, 1, isParsevalFrame_iff.mp (isUnilateralParseval_iff.mp hN.isUnilateralParseval)⟩

private lemma areSimilar_vector_of_scalar
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N) :
    AreSimilar
      (unilateralBasicShift (N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv)
        (isUnilateralBasicSubspace_mapEquiv_symm hN))
      (unilateralBasicCompression (N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv))
      (unilateralBasicGen (N.mapEquiv scalarHardSeqEquiv.symm.toContinuousLinearEquiv))
      (scalarUnilateralBasicShift N hN) (scalarUnilateralBasicCompression N)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N) :=
  areSimilar_vector_scalar_congr (mapEquiv_scalarHardSeqEquiv_symm N)
    (isUnilateralBasicSubspace_mapEquiv_symm hN) _ hN
    (areUnitarilyEquivalent_scalarHardSeqEquiv _
      (isUnilateralBasicSubspace_mapEquiv_symm hN)).areSimilar

/-- If two scalar unilateral basic tuples on $L^2(\mathbb{T}, H^2)$ are similar, then their
underlying subspaces are equal. -/
theorem IsUnilateralBasicSubspaceScalar.eq_of_areSimilar
    {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    (hN₁ : IsUnilateralBasicSubspaceScalar N₁) (hN₂ : IsUnilateralBasicSubspaceScalar N₂)
    (hSim : AreSimilar (scalarUnilateralBasicShift N₁ hN₁)
      (scalarUnilateralBasicCompression N₁) (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₁)
      (scalarUnilateralBasicShift N₂ hN₂) (scalarUnilateralBasicCompression N₂)
      (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₂)) : N₁ = N₂ := by
  have hM_eq := (isUnilateralBasicSubspace_mapEquiv_symm hN₁).eq_of_areSimilar
    (isUnilateralBasicSubspace_mapEquiv_symm hN₂)
    (((areSimilar_vector_of_scalar hN₁).trans hSim).trans (areSimilar_vector_of_scalar hN₂).symm)
  exact (mapEquiv_scalarHardSeqEquiv_symm N₁).symm.trans
    ((congrArg (fun M ↦ M.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv) hM_eq).trans
      (mapEquiv_scalarHardSeqEquiv_symm N₂))

end ScalarProperties

section ScalarCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Single-generator characterization**: a single-generator
tuple $(\mathcal{H}, T, L, w)$ with $T L = L T$ is a unilateral frame-tuple if and only if it is
similar to a scalar unilateral basic tuple $(\mathcal{N}, U|_{\mathcal{N}},
P_{\mathcal{N}} \widehat{S}|_{\mathcal{N}}, P_{\mathcal{N}} 1)$ in $L^2(\mathbb{T}, H^2)$. -/
theorem isUnilateralFrame_single_iff_exists_scalarBasic
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : H) :
    IsUnilateralFrame T hT L (fun _ : Fin 1 ↦ w) ↔
      ∃ N : ClosedSubmodule ℂ L2Hardy, ∃ hN : IsUnilateralBasicSubspaceScalar N,
        AreSimilar T L (fun _ : Fin 1 ↦ w)
          (scalarUnilateralBasicShift N hN)
          (scalarUnilateralBasicCompression N)
          (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N) := by
  constructor
  · intro hf
    obtain ⟨N₀, hN₀, hSim⟩ :=
      (isUnilateralFrame_iff_exists_unilateralBasic T hT L hComm (fun _ : Fin 1 ↦ w)).mp hf
    exact ⟨N₀.mapEquiv scalarHardSeqEquiv.toContinuousLinearEquiv,
      (isUnilateralBasicSubspaceScalar_map_iff N₀).mpr hN₀,
      hSim.trans (areUnitarilyEquivalent_scalarHardSeqEquiv N₀ hN₀).areSimilar⟩
  · rintro ⟨N, hN, hSim⟩
    exact (hSim.isUnilateralFrame_iff (hT₁ := hT)
      (hT₂ := isUnit_scalarUnilateralBasicShift N hN)).mpr hN.isUnilateralFrame

omit [CompleteSpace H] in
/-- Uniqueness of the scalar unilateral basic subspace similar to a single-generator tuple. -/
theorem eq_of_areSimilar_scalarUnilateralBasic_right
    {T L : H →L[ℂ] H} {w : H} {N₁ N₂ : ClosedSubmodule ℂ L2Hardy}
    {hN₁ : IsUnilateralBasicSubspaceScalar N₁} {hN₂ : IsUnilateralBasicSubspaceScalar N₂}
    (h₁ : AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarUnilateralBasicShift N₁ hN₁)
      (scalarUnilateralBasicCompression N₁) (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₁))
    (h₂ : AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarUnilateralBasicShift N₂ hN₂)
      (scalarUnilateralBasicCompression N₂) (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N₂)) :
    N₁ = N₂ :=
  hN₁.eq_of_areSimilar hN₂ (h₁.symm.trans h₂)

/-- Unique scalar basic-subspace characterization of single-generator unilateral frame-tuples with
$T L = L T$. -/
theorem isUnilateralFrame_single_iff_existsUnique_scalarBasic
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : H) :
    IsUnilateralFrame T hT L (fun _ : Fin 1 ↦ w) ↔
      ∃! N : ClosedSubmodule ℂ L2Hardy, ∃ hN : IsUnilateralBasicSubspaceScalar N,
        AreSimilar T L (fun _ : Fin 1 ↦ w)
          (scalarUnilateralBasicShift N hN)
          (scalarUnilateralBasicCompression N)
          (fun _ : Fin 1 ↦ scalarUnilateralBasicGen N) := by
  rw [isUnilateralFrame_single_iff_exists_scalarBasic T hT L hComm w]
  refine ⟨fun ⟨N, hN, hSim⟩ ↦ ⟨N, ⟨hN, hSim⟩,
    fun N' ⟨_, hSim'⟩ ↦ eq_of_areSimilar_scalarUnilateralBasic_right hSim' hSim⟩,
    fun ⟨N, h, _⟩ ↦ ⟨N, h⟩⟩

end ScalarCharacterization

end Papers.arxiv_2206_11660
