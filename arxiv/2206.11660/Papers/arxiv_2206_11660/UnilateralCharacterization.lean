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

public import Papers.arxiv_2206_11660.UnilateralIterations

/-!
# Unilateral Synthesis Operator and Frame-Tuple Characterization

Formalizes Section 3.2 of Aguilera, Cabrelli, Carbajal,
and Paternostro, *Frames by orbits of two operators that commute* (`arXiv:2206.11660`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.unilateralSynthesisCLM`,
  `Papers.arxiv_2206_11660.comp_bilateralShift_unilateralSynthesisCLM`,
  `Papers.arxiv_2206_11660.comp_zpowCLM_neg_one_unilateralSynthesisCLM`,
  `Papers.arxiv_2206_11660.comp_pointwiseShift_unilateralSynthesisCLM`: synthesis operator for
  unilateral Bessel families and its intertwining relations.
* `Papers.arxiv_2206_11660.isUnilateralFrame_iff_exists_unilateralBasic`,
  `Papers.arxiv_2206_11660.isUnilateralParseval_iff_exists_unilateralBasic`,
  `Papers.arxiv_2206_11660.isUnilateralRiesz_iff_areSimilar_ambient`: characterizations of
  unilateral frame-tuples, Parseval-tuples, and Riesz-tuples.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{synthesis}` and Remark (L539–553), `\label{eq:intertwining}` (L575–577):
    `unilateralSynthesisCLM`, `hasSum_unilateralSynthesisCLM`,
    `comp_bilateralShift_unilateralSynthesisCLM`, `comp_zpowCLM_neg_one_unilateralSynthesisCLM`,
    `comp_pointwiseShift_unilateralSynthesisCLM`.
  * `\label{thm:forward ite}` (L557–597): `isUnilateralFrame_iff_exists_unilateralBasic`,
    `eq_of_areSimilar_unilateralBasic_right`,
    `isUnilateralFrame_iff_existsUnique_unilateralBasic`.
  * Unilateral Parseval Corollary (L611–619): `isUnilateralParseval_iff_exists_unilateralBasic`.
  * Unilateral Riesz Proposition (L624–632): `isUnilateralRiesz_iff_areSimilar_ambient`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Unilateral Synthesis Operator and Intertwining -/

section UnilateralSynthesis

private lemma continuousLinearMap_eq_of_hilbertBasis {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ E) {A B : E →L[ℂ] F} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  apply ContinuousLinearMap.ext; intro x
  have hle : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤
      LinearMap.eqLocus A.toLinearMap B.toLinearMap :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; exact h i)
      (isClosed_eq A.continuous B.continuous)
  rw [b.dense_span] at hle
  exact hle trivial

private lemma synthesisCLM_eq_of_isBesselFamily {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : ι → H} {B₁ B₂ : ℝ} (h₁ : IsBesselFamily ℂ v B₁) (h₂ : IsBesselFamily ℂ v B₂) :
    h₁.synthesisCLM = h₂.synthesisCLM := by
  ext c; refine ext_inner_right ℂ fun x ↦ ?_
  rw [h₁.inner_synthesisCLM_left, h₂.inner_synthesisCLM_left]
  congr 1; ext i; rw [h₁.analysisCLM_apply, h₂.analysisCLM_apply]

private lemma apply_starProjection_comap_bot_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [T1Space F] (C : E →L[ℂ] F) (z : E) :
    C ((ClosedSubmodule.comap C ⊥)ᗮ.toSubmodule.starProjection z) = C z := by
  have hz : z - (ClosedSubmodule.comap C ⊥)ᗮ.toSubmodule.starProjection z ∈
      ClosedSubmodule.comap C ⊥ := by
    have hmem : z - (ClosedSubmodule.comap C ⊥)ᗮ.toSubmodule.starProjection z ∈
        ((ClosedSubmodule.comap C ⊥)ᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal z
    rwa [ClosedSubmodule.orthogonal_orthogonal_eq] at hmem
  have h0 : C (z - (ClosedSubmodule.comap C ⊥)ᗮ.toSubmodule.starProjection z) = 0 := by
    rwa [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot] at hz
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H}

/-- Synthesis operator $C : L^2(\mathbb{T}, H^2_{\ell^2(I)}) \to \mathcal{H}$ associated to
a unilateral Bessel tuple $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$, defined by precomposing the
$\ell^2(\mathbb{Z} \times \mathbb{N} \times I)$ synthesis operator with the Fourier-shift
coefficient isomorphism $f \mapsto \{\langle f, U^k \widehat{S}^j \varepsilon_i \rangle\}$. -/
def unilateralSynthesisCLM (hb : IsUnilateralBessel T hT L w) : L2HardSeq I →L[ℂ] H :=
  (isUnilateralBessel_iff.mp hb).choose_spec.synthesisCLM.comp
    (pointwiseShiftHilbertBasis (seqBasis I)).repr.toLinearIsometry.toContinuousLinearMap

theorem unilateralSynthesisCLM_def (hb : IsUnilateralBessel T hT L w) :
    unilateralSynthesisCLM hb =
      (isUnilateralBessel_iff.mp hb).choose_spec.synthesisCLM.comp
        (pointwiseShiftHilbertBasis (seqBasis I)).repr.toLinearIsometry.toContinuousLinearMap :=
  by rfl

/-- `unilateralSynthesisCLM` evaluates using any Bessel witness for the unilateral orbit. -/
theorem unilateralSynthesisCLM_eq_synthesisCLM (hb : IsUnilateralBessel T hT L w) {B : ℝ}
    (hB : IsBesselFamily ℂ (unilateralOrbit T hT L w) B) (f : L2HardSeq I) :
    unilateralSynthesisCLM hb f =
      hB.synthesisCLM ((pointwiseShiftHilbertBasis (seqBasis I)).repr f) := by
  rw [unilateralSynthesisCLM_def, ContinuousLinearMap.comp_apply,
    synthesisCLM_eq_of_isBesselFamily (isUnilateralBessel_iff.mp hb).choose_spec hB]; rfl

/-- Evaluation of `unilateralSynthesisCLM` on the Fourier-shift basis vectors
$U^k \widehat{S}^j \varepsilon_i$. -/
theorem unilateralSynthesisCLM_basis (hb : IsUnilateralBessel T hT L w)
    (k : ℤ) (j : ℕ) (i : I) :
    unilateralSynthesisCLM hb (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i)) =
      unilateralOrbit T hT L w (k, j, i) := by
  classical
  have hB := (isUnilateralBessel_iff.mp hb).choose_spec
  rw [unilateralSynthesisCLM_eq_synthesisCLM hb hB,
    (pointwiseShiftHilbertBasis (seqBasis I)).repr_self (k, j, i),
    hB.synthesisCLM_single, one_smul]

@[simp, grind =]
theorem unilateralSynthesisCLM_constHardyCircleLp (hb : IsUnilateralBessel T hT L w) (i : I) :
    unilateralSynthesisCLM hb (constHardyCircleLp (seqBasis I i)) = w i := by
  let S := pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)
  let eᵢ := constHardyCircleLp (seqBasis I i)
  have hbp0 : bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) 0 = 1 :=
    bilateralShiftPow_zero
  have hp0 : S ^ 0 = 1 := pow_zero _
  have harg : pointwiseShiftHilbertBasis (seqBasis I) (0, 0, i) = eᵢ :=
    (pointwiseShiftHilbertBasis_apply (seqBasis I) 0 0 i).trans <|
      (congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M ((S ^ 0) eᵢ)) hbp0).trans
        (congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M eᵢ) hp0)
  have hright : unilateralOrbit T hT L w (0, 0, i) = w i := by
    rw [unilateralOrbit_apply, zpowCLM_zero, pow_zero]; rfl
  exact (congrArg (unilateralSynthesisCLM hb) harg).symm.trans
    ((unilateralSynthesisCLM_basis hb 0 0 i).trans hright)

/-- Unconditional series expansion $C f = \sum_{k, j, i} f_{kj}^i T^k L^j w_i$. -/
theorem hasSum_unilateralSynthesisCLM (hb : IsUnilateralBessel T hT L w) (f : L2HardSeq I) :
    HasSum
      (fun p ↦ (pointwiseShiftHilbertBasis (seqBasis I)).repr f p • unilateralOrbit T hT L w p)
      (unilateralSynthesisCLM hb f) :=
  (isUnilateralBessel_iff.mp hb).choose_spec.hasSum_synthesisCLM
    ((pointwiseShiftHilbertBasis (seqBasis I)).repr f)

/-- First intertwining relation $T C = C U$ for the unilateral synthesis operator. -/
theorem comp_bilateralShift_unilateralSynthesisCLM (hb : IsUnilateralBessel T hT L w) :
    T ∘L unilateralSynthesisCLM hb =
      unilateralSynthesisCLM hb ∘L
        bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) := by
  refine continuousLinearMap_eq_of_hilbertBasis (pointwiseShiftHilbertBasis (seqBasis I)) ?_
  rintro ⟨k, j, i⟩
  let U := bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))
  let v := (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) ^ j) (constHardyCircleLp (seqBasis I i))
  change T (unilateralSynthesisCLM hb (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i))) =
    unilateralSynthesisCLM hb (U (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i)))
  have h1 : bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) 1 = U :=
    bilateralShiftPow_one
  have hshift : U (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i)) =
      pointwiseShiftHilbertBasis (seqBasis I) (1 + k, j, i) :=
    (congrArg U (pointwiseShiftHilbertBasis_apply (seqBasis I) k j i)).trans <|
      (congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M (bilateralShiftPow k v)) h1.symm).trans
        ((congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M v)
          (bilateralShiftPow_comp_bilateralShiftPow 1 k)).trans
          (pointwiseShiftHilbertBasis_apply (seqBasis I) (1 + k) j i).symm)
  have hL2 : T (unilateralOrbit T hT L w (k, j, i)) = unilateralOrbit T hT L w (1 + k, j, i) := by
    rw [unilateralOrbit_apply, unilateralOrbit_apply]
    have hpow : zpowCLM T hT (1 + k) = T ∘L zpowCLM T hT k := by rw [zpowCLM_add, zpowCLM_one]
    exact (congrArg (fun M : H →L[ℂ] H ↦ M ((L ^ j) (w i))) hpow).symm
  exact (congrArg T (unilateralSynthesisCLM_basis hb k j i)).trans
    (hL2.trans ((congrArg (unilateralSynthesisCLM hb) hshift).trans
      (unilateralSynthesisCLM_basis hb (1 + k) j i)).symm)

/-- Second intertwining relation $T^{-1} C = C U^*$ for the unilateral synthesis operator. -/
theorem comp_zpowCLM_neg_one_unilateralSynthesisCLM (hb : IsUnilateralBessel T hT L w) :
    zpowCLM T hT (-1) ∘L unilateralSynthesisCLM hb =
      unilateralSynthesisCLM hb ∘L
        (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))).adjoint := by
  apply ContinuousLinearMap.ext; intro f
  let U := bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2))
  change zpowCLM T hT (-1) (unilateralSynthesisCLM hb f) = unilateralSynthesisCLM hb (U.adjoint f)
  have hU : U (U.adjoint f) = f :=
    congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M f) bilateralShift_comp_adjoint
  have hTC := congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M (U.adjoint f))
    (comp_bilateralShift_unilateralSynthesisCLM hb)
  have hinv_comp : zpowCLM T hT (-1) ∘L T = 1 := by
    have h := zpowCLM_neg_comp T hT 1; rwa [zpowCLM_one] at h
  have hTinv :=
    congrArg (fun M : H →L[ℂ] H ↦ M (unilateralSynthesisCLM hb (U.adjoint f))) hinv_comp
  calc zpowCLM T hT (-1) (unilateralSynthesisCLM hb f)
      = zpowCLM T hT (-1) (unilateralSynthesisCLM hb (U (U.adjoint f))) :=
        congrArg (fun x ↦ zpowCLM T hT (-1) (unilateralSynthesisCLM hb x)) hU.symm
    _ = zpowCLM T hT (-1) (T (unilateralSynthesisCLM hb (U.adjoint f))) :=
        congrArg (zpowCLM T hT (-1)) hTC.symm
    _ = unilateralSynthesisCLM hb (U.adjoint f) := hTinv

/-- Third intertwining relation $L C = C \widehat{S}$ for the unilateral synthesis operator when
$T$ and $L$ commute. -/
theorem comp_pointwiseShift_unilateralSynthesisCLM (hComm : Commute T L)
    (hb : IsUnilateralBessel T hT L w) :
    L ∘L unilateralSynthesisCLM hb =
      unilateralSynthesisCLM hb ∘L pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) := by
  refine continuousLinearMap_eq_of_hilbertBasis (pointwiseShiftHilbertBasis (seqBasis I)) ?_
  rintro ⟨k, j, i⟩
  let S := pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2)
  let e₀ := constHardyCircleLp (seqBasis I i)
  change L (unilateralSynthesisCLM hb (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i))) =
    unilateralSynthesisCLM hb (S (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i)))
  have hcomm := congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M ((S ^ j) e₀))
    (commute_bilateralShiftPow_pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) k).eq
  have hpow : (S ^ (j + 1)) e₀ = S ((S ^ j) e₀) :=
    congrArg (fun M : L2HardSeq I →L[ℂ] L2HardSeq I ↦ M e₀) (pow_succ' S j)
  have hshift : S (pointwiseShiftHilbertBasis (seqBasis I) (k, j, i)) =
      pointwiseShiftHilbertBasis (seqBasis I) (k, j + 1, i) :=
    (congrArg S (pointwiseShiftHilbertBasis_apply (seqBasis I) k j i)).trans <|
      hcomm.symm.trans ((congrArg (bilateralShiftPow k) hpow.symm).trans
        (pointwiseShiftHilbertBasis_apply (seqBasis I) k (j + 1) i).symm)
  have hL2 : L (unilateralOrbit T hT L w (k, j, i)) = unilateralOrbit T hT L w (k, j + 1, i) := by
    rw [unilateralOrbit_apply, unilateralOrbit_apply, pow_succ', mul_apply_eq_comp]
    exact congrArg (fun M : H →L[ℂ] H ↦ M ((L ^ j) (w i)))
      (commute_zpowCLM_left hT hComm k).eq.symm
  exact (congrArg L (unilateralSynthesisCLM_basis hb k j i)).trans
    (hL2.trans ((congrArg (unilateralSynthesisCLM hb) hshift).trans
      (unilateralSynthesisCLM_basis hb k (j + 1) i)).symm)

/-- When $T L = L T$, the orthogonal complement $\ker(C)^\perp$ of the kernel of the unilateral
synthesis operator is a unilateral basic subspace. -/
theorem isUnilateralBasicSubspace_ker_orthogonal (hComm : Commute T L)
    (hb : IsUnilateralBessel T hT L w) :
    IsUnilateralBasicSubspace (ClosedSubmodule.comap (unilateralSynthesisCLM hb) ⊥)ᗮ := by
  let C := unilateralSynthesisCLM hb
  let K := ClosedSubmodule.comap C ⊥
  have hmem_K : ∀ u : L2HardSeq I, u ∈ K.toSubmodule ↔ C u = 0 := fun u ↦
    (ClosedSubmodule.mem_comap).trans ClosedSubmodule.mem_bot
  have hkerRed : K.toSubmodule.IsReducing
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)) : Module.End ℂ _) := by
    rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · rw [Submodule.mem_comap, hmem_K]
      exact (congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M f)
        (comp_bilateralShift_unilateralSynthesisCLM hb)).symm.trans
        ((congrArg T ((hmem_K f).mp hf)).trans (map_zero T))
    · rw [Submodule.mem_comap, hmem_K]
      exact (congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M f)
        (comp_zpowCLM_neg_one_unilateralSynthesisCLM hb)).symm.trans
        ((congrArg (zpowCLM T hT (-1)) ((hmem_K f).mp hf)).trans (map_zero _))
  refine isUnilateralBasicSubspace_iff.mpr
    ⟨(Submodule.isReducing_orthogonal_iff K.toSubmodule _).mpr hkerRed, fun g hg ↦ ?_⟩
  rw [ClosedSubmodule.mem_orthogonal] at hg ⊢
  intro f hf
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine hg (pointwiseShift f) ?_
  change pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) f ∈ K.toSubmodule
  rw [hmem_K]
  exact (congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M f)
    (comp_pointwiseShift_unilateralSynthesisCLM hComm hb)).symm.trans
    ((congrArg L ((hmem_K f).mp hf)).trans (map_zero L))

end UnilateralSynthesis

/-! ### 2. Characterization of Unilateral Frame-, Parseval-, and Riesz-Tuples -/

section UnilateralCharacterization

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def unilateralSynthesisEquivKerOrthogonal
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {w : I → H}
    {A B : ℝ} (hframe : IsHilbertFrame ℂ (unilateralOrbit T hT L w) A B)
    (hb : IsUnilateralBessel T hT L w) :
    (ClosedSubmodule.comap (unilateralSynthesisCLM hb) ⊥)ᗮ ≃L[ℂ] H := by
  let C := unilateralSynthesisCLM hb
  let N := (ClosedSubmodule.comap C ⊥)ᗮ
  let C_N : N →L[ℂ] H := C.comp N.toSubmodule.subtypeL
  have hinj : LinearMap.ker C_N.toLinearMap = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hxker : (x : L2HardSeq I) ∈ ClosedSubmodule.comap C ⊥ :=
      (ClosedSubmodule.mem_comap).mpr ((ClosedSubmodule.mem_bot).mpr hx)
    rw [Submodule.mem_bot]
    exact Subtype.ext
      (inner_self_eq_zero.mp ((ClosedSubmodule.mem_orthogonal _ _).mp x.2 _ hxker))
  have hsurj : LinearMap.range C_N.toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro y _
    let z := (pointwiseShiftHilbertBasis (seqBasis I)).repr.symm
      (hframe.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM y)
    have hCz : C z = y := by
      change unilateralSynthesisCLM hb z = y
      rw [unilateralSynthesisCLM_eq_synthesisCLM hb hframe.isBesselFamily,
        LinearIsometryEquiv.apply_symm_apply]
      exact hframe.synthesisCLM_dualFamily_analysisCLM y
    refine ⟨N.toSubmodule.orthogonalProjectionOnto z, ?_⟩
    change C (N.toSubmodule.starProjection z) = y
    exact (apply_starProjection_comap_bot_orthogonal C z).trans hCz
  exact ContinuousLinearEquiv.ofBijective C_N hinj hsurj

private lemma areSimilar_of_isUnilateralFrame
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} (hComm : Commute T L) {w : I → H}
    (hf : IsUnilateralFrame T hT L w) :
    ∃ N : ClosedSubmodule ℂ (L2HardSeq I), ∃ hN : IsUnilateralBasicSubspace N,
      AreSimilar T L w (unilateralBasicShift N hN) (unilateralBasicCompression N)
        (unilateralBasicGen N) := by
  obtain ⟨A, B, hframe⟩ := isUnilateralFrame_iff.mp hf
  let hb : IsUnilateralBessel T hT L w :=
    isUnilateralBessel_iff.mpr ⟨B, hframe.isBesselFamily⟩
  let C := unilateralSynthesisCLM hb
  let N := (ClosedSubmodule.comap C ⊥)ᗮ
  have hN : IsUnilateralBasicSubspace N := isUnilateralBasicSubspace_ker_orthogonal hComm hb
  let D : N ≃L[ℂ] H := unilateralSynthesisEquivKerOrthogonal hframe hb
  have hD_apply : ∀ x : N, D x = C (x : L2HardSeq I) := fun _ ↦ rfl
  refine ⟨N, hN, AreSimilar.symm (areSimilar_iff.mpr ⟨D, fun i ↦ ?_, ?_, ?_⟩)⟩
  · exact (hD_apply (unilateralBasicGen N i)).trans
      ((congrArg C (coe_unilateralBasicGen_apply N i)).trans
        ((apply_starProjection_comap_bot_orthogonal C (constHardyCircleLp (seqBasis I i))).trans
          (unilateralSynthesisCLM_constHardyCircleLp hb i)))
  · apply ContinuousLinearMap.ext; intro x
    change T (D x) = D (unilateralBasicShift N hN x)
    exact (congrArg T (hD_apply x)).trans
      ((congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M (x : L2HardSeq I))
          (comp_bilateralShift_unilateralSynthesisCLM hb)).trans
        ((congrArg C (coe_unilateralBasicShift_apply N hN x).symm).trans
          (hD_apply (unilateralBasicShift N hN x)).symm))
  · apply ContinuousLinearMap.ext; intro x
    change L (D x) = D (unilateralBasicCompression N x)
    exact (congrArg L (hD_apply x)).trans
      ((congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M (x : L2HardSeq I))
          (comp_pointwiseShift_unilateralSynthesisCLM hComm hb)).trans
        ((apply_starProjection_comap_bot_orthogonal C
            (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2) (x : L2HardSeq I))).symm.trans
          ((congrArg C (coe_unilateralBasicCompression_apply N x).symm).trans
            (hD_apply (unilateralBasicCompression N x)).symm)))

/-- A tuple $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ with $T L = L T$ is a unilateral frame-tuple
if and only if it is similar to a unilateral basic tuple. -/
theorem isUnilateralFrame_iff_exists_unilateralBasic
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : I → H) :
    IsUnilateralFrame T hT L w ↔
      ∃ N : ClosedSubmodule ℂ (L2HardSeq I), ∃ hN : IsUnilateralBasicSubspace N,
        AreSimilar T L w (unilateralBasicShift N hN) (unilateralBasicCompression N)
          (unilateralBasicGen N) := by
  refine ⟨fun hf ↦ areSimilar_of_isUnilateralFrame hComm hf, ?_⟩
  rintro ⟨N, hN, hSim⟩
  exact (hSim.isUnilateralFrame_iff (hT₁ := hT)
    (hT₂ := isUnit_unilateralBasicShift N hN)).mpr hN.isUnilateralFrame

omit [CompleteSpace H] in
/-- Uniqueness of the unilateral basic subspace similar to a given tuple. -/
theorem eq_of_areSimilar_unilateralBasic_right
    {T L : H →L[ℂ] H} {w : I → H} {N₁ N₂ : ClosedSubmodule ℂ (L2HardSeq I)}
    {hN₁ : IsUnilateralBasicSubspace N₁} {hN₂ : IsUnilateralBasicSubspace N₂}
    (h₁ : AreSimilar T L w (unilateralBasicShift N₁ hN₁) (unilateralBasicCompression N₁)
      (unilateralBasicGen N₁))
    (h₂ : AreSimilar T L w (unilateralBasicShift N₂ hN₂) (unilateralBasicCompression N₂)
      (unilateralBasicGen N₂)) : N₁ = N₂ :=
  hN₁.eq_of_areSimilar hN₂ (h₁.symm.trans h₂)

/-- Unique basic-subspace characterization of unilateral frame-tuples with $T L = L T$. -/
theorem isUnilateralFrame_iff_existsUnique_unilateralBasic
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : I → H) :
    IsUnilateralFrame T hT L w ↔
      ∃! N : ClosedSubmodule ℂ (L2HardSeq I), ∃ hN : IsUnilateralBasicSubspace N,
        AreSimilar T L w (unilateralBasicShift N hN) (unilateralBasicCompression N)
          (unilateralBasicGen N) := by
  rw [isUnilateralFrame_iff_exists_unilateralBasic T hT L hComm w]
  constructor
  · rintro ⟨N, hN, hSim⟩
    exact ⟨N, ⟨hN, hSim⟩, fun N' ⟨_, hSim'⟩ ↦ eq_of_areSimilar_unilateralBasic_right hSim' hSim⟩
  · rintro ⟨N, h, _⟩; exact ⟨N, h⟩

/-- A tuple $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ with $T L = L T$ is a unilateral
Parseval-tuple if and only if it is unitarily equivalent to a unilateral basic tuple. -/
theorem isUnilateralParseval_iff_exists_unilateralBasic
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : I → H) :
    IsUnilateralParseval T hT L w ↔
      ∃ N : ClosedSubmodule ℂ (L2HardSeq I), ∃ hN : IsUnilateralBasicSubspace N,
        AreUnitarilyEquivalent T L w (unilateralBasicShift N hN) (unilateralBasicCompression N)
          (unilateralBasicGen N) := by
  constructor
  · intro hp
    have hf : IsUnilateralFrame T hT L w :=
      isUnilateralFrame_iff.mpr ⟨1, 1, isParsevalFrame_iff.mp (isUnilateralParseval_iff.mp hp)⟩
    obtain ⟨N, hN, hSim⟩ :=
      (isUnilateralFrame_iff_exists_unilateralBasic T hT L hComm w).mp hf
    exact ⟨N, hN, hSim.areUnitarilyEquivalent_of_isUnilateralParseval hp hN.isUnilateralParseval⟩
  · rintro ⟨N, hN, hUnit⟩
    exact (hUnit.isUnilateralParseval_iff (hT₁ := hT)
      (hT₂ := isUnit_unilateralBasicShift N hN)).mpr hN.isUnilateralParseval

private lemma unilateralOrbit_bilateralShift_pointwiseShift {K ι : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ K) (p : ℤ × ℕ × ι) :
    unilateralOrbit (bilateralShift (K := VectorHardy.HardySpace K)) isUnit_bilateralShift
        (pointwiseShift (K := K)) (fun r ↦ constHardyCircleLp (b r)) p =
      pointwiseShiftHilbertBasis b p := by
  rcases p with ⟨k, j, i⟩
  have hbas := pointwiseShiftHilbertBasis_apply b k j i
  rw [unilateralOrbit_apply, zpowCLM_bilateralShift_eq_bilateralShiftPow]
  exact hbas.symm

private lemma isUnilateralRiesz_ambient (I : Type*) :
    IsUnilateralRiesz
      (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
      isUnit_bilateralShift (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))
      (fun i ↦ constHardyCircleLp (seqBasis I i)) := by
  rw [isUnilateralRiesz_iff]
  have horb := unilateralOrbit_bilateralShift_pointwiseShift (seqBasis I)
  have hrb := (pointwiseShiftHilbertBasis (seqBasis I)).isRieszBasis
  refine ⟨1, 1, isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
    ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩, ?_⟩⟩
  · rw [Finset.sum_congr rfl fun p _ ↦ congrArg (c p • ·) (horb p)]
    exact (isRieszSequence_iff_finset.mp (isRieszBasis_iff.mp hrb).1).2.2 s c
  · have hrange :
        Set.range (unilateralOrbit
          (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
          isUnit_bilateralShift (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))
          (fun i ↦ constHardyCircleLp (seqBasis I i))) =
          Set.range (pointwiseShiftHilbertBasis (seqBasis I)) :=
      Set.ext fun x ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨p, (horb p).symm.trans hp⟩,
        fun ⟨p, hp⟩ ↦ ⟨p, (horb p).trans hp⟩⟩
    rw [hrange]
    exact (isRieszBasis_iff.mp hrb).2

/-- A tuple $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ with $T L = L T$ is a unilateral
Riesz-tuple if and only if it is similar to $(L^2(\mathbb{T}, H^2_{\ell^2(I)}), U, \widehat{S},
\{\varepsilon_i\}_{i \in I})$. -/
theorem isUnilateralRiesz_iff_areSimilar_ambient
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hComm : Commute T L) (w : I → H) :
    IsUnilateralRiesz T hT L w ↔
      AreSimilar T L w
        (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : I ↦ ℂ) 2)))
        (pointwiseShift (K := lp (fun _ : I ↦ ℂ) 2))
        (fun i ↦ constHardyCircleLp (seqBasis I i)) := by
  constructor
  · intro hr
    obtain ⟨A, B, hrb⟩ := isUnilateralRiesz_iff.mp hr
    obtain ⟨hrseq, _⟩ := isRieszBasis_iff.mp hrb
    obtain ⟨hA, _, _⟩ := isRieszSequence_iff.mp hrseq
    have hframe : IsHilbertFrame ℂ (unilateralOrbit T hT L w) A B := hrb.isHilbertFrame
    have hb : IsUnilateralBessel T hT L w :=
      isUnilateralBessel_iff.mpr ⟨B, hrseq.isBesselFamily⟩
    let C := unilateralSynthesisCLM hb
    have hker : LinearMap.ker C.toLinearMap = ⊥ := by
      rw [eq_bot_iff]; intro f hf
      have hlow :=
        hrseq.le_norm_synthesisCLM_sq ((pointwiseShiftHilbertBasis (seqBasis I)).repr f)
      rw [← unilateralSynthesisCLM_eq_synthesisCLM hb hrseq.isBesselFamily f,
        show C f = 0 from hf, norm_zero, zero_pow (by decide),
        LinearIsometryEquiv.norm_map] at hlow
      rw [Submodule.mem_bot]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hlow hA) (sq_nonneg _)))
    have hsurj : LinearMap.range C.toLinearMap = ⊤ := by
      rw [eq_top_iff]; intro y _
      let d := hframe.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM y
      refine ⟨(pointwiseShiftHilbertBasis (seqBasis I)).repr.symm d, ?_⟩
      change unilateralSynthesisCLM hb ((pointwiseShiftHilbertBasis (seqBasis I)).repr.symm d) = y
      rw [unilateralSynthesisCLM_eq_synthesisCLM hb hframe.isBesselFamily,
        LinearIsometryEquiv.apply_symm_apply]
      exact hframe.synthesisCLM_dualFamily_analysisCLM y
    let Φ : L2HardSeq I ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective C hker hsurj
    have hΦ_apply : ∀ x : L2HardSeq I, Φ x = C x := fun _ ↦ rfl
    refine AreSimilar.symm (areSimilar_iff.mpr ⟨Φ, fun i ↦ ?_, ?_, ?_⟩)
    · exact (hΦ_apply _).trans (unilateralSynthesisCLM_constHardyCircleLp hb i)
    · apply ContinuousLinearMap.ext; intro x
      exact (congrArg T (hΦ_apply x)).trans
        ((congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M x)
            (comp_bilateralShift_unilateralSynthesisCLM hb)).trans
          (hΦ_apply _).symm)
    · apply ContinuousLinearMap.ext; intro x
      exact (congrArg L (hΦ_apply x)).trans
        ((congrArg (fun M : L2HardSeq I →L[ℂ] H ↦ M x)
            (comp_pointwiseShift_unilateralSynthesisCLM hComm hb)).trans
          (hΦ_apply _).symm)
  · intro hSim
    exact (hSim.isUnilateralRiesz_iff (hT₁ := hT) (hT₂ := isUnit_bilateralShift)).mpr
      (isUnilateralRiesz_ambient I)

end UnilateralCharacterization

end Papers.arxiv_2206_11660
