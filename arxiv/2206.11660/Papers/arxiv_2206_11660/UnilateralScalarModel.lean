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
# Multiplicity-One Scalar Model on `L²(𝕋, H²)`

Formalizes the scalar-multiplicity ($|I| = 1$) unilateral basic-tuple space $L^2(\mathbb{T}, H^2)$
and its canonical linear isometric equivalence with $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\;1)})$
from Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits of two operators that commute*
(`arXiv:2206.11660`, Section 3.2, L603–607), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2206_11660.L2Hardy`: scalar-multiplicity ambient space $L^2(\mathbb{T}, H^2)$.
* `Papers.arxiv_2206_11660.scalarPointwiseShift`: pointwise unilateral shift $\widehat{S}$ on
  $L^2(\mathbb{T}, H^2)$.
* `Papers.arxiv_2206_11660.IsUnilateralBasicSubspaceScalar`,
  `Papers.arxiv_2206_11660.scalarUnilateralBasicShift`,
  `Papers.arxiv_2206_11660.scalarUnilateralBasicCompression`,
  `Papers.arxiv_2206_11660.scalarUnilateralBasicGen`: scalar unilateral basic subspaces and
  basic tuples on $L^2(\mathbb{T}, H^2)$.
* `Papers.arxiv_2206_11660.scalarHardSeqEquiv` and intertwining lemmas: linear isometric
  equivalence $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\;1)}) \simeq_{\ell i}
  L^2(\mathbb{T}, H^2)$.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`, L603–607):
  `L2Hardy`, `scalarPointwiseShift`, `IsUnilateralBasicSubspaceScalar`,
  `scalarUnilateralBasicShift`, `scalarUnilateralBasicCompression`, `scalarUnilateralBasicGen`,
  `scalarHardSeqEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Scalar Ambient Space and Basic Tuples on `L²(𝕋, H²)` -/

section ScalarModel

/-- Scalar-multiplicity ambient space $L^2(\mathbb{T}, H^2)$. -/
abbrev L2Hardy := Lp HardySpace 2 (AddCircle.haarAddCircle (T := 1))

/-- Pointwise unilateral shift $(\widehat{S} f)(\lambda) = S(f(\lambda))$ on
$L^2(\mathbb{T}, H^2)$, where $S = \mathrm{toeplitz}(e_1)$ is the scalar Hardy shift. -/
def scalarPointwiseShift : L2Hardy →L[ℂ] L2Hardy :=
  (toeplitz (fourierLp (T := 1) ∞ 1)).compLpL 2 (AddCircle.haarAddCircle (T := 1))

theorem scalarPointwiseShift_def :
    scalarPointwiseShift =
      (toeplitz (fourierLp (T := 1) ∞ 1)).compLpL 2 (AddCircle.haarAddCircle (T := 1)) := by rfl

/-- Almost-everywhere evaluation of `scalarPointwiseShift`. -/
theorem scalarPointwiseShift_ae (f : L2Hardy) :
    (scalarPointwiseShift f : UnitAddCircle → HardySpace) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ toeplitz (fourierLp (T := 1) ∞ 1) (f t) :=
  (toeplitz (fourierLp (T := 1) ∞ 1)).coeFn_compLpL f

@[simp]
theorem norm_scalarPointwiseShift_apply (f : L2Hardy) : ‖scalarPointwiseShift f‖ = ‖f‖ := by
  have hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖scalarPointwiseShift f t‖ = ‖f t‖ := by
    filter_upwards [scalarPointwiseShift_ae f] with t ht
    have hnt := norm_toeplitz_fourierLp_natCast_apply 1 (f t)
    rw [Nat.cast_one] at hnt
    rw [ht, ← Submodule.norm_coe, hnt, Submodule.norm_coe]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

/-- `scalarPointwiseShift` is a linear isometry on $L^2(\mathbb{T}, H^2)$. -/
theorem isometry_scalarPointwiseShift : Isometry scalarPointwiseShift :=
  AddMonoidHomClass.isometry_of_norm _ norm_scalarPointwiseShift_apply

/-- The adjoint of `scalarPointwiseShift` acts pointwise via the scalar backward shift
`(toeplitz (fourierLp ∞ 1)).adjoint`. -/
theorem adjoint_scalarPointwiseShift :
    ContinuousLinearMap.adjoint scalarPointwiseShift =
      (ContinuousLinearMap.adjoint (toeplitz (fourierLp (T := 1) ∞ 1))).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards
    [(ContinuousLinearMap.adjoint (toeplitz (fourierLp (T := 1) ∞ 1))).coeFn_compLpL f,
      scalarPointwiseShift_ae g] with t hf hg
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_left]

/-- The bilateral shift commutes with `scalarPointwiseShift` on $L^2(\mathbb{T}, H^2)$. -/
theorem commute_bilateralShift_scalarPointwiseShift :
    Commute (bilateralShift (K := HardySpace)) scalarPointwiseShift := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  filter_upwards [bilateralShift_ae (scalarPointwiseShift f), scalarPointwiseShift_ae f,
    scalarPointwiseShift_ae (bilateralShift f), bilateralShift_ae f] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- A closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$ is a scalar unilateral basic
subspace if it is reducing for $U$ and invariant under $\widehat{S}^*$. -/
def IsUnilateralBasicSubspaceScalar (N : ClosedSubmodule ℂ L2Hardy) : Prop :=
  N.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) ∧
    ∀ f ∈ N, scalarPointwiseShift.adjoint f ∈ N

theorem isUnilateralBasicSubspaceScalar_def (N : ClosedSubmodule ℂ L2Hardy) :
    IsUnilateralBasicSubspaceScalar N =
      (N.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) ∧
        ∀ f ∈ N, scalarPointwiseShift.adjoint f ∈ N) := by rfl

@[simp, grind =]
theorem isUnilateralBasicSubspaceScalar_iff {N : ClosedSubmodule ℂ L2Hardy} :
    IsUnilateralBasicSubspaceScalar N ↔
      N.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) ∧
        ∀ f ∈ N, scalarPointwiseShift.adjoint f ∈ N :=
  Iff.rfl

/-- A scalar unilateral basic subspace is reducing for the bilateral shift $U$. -/
theorem IsUnilateralBasicSubspaceScalar.isReducing {N : ClosedSubmodule ℂ L2Hardy}
    (hN : IsUnilateralBasicSubspaceScalar N) :
    N.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) :=
  hN.1

/-- A scalar unilateral basic subspace is invariant under $\widehat{S}^*$. -/
theorem IsUnilateralBasicSubspaceScalar.adjoint_scalarPointwiseShift_mem
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N)
    {f : L2Hardy} (hf : f ∈ N) :
    scalarPointwiseShift.adjoint f ∈ N :=
  hN.2 f hf

/-- A scalar unilateral basic subspace is invariant under $U$. -/
theorem IsUnilateralBasicSubspaceScalar.bilateralShift_mem
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N)
    {f : L2Hardy} (hf : f ∈ N) :
    bilateralShift (K := HardySpace) f ∈ N :=
  hN.isReducing.mem_invtSubmodule hf

/-- A scalar unilateral basic subspace is invariant under $U^*$. -/
theorem IsUnilateralBasicSubspaceScalar.adjoint_bilateralShift_mem
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N)
    {f : L2Hardy} (hf : f ∈ N) :
    (bilateralShift (K := HardySpace)).adjoint f ∈ N :=
  (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hN.isReducing).2 hf

/-- The whole space $\top \subseteq L^2(\mathbb{T}, H^2)$ is a scalar unilateral basic
subspace. -/
theorem isUnilateralBasicSubspaceScalar_top :
    IsUnilateralBasicSubspaceScalar (⊤ : ClosedSubmodule ℂ L2Hardy) :=
  ⟨Submodule.isReducing_top, fun _ _ ↦ trivial⟩

/-- The trivial subspace $\bot \subseteq L^2(\mathbb{T}, H^2)$ is a scalar unilateral basic
subspace. -/
theorem isUnilateralBasicSubspaceScalar_bot :
    IsUnilateralBasicSubspaceScalar (⊥ : ClosedSubmodule ℂ L2Hardy) :=
  ⟨Submodule.isReducing_bot, fun f hf ↦ by
    rw [ClosedSubmodule.mem_bot] at hf ⊢; rw [hf, map_zero]⟩

/-- The restricted bilateral shift $U|_{\mathcal{N}}$ on a scalar unilateral basic subspace. -/
def scalarUnilateralBasicShift (N : ClosedSubmodule ℂ L2Hardy)
    (hN : IsUnilateralBasicSubspaceScalar N) : N →L[ℂ] N :=
  restrictClosed N (bilateralShift (K := HardySpace))
    (fun _ hx ↦ hN.isReducing.mem_invtSubmodule hx)

theorem scalarUnilateralBasicShift_def (N : ClosedSubmodule ℂ L2Hardy)
    (hN : IsUnilateralBasicSubspaceScalar N) :
    scalarUnilateralBasicShift N hN =
      restrictClosed N (bilateralShift (K := HardySpace))
        (fun _ hx ↦ hN.isReducing.mem_invtSubmodule hx) := by rfl

@[simp, grind =]
theorem coe_scalarUnilateralBasicShift_apply (N : ClosedSubmodule ℂ L2Hardy)
    (hN : IsUnilateralBasicSubspaceScalar N) (x : N) :
    (scalarUnilateralBasicShift N hN x : L2Hardy) =
      bilateralShift (K := HardySpace) (x : L2Hardy) :=
  coe_restrictClosed_apply N _ _ x

/-- The restricted bilateral shift $U|_{\mathcal{N}}$ on a scalar unilateral basic subspace is
invertible. -/
theorem isUnit_scalarUnilateralBasicShift (N : ClosedSubmodule ℂ L2Hardy)
    (hN : IsUnilateralBasicSubspaceScalar N) : IsUnit (scalarUnilateralBasicShift N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing
    bilateralShift_comp_adjoint adjoint_comp_bilateralShift

/-- The compression $P_{\mathcal{N}} \widehat{S}|_{\mathcal{N}}$ on a closed subspace
$\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$. -/
def scalarUnilateralBasicCompression (N : ClosedSubmodule ℂ L2Hardy) : N →L[ℂ] N :=
  compression N scalarPointwiseShift

theorem scalarUnilateralBasicCompression_def (N : ClosedSubmodule ℂ L2Hardy) :
    scalarUnilateralBasicCompression N = compression N scalarPointwiseShift := by rfl

@[simp, grind =]
theorem coe_scalarUnilateralBasicCompression_apply (N : ClosedSubmodule ℂ L2Hardy) (x : N) :
    (scalarUnilateralBasicCompression N x : L2Hardy) =
      N.toSubmodule.starProjection (scalarPointwiseShift (x : L2Hardy)) :=
  coe_compression_apply N _ x

/-- The projected constant-one generator $\varphi = P_{\mathcal{N}} 1$ in a scalar unilateral
basic subspace $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$. -/
def scalarUnilateralBasicGen (N : ClosedSubmodule ℂ L2Hardy) : N :=
  N.toSubmodule.orthogonalProjectionOnto (constCircleLp (hardyBasis 0))

theorem scalarUnilateralBasicGen_def (N : ClosedSubmodule ℂ L2Hardy) :
    scalarUnilateralBasicGen N =
      N.toSubmodule.orthogonalProjectionOnto (constCircleLp (hardyBasis 0)) := by rfl

@[simp, grind =]
theorem coe_scalarUnilateralBasicGen_apply (N : ClosedSubmodule ℂ L2Hardy) :
    (scalarUnilateralBasicGen N : L2Hardy) =
      N.toSubmodule.starProjection (constCircleLp (hardyBasis 0)) := by rfl

private lemma commute_restrictClosed_compression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : ClosedSubmodule ℂ E) {U S : E →L[ℂ] E}
    (hRed : N.toSubmodule.IsReducing U.toLinearMap) (hUS : Commute U S) :
    Commute (restrictClosed N U (fun _ hx ↦ hRed.mem_invtSubmodule hx)) (compression N S) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  have hcommU := Submodule.isReducing_coe_iff_commute_starProjection.mp hRed
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_restrictClosed_apply, coe_compression_apply,
    coe_compression_apply, coe_restrictClosed_apply]
  exact (congrArg (fun M : E →L[ℂ] E ↦ M (S x.1)) hcommU.eq.symm).trans
    (congrArg N.toSubmodule.starProjection (congrArg (fun M : E →L[ℂ] E ↦ M x.1) hUS.eq))

/-- On a scalar unilateral basic subspace $\mathcal{N}$, $U|_{\mathcal{N}}$ commutes with
$P_{\mathcal{N}} \widehat{S}|_{\mathcal{N}}$. -/
theorem commute_scalarUnilateralBasicShift_compression (N : ClosedSubmodule ℂ L2Hardy)
    (hN : IsUnilateralBasicSubspaceScalar N) :
    Commute (scalarUnilateralBasicShift N hN) (scalarUnilateralBasicCompression N) := by
  rw [scalarUnilateralBasicShift_def, scalarUnilateralBasicCompression_def]
  exact commute_restrictClosed_compression N hN.isReducing
    commute_bilateralShift_scalarPointwiseShift

end ScalarModel

/-! ### 2. Canonical Isometric Identification `L2HardSeq (Fin 1) ≃ₗᵢ[ℂ] L2Hardy` -/

section ScalarEquiv

private lemma mem_hardySubmodule_compLpEquiv_iff {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (e : K₁ ≃ₗᵢ[ℂ] K₂) (f : Lp K₁ 2 (AddCircle.haarAddCircle (T := 1))) :
    compLpEquiv (AddCircle.haarAddCircle (T := 1)) e f ∈ VectorHardy.hardySubmodule K₂ ↔
      f ∈ VectorHardy.hardySubmodule K₁ := by
  rw [mem_hardySubmodule_iff_forall_inner, mem_hardySubmodule_iff_forall_inner]
  have hinner : ∀ u : K₂,
      (innerSL ℂ u).compLpL 2 (AddCircle.haarAddCircle (T := 1))
          (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e f) =
        (innerSL ℂ (e.symm u)).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f := fun u ↦ by
    apply Lp.ext
    filter_upwards
      [(innerSL ℂ u).coeFn_compLpL (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e f),
        (e : K₁ →L[ℂ] K₂).coeFn_compLpL f, (innerSL ℂ (e.symm u)).coeFn_compLpL f] with t h1 h2 h3
    rw [h1, compLpEquiv_apply, h2, h3, innerSL_apply_apply, innerSL_apply_apply]
    change ⟪u, e (f t)⟫_ℂ = ⟪e.symm u, f t⟫_ℂ
    rw [← e.inner_map_map (e.symm u) (f t), e.apply_symm_apply]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hu := h (e u); rwa [hinner (e u), e.symm_apply_apply] at hu
  · rw [hinner u]; exact h (e.symm u)

private def vectorHardyMapEquiv {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (e : K₁ ≃ₗᵢ[ℂ] K₂) : VectorHardy.HardySpace K₁ ≃ₗᵢ[ℂ] VectorHardy.HardySpace K₂ where
  toFun f := ⟨compLpEquiv (AddCircle.haarAddCircle (T := 1)) e f,
    (mem_hardySubmodule_compLpEquiv_iff e f).mpr f.2⟩
  invFun g := ⟨compLpEquiv (AddCircle.haarAddCircle (T := 1)) e.symm g,
    (mem_hardySubmodule_compLpEquiv_iff e.symm g).mpr g.2⟩
  left_inv f := Subtype.ext <| by
    change compLpEquiv (AddCircle.haarAddCircle (T := 1)) e.symm
        (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e (f : Lp K₁ 2 _)) = (f : Lp K₁ 2 _)
    rw [← compLpEquiv_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv g := Subtype.ext <| by
    change compLpEquiv (AddCircle.haarAddCircle (T := 1)) e
        (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e.symm (g : Lp K₂ 2 _)) = (g : Lp K₂ 2 _)
    rw [← compLpEquiv_symm, LinearIsometryEquiv.apply_symm_apply]
  map_add' f₁ f₂ := Subtype.ext
    (map_add (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e) (f₁ : Lp K₁ 2 _) f₂)
  map_smul' c f := Subtype.ext
    (map_smul (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e) c (f : Lp K₁ 2 _))
  norm_map' f := (compLpEquiv (AddCircle.haarAddCircle (T := 1)) e).norm_map f.1

private def vectorHardyFinOneEquiv :
    VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2) ≃ₗᵢ[ℂ] HardySpace :=
  (vectorHardyMapEquiv (lpUniqueEquiv (Fin 1))).trans VectorHardy.hardySpaceComplexEquiv

/-- Canonical linear isometric equivalence `L2HardSeq (Fin 1) ≃ₗᵢ[ℂ] L2Hardy` identifying the
single-generator vector model $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\;1)})$ with the scalar
model $L^2(\mathbb{T}, H^2)$. -/
def scalarHardSeqEquiv : L2HardSeq (Fin 1) ≃ₗᵢ[ℂ] L2Hardy :=
  compLpEquiv (AddCircle.haarAddCircle (T := 1)) vectorHardyFinOneEquiv

/-- Fiberwise almost-everywhere action of `scalarHardSeqEquiv` via `lpUniqueEquiv (Fin 1)`. -/
theorem scalarHardSeqEquiv_ae (f : L2HardSeq (Fin 1)) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((scalarHardSeqEquiv f t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
        compLpEquiv (AddCircle.haarAddCircle (T := 1)) (lpUniqueEquiv (Fin 1))
          (f t : Lp (lp (fun _ : Fin 1 ↦ ℂ) 2) 2 (AddCircle.haarAddCircle (T := 1))) := by
  let φ : VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2) →L[ℂ] HardySpace :=
    vectorHardyFinOneEquiv
  filter_upwards [φ.coeFn_compLpL f] with t ht
  have hsf : scalarHardSeqEquiv f = φ.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f :=
    compLpEquiv_apply (AddCircle.haarAddCircle (T := 1)) vectorHardyFinOneEquiv f
  rw [hsf, ht]
  exact coe_hardySpaceComplexEquiv _

private lemma vectorHardyFinOneEquiv_hardyShift
    (f : VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) :
    vectorHardyFinOneEquiv (hardyShift f) =
      toeplitz (fourierLp (T := 1) ∞ 1) (vectorHardyFinOneEquiv f) := by
  dsimp only [vectorHardyFinOneEquiv, LinearIsometryEquiv.trans_apply]
  rw [← hardySpaceComplexEquiv_hardyShift]
  congr 1; apply Subtype.ext
  change compLpEquiv (AddCircle.haarAddCircle (T := 1)) (lpUniqueEquiv (Fin 1))
      (hardyShift f : Lp _ 2 _) =
    (hardyShift (vectorHardyMapEquiv (lpUniqueEquiv (Fin 1)) f) : Lp _ 2 _)
  rw [coe_hardyShift_apply, coe_hardyShift_apply,
    ← bilateralShift_def (K := lp (fun _ : Fin 1 ↦ ℂ) 2),
    ← bilateralShiftPow_one (K := lp (fun _ : Fin 1 ↦ ℂ) 2),
    compLpEquiv_bilateralShiftPow, bilateralShiftPow_one (K := ℂ), bilateralShift_def]
  rfl

private lemma vectorHardyFinOneEquiv_constHardyLp :
    vectorHardyFinOneEquiv (constHardyLp (seqBasis (Fin 1) 0)) = hardyBasis 0 := by
  dsimp only [vectorHardyFinOneEquiv, LinearIsometryEquiv.trans_apply]
  have h1 : vectorHardyMapEquiv (lpUniqueEquiv (Fin 1)) (constHardyLp (seqBasis (Fin 1) 0)) =
      constHardyLp (1 : ℂ) := by
    apply Subtype.ext
    change compLpEquiv (AddCircle.haarAddCircle (T := 1)) (lpUniqueEquiv (Fin 1))
        (constHardyLp (seqBasis (Fin 1) 0) : Lp _ 2 _) = (constHardyLp (1 : ℂ) : Lp _ 2 _)
    rw [coe_constHardyLp_apply, coe_constHardyLp_apply, compLpEquiv_constCircleLp,
      seqBasis_apply, lpUniqueEquiv_apply, show (default : Fin 1) = 0 from rfl,
      lp.single_apply_self]
  rw [h1, hardySpaceComplexEquiv_constHardyLp, one_smul]

/-- `scalarHardSeqEquiv` intertwines powers of the bilateral shift $U^k$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_bilateralShiftPow (k : ℤ) (f : L2HardSeq (Fin 1)) :
    scalarHardSeqEquiv
        (bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) k f) =
      bilateralShiftPow (K := HardySpace) k (scalarHardSeqEquiv f) :=
  compLpEquiv_bilateralShiftPow vectorHardyFinOneEquiv k f

/-- `scalarHardSeqEquiv` intertwines the bilateral shift $U$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_bilateralShift (f : L2HardSeq (Fin 1)) :
    scalarHardSeqEquiv
        (bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) f) =
      bilateralShift (K := HardySpace) (scalarHardSeqEquiv f) := by
  have hL : bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) 1 f =
      bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) f :=
    congrArg (fun T : L2HardSeq (Fin 1) →L[ℂ] L2HardSeq (Fin 1) ↦ T f) bilateralShiftPow_one
  have hR : bilateralShiftPow (K := HardySpace) 1 (scalarHardSeqEquiv f) =
      bilateralShift (K := HardySpace) (scalarHardSeqEquiv f) :=
    congrArg (fun T : L2Hardy →L[ℂ] L2Hardy ↦ T (scalarHardSeqEquiv f)) bilateralShiftPow_one
  exact (congrArg scalarHardSeqEquiv hL.symm).trans
    ((scalarHardSeqEquiv_bilateralShiftPow 1 f).trans hR)

/-- `scalarHardSeqEquiv` intertwines the pointwise unilateral shift $\widehat{S}$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_pointwiseShift (f : L2HardSeq (Fin 1)) :
    scalarHardSeqEquiv (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) f) =
      scalarPointwiseShift (scalarHardSeqEquiv f) := by
  apply Lp.ext
  let φ : VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2) →L[ℂ] HardySpace :=
    vectorHardyFinOneEquiv
  let ψ : VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2) →L[ℂ]
      VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2) := hardyShift
  let τ : HardySpace →L[ℂ] HardySpace := toeplitz (fourierLp (T := 1) ∞ 1)
  have hL : scalarHardSeqEquiv (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) f) =
      φ.compLpL 2 (AddCircle.haarAddCircle (T := 1))
        (ψ.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f) :=
    (compLpEquiv_apply (AddCircle.haarAddCircle (T := 1)) vectorHardyFinOneEquiv
      (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) f)).trans
      (congrArg (φ.compLpL 2 (AddCircle.haarAddCircle (T := 1)))
        (congrArg (fun T : L2HardSeq (Fin 1) →L[ℂ] L2HardSeq (Fin 1) ↦ T f)
          (pointwiseShift_def (K := lp (fun _ : Fin 1 ↦ ℂ) 2))))
  have hR : scalarPointwiseShift (scalarHardSeqEquiv f) =
      τ.compLpL 2 (AddCircle.haarAddCircle (T := 1))
        (φ.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f) :=
    congrArg (τ.compLpL 2 (AddCircle.haarAddCircle (T := 1)))
      (compLpEquiv_apply (AddCircle.haarAddCircle (T := 1)) vectorHardyFinOneEquiv f)
  filter_upwards [φ.coeFn_compLpL (ψ.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f),
    ψ.coeFn_compLpL f,
    τ.coeFn_compLpL (φ.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f),
    φ.coeFn_compLpL f] with t ht1 ht2 ht3 ht4
  have hL1 := congrArg (fun g : L2Hardy ↦ (g : UnitAddCircle → HardySpace) t) hL
  have hR1 := congrArg (fun g : L2Hardy ↦ (g : UnitAddCircle → HardySpace) t) hR
  exact hL1.trans ((ht1.trans (congrArg φ ht2)).trans
    ((vectorHardyFinOneEquiv_hardyShift (f t)).trans
      ((congrArg τ ht4).symm.trans (ht3.symm.trans hR1.symm))))

/-- `scalarHardSeqEquiv` sends the canonical constant vector $\varepsilon_0$ to the constant
function $1 \in L^2(\mathbb{T}, H^2)$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_constHardyCircleLp :
    scalarHardSeqEquiv (constHardyCircleLp (seqBasis (Fin 1) 0)) =
      constCircleLp (hardyBasis 0) := by
  have h0 := constHardyCircleLp_apply (K := lp (fun _ : Fin 1 ↦ ℂ) 2) (seqBasis (Fin 1) 0)
  have h1 := compLpEquiv_constCircleLp vectorHardyFinOneEquiv (constHardyLp (seqBasis (Fin 1) 0))
  exact (congrArg scalarHardSeqEquiv h0).trans
    (h1.trans (congrArg constCircleLp vectorHardyFinOneEquiv_constHardyLp))

private lemma linearIsometryEquiv_intertwine_adjoint {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {A₁ : E₁ →L[ℂ] E₁} {A₂ : E₂ →L[ℂ] E₂}
    (hA : ∀ x : E₁, e (A₁ x) = A₂ (e x)) (x : E₁) :
    e (A₁.adjoint x) = A₂.adjoint (e x) := by
  apply ext_inner_right ℂ fun y ↦ ?_
  calc ⟪e (A₁.adjoint x), y⟫_ℂ
      = ⟪e (A₁.adjoint x), e (e.symm y)⟫_ℂ := by rw [e.apply_symm_apply]
    _ = ⟪A₁.adjoint x, e.symm y⟫_ℂ := e.inner_map_map _ _
    _ = ⟪x, A₁ (e.symm y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A₁ (e.symm y) x
    _ = ⟪e x, e (A₁ (e.symm y))⟫_ℂ := (e.inner_map_map _ _).symm
    _ = ⟪e x, A₂ y⟫_ℂ := by rw [hA, e.apply_symm_apply]
    _ = ⟪A₂.adjoint (e x), y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left A₂ y (e x)).symm

/-- `scalarHardSeqEquiv` intertwines the adjoint $\widehat{S}^*$ of the pointwise shift. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_adjoint_pointwiseShift (f : L2HardSeq (Fin 1)) :
    scalarHardSeqEquiv ((pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2)).adjoint f) =
      scalarPointwiseShift.adjoint (scalarHardSeqEquiv f) :=
  linearIsometryEquiv_intertwine_adjoint scalarHardSeqEquiv
    scalarHardSeqEquiv_pointwiseShift f

private lemma linearIsometryEquiv_symm_intertwine {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {A₁ : E₁ → E₁} {A₂ : E₂ → E₂}
    (hA : ∀ x : E₁, e (A₁ x) = A₂ (e x)) (y : E₂) :
    e.symm (A₂ y) = A₁ (e.symm y) :=
  e.injective <| (e.apply_symm_apply (A₂ y)).trans
    ((congrArg A₂ (e.apply_symm_apply y)).symm.trans (hA (e.symm y)).symm)

/-- `scalarHardSeqEquiv.symm` intertwines powers of the bilateral shift $U^k$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_symm_bilateralShiftPow (k : ℤ) (f : L2Hardy) :
    scalarHardSeqEquiv.symm (bilateralShiftPow (K := HardySpace) k f) =
      bilateralShiftPow (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2)) k
        (scalarHardSeqEquiv.symm f) :=
  linearIsometryEquiv_symm_intertwine scalarHardSeqEquiv (scalarHardSeqEquiv_bilateralShiftPow k) f

/-- `scalarHardSeqEquiv.symm` intertwines the bilateral shift $U$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_symm_bilateralShift (f : L2Hardy) :
    scalarHardSeqEquiv.symm (bilateralShift (K := HardySpace) f) =
      bilateralShift (K := VectorHardy.HardySpace (lp (fun _ : Fin 1 ↦ ℂ) 2))
        (scalarHardSeqEquiv.symm f) :=
  linearIsometryEquiv_symm_intertwine scalarHardSeqEquiv scalarHardSeqEquiv_bilateralShift f

/-- `scalarHardSeqEquiv.symm` intertwines the pointwise unilateral shift $\widehat{S}$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_symm_scalarPointwiseShift (f : L2Hardy) :
    scalarHardSeqEquiv.symm (scalarPointwiseShift f) =
      pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2) (scalarHardSeqEquiv.symm f) :=
  linearIsometryEquiv_symm_intertwine scalarHardSeqEquiv scalarHardSeqEquiv_pointwiseShift f

/-- `scalarHardSeqEquiv.symm` intertwines the adjoint $\widehat{S}^*$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_symm_adjoint_scalarPointwiseShift (f : L2Hardy) :
    scalarHardSeqEquiv.symm (scalarPointwiseShift.adjoint f) =
      (pointwiseShift (K := lp (fun _ : Fin 1 ↦ ℂ) 2)).adjoint (scalarHardSeqEquiv.symm f) :=
  linearIsometryEquiv_symm_intertwine scalarHardSeqEquiv
    scalarHardSeqEquiv_adjoint_pointwiseShift f

/-- `scalarHardSeqEquiv.symm` sends the constant function $1 \in L^2(\mathbb{T}, H^2)$ to
$\varepsilon_0 \in L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\;1)})$. -/
@[simp, grind =]
theorem scalarHardSeqEquiv_symm_constCircleLp :
    scalarHardSeqEquiv.symm (constCircleLp (hardyBasis 0)) =
      constHardyCircleLp (seqBasis (Fin 1) 0) :=
  scalarHardSeqEquiv.symm_apply_eq.mpr scalarHardSeqEquiv_constHardyCircleLp.symm

end ScalarEquiv

end Papers.arxiv_2206_11660
