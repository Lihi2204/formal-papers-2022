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

public import Papers.arxiv_2206_11660.BilateralCharacterization

/-!
# Multiplicity-One Bilateral Scalar Model on `L²(𝕋²)`

Formalizes the scalar-multiplicity ($|I| = 1$) bilateral basic-tuple model on
$L^2(\mathbb{T}^2)$ and Corollary 3.10 (`\label{cor:bilateral 1generator}`, L661–663) of
Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits of two operators that commute*
(`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.L2TorusScalar`,
  `Papers.arxiv_2206_11660.IsBilateralBasicSubspaceScalar`,
  `Papers.arxiv_2206_11660.scalarBilateralBasicShift₀`,
  `Papers.arxiv_2206_11660.scalarBilateralBasicShift₁`,
  `Papers.arxiv_2206_11660.scalarBilateralBasicGen`: scalar bilateral basic subspaces and
  tuples on $L^2(\mathbb{T}^2)$.
* `Papers.arxiv_2206_11660.scalarTorusEquiv`: canonical linear isometric equivalence
  $L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,1)) \simeq_{\ell i} L^2(\mathbb{T}^2)$.
* `Papers.arxiv_2206_11660.IsBilateralBasicSubspaceScalar.isBilateralParseval`,
  `Papers.arxiv_2206_11660.eq_of_isBilateralBasicSubspaceScalar_areSimilar`: Parseval property
  and uniqueness of similar scalar bilateral basic subspaces.
* `Papers.arxiv_2206_11660.isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar`,
  `isBilateralFrame_single_iff_existsUnique_isBilateralBasicSubspaceScalar`: single-generator
  bilateral frame-tuple characterization.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`,
  L658–663): `L2TorusScalar`, `IsBilateralBasicSubspaceScalar`, `scalarBilateralBasicShift₀`,
  `scalarBilateralBasicShift₁`, `scalarBilateralBasicGen`, `scalarTorusEquiv`,
  `isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar`,
  `isBilateralFrame_single_iff_existsUnique_isBilateralBasicSubspaceScalar`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace UnitAddTorus
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Scalar Ambient Space and Basic Tuples on `L²(𝕋²)` -/

section BilateralScalarModel

/-- Scalar ambient space $L^2(\mathbb{T}^2)$ for single-generator bilateral basic tuples. -/
abbrev L2TorusScalar : Type _ :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- A closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}^2)$ defines a scalar bilateral basic
tuple (`\label{cor:bilateral 1generator}`, L661–663) iff it reduces both coordinate bilateral
shifts $U_1$ and $U_2$. -/
def IsBilateralBasicSubspaceScalar (N : ClosedSubmodule ℂ L2TorusScalar) : Prop :=
  N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 0 : Module.End ℂ _) ∧
    N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 1 : Module.End ℂ _)

theorem isBilateralBasicSubspaceScalar_def (N : ClosedSubmodule ℂ L2TorusScalar) :
    IsBilateralBasicSubspaceScalar N =
      (N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 0 : Module.End ℂ _) ∧
        N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 1 : Module.End ℂ _)) := by
  rfl

@[simp, grind =]
theorem isBilateralBasicSubspaceScalar_iff (N : ClosedSubmodule ℂ L2TorusScalar) :
    IsBilateralBasicSubspaceScalar N ↔
      N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 0 : Module.End ℂ _) ∧
        N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 1 : Module.End ℂ _) :=
  Iff.rfl

/-- A scalar bilateral basic subspace reduces the first coordinate shift $U_1$. -/
theorem IsBilateralBasicSubspaceScalar.isReducing₀ {N : ClosedSubmodule ℂ L2TorusScalar}
    (hN : IsBilateralBasicSubspaceScalar N) :
    N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 0 : Module.End ℂ _) :=
  hN.1

/-- A scalar bilateral basic subspace reduces the second coordinate shift $U_2$. -/
theorem IsBilateralBasicSubspaceScalar.isReducing₁ {N : ClosedSubmodule ℂ L2TorusScalar}
    (hN : IsBilateralBasicSubspaceScalar N) :
    N.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) 1 : Module.End ℂ _) :=
  hN.2

/-- Restriction $U_1|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$ on a scalar bilateral basic
subspace $\mathcal{N} \subseteq L^2(\mathbb{T}^2)$. -/
def scalarBilateralBasicShift₀ (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) : N →L[ℂ] N :=
  restrictClosed N (torusShift (d := Fin 2) (K := ℂ) 0)
    fun _ hx ↦ (isBilateralBasicSubspaceScalar_iff N).mp hN |>.1.mem_invtSubmodule hx

theorem scalarBilateralBasicShift₀_def (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) :
    scalarBilateralBasicShift₀ N hN =
      restrictClosed N (torusShift (d := Fin 2) (K := ℂ) 0)
        fun _ hx ↦ hN.isReducing₀.mem_invtSubmodule hx := by
  rfl

@[simp, grind =]
theorem coe_scalarBilateralBasicShift₀_apply (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) (x : N) :
    (scalarBilateralBasicShift₀ N hN x : L2TorusScalar) =
      torusShift (d := Fin 2) (K := ℂ) 0 (x : L2TorusScalar) := by
  rw [scalarBilateralBasicShift₀_def, coe_restrictClosed_apply]

/-- Restriction $U_2|_{\mathcal{N}} : \mathcal{N} \to \mathcal{N}$ on a scalar bilateral basic
subspace $\mathcal{N} \subseteq L^2(\mathbb{T}^2)$. -/
def scalarBilateralBasicShift₁ (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) : N →L[ℂ] N :=
  restrictClosed N (torusShift (d := Fin 2) (K := ℂ) 1)
    fun _ hx ↦ (isBilateralBasicSubspaceScalar_iff N).mp hN |>.2.mem_invtSubmodule hx

theorem scalarBilateralBasicShift₁_def (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) :
    scalarBilateralBasicShift₁ N hN =
      restrictClosed N (torusShift (d := Fin 2) (K := ℂ) 1)
        fun _ hx ↦ hN.isReducing₁.mem_invtSubmodule hx := by
  rfl

@[simp, grind =]
theorem coe_scalarBilateralBasicShift₁_apply (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) (x : N) :
    (scalarBilateralBasicShift₁ N hN x : L2TorusScalar) =
      torusShift (d := Fin 2) (K := ℂ) 1 (x : L2TorusScalar) := by
  rw [scalarBilateralBasicShift₁_def, coe_restrictClosed_apply]

/-- The scalar restriction $U_1|_{\mathcal{N}}$ is boundedly invertible. -/
theorem isUnit_scalarBilateralBasicShift₀ (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) : IsUnit (scalarBilateralBasicShift₀ N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing₀
    (torusShift_comp_adjoint 0) (adjoint_comp_torusShift 0)

/-- The scalar restriction $U_2|_{\mathcal{N}}$ is boundedly invertible. -/
theorem isUnit_scalarBilateralBasicShift₁ (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) : IsUnit (scalarBilateralBasicShift₁ N hN) :=
  isUnit_restrictClosed_of_isReducing_unitary hN.isReducing₁
    (torusShift_comp_adjoint 1) (adjoint_comp_torusShift 1)

/-- The scalar shift restrictions $U_1|_{\mathcal{N}}$ and $U_2|_{\mathcal{N}}$ commute. -/
theorem commute_scalarBilateralBasicShift (N : ClosedSubmodule ℂ L2TorusScalar)
    (hN : IsBilateralBasicSubspaceScalar N) :
    Commute (scalarBilateralBasicShift₀ N hN) (scalarBilateralBasicShift₁ N hN) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  change (scalarBilateralBasicShift₀ N hN (scalarBilateralBasicShift₁ N hN x) : L2TorusScalar) =
    (scalarBilateralBasicShift₁ N hN (scalarBilateralBasicShift₀ N hN x) : L2TorusScalar)
  rw [coe_scalarBilateralBasicShift₀_apply, coe_scalarBilateralBasicShift₁_apply,
    coe_scalarBilateralBasicShift₁_apply, coe_scalarBilateralBasicShift₀_apply]
  exact congrArg (fun T : L2TorusScalar →L[ℂ] L2TorusScalar ↦ T (x : L2TorusScalar))
    (commute_torusShift (d := Fin 2) (K := ℂ) 0 1).eq

/-- Scalar basic generator $P_{\mathcal{N}} 1 \in \mathcal{N}$
(`\label{cor:bilateral 1generator}`, L662). -/
def scalarBilateralBasicGen (N : ClosedSubmodule ℂ L2TorusScalar) : N :=
  N.toSubmodule.orthogonalProjectionOnto (constTorusLp (d := Fin 2) (1 : ℂ))

theorem scalarBilateralBasicGen_def (N : ClosedSubmodule ℂ L2TorusScalar) :
    scalarBilateralBasicGen N =
      N.toSubmodule.orthogonalProjectionOnto (constTorusLp (d := Fin 2) (1 : ℂ)) := by
  rfl

@[simp, grind =]
theorem coe_scalarBilateralBasicGen (N : ClosedSubmodule ℂ L2TorusScalar) :
    (scalarBilateralBasicGen N : L2TorusScalar) =
      N.toSubmodule.starProjection (constTorusLp (d := Fin 2) (1 : ℂ)) := by
  rfl

/-! ### 2. Canonical Isometric Equivalence `L²(𝕋², ℓ²(Fin 1)) ≃ₗᵢ[ℂ] L²(𝕋²)` -/

/-- Canonical linear isometric equivalence
$L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,1)) \simeq_{\ell i} L^2(\mathbb{T}^2)$. -/
def scalarTorusEquiv : L2TorusSeq (Fin 1) ≃ₗᵢ[ℂ] L2TorusScalar :=
  compLpEquiv (volume : Measure (UnitAddTorus (Fin 2))) (lpUniqueEquiv (Fin 1))

theorem scalarTorusEquiv_def :
    scalarTorusEquiv =
      compLpEquiv (volume : Measure (UnitAddTorus (Fin 2))) (lpUniqueEquiv (Fin 1)) := by
  rfl

@[simp, grind =]
theorem scalarTorusEquiv_apply (f : L2TorusSeq (Fin 1)) :
    scalarTorusEquiv f =
      ((lpUniqueEquiv (Fin 1) : lp (fun _ : Fin 1 ↦ ℂ) 2 →L[ℂ] ℂ).compLpL 2
        (volume : Measure (UnitAddTorus (Fin 2))) f) := by
  rw [scalarTorusEquiv_def, compLpEquiv_apply]

@[simp, grind =]
theorem scalarTorusEquiv_symm_apply (f : L2TorusScalar) :
    scalarTorusEquiv.symm f =
      (((lpUniqueEquiv (Fin 1)).symm : ℂ →L[ℂ] lp (fun _ : Fin 1 ↦ ℂ) 2).compLpL 2
        (volume : Measure (UnitAddTorus (Fin 2))) f) := by
  rw [scalarTorusEquiv_def, compLpEquiv_symm, compLpEquiv_apply]

/-- `scalarTorusEquiv` intertwines the coordinate bilateral shifts $U_k$ on
$L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,1))$ and $L^2(\mathbb{T}^2)$. -/
theorem scalarTorusEquiv_torusShift (k : Fin 2) (f : L2TorusSeq (Fin 1)) :
    scalarTorusEquiv (torusShift (d := Fin 2) k f) =
      torusShift (d := Fin 2) k (scalarTorusEquiv f) := by
  rw [scalarTorusEquiv_apply, scalarTorusEquiv_apply]
  apply Lp.ext
  filter_upwards [((lpUniqueEquiv (Fin 1) : lp (fun _ : Fin 1 ↦ ℂ) 2 →L[ℂ] ℂ).coeFn_compLpL
      (torusShift (d := Fin 2) k f)),
    torusShift_ae k f,
    torusShift_ae k ((lpUniqueEquiv (Fin 1) : lp (fun _ : Fin 1 ↦ ℂ) 2 →L[ℂ] ℂ).compLpL 2
      volume f),
    ((lpUniqueEquiv (Fin 1) : lp (fun _ : Fin 1 ↦ ℂ) 2 →L[ℂ] ℂ).coeFn_compLpL f)]
    with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- `scalarTorusEquiv` maps constant functions to constant functions. -/
theorem scalarTorusEquiv_constTorusLp (x : lp (fun _ : Fin 1 ↦ ℂ) 2) :
    scalarTorusEquiv (constTorusLp (d := Fin 2) x) =
      constTorusLp (d := Fin 2) (lpUniqueEquiv (Fin 1) x) := by
  rw [scalarTorusEquiv_apply]
  apply Lp.ext
  filter_upwards [((lpUniqueEquiv (Fin 1) : lp (fun _ : Fin 1 ↦ ℂ) 2 →L[ℂ] ℂ).coeFn_compLpL
      (constTorusLp (d := Fin 2) x)),
    coeFn_constTorusLp (d := Fin 2) x,
    coeFn_constTorusLp (d := Fin 2) (lpUniqueEquiv (Fin 1) x)] with z h1 h2 h3
  rw [h1, h2, h3]
  rfl

private lemma lpUniqueEquiv_seqBasis (i : Fin 1) :
    lpUniqueEquiv (Fin 1) (seqBasis (Fin 1) i) = 1 := by
  rw [seqBasis_apply, lpUniqueEquiv_apply, Unique.eq_default i, lp.single_apply_self]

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
      y ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ ↔ e.symm y ∈ N.toSubmoduleᗮ := by
    intro y
    rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · intro h u hu
      have heu := h (e u) ((ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hu)
      have hin := e.inner_map_map u (e.symm y)
      rw [e.apply_symm_apply] at hin
      exact hin.symm.trans heu
    · intro h v hv
      have hsym : e.symm v ∈ N.toSubmodule := (ClosedSubmodule.mem_mapEquiv_iff _ _ _).mp hv
      have hin := e.symm.inner_map_map v y
      exact hin.symm.trans (h (e.symm v) hsym)
  rw [Submodule.isReducing_iff, Submodule.isReducing_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨(Module.End.mem_invtSubmodule _).mpr fun x hx ↦ ?_,
    (Module.End.mem_invtSubmodule _).mpr fun x hx ↦ ?_⟩
  · have hA1 : A₂ (e x) ∈ N.mapEquiv e.toContinuousLinearEquiv :=
      h1 ((ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hx)
    rw [← hA x] at hA1
    exact (ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mp hA1
  · have hA1 : A₂ (e x) ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ :=
      h2 ((hmem_orth (e x)).mpr (by simpa using hx))
    rw [← hA x, hmem_orth, e.symm_apply_apply] at hA1
    exact hA1
  · have hx' : e.symm x ∈ N.toSubmodule := (ClosedSubmodule.mem_mapEquiv_iff _ _ _).mp hx
    have hAx := h1 hx'
    have hA2 : A₂ x = e (A₁ (e.symm x)) := by
      simpa [e.apply_symm_apply] using (hA (e.symm x)).symm
    change A₂ x ∈ N.mapEquiv e.toContinuousLinearEquiv
    rw [hA2]
    exact (ClosedSubmodule.mem_mapEquiv_iff' _ _ _).mpr hAx
  · have hAx := h2 ((hmem_orth x).mp hx)
    have hA2 : A₂ x = e (A₁ (e.symm x)) := by
      simpa [e.apply_symm_apply] using (hA (e.symm x)).symm
    change A₂ x ∈ (N.mapEquiv e.toContinuousLinearEquiv).toSubmoduleᗮ
    rw [hA2, hmem_orth, e.symm_apply_apply]
    exact hAx

/-- `scalarTorusEquiv` preserves the bilateral basic subspace property between
$L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,1))$ and $L^2(\mathbb{T}^2)$. -/
theorem isBilateralBasicSubspace_mapEquiv_iff (N : ClosedSubmodule ℂ (L2TorusSeq (Fin 1))) :
    IsBilateralBasicSubspaceScalar (N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv) ↔
      IsBilateralBasicSubspace N := by
  rw [isBilateralBasicSubspaceScalar_iff, isBilateralBasicSubspace_iff]
  exact and_congr
    (isReducing_mapEquiv_iff scalarTorusEquiv (scalarTorusEquiv_torusShift 0) N)
    (isReducing_mapEquiv_iff scalarTorusEquiv (scalarTorusEquiv_torusShift 1) N)

private lemma bilateralBasic_areUnitarilyEquivalent_scalar
    (N : ClosedSubmodule ℂ (L2TorusSeq (Fin 1))) (hN : IsBilateralBasicSubspace N) :
    AreUnitarilyEquivalent (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN)
      (bilateralBasicGen N)
      (scalarBilateralBasicShift₀ (N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv)
        ((isBilateralBasicSubspace_mapEquiv_iff N).mpr hN))
      (scalarBilateralBasicShift₁ (N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv)
        ((isBilateralBasicSubspace_mapEquiv_iff N).mpr hN))
      (fun _ : Fin 1 ↦
        scalarBilateralBasicGen (N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv)) := by
  let N' := N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
  let hN' : IsBilateralBasicSubspaceScalar N' :=
    (isBilateralBasicSubspace_mapEquiv_iff N).mpr hN
  let U : N ≃ₗᵢ[ℂ] N' := closedSubmoduleMapIsometry scalarTorusEquiv N
  refine areUnitarilyEquivalent_iff.mpr ⟨U, fun i ↦ ?_, ?_, ?_⟩
  · apply Subtype.ext
    have hL : (U (bilateralBasicGen N i) : L2TorusScalar) =
        scalarTorusEquiv (N.toSubmodule.starProjection (constTorusLp (seqBasis (Fin 1) i))) :=
      congrArg scalarTorusEquiv (coe_bilateralBasicGen_apply N i)
    have hR : (scalarBilateralBasicGen N' : L2TorusScalar) =
        N'.toSubmodule.starProjection (constTorusLp (d := Fin 2) (1 : ℂ)) :=
      coe_scalarBilateralBasicGen N'
    have hmap := Submodule.starProjection_map_apply scalarTorusEquiv N.toSubmodule
      (constTorusLp (d := Fin 2) (1 : ℂ))
    change (N'.toSubmodule).starProjection (constTorusLp (d := Fin 2) (1 : ℂ)) =
      scalarTorusEquiv (N.toSubmodule.starProjection
        (scalarTorusEquiv.symm (constTorusLp (d := Fin 2) (1 : ℂ)))) at hmap
    have hsym : scalarTorusEquiv.symm (constTorusLp (d := Fin 2) (1 : ℂ)) =
        constTorusLp (d := Fin 2) (seqBasis (Fin 1) i) := by
      apply scalarTorusEquiv.injective
      rw [scalarTorusEquiv.apply_symm_apply, scalarTorusEquiv_constTorusLp,
        lpUniqueEquiv_seqBasis]
    exact hL.trans (((congrArg (fun x ↦ scalarTorusEquiv (N.toSubmodule.starProjection x))
      hsym.symm).trans hmap.symm).trans hR.symm)
  · ext1 x
    apply Subtype.ext
    exact (coe_scalarBilateralBasicShift₀_apply N' hN' (U x)).trans
      ((scalarTorusEquiv_torusShift 0 (x : L2TorusSeq (Fin 1))).symm.trans
        (congrArg scalarTorusEquiv (coe_bilateralBasicShift₀_apply N hN x).symm))
  · ext1 x
    apply Subtype.ext
    exact (coe_scalarBilateralBasicShift₁_apply N' hN' (U x)).trans
      ((scalarTorusEquiv_torusShift 1 (x : L2TorusSeq (Fin 1))).symm.trans
        (congrArg scalarTorusEquiv (coe_bilateralBasicShift₁_apply N hN x).symm))

private lemma mapEquiv_scalarTorusEquiv_symm (N' : ClosedSubmodule ℂ L2TorusScalar) :
    (N'.mapEquiv scalarTorusEquiv.symm.toContinuousLinearEquiv).mapEquiv
      scalarTorusEquiv.toContinuousLinearEquiv = N' := by
  ext x
  simp

private lemma isBilateralParseval_congr_subspace
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar} (hEq : N₁ = N₂)
    (h₁ : IsBilateralBasicSubspaceScalar N₁) (h₂ : IsBilateralBasicSubspaceScalar N₂)
    (hp : IsBilateralParseval (scalarBilateralBasicShift₀ N₁ h₁)
      (isUnit_scalarBilateralBasicShift₀ N₁ h₁) (scalarBilateralBasicShift₁ N₁ h₁)
      (isUnit_scalarBilateralBasicShift₁ N₁ h₁) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₁)) :
    IsBilateralParseval (scalarBilateralBasicShift₀ N₂ h₂)
      (isUnit_scalarBilateralBasicShift₀ N₂ h₂) (scalarBilateralBasicShift₁ N₂ h₂)
      (isUnit_scalarBilateralBasicShift₁ N₂ h₂) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₂) := by
  subst hEq
  exact hp

private lemma areSimilar_scalar_congr_left
    {N₁ N₂ M₁ M₂ : ClosedSubmodule ℂ L2TorusScalar} (h₁ : N₁ = M₁) (h₂ : N₂ = M₂)
    (hN₁ : IsBilateralBasicSubspaceScalar N₁) (hN₂ : IsBilateralBasicSubspaceScalar N₂)
    (hM₁ : IsBilateralBasicSubspaceScalar M₁) (hM₂ : IsBilateralBasicSubspaceScalar M₂)
    (hSim : AreSimilar (scalarBilateralBasicShift₀ N₁ hN₁)
      (scalarBilateralBasicShift₁ N₁ hN₁) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₁)
      (scalarBilateralBasicShift₀ N₂ hN₂) (scalarBilateralBasicShift₁ N₂ hN₂)
      (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₂)) :
    AreSimilar (scalarBilateralBasicShift₀ M₁ hM₁)
      (scalarBilateralBasicShift₁ M₁ hM₁) (fun _ : Fin 1 ↦ scalarBilateralBasicGen M₁)
      (scalarBilateralBasicShift₀ M₂ hM₂) (scalarBilateralBasicShift₁ M₂ hM₂)
      (fun _ : Fin 1 ↦ scalarBilateralBasicGen M₂) := by
  subst h₁; subst h₂
  exact hSim

private lemma areSimilar_target_scalar_congr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T L : H →L[ℂ] H} {w : H} {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar} (hEq : N₁ = N₂)
    (h₁ : IsBilateralBasicSubspaceScalar N₁) (h₂ : IsBilateralBasicSubspaceScalar N₂)
    (hSim : AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarBilateralBasicShift₀ N₁ h₁)
      (scalarBilateralBasicShift₁ N₁ h₁) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₁)) :
    AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarBilateralBasicShift₀ N₂ h₂)
      (scalarBilateralBasicShift₁ N₂ h₂) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₂) := by
  subst hEq
  exact hSim

/-! ### 3. Scalar Bilateral Parseval, Similarity Rigidity, and Characterization -/

/-- Every scalar bilateral basic tuple on $L^2(\mathbb{T}^2)$ is a bilateral Parseval-tuple. -/
theorem IsBilateralBasicSubspaceScalar.isBilateralParseval
    {N' : ClosedSubmodule ℂ L2TorusScalar} (hN' : IsBilateralBasicSubspaceScalar N') :
    IsBilateralParseval (scalarBilateralBasicShift₀ N' hN')
      (isUnit_scalarBilateralBasicShift₀ N' hN') (scalarBilateralBasicShift₁ N' hN')
      (isUnit_scalarBilateralBasicShift₁ N' hN')
      (fun _ : Fin 1 ↦ scalarBilateralBasicGen N') := by
  let N : ClosedSubmodule ℂ (L2TorusSeq (Fin 1)) :=
    N'.mapEquiv scalarTorusEquiv.symm.toContinuousLinearEquiv
  have hNN' : N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv = N' :=
    mapEquiv_scalarTorusEquiv_symm N'
  have hN : IsBilateralBasicSubspace N := by
    rw [← isBilateralBasicSubspace_mapEquiv_iff, hNN']
    exact hN'
  have hUnit := bilateralBasic_areUnitarilyEquivalent_scalar N hN
  let M' := N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
  have hM' : IsBilateralBasicSubspaceScalar M' :=
    (isBilateralBasicSubspace_mapEquiv_iff N).mpr hN
  have hP : IsBilateralParseval (scalarBilateralBasicShift₀ M' hM')
      (isUnit_scalarBilateralBasicShift₀ M' hM') (scalarBilateralBasicShift₁ M' hM')
      (isUnit_scalarBilateralBasicShift₁ M' hM')
      (fun _ : Fin 1 ↦ scalarBilateralBasicGen M') :=
    (hUnit.isBilateralParseval_iff (hT₁ := isUnit_bilateralBasicShift₀ N hN)
      (hL₁ := isUnit_bilateralBasicShift₁ N hN)
      (hT₂ := isUnit_scalarBilateralBasicShift₀ M' hM')
      (hL₂ := isUnit_scalarBilateralBasicShift₁ M' hM')).mp hN.isBilateralParseval
  exact isBilateralParseval_congr_subspace hNN' hM' hN' hP

/-- Uniqueness of similar scalar bilateral basic subspaces of $L^2(\mathbb{T}^2)$. -/
theorem eq_of_isBilateralBasicSubspaceScalar_areSimilar
    {N₁' N₂' : ClosedSubmodule ℂ L2TorusScalar}
    (hN₁' : IsBilateralBasicSubspaceScalar N₁') (hN₂' : IsBilateralBasicSubspaceScalar N₂')
    (hSim : AreSimilar (scalarBilateralBasicShift₀ N₁' hN₁')
      (scalarBilateralBasicShift₁ N₁' hN₁') (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₁')
      (scalarBilateralBasicShift₀ N₂' hN₂') (scalarBilateralBasicShift₁ N₂' hN₂')
      (fun _ : Fin 1 ↦ scalarBilateralBasicGen N₂')) :
    N₁' = N₂' := by
  let N₁ : ClosedSubmodule ℂ (L2TorusSeq (Fin 1)) :=
    N₁'.mapEquiv scalarTorusEquiv.symm.toContinuousLinearEquiv
  let N₂ : ClosedSubmodule ℂ (L2TorusSeq (Fin 1)) :=
    N₂'.mapEquiv scalarTorusEquiv.symm.toContinuousLinearEquiv
  have h1 : N₁.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv = N₁' :=
    mapEquiv_scalarTorusEquiv_symm N₁'
  have h2 : N₂.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv = N₂' :=
    mapEquiv_scalarTorusEquiv_symm N₂'
  have hN₁ : IsBilateralBasicSubspace N₁ := by
    rw [← isBilateralBasicSubspace_mapEquiv_iff, h1]; exact hN₁'
  have hN₂ : IsBilateralBasicSubspace N₂ := by
    rw [← isBilateralBasicSubspace_mapEquiv_iff, h2]; exact hN₂'
  have hU₁ := (bilateralBasic_areUnitarilyEquivalent_scalar N₁ hN₁).areSimilar
  have hU₂ := (bilateralBasic_areUnitarilyEquivalent_scalar N₂ hN₂).areSimilar
  let M₁ := N₁.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
  let M₂ := N₂.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
  have hM₁ : IsBilateralBasicSubspaceScalar M₁ :=
    (isBilateralBasicSubspace_mapEquiv_iff N₁).mpr hN₁
  have hM₂ : IsBilateralBasicSubspaceScalar M₂ :=
    (isBilateralBasicSubspace_mapEquiv_iff N₂).mpr hN₂
  have hSimM := areSimilar_scalar_congr_left h1.symm h2.symm hN₁' hN₂' hM₁ hM₂ hSim
  have hSim₁₂ := hU₁.trans (hSimM.trans hU₂.symm)
  have heq := eq_of_isBilateralBasicSubspace_areSimilar hN₁ hN₂ hSim₁₂
  rw [← h1, ← h2, heq]

/-- **Corollary 3.10** (`\label{cor:bilateral 1generator}`, L661–663): for invertible commuting
operators $T, L \in \mathcal{B}(\mathcal{H})$ and a single generator $w \in \mathcal{H}$,
$(\mathcal{H}, T, L, w)$ is a bilateral frame-tuple iff there exists a reducing subspace
$\mathcal{N} \subseteq L^2(\mathbb{T}^2)$ for $U_1, U_2$ such that $(\mathcal{H}, T, L, w)$ is
similar to $(\mathcal{N}, U_1|_{\mathcal{N}}, U_2|_{\mathcal{N}}, P_{\mathcal{N}} 1)$. -/
theorem isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T L : H →L[ℂ] H} {hT : IsUnit T} {hL : IsUnit L} (hComm : Commute T L) {w : H} :
    IsBilateralFrame T hT L hL (fun _ : Fin 1 ↦ w) ↔
      ∃ (N : ClosedSubmodule ℂ L2TorusScalar) (hN : IsBilateralBasicSubspaceScalar N),
        AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarBilateralBasicShift₀ N hN)
          (scalarBilateralBasicShift₁ N hN) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N) := by
  rw [isBilateralFrame_iff_exists_isBilateralBasicSubspace hComm]
  constructor
  · rintro ⟨N, hN, hSim⟩
    let N' := N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
    have hN' : IsBilateralBasicSubspaceScalar N' :=
      (isBilateralBasicSubspace_mapEquiv_iff N).mpr hN
    have hU := (bilateralBasic_areUnitarilyEquivalent_scalar N hN).areSimilar
    exact ⟨N', hN', hSim.trans hU⟩
  · rintro ⟨N', hN', hSim⟩
    let N : ClosedSubmodule ℂ (L2TorusSeq (Fin 1)) :=
      N'.mapEquiv scalarTorusEquiv.symm.toContinuousLinearEquiv
    have hNN' : N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv = N' :=
      mapEquiv_scalarTorusEquiv_symm N'
    have hN : IsBilateralBasicSubspace N := by
      rw [← isBilateralBasicSubspace_mapEquiv_iff, hNN']
      exact hN'
    have hU := (bilateralBasic_areUnitarilyEquivalent_scalar N hN).areSimilar
    let M' := N.mapEquiv scalarTorusEquiv.toContinuousLinearEquiv
    have hM' : IsBilateralBasicSubspaceScalar M' :=
      (isBilateralBasicSubspace_mapEquiv_iff N).mpr hN
    have hSimM := areSimilar_target_scalar_congr hNN'.symm hN' hM' hSim
    exact ⟨N, hN, hSimM.trans hU.symm⟩

/-- Uniqueness-packaged single-generator bilateral frame characterization. -/
theorem isBilateralFrame_single_iff_existsUnique_isBilateralBasicSubspaceScalar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T L : H →L[ℂ] H} {hT : IsUnit T} {hL : IsUnit L} (hComm : Commute T L) {w : H} :
    IsBilateralFrame T hT L hL (fun _ : Fin 1 ↦ w) ↔
      ∃! N : ClosedSubmodule ℂ L2TorusScalar, ∃ hN : IsBilateralBasicSubspaceScalar N,
        AreSimilar T L (fun _ : Fin 1 ↦ w) (scalarBilateralBasicShift₀ N hN)
          (scalarBilateralBasicShift₁ N hN) (fun _ : Fin 1 ↦ scalarBilateralBasicGen N) := by
  rw [isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar hComm]
  refine ⟨fun ⟨N, hN, hSim⟩ ↦ ⟨N, ⟨hN, hSim⟩, fun N' ⟨hN', hSim'⟩ ↦ ?_⟩,
    fun ⟨N, ⟨hN, hSim⟩, _⟩ ↦ ⟨N, hN, hSim⟩⟩
  exact eq_of_isBilateralBasicSubspaceScalar_areSimilar hN' hN (hSim'.symm.trans hSim)

end BilateralScalarModel

end Papers.arxiv_2206_11660
