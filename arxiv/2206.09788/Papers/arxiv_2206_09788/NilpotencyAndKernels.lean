module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.RankOneHodgeFormulae

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Covector
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Nilpotency, Extremal Degree Squares, and Kernels of Galilean and Carrollian Hodge Stars

Formalization of Section 3.2 of Fecko (2024): nilpotency
`** = 0` for `0 < p < 1 + n` (`\eqref{iteratedvanishes}`), extremal degree squares and linear
isomorphisms (`p = 0`, `p = 1 + n`, footnote 8), pointwise and global `LinearMap.ker`
characterizations (`\eqref{starGalilei10}`, `\eqref{starCarroll10}`), and global smooth non-zero
kernel witnesses (`exists_ne_zero_hodgeStar_eq_zero`, `not_injective_hodgeStar`) for
`0 < p < 1 + n`.
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2206_09788

/-! ### 1. Injectivity of Spatial Euclidean Hodge Star and Temporal Wedge -/

section SpatialInjectivity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- The spatial Euclidean Hodge star `*̂` is injective on spatial `p`-forms (`p + q = n`). -/
theorem spatialHodgeStarAt_injective {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n) {β : V [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSpatialForm e β)
    (hstar : spatialHodgeStarAt e hpq β = 0) : β = 0 := by
  have h2 := congrArg (spatialHodgeStarAt e (add_comm q p ▸ hpq)) hstar
  rw [spatialHodgeStarAt_spatialHodgeStarAt e hpq hβ, spatialHodgeStarAt_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))

/-- A spatial `(n + 1)`-form on an `(n + 1)`-dimensional space vanishes identically. -/
theorem isSpatialForm_top_iff_eq_zero {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {β : V [⋀^Fin (n + 1)]→L[ℝ] ℝ} : IsSpatialForm e β ↔ β = 0 := by
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ hβ ▸ isSpatialForm_zero e⟩
  rw [eq_sum_spatialBasisWedge e hβ]
  have hc0 : ∀ c : Fin (n + 1) → Fin n, spatialBasisWedge e c = 0 := fun c ↦
    spatialBasisWedge_of_not_injective e fun hinj ↦ by
      have := Fintype.card_le_of_injective c hinj
      simp only [Fintype.card_fin] at this; omega
  simp [hc0]

end SpatialInjectivity

section SpatialWedgeInjectivity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Left exterior multiplication `β ↦ e⁰ ∧ β` is injective on spatial `k`-forms. -/
theorem wedgeCovector_zero_spatial_injective {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {β : V [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSpatialForm e β)
    (hwedge : ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) β = 0) :
    β = 0 := by
  ext v
  have h := DFunLike.congr_fun hwedge (Fin.cons (e 0) v)
  rwa [wedgeCovector_cons_zero e hβ] at h

end SpatialWedgeInjectivity

/-! ### 2. Nilpotency (`** = 0`) and Extremal Degree Squares (Section 3.2) -/

private lemma frameVolumeForm_eq_wedge_spatial {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    frameVolumeForm e =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVolumeForm e) := by
  ext w
  rw [spatialVolumeForm_def, wedgeCovector_zero_spatialBasisWedge, frameVolumeForm_apply,
    basisCovectorWedge_apply]
  congr 1; ext r s
  refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp [Matrix.of_apply, Basis.toMatrix_apply]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma zeroForm_eq_zero_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (β : W [⋀^Fin 0]→L[ℝ] ℝ) : β = 0 ↔ β Fin.elim0 = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext v; rw [Subsingleton.elim v Fin.elim0, h]; rfl⟩

section HodgeSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}

/-- `\eqref{iteratedvanishes}` (Galilean): `*_G ∘ *_G = 0` on `Ω^p(M)` (`0 < p < 1 + n`). -/
theorem GalileanManifold.hodgeStar_comp_hodgeStar_eq_zero {p q : ℕ}
    (G : GalileanManifold I M o) (hpq : p + q = n + 1) (hqp : q + p = n + 1 := add_comm p q ▸ hpq)
    (hp_pos : 0 < p) (hp_lt : p < n + 1) (α : SmoothForm I M ℝ p) :
    G.hodgeStar hqp (G.hodgeStar hpq α) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); subst hm
  rw [G.hodgeStar_eq_hodgeStarH hpq (by omega), G.hodgeStar_eq_hodgeStarH hqp (by omega)]
  ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  have h1 : (G.hodgeStarH hpq α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e (by omega : (k + 1) + m = n) (spatialPart e (α.1 x))) + 0 :=
    (G.hodgeStarH_apply_decomp (by omega : (k + 1) + m = n) hpq α x he
      (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
      (spatial_decomposition e (α.1 x))).trans (add_zero _).symm
  rw [G.hodgeStarH_apply_decomp (by omega : (m + 1) + k = n) hqp (G.hodgeStarH hpq α) x he
    (isSpatialForm_spatialHodgeStarAt e _ _) (isSpatialForm_zero e) h1,
    spatialHodgeStarAt_zero, ContinuousAlternatingMap.wedgeCovector_zero_right]; rfl

/-- `\eqref{iteratedvanishes}` (Carrollian): `*_C ∘ *_C = 0` on `Ω^p(M)` (`0 < p < 1 + n`). -/
theorem CarrollianManifold.hodgeStar_comp_hodgeStar_eq_zero {p q : ℕ}
    (C : CarrollianManifold I M o) (hpq : p + q = n + 1) (hqp : q + p = n + 1 := add_comm p q ▸ hpq)
    (hp_pos : 0 < p) (hp_lt : p < n + 1) (α : SmoothForm I M ℝ p) :
    C.hodgeStar hqp (C.hodgeStar hpq α) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); subst hm
  rw [C.hodgeStar_eq_hodgeStarH hpq (Nat.succ_ne_zero k),
    C.hodgeStar_eq_hodgeStarH hqp (Nat.succ_ne_zero m)]
  ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  have h1 : (C.hodgeStarH hpq α).1 x =
      spatialHodgeStarAt e (by omega : k + (m + 1) = n)
        (spatialMainInvolution (contractTemporal e (α.1 x))) :=
    C.hodgeStarH_apply_decomp (by omega : k + (m + 1) = n) hpq α x he
      (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
      (spatial_decomposition e (α.1 x))
  have h1' : (C.hodgeStarH hpq α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) + (C.hodgeStarH hpq α).1 x := by
    rw [ContinuousAlternatingMap.wedgeCovector_zero_right, zero_add]
  rw [C.hodgeStarH_apply_decomp (by omega : m + (k + 1) = n) hqp (C.hodgeStarH hpq α) x he
    (isSpatialForm_zero e) (by rw [h1]; exact isSpatialForm_spatialHodgeStarAt e _ _) h1',
    spatialMainInvolution_def, smul_zero, spatialHodgeStarAt_zero]; rfl

/-- Extremal degree square for `*_G` at `p = 0`: `*_G (*_G f) = f` (`f ∈ Ω^0(M)`). -/
theorem GalileanManifold.hodgeStar_comp_hodgeStar_zero (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ 0) :
    G.hodgeStar hqp (G.hodgeStar hpq α) = α := by
  rw [G.hodgeStar_eq_hodgeStarH hpq (Nat.zero_ne_add_one n), G.hodgeStar_eq_hodgeStarK hqp rfl]
  ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStarK_apply_at, G.hodgeStarKParam_top ((-1 : ℝ) ^ n) hqp _ x he,
    G.hodgeStarH_zero hpq α x, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    G.volumeFormAt_eq_of_adapted he, frameVolumeForm_apply_self, mul_one,
    ContinuousAlternatingMap.constOfIsEmpty_apply]
  exact congrArg (α.1 x) (Subsingleton.elim Fin.elim0 v)

/-- Extremal degree square for `*_G` at `p = 1 + n`: `*_G (*_G Ω) = Ω` (`Ω ∈ Ω^{1+n}(M)`). -/
theorem GalileanManifold.hodgeStar_comp_hodgeStar_top (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    G.hodgeStar hqp (G.hodgeStar hpq α) = α := by
  rw [G.hodgeStar_eq_hodgeStarK hpq rfl, G.hodgeStar_eq_hodgeStarH hqp (Nat.zero_ne_add_one n)]
  ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStarH_zero hqp _ x, G.hodgeStarK_apply_at,
    G.hodgeStarKParam_top ((-1 : ℝ) ^ n) hpq α x he,
    ContinuousAlternatingMap.constOfIsEmpty_apply, G.volumeFormAt_eq_of_adapted he]
  have hev := AlternatingMap.congr_fun
    (AlternatingMap.eq_smul_basis_det e (α.1 x).toAlternatingMap) v
  change α.1 x v = α.1 x e * e.det v at hev
  rw [hev, ContinuousAlternatingMap.smul_apply, smul_eq_mul, frameVolumeForm_apply,
    ← Basis.det_apply, mul_comm]

/-- Extremal degree square for `*_C` at `p = 0`: `*_C (*_C f) = (-1)^n • f` (`f ∈ Ω^0(M)`). -/
theorem CarrollianManifold.hodgeStar_comp_hodgeStar_zero (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ 0) :
    C.hodgeStar hqp (C.hodgeStar hpq α) = ((-1 : ℝ) ^ n) • α := by
  rw [C.hodgeStar_eq_hodgeStarK hpq rfl, C.hodgeStar_eq_hodgeStarH hqp (Nat.succ_ne_zero n)]
  ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  have hs_vol : IsSpatialForm e (spatialVolumeForm e) := by
    rw [spatialVolumeForm_def]; exact isSpatialForm_spatialBasisWedge e id
  rw [C.hodgeStarH_apply_at, C.hodgeStarHParam_apply_at, C.hodgeStarK_apply_at,
    C.hodgeStarKParam_zero 1 hpq α x, C.volumeFormAt_eq_of_adapted he,
    frameVolumeForm_eq_wedge_spatial e, hodgeLowerAt_smul,
    C.hodgeStarHParam_wedge_zero (-1) ((-1 : ℝ) ^ n) (add_zero n) he hs_vol,
    spatialHodgeStarAt_spatialVolumeForm]
  change (α.1 x Fin.elim0 * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ 0) * 1)) = (-1 : ℝ) ^ n * α.1 x v
  rw [congrArg (α.1 x) (Subsingleton.elim v Fin.elim0), pow_zero]; ring

/-- Extremal degree square for `*_C` at `p = 1 + n`: `*_C (*_C Ω) = (-1)^n • Ω`. -/
theorem CarrollianManifold.hodgeStar_comp_hodgeStar_top (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    C.hodgeStar hqp (C.hodgeStar hpq α) = ((-1 : ℝ) ^ n) • α := by
  rw [C.hodgeStar_eq_hodgeStarH hpq (Nat.succ_ne_zero n), C.hodgeStar_eq_hodgeStarK hqp rfl]
  ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  have hdet := AlternatingMap.eq_smul_basis_det e (α.1 x).toAlternatingMap
  have hev : α.1 x v = α.1 x e * e.det v := AlternatingMap.congr_fun hdet v
  have hα_eq : α.1 x = (α.1 x e) • frameVolumeForm e := by
    ext w
    have hw : α.1 x w = α.1 x e * e.det w := AlternatingMap.congr_fun hdet w
    rw [hw, ContinuousAlternatingMap.smul_apply, smul_eq_mul, frameVolumeForm_apply,
      ← Basis.det_apply]
  have hs_vol : IsSpatialForm e (spatialVolumeForm e) := by
    rw [spatialVolumeForm_def]; exact isSpatialForm_spatialBasisWedge e id
  rw [C.hodgeStarK_apply_at, C.hodgeStarKParam_zero 1 hqp (C.hodgeStarH hpq α) x,
    C.hodgeStarH_apply_at, C.hodgeStarHParam_apply_at, hα_eq, frameVolumeForm_eq_wedge_spatial e,
    hodgeLowerAt_smul, C.hodgeStarHParam_wedge_zero (-1) ((-1 : ℝ) ^ n) (add_zero n) he hs_vol,
    spatialHodgeStarAt_spatialVolumeForm, C.volumeFormAt_eq_of_adapted he]
  change (α.1 x e * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ 0) * 1)) * frameVolumeForm e v =
    (-1 : ℝ) ^ n * α.1 x v
  rw [frameVolumeForm_apply, ← Basis.det_apply, hev, pow_zero]; ring

/-! ### 3. Extremal Degree Linear Isomorphisms (Section 3.2, Footnote 8) -/

/-- In extremal degree `p = 0`, `*_G : Ω^0(M) →ₗ[ℝ] Ω^{1+n}(M)` is a linear isomorphism. -/
@[expose] def GalileanManifold.hodgeStarZeroEquiv (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) :
    SmoothForm I M ℝ 0 ≃ₗ[ℝ] SmoothForm I M ℝ (n + 1) where
  toLinearMap := G.hodgeStar hpq
  invFun := G.hodgeStar hqp
  left_inv := G.hodgeStar_comp_hodgeStar_zero hpq hqp
  right_inv := G.hodgeStar_comp_hodgeStar_top hqp hpq

@[simp] theorem GalileanManifold.hodgeStarZeroEquiv_apply (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ 0) :
    G.hodgeStarZeroEquiv hpq hqp α = G.hodgeStar hpq α := rfl

@[simp] theorem GalileanManifold.hodgeStarZeroEquiv_symm_apply (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (β : SmoothForm I M ℝ (n + 1)) :
    (G.hodgeStarZeroEquiv hpq hqp).symm β = G.hodgeStar hqp β := rfl

/-- In extremal degree `p = 1 + n`, `*_G : Ω^{1+n}(M) →ₗ[ℝ] Ω^0(M)` is a linear isomorphism. -/
@[expose] def GalileanManifold.hodgeStarTopEquiv (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) :
    SmoothForm I M ℝ (n + 1) ≃ₗ[ℝ] SmoothForm I M ℝ 0 where
  toLinearMap := G.hodgeStar hpq
  invFun := G.hodgeStar hqp
  left_inv := G.hodgeStar_comp_hodgeStar_top hpq hqp
  right_inv := G.hodgeStar_comp_hodgeStar_zero hqp hpq

@[simp] theorem GalileanManifold.hodgeStarTopEquiv_apply (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    G.hodgeStarTopEquiv hpq hqp α = G.hodgeStar hpq α := rfl

@[simp] theorem GalileanManifold.hodgeStarTopEquiv_symm_apply (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (β : SmoothForm I M ℝ 0) :
    (G.hodgeStarTopEquiv hpq hqp).symm β = G.hodgeStar hqp β := rfl

/-- In extremal degree `p = 0`, `*_C : Ω^0(M) →ₗ[ℝ] Ω^{1+n}(M)` is a linear isomorphism with
inverse `(-1)^n • *_C`. -/
@[expose] def CarrollianManifold.hodgeStarZeroEquiv (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) :
    SmoothForm I M ℝ 0 ≃ₗ[ℝ] SmoothForm I M ℝ (n + 1) where
  toLinearMap := C.hodgeStar hpq
  invFun := fun β ↦ ((-1 : ℝ) ^ n) • C.hodgeStar hqp β
  left_inv α := by
    change ((-1 : ℝ) ^ n) • C.hodgeStar hqp (C.hodgeStar hpq α) = α
    rw [C.hodgeStar_comp_hodgeStar_zero hpq hqp α, smul_smul, neg_one_pow_mul_self, one_smul]
  right_inv β := by
    change C.hodgeStar hpq (((-1 : ℝ) ^ n) • C.hodgeStar hqp β) = β
    rw [map_smul, C.hodgeStar_comp_hodgeStar_top hqp hpq β, smul_smul, neg_one_pow_mul_self,
      one_smul]

@[simp] theorem CarrollianManifold.hodgeStarZeroEquiv_apply (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ 0) :
    C.hodgeStarZeroEquiv hpq hqp α = C.hodgeStar hpq α := rfl

@[simp] theorem CarrollianManifold.hodgeStarZeroEquiv_symm_apply (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (hqp : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (β : SmoothForm I M ℝ (n + 1)) :
    (C.hodgeStarZeroEquiv hpq hqp).symm β = ((-1 : ℝ) ^ n) • C.hodgeStar hqp β := rfl

/-- In extremal degree `p = 1 + n`, `*_C : Ω^{1+n}(M) →ₗ[ℝ] Ω^0(M)` is a linear isomorphism with
inverse `(-1)^n • *_C`. -/
@[expose] def CarrollianManifold.hodgeStarTopEquiv (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) :
    SmoothForm I M ℝ (n + 1) ≃ₗ[ℝ] SmoothForm I M ℝ 0 where
  toLinearMap := C.hodgeStar hpq
  invFun := fun β ↦ ((-1 : ℝ) ^ n) • C.hodgeStar hqp β
  left_inv α := by
    change ((-1 : ℝ) ^ n) • C.hodgeStar hqp (C.hodgeStar hpq α) = α
    rw [C.hodgeStar_comp_hodgeStar_top hpq hqp α, smul_smul, neg_one_pow_mul_self, one_smul]
  right_inv β := by
    change C.hodgeStar hpq (((-1 : ℝ) ^ n) • C.hodgeStar hqp β) = β
    rw [map_smul, C.hodgeStar_comp_hodgeStar_zero hqp hpq β, smul_smul, neg_one_pow_mul_self,
      one_smul]

@[simp] theorem CarrollianManifold.hodgeStarTopEquiv_apply (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    C.hodgeStarTopEquiv hpq hqp α = C.hodgeStar hpq α := rfl

@[simp] theorem CarrollianManifold.hodgeStarTopEquiv_symm_apply (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (hqp : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (β : SmoothForm I M ℝ 0) :
    (C.hodgeStarTopEquiv hpq hqp).symm β = ((-1 : ℝ) ^ n) • C.hodgeStar hqp β := rfl

/-! ### 4. Kernel Characterizations (`\eqref{starGalilei10}`, `\eqref{starCarroll10}`) -/

private lemma xi_apply_eq_dual_zero (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) (u : TangentSpace I x) :
    G.xi.1 x ![u] = continuousDualBasis e 0 u := by
  rw [← covectorOfOneForm_apply, ← e.sum_repr u, map_sum, Finset.sum_eq_single 0]
  · simp [he.2.1 0]
  · intro a _ ha0; simp [he.2.1 a, ha0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma spatialPart_eq_zero_iff_vanish_ker_xi {k : ℕ} (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (β : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    spatialPart e β = 0 ↔
      ∀ v : Fin (k + 1) → TangentSpace I x, (∀ i, G.xi.1 x ![v i] = 0) → β v = 0 := by
  constructor
  · intro hsp v hv
    have hdecomp := spatial_decomposition e β
    rw [hsp, add_zero] at hdecomp
    rw [hdecomp, ContinuousAlternatingMap.wedgeCovector_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← xi_apply_eq_dual_zero G he (v i), hv i, zero_smul, smul_zero]
  · intro hvan
    rw [eq_sum_spatialBasisWedge e (isSpatialForm_spatialPart e β)]
    have hcoeff (c : Fin (k + 1) → Fin n) : spatialPart e β (e ∘ Fin.succ ∘ c) = 0 := by
      rw [spatialPart_def, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.wedgeCovector_apply, hvan (e ∘ Fin.succ ∘ c) fun i ↦ by
          simp [he.2.1 (c i).succ, Fin.succ_ne_zero], zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [Basis.repr_self, Fin.succ_ne_zero]
    simp [hcoeff]

/-- `\eqref{starGalilei10}`: for `0 < p < 1 + n` (`p = k + 1`), `(*_G α)_x = 0` in an adapted
basis `e` iff the spatial part `r̂_x = 0` (`α_x = e⁰ ∧ ŝ_x`). -/
theorem GalileanManifold.hodgeStar_apply_eq_zero_iff {k q' : ℕ} (G : GalileanManifold I M o)
    (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStar hpq α).1 x = 0 ↔ spatialPart e (α.1 x) = 0 := by
  rw [G.hodgeStar_eq_hodgeStarH hpq (by omega), G.hodgeStarH_apply_decomp hk hpq α x he
    (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
    (spatial_decomposition e (α.1 x))]
  refine ⟨fun h ↦ spatialHodgeStarAt_injective e hk (isSpatialForm_spatialPart e (α.1 x))
    (wedgeCovector_zero_spatial_injective e (isSpatialForm_spatialHodgeStarAt e hk _) h),
    fun hr ↦ by rw [hr, spatialHodgeStarAt_zero, ContinuousAlternatingMap.wedgeCovector_zero_right]⟩

/-- `\eqref{starGalilei10}` (wedge form): for `0 < p < 1 + n`, `(*_G α)_x = 0` iff
`α_x = e⁰ ∧ ŝ_x` for a spatial `k`-form `ŝ_x`. -/
theorem GalileanManifold.hodgeStar_apply_eq_zero_iff_wedge {k q' : ℕ} (G : GalileanManifold I M o)
    (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStar hpq α).1 x = 0 ↔
      ∃ sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSpatialForm e sHat ∧
        α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat := by
  rw [G.hodgeStar_apply_eq_zero_iff hk hpq α x he]
  refine ⟨fun hr ↦ ⟨contractTemporal e (α.1 x), isSpatialForm_contractTemporal e (α.1 x),
    by conv_lhs => rw [spatial_decomposition e (α.1 x), hr, add_zero]⟩, fun ⟨_, hs, hα⟩ ↦
      (spatial_decomposition_unique e hs (isSpatialForm_zero e) (by rw [hα, add_zero])).2.symm⟩

/-- At `p = 0`, `(*_G α)_x = 0` if and only if `α_x = 0`. -/
theorem GalileanManifold.hodgeStar_zero_apply_eq_zero_iff (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ 0) (x : M) :
    (G.hodgeStar hpq α).1 x = 0 ↔ α.1 x = 0 := by
  rw [G.hodgeStar_zero hpq α x, smul_eq_zero, or_iff_left (G.volumeFormAt_ne_zero x),
    ← zeroForm_eq_zero_iff]

/-- `*_G` is injective in extremal degree `p = 0`. -/
theorem GalileanManifold.hodgeStar_injective_zero (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) : Function.Injective (G.hodgeStar hpq) :=
  (G.hodgeStarZeroEquiv hpq).injective

/-- At `p = 0`, `*_G α = 0` if and only if `α = 0`. -/
theorem GalileanManifold.hodgeStar_zero_eq_zero_iff (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ 0) :
    G.hodgeStar hpq α = 0 ↔ α = 0 := map_eq_zero_iff _ (G.hodgeStar_injective_zero hpq)

/-- In extremal degree `p = 0`, `ker *_G = ⊥`. -/
theorem GalileanManifold.ker_hodgeStar_zero (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) : LinearMap.ker (G.hodgeStar hpq) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (G.hodgeStar_injective_zero hpq)

/-- At `p = 1 + n`, `(*_G α)_x = 0` if and only if `α_x = 0`. -/
theorem GalileanManifold.hodgeStar_top_apply_eq_zero_iff (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) (x : M) :
    (G.hodgeStar hpq α).1 x = 0 ↔ α.1 x = 0 := by
  obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStar_top hpq α x he]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext; simp [h]⟩
  have he0 : α.1 x e = 0 := by
    simpa [ContinuousAlternatingMap.constOfIsEmpty_apply] using DFunLike.congr_fun h Fin.elim0
  ext v
  exact (AlternatingMap.congr_fun (AlternatingMap.eq_smul_basis_det e
    (α.1 x).toAlternatingMap) v).trans (by change α.1 x e * e.det v = 0; rw [he0, zero_mul])

/-- `*_G` is injective in extremal degree `p = 1 + n`. -/
theorem GalileanManifold.hodgeStar_injective_top (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) : Function.Injective (G.hodgeStar hpq) :=
  (G.hodgeStarTopEquiv hpq).injective

/-- At `p = 1 + n`, `*_G α = 0` if and only if `α = 0`. -/
theorem GalileanManifold.hodgeStar_top_eq_zero_iff (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    G.hodgeStar hpq α = 0 ↔ α = 0 := map_eq_zero_iff _ (G.hodgeStar_injective_top hpq)

/-- In extremal degree `p = 1 + n`, `ker *_G = ⊥`. -/
theorem GalileanManifold.ker_hodgeStar_top (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) : LinearMap.ker (G.hodgeStar hpq) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (G.hodgeStar_injective_top hpq)

/-- Global kernel characterization of `*_G` (`\eqref{starGalilei10}`) for `0 < p < 1 + n`:
`α ∈ ker *_G` iff `α` vanishes on every `p`-tuple of vectors in `ker ξ`. -/
theorem GalileanManifold.mem_ker_hodgeStar_iff {p q : ℕ} (G : GalileanManifold I M o)
    (hpq : p + q = n + 1) (hp_pos : 0 < p) (hp_lt : p < n + 1) (α : SmoothForm I M ℝ p) :
    α ∈ LinearMap.ker (G.hodgeStar hpq) ↔
      ∀ (x : M) (v : Fin p → TangentSpace I x), (∀ i, G.xi.1 x ![v i] = 0) → α.1 x v = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); subst hq'
  rw [LinearMap.mem_ker]
  refine ⟨fun h x v hv ↦ ?_, fun hvan ↦ ?_⟩
  · obtain ⟨e, he⟩ := G.exists_adaptedBasis x
    exact (spatialPart_eq_zero_iff_vanish_ker_xi G he (α.1 x)).mp
      ((G.hodgeStar_apply_eq_zero_iff (by omega : (k + 1) + q' = n) hpq α x he).mp
        (congrArg (fun β : SmoothForm I M ℝ (q' + 1) ↦ β.1 x) h)) v hv
  · ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
    change (G.hodgeStar hpq α).1 x v = 0
    rw [(G.hodgeStar_apply_eq_zero_iff (by omega : (k + 1) + q' = n) hpq α x he).mpr
      ((spatialPart_eq_zero_iff_vanish_ker_xi G he (α.1 x)).mpr (hvan x))]; rfl

/-- Adapted-frame global kernel characterization of `*_G` (`\eqref{starGalilei10}`) for
`0 < p < 1 + n`. -/
theorem GalileanManifold.mem_ker_hodgeStar_iff_adapted {k q' : ℕ} (G : GalileanManifold I M o)
    (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) :
    α ∈ LinearMap.ker (G.hodgeStar hpq) ↔
      ∀ (x : M) (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)),
        IsGalileanAdaptedBasisAt G.xi G.h o x e → spatialPart e (α.1 x) = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h x e he ↦ (G.hodgeStar_apply_eq_zero_iff hk hpq α x he).mp
    (congrArg (fun β : SmoothForm I M ℝ (q' + 1) ↦ β.1 x) h), fun h ↦ ?_⟩
  ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  change (G.hodgeStar hpq α).1 x v = 0
  rw [(G.hodgeStar_apply_eq_zero_iff hk hpq α x he).mpr (h x e he)]; rfl

/-- `\eqref{starCarroll10}`: for `0 < p` (`p = k + 1`), `(*_C α)_x = 0` in an adapted basis `e`
iff `α_x` is spatial (`ŝ_x = 0`, `α_x = r̂_x`). -/
theorem CarrollianManifold.hodgeStar_apply_eq_zero_iff {k q : ℕ} (C : CarrollianManifold I M o)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega) (α : SmoothForm I M ℝ (k + 1))
    (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    (C.hodgeStar hpq α).1 x = 0 ↔ IsSpatialForm e (α.1 x) := by
  rw [C.hodgeStar_eq_hodgeStarH hpq (Nat.succ_ne_zero k), C.hodgeStarH_apply_decomp hk hpq α x he
    (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
    (spatial_decomposition e (α.1 x))]
  constructor
  · intro h
    rw [spatialMainInvolution_def, spatialHodgeStarAt_smul] at h
    have hct := spatialHodgeStarAt_injective e hk (isSpatialForm_contractTemporal e (α.1 x))
      ((smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num)))
    have hdecomp := spatial_decomposition e (α.1 x)
    rw [hct, ContinuousAlternatingMap.wedgeCovector_zero_right, zero_add] at hdecomp
    rw [hdecomp]; exact isSpatialForm_spatialPart e (α.1 x)
  · intro hsp
    have hct : contractTemporal e (α.1 x) = 0 :=
      (spatial_decomposition_unique e (isSpatialForm_zero e) hsp
        (by rw [ContinuousAlternatingMap.wedgeCovector_zero_right, zero_add])).1.symm
    rw [hct, spatialMainInvolution_def, smul_zero, spatialHodgeStarAt_zero]

/-- At `p = 0`, `(*_C α)_x = 0` if and only if `α_x = 0`. -/
theorem CarrollianManifold.hodgeStar_zero_apply_eq_zero_iff (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ 0) (x : M) :
    (C.hodgeStar hpq α).1 x = 0 ↔ α.1 x = 0 := by
  rw [C.hodgeStar_zero hpq α x, smul_eq_zero, or_iff_left (C.volumeFormAt_ne_zero x),
    ← zeroForm_eq_zero_iff]

/-- `*_C` is injective in extremal degree `p = 0`. -/
theorem CarrollianManifold.hodgeStar_injective_zero (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) : Function.Injective (C.hodgeStar hpq) :=
  (C.hodgeStarZeroEquiv hpq).injective

/-- At `p = 0`, `*_C α = 0` if and only if `α = 0`. -/
theorem CarrollianManifold.hodgeStar_zero_eq_zero_iff (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ 0) :
    C.hodgeStar hpq α = 0 ↔ α = 0 := map_eq_zero_iff _ (C.hodgeStar_injective_zero hpq)

/-- In extremal degree `p = 0`, `ker *_C = ⊥`. -/
theorem CarrollianManifold.ker_hodgeStar_zero (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) : LinearMap.ker (C.hodgeStar hpq) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (C.hodgeStar_injective_zero hpq)

/-- At `p = 1 + n`, `(*_C α)_x = 0` if and only if `α_x = 0`. -/
theorem CarrollianManifold.hodgeStar_top_apply_eq_zero_iff (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) (x : M) :
    (C.hodgeStar hpq α).1 x = 0 ↔ α.1 x = 0 := by
  obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  rw [C.hodgeStar_apply_eq_zero_iff (add_zero n) hpq α x he, isSpatialForm_top_iff_eq_zero e]

/-- `*_C` is injective in extremal degree `p = 1 + n`. -/
theorem CarrollianManifold.hodgeStar_injective_top (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) : Function.Injective (C.hodgeStar hpq) :=
  (C.hodgeStarTopEquiv hpq).injective

/-- At `p = 1 + n`, `*_C α = 0` if and only if `α = 0`. -/
theorem CarrollianManifold.hodgeStar_top_eq_zero_iff (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    C.hodgeStar hpq α = 0 ↔ α = 0 := map_eq_zero_iff _ (C.hodgeStar_injective_top hpq)

/-- In extremal degree `p = 1 + n`, `ker *_C = ⊥`. -/
theorem CarrollianManifold.ker_hodgeStar_top (C : CarrollianManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) : LinearMap.ker (C.hodgeStar hpq) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (C.hodgeStar_injective_top hpq)

/-- Global kernel characterization of `*_C` (`\eqref{starCarroll10}`) for `0 < p`:
`α ∈ ker *_C` iff `α` is spatial (`ι_{ξ̃} α = 0`). -/
theorem CarrollianManifold.mem_ker_hodgeStar_iff {p q : ℕ} (C : CarrollianManifold I M o)
    (hpq : p + q = n + 1) (hp_pos : 0 < p) (α : SmoothForm I M ℝ p) :
    α ∈ LinearMap.ker (C.hodgeStar hpq) ↔
      ∀ (x : M) (v : Fin p → TangentSpace I x) (idx : Fin p), v idx = C.xiTilde x →
        α.1 x v = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  rw [LinearMap.mem_ker]
  refine ⟨fun h x v idx hv ↦ ?_, fun hsp ↦ ?_⟩
  · obtain ⟨e, he⟩ := C.exists_adaptedBasis x
    exact isSpatialForm_apply_zero e ((C.hodgeStar_apply_eq_zero_iff (by omega : k + q = n) hpq
      α x he).mp (congrArg (fun β : SmoothForm I M ℝ q ↦ β.1 x) h)) v idx (hv.trans he.2.1.symm)
  · ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
    have hsp_e : IsSpatialForm e (α.1 x) := isSpatialForm_of_contractTemporal_eq_zero e (by
      ext w; rw [contractTemporal_apply]; exact hsp x (Fin.cons (e 0) w) 0 he.2.1)
    change (C.hodgeStar hpq α).1 x v = 0
    rw [(C.hodgeStar_apply_eq_zero_iff (by omega : k + q = n) hpq α x he).mpr hsp_e]; rfl

/-- Adapted-frame global kernel characterization of `*_C` (`\eqref{starCarroll10}`) for `0 < p`. -/
theorem CarrollianManifold.mem_ker_hodgeStar_iff_adapted {k q : ℕ} (C : CarrollianManifold I M o)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega) (α : SmoothForm I M ℝ (k + 1)) :
    α ∈ LinearMap.ker (C.hodgeStar hpq) ↔
      ∀ (x : M) (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)),
        IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e → IsSpatialForm e (α.1 x) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h x e he ↦ (C.hodgeStar_apply_eq_zero_iff hk hpq α x he).mp
    (congrArg (fun β : SmoothForm I M ℝ q ↦ β.1 x) h), fun h ↦ ?_⟩
  ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  change (C.hodgeStar hpq α).1 x v = 0
  rw [(C.hodgeStar_apply_eq_zero_iff hk hpq α x he).mpr (h x e he)]; rfl

/-- On a Galilean manifold with `n ≥ 1`, the clock `1`-form `ξ` lies in `ker *_G`. -/
theorem GalileanManifold.hodgeStar_xi_eq_zero (hn : 1 ≤ n) (G : GalileanManifold I M o)
    (hpq : 1 + n = n + 1 := add_comm 1 n) : G.hodgeStar hpq G.xi = 0 := by
  rw [← LinearMap.mem_ker, G.mem_ker_hodgeStar_iff hpq Nat.zero_lt_one (by omega)]
  intro x v hv
  have hv0 : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv0]; exact hv 0

/-- On a nonempty Galilean manifold with `n ≥ 1`, `*_G` is not injective in degree `1`. -/
theorem GalileanManifold.not_injective_hodgeStar_one [Nonempty M] (hn : 1 ≤ n)
    (G : GalileanManifold I M o) (hpq : 1 + n = n + 1 := add_comm 1 n) :
    ¬ Function.Injective (G.hodgeStar hpq) := by
  intro hinj; obtain ⟨x⟩ := ‹Nonempty M›
  have h := hinj ((G.hodgeStar_xi_eq_zero hn hpq).trans (map_zero (G.hodgeStar hpq)).symm)
  exact G.xi_ne_zero x (congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x) h)

end HodgeSection

/-! ### 5. Non-Zero Global Kernel Witnesses in All Intermediate Degrees `0 < p < 1 + n` -/

section WedgeHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def wedgeOneForms : ∀ {k : ℕ}, (Fin k → SmoothForm I M ℝ 1) → SmoothForm I M ℝ k
  | 0, _ => SmoothForm.ofFunction ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩
  | m + 1, η => SmoothForm.wedge (wedgeOneForms (fun i : Fin m ↦ η i.castSucc)) (η (Fin.last m))

private lemma wedge_last_apply_eq {m : ℕ} (φ : SmoothForm I M ℝ m) (ψ : SmoothForm I M ℝ 1)
    (x : M) (u : Fin (m + 1) → TangentSpace I x)
    (hvan : ∀ i : Fin m, ψ.1 x ![u i.castSucc] = 0) :
    (SmoothForm.wedge φ ψ).1 x u = φ.1 x (fun i ↦ u i.castSucc) * ψ.1 x ![u (Fin.last m)] := by
  have hwedge_pt (v : Fin (1 + m) → TangentSpace I x) :
      (SmoothForm.wedge ψ φ).1 x v = ContinuousAlternatingMap.wedge (ψ.1 x) (φ.1 x) v := by
    rw [SmoothForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
      ContinuousAlternatingMap.pairedWedge_apply]; rfl
  rw [SmoothForm.wedge_comm, hwedge_pt]
  have hψ : ψ.1 x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (covectorOfOneForm (ψ.1 x)) := (oneFormOfCovector_covectorOfOneForm (ψ.1 x)).symm
  conv_lhs => arg 2; arg 1; rw [hψ]
  rw [← ContinuousAlternatingMap.wedgeCovector_eq_wedge_apply,
    ContinuousAlternatingMap.wedgeCovector_apply, Finset.sum_eq_single (Fin.last m)]
  · have hrem : (Fin.last m).removeNth u = fun i : Fin m ↦ u i.castSucc :=
      funext fun i ↦ congrArg u (Fin.succAbove_last_apply i)
    simp only [Fin.val_last, smul_eq_mul, covectorOfOneForm_apply, hrem, mul_one]
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul, mul_comm]
  · intro i _ hi
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simp [hvan r]
  · intro hm; exact absurd (Finset.mem_univ (Fin.last m)) hm

private lemma wedgeOneForms_apply_dual {x : M} : ∀ {k : ℕ}
    (η : Fin k → SmoothForm I M ℝ 1) (u : Fin k → TangentSpace I x),
    (∀ i j : Fin k, (η i).1 x ![u j] = if i = j then 1 else 0) → (wedgeOneForms η).1 x u = 1
  | 0, _, u, _ => by
    rw [wedgeOneForms, Subsingleton.elim u 0]
    exact congrFun (SmoothForm.ofFunction_apply_zero ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩) x
  | m + 1, η, u, hdual => by
    rw [wedgeOneForms, wedge_last_apply_eq _ _ x u fun i ↦ by
      rw [hdual (Fin.last m) i.castSucc,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last i)]]
    rw [wedgeOneForms_apply_dual (fun i : Fin m ↦ η i.castSucc) (fun i : Fin m ↦ u i.castSucc)
      (fun i j ↦ by simp [hdual i.castSucc j.castSucc]),
      hdual (Fin.last m) (Fin.last m), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]

private lemma wedgeOneForms_eq_zero_of_apply_zero {y : M} : ∀ {k : ℕ}
    (η : Fin (k + 1) → SmoothForm I M ℝ 1) (w : TangentSpace I y),
    (∀ i : Fin (k + 1), (η i).1 y ![w] = 0) →
    ∀ (v : Fin (k + 1) → TangentSpace I y) (idx : Fin (k + 1)),
    v idx = w → (wedgeOneForms η).1 y v = 0
  | 0, η, w, hw, v, idx, hv => by
    rw [wedgeOneForms, wedge_last_apply_eq _ _ y v (fun i ↦ Fin.elim0 i),
      show Fin.last 0 = idx from Fin.ext (by omega), hv, hw idx, mul_zero]
  | m + 1, η, w, hw, v, idx, hv => by
    rw [wedgeOneForms, SmoothForm.wedge_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    by_cases ht : σ.symm idx = Fin.natAdd (m + 1) 0
    · have hvec : (fun j : Fin 1 ↦ v (σ (Fin.natAdd (m + 1) j))) = ![w] := by
        ext j; fin_cases j; change v (σ (Fin.natAdd (m + 1) 0)) = w
        rw [← ht, σ.apply_symm_apply, hv]
      rw [hvec, hw (Fin.last (m + 1)), mul_zero, smul_zero]
    · have hne : σ.symm idx ≠ Fin.last (m + 1) := by
        rwa [show Fin.last (m + 1) = Fin.natAdd (m + 1) 0 from Fin.ext rfl]
      obtain ⟨i₀, hi₀⟩ := Fin.exists_castSucc_eq.mpr hne
      have hi₀_val : v (σ (Fin.castAdd 1 i₀)) = w := by
        change v (σ i₀.castSucc) = w; rw [hi₀, σ.apply_symm_apply, hv]
      rw [wedgeOneForms_eq_zero_of_apply_zero (fun i : Fin (m + 1) ↦ η i.castSucc) w
        (fun i ↦ hw i.castSucc) (fun i ↦ v (σ (Fin.castAdd 1 i))) i₀ hi₀_val,
        zero_mul, smul_zero]

end WedgeHelpers

section IntermediateNonInjectivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}

private lemma isSmoothForm_hTilde_vectorField (C : CarrollianManifold I M o)
    (V : ∀ y : M, TangentSpace I y)
    (hV : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (V y))) :
    IsSmoothForm I ∞ (fun y ↦ oneFormOfCovector (C.hTilde y (V y))) := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro z w
  let e_z := trivializationAt E (TangentSpace I) z
  let b : Basis (Fin (n + 1)) ℝ E := finBasisOfFinrankEq ℝ E (model_finrank_eq_of_orientation o)
  have hz : z ∈ e_z.baseSet := FiberBundle.mem_baseSet_trivializationAt' z
  have hcoord := ((contMDiffAt_totalSpace_iff
    (f := fun y ↦ TotalSpace.mk' E y (V y))).mp (hV z)).2
  let coord (i : Fin (n + 1)) (y : M) : ℝ := b.repr (e_z (TotalSpace.mk' E y (V y))).2 i
  have hsum_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      coord i y * (b.repr (w 0) j *
        @dite ℝ (y ∈ e_z.baseSet) (Classical.propDecidable _)
          (fun hy ↦ C.hTilde y (e_z.basisAt b hy i) (e_z.basisAt b hy j)) (fun _ ↦ 0))) z :=
    ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
      ((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contMDiff.contMDiffAt.comp z
        hcoord).mul (contMDiffAt_const.mul (C.hTilde_smooth z b i j))
  refine hsum_smooth.congr_of_eventuallyEq ?_
  filter_upwards [e_z.open_baseSet.mem_nhds hz] with y hy
  have hVy : V y = ∑ i : Fin (n + 1), coord i y • e_z.basisAt b hy i := by
    have h2 : e_z.symmL ℝ y (e_z (TotalSpace.mk' E y (V y))).2 = V y := by
      rw [Trivialization.symmL_apply e_z hy]; exact e_z.symm_apply_apply_mk hy (V y)
    conv_lhs => rw [← h2, ← b.sum_repr (e_z (TotalSpace.mk' E y (V y))).2, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, TauCeti.Manifold.basisAt_apply (e := e_z) (b := b) (hx := hy) i]
  have hwy : e_z.symmL ℝ y (w 0) = ∑ j : Fin (n + 1), b.repr (w 0) j • e_z.basisAt b hy j := by
    conv_lhs => rw [← b.sum_repr (w 0), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, TauCeti.Manifold.basisAt_apply (e := e_z) (b := b) (hx := hy) j]
  rw [oneFormOfCovector_apply, Function.comp_apply, C.hTilde_symm, hVy, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, C.hTilde_symm, hwy, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, dite_eq_left_of_eq_true (eq_true hy)]

/-- On a nonempty Hausdorff Galilean manifold, every intermediate degree `0 < p < 1 + n` admits
a global smooth non-zero `p`-form in `ker *_G`. -/
theorem GalileanManifold.exists_ne_zero_hodgeStar_eq_zero [Nonempty M] [T2Space M] {p q : ℕ}
    (G : GalileanManifold I M o) (hpq : p + q = n + 1) (hp_pos : 0 < p) (hp_lt : p < n + 1) :
    ∃ α : SmoothForm I M ℝ p, α ≠ 0 ∧ G.hodgeStar hpq α = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨x₀⟩ := ‹Nonempty M›; obtain ⟨e, he⟩ := G.exists_adaptedBasis x₀
  let χ : SmoothBumpFunction I x₀ := Classical.arbitrary _
  let jIdx (j : Fin k) : Fin n := Fin.castLE (by omega : k ≤ n) j
  let θ (j : Fin k) : E →L[ℝ] ℝ := continuousDualBasis e (jIdx j).succ
  let η (j : Fin k) : SmoothForm I M ℝ 1 :=
    mextDerivₗ I 0 (SmoothForm.ofFunction (χ.bumpCovector (n := ⊤) (θ j)))
  let α : SmoothForm I M ℝ (k + 1) := SmoothForm.wedge (wedgeOneForms η) G.xi
  let u (i : Fin k) : TangentSpace I x₀ := e (jIdx i).succ
  have hβ_one : (wedgeOneForms η).1 x₀ u = 1 := wedgeOneForms_apply_dual η u fun i j ↦ by
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero, χ.mvfderiv_bumpCovector]
    change (continuousDualBasis e (jIdx i).succ) (e (jIdx j).succ) = if i = j then 1 else 0
    rw [continuousDualBasis_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [jIdx, hij, eq_comm]
  refine ⟨α, fun h0 ↦ ?_, ?_⟩
  · have hval := DFunLike.congr_fun (congrArg (fun γ : SmoothForm I M ℝ (k + 1) ↦ γ.1 x₀) h0)
      (Fin.snoc (α := fun _ ↦ TangentSpace I x₀) u (e 0))
    have hw := wedge_last_apply_eq (wedgeOneForms η) G.xi x₀
      (Fin.snoc (α := fun _ ↦ TangentSpace I x₀) u (e 0)) fun i ↦ by
      simp [u, Fin.snoc_castSucc, he.2.1 (jIdx i).succ, Fin.succ_ne_zero]
    have hinit : (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ TangentSpace I x₀) u (e 0) i.castSucc) =
        u := funext fun i ↦ Fin.snoc_castSucc ..
    rw [hinit, Fin.snoc_last, hβ_one, one_mul, he.2.1 0] at hw
    change α.1 x₀ _ = 0 at hval; rw [hw] at hval; exact one_ne_zero hval
  · rw [← LinearMap.mem_ker, G.mem_ker_hodgeStar_iff hpq hp_pos hp_lt]
    intro y v hv; rw [SmoothForm.wedge_apply]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    have hvec : (fun j : Fin 1 ↦ v (σ (Fin.natAdd k j))) = ![v (σ (Fin.natAdd k 0))] :=
      funext fun j ↦ by fin_cases j; rfl
    rw [hvec, hv (σ (Fin.natAdd k 0)), mul_zero, smul_zero]

/-- For every intermediate degree `0 < p < 1 + n`, `*_G` is not injective on a nonempty Hausdorff
Galilean manifold. -/
theorem GalileanManifold.not_injective_hodgeStar [Nonempty M] [T2Space M] {p q : ℕ}
    (G : GalileanManifold I M o) (hpq : p + q = n + 1) (hp_pos : 0 < p) (hp_lt : p < n + 1) :
    ¬ Function.Injective (G.hodgeStar hpq) := fun hinj ↦
  let ⟨_, hne, hzero⟩ := G.exists_ne_zero_hodgeStar_eq_zero hpq hp_pos hp_lt
  hne (hinj (hzero.trans (map_zero _).symm))

/-- On a nonempty Hausdorff Carrollian manifold, every intermediate degree `0 < p < 1 + n` admits
a global smooth non-zero `p`-form in `ker *_C`. -/
theorem CarrollianManifold.exists_ne_zero_hodgeStar_eq_zero [Nonempty M] [T2Space M] {p q : ℕ}
    (C : CarrollianManifold I M o) (hpq : p + q = n + 1) (hp_pos : 0 < p) (hp_lt : p < n + 1) :
    ∃ α : SmoothForm I M ℝ p, α ≠ 0 ∧ C.hodgeStar hpq α = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  obtain ⟨x₀⟩ := ‹Nonempty M›; obtain ⟨e, he⟩ := C.exists_adaptedBasis x₀
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hnhds : e₀.baseSet ∈ 𝓝 x₀ := e₀.open_baseSet.mem_nhds hx₀
  obtain ⟨χ, hχ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let jIdx (j : Fin (k + 1)) : Fin n := Fin.castLE (by omega : k + 1 ≤ n) j
  let u (j : Fin (k + 1)) : TangentSpace I x₀ := e (jIdx j).succ
  let v₀ (j : Fin (k + 1)) : E := e₀.continuousLinearMapAt ℝ x₀ (u j)
  let V (j : Fin (k + 1)) (y : M) : TangentSpace I y := χ y • e₀.symm y (v₀ j)
  have hV (j : Fin (k + 1)) : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (V j y)) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport e₀.open_baseSet hχ
      (TauCeti.Manifold.contMDiffOn_symm_baseSet (v₀ j))
  let η (j : Fin (k + 1)) : SmoothForm I M ℝ 1 :=
    ⟨fun y ↦ oneFormOfCovector (C.hTilde y (V j y)),
      (isSmoothForm_hTilde_vectorField C (V j) (hV j)).mem_smoothBundleForms⟩
  have hVx₀ (j : Fin (k + 1)) : V j x₀ = u j := by
    simp only [V, χ.eq_one, one_smul]
    rw [← e₀.symmL_apply (R := ℝ) hx₀ (v₀ j)]; exact e₀.symmL_continuousLinearMapAt hx₀ (u j)
  refine ⟨wedgeOneForms η, fun h0 ↦ ?_, ?_⟩
  · have hval := DFunLike.congr_fun
      (congrArg (fun γ : SmoothForm I M ℝ (k + 1) ↦ γ.1 x₀) h0) u
    have hone : (wedgeOneForms η).1 x₀ u = 1 := wedgeOneForms_apply_dual η u fun i j ↦ by
      change C.hTilde x₀ (V i x₀) (u j) = if i = j then 1 else 0
      rw [hVx₀ i, C.hTilde_adapted he]
      simp [jIdx, Fin.succ_inj, Fin.castLE_inj, Fin.succ_ne_zero]
    change (wedgeOneForms η).1 x₀ u = 0 at hval; rw [hone] at hval; exact one_ne_zero hval
  · rw [← LinearMap.mem_ker, C.mem_ker_hodgeStar_iff hpq hp_pos]
    intro y v idx hv
    refine wedgeOneForms_eq_zero_of_apply_zero η (C.xiTilde y) (fun i ↦ ?_) v idx hv
    change C.hTilde y (V i y) (C.xiTilde y) = 0; rw [C.hTilde_symm, C.hTilde_ker_xiTilde]

/-- For every intermediate degree `0 < p < 1 + n`, `*_C` is not injective on a nonempty Hausdorff
Carrollian manifold. -/
theorem CarrollianManifold.not_injective_hodgeStar [Nonempty M] [T2Space M] {p q : ℕ}
    (C : CarrollianManifold I M o) (hpq : p + q = n + 1) (hp_pos : 0 < p) (hp_lt : p < n + 1) :
    ¬ Function.Injective (C.hodgeStar hpq) := fun hinj ↦
  let ⟨_, hne, hzero⟩ := C.exists_ne_zero_hodgeStar_eq_zero hpq hp_pos hp_lt
  hne (hinj (hzero.trans (map_zero _).symm))

end IntermediateNonInjectivity

end Papers.arxiv_2206_09788
