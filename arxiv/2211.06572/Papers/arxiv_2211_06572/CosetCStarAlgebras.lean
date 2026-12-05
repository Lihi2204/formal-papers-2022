module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06572.CosetConvolution
public import PaperLib.Analysis.StarAlgebra.EnvelopingGNS
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.BanachAlgebra.ConvolutionUltrapower

import Mathlib.Topology.Algebra.UniformRing

/-!
# Coset $C^*$-Algebras, $(G, H)$-Representations, and Normal Quotients

This module develops $(G, H)$-representations of a discrete group $G$ relative to a subgroup
$H \le G$, constructs the full coset $C^*$-algebra $C^*(G:H)$ and reduced coset $C^*$-algebra
$C^*_{\lambda_{G/H}}(G)$ with their canonical quotient $C^*(G:H) \twoheadrightarrow
C^*_{\lambda_{G/H}}(G)$ and $*$-semisimplicity of $\ell^1(G:H)$, and proves the canonical
$*$-isomorphisms $\ell^1(G:H) \cong \ell^1(G/H)$, $C^*(G:H) \cong C^*(G/H)$, and
$C^*_{\lambda_{G/H}}(G) \cong C^*_\lambda(G/H)$ when $H$ is normal in $G$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexInnerProductSpace

namespace Papers.arxiv_2211_06572

open DiscreteConvolution

/-! ### Integrating unitary representations to `ℓ¹(G)` and `(G, H)`-representations -/

section IntegratedRepresentations

private lemma norm_unitary_smul_le {A : Type*} [CStarAlgebra A] (c : ℂ) (u : unitary A) :
    ‖c • (u : A)‖ ≤ ‖c‖ := (norm_smul _ _).trans_le <| mul_le_of_le_one_right (norm_nonneg _)
  (CStarAlgebra.IsCStarSeminorm.norm.le_one_of_mem_unitary u.2)

private lemma summable_norm_unitary_smul {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) (f : MonoidLpOneAlgebra ℂ G) :
    Summable fun g : G ↦ ‖f.ofConv g • (π g : A)‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ norm_unitary_smul_le _ (π g))
    f.summable_norm_ofConv

private lemma norm_tsum_unitary_smul_le {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) (f : MonoidLpOneAlgebra ℂ G) :
    ‖∑' g : G, f.ofConv g • (π g : A)‖ ≤ ‖f‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_unitary_smul π f)).trans <|
    ((summable_norm_unitary_smul π f).tsum_le_tsum (fun g ↦ norm_unitary_smul_le _ (π g))
      f.summable_norm_ofConv).trans_eq (MonoidLpOneAlgebra.tsum_norm_ofConv f)

private def unitaryRepToL1CLM {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) : MonoidLpOneAlgebra ℂ G →L[ℂ] A :=
  LinearMap.mkContinuous ⟨⟨fun f ↦ ∑' g : G, f.ofConv g • (π g : A), fun a b ↦ by
      simp only [MonoidLpOneAlgebra.ofConv_add_apply, add_smul]
      exact (summable_norm_unitary_smul π a).of_norm.tsum_add
        (summable_norm_unitary_smul π b).of_norm⟩, fun c a ↦ by
      simp only [MonoidLpOneAlgebra.ofConv_smul_apply, mul_smul, RingHom.id_apply]
      exact (summable_norm_unitary_smul π a).of_norm.tsum_const_smul c⟩
    1 fun f ↦ (one_mul ‖f‖).symm ▸ norm_tsum_unitary_smul_le π f

private lemma unitaryRepToL1CLM_single {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) (g : G) (c : ℂ) :
    unitaryRepToL1CLM π (MonoidLpOneAlgebra.single g c) = c • (π g : A) := by
  change (∑' y : G, (MonoidLpOneAlgebra.single g c).ofConv y • (π y : A)) = _
  rw [tsum_eq_single g fun y hy ↦ by simp [MonoidLpOneAlgebra.ofConv_single_of_ne c hy]]; simp

private lemma addMonoidHom_l1_eq_of_single {G E : Type*} [Group G] [TopologicalSpace E]
    [AddCommMonoid E] [T2Space E] {φ ψ : MonoidLpOneAlgebra ℂ G →+ E}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ g c, φ (MonoidLpOneAlgebra.single g c) = ψ (MonoidLpOneAlgebra.single g c))
    (f : MonoidLpOneAlgebra ℂ G) : φ f = ψ f := by
  have h1 : HasSum (fun m ↦ φ (MonoidLpOneAlgebra.single m (f.ofConv m))) (φ f) :=
    (MonoidLpOneAlgebra.hasSum_single f).map φ hφ
  have h2 := (MonoidLpOneAlgebra.hasSum_single f).map ψ hψ
  simp_rw [h] at h1; exact h1.unique h2

private lemma clm_l1_eq_of_single {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ ψ : MonoidLpOneAlgebra ℂ G →L[ℂ] E}
    (h : ∀ g c, φ (MonoidLpOneAlgebra.single g c) = ψ (MonoidLpOneAlgebra.single g c)) :
    φ = ψ :=
  ContinuousLinearMap.ext <| addMonoidHom_l1_eq_of_single (φ := φ.toAddMonoidHom)
    (ψ := ψ.toAddMonoidHom) φ.continuous ψ.continuous h

private lemma unitaryRepToL1CLM_mul {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) (f₁ f₂ : MonoidLpOneAlgebra ℂ G) :
    unitaryRepToL1CLM π (f₁ * f₂) = unitaryRepToL1CLM π f₁ * unitaryRepToL1CLM π f₂ := by
  let U := unitaryRepToL1CLM π
  have hs g₁ c₁ f₂ : U (MonoidLpOneAlgebra.single g₁ c₁ * f₂) =
      U (MonoidLpOneAlgebra.single g₁ c₁) * U f₂ :=
    DFunLike.congr_fun (clm_l1_eq_of_single
      (φ := U.comp (ContinuousLinearMap.mul ℂ _ (MonoidLpOneAlgebra.single g₁ c₁)))
      (ψ := (ContinuousLinearMap.mul ℂ A (U (MonoidLpOneAlgebra.single g₁ c₁))).comp U)
      fun g₂ c₂ ↦ by
        simp only [U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          MonoidLpOneAlgebra.single_mul_single, unitaryRepToL1CLM_single]
        rw [smul_mul_smul_comm, map_mul, Submonoid.coe_mul]) f₂
  exact DFunLike.congr_fun (clm_l1_eq_of_single
    (φ := U.comp ((ContinuousLinearMap.mul ℂ _).flip f₂))
    (ψ := ((ContinuousLinearMap.mul ℂ A).flip (U f₂)).comp U) fun g₁ c₁ ↦ hs g₁ c₁ f₂) f₁

private def unitaryRepToL1CStar {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) : MonoidLpOneAlgebra ℂ G →ₐ[ℂ] A where
  toFun := unitaryRepToL1CLM π
  map_one' := by rw [MonoidLpOneAlgebra.one_def, unitaryRepToL1CLM_single]; simp
  map_mul' := unitaryRepToL1CLM_mul π; map_zero' := map_zero _; map_add' := map_add _
  commutes' c := by
    rw [MonoidLpOneAlgebra.algebraMap_eq_single, unitaryRepToL1CLM_single]
    simp [Algebra.algebraMap_eq_smul_one]

private lemma isometry_l1Star {G : Type*} [Group G] : Isometry (l1Star (G := G)) :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, ← l1Star_sub, norm_l1Star]

private def l1StarAddMonoidHom (G : Type*) [Group G] :
    MonoidLpOneAlgebra ℂ G →+ MonoidLpOneAlgebra ℂ G :=
  { toFun := l1Star, map_zero' := l1Star_zero, map_add' := l1Star_add }

private lemma unitaryRepToL1CStar_l1Star {G A : Type*} [Group G] [CStarAlgebra A]
    (π : G →* unitary A) (f : MonoidLpOneAlgebra ℂ G) :
    unitaryRepToL1CStar π (l1Star f) = star (unitaryRepToL1CStar π f) :=
  let starH : A →+ A := { toFun := star, map_zero' := star_zero A, map_add' := star_add }
  addMonoidHom_l1_eq_of_single
    (φ := (unitaryRepToL1CLM π).toAddMonoidHom.comp (l1StarAddMonoidHom G))
    (ψ := starH.comp (unitaryRepToL1CLM π).toAddMonoidHom)
    ((unitaryRepToL1CLM π).continuous.comp isometry_l1Star.continuous)
    (continuous_star.comp (unitaryRepToL1CLM π).continuous) (fun g c ↦ by
      change unitaryRepToL1CLM π (l1Star (MonoidLpOneAlgebra.single g c)) =
        star (unitaryRepToL1CLM π (MonoidLpOneAlgebra.single g c))
      rw [l1Star_single, unitaryRepToL1CLM_single, unitaryRepToL1CLM_single, star_smul]
      congr 1; rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]) f

variable {G : Type*} [Group G]

section WithHilbert

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The integrated contractive $*$-representation $\ell^1(G) \to \mathcal{B}(\mathcal{H})$
of a unitary representation $\pi : G \to \mathcal{U}(\mathcal{H})$. -/
def unitaryRepToL1 (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    MonoidLpOneAlgebra ℂ G →ₐ[ℂ] (ℋ →L[ℂ] ℋ) := unitaryRepToL1CStar π

/-- Definitional series formula for `unitaryRepToL1`. -/
theorem unitaryRepToL1_apply (π : G →* unitary (ℋ →L[ℂ] ℋ)) (f : MonoidLpOneAlgebra ℂ G) :
    unitaryRepToL1 π f = ∑' g : G, f.ofConv g • (π g : ℋ →L[ℂ] ℋ) := by rfl

/-- Evaluation of `unitaryRepToL1` on point masses. -/
@[simp] theorem unitaryRepToL1_single (π : G →* unitary (ℋ →L[ℂ] ℋ)) (g : G) (c : ℂ) :
    unitaryRepToL1 π (MonoidLpOneAlgebra.single g c) = c • (π g : ℋ →L[ℂ] ℋ) :=
  unitaryRepToL1CLM_single π g c

/-- `unitaryRepToL1 π` is contractive. -/
theorem norm_unitaryRepToL1_le (π : G →* unitary (ℋ →L[ℂ] ℋ)) (f : MonoidLpOneAlgebra ℂ G) :
    ‖unitaryRepToL1 π f‖ ≤ ‖f‖ := norm_tsum_unitary_smul_le π f

/-- `unitaryRepToL1 π` is continuous. -/
theorem continuous_unitaryRepToL1 (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    Continuous (unitaryRepToL1 π) := (unitaryRepToL1CLM π).continuous

/-- `unitaryRepToL1 π` intertwines `l1Star` with the operator adjoint `star`. -/
@[simp] theorem unitaryRepToL1_l1Star (π : G →* unitary (ℋ →L[ℂ] ℋ))
    (f : MonoidLpOneAlgebra ℂ G) :
    unitaryRepToL1 π (l1Star f) = star (unitaryRepToL1 π f) := unitaryRepToL1CStar_l1Star π f

/-- On $\mathbb{C}[G]$, `unitaryRepToL1 π` agrees with `CStarAlgebra.GroupAlgebra.lift π`. -/
@[simp] theorem unitaryRepToL1_groupAlgebraToL1 (π : G →* unitary (ℋ →L[ℂ] ℋ))
    (f : CStarAlgebra.GroupAlgebra G) :
    unitaryRepToL1 π (groupAlgebraToL1 f) = CStarAlgebra.GroupAlgebra.lift π f := by
  induction f using CStarAlgebra.GroupAlgebra.induction_linear with
  | zero => simp | add x y hx hy => simp [hx, hy] | single_case g c => simp

end WithHilbert

/-- A unitary representation $\pi : G \to \mathcal{U}(\mathcal{H})$ is a $(G, H)$-representation
if its integrated $\ell^1(G)$-representation vanishes on `cosetKernelSubmodule G H`. -/
@[expose] def IsGHRepresentation (H : Subgroup G) {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (π : G →* unitary (ℋ →L[ℂ] ℋ)) : Prop :=
  ∀ f ∈ cosetKernelSubmodule G H, unitaryRepToL1 π f = 0

/-- Definitional unfolding of `IsGHRepresentation`. -/
theorem isGHRepresentation_def (H : Subgroup G) {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    IsGHRepresentation H π = (∀ f ∈ cosetKernelSubmodule G H, unitaryRepToL1 π f = 0) := rfl

/-- Membership characterization of `IsGHRepresentation`. -/
@[simp, grind =] theorem isGHRepresentation_iff (H : Subgroup G) {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    IsGHRepresentation H π ↔ ∀ f ∈ cosetKernelSubmodule G H, unitaryRepToL1 π f = 0 := Iff.rfl

private lemma eq_of_cosetMap_eq_of_ker {H : Subgroup G} {A : Type*} [Ring A] [Algebra ℂ A]
    (ψ : MonoidLpOneAlgebra ℂ G →ₐ[ℂ] A) (hker : ∀ f ∈ cosetKernelSubmodule G H, ψ f = 0)
    {f₁ f₂ : MonoidLpOneAlgebra ℂ G} (h : cosetMap G H f₁ = cosetMap G H f₂) : ψ f₁ = ψ f₂ :=
  sub_eq_zero.mp <| by
    rw [← map_sub]
    exact hker _ ((cosetMap_eq_zero_iff H (f₁ - f₂)).mp (by rw [map_sub, h, sub_self]))

private def liftCosetMap {H : Subgroup G} {A : Type*} [Ring A] [Algebra ℂ A]
    (ψ : MonoidLpOneAlgebra ℂ G →ₐ[ℂ] A) (hker : ∀ f ∈ cosetKernelSubmodule G H, ψ f = 0) :
    CosetL1Algebra G H →ₐ[ℂ] A :=
  let pre a := (cosetMap_surjective H a).choose
  have hpre a : cosetMap G H (pre a) = a := (cosetMap_surjective H a).choose_spec
  have heq (a : CosetL1Algebra G H) (f : MonoidLpOneAlgebra ℂ G) (h : cosetMap G H f = a) :
      ψ (pre a) = ψ f := eq_of_cosetMap_eq_of_ker ψ hker ((hpre a).trans h.symm)
  { toFun := fun a ↦ ψ (pre a)
    map_one' := by rw [heq 1 1 (map_one _), map_one]
    map_mul' := fun a b ↦ by rw [heq _ (pre a * pre b) (by rw [map_mul, hpre, hpre]), map_mul]
    map_zero' := by rw [heq 0 0 (map_zero _), map_zero]
    map_add' := fun a b ↦ by rw [heq _ (pre a + pre b) (by rw [map_add, hpre, hpre]), map_add]
    commutes' := fun c ↦ by rw [heq _ _ ((cosetMap G H).commutes c), ψ.commutes] }

private lemma liftCosetMap_cosetMap {H : Subgroup G} {A : Type*} [Ring A] [Algebra ℂ A]
    (ψ : MonoidLpOneAlgebra ℂ G →ₐ[ℂ] A) (hker : ∀ f ∈ cosetKernelSubmodule G H, ψ f = 0)
    (f : MonoidLpOneAlgebra ℂ G) : liftCosetMap ψ hker (cosetMap G H f) = ψ f :=
  eq_of_cosetMap_eq_of_ker ψ hker (cosetMap_surjective H (cosetMap G H f)).choose_spec

/-- Unital $*$-representation of `CosetL1Algebra G H` induced by a $(G, H)$-representation. -/
def IsGHRepresentation.toCosetL1Hom {H : Subgroup G} {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {π : G →* unitary (ℋ →L[ℂ] ℋ)}
    (hπ : IsGHRepresentation H π) : CosetL1Algebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ) :=
  { toAlgHom := liftCosetMap (unitaryRepToL1 π) hπ, map_star' := fun a ↦ by
      obtain ⟨f, rfl⟩ := cosetMap_surjective H a; rw [← cosetMap_l1Star]
      exact (liftCosetMap_cosetMap _ hπ (l1Star f)).trans <| by
        rw [unitaryRepToL1_l1Star, ← liftCosetMap_cosetMap _ hπ f]; rfl }

/-- `IsGHRepresentation.toCosetL1Hom` factors `unitaryRepToL1` through `cosetMap`. -/
@[simp] theorem IsGHRepresentation.toCosetL1Hom_cosetMap {H : Subgroup G} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π)
    (f : MonoidLpOneAlgebra ℂ G) : hπ.toCosetL1Hom (cosetMap G H f) = unitaryRepToL1 π f :=
  liftCosetMap_cosetMap _ (fun g hg ↦ hπ g hg) f

private lemma cosetL1_hom_comp_cosetMap_eq_of_single {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    (ρ : CosetL1Algebra G H →⋆ₐ[ℂ] A) (φ : MonoidLpOneAlgebra ℂ G →L[ℂ] A)
    (h : ∀ g c, ρ (cosetMap G H (MonoidLpOneAlgebra.single g c)) =
      φ (MonoidLpOneAlgebra.single g c))
    (f : MonoidLpOneAlgebra ℂ G) : ρ (cosetMap G H f) = φ f :=
  DFunLike.congr_fun (clm_l1_eq_of_single (ψ := φ)
    (φ := { toLinearMap := ρ.toLinearMap.comp (cosetMap G H).toLinearMap
            cont := (StarAlgebra.continuous_starHom ρ).comp (continuous_cosetMap H) }) h) f

/-- A unitary representation $\pi$ is a $(G, H)$-representation if and only if it extends to a
unital $*$-homomorphism on $\ell^1(G:H)$. -/
theorem isGHRepresentation_iff_exists_cosetL1_starAlgHom (H : Subgroup G) {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    IsGHRepresentation H π ↔ ∃ ρ : CosetL1Algebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ),
      ∀ g : G, ρ (cosetMap G H (MonoidLpOneAlgebra.single g 1)) = π g := by
  refine ⟨fun hπ ↦ ⟨hπ.toCosetL1Hom, fun g ↦ by simp⟩, fun ⟨ρ, hg⟩ f hf ↦ ?_⟩
  have heq : ρ (cosetMap G H f) = unitaryRepToL1 π f :=
    cosetL1_hom_comp_cosetMap_eq_of_single ρ (unitaryRepToL1CLM π) (fun g c ↦ by
      have hs : MonoidLpOneAlgebra.single g c = c • MonoidLpOneAlgebra.single g 1 := by
        simpa only [mul_one] using MonoidLpOneAlgebra.single_smul g c (1 : ℂ)
      rw [unitaryRepToL1CLM_single, hs, map_smul, map_smul, hg g]) f
  rw [← heq, (cosetMap_eq_zero_iff H f).mpr hf, map_zero]

private lemma cosetMap_single_one_mem_unitary (H : Subgroup G) (g : G) :
    cosetMap G H (MonoidLpOneAlgebra.single g 1) ∈ unitary (CosetL1Algebra G H) := by
  rw [Unitary.mem_iff]; constructor <;> (rw [← cosetMap_l1Star, l1Star_single, star_one,
    ← map_mul, MonoidLpOneAlgebra.single_mul_single]; simp [← MonoidLpOneAlgebra.one_def])

/-- The canonical unitary embedding $G \to \mathcal{U}(\ell^1(G:H))$. -/
def CosetL1Algebra.ofGroup (H : Subgroup G) : G →* unitary (CosetL1Algebra G H) where
  toFun g := ⟨cosetMap G H (MonoidLpOneAlgebra.single g 1), cosetMap_single_one_mem_unitary H g⟩
  map_one' := Subtype.ext <| by
    change cosetMap G H (MonoidLpOneAlgebra.single 1 1) = 1
    rw [← MonoidLpOneAlgebra.one_def, map_one]
  map_mul' g₁ g₂ := Subtype.ext <| by
    change cosetMap G H (MonoidLpOneAlgebra.single (g₁ * g₂) 1) =
      cosetMap G H (MonoidLpOneAlgebra.single g₁ 1) *
        cosetMap G H (MonoidLpOneAlgebra.single g₂ 1)
    rw [← map_mul, MonoidLpOneAlgebra.single_mul_single, mul_one]

/-- Coercion of `CosetL1Algebra.ofGroup H g` into `CosetL1Algebra G H`. -/
@[simp] theorem CosetL1Algebra.coe_ofGroup (H : Subgroup G) (g : G) :
    (CosetL1Algebra.ofGroup H g : CosetL1Algebra G H) =
      cosetMap G H (MonoidLpOneAlgebra.single g 1) := by rfl

/-- Unital $*$-representation of the dense subalgebra $[\mathbb{C}G] \subseteq \ell^1(G:H)$
induced by a $(G, H)$-representation. -/
def IsGHRepresentation.toCosetGroupAlgebraHom {H : Subgroup G} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π) :
    cosetGroupAlgebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ) :=
  hπ.toCosetL1Hom.comp (cosetGroupAlgebra G H).subtype

/-- Evaluation of `IsGHRepresentation.toCosetGroupAlgebraHom`. -/
@[simp] theorem IsGHRepresentation.toCosetGroupAlgebraHom_apply {H : Subgroup G} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π)
    (x : cosetGroupAlgebra G H) : hπ.toCosetGroupAlgebraHom x = hπ.toCosetL1Hom x := by rfl

/-- `IsGHRepresentation.toCosetGroupAlgebraHom` is continuous wrt the $\ell^1(G:H)$ norm. -/
theorem IsGHRepresentation.continuous_toCosetGroupAlgebraHom {H : Subgroup G} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π) :
    Continuous hπ.toCosetGroupAlgebraHom :=
  (StarAlgebra.continuous_starHom hπ.toCosetL1Hom).comp continuous_subtype_val

/-- Unique continuous extension of a continuous unital $*$-homomorphism on
`cosetGroupAlgebra G H` to `CosetL1Algebra G H`. -/
def extendCosetGroupAlgebraHom {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    (ρ : cosetGroupAlgebra G H →⋆ₐ[ℂ] A) (hρ : Continuous ρ) : CosetL1Algebra G H →⋆ₐ[ℂ] A :=
  let ι := (cosetGroupAlgebra G H).subtype
  let ue : IsUniformInducing ι.toRingHom := isometry_subtype_coe.isUniformInducing
  let dr : DenseRange ι.toRingHom := (dense_cosetGroupAlgebra H).denseRange_val
  let huc : UniformContinuous ρ := uniformContinuous_addMonoidHom_of_continuous hρ
  let F := IsDenseInducing.extendRingHom ue dr huc
  have hF : Continuous F := (uniformContinuous_uniformly_extend ue dr huc).continuous
  have hFeq (x : cosetGroupAlgebra G H) : F (ι x) = ρ x :=
    IsDenseInducing.extend_eq (ue.isDenseInducing dr) hρ x
  { toRingHom := F, commutes' := fun c ↦ by
      rw [← ι.commutes c]; exact (hFeq (algebraMap ℂ _ c)).trans (ρ.commutes c)
    map_star' := fun a ↦ dr.induction_on a
      (isClosed_eq (hF.comp continuous_star) (continuous_star.comp hF)) fun x ↦ by
        change F (star (ι x)) = star (F (ι x)); rw [← map_star ι x, hFeq, hFeq, map_star] }

/-- `extendCosetGroupAlgebraHom ρ hρ` restricts to `ρ` on `cosetGroupAlgebra G H`. -/
@[simp] theorem extendCosetGroupAlgebraHom_coe {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    (ρ : cosetGroupAlgebra G H →⋆ₐ[ℂ] A) (hρ : Continuous ρ) (x : cosetGroupAlgebra G H) :
    extendCosetGroupAlgebraHom ρ hρ x = ρ x :=
  IsDenseInducing.extend_eq (isometry_subtype_coe.isUniformInducing.isDenseInducing
    (dense_cosetGroupAlgebra H).denseRange_val) hρ x

/-- Restricting the continuous extension of `ρ : cosetGroupAlgebra G H →⋆ₐ[ℂ] B(ℋ)` along
`CosetL1Algebra.ofGroup H` produces a $(G, H)$-representation. -/
theorem isGHRepresentation_of_extendCosetGroupAlgebraHom (H : Subgroup G) {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (ρ : cosetGroupAlgebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) (hρ : Continuous ρ) :
    IsGHRepresentation H ((Unitary.map (StarMonoidHom.ofClass
      (extendCosetGroupAlgebraHom ρ hρ))).toMonoidHom.comp (CosetL1Algebra.ofGroup H)) :=
  (isGHRepresentation_iff_exists_cosetL1_starAlgHom H _).mpr
    ⟨extendCosetGroupAlgebraHom ρ hρ, fun _ ↦ rfl⟩

variable (G) in
/-- The quasi-regular unitary representation $\lambda_{G/H} : G \to \mathcal{U}(\ell^2(G/H))$
acting by $(\lambda_{G/H}(g)\xi)(xH) = \xi(g^{-1}xH)$. -/
def lambdaTwoUnitary (H : Subgroup G) : G →* unitary (L2Coset G H →L[ℂ] L2Coset G H) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := cosetLeftShift (G := G) (H := H) (p := 2)
      map_one' := cosetLeftShift_one, map_mul' := cosetLeftShift_mul }

/-- Coercion of `lambdaTwoUnitary G H g` to a bounded linear operator on `L2Coset G H`. -/
lemma coe_lambdaTwoUnitary (H : Subgroup G) (g : G) :
    (lambdaTwoUnitary G H g : L2Coset G H →L[ℂ] L2Coset G H) =
      (cosetLeftShift (G := G) (H := H) (p := 2) g : L2Coset G H →L[ℂ] L2Coset G H) := by rfl

/-- Pointwise evaluation of `lambdaTwoUnitary G H g` on `L2Coset G H`. -/
@[simp] theorem lambdaTwoUnitary_apply_apply (H : Subgroup G) (g : G) (u : L2Coset G H)
    (q : G ⧸ H) :
    (lambdaTwoUnitary G H g : L2Coset G H →L[ℂ] L2Coset G H) u q = u (g⁻¹ • q) := by
  rw [coe_lambdaTwoUnitary]; exact cosetLeftShift_apply g u q

/-- Integrating `lambdaTwoUnitary G H` to $\ell^1(G)$ recovers `lambdaLpHom G H 2`. -/
theorem unitaryRepToL1_lambdaTwoUnitary (H : Subgroup G) :
    unitaryRepToL1 (lambdaTwoUnitary G H) = lambdaLpHom G H 2 := by
  refine AlgHom.ext fun f ↦ DFunLike.congr_fun (clm_l1_eq_of_single
    (φ := unitaryRepToL1CLM (lambdaTwoUnitary G H))
    (ψ := { toLinearMap := (lambdaLpHom G H 2).toLinearMap, cont := continuous_lambdaLpHom H 2 })
    fun g c ↦ by
      rw [unitaryRepToL1CLM_single, coe_lambdaTwoUnitary]
      exact (lambdaLpHom_single H 2 g c).symm) f

/-- The quasi-regular representation `lambdaTwoUnitary G H` is a $(G, H)$-representation. -/
theorem isGHRepresentation_lambdaTwoUnitary (H : Subgroup G) :
    IsGHRepresentation H (lambdaTwoUnitary G H) := fun f hf ↦ by
  rw [unitaryRepToL1_lambdaTwoUnitary]
  exact (lambdaLpHom_eq_zero_iff_mem_cosetKernelSubmodule H 2 f).mpr hf

end IntegratedRepresentations

/-! ### Full and reduced coset $C^*$-algebras `C*(G:H)` and `C^*_{λ_{G/H}}(G)` -/

section CosetCStarAlgebras

variable (G : Type*) [Group G]

/-- The full coset $C^*$-algebra $C^*(G:H)$, the universal enveloping $C^*$-algebra of
$\ell^1(G:H)$. -/
abbrev CosetGroupCStarAlgebra (H : Subgroup G) : Type _ :=
  StarAlgebra.EnvelopingCStarAlgebra (CosetL1Algebra G H)

variable {G}

/-- The canonical unital $*$-homomorphism $\ell^1(G:H) \to C^*(G:H)$. -/
def toCosetGroupCStar (H : Subgroup G) : CosetL1Algebra G H →⋆ₐ[ℂ] CosetGroupCStarAlgebra G H :=
  StarAlgebra.toEnveloping (CosetL1Algebra G H)

/-- `toCosetGroupCStar H` coincides with `StarAlgebra.toEnveloping (CosetL1Algebra G H)`. -/
theorem toCosetGroupCStar_eq_toEnveloping (H : Subgroup G) :
    toCosetGroupCStar H = StarAlgebra.toEnveloping (CosetL1Algebra G H) := by rfl

/-- The canonical unital $*$-homomorphism $\mathbb{C}[G] \to C^*(G:H)$. -/
def groupAlgebraToCosetGroupCStar (H : Subgroup G) :
    CStarAlgebra.GroupAlgebra G →⋆ₐ[ℂ] CosetGroupCStarAlgebra G H :=
  (toCosetGroupCStar H).comp (groupAlgebraToCosetL1 G H)

/-- Evaluation of `groupAlgebraToCosetGroupCStar`. -/
@[simp] theorem groupAlgebraToCosetGroupCStar_apply (H : Subgroup G)
    (f : CStarAlgebra.GroupAlgebra G) :
    groupAlgebraToCosetGroupCStar H f =
      toCosetGroupCStar H (groupAlgebraToCosetL1 G H f) := by rfl

/-- The canonical unitary embedding $G \to \mathcal{U}(C^*(G:H))$. -/
def CosetGroupCStarAlgebra.ofGroup (H : Subgroup G) :
    G →* unitary (CosetGroupCStarAlgebra G H) :=
  (Unitary.map (StarMonoidHom.ofClass (toCosetGroupCStar H))).toMonoidHom.comp
    (CosetL1Algebra.ofGroup H)

/-- Coercion of `CosetGroupCStarAlgebra.ofGroup H g` into `CosetGroupCStarAlgebra G H`. -/
@[simp] theorem CosetGroupCStarAlgebra.coe_ofGroup (H : Subgroup G) (g : G) :
    (CosetGroupCStarAlgebra.ofGroup H g : CosetGroupCStarAlgebra G H) =
      toCosetGroupCStar H (cosetMap G H (MonoidLpOneAlgebra.single g 1)) := by rfl

/-- Two unital $*$-homomorphisms out of `CosetL1Algebra G H` agree if they agree on all coset
point masses `cosetMap G H (single g 1)`. -/
@[ext] theorem CosetL1Algebra.hom_ext {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    {φ ψ : CosetL1Algebra G H →⋆ₐ[ℂ] A}
    (h : ∀ g : G, φ (cosetMap G H (MonoidLpOneAlgebra.single g 1)) =
      ψ (cosetMap G H (MonoidLpOneAlgebra.single g 1))) : φ = ψ := by
  ext a; obtain ⟨f, rfl⟩ := cosetMap_surjective H a
  exact cosetL1_hom_comp_cosetMap_eq_of_single φ
    ⟨ψ.toLinearMap.comp (cosetMap G H).toLinearMap,
      (StarAlgebra.continuous_starHom ψ).comp (continuous_cosetMap H)⟩
    (fun g c ↦ by
      have hs : MonoidLpOneAlgebra.single g c = c • MonoidLpOneAlgebra.single g 1 := by
        simpa only [mul_one] using MonoidLpOneAlgebra.single_smul g c (1 : ℂ)
      change φ (cosetMap G H _) = ψ (cosetMap G H _)
      rw [hs, map_smul, map_smul, map_smul, h g]) f

/-- Two unital $*$-homomorphisms out of `CosetGroupCStarAlgebra G H` agree if they agree on
`CosetGroupCStarAlgebra.ofGroup H g` for all `g : G`. -/
@[ext] theorem CosetGroupCStarAlgebra.hom_ext {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    {φ ψ : CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] A}
    (h : ∀ g : G, φ (CosetGroupCStarAlgebra.ofGroup H g) =
      ψ (CosetGroupCStarAlgebra.ofGroup H g)) : φ = ψ :=
  StarAlgebra.enveloping_hom_ext (CosetL1Algebra.hom_ext h)

/-- Universal lift of a $(G, H)$-representation to $C^*(G:H) \to \mathcal{B}(\mathcal{H})$. -/
def cosetGroupCStarLiftOfGHRep (H : Subgroup G) {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {π : G →* unitary (ℋ →L[ℂ] ℋ)}
    (hπ : IsGHRepresentation H π) : CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ) :=
  StarAlgebra.envelopingLiftEquiv.symm hπ.toCosetL1Hom

/-- `cosetGroupCStarLiftOfGHRep` extends `hπ.toCosetL1Hom` along `toCosetGroupCStar`. -/
@[simp] theorem cosetGroupCStarLiftOfGHRep_toCosetGroupCStar (H : Subgroup G) {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π) (a : CosetL1Algebra G H) :
    cosetGroupCStarLiftOfGHRep H hπ (toCosetGroupCStar H a) = hπ.toCosetL1Hom a :=
  StarAlgebra.envelopingLiftEquiv_symm_apply _ _

/-- `cosetGroupCStarLiftOfGHRep` sends `CosetGroupCStarAlgebra.ofGroup H g` to `π g`. -/
theorem cosetGroupCStarLiftOfGHRep_ofGroup (H : Subgroup G) {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {π : G →* unitary (ℋ →L[ℂ] ℋ)} (hπ : IsGHRepresentation H π) (g : G) :
    cosetGroupCStarLiftOfGHRep H hπ (CosetGroupCStarAlgebra.ofGroup H g) = π g := by
  simp [CosetGroupCStarAlgebra.coe_ofGroup]

/-- Bijective correspondence between $(G, H)$-representations on $\mathcal{H}$ and unital
$*$-homomorphisms $C^*(G:H) \to \mathcal{B}(\mathcal{H})$. -/
def cosetGroupCStarLiftEquiv (H : Subgroup G) (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] :
    { π : G →* unitary (ℋ →L[ℂ] ℋ) // IsGHRepresentation H π } ≃
      (CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) where
  toFun π := cosetGroupCStarLiftOfGHRep H π.2
  invFun φ :=
    ⟨(Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp (CosetGroupCStarAlgebra.ofGroup H),
      (isGHRepresentation_iff_exists_cosetL1_starAlgHom H _).mpr
        ⟨φ.comp (toCosetGroupCStar H), fun _ ↦ rfl⟩⟩
  left_inv π := by ext g : 3; exact cosetGroupCStarLiftOfGHRep_ofGroup H π.2 g
  right_inv φ := by ext g; simp

/-- Three-way equivalence characterizing $(G, H)$-representations via $\ell^1(G)$, $\ell^1(G:H)$,
and $C^*(G:H)$. -/
theorem tfae_isGHRepresentation (H : Subgroup G) {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (π : G →* unitary (ℋ →L[ℂ] ℋ)) :
    List.TFAE [IsGHRepresentation H π,
      ∃ ρ : CosetL1Algebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ),
        ∀ g : G, ρ (cosetMap G H (MonoidLpOneAlgebra.single g 1)) = π g,
      ∃ φ : CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ),
        ∀ g : G, φ (CosetGroupCStarAlgebra.ofGroup H g) = π g] := by
  tfae_have 1 ↔ 2 := isGHRepresentation_iff_exists_cosetL1_starAlgHom H π
  tfae_have 1 → 3 := fun hπ ↦ ⟨cosetGroupCStarLiftOfGHRep H hπ, fun g ↦ by simp⟩
  tfae_have 3 → 2 := fun ⟨φ, hg⟩ ↦ ⟨φ.comp (toCosetGroupCStar H), hg⟩; tfae_finish

variable (G) in
/-- The reduced coset $C^*$-algebra $C^*_{\lambda_{G/H}}(G)$, defined as the norm-closure of
$\widetilde{\lambda}_{G/H}(\ell^1(G:H))$ inside $\mathcal{B}(\ell^2(G/H))$. -/
@[expose] def ReducedCosetCStarAlgebra (H : Subgroup G) : Type _ :=
  (lambdaTwoQuotStar G H).range.topologicalClosure

namespace ReducedCosetCStarAlgebra

variable {H : Subgroup G}

/-- Unital $C^*$-algebra structure on `ReducedCosetCStarAlgebra G H`. -/
instance instCStarAlgebra : CStarAlgebra (ReducedCosetCStarAlgebra G H) :=
  let c := StarSubalgebra.cstarAlgebra (lambdaTwoQuotStar G H).range.topologicalClosure
    (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let nr : NormedRing (ReducedCosetCStarAlgebra G H) :=
    { toRing := c.toNormedRing.toRing, toMetricSpace := c.toNormedRing.toMetricSpace
      norm := c.norm, dist_eq := c.dist_eq, norm_mul_le := c.norm_mul_le }
  let st : StarRing (ReducedCosetCStarAlgebra G H) :=
    { star := c.star, star_involutive := c.star_involutive, star_mul := c.star_mul
      star_add := c.star_add }
  let na : NormedAlgebra ℂ (ReducedCosetCStarAlgebra G H) :=
    { smul := c.smul, algebraMap := c.algebraMap, commutes' := c.commutes'
      smul_def' := c.smul_def', norm_smul_le := c.norm_smul_le }
  { toNormedRing := nr, toStarRing := st, toCompleteSpace := c.toCompleteSpace
    toCStarRing := { norm_mul_self_le := c.norm_mul_self_le }, toNormedAlgebra := na
    toStarModule := { star_smul := c.star_smul } }

/-- Canonical spectral `PartialOrder` on `ReducedCosetCStarAlgebra G H`. -/
instance instPartialOrder : PartialOrder (ReducedCosetCStarAlgebra G H) :=
  CStarAlgebra.spectralOrder (ReducedCosetCStarAlgebra G H)

/-- Canonical `StarOrderedRing` structure on `ReducedCosetCStarAlgebra G H`. -/
instance instStarOrderedRing : StarOrderedRing (ReducedCosetCStarAlgebra G H) :=
  CStarAlgebra.spectralOrderedRing (ReducedCosetCStarAlgebra G H)

/-- Canonical isometric unital $*$-algebra embedding into $\mathcal{B}(\ell^2(G/H))$. -/
@[expose] def subtype (H : Subgroup G) :
    ReducedCosetCStarAlgebra G H →⋆ₐ[ℂ] (L2Coset G H →L[ℂ] L2Coset G H) :=
  (lambdaTwoQuotStar G H).range.topologicalClosure.subtype

/-- Coercion of `ReducedCosetCStarAlgebra G H` to a bounded linear operator on `L2Coset G H`. -/
instance instCoeOut : CoeOut (ReducedCosetCStarAlgebra G H) (L2Coset G H →L[ℂ] L2Coset G H) where
  coe x := subtype H x

/-- Every element of `ReducedCosetCStarAlgebra G H` lies in the closure of `lambdaTwoQuotStar`. -/
theorem subtype_mem (x : ReducedCosetCStarAlgebra G H) :
    subtype H x ∈ (lambdaTwoQuotStar G H).range.topologicalClosure := x.2

/-- `ReducedCosetCStarAlgebra.subtype` is injective. -/
theorem subtype_injective (H : Subgroup G) :
    Function.Injective (subtype H) := Subtype.val_injective

/-- `ReducedCosetCStarAlgebra.subtype` is an isometry. -/
theorem subtype_isometry (H : Subgroup G) : Isometry (subtype H) := isometry_subtype_coe

/-- `ReducedCosetCStarAlgebra.subtype` preserves norms. -/
@[simp, grind =] theorem norm_subtype (H : Subgroup G) (x : ReducedCosetCStarAlgebra G H) :
    ‖subtype H x‖ = ‖x‖ := (subtype_isometry H).norm_map_of_map_zero (map_zero _) x

/-- Extensionality for `ReducedCosetCStarAlgebra G H` via `subtype`. -/
@[ext] theorem ext {x y : ReducedCosetCStarAlgebra G H} (h : subtype H x = subtype H y) : x = y :=
  subtype_injective H h

/-- `ReducedCosetCStarAlgebra G H` is unconditionally nontrivial, witnessed on $\delta_H$. -/
instance instNontrivial : Nontrivial (ReducedCosetCStarAlgebra G H) := by
  classical
  refine nontrivial_of_ne 1 0 fun h10 ↦ one_ne_zero (α := ℂ) ?_
  have hsub : (1 : L2Coset G H →L[ℂ] L2Coset G H) = 0 := by simpa using congrArg (subtype H) h10
  simpa [one_apply_eq_self, zero_apply, lp.single_apply_self] using
    congrArg (fun T : L2Coset G H →L[ℂ] L2Coset G H ↦
      T (lp.single 2 ((1 : G) : G ⧸ H) (1 : ℂ)) ((1 : G) : G ⧸ H)) hsub

end ReducedCosetCStarAlgebra

/-- The canonical faithful contractive $*$-homomorphism
$\ell^1(G:H) \hookrightarrow C^*_{\lambda_{G/H}}(G)$. -/
@[expose] def cosetL1ToReduced (H : Subgroup G) :
    CosetL1Algebra G H →⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H :=
  (StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure _)).comp
    (lambdaTwoQuotStar G H).rangeRestrict

/-- `ReducedCosetCStarAlgebra.subtype` after `cosetL1ToReduced` equals `lambdaTwoQuotStar`. -/
@[simp, grind =] theorem subtype_cosetL1ToReduced (H : Subgroup G) (a : CosetL1Algebra G H) :
    ReducedCosetCStarAlgebra.subtype H (cosetL1ToReduced H a) = lambdaTwoQuotStar G H a := by rfl

/-- `cosetL1ToReduced H` is injective. -/
theorem cosetL1ToReduced_injective (H : Subgroup G) :
    Function.Injective (cosetL1ToReduced H) := fun _ _ h ↦ lambdaLpQuot_injective H 2 (by
  simpa only [subtype_cosetL1ToReduced, lambdaTwoQuotStar_apply] using
    congrArg (ReducedCosetCStarAlgebra.subtype H) h)

/-- `cosetL1ToReduced H` is contractive. -/
theorem norm_cosetL1ToReduced_le (H : Subgroup G) (a : CosetL1Algebra G H) :
    ‖cosetL1ToReduced H a‖ ≤ ‖a‖ := by
  rw [← ReducedCosetCStarAlgebra.norm_subtype, subtype_cosetL1ToReduced, lambdaTwoQuotStar_apply]
  exact norm_lambdaLpQuot_le H 2 a

/-- `cosetL1ToReduced H` has dense range in `ReducedCosetCStarAlgebra G H`. -/
theorem denseRange_cosetL1ToReduced (H : Subgroup G) :
    DenseRange (cosetL1ToReduced H) := fun x ↦ by
  rw [Metric.mem_closure_range_iff]; intro ε hε
  obtain ⟨a, hdist⟩ := Metric.mem_closure_range_iff.mp x.2 ε hε
  refine ⟨a, ?_⟩; rw [dist_eq_norm] at hdist ⊢
  rwa [← ReducedCosetCStarAlgebra.norm_subtype, map_sub, subtype_cosetL1ToReduced]

/-- The canonical quotient $*$-homomorphism
$C^*(G:H) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$. -/
def canonicalCosetQuotient (H : Subgroup G) :
    CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] ReducedCosetCStarAlgebra G H :=
  StarAlgebra.envelopingLiftEquiv.symm (cosetL1ToReduced H)

/-- `canonicalCosetQuotient` extends `cosetL1ToReduced` along `toCosetGroupCStar`. -/
@[simp, grind =] theorem canonicalCosetQuotient_toCosetGroupCStar (H : Subgroup G)
    (a : CosetL1Algebra G H) :
    canonicalCosetQuotient H (toCosetGroupCStar H a) = cosetL1ToReduced H a :=
  StarAlgebra.envelopingLiftEquiv_symm_apply (cosetL1ToReduced H) a

/-- `canonicalCosetQuotient` has dense range. -/
theorem denseRange_canonicalCosetQuotient (H : Subgroup G) :
    DenseRange (canonicalCosetQuotient H) :=
  (denseRange_cosetL1ToReduced H).mono fun _ hy ↦ by
    obtain ⟨a, rfl⟩ := hy
    exact ⟨toCosetGroupCStar H a, canonicalCosetQuotient_toCosetGroupCStar H a⟩

/-- The canonical quotient $C^*(G:H) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$ is surjective. -/
theorem surjective_canonicalCosetQuotient (H : Subgroup G) :
    Function.Surjective (canonicalCosetQuotient H) :=
  CStarAlgebra.surjective_of_denseRange_starAlgHom (canonicalCosetQuotient H)
    (denseRange_canonicalCosetQuotient H)

/-- `CosetL1Algebra G H` is $*$-semisimple via `cosetL1ToReduced`. -/
instance instIsStarSemisimpleCosetL1Algebra {H : Subgroup G} :
    StarAlgebra.IsStarSemisimple (CosetL1Algebra G H) := by
  rw [StarAlgebra.isStarSemisimple_iff_injective_toEnveloping]; intro a b h
  exact cosetL1ToReduced_injective H <| by
    simpa only [canonicalCosetQuotient_toCosetGroupCStar] using congrArg
      (canonicalCosetQuotient H) (show toCosetGroupCStar H a = toCosetGroupCStar H b from h)

/-- `CosetGroupCStarAlgebra G H` is unconditionally nontrivial. -/
theorem nontrivial_cosetGroupCStarAlgebra (H : Subgroup G) :
    Nontrivial (CosetGroupCStarAlgebra G H) :=
  Function.Surjective.nontrivial (surjective_canonicalCosetQuotient H)

/-- Two unital $*$-homomorphisms out of `ReducedCosetCStarAlgebra G H` agree if they agree on
coset generators `cosetL1ToReduced H (cosetMap G H (single g 1))`. -/
@[ext] theorem ReducedCosetCStarAlgebra.hom_ext {H : Subgroup G} {A : Type*} [CStarAlgebra A]
    {φ ψ : ReducedCosetCStarAlgebra G H →⋆ₐ[ℂ] A}
    (h : ∀ g : G, φ (cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) =
      ψ (cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1)))) : φ = ψ := by
  have hcomp : φ.comp (canonicalCosetQuotient H) = ψ.comp (canonicalCosetQuotient H) := by
    ext g; simpa [CosetGroupCStarAlgebra.coe_ofGroup] using h g
  ext x; obtain ⟨y, rfl⟩ := surjective_canonicalCosetQuotient H x
  exact DFunLike.congr_fun hcomp y

end CosetCStarAlgebras

/-! ### Normal-subgroup canonical isomorphisms -/

section NormalIsomorphisms

variable {G : Type*} [Group G]

private lemma mapDomain_quotientMk_ofConv_apply (H : Subgroup G) [H.Normal]
    (f : MonoidLpOneAlgebra ℂ G) (x : G) :
    (MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H) f).ofConv (x : G ⧸ H) =
      ∑' h : H, f.ofConv (x * (h : G)) := by
  rw [MonoidLpOneAlgebra.ofConv_mapDomain_apply]
  let e : H ≃ {g : G // QuotientGroup.mk' H g = (x : G ⧸ H)} :=
    ⟨fun h ↦ ⟨x * h, by simp [QuotientGroup.mk'_apply]⟩,
     fun g ↦ ⟨x⁻¹ * g.1, by simpa using Subgroup.inv_mem H (QuotientGroup.eq.mp g.2)⟩,
     fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  exact (e.tsum_eq fun g ↦ f.ofConv g.1).symm

private lemma mapDomain_quotientMk_eq_zero_iff (H : Subgroup G) [H.Normal]
    (f : MonoidLpOneAlgebra ℂ G) :
    MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H) f = 0 ↔
      f ∈ cosetKernelSubmodule G H := by
  refine ⟨fun hf ↦ (mem_cosetKernelSubmodule_iff H f).mpr fun x y ↦ ?_, fun hf ↦ ?_⟩
  · let e : H ≃ H := ⟨fun h ↦ ⟨y⁻¹ * h * y, (‹H.Normal›).conj_mem' h.1 h.2 y⟩,
      fun h ↦ ⟨y * h * y⁻¹, (‹H.Normal›).conj_mem h.1 h.2 y⟩,
      fun _ ↦ by ext; group, fun _ ↦ by ext; group⟩
    simp_rw [show ∀ h : H, x * (h : G) * y = (x * y) * (e h : G) from fun h ↦ by
      change x * (h : G) * y = (x * y) * (y⁻¹ * (h : G) * y); group]
    rw [e.tsum_eq fun h : H ↦ f.ofConv (x * y * (h : G)),
      ← mapDomain_quotientMk_ofConv_apply H f (x * y), hf, MonoidLpOneAlgebra.ofConv_zero_apply]
  · rw [mem_cosetKernelSubmodule_iff] at hf; ext q; refine QuotientGroup.induction_on q fun x ↦ ?_
    rw [mapDomain_quotientMk_ofConv_apply, MonoidLpOneAlgebra.ofConv_zero_apply]
    simpa only [mul_one] using hf x 1

private lemma mapDomain_l1Star {K : Type*} [Group K] (φ : G →* K) (f : MonoidLpOneAlgebra ℂ G) :
    MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) φ (l1Star f) =
      l1Star (MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) φ f) :=
  let M := MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) φ
  addMonoidHom_l1_eq_of_single (φ := M.toAddMonoidHom.comp (l1StarAddMonoidHom G))
    (ψ := (l1StarAddMonoidHom K).comp M.toAddMonoidHom)
    ((MonoidLpOneAlgebra.continuous_mapDomain φ).comp isometry_l1Star.continuous)
    (isometry_l1Star.continuous.comp (MonoidLpOneAlgebra.continuous_mapDomain φ))
    (fun _ _ ↦ by simp [M, l1StarAddMonoidHom, MonoidLpOneAlgebra.mapDomain_single]) f

private lemma mapDomain_quotientMk_out (H : Subgroup G) [H.Normal]
    (b : MonoidLpOneAlgebra ℂ (G ⧸ H)) :
    MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H)
        (MonoidLpOneAlgebra.mapDomainLinear Quotient.out b) = b := by
  rw [MonoidLpOneAlgebra.mapDomain_def, MonoidLpOneAlgebra.mapDomainLinear_mapDomainLinear,
    show (QuotientGroup.mk' H : G → G ⧸ H) ∘ Quotient.out = id from funext QuotientGroup.out_eq',
    MonoidLpOneAlgebra.mapDomainLinear_id, ContinuousLinearMap.id_apply]

/-- When $H$ is normal in $G$, $G \twoheadrightarrow G/H$ induces an isometric algebra isomorphism
$\ell^1(G:H) \cong \ell^1(G/H)$. -/
def cosetL1NormalAlgEquiv (H : Subgroup G) [H.Normal] :
    CosetL1Algebra G H ≃ₐ[ℂ] MonoidLpOneAlgebra ℂ (G ⧸ H) :=
  let Φ := liftCosetMap (MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H))
    fun _ hf ↦ (mapDomain_quotientMk_eq_zero_iff H _).mpr hf
  AlgEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).mpr fun a ha ↦ by
      obtain ⟨f, rfl⟩ := cosetMap_surjective H a; rw [liftCosetMap_cosetMap] at ha
      exact (cosetMap_eq_zero_iff H f).mpr ((mapDomain_quotientMk_eq_zero_iff H f).mp ha),
    fun b ↦ ⟨cosetMap G H (MonoidLpOneAlgebra.mapDomainLinear Quotient.out b), by
      dsimp only [Φ]; rw [liftCosetMap_cosetMap, mapDomain_quotientMk_out]⟩⟩

/-- Evaluation of `cosetL1NormalAlgEquiv` on `cosetMap G H f`. -/
@[simp] theorem cosetL1NormalAlgEquiv_cosetMap (H : Subgroup G) [H.Normal]
    (f : MonoidLpOneAlgebra ℂ G) : cosetL1NormalAlgEquiv H (cosetMap G H f) =
      MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H) f :=
  liftCosetMap_cosetMap _ (fun _ hf ↦ (mapDomain_quotientMk_eq_zero_iff H _).mpr hf) f

/-- Evaluation of `cosetL1NormalAlgEquiv` on `groupAlgebraToCosetL1` monomials. -/
theorem cosetL1NormalAlgEquiv_groupAlgebraToCosetL1_single (H : Subgroup G) [H.Normal]
    (g : G) (c : ℂ) :
    cosetL1NormalAlgEquiv H (groupAlgebraToCosetL1 G H (CStarAlgebra.GroupAlgebra.single g c)) =
      MonoidLpOneAlgebra.single (g : G ⧸ H) c := by
  simp [groupAlgebraToCosetL1_apply, QuotientGroup.mk'_apply]

/-- `cosetL1NormalAlgEquiv H` intertwines `star` with `l1Star`. -/
@[simp] theorem cosetL1NormalAlgEquiv_star (H : Subgroup G) [H.Normal] (a : CosetL1Algebra G H) :
    cosetL1NormalAlgEquiv H (star a) = l1Star (cosetL1NormalAlgEquiv H a) := by
  obtain ⟨f, rfl⟩ := cosetMap_surjective H a; rw [← cosetMap_l1Star,
    cosetL1NormalAlgEquiv_cosetMap, cosetL1NormalAlgEquiv_cosetMap, mapDomain_l1Star]

private lemma norm_tildeCosetSum_le_cosetMap (H : Subgroup G) (f : MonoidLpOneAlgebra ℂ G) :
    ‖tildeCosetSum H f‖ ≤ ‖cosetMap G H f‖ := by
  classical
  rw [← lambdaLpHom_one_single_one H f, ← lambdaLpQuot_cosetMap H 1 f]
  have hδ : ‖(lp.single 1 ((1 : G) : G ⧸ H) (1 : ℂ) : LpCoset G H 1)‖ = 1 := by simp
  exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hδ, mul_one])).trans
    (norm_lambdaLpQuot_le H 1 _)

/-- `cosetL1NormalAlgEquiv H` is an isometry: `‖cosetL1NormalAlgEquiv H a‖ = ‖a‖`. -/
@[simp] theorem norm_cosetL1NormalAlgEquiv (H : Subgroup G) [H.Normal] (a : CosetL1Algebra G H) :
    ‖cosetL1NormalAlgEquiv H a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, rfl⟩ := cosetMap_surjective H a
    have hnorm : ‖cosetL1NormalAlgEquiv H (cosetMap G H f)‖ = ‖tildeCosetSum H f‖ := by
      rw [cosetL1NormalAlgEquiv_cosetMap, MonoidLpOneAlgebra.norm_def]; congr 1; ext q
      refine QuotientGroup.induction_on q fun x ↦ ?_
      rw [mapDomain_quotientMk_ofConv_apply, tildeCosetSum_apply_mk]
    exact hnorm ▸ norm_tildeCosetSum_le_cosetMap H f
  · let f₀ := MonoidLpOneAlgebra.mapDomainLinear Quotient.out (cosetL1NormalAlgEquiv H a)
    have hf₀ : cosetMap G H f₀ = a := (cosetL1NormalAlgEquiv H).injective <| by
      rw [cosetL1NormalAlgEquiv_cosetMap]; exact mapDomain_quotientMk_out H _
    exact (hf₀ ▸ norm_cosetMap_le H f₀).trans_eq
      (MonoidLpOneAlgebra.norm_mapDomainLinear_of_injective Quotient.out_injective _)

private lemma cosetKernelSubmodule_bot_eq_bot (Q : Type*) [Group Q] :
    cosetKernelSubmodule Q ⊥ = ⊥ := by
  rw [eq_bot_iff]; intro b hb; rw [mem_cosetKernelSubmodule_iff] at hb; rw [Submodule.mem_bot]
  ext q; have h1 := hb q 1
  rw [tsum_eq_single (1 : (⊥ : Subgroup Q)) fun _ hne ↦ False.elim (hne (Subsingleton.elim _ 1))]
    at h1; simpa using h1

/-- When $H$ is normal in $G$, $\ell^1(G:H)$ is isometrically $*$-isomorphic to
`CosetL1Algebra (G ⧸ H) ⊥`. -/
def cosetL1NormalStarAlgEquiv (H : Subgroup G) [H.Normal] :
    CosetL1Algebra G H ≃⋆ₐ[ℂ] CosetL1Algebra (G ⧸ H) ⊥ :=
  let e := (cosetL1NormalAlgEquiv H).trans <| AlgEquiv.ofBijective (cosetMap (G ⧸ H) ⊥)
    ⟨(injective_iff_map_eq_zero _).mpr fun b hb ↦ by
        have hmem : b ∈ cosetKernelSubmodule (G ⧸ H) ⊥ := (cosetMap_eq_zero_iff ⊥ b).mp hb
        rwa [cosetKernelSubmodule_bot_eq_bot, Submodule.mem_bot] at hmem, cosetMap_surjective ⊥⟩
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_mul' := e.map_mul, map_add' := e.map_add, map_smul' := fun c a ↦ map_smul e c a,
    map_star' := fun a ↦ by
      change cosetMap (G ⧸ H) ⊥ (cosetL1NormalAlgEquiv H (star a)) =
        star (cosetMap (G ⧸ H) ⊥ (cosetL1NormalAlgEquiv H a))
      rw [cosetL1NormalAlgEquiv_star, cosetMap_l1Star] }

/-- `cosetL1NormalStarAlgEquiv H` sends `cosetMap G H f` to the quotient pushforward. -/
@[simp] theorem cosetL1NormalStarAlgEquiv_cosetMap (H : Subgroup G) [H.Normal]
    (f : MonoidLpOneAlgebra ℂ G) : cosetL1NormalStarAlgEquiv H (cosetMap G H f) =
      cosetMap (G ⧸ H) ⊥ (MonoidLpOneAlgebra.mapDomain (𝕜 := ℂ) (QuotientGroup.mk' H) f) := by
  change cosetMap (G ⧸ H) ⊥ (cosetL1NormalAlgEquiv H (cosetMap G H f)) = _
  rw [cosetL1NormalAlgEquiv_cosetMap]

/-- `cosetL1NormalStarAlgEquiv H` is an isometry. -/
@[simp] theorem norm_cosetL1NormalStarAlgEquiv (H : Subgroup G) [H.Normal]
    (a : CosetL1Algebra G H) : ‖cosetL1NormalStarAlgEquiv H a‖ = ‖a‖ := by
  have hiso : ∀ b : MonoidLpOneAlgebra ℂ (G ⧸ H), ‖cosetMap (G ⧸ H) ⊥ b‖ = ‖b‖ := fun b ↦
    le_antisymm (norm_cosetMap_le ⊥ b) <| by
      refine (le_of_eq ?_).trans (norm_tildeCosetSum_le_cosetMap (⊥ : Subgroup (G ⧸ H)) b)
      rw [lp.norm_eq_tsum_rpow (p := 1) (by simp), ENNReal.toReal_one, div_one, Real.rpow_one,
        ← MonoidLpOneAlgebra.tsum_norm_ofConv b]
      have hq : ∀ q, ‖tildeCosetSum (⊥ : Subgroup (G ⧸ H)) b q‖ ^ (1 : ℝ) =
          ‖b.ofConv (QuotientGroup.quotientBot q)‖ := fun q ↦ QuotientGroup.induction_on q
        fun _ ↦ by
          rw [Real.rpow_one, tildeCosetSum_apply_mk, tsum_eq_single (1 : (⊥ : Subgroup (G ⧸ H)))
            fun _ hne ↦ False.elim (hne (Subsingleton.elim _ 1))]
          simp only [OneMemClass.coe_one, mul_one]; rfl
      simp_rw [hq]; exact ((QuotientGroup.quotientBot.toEquiv).tsum_eq fun x ↦ ‖b.ofConv x‖).symm
  change ‖cosetMap (G ⧸ H) ⊥ (cosetL1NormalAlgEquiv H a)‖ = ‖a‖
  rw [hiso, norm_cosetL1NormalAlgEquiv]

private def cosetGroupCStarNormalHom (H : Subgroup G) [H.Normal] :
    CosetGroupCStarAlgebra G H →⋆ₐ[ℂ] CStarAlgebra.GroupCStarAlgebra (G ⧸ H) :=
  let u := CStarAlgebra.GroupCStarAlgebra.ofGroup (G ⧸ H)
  StarAlgebra.envelopingLiftEquiv.symm
    { toAlgHom := (unitaryRepToL1CStar u).comp (cosetL1NormalAlgEquiv H).toAlgHom
      map_star' := fun a ↦ by
        change unitaryRepToL1CStar u (cosetL1NormalAlgEquiv H (star a)) =
          star (unitaryRepToL1CStar u (cosetL1NormalAlgEquiv H a))
        rw [cosetL1NormalAlgEquiv_star, unitaryRepToL1CStar_l1Star] }

private lemma cosetGroupCStarNormalHom_single (H : Subgroup G) [H.Normal] (g : G) :
    cosetGroupCStarNormalHom H
        (toCosetGroupCStar H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) =
      CStarAlgebra.GroupCStarAlgebra.ofGroup (G ⧸ H) (g : G ⧸ H) := by
  dsimp [cosetGroupCStarNormalHom, toCosetGroupCStar]
  rw [StarAlgebra.envelopingLiftEquiv_symm_apply]
  change unitaryRepToL1CLM (CStarAlgebra.GroupCStarAlgebra.ofGroup (G ⧸ H))
      (cosetL1NormalAlgEquiv H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) = _
  rw [cosetL1NormalAlgEquiv_cosetMap, MonoidLpOneAlgebra.mapDomain_single,
    QuotientGroup.mk'_apply, unitaryRepToL1CLM_single, one_smul]

private lemma ker_ofGroup_normal (H : Subgroup G) [H.Normal] :
    H ≤ (CosetGroupCStarAlgebra.ofGroup H).ker := fun h hh ↦ Subtype.ext <| by
  change toCosetGroupCStar H (cosetMap G H (MonoidLpOneAlgebra.single h 1)) = 1
  have hcoset : cosetMap G H (MonoidLpOneAlgebra.single h 1) = 1 :=
    (cosetL1NormalAlgEquiv H).injective <| by
      rw [cosetL1NormalAlgEquiv_cosetMap, map_one, MonoidLpOneAlgebra.mapDomain_single,
        MonoidLpOneAlgebra.one_def, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).mpr hh]
  rw [hcoset, map_one]

/-- When $H$ is normal in $G$, $C^*(G:H)$ is canonically $*$-isomorphic to $C^*(G/H)$. -/
def cosetGroupCStarNormalEquiv (H : Subgroup G) [H.Normal] :
    CosetGroupCStarAlgebra G H ≃⋆ₐ[ℂ] CStarAlgebra.GroupCStarAlgebra (G ⧸ H) :=
  let ψ := CStarAlgebra.GroupCStarAlgebra.lift
    (QuotientGroup.lift H (CosetGroupCStarAlgebra.ofGroup H) (ker_ofGroup_normal H))
  have hψg (g : G) : ψ (CStarAlgebra.GroupCStarAlgebra.ofGroup (G ⧸ H) (g : G ⧸ H)) =
      toCosetGroupCStar H (cosetMap G H (MonoidLpOneAlgebra.single g 1)) :=
    CStarAlgebra.GroupCStarAlgebra.lift_ofGroup _ _
  StarAlgEquiv.ofStarAlgHom (cosetGroupCStarNormalHom H) ψ
    (by ext g; simp only [StarAlgHom.comp_apply, CosetGroupCStarAlgebra.coe_ofGroup]
        rw [cosetGroupCStarNormalHom_single H g, hψg g]; rfl)
    (by ext q; refine QuotientGroup.induction_on q fun g ↦ ?_
        simp only [StarAlgHom.comp_apply]; rw [hψg g, cosetGroupCStarNormalHom_single H g]; rfl)

/-- `cosetGroupCStarNormalEquiv H` sends coset generators to quotient-group generators. -/
@[simp] theorem cosetGroupCStarNormalEquiv_toCosetGroupCStar_single (H : Subgroup G) [H.Normal]
    (g : G) : cosetGroupCStarNormalEquiv H
      (toCosetGroupCStar H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) =
      CStarAlgebra.GroupCStarAlgebra.ofGroup (G ⧸ H) (g : G ⧸ H) :=
  cosetGroupCStarNormalHom_single H g

private lemma subtype_canonicalCosetQuotient_eq_leftRegularHom (H : Subgroup G) [H.Normal] :
    (ReducedCosetCStarAlgebra.subtype H).comp (canonicalCosetQuotient H) =
      (CStarAlgebra.leftRegularHom (G ⧸ H)).comp (cosetGroupCStarNormalEquiv H).toStarAlgHom := by
  apply CosetGroupCStarAlgebra.hom_ext; intro g
  simp only [StarAlgHom.comp_apply, CosetGroupCStarAlgebra.coe_ofGroup,
    canonicalCosetQuotient_toCosetGroupCStar, subtype_cosetL1ToReduced,
    StarAlgEquiv.toStarAlgHom_apply, cosetGroupCStarNormalEquiv_toCosetGroupCStar_single,
    CStarAlgebra.leftRegularHom_ofGroup]
  apply ContinuousLinearMap.ext; intro u; apply lp.ext; funext q
  rw [lambdaTwoQuotStar_apply, lambdaLpQuot_cosetMap, lambdaLpHom_single]
  simp [cosetLeftShift_apply, CStarAlgebra.leftRegularUnitary_apply_apply]
  induction q using QuotientGroup.induction_on; rfl

private lemma canonicalCosetQuotient_eq_iff (H : Subgroup G) [H.Normal]
    {y₁ y₂ : CosetGroupCStarAlgebra G H} :
    canonicalCosetQuotient H y₁ = canonicalCosetQuotient H y₂ ↔
      CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H y₁) =
        CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H y₂) := by
  have hsub (y) : ReducedCosetCStarAlgebra.subtype H (canonicalCosetQuotient H y) =
      CStarAlgebra.ReducedGroupCStarAlgebra.subtype (G ⧸ H)
        (CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H y)) := by
    rw [CStarAlgebra.subtype_canonicalQuotient]
    exact DFunLike.congr_fun (subtype_canonicalCosetQuotient_eq_leftRegularHom H) y
  rw [← (ReducedCosetCStarAlgebra.subtype_injective H).eq_iff,
    ← CStarAlgebra.ReducedGroupCStarAlgebra.subtype_injective.eq_iff, hsub y₁, hsub y₂]

/-- When $H$ is normal in $G$, $C^*_{\lambda_{G/H}}(G)$ is canonically $*$-isomorphic to
$C^*_\lambda(G/H)$. -/
def reducedCosetCStarNormalEquiv (H : Subgroup G) [H.Normal] :
    ReducedCosetCStarAlgebra G H ≃⋆ₐ[ℂ] CStarAlgebra.ReducedGroupCStarAlgebra (G ⧸ H) :=
  let pre x := (surjective_canonicalCosetQuotient H x).choose
  have hpre x : canonicalCosetQuotient H (pre x) = x :=
    (surjective_canonicalCosetQuotient H x).choose_spec
  have hq {a : ReducedCosetCStarAlgebra G H} (y : CosetGroupCStarAlgebra G H)
      (h : canonicalCosetQuotient H y = a) :
      CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H (pre a)) =
        CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H y) :=
    (canonicalCosetQuotient_eq_iff H).mp ((hpre a).trans h.symm)
  let φ : ReducedCosetCStarAlgebra G H →⋆ₐ[ℂ] CStarAlgebra.ReducedGroupCStarAlgebra (G ⧸ H) :=
    { toFun := fun x ↦
        CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H (pre x))
      map_one' := by rw [hq 1 (map_one _), map_one, map_one]
      map_mul' := fun a b ↦ by
        rw [hq (pre a * pre b) (by rw [map_mul, hpre, hpre]), map_mul, map_mul]
      map_zero' := by rw [hq 0 (map_zero _), map_zero, map_zero]
      map_add' := fun a b ↦ by
        rw [hq (pre a + pre b) (by rw [map_add, hpre, hpre]), map_add, map_add]
      commutes' := fun c ↦ by
        rw [hq (algebraMap ℂ _ c) ((canonicalCosetQuotient H).commutes c)]
        simp only [AlgHomClass.commutes]
      map_star' := fun a ↦ by
        rw [hq (star (pre a)) (by rw [map_star, hpre]), map_star, map_star] }
  StarAlgEquiv.ofBijective φ
    ⟨fun x₁ x₂ hx ↦ by rw [← hpre x₁, ← hpre x₂]; exact (canonicalCosetQuotient_eq_iff H).mpr hx,
     fun z ↦ by obtain ⟨w, rfl⟩ := CStarAlgebra.surjective_canonicalQuotient (G ⧸ H) z
                obtain ⟨y, rfl⟩ := (cosetGroupCStarNormalEquiv H).surjective w
                exact ⟨canonicalCosetQuotient H y, (canonicalCosetQuotient_eq_iff H).mp (hpre _)⟩⟩

/-- Commuting square relating the canonical coset quotient and the canonical quotient on $G/H$. -/
theorem reducedCosetCStarNormalEquiv_canonicalCosetQuotient (H : Subgroup G) [H.Normal]
    (x : CosetGroupCStarAlgebra G H) :
    reducedCosetCStarNormalEquiv H (canonicalCosetQuotient H x) =
      CStarAlgebra.canonicalQuotient (G ⧸ H) (cosetGroupCStarNormalEquiv H x) :=
  (canonicalCosetQuotient_eq_iff H).mp
    (surjective_canonicalCosetQuotient H (canonicalCosetQuotient H x)).choose_spec

/-- `reducedCosetCStarNormalEquiv H` sends coset generators to quotient reduced generators. -/
@[simp] theorem reducedCosetCStarNormalEquiv_cosetL1ToReduced_single (H : Subgroup G) [H.Normal]
    (g : G) :
    reducedCosetCStarNormalEquiv H
        (cosetL1ToReduced H (cosetMap G H (MonoidLpOneAlgebra.single g 1))) =
      CStarAlgebra.ReducedGroupCStarAlgebra.ofGroup (G ⧸ H) (g : G ⧸ H) := by
  rw [← canonicalCosetQuotient_toCosetGroupCStar]
  rw [reducedCosetCStarNormalEquiv_canonicalCosetQuotient,
    cosetGroupCStarNormalEquiv_toCosetGroupCStar_single,
    ← CStarAlgebra.ReducedGroupCStarAlgebra.coe_ofGroup]

/-- When $H$ is normal in $G$, injectivity of $C^*(G:H) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$
is equivalent to injectivity of $C^*(G/H) \twoheadrightarrow C^*_\lambda(G/H)$. -/
theorem injective_canonicalCosetQuotient_iff_normal (H : Subgroup G) [H.Normal] :
    Function.Injective (canonicalCosetQuotient H) ↔
      Function.Injective (CStarAlgebra.canonicalQuotient (G ⧸ H)) := by
  have hsq : (reducedCosetCStarNormalEquiv H).toEquiv ∘ canonicalCosetQuotient H =
      CStarAlgebra.canonicalQuotient (G ⧸ H) ∘ (cosetGroupCStarNormalEquiv H).toEquiv :=
    funext (reducedCosetCStarNormalEquiv_canonicalCosetQuotient H)
  rw [← Equiv.comp_injective (canonicalCosetQuotient H) (reducedCosetCStarNormalEquiv H).toEquiv,
    hsq, Equiv.injective_comp]

end NormalIsomorphisms

end Papers.arxiv_2211_06572
