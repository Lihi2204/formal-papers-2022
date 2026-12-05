module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03389.GelfandAntiAut

import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Gelfand–Graev Representations, Whittaker Models, and Bessel Functions

Top-level Gelfand–Graev module re-exporting `GelfandGraevSpace`, `UnipotentHecke`, and
`GelfandAntiAut`, and formalizing Whittaker models for generic irreducible representations,
existence and uniqueness of the Bessel function $J_\pi$, the Bessel algebra homomorphism
$\mathcal{J}_\pi : e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n} \to \mathbb{C}$, and concrete
non-vacuity witnesses over $\mathbb{F}_3$ (`arXiv:2209.03389v1`).

## Main declarations

* `IsGeneric`, `whittakerModel`, `whittakerModel_iso`, `whittakerModel_unique`: generic
  irreducible representations and uniqueness of their Whittaker models in
  `gelfandGraevSpace n ψ`.
* `existsUnique_besselFunction`, `besselFunction`, `besselAlgHom`,
  `besselAlgHom_heckeCornerBasisGen`: existence and uniqueness of the Bessel function $J_\pi$ and
  its character homomorphism $\mathcal{J}_\pi(e_{\psi_n} g e_{\psi_n}) = J_\pi(g)$.
* `gelfandGraevFDRep_finTwo_zmodThree_isMultiplicityFree`,
  `isUnipotentHeckeSupported_gMaxI_finTwo_zmodThree`: concrete non-vacuity witnesses over
  $\mathbb{F}_3$.

## Source correspondence

* Section 1.1 (`arXiv:2209.03389v1`, `main.tex` lines 290–350): `whittakerModel`, `besselFunction`.
* Section 2.1 (`arXiv:2209.03389v1`, `main.tex` lines 506–526): `besselAlgHom`,
  `besselAlgHom_heckeCornerBasisGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators Matrix ComplexConjugate

open CategoryTheory TauCeti

/-! ### 1. Whittaker Models and Bessel Functions -/

section WhittakerBessel

variable (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)

/-- An object `π : FDRep ℂ (GL (Fin n) F)` is **generic** (with respect to `ψ`) if it admits a
nonzero morphism into the Gelfand–Graev representation `gelfandGraevFDRep n ψ`. -/
@[expose] def IsGeneric (π : FDRep ℂ (GL (Fin n) F)) : Prop :=
  ∃ f : π ⟶ gelfandGraevFDRep n ψ, f ≠ 0

theorem isGeneric_def (π : FDRep ℂ (GL (Fin n) F)) :
    IsGeneric n ψ π ↔ ∃ f : π ⟶ gelfandGraevFDRep n ψ, f ≠ 0 := Iff.rfl

theorem isGeneric_iff_finrank_pos (π : FDRep ℂ (GL (Fin n) F)) :
    IsGeneric n ψ π ↔ 0 < Module.finrank ℂ (π ⟶ gelfandGraevFDRep n ψ) := by
  rw [isGeneric_def, Module.finrank_pos_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f, 0, hf⟩⟩, fun _ ↦ exists_ne 0⟩

theorem finrank_hom_gelfandGraevFDRep_eq_one (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F))
    [Simple π] (hπ : IsGeneric n ψ π) :
    Module.finrank ℂ (π ⟶ gelfandGraevFDRep n ψ) = 1 :=
  le_antisymm (isMultiplicityFree_gelfandGraevFDRep n ψ hψ π)
    ((isGeneric_iff_finrank_pos n ψ π).mp hπ)

private noncomputable def fdRepHomEquivIntertwining (π : FDRep ℂ (GL (Fin n) F)) :
    (π ⟶ gelfandGraevFDRep n ψ) ≃ₗ[ℂ]
      Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ) :=
  ((FDRep.forget₂HomLinearEquiv π (gelfandGraevFDRep n ψ)).symm.trans
    (Rep.homLinearEquiv _ _)).trans
    { toFun := fun T ↦ (gelfandGraevFDRepEquiv n ψ).toIntertwiningMap.comp T
      invFun := fun T ↦ (gelfandGraevFDRepEquiv n ψ).symm.toIntertwiningMap.comp T
      map_add' := fun T₁ T₂ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
        exact (gelfandGraevFDRepEquiv n ψ).toLinearEquiv.map_add (T₁ x) (T₂ x)
      map_smul' := fun c T ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
        exact (gelfandGraevFDRepEquiv n ψ).toLinearEquiv.map_smul c (T x)
      left_inv := fun T ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
        change (gelfandGraevFDRepEquiv n ψ).symm ((gelfandGraevFDRepEquiv n ψ) (T x)) = T x
        exact (gelfandGraevFDRepEquiv n ψ).symm_apply_apply (T x)
      right_inv := fun T ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
        change (gelfandGraevFDRepEquiv n ψ) ((gelfandGraevFDRepEquiv n ψ).symm (T x)) = T x
        exact (gelfandGraevFDRepEquiv n ψ).apply_symm_apply (T x) }

omit [Finite F] in
private lemma injective_of_ne_zero_simple {π : FDRep ℂ (GL (Fin n) F)} [Simple π]
    (T : Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ)) (hT : T ≠ 0) :
    Function.Injective T := by
  change Function.Injective T.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  let K : Subrepresentation π.ρ := ⟨LinearMap.ker T.toLinearMap, fun g v hv ↦ by
    simp only [LinearMap.mem_ker, Representation.IntertwiningMap.coe_toLinearMap] at hv ⊢
    change T (π.ρ g v) = 0
    have h1 := LinearMap.congr_fun (T.isIntertwining' g) v
    change T (π.ρ g v) = gelfandGraevRep n ψ g (T v) at h1
    rw [h1, hv, map_zero]⟩
  rcases (FDRep.isIrreducible_of_simple π).eq_bot_or_eq_top K with hbot | htop
  · exact congrArg Subrepresentation.toSubmodule hbot
  · exfalso; apply hT; ext v g
    have hv : v ∈ K.toSubmodule := by rw [htop, Subrepresentation.toSubmodule_top]; trivial
    change (T v : GL (Fin n) F → ℂ) g = ((0 : Representation.IntertwiningMap π.ρ
      (gelfandGraevRep n ψ)) v : GL (Fin n) F → ℂ) g
    have hv0 : T v = 0 := hv
    rw [hv0]; rfl

/-- The **Whittaker model** of a generic irreducible representation `π` inside
`gelfandGraevSpace n ψ`. -/
noncomputable def whittakerModel (π : FDRep ℂ (GL (Fin n) F))
    (hπ : IsGeneric n ψ π) : Subrepresentation (gelfandGraevRep n ψ) :=
  let T := fdRepHomEquivIntertwining n ψ π hπ.choose
  ⟨LinearMap.range T.toLinearMap, fun g _ ⟨v, hv⟩ ↦
    ⟨π.ρ g v, by
      rw [← hv]
      exact (LinearMap.congr_fun (T.isIntertwining' g) v)⟩⟩

/-- The Whittaker model of `π` is isomorphic to `π` as a `GL_n(F)`-representation. -/
theorem whittakerModel_iso (π : FDRep ℂ (GL (Fin n) F)) [Simple π] (hπ : IsGeneric n ψ π) :
    Nonempty (Representation.Equiv π.ρ (whittakerModel n ψ π hπ).toRepresentation) := by
  let T := fdRepHomEquivIntertwining n ψ π hπ.choose
  have hT_ne : T ≠ 0 := by
    intro h0; apply hπ.choose_spec
    exact (fdRepHomEquivIntertwining n ψ π).injective (by simpa [T] using h0)
  have hT_inj := injective_of_ne_zero_simple n ψ T hT_ne
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofInjective T.toLinearMap hT_inj) fun g ↦ ?_⟩
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  exact LinearMap.congr_fun (T.isIntertwining' g) v

/-- Uniqueness of the Whittaker model: when `ψ ≠ 1`, `whittakerModel n ψ π hπ` is the unique
subrepresentation of `gelfandGraevRep n ψ` isomorphic to `π`. -/
theorem whittakerModel_unique (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) (W : Subrepresentation (gelfandGraevRep n ψ))
    (hW : Nonempty (Representation.Equiv π.ρ W.toRepresentation)) :
    W = whittakerModel n ψ π hπ := by
  obtain ⟨e⟩ := hW
  let T₁ : Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ) :=
    W.subtype.comp e.toIntertwiningMap
  let T₀ := fdRepHomEquivIntertwining n ψ π hπ.choose
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    have hπ_nt := (FDRep.isIrreducible_of_simple π).nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : π)
    have hv0 := congrArg (fun S : Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ) ↦ S v) h0
    have h1 : W.subtype (e v) = W.subtype 0 := by
      rw [map_zero]
      exact hv0
    have he0 : e.toLinearEquiv v = 0 := W.subtype_injective h1
    exact hv (e.toLinearEquiv.injective (by simpa only [map_zero] using he0))
  have hdim1 := finrank_hom_gelfandGraevFDRep_eq_one n ψ hψ π hπ
  have hdimI : Module.finrank ℂ (Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ)) = 1 :=
    (fdRepHomEquivIntertwining n ψ π).finrank_eq.symm.trans hdim1
  obtain ⟨S, -, hS⟩ := finrank_eq_one_iff'.mp hdimI
  obtain ⟨c₀, hc₀⟩ := hS T₀; obtain ⟨c₁, hc₁⟩ := hS T₁
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hπ.choose_spec <|
    (fdRepHomEquivIntertwining n ψ π).injective (by
      change T₀ = (fdRepHomEquivIntertwining n ψ π) 0
      rw [map_zero, ← hc₀, h0, zero_smul])
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hT₁_ne (by rw [← hc₁, h0, zero_smul])
  have hrel : T₁ = (c₁ * c₀⁻¹) • T₀ := by
    rw [← hc₁, ← hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
  apply Subrepresentation.toSubmodule_injective; ext f
  change f ∈ W.toSubmodule ↔ f ∈ LinearMap.range T₀.toLinearMap
  constructor
  · intro hf; refine ⟨(c₁ * c₀⁻¹) • e.symm ⟨f, hf⟩, ?_⟩
    have h1 : T₁ (e.symm ⟨f, hf⟩) = f := by
      change W.subtype (e (e.symm ⟨f, hf⟩)) = f
      rw [Subrepresentation.coe_subtype, e.apply_symm_apply]
    change T₀ ((c₁ * c₀⁻¹) • e.symm ⟨f, hf⟩) = f
    rw [map_smul, ← Representation.IntertwiningMap.smul_apply, ← hrel, h1]
  · rintro ⟨v, rfl⟩
    have hT₀ : T₀ v = ((c₁⁻¹ * c₀) • T₁ v) := by
      rw [hrel, Representation.IntertwiningMap.smul_apply, smul_smul]
      have : (c₁⁻¹ * c₀) * (c₁ * c₀⁻¹) = 1 := by field_simp [hc₁_ne, hc₀_ne]
      rw [this, one_smul]
    have hT1_mem : T₁ v ∈ W.toSubmodule := by
      change W.subtype (e v) ∈ W.toSubmodule
      rw [Subrepresentation.coe_subtype]; exact (e v).2
    change (T₀ v) ∈ W.toSubmodule; rw [hT₀]
    exact W.toSubmodule.smul_mem _ hT1_mem

/-- Projection onto the `(U_n, ψ)`-isotypic subspace inside `gelfandGraevSpace n ψ`. -/
noncomputable def unipotentIsotypicProj :
    gelfandGraevSpace n ψ →ₗ[ℂ] gelfandGraevSpace n ψ where
  toFun f :=
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
      ∑ u : upperUnitriangularGroup (Fin n) F,
        (unipotentChar n ψ u)⁻¹ • gelfandGraevRep n ψ (u : GL (Fin n) F) f
  map_add' f₁ f₂ := by
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    simp only [map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply]

private lemma gelfandGraevRep_unipotentIsotypicProj
    (v : upperUnitriangularGroup (Fin n) F) (f : gelfandGraevSpace n ψ) :
    gelfandGraevRep n ψ (v : GL (Fin n) F) (unipotentIsotypicProj n ψ f) =
      unipotentChar n ψ v • unipotentIsotypicProj n ψ f := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  simp only [unipotentIsotypicProj, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum,
    smul_comm (unipotentChar n ψ v)]
  congr 1; rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, smul_smul]
  congr 1; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (unipotentChar_ne_zero n ψ v), one_mul]

private lemma unipotentIsotypicProj_apply_one (f : gelfandGraevSpace n ψ) :
    (unipotentIsotypicProj n ψ f : GL (Fin n) F → ℂ) 1 = (f : GL (Fin n) F → ℂ) 1 := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  simp only [unipotentIsotypicProj, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul,
    Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coe_gelfandGraevRep_apply,
    one_mul]
  have hterm : ∀ u : upperUnitriangularGroup (Fin n) F,
      (unipotentChar n ψ u)⁻¹ * (f : GL (Fin n) F → ℂ) (u : GL (Fin n) F) =
        (f : GL (Fin n) F → ℂ) 1 := fun u ↦ by
    have hf := f.2 u 1; rw [mul_one] at hf
    rw [hf, ← mul_assoc, inv_mul_cancel₀ (unipotentChar_ne_zero n ψ u), one_mul]
  have hU_ne : (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hU_ne, one_mul]

private lemma unipotentIsotypicProj_mem_of_mem (W : Subrepresentation (gelfandGraevRep n ψ))
    {f : gelfandGraevSpace n ψ} (hf : f ∈ W.toSubmodule) :
    unipotentIsotypicProj n ψ f ∈ W.toSubmodule := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  exact W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem fun u _ ↦
    W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (u : GL (Fin n) F) hf))

private lemma finrank_intertwining_gelfandGraev_to_subrep (hψ : ψ ≠ 1)
    (π : FDRep ℂ (GL (Fin n) F)) [Simple π] (hπ : IsGeneric n ψ π) :
    Module.finrank ℂ (Representation.IntertwiningMap (gelfandGraevRep n ψ)
      (whittakerModel n ψ π hπ).toRepresentation) ≤ 1 := by
  let W := whittakerModel n ψ π hπ
  obtain ⟨eW⟩ := whittakerModel_iso n ψ π hπ
  have : NeZero (Nat.card (GL (Fin n) F) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  rw [Representation.finrank_intertwiningMap_comm]
  let eWπ : Representation.IntertwiningMap W.toRepresentation (gelfandGraevRep n ψ) ≃ₗ[ℂ]
      Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ) :=
    { toFun := fun T ↦ T.comp eW.toIntertwiningMap
      invFun := fun T ↦ T.comp eW.symm.toIntertwiningMap
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun T ↦ by ext x; simp
      right_inv := fun T ↦ by ext x; simp }
  rw [eWπ.finrank_eq, (fdRepHomEquivIntertwining n ψ π).symm.finrank_eq]
  exact isMultiplicityFree_gelfandGraevFDRep n ψ hψ π

/-- **Existence and uniqueness of the Bessel function**: when `ψ ≠ 1`, the
Whittaker model `whittakerModel n ψ π hπ` contains a unique function `J_π` satisfying
`J_π 1 = 1` and `gelfandGraevRep n ψ u J_π = ψ_{U_n}(u) • J_π` for all `u ∈ U_n(F)`. -/
theorem existsUnique_besselFunction (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) :
    ∃! J : gelfandGraevSpace n ψ,
      J ∈ (whittakerModel n ψ π hπ).toSubmodule ∧
      (J : GL (Fin n) F → ℂ) 1 = 1 ∧
      ∀ u : upperUnitriangularGroup (Fin n) F,
        gelfandGraevRep n ψ (u : GL (Fin n) F) J = unipotentChar n ψ u • J := by
  let W := whittakerModel n ψ π hπ
  obtain ⟨eW⟩ := whittakerModel_iso n ψ π hπ
  have hπ_nt := (FDRep.isIrreducible_of_simple π).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : π)
  let f₀ : gelfandGraevSpace n ψ := (eW v₀).1
  have hf₀_mem : f₀ ∈ W.toSubmodule := (eW v₀).2
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have he0 : eW.toLinearEquiv v₀ = 0 := Subtype.ext h0
    exact hv₀ (eW.toLinearEquiv.injective (by simpa only [map_zero] using he0))
  have hex : ∃ g₀ : GL (Fin n) F, (f₀ : GL (Fin n) F → ℂ) g₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hf₀_ne (Subtype.ext (funext h0))
  obtain ⟨g₀, hg₀⟩ := hex
  let f₁ := gelfandGraevRep n ψ g₀ f₀
  have hf₁_mem : f₁ ∈ W.toSubmodule := W.apply_mem_toSubmodule g₀ hf₀_mem
  have hf₁_one : (f₁ : GL (Fin n) F → ℂ) 1 ≠ 0 := by
    change (f₀ : GL (Fin n) F → ℂ) (1 * g₀) ≠ 0; rwa [one_mul]
  let J₀ : gelfandGraevSpace n ψ :=
    ((f₁ : GL (Fin n) F → ℂ) 1)⁻¹ • unipotentIsotypicProj n ψ f₁
  have hJ0_mem : J₀ ∈ W.toSubmodule :=
    W.toSubmodule.smul_mem _ (unipotentIsotypicProj_mem_of_mem n ψ W hf₁_mem)
  have hJ0_1 : (J₀ : GL (Fin n) F → ℂ) 1 = 1 := by
    simp only [J₀, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      unipotentIsotypicProj_apply_one, inv_mul_cancel₀ hf₁_one]
  have hJ0_u : ∀ u : upperUnitriangularGroup (Fin n) F,
      gelfandGraevRep n ψ (u : GL (Fin n) F) J₀ = unipotentChar n ψ u • J₀ := fun u ↦ by
    simp only [J₀, map_smul, gelfandGraevRep_unipotentIsotypicProj, smul_comm (unipotentChar n ψ u)]
  refine ⟨J₀, ⟨hJ0_mem, hJ0_1, hJ0_u⟩, fun J ⟨hJW, hJ1, hJu⟩ ↦ ?_⟩
  have hJ_bi : ∀ (K : gelfandGraevSpace n ψ),
      (∀ u : upperUnitriangularGroup (Fin n) F,
        gelfandGraevRep n ψ (u : GL (Fin n) F) K = unipotentChar n ψ u • K) →
      ∀ (u₁ u₂ : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
        (K : GL (Fin n) F → ℂ) ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
          unipotentChar n ψ u₁ * (K : GL (Fin n) F → ℂ) g * unipotentChar n ψ u₂ := by
    intro K hKu u₁ u₂ g
    have h2 := congrArg (fun v : gelfandGraevSpace n ψ ↦
      (v : GL (Fin n) F → ℂ) ((u₁ : GL (Fin n) F) * g)) (hKu u₂)
    simp only [coe_gelfandGraevRep_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    rw [h2, K.2 u₁ g]; ring
  let mkMap : ∀ (K : gelfandGraevSpace n ψ), K ∈ W.toSubmodule →
      (∀ u : upperUnitriangularGroup (Fin n) F,
        gelfandGraevRep n ψ (u : GL (Fin n) F) K = unipotentChar n ψ u • K) →
      Representation.IntertwiningMap (gelfandGraevRep n ψ) W.toRepresentation :=
    fun K hKW hKu ↦
      let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
      let kK : UnipotentHecke n ψ :=
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ • ⟨K.1, hJ_bi K hKu⟩
      let S := unipotentHeckeConv n ψ kK
      have hSbase : S (gelfandGraevBaseVec n ψ) = K := by
        ext g; simp only [S, unipotentHeckeConv_baseVec, kK]
        change (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
          ((Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * (K : GL (Fin n) F → ℂ) g) = _
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α :=
          upperUnitriangularGroup (Fin n) F)).ne'), one_mul]
      have hSmem : ∀ f : gelfandGraevSpace n ψ, S f ∈ W.toSubmodule := fun f ↦ by
        have hf := congrArg S (eq_smul_sum_gelfandGraevRep_baseVec n ψ f)
        rw [map_smul, map_sum] at hf; rw [hf]
        refine W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem fun x _ ↦ ?_)
        rw [map_smul]
        have hix := LinearMap.congr_fun (S.isIntertwining' x⁻¹) (gelfandGraevBaseVec n ψ)
        dsimp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap] at hix
        rw [hix, hSbase]
        exact W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule x⁻¹ hKW)
      { toFun := fun f ↦ ⟨S f, hSmem f⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (S.map_add f₁ f₂)
        map_smul' := fun c f ↦ Subtype.ext (S.map_smul c f)
        isIntertwining' := fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <|
          LinearMap.congr_fun (S.isIntertwining' g) f }
  have hmkBase : ∀ (K : gelfandGraevSpace n ψ) (hKW : K ∈ W.toSubmodule)
      (hKu : ∀ u : upperUnitriangularGroup (Fin n) F,
        gelfandGraevRep n ψ (u : GL (Fin n) F) K = unipotentChar n ψ u • K),
      (mkMap K hKW hKu (gelfandGraevBaseVec n ψ)).1 = K := fun K hKW hKu ↦ by
    ext g
    let K' : UnipotentHecke n ψ := ⟨K.1, hJ_bi K hKu⟩
    change (unipotentHeckeConv n ψ ((Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ • K')
      (gelfandGraevBaseVec n ψ) : GL (Fin n) F → ℂ) g = _
    rw [unipotentHeckeConv_baseVec, UnipotentHecke.smul_apply]
    change (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
      ((Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ * (K : GL (Fin n) F → ℂ) g) = _
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α :=
      upperUnitriangularGroup (Fin n) F)).ne'), one_mul]
  let Φ := mkMap J hJW hJu; let Φ₀ := mkMap J₀ hJ0_mem hJ0_u
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 ↦ by
    have hb := congrArg (fun T : Representation.IntertwiningMap (gelfandGraevRep n ψ)
      W.toRepresentation ↦ ((T (gelfandGraevBaseVec n ψ) : W.toSubmodule).1 :
        GL (Fin n) F → ℂ) 1) h0
    rw [hmkBase J₀ hJ0_mem hJ0_u, hJ0_1] at hb; exact one_ne_zero hb
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp (finrank_intertwining_gelfandGraev_to_subrep n ψ hψ π hπ)
  obtain ⟨c, hc⟩ := hv Φ; obtain ⟨c₀, hc₀⟩ := hv Φ₀
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hΦ₀_ne (by rw [← hc₀, h0, zero_smul])
  have hΦ_eq : Φ = (c * c₀⁻¹) • Φ₀ := by
    rw [← hc, ← hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
  have hbase := congrArg (fun T : Representation.IntertwiningMap (gelfandGraevRep n ψ)
      W.toRepresentation ↦ (T (gelfandGraevBaseVec n ψ)).1) hΦ_eq
  change (Φ (gelfandGraevBaseVec n ψ)).1 = (c * c₀⁻¹) • (Φ₀ (gelfandGraevBaseVec n ψ)).1 at hbase
  rw [hmkBase J hJW hJu, hmkBase J₀ hJ0_mem hJ0_u] at hbase
  have h1 := congrArg (fun x : gelfandGraevSpace n ψ ↦ (x : GL (Fin n) F → ℂ) 1) hbase
  rw [hJ1, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hJ0_1, mul_one] at h1
  rw [hbase, ← h1, one_smul]

/-- The **Bessel function** $J_\pi \in \mathrm{Ind}_{U_n}^{G_n}\psi$ associated to a generic
irreducible representation $\pi$. -/
noncomputable def besselFunction (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) : gelfandGraevSpace n ψ :=
  (existsUnique_besselFunction n ψ hψ π hπ).choose

theorem besselFunction_mem (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) :
    besselFunction n ψ hψ π hπ ∈ (whittakerModel n ψ π hπ).toSubmodule :=
  (existsUnique_besselFunction n ψ hψ π hπ).choose_spec.1.1

@[simp] theorem besselFunction_one (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) :
    (besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ) 1 = 1 :=
  (existsUnique_besselFunction n ψ hψ π hπ).choose_spec.1.2.1

theorem besselFunction_rep_unit (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) (u : upperUnitriangularGroup (Fin n) F) :
    gelfandGraevRep n ψ (u : GL (Fin n) F) (besselFunction n ψ hψ π hπ) =
      unipotentChar n ψ u • besselFunction n ψ hψ π hπ :=
  (existsUnique_besselFunction n ψ hψ π hπ).choose_spec.1.2.2 u

theorem besselFunction_biEquiv (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) (u₁ u₂ : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    (besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ)
        ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      unipotentChar n ψ u₁ * (besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ) g *
        unipotentChar n ψ u₂ := by
  have h2 := congrArg (fun v : gelfandGraevSpace n ψ ↦
    (v : GL (Fin n) F → ℂ) ((u₁ : GL (Fin n) F) * g)) (besselFunction_rep_unit n ψ hψ π hπ u₂)
  simp only [coe_gelfandGraevRep_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [h2, (besselFunction n ψ hψ π hπ).2 u₁ g]; ring

/-- The Bessel algebra homomorphism $\mathcal{J}_\pi : e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n} \to
\mathbb{C}$ given by $\mathcal{J}_\pi(a) = \sum_{y \in G_n} a_y J_\pi(y)$. -/
noncomputable def besselAlgHom (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ : IsGeneric n ψ π) : HeckeCorner n ψ →ₐ[ℂ] ℂ :=
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  let J := besselFunction n ψ hψ π hπ
  let W := whittakerModel n ψ π hπ
  have heigen : ∀ T : Representation.IntertwiningMap (gelfandGraevRep n ψ) (gelfandGraevRep n ψ),
      ∃ c : ℂ, T J = c • J := by
    intro T
    obtain ⟨eW⟩ := whittakerModel_iso n ψ π hπ
    let ι : Representation.IntertwiningMap W.toRepresentation (gelfandGraevRep n ψ) := W.subtype
    let T' : Representation.IntertwiningMap W.toRepresentation (gelfandGraevRep n ψ) := T.comp ι
    let eWπ : Representation.IntertwiningMap W.toRepresentation (gelfandGraevRep n ψ) ≃ₗ[ℂ]
        Representation.IntertwiningMap π.ρ (gelfandGraevRep n ψ) :=
      { toFun := fun S ↦ S.comp eW.toIntertwiningMap
        invFun := fun S ↦ S.comp eW.symm.toIntertwiningMap
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl
        left_inv := fun S ↦ by ext x; simp
        right_inv := fun S ↦ by ext x; simp }
    have hdim_le : Module.finrank ℂ
        (Representation.IntertwiningMap W.toRepresentation (gelfandGraevRep n ψ)) ≤ 1 := by
      rw [eWπ.finrank_eq, (fdRepHomEquivIntertwining n ψ π).symm.finrank_eq]
      exact isMultiplicityFree_gelfandGraevFDRep n ψ hψ π
    obtain ⟨B, hB⟩ := finrank_le_one_iff.mp hdim_le
    obtain ⟨cι, hcι⟩ := hB ι; obtain ⟨cT, hcT⟩ := hB T'
    have hι_ne : ι ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun S : Representation.IntertwiningMap W.toRepresentation
        (gelfandGraevRep n ψ) ↦ (S ⟨J, besselFunction_mem n ψ hψ π hπ⟩ : GL (Fin n) F → ℂ) 1) h0
      have h1' : (J : GL (Fin n) F → ℂ) 1 = 0 := by
        have h0' : (0 : Representation.IntertwiningMap W.toRepresentation
          (gelfandGraevRep n ψ)) ⟨J, besselFunction_mem n ψ hψ π hπ⟩ = 0 := rfl
        have hι' : ι ⟨J, besselFunction_mem n ψ hψ π hπ⟩ = J := by
          change W.subtype ⟨J, besselFunction_mem n ψ hψ π hπ⟩ = J
          rw [Subrepresentation.coe_subtype]
        rw [h0'] at h1
        have h1'' : (ι ⟨J, besselFunction_mem n ψ hψ π hπ⟩ : GL (Fin n) F → ℂ) 1 = 0 := h1
        rwa [hι'] at h1''
      rw [besselFunction_one] at h1'; exact one_ne_zero h1'
    have hcι_ne : cι ≠ 0 := fun h0 ↦ hι_ne (by rw [← hcι, h0, zero_smul])
    refine ⟨cT * cι⁻¹, ?_⟩
    have hT'' : T' = (cT * cι⁻¹) • ι := by
      rw [← hcT, ← hcι, smul_smul, mul_assoc, inv_mul_cancel₀ hcι_ne, mul_one]
    have hval := congrArg (fun S : Representation.IntertwiningMap W.toRepresentation
      (gelfandGraevRep n ψ) ↦ S ⟨J, besselFunction_mem n ψ hψ π hπ⟩) hT''
    simpa only [T', ι, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.smul_apply, Subrepresentation.coe_subtype] using hval
  have heval : ∀ (k : HeckeCorner n ψ) (c : ℂ),
      unipotentHeckeConv n ψ (heckeCornerAlgEquivUnipotentHecke n ψ hψ k) J = c • J →
      ∑ y : GL (Fin n) F, k.1.coeff y * (J : GL (Fin n) F → ℂ) y = c := fun k c hk ↦ by
    have h1 := congrArg (fun v : gelfandGraevSpace n ψ ↦ (v : GL (Fin n) F → ℂ) 1) hk
    rw [unipotentHeckeConv_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      besselFunction_one, mul_one] at h1
    refine (Fintype.sum_equiv (Equiv.inv (GL (Fin n) F)) _ _ fun x ↦ ?_).symm.trans h1
    simp only [Equiv.inv_apply, mul_one, heckeCornerAlgEquivUnipotentHecke_apply]
  { toFun := fun a ↦ ∑ y : GL (Fin n) F, a.1.coeff y * (J : GL (Fin n) F → ℂ) y
    map_one' := heval 1 1 (by rw [map_one, unipotentHeckeConv_one, one_smul]; rfl)
    map_mul' := fun a b ↦ by
      obtain ⟨ca, hca⟩ :=
        heigen (unipotentHeckeConv n ψ (heckeCornerAlgEquivUnipotentHecke n ψ hψ a))
      obtain ⟨cb, hcb⟩ :=
        heigen (unipotentHeckeConv n ψ (heckeCornerAlgEquivUnipotentHecke n ψ hψ b))
      have hTab : unipotentHeckeConv n ψ
          (heckeCornerAlgEquivUnipotentHecke n ψ hψ (a * b)) J = (ca * cb) • J := by
        rw [map_mul, unipotentHeckeConv_mul, Representation.IntertwiningMap.comp_apply,
          hcb, map_smul, hca, smul_smul, mul_comm ca cb]
      rw [heval (a * b) (ca * cb) hTab, heval a ca hca, heval b cb hcb]
    map_zero' := by simp
    map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
    commutes' := fun r ↦ heval (algebraMap ℂ (HeckeCorner n ψ) r) r (by
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, unipotentHeckeConv_smul,
        unipotentHeckeConv_one]; rfl) }

@[simp] theorem besselAlgHom_heckeCornerBasisGen (hψ : ψ ≠ 1) (π : FDRep ℂ (GL (Fin n) F))
    [Simple π] (hπ : IsGeneric n ψ π) (g : GL (Fin n) F) :
    besselAlgHom n ψ hψ π hπ (heckeCornerBasisGen n ψ g) =
      (besselFunction n ψ hψ π hπ : GL (Fin n) F → ℂ) g := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  let U := upperUnitriangularGroup (Fin n) F
  let J := besselFunction n ψ hψ π hπ
  have hU_ne : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change ∑ y : GL (Fin n) F, (heckeCornerBasisGen n ψ g).1.coeff y * (J : GL (Fin n) F → ℂ) y =
    (J : GL (Fin n) F → ℂ) g
  rw [heckeCornerBasisGen_val, ePsi_def]
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply', smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u₂ : U, (∑ x : GL (Fin n) F, ∑ u₁ : U,
      (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ *
        (MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))
          (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))).coeff x) *
        (J : GL (Fin n) F → ℂ) x) = (Nat.card U : ℂ)⁻¹ * (J : GL (Fin n) F → ℂ) g := fun u₂ ↦ by
    rw [Finset.sum_comm]
    have hterm : ∀ u₁ : U, (∑ x : GL (Fin n) F,
        (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ *
          (MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))
            (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))).coeff x) *
          (J : GL (Fin n) F → ℂ) x) =
        (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ * (J : GL (Fin n) F → ℂ) g) := fun u₁ ↦ by
      rw [Finset.sum_eq_single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))]
      · have hs : (MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))
            (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))).coeff
            ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
            star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂) := by
          change Finsupp.single _ _ _ = _; exact Finsupp.single_eq_same
        rw [hs, besselFunction_biEquiv n ψ hψ π hπ u₁ u₂ g]
        calc (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ *
                (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))) *
              (unipotentChar n ψ u₁ * (J : GL (Fin n) F → ℂ) g * unipotentChar n ψ u₂)
            = (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ *
                ((star (unipotentChar n ψ u₁) * unipotentChar n ψ u₁) *
                  (star (unipotentChar n ψ u₂) * unipotentChar n ψ u₂) *
                  (J : GL (Fin n) F → ℂ) g)) := by ring
          _ = (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ * (J : GL (Fin n) F → ℂ) g) := by
                rw [star_unipotentChar_mul_self, star_unipotentChar_mul_self, one_mul, one_mul]
      · intro x _ hx
        have hs : (MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))
            (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))).coeff x = 0 := by
          change Finsupp.single _ _ x = 0; exact Finsupp.single_eq_of_ne hx
        rw [hs, mul_zero, mul_zero, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hU_ne, one_mul]
  have houter : (∑ u₂ : U, ∑ x : GL (Fin n) F, ∑ u₁ : U,
      (Nat.card U : ℂ)⁻¹ * ((Nat.card U : ℂ)⁻¹ *
        (MonoidAlgebra.single ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F))
          (star (unipotentChar n ψ u₁) * star (unipotentChar n ψ u₂))).coeff x) *
        (J : GL (Fin n) F → ℂ) x) = (J : GL (Fin n) F → ℂ) g := by
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hU_ne, one_mul]
  refine Eq.trans ?_ houter
  refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mul_assoc]; convert rfl

end WhittakerBessel

/-! ### 2. Non-Vacuity Witnesses over $\mathbb{F}_3$ -/

section Witnesses

/-- Nontrivial additive character on `ZMod 3` given by `x ↦ exp(2πi x / 3)`. -/
noncomputable def zmod3NontrivialAddChar : AddChar (ZMod 3) ℂ :=
  AddChar.zmodChar 3 (by
    rw [← Complex.exp_nat_mul]
    exact (congrArg Complex.exp (show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
      2 * Real.pi * Complex.I by push_cast; ring)).trans Complex.exp_two_pi_mul_I)

theorem zmod3NontrivialAddChar_ne_one : zmod3NontrivialAddChar ≠ 1 := by
  rw [AddChar.zmod_char_ne_one_iff]
  change (AddChar.zmodChar 3 _) (1 : ZMod 3) ≠ 1
  rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one, Ne, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re,
    mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul] at hre
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk' : (1 : ℝ) = 3 * (k : ℝ) := by
    have : 2 * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) := by simpa using hre
    nlinarith
  have hk_int : (1 : ℤ) = 3 * k := by exact_mod_cast hk'
  omega

/-- Concrete non-vacuity witness: `gelfandGraevFDRep 2 zmod3NontrivialAddChar` over `ZMod 3`
is multiplicity-free. -/
theorem gelfandGraevFDRep_finTwo_zmodThree_isMultiplicityFree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    FDRep.IsMultiplicityFree (gelfandGraevFDRep 2 zmod3NontrivialAddChar) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isMultiplicityFree_gelfandGraevFDRep 2 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one

/-- Concrete non-vacuity witness: `gMaxI 2 1` in `GL_3(ZMod 3)` lies in the support of the
unipotent Hecke algebra. -/
theorem isUnipotentHeckeSupported_gMaxI_finTwo_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsUnipotentHeckeSupported 3 zmod3NontrivialAddChar (gMaxI (F := ZMod 3) 2 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 : gMaxI (F := ZMod 3) 2 1 = blockAntiDiagGL [2, 1] (fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega) ![1, 1] :=
    gMaxI_eq_blockAntiDiagGL (by decide : 0 < 2) 1
  change IsUnipotentHeckeSupported 3 zmod3NontrivialAddChar (gMaxI (F := ZMod 3) 2 1)
  rw [h1]
  exact isUnipotentHeckeSupported_blockAntiDiagGL zmod3NontrivialAddChar [2, 1] _ ![1, 1]

end Witnesses

end Papers.arxiv_2209_03389
