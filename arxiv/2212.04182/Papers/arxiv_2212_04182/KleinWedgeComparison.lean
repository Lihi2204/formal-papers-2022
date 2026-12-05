module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lamiaux, Axel Ljungström, Anders
   Mörtberg, "Computing Cohomology Rings in Cubical Agda", arXiv:2212.04182 (v1),
   https://arxiv.org/abs/2212.04182, DOI: https://doi.org/10.1145/3573105.3575677. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2212_04182.DirectSumGraded
public import Papers.arxiv_2212_04182.KleinBottleModTwo
public import Papers.arxiv_2212_04182.KleinWedgeIntegral
public import Papers.arxiv_2212_04182.PolynomialModels
public import Papers.arxiv_2212_04182.SphereProjectiveRings

import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Topology.WedgeSum

/-!
# `ℝP² ∨ S¹` Mod-`2` Cohomology, Algebra Presentations, and Corollary 5.9 (`arXiv:2212.04182v1`)

Formalizes the remainder of Section 5.3 of Lamiaux, Ljungström, and Mörtberg,
*"Computing Cohomology Rings in Cubical Agda"* (`arXiv:2212.04182v1`):

1. Mod-`2` cohomology groups (`Table 3`), additive agreement across all degrees between `K²` and
   `ℝP² ∨ S¹`, and cup-product generator relations `\eqref{cupIds2}` on `ℝP² ∨ S¹`
   (`α₂ ⌣ β₂ = β₂ ⌣ α₂ = β₂² = 0` and `α₂² = γ₂ ≠ 0`).
2. **Propositions 5.7 & 5.8**: `(ZMod 2)`-algebra isomorphisms
   `H^*(K²; ℤ/2ℤ) ≃ₐ[ZMod 2] (ℤ/2ℤ)[X, Y] / (X³, Y², X² + XY)` and
   `H^*(ℝP² ∨ S¹; ℤ/2ℤ) ≃ₐ[ZMod 2] (ℤ/2ℤ)[X, Y] / (X³, XY, Y²)`.
3. `OplusHIT` / `MvPolyHIT` and `OplusFun` ring bridges for Propositions 5.6, 5.7, and 5.8.
4. **Corollary 5.9**: non-isomorphism of the mod-`2` quotient rings and cohomology rings, and hence
   `K² ≄_h ℝP² ∨ S¹` and `K² ≄_top ℝP² ∨ S¹`.
-/

public section

namespace Papers.arxiv_2212_04182

noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory TauCeti Topology

/-! ### 1. Mod-`2` cohomology groups and cup relations `\eqref{cupIds2}` on `RP2WedgeS1` -/

section RP2WedgeS1ModTwo

private abbrev m2 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

/-- Higher mod-`2` cohomology of `ℝP² ∨ S¹` vanishes for all `n > 2`. -/
theorem isZero_rp2WedgeS1ModTwo_ge_three {n : ℕ} (hn : 2 < n) :
    Subsingleton ((TopCat.of RP2WedgeS1).modTwoCohomology n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := ModuleCat.subsingleton_of_isZero
    (RealProjectiveSpace.isZero_singularCohomology_of_two_eq_zero_of_lt
      (N := 2) (R := ZMod 2) (by decide) (k := m + 1) (by omega))
  have hF := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) m2 1 m (by omega))
  exact (rp2WedgeS1SuccPiEquiv (ZMod 2) m2 m).toEquiv.subsingleton_congr.2
    ⟨fun _ _ ↦ funext fun b ↦ by cases b <;> [exact hF.elim _ _; exact hT.elim _ _]⟩

/-- Zeroth mod-`2` cohomology of `ℝP² ∨ S¹`. -/
def rp2WedgeS1ModTwoZeroEquiv : (TopCat.of RP2WedgeS1).modTwoCohomology 0 ≃ₗ[ZMod 2] ZMod 2 :=
  have := pathConnectedSpace_rp2WedgeS1
  (pathConnectedCohomologyZeroUnitEquiv RP2WedgeS1 (ZMod 2)).1

/-- `rp2WedgeS1ModTwoZeroEquiv` sends the unit class `1 ∈ H⁰(ℝP² ∨ S¹; ℤ/2ℤ)` to `1 : ZMod 2`. -/
theorem rp2WedgeS1ModTwoZeroEquiv_one :
    rp2WedgeS1ModTwoZeroEquiv ((TopCat.of RP2WedgeS1).singularCohomologyOne (ZMod 2)) = 1 :=
  have := pathConnectedSpace_rp2WedgeS1
  (pathConnectedCohomologyZeroUnitEquiv RP2WedgeS1 (ZMod 2)).2

/-- First mod-`2` cohomology of `ℝP² ∨ S¹`. -/
def rp2WedgeS1ModTwoOneEquiv :
    (TopCat.of RP2WedgeS1).modTwoCohomology 1 ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  let eT := RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
    (by decide) (k := 1) (by decide)
  let eF := singularCohomologyTopCatSphereEquiv (ZMod 2) m2 0
  rp2WedgeS1SuccPiEquiv (ZMod 2) m2 0 ≪≫ₗ
    { toFun := fun f ↦ (eT (f true), eF (f false))
      invFun := fun p b ↦ match b with | true => eT.symm p.1 | false => eF.symm p.2
      left_inv := fun f ↦ funext fun b ↦ by cases b <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

/-- Second mod-`2` cohomology of `ℝP² ∨ S¹`. -/
def rp2WedgeS1ModTwoTwoEquiv : (TopCat.of RP2WedgeS1).modTwoCohomology 2 ≃ₗ[ZMod 2] ZMod 2 :=
  rp2WedgeS1SuccPiEquiv (ZMod 2) m2 1 ≪≫ₗ boolPiEquiv true (ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) m2 1 1 (by decide)))
    (RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero (N := 2) (R := ZMod 2)
      (by decide) (k := 2) (by decide))

/-- Mod-`2` cohomology groups of `K²` and `ℝP² ∨ S¹` are additively isomorphic in every degree
`n`. -/
theorem kleinBottle_cohomologyModTwo_addEquiv_rp2WedgeS1 (n : ℕ) :
    Nonempty ((TopCat.of KleinBottle).modTwoCohomology n ≃+
      (TopCat.of RP2WedgeS1).modTwoCohomology n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨(kleinBottleModTwoZeroEquiv.trans rp2WedgeS1ModTwoZeroEquiv.symm).toAddEquiv⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨(kleinBottleModTwoOneEquiv.trans rp2WedgeS1ModTwoOneEquiv.symm).toAddEquiv⟩
  rcases eq_or_ne n 2 with rfl | hn2
  · exact ⟨(kleinBottleModTwoTwoEquiv.trans rp2WedgeS1ModTwoTwoEquiv.symm).toAddEquiv⟩
  have hk : Subsingleton ((TopCat.of KleinBottle).modTwoCohomology n) :=
    isZero_kleinBottleModTwo_ge_three (by omega)
  have hr : Subsingleton ((TopCat.of RP2WedgeS1).modTwoCohomology n) :=
    isZero_rp2WedgeS1ModTwo_ge_three (by omega)
  exact ⟨AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ ↦ hk.elim _ _, fun _ ↦ ⟨0, hr.elim _ _⟩⟩⟩

/-- Generator `α₂ ∈ H¹(ℝP² ∨ S¹; ℤ/2ℤ)` pulled back from `ℝP²`. -/
def rp2WedgeS1Alpha : (TopCat.of RP2WedgeS1).modTwoCohomology 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom (WedgeSum.proj rp2WedgeS1Base true)) 1
    realProjectivePlaneModTwoGen

/-- Generator `β₂ ∈ H¹(ℝP² ∨ S¹; ℤ/2ℤ)` pulled back from `S¹`. -/
def rp2WedgeS1Beta : (TopCat.of RP2WedgeS1).modTwoCohomology 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom (WedgeSum.proj rp2WedgeS1Base false)) 1
    (singularCohomologyTopCatSphereGenerator (ZMod 2) 0)

/-- Generator `γ₂ = α₂ ⌣ α₂ ∈ H²(ℝP² ∨ S¹; ℤ/2ℤ)`. -/
def rp2WedgeS1Gamma : (TopCat.of RP2WedgeS1).modTwoCohomology 2 :=
  cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Alpha rp2WedgeS1Alpha

private lemma wedge_incl_comp_proj (b : Bool) :
    TopCat.ofHom (WedgeSum.incl rp2WedgeS1Base b) ≫
      TopCat.ofHom (WedgeSum.proj rp2WedgeS1Base b) = 𝟙 (TopCat.of (RP2WedgeS1Fam b)) := by
  ext x; exact WedgeSum.proj_incl_self (x := rp2WedgeS1Base) b x

/-- Non-vanishing of the degree-`2` mod-`2` generator `γ₂ = α₂ ⌣ α₂` on `ℝP² ∨ S¹`. -/
theorem rp2WedgeS1Gamma_ne_zero : rp2WedgeS1Gamma ≠ 0 := by
  intro h0
  have hincl := congrArg (TopCat.singularCohomologyMap
    (TopCat.ofHom (WedgeSum.incl rp2WedgeS1Base true)) 2) h0
  have hnat := TopCat.singularCup_naturality (TopCat.ofHom (WedgeSum.incl rp2WedgeS1Base true))
    (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
    1 1 2 rfl rp2WedgeS1Alpha rp2WedgeS1Alpha
  have hpull : TopCat.singularCohomologyMap (TopCat.ofHom (WedgeSum.incl rp2WedgeS1Base true)) 1
      rp2WedgeS1Alpha = realProjectivePlaneModTwoGen := by
    rw [rp2WedgeS1Alpha, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      wedge_incl_comp_proj true, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
  rw [map_zero] at hincl
  have h1 : cup11 (ZMod 2) (TopCat.of (RealProjectiveSpace 2))
      realProjectivePlaneModTwoGen realProjectivePlaneModTwoGen = 0 := by
    rw [← hpull]; exact hnat.trans hincl
  exact realProjectivePlaneModTwoGen_cup_self_ne_zero h1

/-- Mod-`2` cup-product generator identities on `ℝP² ∨ S¹`: `α₂² = γ₂` and
`α₂ ⌣ β₂ = β₂ ⌣ α₂ = β₂² = 0`. -/
theorem rp2WedgeS1_cup_relations :
    cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Alpha rp2WedgeS1Alpha = rp2WedgeS1Gamma ∧
    cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Alpha rp2WedgeS1Beta = 0 ∧
    cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Beta rp2WedgeS1Alpha = 0 ∧
    cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Beta rp2WedgeS1Beta = 0 := by
  refine ⟨rfl, WedgeSum.singularCup_proj_eq_zero_of_ne rp2WedgeS1Base rp2WedgeS1_base_closed
      rp2WedgeS1_good_nbhd.choose_spec.2.1 rp2WedgeS1_good_nbhd.choose_spec.1
      rp2WedgeS1_good_nbhd.choose_spec.2.2 (by decide) (by decide) (by decide) rfl _ _,
    WedgeSum.singularCup_proj_eq_zero_of_ne rp2WedgeS1Base rp2WedgeS1_base_closed
      rp2WedgeS1_good_nbhd.choose_spec.2.1 rp2WedgeS1_good_nbhd.choose_spec.1
      rp2WedgeS1_good_nbhd.choose_spec.2.2 (by decide) (by decide) (by decide) rfl _ _, ?_⟩
  have hnat := TopCat.singularCup_naturality (TopCat.ofHom (WedgeSum.proj rp2WedgeS1Base false))
    (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
    1 1 2 rfl (singularCohomologyTopCatSphereGenerator (ZMod 2) 0)
    (singularCohomologyTopCatSphereGenerator (ZMod 2) 0)
  have hz : (TopCat.sphere.{0} 1).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 1 2 rfl
      (singularCohomologyTopCatSphereGenerator (ZMod 2) 0)
      (singularCohomologyTopCatSphereGenerator (ZMod 2) 0) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) m2 1 1 (by decide))).elim _ 0
  have hz' : (TopCat.of (RP2WedgeS1Fam false)).singularCup (ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
      1 1 2 rfl (singularCohomologyTopCatSphereGenerator (ZMod 2) 0)
      (singularCohomologyTopCatSphereGenerator (ZMod 2) 0) = 0 := hz
  exact hnat.trans (by rw [hz', map_zero])

/-- Bijective `(ℤ/2ℤ)²`-parametrization of `H¹(ℝP² ∨ S¹; ℤ/2ℤ)` via `(α₂, β₂)`. -/
theorem rp2WedgeS1_deg1_bij :
    Function.Bijective (fun p : ZMod 2 × ZMod 2 ↦
      p.1 • rp2WedgeS1Alpha + p.2 • rp2WedgeS1Beta) := by
  let f : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (TopCat.of RP2WedgeS1).modTwoCohomology 1 :=
    { toFun := fun p ↦ p.1 • rp2WedgeS1Alpha + p.2 • rp2WedgeS1Beta
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        smul_add, smul_smul, smul_eq_mul] }
  have hinj : Function.Injective f := fun p₁ p₂ h ↦ by
    have hdiff : (p₁.1 - p₂.1) • rp2WedgeS1Alpha + (p₁.2 - p₂.2) • rp2WedgeS1Beta = 0 := by
      rw [sub_smul, sub_smul]; exact (sub_add_sub_comm _ _ _ _).trans (sub_eq_zero.2 h)
    have hc1 : (p₁.1 - p₂.1) • rp2WedgeS1Gamma = 0 := by
      have hadd (a b c : CohomologyGrade (ZMod 2) (TopCat.of RP2WedgeS1) 1) :
          cup11 (ZMod 2) (TopCat.of RP2WedgeS1) (a + b) c =
            cup11 (ZMod 2) (TopCat.of RP2WedgeS1) a c +
              cup11 (ZMod 2) (TopCat.of RP2WedgeS1) b c :=
        LinearMap.congr_fun
          (((TopCat.of RP2WedgeS1).singularCup (ZMod 2) _ _ 1 1 2 rfl).map_add a b) c
      have hsmul (r : ZMod 2) (a b : CohomologyGrade (ZMod 2) (TopCat.of RP2WedgeS1) 1) :
          cup11 (ZMod 2) (TopCat.of RP2WedgeS1) (r • a) b =
            r • cup11 (ZMod 2) (TopCat.of RP2WedgeS1) a b :=
        LinearMap.congr_fun
          (((TopCat.of RP2WedgeS1).singularCup (ZMod 2) _ _ 1 1 2 rfl).map_smul r a) b
      have hc := congrArg (fun u ↦ cup11 (ZMod 2) (TopCat.of RP2WedgeS1) u rp2WedgeS1Alpha) hdiff
      change cup11 (ZMod 2) (TopCat.of RP2WedgeS1)
          ((p₁.1 - p₂.1) • rp2WedgeS1Alpha + (p₁.2 - p₂.2) • rp2WedgeS1Beta) rp2WedgeS1Alpha =
        cup11 (ZMod 2) (TopCat.of RP2WedgeS1) 0 rp2WedgeS1Alpha at hc
      have h0 : cup11 (ZMod 2) (TopCat.of RP2WedgeS1) 0 rp2WedgeS1Alpha = 0 := by
        rw [← zero_smul (ZMod 2) rp2WedgeS1Alpha, hsmul, zero_smul]
      rw [hadd, hsmul, hsmul, rp2WedgeS1_cup_relations.1, rp2WedgeS1_cup_relations.2.2.1,
        smul_zero, add_zero, h0] at hc
      exact hc
    have hp1 := sub_eq_zero.1 (zmod2_smul_eq_zero rp2WedgeS1Gamma_ne_zero _ hc1)
    have hdiff' := hdiff; rw [hp1, sub_self, zero_smul, zero_add] at hdiff'
    have hpull := congrArg (TopCat.singularCohomologyMap
      (TopCat.ofHom (WedgeSum.incl rp2WedgeS1Base false)) 1) hdiff'
    rw [map_zero, map_smul, rp2WedgeS1Beta, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp, wedge_incl_comp_proj false,
      TopCat.singularCohomologyMap_id, ModuleCat.id_apply] at hpull
    have hgen0 : singularCohomologyTopCatSphereGenerator (ZMod 2) 0 ≠ 0 := fun hz ↦ by
      have hk := singularKronecker_singularCohomologyTopCatSphereGenerator (ZMod 2) 0
      rw [hz, map_zero] at hk
      change (0 : _ →ₗ[ZMod 2] ZMod 2) _ = 1 at hk
      rw [LinearMap.zero_apply] at hk; exact zero_ne_one hk
    exact Prod.ext hp1 (sub_eq_zero.1 (zmod2_smul_eq_zero hgen0 _ hpull))
  exact ⟨hinj, (Finite.injective_iff_surjective_of_equiv
    rp2WedgeS1ModTwoOneEquiv.symm.toEquiv).1 hinj⟩

/-- Bijective `(ℤ/2ℤ)`-parametrization of `H²(ℝP² ∨ S¹; ℤ/2ℤ)` via `γ₂`. -/
theorem rp2WedgeS1_deg2_bij : Function.Bijective (fun c : ZMod 2 ↦ c • rp2WedgeS1Gamma) :=
  zmod2_bij_of_ne_zero (by rw [rp2WedgeS1ModTwoTwoEquiv.finrank_eq]; exact Module.finrank_self _)
    rp2WedgeS1Gamma_ne_zero

end RP2WedgeS1ModTwo

/-! ### 2. Mod-`2` cohomology algebras (Props 5.7 & 5.8), HIT/`OplusFun` bridges, and Cor 5.9 -/

section ModTwoRingsAndCorollary59

/-- Defining ideal `(X³, Y², X² + X Y)` in `(ℤ/2ℤ)[X, Y]` for `H^*(K²; ℤ/2ℤ)`. -/
@[expose] def kleinModTwoIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Defining ideal `(X³, X Y, Y²)` in `(ℤ/2ℤ)[X, Y]` for `H^*(ℝP² ∨ S¹; ℤ/2ℤ)`. -/
@[expose] def rp2WedgeS1ModTwoIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

private def modTwoNF (I : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (c : Fin 4 → ZMod 2) :
    MvPolynomial (Fin 2) (ZMod 2) ⧸ I :=
  Ideal.Quotient.mk I (MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * MvPolynomial.X 0 +
    MvPolynomial.C (c 2) * MvPolynomial.X 1 + MvPolynomial.C (c 3) * MvPolynomial.X 0 ^ 2)

private lemma modTwoNF_eq (I : Ideal (MvPolynomial (Fin 2) (ZMod 2))) (c : Fin 4 → ZMod 2) :
    modTwoNF I c = Ideal.Quotient.mk I (MvPolynomial.C (c 0)) +
      Ideal.Quotient.mk I (MvPolynomial.C (c 1)) * Ideal.Quotient.mk I (MvPolynomial.X 0) +
      Ideal.Quotient.mk I (MvPolynomial.C (c 2)) * Ideal.Quotient.mk I (MvPolynomial.X 1) +
      Ideal.Quotient.mk I (MvPolynomial.C (c 3)) * Ideal.Quotient.mk I (MvPolynomial.X 0) ^ 2 := by
  simp [modTwoNF]

private def modTwoIdealQuotientAlgEquiv (Z : TopCat.{0})
    (e₀ : Z.modTwoCohomology 0 ≃ₗ[ZMod 2] ZMod 2) (he₀ : e₀ (Z.singularCohomologyOne (ZMod 2)) = 1)
    (α β : Z.modTwoCohomology 1) (γ : Z.modTwoCohomology 2) (hα2 : cup11 (ZMod 2) Z α α = γ)
    (h1 : Function.Bijective (fun p : ZMod 2 × ZMod 2 ↦ p.1 • α + p.2 • β))
    (h2 : Function.Bijective (fun c : ZMod 2 ↦ c • γ))
    (hgt : ∀ n > 2, Subsingleton (Z.modTwoCohomology n)) (I : Ideal (MvPolynomial (Fin 2) (ZMod 2)))
    (hI : ∀ a ∈ I, MvPolynomial.aeval (fun i : Fin 2 ↦ match i with
      | 0 => DirectSum.of Z.modTwoCohomology 1 α
      | 1 => DirectSum.of Z.modTwoCohomology 1 β) a = (0 : Z.ModTwoCohomologyRing))
    (hspan : ∀ q : MvPolynomial (Fin 2) (ZMod 2) ⧸ I, ∃ c, q = modTwoNF I c) :
    Z.ModTwoCohomologyRing ≃ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) ⧸ I := by
  let v : Fin 2 → Z.ModTwoCohomologyRing
    | 0 => DirectSum.of Z.modTwoCohomology 1 α | 1 => DirectSum.of Z.modTwoCohomology 1 β
  let ψ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval v) hI
  have he0_eq (x : Z.modTwoCohomology 0) : x = e₀ x • Z.singularCohomologyOne (ZMod 2) :=
    e₀.injective (by rw [e₀.map_smul, smul_eq_mul, he₀, mul_one])
  have hψ (c : Fin 4 → ZMod 2) : ψ (modTwoNF I c) =
      DirectSum.of Z.modTwoCohomology 0 (c 0 • Z.singularCohomologyOne (ZMod 2)) +
      DirectSum.of Z.modTwoCohomology 1 (c 1 • α + c 2 • β) +
      DirectSum.of Z.modTwoCohomology 2 (c 3 • γ) := by
    have hv02 : v 0 ^ 2 = DirectSum.of Z.modTwoCohomology 2 γ := by
      rw [sq, show v 0 = DirectSum.of Z.modTwoCohomology 1 α from rfl,
        TopCat.modTwoCohomologyRing_of_mul_of]
      change DirectSum.of Z.modTwoCohomology 2 (cup11 (ZMod 2) Z α α) = _; rw [hα2]
    change MvPolynomial.aeval v _ = _
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hv02]
    simp only [TopCat.modTwoCohomologyRing_one, DirectSum.of_smul, v]
    abel
  have hsurj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨⟨c1, c2⟩, hc12⟩ := h1.2 (z 1); obtain ⟨c3, hc3⟩ := h2.2 (z 2)
    dsimp only at hc12 hc3; refine ⟨modTwoNF I ![e₀ (z 0), c1, c2, c3], ?_⟩
    rw [hψ ![e₀ (z 0), c1, c2, c3]]
    change DirectSum.of _ 0 (e₀ (z 0) • _) + DirectSum.of _ 1 (c1 • α + c2 • β) +
      DirectSum.of _ 2 (c3 • γ) = z
    rw [← he0_eq (z 0), hc12, hc3]; ext k
    rcases k with _ | _ | _ | k
    · simp [DirectSum.of_apply]
    · simp [DirectSum.of_apply]
    · simp [DirectSum.of_apply]
    · simp only [DirectSum.add_apply, DirectSum.of_apply,
        dite_eq_right (by omega : ¬ (0 : ℕ) = k + 3),
        dite_eq_right (by omega : ¬ (1 : ℕ) = k + 3),
        dite_eq_right (by omega : ¬ (2 : ℕ) = k + 3), add_zero]
      exact (hgt (k + 3) (by omega)).elim 0 (z (k + 3))
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun q hq ↦ by
    obtain ⟨c, rfl⟩ := hspan q; rw [hψ c] at hq
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun x : Z.ModTwoCohomologyRing ↦ e₀ (x 0)) hq
      simp only [DirectSum.add_apply, DirectSum.zero_apply, DirectSum.of_apply,
        dite_eq_left trivial, dite_eq_right (by decide : ¬ (1 : ℕ) = 0),
        dite_eq_right (by decide : ¬ (2 : ℕ) = 0), add_zero, map_zero] at h0
      rw [e₀.map_smul, smul_eq_mul, he₀, mul_one] at h0; exact h0
    have hc12 := @h1.1 (c 1, c 2) (0, 0) (by
      have hq1 := congrArg (fun x : Z.ModTwoCohomologyRing ↦ x 1) hq
      simp only [DirectSum.add_apply, DirectSum.zero_apply, DirectSum.of_apply,
        dite_eq_left trivial, dite_eq_right (by decide : ¬ (0 : ℕ) = 1),
        dite_eq_right (by decide : ¬ (2 : ℕ) = 1), zero_add, add_zero] at hq1
      change c 1 • α + c 2 • β = (0 : ZMod 2) • α + (0 : ZMod 2) • β
      rw [zero_smul, zero_smul, add_zero]; exact hq1)
    have hc3 := @h2.1 (c 3) 0 (by
      have hq2 := congrArg (fun x : Z.ModTwoCohomologyRing ↦ x 2) hq
      simp only [DirectSum.add_apply, DirectSum.zero_apply, DirectSum.of_apply,
        dite_eq_left trivial, dite_eq_right (by decide : ¬ (0 : ℕ) = 2),
        dite_eq_right (by decide : ¬ (1 : ℕ) = 2), zero_add] at hq2
      change c 3 • γ = (0 : ZMod 2) • γ
      rw [zero_smul]; exact hq2)
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc12
    simp [modTwoNF, hc0, hc1, hc2, hc3]
  exact AlgEquiv.symm
    { RingEquiv.ofBijective ψ.toRingHom ⟨hinj, hsurj⟩ with commutes' := ψ.commutes }

private lemma modTwoIdealQuotientAlgEquiv_symm_X {Z : TopCat.{0}}
    {e₀ : Z.modTwoCohomology 0 ≃ₗ[ZMod 2] ZMod 2}
    {he₀ : e₀ (Z.singularCohomologyOne (ZMod 2)) = 1}
    {α β : Z.modTwoCohomology 1} {γ : Z.modTwoCohomology 2} {hα2 : cup11 (ZMod 2) Z α α = γ}
    {h1 : Function.Bijective (fun p : ZMod 2 × ZMod 2 ↦ p.1 • α + p.2 • β)}
    {h2 : Function.Bijective (fun c : ZMod 2 ↦ c • γ)}
    {hgt : ∀ n > 2, Subsingleton (Z.modTwoCohomology n)} {I : Ideal (MvPolynomial (Fin 2) (ZMod 2))}
    {hI : ∀ a ∈ I, MvPolynomial.aeval (fun i : Fin 2 ↦ match i with
      | 0 => DirectSum.of Z.modTwoCohomology 1 α
      | 1 => DirectSum.of Z.modTwoCohomology 1 β) a = (0 : Z.ModTwoCohomologyRing)}
    {hspan : ∀ q : MvPolynomial (Fin 2) (ZMod 2) ⧸ I, ∃ c, q = modTwoNF I c} (i : Fin 2) :
    (modTwoIdealQuotientAlgEquiv Z e₀ he₀ α β γ hα2 h1 h2 hgt I hI hspan).symm
      (Ideal.Quotient.mk I (MvPolynomial.X i)) = match i with
      | 0 => DirectSum.of Z.modTwoCohomology 1 α | 1 => DirectSum.of Z.modTwoCohomology 1 β := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _; rw [MvPolynomial.aeval_X]

private lemma mk_span_eq_zero {R : Type*} [CommRing R] {S : Set R} {g : R} (hg : g ∈ S) :
    Ideal.Quotient.mk (Ideal.span S) g = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hg)

private lemma modTwo_span_of_relations {I : Ideal (MvPolynomial (Fin 2) (ZMod 2))}
    (hX3 : Ideal.Quotient.mk I (MvPolynomial.X 0 ^ 3) = 0)
    (hY2 : Ideal.Quotient.mk I (MvPolynomial.X 1 ^ 2) = 0)
    (hXY : Ideal.Quotient.mk I (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 ∨
      Ideal.Quotient.mk I (MvPolynomial.X 0 * MvPolynomial.X 1) =
        Ideal.Quotient.mk I (MvPolynomial.X 0 ^ 2)) :
    ∀ q : MvPolynomial (Fin 2) (ZMod 2) ⧸ I, ∃ c, q = modTwoNF I c := by
  let mk := Ideal.Quotient.mk I; let X := mk (MvPolynomial.X 0); let Y := mk (MvPolynomial.X 1)
  have hX3' : X ^ 3 = 0 := by simpa [X, map_pow] using hX3
  have hY2' : Y ^ 2 = 0 := by simpa [Y, map_pow] using hY2
  have hX2Y : X ^ 2 * Y = 0 := by
    rcases hXY with h | h
    · rw [sq, mul_assoc, show X * Y = 0 from by simpa [X, Y] using h, mul_zero]
    · rw [sq, mul_assoc, show X * Y = X ^ 2 from by simpa [X, Y] using h, ← pow_succ', hX3']
  intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨![r, 0, 0, 0], by simp [modTwoNF]⟩
  | add _ _ ih₁ ih₂ =>
      obtain ⟨c₁, h₁⟩ := ih₁; obtain ⟨c₂, h₂⟩ := ih₂; exact ⟨c₁ + c₂, by
      rw [map_add, h₁, h₂]
      simp only [modTwoNF, Pi.add_apply, add_mul, map_add]; ring⟩
  | mul_X p i ih =>
      obtain ⟨c, hc⟩ := ih; rw [map_mul, hc]; fin_cases i
      · dsimp only; change ∃ c₁, modTwoNF I c * X = modTwoNF I c₁
        have hs : modTwoNF I c * X = mk (MvPolynomial.C (c 0)) * X +
            mk (MvPolynomial.C (c 1)) * X ^ 2 + mk (MvPolynomial.C (c 2)) * (X * Y) := by
          rw [modTwoNF_eq]
          change (mk (MvPolynomial.C (c 0)) + mk (MvPolynomial.C (c 1)) * X +
            mk (MvPolynomial.C (c 2)) * Y + mk (MvPolynomial.C (c 3)) * X ^ 2) * X = _
          calc _ = mk (MvPolynomial.C (c 0)) * X + mk (MvPolynomial.C (c 1)) * X ^ 2 +
                mk (MvPolynomial.C (c 2)) * (X * Y) +
                mk (MvPolynomial.C (c 3)) * X ^ 3 := by ring
            _ = _ := by rw [hX3', mul_zero, add_zero]
        rcases hXY with h | h
        · refine ⟨![0, c 0, 0, c 1], ?_⟩
          rw [hs, show X * Y = 0 from by simpa [X, Y] using h, modTwoNF_eq]; simp [mk, X]
        · refine ⟨![0, c 0, 0, c 1 + c 2], ?_⟩
          rw [hs, show X * Y = X ^ 2 from by simpa [X, Y] using h, modTwoNF_eq]
          simp [mk, X, map_add]; ring
      · dsimp only; change ∃ c₁, modTwoNF I c * Y = modTwoNF I c₁
        have hs : modTwoNF I c * Y =
            mk (MvPolynomial.C (c 0)) * Y + mk (MvPolynomial.C (c 1)) * (X * Y) := by
          rw [modTwoNF_eq]
          change (mk (MvPolynomial.C (c 0)) + mk (MvPolynomial.C (c 1)) * X +
            mk (MvPolynomial.C (c 2)) * Y + mk (MvPolynomial.C (c 3)) * X ^ 2) * Y = _
          calc _ = mk (MvPolynomial.C (c 0)) * Y + mk (MvPolynomial.C (c 1)) * (X * Y) +
                mk (MvPolynomial.C (c 2)) * Y ^ 2 +
                mk (MvPolynomial.C (c 3)) * (X ^ 2 * Y) := by ring
            _ = _ := by rw [hY2', hX2Y]; simp
        rcases hXY with h | h
        · refine ⟨![0, 0, c 0, 0], ?_⟩
          rw [hs, show X * Y = 0 from by simpa [X, Y] using h, modTwoNF_eq]; simp [mk, Y]
        · refine ⟨![0, 0, c 0, c 1], ?_⟩
          rw [hs, show X * Y = X ^ 2 from by simpa [X, Y] using h, modTwoNF_eq]; simp [mk, X, Y]

private lemma zmod2_quot_char2 (I : Ideal (MvPolynomial (Fin 2) (ZMod 2)))
    (z : MvPolynomial (Fin 2) (ZMod 2) ⧸ I) : z + z = 0 := by
  calc z + z = (1 + 1 : ZMod 2) • z := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private lemma ringHom_span_eq_zero {A B : Type*} [CommRing A] [Ring B] (f : A →+* B)
    (S : Set A) (hS : ∀ g ∈ S, f g = 0) : ∀ a ∈ Ideal.span S, f a = 0 := fun _ ha ↦
  Submodule.span_induction (p := fun p _ ↦ f p = 0) hS (map_zero f)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha

/-- Algebra isomorphism `H^*(K²; ℤ/2ℤ) ≃ₐ[ZMod 2] (ℤ/2ℤ)[X, Y] / (X³, Y², X² + X Y)`. -/
def kleinBottleModTwoCohomologyAlgEquiv :
    (TopCat.of KleinBottle).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ kleinModTwoIdeal := by
  have := pathConnectedSpace_kleinBottle
  let u := pathConnectedCohomologyZeroUnitEquiv KleinBottle (ZMod 2)
  let v : Fin 2 → (TopCat.of KleinBottle).ModTwoCohomologyRing
    | 0 => DirectSum.of _ 1 kleinBottleAlpha | 1 => DirectSum.of _ 1 kleinBottleBeta
  refine modTwoIdealQuotientAlgEquiv (TopCat.of KleinBottle) u.1 u.2
    kleinBottleAlpha kleinBottleBeta kleinBottleGamma
    kleinBottle_cup_relations.1 kleinBottle_deg1_bij kleinBottle_deg2_bij
    (fun _ hn ↦ isZero_kleinBottleModTwo_ge_three hn) kleinModTwoIdeal ?_ ?_
  · intro a ha
    exact ringHom_span_eq_zero (MvPolynomial.aeval (R := ZMod 2) v).toRingHom
      {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1} (by
      rintro g (rfl | rfl | rfl)
      · change MvPolynomial.aeval (R := ZMod 2) v (MvPolynomial.X 0 ^ 3) = 0
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 3 =
          MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0 by ring]
        simp only [map_mul, MvPolynomial.aeval_X, v, TopCat.modTwoCohomologyRing_of_mul_of]
        exact (congrArg (DirectSum.of (TopCat.of KleinBottle).modTwoCohomology 3)
          ((isZero_kleinBottleModTwo_ge_three (by decide)).elim _ 0)).trans (map_zero _)
      · change MvPolynomial.aeval (R := ZMod 2) v (MvPolynomial.X 1 ^ 2) = 0
        simp only [sq, map_mul, MvPolynomial.aeval_X, v, TopCat.modTwoCohomologyRing_of_mul_of]
        rw [show (TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl
            kleinBottleBeta kleinBottleBeta = 0 from kleinBottle_cup_relations.2.2.2, map_zero]
      · change MvPolynomial.aeval (R := ZMod 2) v
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1) = 0
        simp only [map_add, sq, map_mul, MvPolynomial.aeval_X, v,
          TopCat.modTwoCohomologyRing_of_mul_of]
        rw [show (TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl
            kleinBottleAlpha kleinBottleAlpha = kleinBottleGamma from kleinBottle_cup_relations.1,
          show (TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl
            kleinBottleAlpha kleinBottleBeta = kleinBottleGamma from kleinBottle_cup_relations.2.1,
          TopCat.modTwoCohomologyRing_add_self]) a ha
  · refine modTwo_span_of_relations (mk_span_eq_zero (by simp))
      (mk_span_eq_zero (by simp)) (Or.inr ?_)
    have h0 : Ideal.Quotient.mk kleinModTwoIdeal (MvPolynomial.X 0 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1) = 0 := mk_span_eq_zero (by simp)
    have hneg (z : MvPolynomial (Fin 2) (ZMod 2) ⧸ kleinModTwoIdeal) : -z = z :=
      neg_eq_iff_add_eq_zero.2 (zmod2_quot_char2 _ z)
    rw [map_add] at h0; simpa [hneg] using eq_neg_of_add_eq_zero_right h0

/-- Algebra isomorphism `H^*(ℝP² ∨ S¹; ℤ/2ℤ) ≃ₐ[ZMod 2] (ℤ/2ℤ)[X, Y] / (X³, X Y, Y²)`. -/
def rp2WedgeS1ModTwoCohomologyAlgEquiv :
    (TopCat.of RP2WedgeS1).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      MvPolynomial (Fin 2) (ZMod 2) ⧸ rp2WedgeS1ModTwoIdeal := by
  have := pathConnectedSpace_rp2WedgeS1
  let u := pathConnectedCohomologyZeroUnitEquiv RP2WedgeS1 (ZMod 2)
  let v : Fin 2 → (TopCat.of RP2WedgeS1).ModTwoCohomologyRing
    | 0 => DirectSum.of _ 1 rp2WedgeS1Alpha | 1 => DirectSum.of _ 1 rp2WedgeS1Beta
  refine modTwoIdealQuotientAlgEquiv (TopCat.of RP2WedgeS1) u.1 u.2
    rp2WedgeS1Alpha rp2WedgeS1Beta rp2WedgeS1Gamma
    rp2WedgeS1_cup_relations.1 rp2WedgeS1_deg1_bij rp2WedgeS1_deg2_bij
    (fun _ hn ↦ isZero_rp2WedgeS1ModTwo_ge_three hn) rp2WedgeS1ModTwoIdeal ?_ ?_
  · intro a ha
    exact ringHom_span_eq_zero (MvPolynomial.aeval (R := ZMod 2) v).toRingHom
      {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} (by
      rintro g (rfl | rfl | rfl)
      · change MvPolynomial.aeval (R := ZMod 2) v (MvPolynomial.X 0 ^ 3) = 0
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 3 =
          MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0 by ring]
        simp only [map_mul, MvPolynomial.aeval_X, v, TopCat.modTwoCohomologyRing_of_mul_of]
        exact (congrArg (DirectSum.of (TopCat.of RP2WedgeS1).modTwoCohomology 3)
          ((isZero_rp2WedgeS1ModTwo_ge_three (by decide)).elim _ 0)).trans (map_zero _)
      · change MvPolynomial.aeval (R := ZMod 2) v (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
        simp only [map_mul, MvPolynomial.aeval_X, v, TopCat.modTwoCohomologyRing_of_mul_of]
        rw [show (TopCat.of RP2WedgeS1).singularCup (ZMod 2) _ _ 1 1 2 rfl
            rp2WedgeS1Alpha rp2WedgeS1Beta = 0 from rp2WedgeS1_cup_relations.2.1, map_zero]
      · change MvPolynomial.aeval (R := ZMod 2) v (MvPolynomial.X 1 ^ 2) = 0
        simp only [sq, map_mul, MvPolynomial.aeval_X, v, TopCat.modTwoCohomologyRing_of_mul_of]
        rw [show (TopCat.of RP2WedgeS1).singularCup (ZMod 2) _ _ 1 1 2 rfl
            rp2WedgeS1Beta rp2WedgeS1Beta = 0 from rp2WedgeS1_cup_relations.2.2.2, map_zero]) a ha
  · exact modTwo_span_of_relations (mk_span_eq_zero (by simp))
      (mk_span_eq_zero (by simp)) (Or.inl (mk_span_eq_zero (by simp)))

/-- `MvPolyHIT` ideal `(X², X Y, 2 Y, Y²)` in `MvPolyHIT 2 ℤ` for integral cohomology. -/
@[expose] def intProp56IdealHIT : Ideal (MvPolyHIT 2 ℤ) :=
  Ideal.span {MvPolyHIT.X 0 ^ 2, MvPolyHIT.X 0 * MvPolyHIT.X 1,
    (2 : ℤ) • MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}

/-- `MvPolyHIT` ideal `(X³, Y², X² + X Y)` in `MvPolyHIT 2 (ZMod 2)` for `K²`. -/
@[expose] def kleinModTwoIdealHIT : Ideal (MvPolyHIT 2 (ZMod 2)) :=
  Ideal.span {MvPolyHIT.X 0 ^ 3, MvPolyHIT.X 1 ^ 2,
    MvPolyHIT.X 0 ^ 2 + MvPolyHIT.X 0 * MvPolyHIT.X 1}

/-- `MvPolyHIT` ideal `(X³, X Y, Y²)` in `MvPolyHIT 2 (ZMod 2)` for `ℝP² ∨ S¹`. -/
@[expose] def rp2WedgeS1ModTwoIdealHIT : Ideal (MvPolyHIT 2 (ZMod 2)) :=
  Ideal.span {MvPolyHIT.X 0 ^ 3, MvPolyHIT.X 0 * MvPolyHIT.X 1, MvPolyHIT.X 1 ^ 2}

private def mvPolyHITQuotEquiv {R : Type} [CommRing R] (I : Ideal (MvPolyHIT 2 R))
    (J : Ideal (MvPolynomial (Fin 2) R))
    (hIJ : J = I.map (mvPolyHITAlgEquivMvPolynomial 2 R).toRingHom) :
    (MvPolynomial (Fin 2) R ⧸ J) ≃ₐ[R] MvPolyHIT 2 R ⧸ I :=
  (Ideal.quotientEquivAlg I J (mvPolyHITAlgEquivMvPolynomial 2 R) hIJ).symm

private lemma intProp56Ideal_map_eq :
    intProp56Ideal = intProp56IdealHIT.map (mvPolyHITAlgEquivMvPolynomial 2 ℤ).toRingHom := by
  rw [intProp56Ideal_def, intProp56IdealHIT, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_pow, map_mul, map_zsmul,
    mvPolyHITAlgEquivMvPolynomial_X]
  simp only [zsmul_eq_mul, Int.cast_ofNat]

/-- Integral cohomology ring isomorphism
`CohomologyRingHIT K² ℤ ≃+* MvPolyHIT 2 ℤ ⧸ (X², X Y, 2 Y, Y²)`. -/
def kleinBottleOplusHITIntCohomologyRingEquiv :
    CohomologyRingHIT (TopCat.of KleinBottle) ℤ ≃+* MvPolyHIT 2 ℤ ⧸ intProp56IdealHIT :=
  (oplusHITRingEquivDirectSum ℕ _).trans (kleinBottleIntCohomologyRingEquiv.trans
    (mvPolyHITQuotEquiv intProp56IdealHIT intProp56Ideal intProp56Ideal_map_eq).toRingEquiv)

/-- Integral cohomology ring isomorphism
`CohomologyRingHIT (ℝP² ∨ S¹) ℤ ≃+* MvPolyHIT 2 ℤ ⧸ (X², X Y, 2 Y, Y²)`. -/
def rp2WedgeS1OplusHITIntCohomologyRingEquiv :
    CohomologyRingHIT (TopCat.of RP2WedgeS1) ℤ ≃+* MvPolyHIT 2 ℤ ⧸ intProp56IdealHIT :=
  (oplusHITRingEquivDirectSum ℕ _).trans (rp2WedgeS1IntCohomologyRingEquiv.trans
    (mvPolyHITQuotEquiv intProp56IdealHIT intProp56Ideal intProp56Ideal_map_eq).toRingEquiv)

/-- Function-subtype `OplusFun` integral cohomology ring equivalence for `K²`. -/
def kleinBottleOplusFunIntCohomologyRingEquiv :
    OplusFun (CohGroup (TopCat.of KleinBottle) ℤ) ≃+* MvPolyHIT 2 ℤ ⧸ intProp56IdealHIT :=
  (oplusHITNatRingEquivOplusFun _).symm.trans kleinBottleOplusHITIntCohomologyRingEquiv

/-- Function-subtype `OplusFun` integral cohomology ring equivalence for `ℝP² ∨ S¹`. -/
def rp2WedgeS1OplusFunIntCohomologyRingEquiv :
    OplusFun (CohGroup (TopCat.of RP2WedgeS1) ℤ) ≃+* MvPolyHIT 2 ℤ ⧸ intProp56IdealHIT :=
  (oplusHITNatRingEquivOplusFun _).symm.trans rp2WedgeS1OplusHITIntCohomologyRingEquiv

/-- Mod-`2` cohomology algebra equivalence
`OplusHIT ℕ H^*(K²; ℤ/2ℤ) ≃ₐ[ZMod 2] MvPolyHIT 2 (ZMod 2) ⧸ (X³, Y², X² + X Y)`. -/
def kleinBottleOplusHITModTwoCohomologyAlgEquiv :
    OplusHIT ℕ (TopCat.of KleinBottle).modTwoCohomology ≃ₐ[ZMod 2]
      MvPolyHIT 2 (ZMod 2) ⧸ kleinModTwoIdealHIT :=
  (oplusHITAlgEquivDirectSum (ZMod 2) ℕ _).trans (kleinBottleModTwoCohomologyAlgEquiv.trans
    (mvPolyHITQuotEquiv kleinModTwoIdealHIT kleinModTwoIdeal (by
      rw [kleinModTwoIdeal, kleinModTwoIdealHIT, Ideal.map_span]
      simp only [Set.image_insert_eq, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_add, map_mul, map_pow,
        mvPolyHITAlgEquivMvPolynomial_X])))

/-- Mod-`2` cohomology algebra equivalence
`OplusHIT ℕ H^*(ℝP² ∨ S¹; ℤ/2ℤ) ≃ₐ[ZMod 2] MvPolyHIT 2 (ZMod 2) ⧸ (X³, X Y, Y²)`. -/
def rp2WedgeS1OplusHITModTwoCohomologyAlgEquiv :
    OplusHIT ℕ (TopCat.of RP2WedgeS1).modTwoCohomology ≃ₐ[ZMod 2]
      MvPolyHIT 2 (ZMod 2) ⧸ rp2WedgeS1ModTwoIdealHIT :=
  (oplusHITAlgEquivDirectSum (ZMod 2) ℕ _).trans (rp2WedgeS1ModTwoCohomologyAlgEquiv.trans
    (mvPolyHITQuotEquiv rp2WedgeS1ModTwoIdealHIT rp2WedgeS1ModTwoIdeal (by
      rw [rp2WedgeS1ModTwoIdeal, rp2WedgeS1ModTwoIdealHIT, Ideal.map_span]
      simp only [Set.image_insert_eq, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_mul, map_pow,
        mvPolyHITAlgEquivMvPolynomial_X])))

/-- Function-subtype `OplusFun` mod-`2` cohomology ring equivalence for `K²`. -/
def kleinBottleOplusFunModTwoCohomologyRingEquiv :
    OplusFun (TopCat.of KleinBottle).modTwoCohomology ≃+*
      MvPolyHIT 2 (ZMod 2) ⧸ kleinModTwoIdealHIT :=
  (oplusHITNatRingEquivOplusFun _).symm.trans
    kleinBottleOplusHITModTwoCohomologyAlgEquiv.toRingEquiv

/-- Function-subtype `OplusFun` mod-`2` cohomology ring equivalence for `ℝP² ∨ S¹`. -/
def rp2WedgeS1OplusFunModTwoCohomologyRingEquiv :
    OplusFun (TopCat.of RP2WedgeS1).modTwoCohomology ≃+*
      MvPolyHIT 2 (ZMod 2) ⧸ rp2WedgeS1ModTwoIdealHIT :=
  (oplusHITNatRingEquivOplusFun _).symm.trans rp2WedgeS1OplusHITModTwoCohomologyAlgEquiv.toRingEquiv

private lemma rp2WedgeS1_ideal_cubed_sq_mul_eq_zero
    (w u : MvPolynomial (Fin 2) (ZMod 2) ⧸ rp2WedgeS1ModTwoIdeal)
    (hw3 : w ^ 3 = 0) (hu2 : u ^ 2 = 0) : w * u = 0 := by
  let mk := Ideal.Quotient.mk rp2WedgeS1ModTwoIdeal
  let X := mk (MvPolynomial.X 0); let Y := mk (MvPolynomial.X 1)
  have hX3 : X ^ 3 = 0 := by rw [← map_pow]; exact mk_span_eq_zero (by simp)
  have hXY : X * Y = 0 := by rw [← map_mul]; exact mk_span_eq_zero (by simp)
  have hY2 : Y ^ 2 = 0 := by rw [← map_pow]; exact mk_span_eq_zero (by simp)
  have hX4 : X ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hX3, zero_mul]
  have hX2Y : X ^ 2 * Y = 0 := by rw [sq, mul_assoc, hXY, mul_zero]
  have hspan := modTwo_span_of_relations (by rw [map_pow]; exact hX3)
    (by rw [map_pow]; exact hY2) (Or.inl (by rw [map_mul]; exact hXY))
  let aug : (MvPolynomial (Fin 2) (ZMod 2) ⧸ rp2WedgeS1ModTwoIdeal) →+* ZMod 2 :=
    Ideal.Quotient.lift rp2WedgeS1ModTwoIdeal
      (MvPolynomial.eval (R := ZMod 2) (0 : Fin 2 → ZMod 2))
      (fun a ha ↦ ringHom_span_eq_zero (MvPolynomial.eval (R := ZMod 2) (0 : Fin 2 → ZMod 2))
        {MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}
        (by rintro g (rfl | rfl | rfl) <;> simp) a ha)
  obtain ⟨cw, hweq⟩ := hspan w; obtain ⟨cu, hueq⟩ := hspan u
  have haug (c : Fin 4 → ZMod 2) : aug (modTwoNF rp2WedgeS1ModTwoIdeal c) = c 0 := by
    change MvPolynomial.eval 0 _ = c 0; simp
  have hc0 : cw 0 = 0 := by
    have h0 : cw 0 ^ 3 = 0 := by rw [← haug cw, ← hweq, ← map_pow, hw3, map_zero]
    rcases zmod2_eq_zero_or_one (cw 0) with h | h <;> simp_all
  have hd0 : cu 0 = 0 := by
    have h0 : cu 0 ^ 2 = 0 := by rw [← haug cu, ← hueq, ← map_pow, hu2, map_zero]
    rcases zmod2_eq_zero_or_one (cu 0) with h | h <;> simp_all
  have hsq_add (a b : MvPolynomial (Fin 2) (ZMod 2) ⧸ rp2WedgeS1ModTwoIdeal) :
      (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [zmod2_quot_char2 _ (a * b), add_zero]
  have hu_sq : u ^ 2 = mk (MvPolynomial.C (cu 1 ^ 2)) * X ^ 2 := by
    rw [hueq, modTwoNF_eq, hd0, map_zero, map_zero, zero_add, hsq_add, hsq_add, mul_pow,
      mul_pow, mul_pow, hY2, mul_zero, add_zero, ← pow_mul, hX4, mul_zero, add_zero, ← map_pow,
      ← MvPolynomial.C_pow]
  have hd1 : cu 1 = 0 := by
    by_contra hne
    have h1 : cu 1 = 1 := (zmod2_eq_zero_or_one (cu 1)).resolve_left hne
    simp only [hu2, h1, one_pow, map_one, one_mul] at hu_sq
    have hpull := congrArg rp2WedgeS1ModTwoCohomologyAlgEquiv.symm hu_sq.symm
    have hX0 : rp2WedgeS1ModTwoCohomologyAlgEquiv.symm X =
        DirectSum.of (TopCat.of RP2WedgeS1).modTwoCohomology 1 rp2WedgeS1Alpha := by
      dsimp [rp2WedgeS1ModTwoCohomologyAlgEquiv]; exact modTwoIdealQuotientAlgEquiv_symm_X 0
    rw [map_zero, map_pow, hX0, sq, TopCat.modTwoCohomologyRing_of_mul_of] at hpull
    change DirectSum.of (TopCat.of RP2WedgeS1).modTwoCohomology 2
      (cup11 (ZMod 2) (TopCat.of RP2WedgeS1) rp2WedgeS1Alpha rp2WedgeS1Alpha) = 0 at hpull
    rw [rp2WedgeS1_cup_relations.1] at hpull
    have := congrArg (fun x : (TopCat.of RP2WedgeS1).ModTwoCohomologyRing ↦ x 2) hpull
    simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at this
    exact rp2WedgeS1Gamma_ne_zero this
  rw [hweq, hueq, modTwoNF_eq, modTwoNF_eq, hc0, hd0, hd1]
  simp only [map_zero, zero_mul, zero_add]
  calc _ = mk (MvPolynomial.C (cw 1)) * mk (MvPolynomial.C (cu 2)) * (X * Y) +
        mk (MvPolynomial.C (cw 1)) * mk (MvPolynomial.C (cu 3)) * X ^ 3 +
        mk (MvPolynomial.C (cw 2)) * mk (MvPolynomial.C (cu 2)) * Y ^ 2 +
        (mk (MvPolynomial.C (cw 2)) * mk (MvPolynomial.C (cu 3)) +
          mk (MvPolynomial.C (cw 3)) * mk (MvPolynomial.C (cu 2))) * (X ^ 2 * Y) +
        mk (MvPolynomial.C (cw 3)) * mk (MvPolynomial.C (cu 3)) * X ^ 4 := by ring
    _ = 0 := by rw [hXY, hX3, hY2, hX2Y, hX4]; simp

/-- Non-existence of a ring isomorphism between the mod-`2` quotient polynomial models of
`K²` and `ℝP² ∨ S¹`. -/
theorem isEmpty_ringEquiv_kleinModTwo_rp2WedgeS1ModTwo :
    IsEmpty ((MvPolynomial (Fin 2) (ZMod 2) ⧸ kleinModTwoIdeal) ≃+*
      (MvPolynomial (Fin 2) (ZMod 2) ⧸ rp2WedgeS1ModTwoIdeal)) := ⟨fun e ↦ by
  let mk := Ideal.Quotient.mk kleinModTwoIdeal
  let w : MvPolynomial (Fin 2) (ZMod 2) ⧸ kleinModTwoIdeal := mk (MvPolynomial.X 0)
  let u : MvPolynomial (Fin 2) (ZMod 2) ⧸ kleinModTwoIdeal := mk (MvPolynomial.X 1)
  have hw3 : w ^ 3 = 0 := by rw [← map_pow]; exact mk_span_eq_zero (by simp)
  have hu2 : u ^ 2 = 0 := by rw [← map_pow]; exact mk_span_eq_zero (by simp)
  have hmul : w * u ≠ 0 := fun h0 ↦ by
    have hpull := congrArg kleinBottleModTwoCohomologyAlgEquiv.symm h0
    have hw' : kleinBottleModTwoCohomologyAlgEquiv.symm w =
        DirectSum.of (TopCat.of KleinBottle).modTwoCohomology 1 kleinBottleAlpha := by
      dsimp [kleinBottleModTwoCohomologyAlgEquiv]; exact modTwoIdealQuotientAlgEquiv_symm_X 0
    have hu' : kleinBottleModTwoCohomologyAlgEquiv.symm u =
        DirectSum.of (TopCat.of KleinBottle).modTwoCohomology 1 kleinBottleBeta := by
      dsimp [kleinBottleModTwoCohomologyAlgEquiv]; exact modTwoIdealQuotientAlgEquiv_symm_X 1
    rw [map_mul, map_zero, hw', hu', TopCat.modTwoCohomologyRing_of_mul_of] at hpull
    change DirectSum.of (TopCat.of KleinBottle).modTwoCohomology 2
      (cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleAlpha kleinBottleBeta) = 0 at hpull
    rw [kleinBottle_cup_relations.2.1] at hpull
    have := congrArg (fun x : (TopCat.of KleinBottle).ModTwoCohomologyRing ↦ x 2) hpull
    simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at this
    exact kleinBottleGamma_ne_zero this
  have he : e (w * u) = 0 := by
    rw [map_mul]
    exact rp2WedgeS1_ideal_cubed_sq_mul_eq_zero (e w) (e u)
      (by rw [← map_pow, hw3, map_zero]) (by rw [← map_pow, hu2, map_zero])
  exact hmul (e.injective (he.trans (map_zero e).symm))⟩

/-- The mod-`2` cohomology rings of `K²` and `ℝP² ∨ S¹` are non-isomorphic. -/
theorem isEmpty_ringEquiv_klein_rp2WedgeS1_modTwoCohomologyRing :
    IsEmpty ((TopCat.of KleinBottle).ModTwoCohomologyRing ≃+*
      (TopCat.of RP2WedgeS1).ModTwoCohomologyRing) := ⟨fun e ↦
  isEmpty_ringEquiv_kleinModTwo_rp2WedgeS1ModTwo.false
    (kleinBottleModTwoCohomologyAlgEquiv.symm.toRingEquiv.trans
      (e.trans rp2WedgeS1ModTwoCohomologyAlgEquiv.toRingEquiv))⟩

/-- `CohomologyRingHIT (TopCat.of KleinBottle) (ZMod 2)` and
`CohomologyRingHIT (TopCat.of RP2WedgeS1) (ZMod 2)` are non-isomorphic. -/
theorem isEmpty_ringEquiv_klein_rp2WedgeS1_cohomologyRingHIT_modTwo :
    IsEmpty (CohomologyRingHIT (TopCat.of KleinBottle) (ZMod 2) ≃+*
      CohomologyRingHIT (TopCat.of RP2WedgeS1) (ZMod 2)) := ⟨fun e ↦
  isEmpty_ringEquiv_klein_rp2WedgeS1_modTwoCohomologyRing.false
    ((cohomologyRingHITEquivSingularCohomologyRing (TopCat.of KleinBottle) (ZMod 2)).symm.trans
      (e.trans (cohomologyRingHITEquivSingularCohomologyRing (TopCat.of RP2WedgeS1) (ZMod 2))))⟩

/-- `K²` and `ℝP² ∨ S¹` are not homotopy equivalent. -/
theorem kleinBottle_not_homotopyEquiv_rp2WedgeS1 :
    IsEmpty (ContinuousMap.HomotopyEquiv KleinBottle RP2WedgeS1) := ⟨fun e ↦
  isEmpty_ringEquiv_klein_rp2WedgeS1_modTwoCohomologyRing.false
    (TopCat.modTwoCohomologyRingEquivOfHomotopyEquiv e).symm.toRingEquiv⟩

/-- `K²` and `ℝP² ∨ S¹` are not homeomorphic. -/
theorem kleinBottle_not_homeomorph_rp2WedgeS1 : IsEmpty (KleinBottle ≃ₜ RP2WedgeS1) :=
  ⟨fun e ↦ kleinBottle_not_homotopyEquiv_rp2WedgeS1.false e.toHomotopyEquiv⟩

end ModTwoRingsAndCorollary59

end

end Papers.arxiv_2212_04182
