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
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import PaperLib.Topology.Constructions.TruncatedSym.Circle
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.Cellular.Bockstein
import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
import PaperLib.AlgebraicTopology.Cohomology.Reduced
import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
import PaperLib.AlgebraicTopology.Singular.WangSequence.Betti
import PaperLib.AlgebraicTopology.Singular.WangSequence.Symmetry
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
import TauCeti.Geometry.Sphere.Circle

/-!
# Klein Bottle and `ℝP² ∨ S¹`: Integral Cohomology Ring (`arXiv:2212.04182v1`, Section 5.3)

Formalizes the first half of Section 5.3 of Lamiaux, Ljungström, and Mörtberg,
*"Computing Cohomology Rings in Cubical Agda"* (`arXiv:2212.04182v1`):

1. Spaces `KleinBottle` (`K²`) and `RP2WedgeS1` (`ℝP² ∨ S¹`), path-connectedness, and shared mod-`2`
   and wedge-sum cohomology helpers.
2. Integral cohomology groups `Hⁿ(K²; ℤ)` and `Hⁿ(ℝP² ∨ S¹; ℤ)` (`ℤ` in degrees `0, 1`, `ℤ/2ℤ` in
   degree `2`, `0` above degree `2`), additive comparison across all degrees, and degree-`1`
   cup-product vanishing.
3. **Proposition 5.6**: `H^*(K²; ℤ) ≃+* ℤ[X, Y] / (X², XY, 2Y, Y²) ≃+* H^*(ℝP² ∨ S¹; ℤ)`.
-/

public section

namespace Papers.arxiv_2212_04182

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits MonoidalCategory TauCeti
  Topology

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Spaces `KleinBottle` and `RP2WedgeS1`, well-pointedness, and shared helpers -/

section Spaces

/-- Canonical basepoint `[e₀] ∈ ℝP²`. -/
@[expose] def rp2Basepoint : RealProjectiveSpace 2 :=
  RealProjectiveSpace.mk 2 ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Two-summand indexed family for `ℝP² ∨ S¹`. -/
abbrev RP2WedgeS1Fam : Bool → Type
  | true => RealProjectiveSpace 2
  | false => TopCat.sphere.{0} 1

/-- Topological space instances on the summands of `ℝP² ∨ S¹`. -/
instance instTopologicalSpaceRP2WedgeS1Fam (b : Bool) :
    TopologicalSpace (RP2WedgeS1Fam b) :=
  match b with | true => inferInstance | false => inferInstance

/-- Basepoint family for `ℝP² ∨ S¹`. -/
@[expose] def rp2WedgeS1Base : ∀ b : Bool, RP2WedgeS1Fam b
  | true => rp2Basepoint
  | false => TopCat.sphereBasepoint.{0} 1

/-- The wedge sum `ℝP² ∨ S¹` of the real projective plane and the circle. -/
abbrev RP2WedgeS1 : Type := WedgeSum rp2WedgeS1Base

/-- Graded cohomology carrier matching `TopCat.SingularCohomologyRing` (`ModuleCat.instLinear`). -/
abbrev CohomologyGrade (K : Type) [CommRing K] (X : TopCat.{0}) (n : ℕ) : Type :=
  (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type)

private abbrev mZ : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
private abbrev kPhi : Circle ≃ₜ Circle := circleInvHomeomorph

/-- Degree-`(1, 1)` singular cup product `H¹(X; K) → H¹(X; K) → H²(X; K)`. -/
abbrev cup11 (K : Type) [CommRing K] (X : TopCat.{0})
    (a b : CohomologyGrade K X 1) : CohomologyGrade K X 2 :=
  X.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom 1 1 2 rfl a b

/-- Basepoints of both summands of `ℝP² ∨ S¹` form closed singletons. -/
theorem rp2WedgeS1_base_closed (b : Bool) :
    IsClosed ({rp2WedgeS1Base b} : Set (RP2WedgeS1Fam b)) := by
  cases b <;> [exact TopCat.isClosed_singleton_sphereBasepoint 1; exact isClosed_singleton]

/-- Open contractible-relative basepoint neighborhoods on both summands of `ℝP² ∨ S¹`. -/
theorem rp2WedgeS1_good_nbhd :
    ∃ (U : ∀ b : Bool, Set (RP2WedgeS1Fam b)) (hxU : ∀ b, rp2WedgeS1Base b ∈ U b),
      (∀ b, IsOpen (U b)) ∧ (∀ b, Nonempty ((ContinuousMap.id (U b)).HomotopyRel
        (.const (U b) ⟨rp2WedgeS1Base b, hxU b⟩) {⟨rp2WedgeS1Base b, hxU b⟩})) := by
  obtain ⟨U₁, hxU₁, hUo₁, hH₁⟩ :=
    PaperLib.RealProjectiveSpace.exists_open_homotopyRel_singleton 2 rp2Basepoint
  refine ⟨fun b ↦ match b with | true => U₁ | false => TopCat.sphereBasepointNbhd 1,
    fun b ↦ match b with
      | true => hxU₁ | false => TopCat.sphereBasepoint_mem_sphereBasepointNbhd 1,
    fun b ↦ match b with | true => hUo₁ | false => TopCat.isOpen_sphereBasepointNbhd 1,
    fun b ↦ by cases b <;> [exact TopCat.nonempty_homotopyRel_sphereBasepointNbhd 1; exact hH₁]⟩

/-- Positive-degree wedge-sum splitting for `ℝP² ∨ S¹` with `M`-coefficients. -/
def rp2WedgeS1SuccPiEquiv (k : Type) [CommRing k] [Linear k (ModuleCat.{0} k)]
    (M : ModuleCat.{0} k) (m : ℕ) :
    (TopCat.of RP2WedgeS1).singularCohomology (ModuleCat.of k k) k M (m + 1) ≃ₗ[k]
      (∀ b : Bool, (TopCat.of (RP2WedgeS1Fam b)).singularCohomology
        (ModuleCat.of k k) k M (m + 1)) :=
  WedgeSum.singularCohomologySuccPiEquiv (ModuleCat.of k k) k M rp2WedgeS1Base
    rp2WedgeS1_base_closed rp2WedgeS1_good_nbhd.choose_spec.2.1
    rp2WedgeS1_good_nbhd.choose_spec.1 rp2WedgeS1_good_nbhd.choose_spec.2.2 m

/-- Collapse a `Bool`-indexed dependent product of `k`-modules when the complementary summand is a
subsingleton. -/
def boolPiEquiv {k : Type} [CommRing k] {F : Bool → Type*}
    [∀ b, AddCommGroup (F b)] [∀ b, Module k (F b)] (b₀ : Bool) (h0 : Subsingleton (F (!b₀)))
    {M : Type*} [AddCommGroup M] [Module k M] (e : F b₀ ≃ₗ[k] M) : (∀ b, F b) ≃ₗ[k] M where
  toFun f := e (f b₀)
  invFun z b := if h : b = b₀ then h ▸ e.symm z else 0
  left_inv f := funext fun b ↦ by
    by_cases h : b = b₀
    · subst h; simp
    · have hb : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hb; dsimp; rw [dite_eq_right_of_eq_false (eq_false h)]; exact h0.elim _ _
  right_inv z := by simp
  map_add' _ _ := e.map_add _ _
  map_smul' _ _ := e.map_smul _ _

/-- The Klein bottle `K²` is path-connected. -/
theorem pathConnectedSpace_kleinBottle : PathConnectedSpace KleinBottle :=
  KleinBottle.surjective_torusDoubleCover.pathConnectedSpace KleinBottle.torusDoubleCover.continuous

/-- The wedge sum `ℝP² ∨ S¹` is path-connected. -/
theorem pathConnectedSpace_rp2WedgeS1 : PathConnectedSpace RP2WedgeS1 := by
  have : PathConnectedSpace (TopCat.sphere.{0} 1) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by decide)
  refine ⟨⟨WedgeSum.base rp2WedgeS1Base⟩, fun x y ↦ ?_⟩
  have hbase (w : RP2WedgeS1) : Joined w (WedgeSum.base rp2WedgeS1Base) := by
    induction w using WedgeSum.ind with
    | base => exact Joined.refl _
    | incl b z =>
        have hj : Joined z (rp2WedgeS1Base b) := by
          cases b <;> [exact PathConnectedSpace.joined _ _; exact PathConnectedSpace.joined _ _]
        exact (hj.map (WedgeSum.incl rp2WedgeS1Base b).continuous).trans
          (by rw [WedgeSum.incl_apply_self])
  exact (hbase x).trans (hbase y).symm

/-- Canonical normalized linear isomorphism `H⁰(X; k) ≃ₗ[k] k` sending `singularCohomologyOne k`
to `1` on any path-connected space `X`. -/
def pathConnectedCohomologyZeroUnitEquiv (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (k : Type) [CommRing k] :
    { e : CohomologyGrade k (TopCat.of X) 0 ≃ₗ[k] k //
      e ((TopCat.of X).singularCohomologyOne k) = 1 } := by
  have := (TopCat.of X).isIso_singularCohomology₀η (ModuleCat.of k k) k (ModuleCat.of k k)
  let φ : CohomologyGrade k (TopCat.of X) 0 ≃ₗ[k] k :=
    (asIso ((TopCat.of X).singularCohomology₀η (ModuleCat.of k k) k
      (ModuleCat.of k k))).symm.toLinearEquiv ≪≫ₗ
      ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k k
  let P0 := TopCat.of PUnit.{1}
  let pt : P0 ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const PUnit.{1} (Classical.arbitrary X))
  let evalPt := (TopCat.singularCohomologyPointEval k P0 0).comp
    (TopCat.singularCohomologyMap pt 0).hom
  have heval1 : evalPt ((TopCat.of X).singularCohomologyOne k) = 1 := by
    change TopCat.singularCohomologyPointEval k P0 0
      (TopCat.singularCohomologyMap pt 0 ((TopCat.of X).singularCohomologyOne k)) = 1
    rw [TopCat.singularCohomologyMap_singularCohomologyOne,
      TopCat.singularCohomologyPointEval_zero_one]
  let u : k := φ ((TopCat.of X).singularCohomologyOne k); let v : k := evalPt (φ.symm 1)
  have huv : u * v = 1 := by
    have h1 : φ.symm u = (TopCat.of X).singularCohomologyOne k := φ.symm_apply_apply _
    have h2 : evalPt (φ.symm u) = u * v := by
      have : φ.symm u = u • φ.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    rw [← h2, h1, heval1]
  have huv' : v * u = 1 := mul_comm v u ▸ huv
  refine ⟨
    { toFun := fun x ↦ v * φ x
      invFun := fun c ↦ φ.symm (u * c)
      left_inv := fun x ↦ by
        change φ.symm (u * (v * φ x)) = x; rw [← mul_assoc, huv, one_mul, φ.symm_apply_apply]
      right_inv := fun c ↦ by
        change v * φ (φ.symm (u * c)) = c; rw [φ.apply_symm_apply, ← mul_assoc, huv', one_mul]
      map_add' := fun x y ↦ by rw [map_add, mul_add]
      map_smul' := fun r x ↦ by
        rw [map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring }, huv'⟩

private def zLinearEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (e : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { e with map_smul' := fun c x ↦ by have h := map_intCast_smul e ℤ ℤ c x; rwa [Int.cast_id] at h }

private def addEquivOfLinearEquiv {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    {_ : Module R A} {_ : Module R B} (e : A ≃ₗ[R] B) : A ≃+ B where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add

private def pathConnectedHomologyZeroIso {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (R : Type) [CommRing R] :
    ((singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).obj (TopCat.of X) ≅
      ModuleCat.of R R where
  hom := (TopCat.of X).singularHomology₀ε (ModuleCat.of R R)
  inv := singularHomology₀Section (ModuleCat.of R R) (Classical.arbitrary X)
  hom_inv_id := singularHomology₀ε_singularHomology₀Section (ModuleCat.of R R) _
  inv_hom_id := singularHomology₀Section_singularHomology₀ε (ModuleCat.of R R) _

private def circleIsoSphereOne : TopCat.of Circle ≅ TopCat.sphere.{0} 1 :=
  (TopCat.isoOfHomeo Homeomorph.ulift).symm ≪≫ sphereOneIsoCircle.symm

private def unitAddCircleIsoSphereOne : TopCat.of UnitAddCircle ≅ TopCat.sphere.{0} 1 :=
  TopCat.isoOfHomeo (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) ≪≫ circleIsoSphereOne

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- In a `ZMod 2`-module, scalar multiplication of a nonzero vector vanishes only at `0`. -/
theorem zmod2_smul_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {v : V}
    (hv : v ≠ 0) (c : ZMod 2) (hc : c • v = 0) : c = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rfl
  · rw [one_smul] at hc; exact absurd hc hv

/-- A nonzero vector `v` in a `1`-dimensional `ZMod 2`-vector space gives a bijection
`c ↦ c • v`. -/
theorem zmod2_bij_of_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hfin : Module.finrank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) :
    Function.Bijective (fun c : ZMod 2 ↦ c • v) := by
  have : Module.Finite (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  have hinj : Function.Injective (LinearMap.toSpanSingleton (ZMod 2) V v) := fun c₁ c₂ h ↦
    sub_eq_zero.1 (zmod2_smul_eq_zero hv _ (by rw [sub_smul]; exact sub_eq_zero.2 h))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_self, hfin])).1 hinj⟩

end Spaces

/-! ### 2. Integral homology and cohomology of `KleinBottle` -/

section KleinBottleIntegral

/-- Explicit formula for the `n`-th iterate of `circleInvHomeomorph` on `Circle`. -/
theorem circleInv_zpow_coe (n : ℤ) (z : Circle) :
    (((circleInvHomeomorph ^ n) z : Circle) : ℂ) =
      if Even n then (z : ℂ) else star (z : ℂ) := by
  have h2 : circleInvHomeomorph ^ (2 : ℤ) = 1 := Homeomorph.ext fun w ↦ by
    change circleInvHomeomorph (circleInvHomeomorph w) = w; simp [circleInvHomeomorph_apply]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [zpow_mul, h2]
  · rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
    simp only [Int.not_even_two_mul_add_one m, ↓reduceIte, circleInvHomeomorph_apply]
    exact (Circle.coe_inv z).symm.trans (Circle.coe_inv_eq_conj z)

/-- Constant-fiber section `UnitAddCircle → KleinBottle` at any `circleInvHomeomorph`-fixed
point `z : Circle`. -/
def kbSectionAt (z : Circle) (hz : ∀ n : ℤ, (circleInvHomeomorph ^ n) z = z) :
    C(UnitAddCircle, KleinBottle) where
  toFun := Quotient.lift (fun t : ℝ ↦ MappingTorus.mk circleInvHomeomorph z t)
      fun a b hab ↦ by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 hab)
    have hnb : b = a + n := by linarith [show (n : ℝ) = -a + b by simpa [zsmul_eq_mul] using hn]
    have hmk : MappingTorus.mk circleInvHomeomorph z (a + n) =
        MappingTorus.mk circleInvHomeomorph z a := by
      nth_rw 1 [← hz n]; exact MappingTorus.mk_vadd circleInvHomeomorph n z a
    exact hmk.symm.trans (by rw [hnb])
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    ((MappingTorus.continuous_mk circleInvHomeomorph).comp
      (continuous_const.prodMk continuous_id))

/-- Higher singular homology of `Circle` vanishes in degrees `q > 1`. -/
theorem isZero_homology_circle_gt_one (R : Type) [CommRing R] {q : ℕ} (hq : 1 < q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).obj (TopCat.of Circle)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of R R) (n := 1) (q := m)
    (by omega)).of_iso
    (((singularHomologyFunctor (ModuleCat.{0} R) (m + 1)).obj (ModuleCat.of R R)).mapIso
      circleIsoSphereOne)

private def circleHomologyOneLinearEquiv (R : Type) [CommRing R] :
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
      (TopCat.of Circle)).homology 1 ≃ₗ[R] R :=
  (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).mapIso
    circleIsoSphereOne ≪≫ ((reducedSingularHomologySuccIso (ModuleCat.of R R) 0).app
    (TopCat.sphere.{0} 1)).symm ≪≫ reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R)
    1).toLinearEquiv

private def circleCohomologyOneLinearEquiv (R : Type) [CommRing R] :
    (TopCat.of UnitAddCircle).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) 1 ≃ₗ[R]
      R :=
  ((singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) 1).mapIso
    unitAddCircleIsoSphereOne.symm.op).toLinearEquiv ≪≫ₗ
    singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) 0

private lemma isZero_cohomology_unitAddCircle_two (R : Type) [CommRing R] :
    IsZero ((TopCat.of UnitAddCircle).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 2) :=
  (isZero_singularCohomology_topCatSphere_of_ne R (ModuleCat.of R R) 1 1 (by decide)).of_iso
    ((singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) 2).mapIso
      unitAddCircleIsoSphereOne.symm.op)

private lemma kleinBottle_homology_ge_two_zero {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of KleinBottle)) := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have hmono : Mono (HomologicalComplex.homologyMap
        (MappingTorus.wangEndomorphism kPhi mZ) 1) := by
      rw [MappingTorus.homologyMap_wangEndomorphism,
        MappingTorus.homologyMap_monodromyChainMap_circleInvHomeomorph,
        ModuleCat.mono_iff_injective]
      intro x y hxy
      have h2 : x + x = y + y := by simpa [sub_neg_eq_add] using hxy
      let e := circleHomologyOneLinearEquiv ℤ
      have h0 : e (x + x) = e (y + y) := congrArg e h2
      rw [map_add, map_add] at h0; exact e.injective (by omega)
    have hzero : MappingTorus.wangδ kPhi mZ 1 = 0 :=
      (cancel_mono (HomologicalComplex.homologyMap (MappingTorus.wangEndomorphism kPhi mZ) 1)).1
        (by rw [MappingTorus.wangδ_comp_homologyMap_wangEndomorphism, zero_comp])
    have : Mono (MappingTorus.wangδ kPhi mZ 1) := (MappingTorus.wang_exact₃ kPhi mZ 1).mono_g
      ((isZero_homology_circle_gt_one ℤ (by decide)).eq_of_src _ _)
    exact (MappingTorus.wang_exact₃ kPhi mZ 1).isZero_of_both_zeros
      ((isZero_homology_circle_gt_one ℤ (by decide)).eq_of_src _ _) hzero
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    exact (MappingTorus.wang_exact₃ kPhi mZ m).isZero_of_both_zeros
      ((isZero_homology_circle_gt_one ℤ (by omega)).eq_of_src _ _)
      ((isZero_homology_circle_gt_one ℤ (by omega)).eq_of_tgt _ _)

private abbrev kleinBottle_H1_shortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (kernel.ι (MappingTorus.wangδ kPhi mZ 0)) (MappingTorus.wangδ kPhi mZ 0)
    (kernel.condition _)

private lemma kleinBottle_H1_shortExact : kleinBottle_H1_shortComplex.ShortExact :=
  have := MappingTorus.epi_wangδ_zero kPhi mZ
  ModuleCat.shortComplex_shortExact kleinBottle_H1_shortComplex
    (fun x ↦ ⟨fun hx ↦ ⟨(ModuleCat.kernelIsoKer (MappingTorus.wangδ kPhi mZ 0)).inv ⟨x, hx⟩,
      ConcreteCategory.congr_hom
        (ModuleCat.kernelIsoKer_inv_kernel_ι (MappingTorus.wangδ kPhi mZ 0)) ⟨x, hx⟩⟩,
      by rintro ⟨y, rfl⟩
         exact ConcreteCategory.congr_hom (kernel.condition (MappingTorus.wangδ kPhi mZ 0)) y⟩)
    ((ModuleCat.mono_iff_injective _).1 inferInstance) ((ModuleCat.epi_iff_surjective _).1 this)

private def kleinBottle_H1_kerIsoZMod2 :
    kleinBottle_H1_shortComplex.X₁ ≅ ModuleCat.of ℤ (ZMod 2) := by
  let p := MappingTorus.wangδ kPhi mZ 0
  let eC := circleHomologyOneLinearEquiv ℤ
  let e1 := (ModuleCat.kernelIsoKer p).toLinearEquiv.trans
    (LinearEquiv.ofEq _ _ (MappingTorus.range_homologyMap_fibreInclusionChainMap kPhi 0).symm)
  let R := LinearMap.range (LinearMap.id -
    (HomologicalComplex.homologyMap (MappingTorus.monodromyChainMap kPhi mZ) 1).hom)
  have hrange : R = (ℤ ∙ (2 : ℤ)).comap eC.toLinearMap := by
    dsimp [R]; rw [MappingTorus.homologyMap_monodromyChainMap_circleInvHomeomorph]
    ext x; simp only [ModuleCat.hom_neg, ModuleCat.hom_id, sub_neg_eq_add, LinearMap.mem_range,
      LinearMap.add_apply, LinearMap.id_apply, Submodule.mem_comap, LinearEquiv.coe_coe,
      Submodule.mem_span_singleton, smul_eq_mul]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eC a, by rw [← ha, map_add]; ring⟩,
      fun ⟨c, hc⟩ ↦ ⟨eC.symm c, eC.injective
        (by rw [map_add, eC.apply_symm_apply, ← two_mul, mul_comm 2 c, hc])⟩⟩
  have hmap : R.map eC.toLinearMap = ℤ ∙ (2 : ℤ) := by
    rw [hrange, Submodule.map_comap_eq_self
      (by rw [LinearMap.range_eq_top.2 eC.surjective]; exact le_top)]
  let e123 := e1.trans ((MappingTorus.wangCokernelEquiv kPhi 1).symm.trans
    (Submodule.Quotient.equiv R (ℤ ∙ (2 : ℤ)) eC hmap))
  exact (zLinearEquivOfAddEquiv ((addEquivOfLinearEquiv e123).trans
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv)).toModuleIso

/-- Canonical bundle projection `K² → S¹` of the Klein bottle as a mapping torus. -/
def kleinBottle_proj : C(KleinBottle, UnitAddCircle) :=
  ⟨MappingTorus.proj kPhi, MappingTorus.continuous_proj kPhi⟩

private def kleinBottle_section : C(UnitAddCircle, KleinBottle) :=
  kbSectionAt 1 fun n ↦ Subtype.ext (by rw [circleInv_zpow_coe]; split_ifs <;> simp)

private def kleinBottle_H1_homEquiv :
    (kleinBottle_H1_shortComplex.X₂ ⟶ mZ) ≃ₗ[ℤ] (kleinBottle_H1_shortComplex.X₃ ⟶ mZ) := by
  have hS := kleinBottle_H1_shortExact
  have : Projective kleinBottle_H1_shortComplex.X₃ :=
    Projective.of_iso (pathConnectedHomologyZeroIso ℤ).symm inferInstance
  have : Epi kleinBottle_H1_shortComplex.g := MappingTorus.epi_wangδ_zero kPhi mZ
  let σ := Projective.factorThru (𝟙 kleinBottle_H1_shortComplex.X₃) kleinBottle_H1_shortComplex.g
  have hσ : σ ≫ kleinBottle_H1_shortComplex.g = 𝟙 _ :=
    Projective.factorThru_comp (𝟙 _) kleinBottle_H1_shortComplex.g
  have htor : ∀ φ : kleinBottle_H1_shortComplex.X₁ ⟶ mZ, φ = 0 := fun φ ↦ by
    ext x; have h2 : (2 : ℤ) • x = 0 := (kleinBottle_H1_kerIsoZMod2.toLinearEquiv).injective <| by
      rw [map_zsmul, map_zero, zsmul_eq_mul]
      change ((2 : ℤ) : ZMod 2) * _ = 0; rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    exact (mul_eq_zero.1 (by rw [← zsmul_eq_mul, ← map_zsmul, h2, map_zero])).resolve_left
      (by decide)
  exact
    { toFun := fun g ↦ σ ≫ g, invFun := fun f ↦ kleinBottle_H1_shortComplex.g ≫ f
      left_inv := fun g ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        have hgx : kleinBottle_H1_shortComplex.g (x - σ (kleinBottle_H1_shortComplex.g x)) = 0 := by
          rw [map_sub, ← ConcreteCategory.comp_apply, hσ, ModuleCat.id_apply, sub_self]
        obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact _ hgx
        have hfy : g (kleinBottle_H1_shortComplex.f y) = 0 := by
          rw [← ConcreteCategory.comp_apply, htor (kleinBottle_H1_shortComplex.f ≫ g)]; rfl
        rw [hy, map_sub, sub_eq_zero] at hfy; exact hfy.symm
      right_inv := fun f ↦ by
        change σ ≫ (kleinBottle_H1_shortComplex.g ≫ f) = f
        rw [← Category.assoc, hσ, Category.id_comp]
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }

/-- Zeroth integral cohomology of the Klein bottle: `H⁰(K²; ℤ) ≃ₗ[ℤ] ℤ`. -/
def kleinBottleCohomologyIntZeroEquiv :
    (TopCat.of KleinBottle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0
      ≃ₗ[ℤ] ℤ :=
  have := pathConnectedSpace_kleinBottle; (pathConnectedCohomologyZeroUnitEquiv KleinBottle ℤ).1

/-- `kleinBottleCohomologyIntZeroEquiv` maps the unit class `1 ∈ H⁰(K²; ℤ)` to `1 : ℤ`. -/
theorem kleinBottleCohomologyIntZeroEquiv_one :
    kleinBottleCohomologyIntZeroEquiv ((TopCat.of KleinBottle).singularCohomologyOne ℤ) = 1 :=
  have := pathConnectedSpace_kleinBottle; (pathConnectedCohomologyZeroUnitEquiv KleinBottle ℤ).2

/-- First integral cohomology of the Klein bottle: `H¹(K²; ℤ) ≃ₗ[ℤ] ℤ`. -/
def kleinBottleCohomologyIntOneEquiv :
    (TopCat.of KleinBottle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1
      ≃ₗ[ℤ] ℤ :=
  have := pathConnectedSpace_kleinBottle
  have : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj
      (TopCat.of KleinBottle)) :=
    Projective.of_iso (pathConnectedHomologyZeroIso ℤ).symm inferInstance
  LinearEquiv.ofBijective _
    ((TopCat.of KleinBottle).singularKronecker_bijective_succ_of_projective_homology mZ mZ 0) ≪≫ₗ
    kleinBottle_H1_homEquiv ≪≫ₗ
    Linear.homCongr ℤ (pathConnectedHomologyZeroIso ℤ) (Iso.refl mZ) ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf ℤ ℤ ℤ

private lemma bij_kleinBottle_proj_cohomology_int_one :
    Function.Bijective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom kleinBottle_proj) 1) := by
  let eS := circleCohomologyOneLinearEquiv ℤ; let eK := kleinBottleCohomologyIntOneEquiv
  let pMap := TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom kleinBottle_proj) 1
  let sMap := TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom kleinBottle_section) 1
  let F : ℤ →ₗ[ℤ] ℤ := eK.toLinearMap.comp (pMap.hom.comp eS.symm.toLinearMap)
  let G : ℤ →ₗ[ℤ] ℤ := eS.toLinearMap.comp (sMap.hom.comp eK.symm.toLinearMap)
  have hGF : G (F 1) = 1 := by
    have hcomp : TopCat.ofHom kleinBottle_section ≫ TopCat.ofHom kleinBottle_proj =
        𝟙 (TopCat.of UnitAddCircle) := by
      ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact MappingTorus.proj_mk kPhi 1 t
    have hmap : pMap ≫ sMap = 𝟙 _ := by
      rw [← TopCat.singularCohomologyMap_comp, hcomp, TopCat.singularCohomologyMap_id]
    have h1 := ConcreteCategory.congr_hom hmap (eS.symm 1)
    change sMap (pMap (eS.symm 1)) = eS.symm 1 at h1
    dsimp [F, G]; rw [eK.symm_apply_apply, h1, eS.apply_symm_apply]
  have hmul : F 1 * G 1 = 1 := by
    have h' : G (F 1 • 1) = F 1 * G 1 := by rw [map_smul, smul_eq_mul]
    simpa [smul_eq_mul, mul_one, hGF] using h'.symm
  have hFbij : Function.Bijective F := by
    have heq (x : ℤ) : F x = x * F 1 := by simpa [smul_eq_mul] using F.map_smul x 1
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.1 hmul).imp And.left And.left with h1 | h1
    · exact ⟨fun a b hab ↦ by rw [heq a, heq b, h1, mul_one, mul_one] at hab; exact hab,
        fun y ↦ ⟨y, by rw [heq y, h1, mul_one]⟩⟩
    · exact ⟨fun a b hab ↦ by rw [heq a, heq b, h1] at hab; linarith,
        fun y ↦ ⟨-y, by rw [heq (-y), h1]; ring⟩⟩
  change Function.Bijective pMap.hom
  rw [show pMap.hom = eK.symm.toLinearMap.comp (F.comp eS.toLinearMap) from LinearMap.ext fun x ↦ by
    dsimp [F]; rw [eK.symm_apply_apply, eS.symm_apply_apply]]
  exact eK.symm.bijective.comp (hFbij.comp eS.bijective)

/-- Vanishing of the integral degree-`1` cup product on the Klein bottle `K²`. -/
theorem kleinBottle_int_cup_one_eq_zero
    (x y : (TopCat.of KleinBottle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :
    (TopCat.of KleinBottle).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl x y = 0 := by
  obtain ⟨x₀, rfl⟩ := bij_kleinBottle_proj_cohomology_int_one.2 x
  obtain ⟨y₀, rfl⟩ := bij_kleinBottle_proj_cohomology_int_one.2 y
  have hnat := TopCat.singularCup_naturality (TopCat.ofHom kleinBottle_proj) ℤ
    (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl x₀ y₀
  have hz : (TopCat.of UnitAddCircle).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl x₀ y₀ = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 (isZero_cohomology_unitAddCircle_two ℤ)).elim _ 0
  exact hnat.trans (by rw [hz, map_zero])

private def extOneZMod2Equiv : Ext.{0} (ModuleCat.of ℤ (ZMod 2)) mZ 1 ≃ₗ[ℤ] ZMod 2 := by
  have hS := intModTwoShortComplex_shortExact
  let e0 : Ext.{0} mZ mZ 0 ≃+ ℤ := Ext.addEquiv₀.trans
    ((ModuleCat.homLinearEquiv (R := ℤ) (S := ℤ)).toAddEquiv.trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toAddEquiv)
  let δ : Ext.{0} intModTwoShortComplex.X₁ mZ 0 →+ Ext.{0} intModTwoShortComplex.X₃ mZ 1 :=
    AddMonoidHom.mk' (Ext.precomp hS.extClass mZ (add_zero 1 : 1 + 0 = 1)) (by simp)
  let g : ℤ →+ Ext.{0} intModTwoShortComplex.X₃ mZ 1 := δ.comp e0.symm.toAddMonoidHom
  have hg : Function.Surjective g := fun e ↦ by
    obtain ⟨x, hx⟩ := ((exact_precomp₃ hS mZ 0 1 (add_zero 1)) e).1
      ((Ext.subsingleton_of_projective _ mZ 0).elim _ 0)
    exact ⟨e0 x, by change δ (e0.symm (e0 x)) = e; rwa [e0.symm_apply_apply]⟩
  have hker : g.ker = AddSubgroup.zmultiples (2 : ℤ) := by
    ext n; simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    change δ (e0.symm n) = 0 ↔ ∃ k : ℤ, k * 2 = n
    rw [show δ (e0.symm n) = 0 ↔ ∃ x : Ext.{0} intModTwoShortComplex.X₂ mZ 0,
      Ext.precomp (Ext.mk₀ intModTwoShortComplex.f) mZ (zero_add 0) x = e0.symm n from
      exact_precomp₁ hS mZ 0 1 (add_zero 1) (e0.symm n)]
    have hcomp (x : Ext.{0} mZ mZ 0) :
        e0 (Ext.precomp (Ext.mk₀ intModTwoShortComplex.f) mZ (zero_add 0) x) = 2 * e0 x := by
      change e0 ((Ext.mk₀ ((2 : ℤ) • 𝟙 mZ)).comp x (zero_add 0)) = _
      have hc := TauCeti.ext_addEquiv₀_mk₀_comp ((2 : ℤ) • 𝟙 mZ) x
      dsimp only [e0, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
      rw [hc, Preadditive.zsmul_comp, Category.id_comp, map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e0 x, by rw [mul_comm, ← hcomp x, hx, e0.apply_symm_apply]⟩,
      fun ⟨k, hk⟩ ↦ ⟨e0.symm k, e0.injective (by
        rw [hcomp, e0.apply_symm_apply, e0.apply_symm_apply, mul_comm, hk])⟩⟩
  exact zLinearEquivOfAddEquiv (((QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).trans
    (Int.quotientZMultiplesNatEquivZMod 2))

/-- Second integral cohomology of the Klein bottle: `H²(K²; ℤ) ≃ₗ[ℤ] ZMod 2`. -/
def kleinBottleCohomologyIntTwoEquiv :
    (TopCat.of KleinBottle).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2
      ≃ₗ[ℤ] ZMod 2 := by
  have hz2 : Subsingleton
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + 1)).obj mZ).obj
        (TopCat.of KleinBottle) ⟶ mZ) :=
    ⟨fun f g ↦ (kleinBottle_homology_ge_two_zero (q := 1 + 1) (by decide)).eq_of_src f g⟩
  let eProd : (Ext.{0} (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj mZ).obj
        (TopCat.of KleinBottle)) mZ 1 ×
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + 1)).obj mZ).obj
        (TopCat.of KleinBottle) ⟶ mZ))
      ≃+ Ext.{0} kleinBottle_H1_shortComplex.X₂ mZ 1 :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, 0)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (hz2.elim _ _)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : Projective kleinBottle_H1_shortComplex.X₃ :=
    Projective.of_iso (pathConnectedHomologyZeroIso ℤ).symm inferInstance
  have h1 : Subsingleton (Ext.{0} kleinBottle_H1_shortComplex.X₃ mZ 1) :=
    Ext.subsingleton_of_projective _ mZ 0
  have h2 : Subsingleton (Ext.{0} kleinBottle_H1_shortComplex.X₃ mZ 2) :=
    Ext.subsingleton_of_projective _ mZ 1
  let res : Ext.{0} kleinBottle_H1_shortComplex.X₂ mZ 1 →+
      Ext.{0} kleinBottle_H1_shortComplex.X₁ mZ 1 :=
    { toFun := Ext.precomp (Ext.mk₀ kleinBottle_H1_shortComplex.f) mZ (zero_add 1)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hbij : Function.Bijective res :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
        obtain ⟨z, rfl⟩ := ((exact_precomp kleinBottle_H1_shortExact mZ 1) x).1 hx
        rw [h1.elim z 0, map_zero],
      fun y ↦ ((exact_precomp₁ kleinBottle_H1_shortExact mZ 1 2 rfl) y).1 (h2.elim _ 0)⟩
  exact zLinearEquivOfAddEquiv
    ((addEquivOfLinearEquiv ((TopCat.of KleinBottle).singularUniversalCoefficientEquiv mZ mZ
      1)).trans (eProd.trans ((AddEquiv.ofBijective res hbij).trans
        ((addEquivOfLinearEquiv (TauCeti.extLinearEquivOfIso ℤ kleinBottle_H1_kerIsoZMod2
          (Iso.refl mZ) 1)).trans (addEquivOfLinearEquiv extOneZMod2Equiv)))))

/-- Higher integral cohomology of the Klein bottle `K²` vanishes above degree `2`. -/
theorem isZero_kleinBottleCohomologyInt_of_gt_two {n : ℕ} (hn : 2 < n) :
    IsZero ((TopCat.of KleinBottle).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := TauCeti.subsingleton_ext_of_isZero_left
    (kleinBottle_homology_ge_two_zero (q := m) (by omega)) mZ 1
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj mZ).obj
      (TopCat.of KleinBottle) ⟶ mZ) := ⟨(kleinBottle_homology_ge_two_zero (by omega)).eq_of_src⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ((TopCat.of KleinBottle).singularUniversalCoefficientEquiv mZ mZ
    m).toEquiv.subsingleton_congr.2 inferInstance

end KleinBottleIntegral

/-! ### 3. Integral cohomology of `RP2WedgeS1` and Proposition 5.6 -/

section RP2WedgeS1IntegralAndProp56

/-- Zeroth integral cohomology of `ℝP² ∨ S¹`: `H⁰(ℝP² ∨ S¹; ℤ) ≃ₗ[ℤ] ℤ`. -/
def rp2WedgeS1CohomologyIntZeroEquiv :
    (TopCat.of RP2WedgeS1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0
      ≃ₗ[ℤ] ℤ :=
  have := pathConnectedSpace_rp2WedgeS1; (pathConnectedCohomologyZeroUnitEquiv RP2WedgeS1 ℤ).1

/-- `rp2WedgeS1CohomologyIntZeroEquiv` maps the unit class `1 ∈ H⁰(ℝP² ∨ S¹; ℤ)` to `1 : ℤ`. -/
theorem rp2WedgeS1CohomologyIntZeroEquiv_one :
    rp2WedgeS1CohomologyIntZeroEquiv ((TopCat.of RP2WedgeS1).singularCohomologyOne ℤ) = 1 :=
  have := pathConnectedSpace_rp2WedgeS1; (pathConnectedCohomologyZeroUnitEquiv RP2WedgeS1 ℤ).2

/-- First integral cohomology of `ℝP² ∨ S¹`: `H¹(ℝP² ∨ S¹; ℤ) ≃ₗ[ℤ] ℤ`. -/
def rp2WedgeS1CohomologyIntOneEquiv :
    (TopCat.of RP2WedgeS1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1
      ≃ₗ[ℤ] ℤ :=
  rp2WedgeS1SuccPiEquiv ℤ mZ 0 ≪≫ₗ boolPiEquiv false (ModuleCat.subsingleton_of_isZero
    (RealProjectiveSpace.isZero_singularCohomology_int_of_odd (N := 2) (k := 1)
      (by decide) (by decide))) (singularCohomologyTopCatSphereEquiv ℤ mZ 0)

/-- Second integral cohomology of `ℝP² ∨ S¹`: `H²(ℝP² ∨ S¹; ℤ) ≃ₗ[ℤ] ZMod 2`. -/
def rp2WedgeS1CohomologyIntTwoEquiv :
    (TopCat.of RP2WedgeS1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2
      ≃ₗ[ℤ] ZMod 2 :=
  rp2WedgeS1SuccPiEquiv ℤ mZ 1 ≪≫ₗ boolPiEquiv true (ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne ℤ mZ 1 1 (by decide)))
    (RealProjectiveSpace.singularCohomologyIntLinearEquivOfEven (N := 2) (k := 2)
      (by decide) (by decide) (by decide))

/-- Higher integral cohomology of `ℝP² ∨ S¹` vanishes above degree `2`. -/
theorem isZero_rp2WedgeS1CohomologyInt_of_gt_two {n : ℕ} (hn : 2 < n) :
    IsZero ((TopCat.of RP2WedgeS1).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := ModuleCat.subsingleton_of_isZero
    (RealProjectiveSpace.isZero_singularCohomology_int_of_lt (N := 2) (k := m + 1) (by omega))
  have hF := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_topCatSphere_of_ne ℤ mZ 1 m (by omega))
  rw [ModuleCat.isZero_iff_subsingleton]
  exact (rp2WedgeS1SuccPiEquiv ℤ mZ m).toEquiv.subsingleton_congr.2
    ⟨fun _ _ ↦ funext fun b ↦ by cases b <;> [exact hF.elim _ _; exact hT.elim _ _]⟩

/-- Integral cohomology groups of `K²` and `ℝP² ∨ S¹` are isomorphic in every degree `n`. -/
theorem kleinBottle_cohomologyInt_addEquiv_rp2WedgeS1 (n : ℕ) :
    Nonempty (CohomologyGrade ℤ (TopCat.of KleinBottle) n ≃+
      CohomologyGrade ℤ (TopCat.of RP2WedgeS1) n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨(kleinBottleCohomologyIntZeroEquiv.trans
      rp2WedgeS1CohomologyIntZeroEquiv.symm).toAddEquiv⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨(kleinBottleCohomologyIntOneEquiv.trans
      rp2WedgeS1CohomologyIntOneEquiv.symm).toAddEquiv⟩
  rcases eq_or_ne n 2 with rfl | hn2
  · exact ⟨(kleinBottleCohomologyIntTwoEquiv.trans
      rp2WedgeS1CohomologyIntTwoEquiv.symm).toAddEquiv⟩
  have hk : Subsingleton (CohomologyGrade ℤ (TopCat.of KleinBottle) n) :=
    ModuleCat.isZero_iff_subsingleton.1 (isZero_kleinBottleCohomologyInt_of_gt_two (by omega))
  have hr : Subsingleton (CohomologyGrade ℤ (TopCat.of RP2WedgeS1) n) :=
    ModuleCat.isZero_iff_subsingleton.1 (isZero_rp2WedgeS1CohomologyInt_of_gt_two (by omega))
  exact ⟨AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ ↦ hk.elim _ _, fun _ ↦ ⟨0, hr.elim _ _⟩⟩⟩

/-- Vanishing of the integral degree-`1` cup product on `ℝP² ∨ S¹`. -/
theorem rp2WedgeS1_int_cup_one_eq_zero
    (x y : (TopCat.of RP2WedgeS1).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :
    (TopCat.of RP2WedgeS1).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 1 1 2 rfl x y = 0 := by
  apply (rp2WedgeS1SuccPiEquiv ℤ mZ 1).injective; rw [map_zero]; ext b; rw [Pi.zero_apply]
  have hcup := WedgeSum.singularCohomologySuccPiEquiv_singularCup (k := ℤ) rp2WedgeS1Base
    rp2WedgeS1_base_closed rp2WedgeS1_good_nbhd.choose_spec.2.1
    rp2WedgeS1_good_nbhd.choose_spec.1 rp2WedgeS1_good_nbhd.choose_spec.2.2
    (p := 0) (q := 0) (m := 1) rfl x y b
  refine hcup.trans ?_; cases b
  · exact (ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularCohomology_topCatSphere_of_ne ℤ mZ 1 1 (by decide))).elim _ _
  · have h0 : (rp2WedgeS1SuccPiEquiv ℤ mZ 0 x) true = 0 := (ModuleCat.isZero_iff_subsingleton.1
      (RealProjectiveSpace.isZero_singularCohomology_int_of_odd (N := 2) (k := 1)
        (by decide) (by decide))).elim _ _
    rw [show (WedgeSum.singularCohomologySuccPiEquiv (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) rp2WedgeS1Base rp2WedgeS1_base_closed
        rp2WedgeS1_good_nbhd.choose_spec.2.1 rp2WedgeS1_good_nbhd.choose_spec.1
        rp2WedgeS1_good_nbhd.choose_spec.2.2 0 x) true =
        (rp2WedgeS1SuccPiEquiv ℤ mZ 0 x) true from rfl, h0, map_zero, LinearMap.zero_apply]

/-- Defining ideal `(X², X Y, 2 Y, Y²)` in `ℤ[X, Y]` for the integral cohomology ring of `K²` and
`ℝP² ∨ S¹`. -/
@[expose] def intProp56Ideal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
    2 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2}

/-- Definitional unfolding of `intProp56Ideal` into its generating ideal span. -/
theorem intProp56Ideal_def :
    intProp56Ideal = Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
      2 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2} := rfl

private lemma le_single_one_or (i : Fin 2) {f g : Fin 2 →₀ ℕ} (h : f + g = Finsupp.single i 1) :
    g = 0 ∨ g = Finsupp.single i 1 := by
  have hle : g ≤ Finsupp.single i 1 := by
    rw [← h]; exact Finsupp.le_def.2 fun j ↦ Nat.le_add_left _ _
  rcases Nat.eq_zero_or_pos (g i) with hgi | hgi
  · left; ext j; have := hle j; by_cases hj : j = i <;> simp_all
  · right; ext j; have := hle j; by_cases hj : j = i <;> simp_all; omega

private lemma intProp56Ideal_coeff_constraints {p : MvPolynomial (Fin 2) ℤ}
    (hp : p ∈ intProp56Ideal) : p.coeff 0 = 0 ∧ p.coeff (Finsupp.single 0 1) = 0 ∧
      ((p.coeff (Finsupp.single 1 1) : ℤ) : ZMod 2) = 0 := by
  have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hne02 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hne21 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by simp [MvPolynomial.X]
  refine Submodule.span_induction (p := fun q _ ↦ q.coeff 0 = 0 ∧
      q.coeff (Finsupp.single 0 1) = 0 ∧ ((q.coeff (Finsupp.single 1 1) : ℤ) : ZMod 2) = 0)
      ?_ (by simp) (fun x y _ _ ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩ ↦ by
        simp [hx0, hx1, hx2, hy0, hy1, hy2]) ?_ hp
  · rintro g (rfl | rfl | rfl | rfl)
    · simp [MvPolynomial.coeff_X_pow, hne02, hne21]
    · simp [hX01, MvPolynomial.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
    · rw [show (2 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 =
        MvPolynomial.C 2 * MvPolynomial.X 1 by simp]
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_zero,
        one_ne_zero, hne01.symm, ↓reduceIte, mul_zero, mul_one, true_and]
      decide
    · simp [MvPolynomial.coeff_X_pow, Finsupp.ext_iff, Fin.forall_fin_two]
  · rintro a x _ ⟨hx0, hx1, hx2⟩; rw [smul_eq_mul]; refine ⟨?_, ?_, ?_⟩
    · rw [MvPolynomial.coeff_mul]; exact Finset.sum_eq_zero fun pq hpq ↦ by
        rw [(add_eq_zero.1 (Finset.mem_antidiagonal.1 hpq)).2, hx0, mul_zero]
    · rw [MvPolynomial.coeff_mul]; exact Finset.sum_eq_zero fun pq hpq ↦ by
        rcases le_single_one_or 0 (Finset.mem_antidiagonal.1 hpq) with h | h
        · rw [h, hx0, mul_zero]
        · rw [h, hx1, mul_zero]
    · rw [MvPolynomial.coeff_mul, Int.cast_sum]; exact Finset.sum_eq_zero fun pq hpq ↦ by
        rcases le_single_one_or 1 (Finset.mem_antidiagonal.1 hpq) with h | h
        · rw [h, hx0, mul_zero, Int.cast_zero]
        · rw [h, Int.cast_mul, hx2, mul_zero]

private def integralCohomologyRingEquivModel (Z : TopCat.{0})
    (e₀ : Z.singularCohomology mZ ℤ mZ 0 ≃ₗ[ℤ] ℤ) (he₀ : e₀ (Z.singularCohomologyOne ℤ) = 1)
    (e₁ : Z.singularCohomology mZ ℤ mZ 1 ≃ₗ[ℤ] ℤ)
    (e₂ : Z.singularCohomology mZ ℤ mZ 2 ≃ₗ[ℤ] ZMod 2)
    (hgt : ∀ n > 2, IsZero (Z.singularCohomology mZ ℤ mZ n))
    (hcup1 : ∀ a b : Z.singularCohomology mZ ℤ mZ 1, cup11 ℤ Z a b = 0) :
    Z.SingularCohomologyRing ℤ ≃+* MvPolynomial (Fin 2) ℤ ⧸ intProp56Ideal := by
  let Q := MvPolynomial (Fin 2) ℤ ⧸ intProp56Ideal; let mk := Ideal.Quotient.mk intProp56Ideal
  let XQ : Q := mk (MvPolynomial.X 0); let YQ : Q := mk (MvPolynomial.X 1)
  have hmem {g : MvPolynomial (Fin 2) ℤ} (hg : g ∈ intProp56Ideal) : mk g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 hg
  have hX2 : XQ ^ 2 = 0 := by rw [← map_pow]; exact hmem (Ideal.subset_span (by simp))
  have hXY : XQ * YQ = 0 := by rw [← map_mul]; exact hmem (Ideal.subset_span (by simp))
  have h2Y : (2 : ℤ) • YQ = 0 := by
    rw [zsmul_eq_mul, show ((2 : ℤ) : Q) = mk 2 from rfl, ← map_mul]
    exact hmem (Ideal.subset_span (by simp))
  have hY2 : YQ ^ 2 = 0 := by rw [← map_pow]; exact hmem (Ideal.subset_span (by simp))
  let gHom : (n : ℕ) → Z.singularCohomology mZ ℤ mZ n →+ Q
    | 0 => { toFun := fun a ↦ (e₀ a : ℤ) • (1 : Q), map_zero' := by simp,
             map_add' := fun _ _ ↦ by rw [map_add, add_zsmul] }
    | 1 => { toFun := fun a ↦ (e₁ a : ℤ) • XQ, map_zero' := by simp,
             map_add' := fun _ _ ↦ by rw [map_add, add_zsmul] }
    | 2 => { toFun := fun a ↦ ((e₂ a).val : ℤ) • YQ, map_zero' := by simp,
             map_add' := fun a b ↦ by
               rw [map_add]
               rcases zmod2_eq_zero_or_one (e₂ a) with ha | ha <;>
                 rcases zmod2_eq_zero_or_one (e₂ b) with hb | hb
               · simp [ha, hb]
               · simp [ha, hb, show (1 : ZMod 2).val = 1 by decide]
               · simp [ha, hb, show (1 : ZMod 2).val = 1 by decide]
               · rw [ha, hb, show (1 + 1 : ZMod 2) = 0 by decide,
                   show (1 : ZMod 2).val = 1 by decide]
                 simp [← two_zsmul, h2Y] }
    | _ + 3 => 0
  have he0_eq (a : Z.singularCohomology mZ ℤ mZ 0) : a = e₀ a • Z.singularCohomologyOne ℤ :=
    e₀.injective (by simp [he₀])
  have hone : gHom 0 (Z.singularCohomologyOne ℤ) = 1 := by
    change (e₀ (Z.singularCohomologyOne ℤ) : ℤ) • (1 : Q) = 1; rw [he₀, one_zsmul]
  have hmul : ∀ {p q : ℕ} (a : Z.singularCohomology mZ ℤ mZ p)
      (b : Z.singularCohomology mZ ℤ mZ q),
      gHom (p + q) (GradedMonoid.GMul.mul
        (A := fun m ↦ (Z.singularCohomology mZ ℤ mZ m : Type)) a b) = gHom p a * gHom q b := by
    intro p q a b
    have hgt0 {m : ℕ} (hm : 2 < m) (x : Z.singularCohomology mZ ℤ mZ m) : x = 0 :=
      (ModuleCat.isZero_iff_subsingleton.1 (hgt m hm)).elim _ _
    by_cases hp : 2 < p
    · have h0 : GradedMonoid.GMul.mul (A := fun m ↦ (Z.singularCohomology mZ ℤ mZ m : Type))
          (0 : Z.singularCohomology mZ ℤ mZ p) b = 0 :=
        LinearMap.congr_fun (map_zero (Z.singularCup ℤ (λ_ _).inv (λ_ _).hom p q _ rfl)) b
      rw [hgt0 hp a, h0, map_zero, map_zero, zero_mul]
    by_cases hq : 2 < q
    · have h0 : GradedMonoid.GMul.mul (A := fun m ↦ (Z.singularCohomology mZ ℤ mZ m : Type))
          a (0 : Z.singularCohomology mZ ℤ mZ q) = 0 :=
        (Z.singularCup ℤ (λ_ _).inv (λ_ _).hom p q _ rfl a).map_zero
      rw [hgt0 hq b, h0, map_zero, map_zero, mul_zero]
    have hcast {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : Z.singularCohomology mZ ℤ mZ k₁) :
        gHom k₁ x = gHom k₂ (hk ▸ x) := by subst hk; rfl
    have hcup_cast {p' q' n₁ n₂ : ℕ} (h₁ : p' + q' = n₁) (h₂ : p' + q' = n₂)
        (x : Z.singularCohomology mZ ℤ mZ p') (y : Z.singularCohomology mZ ℤ mZ q') :
        h₁.symm.trans h₂ ▸ Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p' q' n₁ h₁ x y =
        Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p' q' n₂ h₂ x y := by
      subst h₁; subst h₂; rfl
    have h0L : ∀ (m : ℕ) (a0 : Z.singularCohomology mZ ℤ mZ 0)
        (b0 : Z.singularCohomology mZ ℤ mZ m),
        gHom (0 + m) (GradedMonoid.GMul.mul
          (A := fun n ↦ (Z.singularCohomology mZ ℤ mZ n : Type)) a0 b0) =
          gHom 0 a0 * gHom m b0 := fun m a0 b0 ↦ by
      rw [hcast (Nat.zero_add m)]
      change gHom m ((rfl : 0 + m = 0 + m).symm.trans (Nat.zero_add m) ▸
        Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 0 m (0 + m) rfl a0 b0) = _
      have heval (c : ℤ)
          (f : (Z.singularCohomology mZ ℤ mZ m : Type) →ₗ[ℤ]
            (Z.singularCohomology mZ ℤ mZ m : Type)) : (c • f) b0 = c • f b0 :=
        map_zsmul (LinearMap.evalAddMonoidHom b0) c f
      rw [hcup_cast rfl (Nat.zero_add m) a0 b0, he0_eq a0]
      rw [LinearMap.congr_fun (map_zsmul (Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 0 m m (Nat.zero_add m)) (e₀ a0) _) b0,
        heval, Z.singularCup_singularCohomologyOne_left ℤ (Nat.zero_add m),
        map_zsmul (gHom m), map_zsmul (gHom 0), hone]
      change (e₀ a0 : ℤ) • gHom m b0 = ((e₀ a0 : ℤ) • (1 : Q)) * gHom m b0
      rw [smul_mul_assoc, one_mul]
    have h0R : ∀ (m : ℕ) (a0 : Z.singularCohomology mZ ℤ mZ m)
        (b0 : Z.singularCohomology mZ ℤ mZ 0),
        gHom (m + 0) (GradedMonoid.GMul.mul
          (A := fun n ↦ (Z.singularCohomology mZ ℤ mZ n : Type)) a0 b0) =
          gHom m a0 * gHom 0 b0 := fun m a0 b0 ↦ by
      rw [he0_eq b0]
      change gHom m (Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom m 0 m (Nat.add_zero m) a0 _) = _
      rw [map_zsmul (Z.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom m 0 m (Nat.add_zero m) a0) (e₀ b0),
        Z.singularCup_singularCohomologyOne_right ℤ (Nat.add_zero m), eqToHom_refl,
        ModuleCat.id_apply, map_zsmul (gHom m), map_zsmul (gHom 0), hone]
      change (e₀ b0 : ℤ) • gHom m a0 = gHom m a0 * ((e₀ b0 : ℤ) • (1 : Q))
      rw [mul_smul_comm, mul_one]
    rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q <;> try omega
    · exact h0L 0 a b
    · exact h0L 1 a b
    · exact h0L 2 a b
    · exact h0R 1 a b
    · change gHom 2 (cup11 ℤ Z a b) = ((e₁ a : ℤ) • XQ) * ((e₁ b : ℤ) • XQ)
      rw [hcup1 a b, map_zero, smul_mul_smul, ← sq, hX2, smul_zero]
    · rw [hgt0 (by decide) (GradedMonoid.GMul.mul (A := fun m ↦
        (Z.singularCohomology mZ ℤ mZ m : Type)) a b), map_zero]
      dsimp [gHom]; rw [smul_mul_smul, hXY, smul_zero]
    · exact h0R 2 a b
    · rw [hgt0 (by decide) (GradedMonoid.GMul.mul (A := fun m ↦
        (Z.singularCohomology mZ ℤ mZ m : Type)) a b), map_zero]
      dsimp [gHom]; rw [smul_mul_smul, mul_comm YQ XQ, hXY, smul_zero]
    · rw [hgt0 (by decide) (GradedMonoid.GMul.mul (A := fun m ↦
        (Z.singularCohomology mZ ℤ mZ m : Type)) a b), map_zero]
      dsimp [gHom]; rw [smul_mul_smul, ← sq, hY2, smul_zero]
  let φ : Z.SingularCohomologyRing ℤ →+* Q := DirectSum.toSemiring gHom hone hmul
  have hmkc (k : ℤ) : mk (MvPolynomial.C k) = (k : Q) := by
    rw [eq_intCast MvPolynomial.C k, map_intCast]
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C r =>
        refine ⟨r • 1, ?_⟩
        rw [map_zsmul, map_one, zsmul_eq_mul, mul_one, hmkc]
    | add _ _ ih₁ ih₂ =>
        obtain ⟨a₁, ha₁⟩ := ih₁; obtain ⟨a₂, ha₂⟩ := ih₂
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩
    | mul_X p i ih =>
        obtain ⟨a, ha⟩ := ih; fin_cases i
        · refine ⟨a * DirectSum.of _ 1 (e₁.symm 1), ?_⟩
          rw [map_mul, ha, DirectSum.toSemiring_of]
          change mk p * ((e₁ (e₁.symm 1) : ℤ) • XQ) = mk (p * MvPolynomial.X 0)
          rw [e₁.apply_symm_apply, one_zsmul, map_mul]
        · refine ⟨a * DirectSum.of _ 2 (e₂.symm 1), ?_⟩
          rw [map_mul, ha, DirectSum.toSemiring_of]
          change mk p * (((e₂ (e₂.symm 1)).val : ℤ) • YQ) = mk (p * MvPolynomial.X 1)
          rw [e₂.apply_symm_apply, show (1 : ZMod 2).val = 1 by decide, Nat.cast_one,
            one_zsmul, map_mul]
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun z hz ↦ by
    have hz_sum : z = DirectSum.of _ 0 (z 0) + DirectSum.of _ 1 (z 1) +
        DirectSum.of _ 2 (z 2) := by
      ext k; rcases k with _ | _ | _ | k
      · simp [DirectSum.of_apply]
      · simp [DirectSum.of_apply]
      · simp [DirectSum.of_apply]
      · simp only [DirectSum.add_apply, DirectSum.of_apply,
          dite_eq_right (by omega : ¬ (0 : ℕ) = k + 3),
          dite_eq_right (by omega : ¬ (1 : ℕ) = k + 3),
          dite_eq_right (by omega : ¬ (2 : ℕ) = k + 3), add_zero]
        exact (ModuleCat.isZero_iff_subsingleton.1 (hgt (k + 3) (by omega))).elim _ _
    let p : MvPolynomial (Fin 2) ℤ := MvPolynomial.C (e₀ (z 0)) +
      MvPolynomial.C (e₁ (z 1)) * MvPolynomial.X 0 +
      MvPolynomial.C ((e₂ (z 2)).val : ℤ) * MvPolynomial.X 1
    have hmkp : mk p = φ z := by
      conv_rhs => rw [hz_sum]
      simp only [φ, map_add, DirectSum.toSemiring_of]
      change mk (MvPolynomial.C (e₀ (z 0)) + MvPolynomial.C (e₁ (z 1)) * MvPolynomial.X 0 +
          MvPolynomial.C ((e₂ (z 2)).val : ℤ) * MvPolynomial.X 1) =
        (e₀ (z 0) : ℤ) • (1 : Q) + (e₁ (z 1) : ℤ) • XQ + ((e₂ (z 2)).val : ℤ) • YQ
      rw [map_add, map_add, map_mul, map_mul, hmkc, hmkc, hmkc, zsmul_eq_mul, zsmul_eq_mul,
        zsmul_eq_mul, mul_one]
    obtain ⟨hc0, hc1, hc2⟩ := intProp56Ideal_coeff_constraints
      (Ideal.Quotient.eq_zero_iff_mem.1 (hmkp.trans hz))
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne00' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_ne_zero.2 one_ne_zero).symm
    have hne01' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
      (Finsupp.single_ne_zero.2 one_ne_zero).symm
    simp only [p, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C, MvPolynomial.coeff_X, Finsupp.single_eq_zero, one_ne_zero, hne,
      hne.symm, hne00', hne01', ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1 hc2
    have h2' : e₂ (z 2) = 0 := by simpa using hc2
    rw [hz_sum, e₀.map_eq_zero_iff.1 hc0, e₁.map_eq_zero_iff.1 hc1, e₂.map_eq_zero_iff.1 h2',
      map_zero, map_zero, map_zero, add_zero, add_zero]
  exact RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Ring isomorphism `H^*(K²; ℤ) ≃+* ℤ[X, Y] / (X², X Y, 2 Y, Y²)`. -/
def kleinBottleIntCohomologyRingEquiv :
    (TopCat.of KleinBottle).SingularCohomologyRing ℤ ≃+*
      MvPolynomial (Fin 2) ℤ ⧸ intProp56Ideal :=
  have := pathConnectedSpace_kleinBottle
  integralCohomologyRingEquivModel (TopCat.of KleinBottle)
    kleinBottleCohomologyIntZeroEquiv kleinBottleCohomologyIntZeroEquiv_one
    kleinBottleCohomologyIntOneEquiv kleinBottleCohomologyIntTwoEquiv
    (fun _ hn ↦ isZero_kleinBottleCohomologyInt_of_gt_two hn) kleinBottle_int_cup_one_eq_zero

/-- Ring isomorphism `H^*(ℝP² ∨ S¹; ℤ) ≃+* ℤ[X, Y] / (X², X Y, 2 Y, Y²)`. -/
def rp2WedgeS1IntCohomologyRingEquiv :
    (TopCat.of RP2WedgeS1).SingularCohomologyRing ℤ ≃+*
      MvPolynomial (Fin 2) ℤ ⧸ intProp56Ideal :=
  have := pathConnectedSpace_rp2WedgeS1
  integralCohomologyRingEquivModel (TopCat.of RP2WedgeS1)
    rp2WedgeS1CohomologyIntZeroEquiv rp2WedgeS1CohomologyIntZeroEquiv_one
    rp2WedgeS1CohomologyIntOneEquiv rp2WedgeS1CohomologyIntTwoEquiv
    (fun _ hn ↦ isZero_rp2WedgeS1CohomologyInt_of_gt_two hn) rp2WedgeS1_int_cup_one_eq_zero

/-- Integral cohomology rings of `K²` and `ℝP² ∨ S¹` are isomorphic. -/
def kleinBottleIntCohomologyRingEquivRP2WedgeS1 :
    (TopCat.of KleinBottle).SingularCohomologyRing ℤ ≃+*
      (TopCat.of RP2WedgeS1).SingularCohomologyRing ℤ :=
  kleinBottleIntCohomologyRingEquiv.trans rp2WedgeS1IntCohomologyRingEquiv.symm

end RP2WedgeS1IntegralAndProp56

end

end Papers.arxiv_2212_04182
