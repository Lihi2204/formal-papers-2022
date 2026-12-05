module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Polarization Identities: Core Definitions and Foundational API

This module formalizes the foundational objects, topological and Haar-integration machinery, and
algebraic notions of Section 1 of Chase Bender and Debraj Chakrabarti, *Polarization identities*
(`arXiv:2204.12014`):

1. **Topological and unitary structure of finite-dimensional real `$*$-algebras`**:
   every finite-dimensional associative unital `ℝ`-algebra `A` carrying `[StarRing A]` and
   `[StarModule ℝ A]` endowed with its canonical linear topology (`[IsModuleTopology ℝ A]`) is a
   Hausdorff locally compact topological `⋆`-ring whose unitary group `unitary A` coincides with
   `{u : A | u * star u = 1}` (`mem_unitary_iff_mul_star_eq_one`,
   `mem_unitary_iff_star_mul_eq_one`, `t2Space_of_isModuleTopology`,
   `locallyCompactSpace_of_isModuleTopology`, `isTopologicalRing_of_isModuleTopology`).
2. **Coordinate-free vector-valued normalized Haar integral (`haarIntegral`)**:
   the normalized probability Haar integral on any compact topological group `G` valued in a
   finite-dimensional `ℝ`-vector space `V`, characterized uniquely by dual functionals
   (`haarIntegral_apply_dual`, `eq_haarIntegral_iff`), commuting with all `ℝ`-linear maps on
   continuous integrands (`map_haarIntegral`), taking values in the real linear span of the
   integrand's range (`haarIntegral_mem_span`), invariant under left/right translation, inversion,
   and conjugation, and reducing to the uniform average on finite Hausdorff groups.
3. **Polarizable algebras and polarizing subgroups (`GeneratesStarAlgebra`, `IsPolarizable`,
   `IsPolarizing`)**:
   equivalence of `$*$-subalgebra`, `ℝ`-subalgebra, and `ℝ`-linear span generation by unitary
   subgroups; definitions of polarizable `$*$-algebras` and polarizing compact unitary subgroups;
   the fact that `⊤ : Subgroup (unitary A)` is polarizing whenever `A` is polarizable; and
   transport across `$*$-isomorphisms` (`A ≃⋆ₐ[ℝ] B`).
4. **Power moments, algebra second moments, polarization constants, Hermitian forms, quadrances,
   and standard real division `$*$-algebras`** (`unitMoment`, `unitaryMoment`,
   `algebraSecondMoment`, `polarizationConst`, `IsHermitianForm`, `IsQuadrance`,
   `ClassicalParallelogram`, `RealDivAlgTag`).

## Main declarations

* `Papers.arxiv_2204_12014.mem_unitary_iff_mul_star_eq_one`,
  `Papers.arxiv_2204_12014.starAlgEquivHomeomorph`,
  `Papers.arxiv_2204_12014.unitaryContinuousMulEquiv`
* `Papers.arxiv_2204_12014.haarIntegral`, `Papers.arxiv_2204_12014.haarIntegral_apply_dual`,
  `Papers.arxiv_2204_12014.eq_haarIntegral_iff`, `Papers.arxiv_2204_12014.map_haarIntegral`,
  `Papers.arxiv_2204_12014.haarIntegral_mem_span`
* `Papers.arxiv_2204_12014.GeneratesStarAlgebra`, `Papers.arxiv_2204_12014.IsPolarizable`,
  `Papers.arxiv_2204_12014.IsPolarizing`, `Papers.arxiv_2204_12014.isPolarizing_top`
* `Papers.arxiv_2204_12014.unitMoment`, `Papers.arxiv_2204_12014.unitaryMoment`,
  `Papers.arxiv_2204_12014.algebraSecondMoment`, `Papers.arxiv_2204_12014.polarizationConst`
* `Papers.arxiv_2204_12014.IsHermitianForm`, `Papers.arxiv_2204_12014.IsQuadrance`,
  `Papers.arxiv_2204_12014.ClassicalParallelogram`, `Papers.arxiv_2204_12014.RealDivAlgTag`

## Source correspondence

* `polarization.tex` (`arXiv:2204.12014`):
  - Equations `\label{eq-vectint}` and `\label{eq-intdefn}` (lines 250–259),
    `\label{eq-linearity}` (lines 781–786), `\label{eq-span}` (lines 788–796):
    `haarIntegral`, `haarIntegral_apply_dual`, `eq_haarIntegral_iff`, `map_haarIntegral`,
    `haarIntegral_mem_span`.
  - Equation `\label{eq-unitary}` (lines 263–277): `mem_unitary_iff_mul_star_eq_one`,
    `GeneratesStarAlgebra`, `generatesStarAlgebra_iff_adjoin_eq_top`,
    `generatesStarAlgebra_iff_span_eq_top`.
  - Definition `\label{defn-pol-algebra}` (lines 278–280): `IsPolarizable`.
  - Definition `\label{defn-pol-group}`, and `\label{eq-gammapol}`
    (lines 284–297): `IsPolarizing`, `isPolarizing_top`.
  - Subsection 1.3 (lines 307–312) and Subsection 1.4 `\label{eq-induced}`,
    `\label{eq-conjugation}` (lines 332–357): `IsHermitianForm`, `star_matrix_eq_transpose_map`,
    `RealDivAlgTag`.
  - Subsection 1.6, Definition `\label{defn-quadrance}`, and
    `\label{eq-classpar}` (lines 397–429): `IsQuadrance`, `ClassicalParallelogram`.
  - Equation `\label{eq-momentdef}` (lines 893–898), `\label{eq-mu2inv}` (lines 953–955), and
    `\label{eq-kappa3}` (lines 1118–1121): `unitMoment`, `unitaryMoment`, `algebraSecondMoment`,
    `polarizationConst`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Topology
open scoped Matrix Quaternion

namespace Papers.arxiv_2204_12014

/-! ### 1. Topological and unitary structure of finite-dimensional real `$*$-algebras` -/

section StarAlgebraTopology

private lemma isTopologicalAddGroup_moduleTopology (E : Type*) [AddCommGroup E] [Module ℝ E] :
    @IsTopologicalAddGroup E (moduleTopology ℝ E) _ :=
  let _ : TopologicalSpace E := moduleTopology ℝ E
  @IsModuleTopology.isTopologicalAddGroup ℝ _ _ E _ _ (moduleTopology ℝ E) ⟨rfl⟩

private lemma continuousSMul_moduleTopology (E : Type*) [AddCommGroup E] [Module ℝ E] :
    @ContinuousSMul ℝ E _ _ (moduleTopology ℝ E) :=
  let _ : TopologicalSpace E := moduleTopology ℝ E
  @IsModuleTopology.toContinuousSMul ℝ _ E _ _ (moduleTopology ℝ E) ⟨rfl⟩

/-- Every finite-dimensional Hausdorff real topological vector space carries the canonical
`ℝ`-module topology. -/
theorem isModuleTopology_of_t2 (E : Type*) [AddCommGroup E] [Module ℝ E]
    [τE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] :
    IsModuleTopology ℝ E := by
  have hid : @Continuous E E τE (moduleTopology ℝ E) id :=
    @LinearMap.continuous_of_finiteDimensional ℝ _ E _ _ τE _ _ E _ _ (moduleTopology ℝ E)
      (isTopologicalAddGroup_moduleTopology E) (continuousSMul_moduleTopology E)
      _ ‹T2Space E› _ (LinearMap.id : E →ₗ[ℝ] E)
  exact @IsModuleTopology.of_continuous_id ℝ _ E _ _ τE _ _ hid

/-- Scoped `IsModuleTopology ℝ ℂ` instance inside `Papers.arxiv_2204_12014`. -/
scoped instance instIsModuleTopologyRealComplex : IsModuleTopology ℝ ℂ :=
  isModuleTopology_of_t2 ℂ

/-- Scoped `IsModuleTopology ℝ ℍ[ℝ]` instance inside `Papers.arxiv_2204_12014`. -/
scoped instance instIsModuleTopologyRealQuaternion : IsModuleTopology ℝ ℍ[ℝ] :=
  isModuleTopology_of_t2 ℍ[ℝ]

/-- Scoped `StarModule ℝ ℝ` instance inside `Papers.arxiv_2204_12014`. -/
scoped instance instStarModuleRealSelf : StarModule ℝ ℝ :=
  ⟨fun r x ↦ by simp⟩

/-- Scoped `StarModule ℝ ℍ[ℝ]` instance inside `Papers.arxiv_2204_12014`. -/
scoped instance instStarModuleRealQuaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r x ↦ by rw [QuaternionAlgebra.star_smul, star_trivial (r := r)]⟩

/-- In a finite-dimensional algebra over a field, a one-sided multiplicative inverse is
automatically two-sided (`a * b = 1 ↔ b * a = 1`). -/
theorem mul_eq_one_comm_of_finiteDimensional {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {a b : A} : a * b = 1 ↔ b * a = 1 := by
  suffices ∀ x y : A, x * y = 1 → y * x = 1 from ⟨this a b, this b a⟩
  intro x y hxy
  have hinj : Function.Injective (LinearMap.mulLeft K y) := by
    intro u v huv
    calc u = 1 * u := (one_mul u).symm
      _ = (x * y) * u := by rw [hxy]
      _ = x * (y * u) := mul_assoc x y u
      _ = x * (y * v) := by rw [show y * u = y * v from huv]
      _ = (x * y) * v := (mul_assoc x y v).symm
      _ = 1 * v := by rw [hxy]
      _ = v := one_mul v
  obtain ⟨z, hyz⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  change y * z = 1 at hyz
  have hxz : x = z := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (y * z) := by rw [hyz]
      _ = (x * y) * z := (mul_assoc x y z).symm
      _ = 1 * z := by rw [hxy]
      _ = z := one_mul z
  rwa [hxz]

/-- In a finite-dimensional real `$*$-algebra`, an element `u : A` lies in `unitary A` if and only
if `u * star u = 1` (matching `\Gamma(\mathfrak{A}, *) = \{u \in \mathfrak{A} : u u^* = 1\}`). -/
theorem mem_unitary_iff_mul_star_eq_one {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {u : A} : u ∈ unitary A ↔ u * star u = 1 := by
  rw [Unitary.mem_iff]
  exact ⟨And.right, fun h ↦ ⟨(mul_eq_one_comm_of_finiteDimensional (K := ℝ)).mp h, h⟩⟩

/-- Symmetric criterion `u ∈ unitary A ↔ star u * u = 1` in a finite-dimensional real
`$*$-algebra`. -/
theorem mem_unitary_iff_star_mul_eq_one {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {u : A} : u ∈ unitary A ↔ star u * u = 1 := by
  rw [mem_unitary_iff_mul_star_eq_one, mul_eq_one_comm_of_finiteDimensional (K := ℝ)]

/-- Every finite-dimensional `ℝ`-module carrying `IsModuleTopology ℝ` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isModuleTopology (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] : T2Space V :=
  TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ V)

/-- Every finite-dimensional `ℝ`-module carrying `IsModuleTopology ℝ` is second-countable. -/
theorem secondCountableTopology_of_isModuleTopology (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] :
    SecondCountableTopology V :=
  (TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis ℝ V)).secondCountableTopology

/-- Every finite-dimensional `ℝ`-module carrying `IsModuleTopology ℝ` is locally compact. -/
theorem locallyCompactSpace_of_isModuleTopology (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V] :
    LocallyCompactSpace V :=
  TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis ℝ V)

/-- Every finite-dimensional `ℝ`-algebra carrying `IsModuleTopology ℝ` is a topological ring. -/
theorem isTopologicalRing_of_isModuleTopology (A : Type*) [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    IsTopologicalRing A :=
  IsModuleTopology.isTopologicalRing ℝ A

/-- In a finite-dimensional real `$*$-algebra` carrying `IsModuleTopology ℝ`, `star` is
continuous. -/
theorem continuousStar_of_isModuleTopology (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    ContinuousStar A := by
  have _ : ContinuousAdd A := IsModuleTopology.toContinuousAdd ℝ A
  let starLM : A →ₗ[ℝ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r a ↦ by rw [star_smul, star_trivial]; rfl }
  exact ⟨IsModuleTopology.continuous_of_linearMap starLM⟩

/-- In a finite-dimensional real `$*$-algebra` carrying `IsModuleTopology ℝ`, `unitary A` is a
topological group in the subspace topology. -/
theorem isTopologicalGroup_unitary (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    IsTopologicalGroup (unitary A) := by
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
  infer_instance

/-- The unitary group `unitary A` is a closed subset of `A`. -/
theorem isClosed_unitary (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    IsClosed (unitary A : Set A) := by
  have _ : T2Space A := t2Space_of_isModuleTopology A
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
  have heq : (unitary A : Set A) = (fun u : A ↦ u * star u) ⁻¹' {(1 : A)} := by
    ext u
    simp [mem_unitary_iff_mul_star_eq_one]
  rw [heq]
  exact isClosed_singleton.preimage (continuous_id.mul continuous_star)

/-- Every `$*$-isomorphism` `A ≃⋆ₐ[ℝ] B` between real `$*$-algebras` carrying `IsModuleTopology ℝ`
is a homeomorphism. -/
noncomputable def starAlgEquivHomeomorph {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) : A ≃ₜ B :=
  e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquivOfIsModuleTopology.toHomeomorph

@[simp]
theorem starAlgEquivHomeomorph_apply {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) (a : A) :
    starAlgEquivHomeomorph e a = e a := by
  change (e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquivOfIsModuleTopology : A → B) a = e a
  simp

@[simp]
theorem starAlgEquivHomeomorph_symm {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) :
    (starAlgEquivHomeomorph e).symm = starAlgEquivHomeomorph e.symm := by
  ext b
  change (e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquivOfIsModuleTopology.symm : B → A) b =
    starAlgEquivHomeomorph e.symm b
  rw [starAlgEquivHomeomorph_apply]
  simp

/-- A `$*$-isomorphism` `e : A ≃⋆ₐ[ℝ] B` restricts to a topological group isomorphism
`unitary A ≃ₜ* unitary B`. -/
noncomputable def unitaryContinuousMulEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) :
    unitary A ≃ₜ* unitary B where
  toFun u := ⟨e u.1, by
    rcases Unitary.mem_iff.mp u.2 with ⟨h1, h2⟩
    exact Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, h1, map_one],
      by rw [← map_star, ← map_mul, h2, map_one]⟩⟩
  invFun v := ⟨e.symm v.1, by
    rcases Unitary.mem_iff.mp v.2 with ⟨h1, h2⟩
    exact Unitary.mem_iff.mpr ⟨by rw [← map_star, ← map_mul, h1, map_one],
      by rw [← map_star, ← map_mul, h2, map_one]⟩⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_mul' u₁ u₂ := Subtype.ext (map_mul e u₁.1 u₂.1)
  continuous_toFun := by
    have hc : Continuous fun u : unitary A ↦ e u.1 := by
      simpa only [Function.comp_def, starAlgEquivHomeomorph_apply] using
        (starAlgEquivHomeomorph e).continuous.comp continuous_subtype_val
    exact hc.subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun v : unitary B ↦ e.symm v.1 := by
      simpa only [Function.comp_def, starAlgEquivHomeomorph_apply] using
        (starAlgEquivHomeomorph e.symm).continuous.comp continuous_subtype_val
    exact hc.subtype_mk _

@[simp]
theorem coe_unitaryContinuousMulEquiv_apply {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) (u : unitary A) :
    ((unitaryContinuousMulEquiv e u : unitary B) : B) = e (u : A) := (rfl)

@[simp]
theorem unitaryContinuousMulEquiv_symm {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) :
    (unitaryContinuousMulEquiv e).symm = unitaryContinuousMulEquiv e.symm := by
  ext v
  rfl

/-- The induced conjugate-transpose `star` on `Matrix (Fin n) (Fin n) A` equals `(M.map star)ᵀ`
(Equation `\ref{eq-induced}`). -/
theorem star_matrix_eq_transpose_map {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) : star M = (M.map star)ᵀ :=
  (rfl)

end StarAlgebraTopology

/-! ### 2. Coordinate-free vector-valued Haar integration (`haarIntegral`) -/

section HaarIntegral

/-- Vector-valued normalized Haar integral `\int_G f(g)\,dg` of `f : G → V` on a compact
topological group `G` taking values in a finite-dimensional real vector space `V`
(Equations `\ref{eq-vectint}` and `\ref{eq-intdefn}`). -/
noncomputable def haarIntegral (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : G → V) : V :=
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let b := Module.finBasis ℝ V
  b.equivFun.symm fun i ↦ ∫ g : G, b.equivFun (f g) i ∂TauCeti.haarProb G

/-- Coincidence with the Bochner integral on `ℝ` (`haarIntegral G f = ∫ g, f g ∂haarProb G`). -/
theorem haarIntegral_real_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f : G → ℝ) :
    haarIntegral G f = ∫ g : G, f g ∂TauCeti.haarProb G := by
  have hm : ‹MeasurableSpace G› = borel G := BorelSpace.measurable_eq
  subst hm
  unfold haarIntegral
  let b := Module.finBasis ℝ ℝ
  have hb : ∀ x : ℝ, x = ∑ i, b.equivFun x i • b i := fun x ↦ (b.sum_equivFun x).symm
  rw [b.equivFun_symm_apply]
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  calc ∑ i, (∫ g : G, b.equivFun (f g) i ∂TauCeti.haarProb G) • b i
      = ∑ i, ∫ g : G, b.equivFun (f g) i • b i ∂TauCeti.haarProb G := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [smul_eq_mul]
          exact (integral_mul_const (b i) fun g ↦ b.equivFun (f g) i).symm
    _ = ∫ g : G, f g ∂TauCeti.haarProb G := by
          have hfin : Subsingleton (Fin (Module.finrank ℝ ℝ)) := by
            rw [Module.finrank_self]; infer_instance
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (Module.finrank ℝ ℝ),
              (Finset.univ : Finset (Fin (Module.finrank ℝ ℝ))) = {i₀} := by
            have hcard : Fintype.card (Fin (Module.finrank ℝ ℝ)) = 1 := by simp
            obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.one_pos)
            exact ⟨i₀, Finset.eq_singleton_iff_unique_mem.mpr
              ⟨Finset.mem_univ _, fun j _ ↦ Subsingleton.elim j i₀⟩⟩
          rw [hi₀, Finset.sum_singleton]
          congr 1 with g
          have h1 := hb (f g)
          rw [hi₀, Finset.sum_singleton] at h1
          exact h1.symm

/-- Every continuous map `G → V` from a compact group into a finite-dimensional real vector space
has integrable linear-functional compositions with respect to `TauCeti.haarProb G`. -/
private lemma integrable_dual_of_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsModuleTopology ℝ V] {f : G → V} (hf : Continuous f) (φ : V →ₗ[ℝ] ℝ) :
    Integrable (fun g : G ↦ φ (f g)) (TauCeti.haarProb G) := by
  have _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  exact (hφ.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Defining linear-functional property (`\ref{eq-intdefn}`)**: for a continuous function
`f : G → V` into a finite-dimensional real vector space carrying `IsModuleTopology ℝ`, every
linear functional `φ : V →ₗ[ℝ] ℝ` commutes with `haarIntegral`. -/
theorem haarIntegral_apply_dual {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {f : G → V} (hf : Continuous f) (φ : V →ₗ[ℝ] ℝ) :
    φ (haarIntegral G f) = haarIntegral G (fun g ↦ φ (f g)) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  rw [haarIntegral_real_eq G (fun g ↦ φ (f g))]
  unfold haarIntegral
  let b := Module.finBasis ℝ V
  rw [b.equivFun_symm_apply, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  have hint : ∀ i, Integrable (fun g : G ↦ b.equivFun (f g) i * φ (b i)) (TauCeti.haarProb G) := by
    intro i
    have hi := integrable_dual_of_continuous hf (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap)
    exact hi.mul_const (φ (b i))
  calc ∑ i, (∫ g : G, b.equivFun (f g) i ∂TauCeti.haarProb G) * φ (b i)
      = ∑ i, ∫ g : G, b.equivFun (f g) i * φ (b i) ∂TauCeti.haarProb G :=
          Finset.sum_congr rfl fun i _ ↦ (integral_mul_const (φ (b i)) _).symm
    _ = ∫ g : G, ∑ i, b.equivFun (f g) i * φ (b i) ∂TauCeti.haarProb G :=
          (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
    _ = ∫ g : G, φ (f g) ∂TauCeti.haarProb G := by
          congr 1 with g
          conv_rhs => rw [← b.sum_equivFun (f g), map_sum]
          simp [map_smul, smul_eq_mul]

/-- **Coordinate-free uniqueness characterization (`\ref{eq-intdefn}`)**: `v = haarIntegral G f`
if and only if `φ v = haarIntegral G (φ ∘ f)` for all `φ : V →ₗ[ℝ] ℝ`. -/
theorem eq_haarIntegral_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {f : G → V} (hf : Continuous f) {v : V} :
    v = haarIntegral G f ↔ ∀ φ : V →ₗ[ℝ] ℝ, φ v = haarIntegral G (fun g ↦ φ (f g)) := by
  refine ⟨fun hv φ ↦ hv ▸ haarIntegral_apply_dual hf φ, fun h ↦ ?_⟩
  let b := Module.finBasis ℝ V
  apply b.equivFun.injective
  ext i
  let φ : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  have h1 := h φ
  have h2 := haarIntegral_apply_dual hf φ
  exact h1.trans h2.symm

/-- **Linearity with respect to target spaces (`\ref{eq-linearity}`)**: for any `ℝ`-linear map
`T : V →ₗ[ℝ] W` between finite-dimensional real vector spaces and continuous `f : G → V`,
`T (haarIntegral G f) = haarIntegral G (T ∘ f)`. -/
theorem map_haarIntegral {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (T : V →ₗ[ℝ] W) {f : G → V} (hf : Continuous f) :
    T (haarIntegral G f) = haarIntegral G (fun g ↦ T (f g)) := by
  let _ : TopologicalSpace W := moduleTopology ℝ W
  have _ : IsModuleTopology ℝ W := ⟨rfl⟩
  have _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have _ : ContinuousAdd W := ModuleTopology.continuousAdd ℝ W
  have hT : Continuous T := IsModuleTopology.continuous_of_linearMap T
  have hc : Continuous fun g : G ↦ T (f g) := hT.comp hf
  rw [eq_haarIntegral_iff hc]
  intro ψ
  exact haarIntegral_apply_dual hf (ψ.comp T)

/-- **Span membership (`\ref{eq-span}`)**: for a continuous map `f : G → V`, `haarIntegral G f`
belongs to `Submodule.span ℝ (Set.range f)`. -/
theorem haarIntegral_mem_span {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {f : G → V} (hf : Continuous f) :
    haarIntegral G f ∈ Submodule.span ℝ (Set.range f) := by
  set S := Submodule.span ℝ (Set.range f)
  rw [← Submodule.Quotient.mk_eq_zero]
  change S.mkQ (haarIntegral G f) = 0
  rw [map_haarIntegral S.mkQ hf]
  have hzero : (fun g : G ↦ S.mkQ (f g)) = fun _ ↦ (0 : V ⧸ S) := by
    ext g
    exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨g, rfl⟩)
  rw [hzero]
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  simp

/-- Probability normalization: the Haar integral of a constant vector `c : V` is `c`. -/
@[simp]
theorem haarIntegral_const (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (c : V) :
    haarIntegral G (fun _ : G ↦ c) = c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  simp

theorem haarIntegral_zero (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    haarIntegral G (fun _ : G ↦ (0 : V)) = 0 :=
  haarIntegral_const G 0

/-- Scalar multiplication commutes with `haarIntegral`. -/
theorem haarIntegral_smul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : ℝ) (f : G → V) :
    haarIntegral G (fun g ↦ r • f g) = r • haarIntegral G f := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have _ : IsModuleTopology ℝ V := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  rw [← map_smul]
  refine congrArg (Module.finBasis ℝ V).equivFun.symm ?_
  funext i
  simp [map_smul, smul_eq_mul, integral_const_mul]

/-- Negation commutes with `haarIntegral`. -/
theorem haarIntegral_neg (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : G → V) :
    haarIntegral G (fun g ↦ -f g) = -haarIntegral G f := by
  simpa using haarIntegral_smul G (-1 : ℝ) f

/-- Addition commutes with `haarIntegral` for continuous integrands. -/
theorem haarIntegral_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {f₁ f₂ : G → V}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    haarIntegral G (fun g ↦ f₁ g + f₂ g) = haarIntegral G f₁ + haarIntegral G f₂ := by
  have _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  symm
  rw [eq_haarIntegral_iff (f := fun g ↦ f₁ g + f₂ g) (hf₁.add hf₂)]
  intro φ
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  rw [map_add, haarIntegral_apply_dual hf₁ φ, haarIntegral_apply_dual hf₂ φ,
    haarIntegral_real_eq, haarIntegral_real_eq, haarIntegral_real_eq]
  simp_rw [map_add]
  exact (integral_add (integrable_dual_of_continuous hf₁ φ)
    (integrable_dual_of_continuous hf₂ φ)).symm

/-- Subtraction commutes with `haarIntegral` for continuous integrands. -/
theorem haarIntegral_sub {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {f₁ f₂ : G → V}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    haarIntegral G (fun g ↦ f₁ g - f₂ g) = haarIntegral G f₁ - haarIntegral G f₂ := by
  have _ : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup ℝ V
  have hneg : Continuous fun g : G ↦ -f₂ g := hf₂.neg
  calc haarIntegral G (fun g ↦ f₁ g - f₂ g)
      = haarIntegral G (fun g ↦ f₁ g + -f₂ g) := by
          refine congrArg (haarIntegral G) (funext fun g ↦ sub_eq_add_neg _ _)
    _ = haarIntegral G f₁ + haarIntegral G (fun g ↦ -f₂ g) := haarIntegral_add hf₁ hneg
    _ = haarIntegral G f₁ - haarIntegral G f₂ := by
          rw [haarIntegral_neg, sub_eq_add_neg]

/-- Finite sums commute with `haarIntegral` for continuous integrands. -/
theorem haarIntegral_finset_sum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsModuleTopology ℝ V] {ι : Type*} (s : Finset ι) (f : ι → G → V)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    haarIntegral G (fun g ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, haarIntegral G (f i) := by
  classical
  have _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [haarIntegral_add (hf a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Left-translation invariance of `haarIntegral`. -/
theorem haarIntegral_mul_left (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h : G) (f : G → V) :
    haarIntegral G (fun g ↦ f (h * g)) = haarIntegral G f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  refine congrArg (Module.finBasis ℝ V).equivFun.symm ?_
  funext i
  exact integral_mul_left_eq_self (fun g ↦ (Module.finBasis ℝ V).equivFun (f g) i) h

/-- Right-translation invariance of `haarIntegral`. -/
theorem haarIntegral_mul_right (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h : G) (f : G → V) :
    haarIntegral G (fun g ↦ f (g * h)) = haarIntegral G f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  refine congrArg (Module.finBasis ℝ V).equivFun.symm ?_
  funext i
  exact integral_mul_right_eq_self (fun g ↦ (Module.finBasis ℝ V).equivFun (f g) i) h

/-- Inversion invariance of `haarIntegral`. -/
theorem haarIntegral_inv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : G → V) :
    haarIntegral G (fun g ↦ f g⁻¹) = haarIntegral G f := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  unfold haarIntegral
  refine congrArg (Module.finBasis ℝ V).equivFun.symm ?_
  funext i
  exact integral_inv_eq_self (fun g ↦ (Module.finBasis ℝ V).equivFun (f g) i) (TauCeti.haarProb G)

/-- Conjugation invariance of `haarIntegral`. -/
theorem haarIntegral_conj (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h : G) (f : G → V) :
    haarIntegral G (fun g ↦ f (h * g * h⁻¹)) = haarIntegral G f := by
  calc haarIntegral G (fun g ↦ f (h * g * h⁻¹))
      = haarIntegral G (fun g ↦ f (h * (g * h⁻¹))) := by
          congr 1; funext g; rw [mul_assoc]
    _ = haarIntegral G (fun g ↦ f (h * g)) :=
          haarIntegral_mul_right G h⁻¹ (fun x ↦ f (h * x))
    _ = haarIntegral G f := haarIntegral_mul_left G h f

/-- Left multiplication in a real algebra commutes with `haarIntegral` on continuous integrands. -/
theorem mul_haarIntegral {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (a : A) {f : G → A} (hf : Continuous f) :
    a * haarIntegral G f = haarIntegral G (fun g ↦ a * f g) :=
  map_haarIntegral (LinearMap.mulLeft ℝ a) hf

/-- Right multiplication in a real algebra commutes with `haarIntegral` on continuous integrands. -/
theorem haarIntegral_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {f : G → A} (hf : Continuous f) (a : A) :
    haarIntegral G f * a = haarIntegral G (fun g ↦ f g * a) :=
  map_haarIntegral (LinearMap.mulRight ℝ a) hf

/-- Involution `star` in a real `$*$-algebra` commutes with `haarIntegral` on continuous
integrands. -/
theorem star_haarIntegral {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] {f : G → A}
    (hf : Continuous f) :
    star (haarIntegral G f) = haarIntegral G (fun g ↦ star (f g)) :=
  map_haarIntegral
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by rw [star_smul, star_trivial]; rfl } hf

/-- Transport of `haarIntegral` along a topological group isomorphism `e : G₁ ≃ₜ* G₂`. -/
theorem haarIntegral_continuousMulEquiv {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [CompactSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] [CompactSpace G₂] (e : G₁ ≃ₜ* G₂) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : G₂ → V) :
    haarIntegral G₁ (fun g ↦ f (e g)) = haarIntegral G₂ f := by
  let _ : MeasurableSpace G₁ := borel G₁
  have _ : BorelSpace G₁ := ⟨rfl⟩
  let _ : MeasurableSpace G₂ := borel G₂
  have _ : BorelSpace G₂ := ⟨rfl⟩
  have hmeas : Measurable e := e.continuous.measurable
  have hmap : (TauCeti.haarProb G₁).map e = TauCeti.haarProb G₂ := by
    have _ : ((TauCeti.haarProb G₁).map e).IsHaarMeasure :=
      e.isHaarMeasure_map (TauCeti.haarProb G₁)
    have _ : IsProbabilityMeasure ((TauCeti.haarProb G₁).map e) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  unfold haarIntegral
  refine congrArg (Module.finBasis ℝ V).equivFun.symm ?_
  funext i
  rw [← hmap]
  change ∫ g : G₁, (Module.finBasis ℝ V).equivFun (f (e.toHomeomorph.toMeasurableEquiv g)) i
      ∂TauCeti.haarProb G₁ =
    ∫ y : G₂, (Module.finBasis ℝ V).equivFun (f y) i
      ∂(TauCeti.haarProb G₁).map e.toHomeomorph.toMeasurableEquiv
  exact (integral_map_equiv e.toHomeomorph.toMeasurableEquiv
    (fun y : G₂ ↦ (Module.finBasis ℝ V).equivFun (f y) i)).symm

/-- Coincidence of `haarIntegral` with the Bochner integral on any finite-dimensional real normed
space `E`. -/
theorem haarIntegral_eq_bochnerIntegral (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : G → E} (hf : Continuous f) :
    haarIntegral G f = ∫ g : G, f g ∂TauCeti.haarProb G := by
  have _ : IsModuleTopology ℝ E := isModuleTopology_of_t2 E
  symm
  rw [eq_haarIntegral_iff hf]
  intro φ
  rw [haarIntegral_real_eq]
  let φc : E →L[ℝ] ℝ := φ.toContinuousLinearMap
  have hint : Integrable f (TauCeti.haarProb G) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (φc.integral_comp_comm hint).symm

/-- On a finite Hausdorff group `G`, `haarIntegral G f` is the uniform average
`(|G| : ℝ)⁻¹ • ∑ g : G, f g`. -/
theorem haarIntegral_fintype (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : G → V) :
    haarIntegral G f = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f g := by
  have _ : DiscreteTopology G := Finite.instDiscreteTopology
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have _ : IsModuleTopology ℝ V := ⟨rfl⟩
  symm
  rw [eq_haarIntegral_iff continuous_of_discreteTopology]
  intro φ
  rw [haarIntegral_real_eq, map_smul, map_sum, integral_fintype Integrable.of_finite,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [TauCeti.haarProb_real_singleton, Nat.card_eq_fintype_card, smul_eq_mul]

end HaarIntegral

/-! ### 3. Polarizable `$*$-algebras` and polarizing subgroups -/

section Polarizable

/-- A unitary subgroup `G ≤ unitary A` generates `(A, *)` as a `$*$-algebra` if the smallest
`$*$-subalgebra` of `A` containing `G` is `⊤` (Section 1.2, line 274). -/
def GeneratesStarAlgebra {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (G : Subgroup (unitary A)) : Prop :=
  StarAlgebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤

theorem generatesStarAlgebra_def {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (G : Subgroup (unitary A)) :
    GeneratesStarAlgebra G ↔
      StarAlgebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤ :=
  Iff.rfl

/-- Since `G ≤ unitary A` is closed under multiplication, `1`, and `star` (`star g = g⁻¹`),
the `ℝ`-linear span of `G` in `A` already forms a `$*$-subalgebra` of `A`. -/
def unitarySubgroupSpanStarSubalgebra {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (G : Subgroup (unitary A)) : StarSubalgebra ℝ A where
  carrier := Submodule.span ℝ (Subtype.val '' (G : Set (unitary A)))
  one_mem' := Submodule.subset_span ⟨1, G.one_mem, rfl⟩
  mul_mem' {x y} hx hy := by
    let S := Submodule.span ℝ (Subtype.val '' (G : Set (unitary A)))
    refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ S) ?_
      (by simp) (fun a₁ a₂ _ _ h₁ h₂ ↦ by rw [right_distrib]; exact S.add_mem h₁ h₂)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact S.smul_mem r ha) hx
    rintro _ ⟨g₁, hg₁, rfl⟩
    refine Submodule.span_induction (p := fun y _ ↦ (g₁ : A) * y ∈ S) ?_
      (by simp) (fun b₁ b₂ _ _ h₁ h₂ ↦ by rw [left_distrib]; exact S.add_mem h₁ h₂)
      (fun r b _ hb ↦ by rw [mul_smul_comm]; exact S.smul_mem r hb) hy
    rintro _ ⟨g₂, hg₂, rfl⟩
    exact Submodule.subset_span ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, rfl⟩
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, G.one_mem, rfl⟩)
  star_mem' {x} hx := by
    let S := Submodule.span ℝ (Subtype.val '' (G : Set (unitary A)))
    refine Submodule.span_induction (p := fun x _ ↦ star x ∈ S) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [star_add]; exact S.add_mem hu hv)
      (fun r u _ hu ↦ by rw [star_smul, star_trivial]; exact S.smul_mem r hu) hx
    rintro _ ⟨g, hg, rfl⟩
    refine Submodule.subset_span ⟨g⁻¹, G.inv_mem hg, ?_⟩
    rw [← Unitary.coe_star, Unitary.star_eq_inv]

/-- Equivalence between `$*$-subalgebra` generation and `ℝ`-linear span generation
(`\mathrm{span}_\mathbb{R} G = \mathfrak{A}`, Section 1.2, line 276). -/
@[simp]
theorem generatesStarAlgebra_iff_span_eq_top {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (G : Subgroup (unitary A)) :
    GeneratesStarAlgebra G ↔ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤ := by
  rw [generatesStarAlgebra_def]
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hle : (⊤ : StarSubalgebra ℝ A) ≤ unitarySubgroupSpanStarSubalgebra G := by
      rw [← h]
      exact StarAlgebra.adjoin_le fun y hy ↦ Submodule.subset_span hy
    exact hle (trivial : x ∈ (⊤ : StarSubalgebra ℝ A))
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) := h.symm ▸ trivial
    have hsub : Subtype.val '' (G : Set (unitary A)) ⊆
        ((StarAlgebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A)))).toSubalgebra.toSubmodule :
          Set A) :=
      StarAlgebra.subset_adjoin ℝ _
    exact Submodule.span_le.mpr hsub hx

/-- Equivalence between `$*$-subalgebra` generation and `ℝ`-algebra generation
(`Algebra.adjoin ℝ G = ⊤`). -/
theorem generatesStarAlgebra_iff_adjoin_eq_top {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (G : Subgroup (unitary A)) :
    GeneratesStarAlgebra G ↔ Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤ := by
  rw [generatesStarAlgebra_iff_span_eq_top]
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) := h.symm ▸ trivial
    have hsub : Subtype.val '' (G : Set (unitary A)) ⊆
        ((Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A)))).toSubmodule : Set A) :=
      Algebra.subset_adjoin
    exact Submodule.span_le.mpr hsub hx
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hle : Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A))) ≤
        (unitarySubgroupSpanStarSubalgebra G).toSubalgebra :=
      Algebra.adjoin_le fun y hy ↦ Submodule.subset_span hy
    exact hle (h.symm ▸ trivial)

/-- **Definition 1.1 (`\ref{defn-pol-algebra}`)**: a finite-dimensional real `$*$-algebra` `(A, *)`
is *polarizable* if its unitary group `unitary A` is compact and generates `A`. -/
def IsPolarizable (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [TopologicalSpace A] : Prop :=
  CompactSpace (unitary A) ∧ GeneratesStarAlgebra (⊤ : Subgroup (unitary A))

theorem isPolarizable_def (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [TopologicalSpace A] :
    IsPolarizable A ↔
      CompactSpace (unitary A) ∧ GeneratesStarAlgebra (⊤ : Subgroup (unitary A)) :=
  Iff.rfl

/-- **Definition 1.2 (`\ref{defn-pol-group}`, `\ref{eq-gdg}`)**: a subgroup `G ≤ unitary A` is
*polarizing* if `G` is compact, generates `A` as an algebra, and satisfies `\int_G g\,dg = 0`. -/
def IsPolarizing {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) : Prop :=
  ∃ hcomp : CompactSpace G,
    Algebra.adjoin ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤ ∧
      @haarIntegral G _ _
        (by have _ := isTopologicalGroup_unitary A; infer_instance) hcomp
        A _ _ _ (fun g : G ↦ (g.1 : A)) = 0

theorem isPolarizing_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) :
    IsPolarizing G ↔
      ∃ hcomp : CompactSpace G,
        Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) = ⊤ ∧
          @haarIntegral G _ _
            (by have _ := isTopologicalGroup_unitary A; infer_instance) hcomp
            A _ _ _ (fun g : G ↦ (g.1 : A)) = 0 := by
  simp only [IsPolarizing, ← generatesStarAlgebra_iff_adjoin_eq_top,
    generatesStarAlgebra_iff_span_eq_top]

/-- `-1` belongs to `unitary A` in every `$*$-algebra`. -/
theorem neg_one_mem_unitary (A : Type*) [Ring A] [StarRing A] : (-1 : A) ∈ unitary A := by
  rw [Unitary.mem_iff]
  simp

private def topSubgroupHomeomorph (X : Type*) [TopologicalSpace X] : (⊤ : Set X) ≃ₜ X :=
  Homeomorph.Set.univ X

/-- **Section 1.2, Fact (a) (`\ref{eq-gammapol}`)**: in any polarizable `$*$-algebra` `A`, the
full unitary group `⊤ : Subgroup (unitary A)` is polarizing. -/
theorem isPolarizing_top {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (hA : IsPolarizable A) : IsPolarizing (⊤ : Subgroup (unitary A)) := by
  rcases hA with ⟨hcomp, hgen⟩
  have _ : CompactSpace (unitary A) := hcomp
  have hcompTop : CompactSpace (⊤ : Subgroup (unitary A)) :=
    (topSubgroupHomeomorph (unitary A)).symm.compactSpace
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  refine ⟨hcompTop, (generatesStarAlgebra_iff_adjoin_eq_top _).mp hgen, ?_⟩
  let negOne : (⊤ : Subgroup (unitary A)) := ⟨⟨-1, neg_one_mem_unitary A⟩, trivial⟩
  let I := @haarIntegral (⊤ : Subgroup (unitary A)) _ _ inferInstance hcompTop
    A _ _ _ (fun g ↦ (g.1 : A))
  have hinv : I = -I := by
    calc I = @haarIntegral (⊤ : Subgroup (unitary A)) _ _ inferInstance hcompTop
            A _ _ _ (fun g ↦ ((negOne * g).1 : A)) :=
          (haarIntegral_mul_left _ negOne _).symm
      _ = @haarIntegral (⊤ : Subgroup (unitary A)) _ _ inferInstance hcompTop
            A _ _ _ (fun g ↦ -(g.1 : A)) := by
          congr 1; ext g; simp [negOne]
      _ = -I := haarIntegral_neg _ _
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hinv
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Transport of `GeneratesStarAlgebra` across a `$*$-isomorphism` `e : A ≃⋆ₐ[ℝ] B`. -/
theorem GeneratesStarAlgebra.map {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] {G : Subgroup (unitary A)}
    (hG : GeneratesStarAlgebra G) (e : A ≃⋆ₐ[ℝ] B) :
    GeneratesStarAlgebra (G.map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom) := by
  rw [generatesStarAlgebra_iff_span_eq_top] at hG ⊢
  refine eq_top_iff.mpr fun b _ ↦ ?_
  have hb : e.symm b ∈ Submodule.span ℝ (Subtype.val '' (G : Set (unitary A))) :=
    hG.symm ▸ trivial
  let eL : A →ₗ[ℝ] B := e.toAlgEquiv.toLinearMap
  have himg : eL '' (Subtype.val '' (G : Set (unitary A))) =
      Subtype.val ''
        ((G.map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom) : Set (unitary B)) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨unitaryContinuousMulEquiv e u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
  have hspan := Submodule.mem_map_of_mem hb (f := eL)
  rw [Submodule.map_span, himg] at hspan
  change e (e.symm b) ∈ _ at hspan
  rwa [e.apply_symm_apply] at hspan

/-- `$*$-isomorphisms` preserve polarizability. -/
theorem IsPolarizable.of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (hA : IsPolarizable A) (e : A ≃⋆ₐ[ℝ] B) :
    IsPolarizable B := by
  rcases hA with ⟨hcomp, hgen⟩
  have _ : CompactSpace (unitary A) := hcomp
  refine ⟨(unitaryContinuousMulEquiv e).toHomeomorph.compactSpace, ?_⟩
  have hmap : (⊤ : Subgroup (unitary A)).map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom =
      ⊤ := by
    ext v
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, MulEquiv.coe_toMonoidHom, iff_true]
    exact (unitaryContinuousMulEquiv e).surjective v
  simpa [hmap] using hgen.map e

/-- `$*$-isomorphisms` preserve polarizing subgroups. -/
theorem IsPolarizing.map {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] {G : Subgroup (unitary A)} (hG : IsPolarizing G)
    (e : A ≃⋆ₐ[ℝ] B) :
    IsPolarizing (G.map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom) := by
  rw [isPolarizing_iff] at hG ⊢
  rcases hG with ⟨hcomp, hspan, hint⟩
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : IsTopologicalGroup (unitary B) := isTopologicalGroup_unitary B
  have _ : CompactSpace G := hcomp
  let G' := G.map (unitaryContinuousMulEquiv e).toMulEquiv.toMonoidHom
  let φ : G ≃ₜ* G' :=
    { (unitaryContinuousMulEquiv e).toMulEquiv.subgroupMap G with
      continuous_toFun := (((unitaryContinuousMulEquiv e).continuous.comp
        continuous_subtype_val).subtype_mk _)
      continuous_invFun := (((unitaryContinuousMulEquiv e).symm.continuous.comp
        continuous_subtype_val).subtype_mk _) }
  have hcomp' : CompactSpace G' := φ.toHomeomorph.compactSpace
  refine ⟨hcomp', ?_, ?_⟩
  · exact (generatesStarAlgebra_iff_span_eq_top G').mp
      (((generatesStarAlgebra_iff_span_eq_top G).mpr hspan).map e)
  · have hcont : Continuous (fun g : G ↦ (g.1 : A)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have heq := haarIntegral_continuousMulEquiv φ (fun g' : G' ↦ (g'.1 : B))
    rw [← heq]
    let eL : A →ₗ[ℝ] B := e.toAlgEquiv.toLinearMap
    have hfun : (fun g : G ↦ ((φ g).1 : B)) = fun g : G ↦ eL (g.1 : A) := rfl
    rw [hfun, ← map_haarIntegral eL hcont, hint, map_zero]

end Polarizable

/-! ### 4. Moments, algebra second moments, and polarization constants -/

section MomentsAndConstants

/-- In a finite-dimensional real algebra carrying `IsModuleTopology ℝ`, the unit group `Aˣ` is a
topological group. -/
theorem isTopologicalGroup_units (A : Type*) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] : IsTopologicalGroup Aˣ := by
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  infer_instance

/-- **Equation `\ref{eq-momentdef}`**: the `k`-th moment `\mu_k(G) = \int_G g^k\,dg` of a compact
subgroup `G ≤ Aˣ`. -/
noncomputable def unitMoment {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (G : Subgroup Aˣ) [CompactSpace G] (k : ℕ) : A :=
  let _ : IsTopologicalGroup Aˣ := isTopologicalGroup_units A
  haarIntegral G (fun g : G ↦ ((g.1 : Aˣ) : A) ^ k)

theorem unitMoment_def {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] (G : Subgroup Aˣ) [CompactSpace G] (k : ℕ) :
    unitMoment G k =
      @haarIntegral G _ _ (by have _ := isTopologicalGroup_units A; infer_instance) _
        A _ _ _ (fun g : G ↦ ((g.1 : Aˣ) : A) ^ k) :=
  (rfl)

/-- The `k`-th moment `\mu_k(G) = \int_G g^k\,dg` of a compact unitary subgroup `G ≤ unitary A`. -/
noncomputable def unitaryMoment {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (k : ℕ) : A :=
  let _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  haarIntegral G (fun g : G ↦ (g.1 : A) ^ k)

theorem unitaryMoment_def {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (k : ℕ) :
    unitaryMoment G k =
      @haarIntegral G _ _ (by have _ := isTopologicalGroup_unitary A; infer_instance) _
        A _ _ _ (fun g : G ↦ (g.1 : A) ^ k) :=
  (rfl)

@[simp]
theorem unitaryMoment_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] : unitaryMoment G 0 = 1 := by
  simp [unitaryMoment]

/-- `unitaryMoment G k` agrees with `unitMoment (G.map (Unitary.toUnits : unitary A →* Aˣ)) k`. -/
theorem unitaryMoment_eq_unitMoment {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    (G : Subgroup (unitary A)) [CompactSpace G] (k : ℕ) :
    ∃ hcomp : CompactSpace (G.map (Unitary.toUnits : unitary A →* Aˣ)),
      unitaryMoment G k =
        @unitMoment A _ _ _ _ _ (G.map (Unitary.toUnits : unitary A →* Aˣ)) hcomp k := by
  have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
  have _ : ContinuousStar A := continuousStar_of_isModuleTopology A
  let toU : unitary A →* Aˣ := Unitary.toUnits
  let G' := G.map toU
  let φ : G ≃ₜ* G' :=
    { Subgroup.equivMapOfInjective G toU Unitary.toUnits_injective with
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        rw [Units.continuous_iff]
        exact ⟨continuous_subtype_val.comp continuous_subtype_val,
          continuous_star.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
      continuous_invFun := by
        rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
        rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
        have hcomp : (Subtype.val ∘ Subtype.val ∘
            (G.equivMapOfInjective toU Unitary.toUnits_injective).invFun) =
            fun y : G' ↦ ((y.1 : Aˣ) : A) := by
          ext y
          have hy : (toU ((G.equivMapOfInjective toU Unitary.toUnits_injective).symm y).1 : Aˣ) =
              y.1 := by
            have := (G.equivMapOfInjective toU Unitary.toUnits_injective).apply_symm_apply y
            exact congrArg Subtype.val this
          exact congrArg Units.val hy
        rw [hcomp]
        exact Units.continuous_val.comp continuous_subtype_val }
  have hcomp : CompactSpace G' := φ.toHomeomorph.compactSpace
  refine ⟨hcomp, ?_⟩
  rw [unitaryMoment_def, unitMoment_def]
  have heq := haarIntegral_continuousMulEquiv φ (fun g' : G' ↦ ((g'.1 : Aˣ) : A) ^ k)
  change (haarIntegral G fun g : G ↦ ((g.1 : unitary A) : A) ^ k) =
      haarIntegral G' fun g' : G' ↦ ((g'.1 : Aˣ) : A) ^ k at *
  have hfun : (fun g : G ↦ ((g.1 : unitary A) : A) ^ k) =
      fun g : G ↦ (((φ g).1 : Aˣ) : A) ^ k := funext fun g ↦ rfl
  rw [hfun]
  exact heq

/-- **Section 3.1 Remark (`\ref{eq-mu2inv}`, line 954)**: the second moment
`\mu_2(\mathfrak{A}) = \mu_2(\Gamma(\mathfrak{A}, *))` of a polarizable `$*$-algebra` `A`. -/
noncomputable def algebraSecondMoment (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] : A := by
  classical
  exact if h : CompactSpace (unitary A) then
    @haarIntegral (unitary A) _ _ (isTopologicalGroup_unitary A) h A _ _ _ (fun u ↦ (u : A) ^ 2)
  else 0

/-- Evaluation of `algebraSecondMoment A` whenever `unitary A` is compact. -/
theorem algebraSecondMoment_of_compactSpace (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [h : CompactSpace (unitary A)] :
    algebraSecondMoment A =
      @haarIntegral (unitary A) _ _ (isTopologicalGroup_unitary A) h A _ _ _
        (fun u ↦ (u : A) ^ 2) := by
  classical
  simp [algebraSecondMoment, h]

/-- `algebraSecondMoment A` coincides with `unitaryMoment (⊤ : Subgroup (unitary A)) 2` when
`unitary A` is compact. -/
theorem algebraSecondMoment_eq_unitaryMoment_top (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [h : CompactSpace (unitary A)] :
    algebraSecondMoment A =
      @unitaryMoment A _ _ _ _ _ _ _ (⊤ : Subgroup (unitary A))
        (Homeomorph.Set.univ (unitary A)).symm.compactSpace 2 := by
  rw [algebraSecondMoment_of_compactSpace, unitaryMoment_def]
  have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
  have _ : CompactSpace (⊤ : Subgroup (unitary A)) :=
    (Homeomorph.Set.univ (unitary A)).symm.compactSpace
  let e : (⊤ : Subgroup (unitary A)) ≃ₜ* unitary A :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (haarIntegral_continuousMulEquiv e (fun u : unitary A ↦ (u : A) ^ 2)).symm

/-- **Equation `\ref{eq-kappa3}`**: the polarization constant `\kappa(\mathfrak{A}, *) =
(1_{\mathfrak{A}} + \mu_2(\mathfrak{A}))^{-1}` of a polarizable `$*$-algebra` `A`. -/
noncomputable def polarizationConst (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] : A :=
  Ring.inverse (1 + algebraSecondMoment A)

theorem polarizationConst_def (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A] :
    polarizationConst A = Ring.inverse (1 + algebraSecondMoment A) :=
  (rfl)

/-- Transport of `algebraSecondMoment` across a `$*$-isomorphism` `e : A ≃⋆ₐ[ℝ] B`. -/
theorem map_algebraSecondMoment {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) :
    e (algebraSecondMoment A) = algebraSecondMoment B := by
  classical
  have hiff : CompactSpace (unitary A) ↔ CompactSpace (unitary B) :=
    ⟨fun h ↦ by have _ := h; exact (unitaryContinuousMulEquiv e).toHomeomorph.compactSpace,
     fun h ↦ by have _ := h; exact (unitaryContinuousMulEquiv e.symm).toHomeomorph.compactSpace⟩
  by_cases hA : CompactSpace (unitary A)
  · have hB : CompactSpace (unitary B) := hiff.mp hA
    rw [algebraSecondMoment_of_compactSpace A, algebraSecondMoment_of_compactSpace B]
    have _ : IsTopologicalGroup (unitary A) := isTopologicalGroup_unitary A
    have _ : IsTopologicalGroup (unitary B) := isTopologicalGroup_unitary B
    have _ : IsTopologicalRing A := isTopologicalRing_of_isModuleTopology A
    have hcont : Continuous (fun u : unitary A ↦ (u : A) ^ 2) :=
      continuous_subtype_val.pow 2
    rw [← haarIntegral_continuousMulEquiv (unitaryContinuousMulEquiv e)
      (fun v : unitary B ↦ (v : B) ^ 2)]
    let eL : A →ₗ[ℝ] B := e.toAlgEquiv.toLinearMap
    change eL (haarIntegral (unitary A) _) = _
    rw [map_haarIntegral eL hcont]
    congr 1; ext u
    exact map_pow e (u : A) 2
  · have hB : ¬ CompactSpace (unitary B) := fun h ↦ hA (hiff.mpr h)
    simp [algebraSecondMoment, hA, hB]

/-- Ring equivalences commute with `Ring.inverse`. -/
private lemma ringEquiv_map_inverse {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (x : R) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hu : f ↑u = ↑(Units.map f.toMonoidHom u) := rfl
    rw [Ring.inverse_unit, hu, Ring.inverse_unit]
    rfl
  · have hfx : ¬ IsUnit (f x) := fun h ↦ hx (by
      rcases h with ⟨v, hv⟩
      exact ⟨Units.map f.symm.toMonoidHom v, by simpa using congrArg f.symm hv⟩)
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hfx, map_zero]

/-- Transport of `polarizationConst` across a `$*$-isomorphism` `e : A ≃⋆ₐ[ℝ] B`. -/
theorem map_polarizationConst {A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace A] [IsModuleTopology ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B] (e : A ≃⋆ₐ[ℝ] B) :
    e (polarizationConst A) = polarizationConst B := by
  rw [polarizationConst_def, polarizationConst_def, ← map_algebraSecondMoment e, ← map_one e,
    ← map_add e]
  exact ringEquiv_map_inverse e.toRingEquiv (1 + algebraSecondMoment A)

end MomentsAndConstants

/-! ### 5. Hermitian forms, quadrances, parallelogram law, and real division `$*$-algebras` -/

section HermitianAndQuadrance

/-- **Section 1.3 (lines 308–312)**: an `A`-valued *Hermitian form* on a left `A`-module `X` is a
map `Q : X → X → A` that is additive and `A`-linear in the first variable and satisfies
`star (Q x y) = Q y x`. -/
structure IsHermitianForm {A X : Type*} [Ring A] [StarRing A] [AddCommGroup X] [Module A X]
    (Q : X → X → A) : Prop where
  add_left : ∀ x y z : X, Q (x + y) z = Q x z + Q y z
  smul_left : ∀ (α : A) (x y : X), Q (α • x) y = α * Q x y
  star_symm : ∀ x y : X, star (Q x y) = Q y x

namespace IsHermitianForm

variable {A X : Type*} [Ring A] [StarRing A] [AddCommGroup X] [Module A X] {Q : X → X → A}

theorem zero_left (hQ : IsHermitianForm Q) (y : X) : Q 0 y = 0 := by
  simpa using hQ.smul_left (0 : A) 0 y

theorem zero_right (hQ : IsHermitianForm Q) (x : X) : Q x 0 = 0 := by
  rw [← hQ.star_symm 0 x, hQ.zero_left, star_zero]

theorem neg_left (hQ : IsHermitianForm Q) (x y : X) : Q (-x) y = -Q x y := by
  simpa using hQ.smul_left (-1 : A) x y

theorem sub_left (hQ : IsHermitianForm Q) (x y z : X) : Q (x - y) z = Q x z - Q y z := by
  rw [sub_eq_add_neg, hQ.add_left, hQ.neg_left, sub_eq_add_neg]

theorem add_right (hQ : IsHermitianForm Q) (x y z : X) : Q x (y + z) = Q x y + Q x z := by
  rw [← hQ.star_symm (y + z) x, hQ.add_left, star_add, hQ.star_symm, hQ.star_symm]

theorem smul_right (hQ : IsHermitianForm Q) (α : A) (x y : X) :
    Q x (α • y) = Q x y * star α := by
  rw [← hQ.star_symm (α • y) x, hQ.smul_left, star_mul, hQ.star_symm]

theorem neg_right (hQ : IsHermitianForm Q) (x y : X) : Q x (-y) = -Q x y := by
  simpa using hQ.smul_right (-1 : A) x y

theorem sub_right (hQ : IsHermitianForm Q) (x y z : X) : Q x (y - z) = Q x y - Q x z := by
  rw [sub_eq_add_neg, hQ.add_right, hQ.neg_right, sub_eq_add_neg]

theorem star_diag (hQ : IsHermitianForm Q) (x : X) : star (Q x x) = Q x x :=
  hQ.star_symm x x

theorem smul_diag (hQ : IsHermitianForm Q) (α : A) (x : X) :
    Q (α • x) (α • x) = α * Q x x * star α := by
  rw [hQ.smul_left, hQ.smul_right, mul_assoc]

end IsHermitianForm

/-- **Definition 1.5 (`\ref{defn-quadrance}`, `\ref{eq-continuity}`)**: a *quadrance* on a left
`A`-module `X` is a map `q : X → A` satisfying `q(x) = q(x)^*`,
`q(\alpha x) = \alpha q(x) \alpha^*`, and continuity of `(\lambda, \alpha) \mapsto q(\lambda x +
\alpha y)` from `ℝ × A` to `A`. -/
structure IsQuadrance {A X : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [TopologicalSpace A]
    [AddCommGroup X] [Module A X] (q : X → A) : Prop where
  self_star : ∀ x : X, q x = star (q x)
  smul_conj : ∀ (α : A) (x : X), q (α • x) = α * q x * star α
  continuous_linear_comb : ∀ x y : X,
    Continuous fun p : ℝ × A ↦ q ((algebraMap ℝ A p.1) • x + p.2 • y)

/-- **Equation `\ref{eq-classpar}`**: the classical parallelogram identity
`q(x + y) + q(x - y) = 2(q(x) + q(y))` for all `x, y ∈ X`. -/
def ClassicalParallelogram {A X : Type*} [Ring A] [AddCommGroup X] (q : X → A) : Prop :=
  ∀ x y : X, q (x + y) + q (x - y) = 2 * (q x + q y)

theorem classicalParallelogram_def {A X : Type*} [Ring A] [AddCommGroup X] (q : X → A) :
    ClassicalParallelogram q ↔ ∀ x y : X, q (x + y) + q (x - y) = 2 * (q x + q y) :=
  Iff.rfl

/-- Enumeration of the three standard real division `$*$-algebras` `\mathbb{R}, \mathbb{C},
\mathbb{H}` equipped with their standard conjugation involutions (Section 1.4(2)). -/
inductive RealDivAlgTag : Type
  | real
  | complex
  | quaternion
  deriving DecidableEq, Repr

namespace RealDivAlgTag

/-- The canonical Mathlib division ring (`ℝ`, `ℂ`, or `ℍ[ℝ]`) associated with a `RealDivAlgTag`. -/
@[expose]
def Carrier : RealDivAlgTag → Type
  | .real => ℝ
  | .complex => ℂ
  | .quaternion => ℍ[ℝ]

noncomputable instance instDivisionRing (d : RealDivAlgTag) : DivisionRing d.Carrier :=
  match d with
  | .real => inferInstanceAs (DivisionRing ℝ)
  | .complex => inferInstanceAs (DivisionRing ℂ)
  | .quaternion => inferInstanceAs (DivisionRing ℍ[ℝ])

noncomputable instance instAlgebraReal (d : RealDivAlgTag) : Algebra ℝ d.Carrier :=
  match d with
  | .real => inferInstanceAs (Algebra ℝ ℝ)
  | .complex => inferInstanceAs (Algebra ℝ ℂ)
  | .quaternion => inferInstanceAs (Algebra ℝ ℍ[ℝ])

instance instStarRing (d : RealDivAlgTag) : StarRing d.Carrier :=
  match d with
  | .real => inferInstanceAs (StarRing ℝ)
  | .complex => inferInstanceAs (StarRing ℂ)
  | .quaternion => inferInstanceAs (StarRing ℍ[ℝ])

instance instStarModuleReal (d : RealDivAlgTag) : StarModule ℝ d.Carrier :=
  match d with
  | .real => instStarModuleRealSelf
  | .complex => inferInstanceAs (StarModule ℝ ℂ)
  | .quaternion => instStarModuleRealQuaternion

noncomputable instance instFiniteDimensionalReal (d : RealDivAlgTag) :
    FiniteDimensional ℝ d.Carrier :=
  match d with
  | .real => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | .complex => inferInstanceAs (FiniteDimensional ℝ ℂ)
  | .quaternion => Module.Finite.of_basis (_root_.QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1 : ℝ))

instance instTopologicalSpace (d : RealDivAlgTag) : TopologicalSpace d.Carrier :=
  match d with
  | .real => inferInstanceAs (TopologicalSpace ℝ)
  | .complex => inferInstanceAs (TopologicalSpace ℂ)
  | .quaternion => inferInstanceAs (TopologicalSpace ℍ[ℝ])

noncomputable instance instIsModuleTopologyReal (d : RealDivAlgTag) :
    IsModuleTopology ℝ d.Carrier :=
  match d with
  | .real => inferInstanceAs (IsModuleTopology ℝ ℝ)
  | .complex => instIsModuleTopologyRealComplex
  | .quaternion => instIsModuleTopologyRealQuaternion

/-- Real vector-space dimension `\delta = \dim_\mathbb{R}(\mathbb{D}) \in \{1, 2, 4\}` of the three
real division algebras. -/
theorem finrank_carrier (d : RealDivAlgTag) :
    Module.finrank ℝ d.Carrier =
      match d with
      | .real => 1
      | .complex => 2
      | .quaternion => 4 :=
  match d with
  | .real => Module.finrank_self ℝ
  | .complex => Complex.finrank_real_complex
  | .quaternion => _root_.QuaternionAlgebra.finrank_eq_four (-1 : ℝ) 0 (-1 : ℝ)

theorem finrank_carrier_mem (d : RealDivAlgTag) :
    Module.finrank ℝ d.Carrier = 1 ∨
      Module.finrank ℝ d.Carrier = 2 ∨
      Module.finrank ℝ d.Carrier = 4 := by
  rw [finrank_carrier]
  cases d <;> simp

end RealDivAlgTag

end HermitianAndQuadrance

end Papers.arxiv_2204_12014
