module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11104.FanQuotient

import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Complex Toric Quasifolds, Quasitorus Actions, Orbits, and Fixed Points

Section 2.2 of Battaglia–Prato (`arXiv:2212.11104`):

- **Complex toric quasifold `X_Σ = U_Σ / N_ℂ`** (`ToricQuasifold`, `toricMk`, `toricLift`)
  endowed with the quotient topology and open quotient map `U_Σ → X_Σ`.
- **Complex quasitorus action**: the induced continuous action of `ℂ^n / Q` on `X_Σ`.
- **Orbit decomposition** (`coneOrbit`, `coneOrbit_eq_orbit`, `iUnion_coneOrbit`,
  `pairwiseDisjoint_coneOrbit`): disjoint union of orbits indexed by cones `τ ∈ Σ`, with dense
  open orbit `T.coneOrbit ⊥` corresponding to the zero cone.
- **Fixed points** (`fixedPoint`, `isFixedPoint_iff`, `fixedPoint_eq_iff`, `finite_fixedPoints`):
  exact bijection between the fixed points of the quasitorus action and the maximal cones of `Σ`.

## Main declarations

- `Papers.arxiv_2212_11104.ToricQuasifold`, `FundamentalTriple.toricMk`,
  `FundamentalTriple.isOpenQuotientMap_toricMk`, `FundamentalTriple.toricLift`.
- `Papers.arxiv_2212_11104.FundamentalTriple.instMulActionComplexQuasitorus`,
  `FundamentalTriple.instContinuousConstSMulComplexQuasitorus`.
- `Papers.arxiv_2212_11104.FundamentalTriple.fixedPoint`, `isFixedPoint_iff`,
  `existsUnique_fixedPoint`, `finite_fixedPoints`.
- `Papers.arxiv_2212_11104.FundamentalTriple.coneOrbit`, `coneOrbit_eq_orbit`,
  `iUnion_coneOrbit`, `pairwiseDisjoint_coneOrbit`, `isOpen_coneOrbit_bot`,
  `dense_coneOrbit_bot`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 2.2 (lines 489–506).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan

private theorem unit_coe_apply_ne_zero {ι : Type*} (u : (ι → ℂ)ˣ) (j : ι) :
    (u : ι → ℂ) j ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrFun u.val_inv j)

private noncomputable def unitOfForallNeZero {ι : Type*} (f : ι → ℂ) (hf : ∀ j, f j ≠ 0) :
    (ι → ℂ)ˣ where
  val := f
  inv j := (f j)⁻¹
  val_inv := funext fun j ↦ mul_inv_cancel₀ (hf j)
  inv_val := funext fun j ↦ inv_mul_cancel₀ (hf j)

private theorem complex_exp_eq_one_exists_int {w : ℂ}
    (h : Complex.exp (2 * ↑Real.pi * Complex.I * w) = 1) : ∃ k : ℤ, w = k := by
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  exact ⟨k, mul_left_cancel₀ h2piI (by rw [hk]; ring)⟩

private theorem im_eq_of_torusExp_coord_eq {ι : Type*} {z w : ι → ℂ} {j : ι}
    (h : (torusExp z : ι → ℂ) j = (torusExp w : ι → ℂ) j) :
    (z j).im = (w j).im := by
  rw [torusExp_coe_apply, torusExp_coe_apply] at h
  have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * (z j - w j)) = 1 := by
    rw [mul_sub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact h
  obtain ⟨k, hk⟩ := complex_exp_eq_one_exists_int h1
  have him : (z j - w j).im = 0 := by simp [hk]
  rwa [Complex.sub_im, sub_eq_zero] at him

private noncomputable def extendByZero {d : ℕ} {α : Type*} [Zero α] (I : Finset (Fin d))
    (x : I → α) : Fin d → α := by
  classical
  exact fun j ↦ if h : j ∈ I then x ⟨j, h⟩ else 0

private theorem extendByZero_of_mem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∈ I) : extendByZero I x j = x ⟨j, hj⟩ := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

private theorem extendByZero_of_notMem {d : ℕ} {α : Type*} [Zero α] {I : Finset (Fin d)}
    (x : I → α) {j : Fin d} (hj : j ∉ I) : extendByZero I x j = 0 := by
  classical
  simp only [extendByZero, hj, ↓reduceDIte]

/-! ### 1. The Complex Toric Quasifold `X_Σ` -/

section ToricQuasifoldConstruction

variable {n d : ℕ} (T : FundamentalTriple n d)

/-- Coordinatewise action of `(ℂ*)^d` on `U_Σ`. -/
instance instMulActionUnitsOpenFanSet : MulAction (Fin d → ℂ)ˣ T.openFanSet where
  smul u z := ⟨(u : Fin d → ℂ) * z.1, T.unit_smul_mem_openFanSet_iff.mpr z.2⟩
  one_smul z := Subtype.ext (one_mul z.1)
  mul_smul u v z := Subtype.ext (mul_assoc (u : Fin d → ℂ) (v : Fin d → ℂ) z.1)

/-- Coordinatewise value of the `(ℂ*)^d`-action on `U_Σ`. -/
@[simp]
theorem units_smul_openFanSet_coe (u : (Fin d → ℂ)ˣ) (z : T.openFanSet) :
    ((u • z : T.openFanSet) : Fin d → ℂ) = (u : Fin d → ℂ) * (z : Fin d → ℂ) := by rfl

/-- Coordinatewise value of the `N_ℂ`-action on `U_Σ`. -/
@[simp]
theorem complexKernel_smul_openFanSet_coe (g : T.complexKernel) (z : T.openFanSet) :
    ((g • z : T.openFanSet) : Fin d → ℂ) =
      ((g : (Fin d → ℂ)ˣ) : Fin d → ℂ) * (z : Fin d → ℂ) := by rfl

/-- Each unit `u ∈ (ℂ*)^d` acts continuously on `U_Σ`. -/
instance instContinuousConstSMulUnitsOpenFanSet :
    ContinuousConstSMul (Fin d → ℂ)ˣ T.openFanSet where
  continuous_const_smul _ := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Each element of `N_ℂ` acts continuously on `U_Σ`. -/
instance instContinuousConstSMulComplexKernelOpenFanSet :
    ContinuousConstSMul T.complexKernel T.openFanSet where
  continuous_const_smul g := continuous_const_smul (g : (Fin d → ℂ)ˣ)

/-- The complex toric quasifold `X_Σ = U_Σ / N_ℂ` associated to a fundamental triple `T`. -/
def ToricQuasifold (T : FundamentalTriple n d) : Type :=
  MulAction.orbitRel.Quotient T.complexKernel T.openFanSet

/-- Quotient topology on `ToricQuasifold T`. -/
instance instTopologicalSpaceToricQuasifold : TopologicalSpace (ToricQuasifold T) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient T.complexKernel T.openFanSet))

namespace FundamentalTriple

/-- The quotient projection `U_Σ → X_Σ`. -/
noncomputable def toricMk : T.openFanSet → ToricQuasifold T :=
  Quotient.mk''

/-- The quotient projection `U_Σ → X_Σ` is an open quotient map. -/
theorem isOpenQuotientMap_toricMk : IsOpenQuotientMap T.toricMk :=
  MulAction.isOpenQuotientMap_quotientMk

/-- `T.toricMk` is continuous. -/
theorem continuous_toricMk : Continuous T.toricMk := T.isOpenQuotientMap_toricMk.continuous

/-- `T.toricMk` is an open map. -/
theorem isOpenMap_toricMk : IsOpenMap T.toricMk := T.isOpenQuotientMap_toricMk.isOpenMap

/-- `T.toricMk` is surjective. -/
theorem toricMk_surjective : Function.Surjective T.toricMk := T.isOpenQuotientMap_toricMk.surjective

/-- Two points of `U_Σ` define the same point in `X_Σ` iff they lie in the same `N_ℂ`-orbit. -/
theorem toricMk_eq_iff {z w : T.openFanSet} :
    T.toricMk z = T.toricMk w ↔
      ∃ g ∈ T.complexKernel, (g : Fin d → ℂ) * (w : Fin d → ℂ) = (z : Fin d → ℂ) := by
  change (Quotient.mk'' z : MulAction.orbitRel.Quotient T.complexKernel T.openFanSet) =
    Quotient.mk'' w ↔ _
  rw [Quotient.eq'']
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists, Subtype.ext_iff,
    complexKernel_smul_openFanSet_coe]
  exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨g, hg, h⟩, fun ⟨g, hg, h⟩ ↦ ⟨g, hg, h⟩⟩

/-- Acting by `g ∈ N_ℂ` leaves `T.toricMk z` unchanged. -/
@[simp]
theorem toricMk_smul_complexKernel (g : T.complexKernel) (z : T.openFanSet) :
    T.toricMk (g • z) = T.toricMk z :=
  T.toricMk_eq_iff.mpr ⟨g, g.2, rfl⟩

/-- Descent of an `N_ℂ`-invariant map `U_Σ → α` to `ToricQuasifold T`. -/
noncomputable def toricLift {α : Type*} (f : T.openFanSet → α)
    (hf : ∀ (g : T.complexKernel) (z : T.openFanSet), f (g • z) = f z) :
    ToricQuasifold T → α :=
  Quotient.lift f fun _ _ hrel ↦ by
    obtain ⟨g, hg⟩ := hrel
    rw [← hg]
    exact hf g _

/-- Evaluation of `T.toricLift` on `T.toricMk z`. -/
@[simp]
theorem toricLift_toricMk {α : Type*} (f : T.openFanSet → α)
    (hf : ∀ (g : T.complexKernel) (z : T.openFanSet), f (g • z) = f z) (z : T.openFanSet) :
    T.toricLift f hf (T.toricMk z) = f z := by rfl

/-- `T.toricLift f hf` is continuous iff `f` is continuous. -/
theorem continuous_toricLift_iff {α : Type*} [TopologicalSpace α] (f : T.openFanSet → α)
    (hf : ∀ (g : T.complexKernel) (z : T.openFanSet), f (g • z) = f z) :
    Continuous (T.toricLift f hf) ↔ Continuous f :=
  T.isOpenQuotientMap_toricMk.isQuotientMap.continuous_iff

/-- Action map of the complex quasitorus `ℂ^n / Q` on `ToricQuasifold T`. -/
noncomputable def complexQuasitorusSmul
    (t : Multiplicative (ComplexQuasitorus T.quasilattice)) (x : ToricQuasifold T) :
    ToricQuasifold T :=
  Quotient.liftOn' ((T.complexTorusQuotientEquiv).symm t)
    (fun u ↦ T.toricLift (fun z ↦ T.toricMk (u • z)) (fun g z ↦
      T.toricMk_eq_iff.mpr ⟨g, g.2, funext fun j ↦ by
        simp only [units_smul_openFanSet_coe, complexKernel_smul_openFanSet_coe, Pi.mul_apply]
        ring⟩) x)
    fun u v huv ↦ by
      have hker : u⁻¹ * v ∈ T.complexKernel :=
        (QuotientGroup.leftRel_apply (s := T.complexKernel)).mp huv
      obtain ⟨z, rfl⟩ := T.toricMk_surjective x
      simp only [toricLift_toricMk, toricMk_eq_iff]
      refine ⟨(u⁻¹ * v)⁻¹, T.complexKernel.inv_mem hker, funext fun j ↦ ?_⟩
      have hvi : (((v⁻¹ : (Fin d → ℂ)ˣ) : Fin d → ℂ) j) * ((v : Fin d → ℂ) j) = 1 :=
        congrFun v.inv_val j
      simp only [mul_inv_rev, inv_inv, Units.val_mul, units_smul_openFanSet_coe, Pi.mul_apply]
      calc (((v⁻¹ : (Fin d → ℂ)ˣ) : Fin d → ℂ) j) * ((u : Fin d → ℂ) j) *
            (((v : Fin d → ℂ) j) * (z : Fin d → ℂ) j)
          = ((((v⁻¹ : (Fin d → ℂ)ˣ) : Fin d → ℂ) j) * ((v : Fin d → ℂ) j)) *
            (((u : Fin d → ℂ) j) * (z : Fin d → ℂ) j) := by ring
        _ = ((u : Fin d → ℂ) j) * (z : Fin d → ℂ) j := by rw [hvi, one_mul]

private theorem complexQuasitorusSmul_piComplexHom (u : (Fin d → ℂ)ˣ) (z : T.openFanSet) :
    T.complexQuasitorusSmul (T.piComplexHom u) (T.toricMk z) = T.toricMk (u • z) := by
  dsimp only [complexQuasitorusSmul]
  rw [← T.complexTorusQuotientEquiv_mk u, MulEquiv.symm_apply_apply]
  rfl

/-- The action of the complex quasitorus `ℂ^n / Q` on `ToricQuasifold T`. -/
noncomputable instance instMulActionComplexQuasitorus :
    MulAction (Multiplicative (ComplexQuasitorus T.quasilattice)) (ToricQuasifold T) where
  smul := T.complexQuasitorusSmul
  one_smul x := by
    obtain ⟨z, rfl⟩ := T.toricMk_surjective x
    change T.complexQuasitorusSmul 1 (T.toricMk z) = T.toricMk z
    rw [show (1 : Multiplicative (ComplexQuasitorus T.quasilattice)) = T.piComplexHom 1 from
      (map_one _).symm, T.complexQuasitorusSmul_piComplexHom, one_smul]
  mul_smul s t x := by
    obtain ⟨u, rfl⟩ := T.piComplexHom_surjective s
    obtain ⟨v, rfl⟩ := T.piComplexHom_surjective t
    obtain ⟨z, rfl⟩ := T.toricMk_surjective x
    change T.complexQuasitorusSmul (T.piComplexHom u * T.piComplexHom v) (T.toricMk z) =
      T.complexQuasitorusSmul (T.piComplexHom u)
        (T.complexQuasitorusSmul (T.piComplexHom v) (T.toricMk z))
    rw [← map_mul, T.complexQuasitorusSmul_piComplexHom, T.complexQuasitorusSmul_piComplexHom,
      T.complexQuasitorusSmul_piComplexHom, mul_smul]

/-- Action of `Π_ℂ(u)` on `[z] ∈ X_Σ`. -/
@[simp]
theorem piComplexHom_smul_toricMk (u : (Fin d → ℂ)ˣ) (z : T.openFanSet) :
    T.piComplexHom u • T.toricMk z = T.toricMk (u • z) :=
  T.complexQuasitorusSmul_piComplexHom u z

/-- Each element of the complex quasitorus `ℂ^n / Q` acts continuously on `ToricQuasifold T`. -/
instance instContinuousConstSMulComplexQuasitorus :
    ContinuousConstSMul (Multiplicative (ComplexQuasitorus T.quasilattice))
      (ToricQuasifold T) where
  continuous_const_smul t := by
    obtain ⟨u, rfl⟩ := T.piComplexHom_surjective t
    rw [T.isOpenQuotientMap_toricMk.isQuotientMap.continuous_iff]
    have hcomp : ((T.piComplexHom u • ·) ∘ T.toricMk) = fun z ↦ T.toricMk (u • z) :=
      funext fun z ↦ T.piComplexHom_smul_toricMk u z
    rw [hcomp]
    exact T.continuous_toricMk.comp (continuous_const_smul u)

/-! ### 2. Fixed Points and Cone Orbits -/

/-- Representative in `U_Σ` for the orbit of a cone `τ ∈ Σ`: `z_j = 0` for `j ∈ I_τ`, else `1`. -/
noncomputable def coneOrbitRep {τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ T.fan.cones) : T.openFanSet :=
  ⟨fun j ↦ if j ∈ T.indexSet τ then 0 else 1,
    T.mem_openFanSet_iff_exists_cone.mpr ⟨τ, hτ, fun j ↦ by
      by_cases hj : j ∈ T.indexSet τ <;> simp [hj]⟩⟩

/-- Coordinate value of `T.coneOrbitRep hτ`. -/
@[simp]
theorem coneOrbitRep_coe_apply {τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ T.fan.cones) (j : Fin d) :
    (T.coneOrbitRep hτ : Fin d → ℂ) j = if j ∈ T.indexSet τ then 0 else 1 := by rfl

/-- The fixed point `[z_1 : ⋯ : z_d] ∈ X_Σ` (`z_j = 0` for `j ∈ I_σ`, `z_j = 1` for `j ∉ I_σ`)
associated to a maximal cone `σ`. -/
noncomputable def fixedPoint {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : ToricQuasifold T :=
  T.toricMk (T.coneOrbitRep (mem_maximalCones_iff.mp hσ).1)

/-- Definitional unfolding of `FundamentalTriple.fixedPoint`. -/
theorem fixedPoint_def {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    T.fixedPoint hσ = T.toricMk (T.coneOrbitRep (mem_maximalCones_iff.mp hσ).1) := by rfl

/-- Every `T.fixedPoint hσ` is fixed by the complex quasitorus action. -/
@[simp]
theorem smul_fixedPoint {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (t : Multiplicative (ComplexQuasitorus T.quasilattice)) :
    t • T.fixedPoint hσ = T.fixedPoint hσ := by
  obtain ⟨u, rfl⟩ := T.piComplexHom_surjective t
  rw [fixedPoint_def, piComplexHom_smul_toricMk, toricMk_eq_iff]
  obtain ⟨Z, rfl⟩ := torusExp_surjective (Fin d) u
  let Y := extendByZero (T.indexSet σ) ((T.piRestrictedComplex hσ).symm (T.rayLinearMapComplex Z))
  let W : Fin d → ℂ := Z - Y
  have hWY : T.rayLinearMapComplex W = 0 := by
    rw [map_sub, T.rayLinearMapComplex_eq_piRestrictedComplex hσ
      (fun _ hj ↦ extendByZero_of_notMem _ hj)]
    have hY : (fun i : T.indexSet σ ↦ Y i.1) =
        (T.piRestrictedComplex hσ).symm (T.rayLinearMapComplex Z) :=
      funext fun i ↦ extendByZero_of_mem _ i.2
    rw [hY, LinearEquiv.apply_symm_apply, sub_self]
  refine ⟨torusExp W, T.mem_complexKernel_iff.mpr ⟨W, rfl, hWY ▸ AddSubgroup.zero_mem _⟩, ?_⟩
  ext j
  simp only [Pi.mul_apply, units_smul_openFanSet_coe, coneOrbitRep_coe_apply]
  by_cases hj : j ∈ T.indexSet σ
  · simp only [hj, ↓reduceIte, mul_zero]
  · simp only [hj, ↓reduceIte, mul_one, torusExp_coe_apply]
    dsimp only [W, Y, Pi.sub_apply]
    rw [extendByZero_of_notMem _ hj, sub_zero]

/-- Distinct maximal cones determine distinct fixed points. -/
theorem fixedPoint_eq_iff {σ₁ σ₂ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ₁ : σ₁ ∈ maximalCones T.fan) (hσ₂ : σ₂ ∈ maximalCones T.fan) :
    T.fixedPoint hσ₁ = T.fixedPoint hσ₂ ↔ σ₁ = σ₂ := by
  constructor
  · intro heq
    rw [fixedPoint_def, fixedPoint_def, toricMk_eq_iff] at heq
    obtain ⟨g, _, hg⟩ := heq
    refine T.indexSet_injOn_cones (mem_maximalCones_iff.mp hσ₁).1
      (mem_maximalCones_iff.mp hσ₂).1 ?_
    ext j
    have hj := congrFun hg j
    simp only [Pi.mul_apply, coneOrbitRep_coe_apply] at hj
    by_cases h1 : j ∈ T.indexSet σ₁ <;> by_cases h2 : j ∈ T.indexSet σ₂
    · simp only [h1, h2]
    · simp only [h1, h2, ↓reduceIte, mul_one] at hj
      exact absurd hj (unit_coe_apply_ne_zero g j)
    · simp only [h1, h2, ↓reduceIte, mul_zero] at hj
      exact absurd hj.symm one_ne_zero
    · simp only [h1, h2]
  · rintro rfl; rfl

/-- Characterization of the fixed points of the complex quasitorus action on `X_Σ`: they are
precisely the points `T.fixedPoint hσ` for maximal cones `σ`. -/
theorem isFixedPoint_iff {x : ToricQuasifold T} :
    (∀ t : Multiplicative (ComplexQuasitorus T.quasilattice), t • x = x) ↔
      ∃ (σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) (hσ : σ ∈ maximalCones T.fan),
        x = T.fixedPoint hσ := by
  constructor
  · intro hfix
    obtain ⟨z, rfl⟩ := T.toricMk_surjective x
    obtain ⟨σ, hσ, hzσ⟩ := T.mem_openFanSet_iff.mp z.2
    have hzero : ∀ j ∈ T.indexSet σ, (z : Fin d → ℂ) j = 0 := by
      intro j₀ hj₀
      by_contra hzj₀
      let u : (Fin d → ℂ)ˣ := torusExp (Pi.single j₀ Complex.I)
      have heq : T.toricMk (u • z) = T.toricMk z := by
        rw [← T.piComplexHom_smul_toricMk, hfix (T.piComplexHom u)]
      obtain ⟨g, hg, hgz⟩ := T.toricMk_eq_iff.mp heq
      obtain ⟨W, rfl, hWq⟩ := T.mem_complexKernel_iff.mp hg
      obtain ⟨q, _, hqW⟩ := mem_complexifyQuasilattice_iff.mp hWq
      have him_zero : T.rayLinearMap (fun j ↦ (W j).im) = 0 := by
        ext i; rw [← T.im_rayLinearMapComplex W i, ← hqW]; simp
      have him_eq : ∀ j, (z : Fin d → ℂ) j ≠ 0 →
          (W j).im = ((Pi.single j₀ Complex.I : Fin d → ℂ) j).im := fun j hzj ↦ by
        have hcoord : (torusExp W : Fin d → ℂ) j * (z : Fin d → ℂ) j =
            (torusExp (Pi.single j₀ Complex.I) : Fin d → ℂ) j * (z : Fin d → ℂ) j := by
          simpa [u, units_smul_openFanSet_coe] using congrFun hgz j
        exact im_eq_of_torusExp_coord_eq (mul_right_cancel₀ hzj hcoord)
      have hsupp : ∀ j, j ∉ T.indexSet σ → (W j).im = 0 := fun j hj ↦ by
        rw [him_eq j (T.mem_openConeSet_iff.mp hzσ j hj),
          Pi.single_eq_of_ne (by rintro rfl; exact hj hj₀), Complex.zero_im]
      rw [T.rayLinearMap_eq_piRestricted hσ hsupp] at him_zero
      have h0 : (W j₀).im = 0 :=
        congrFun ((T.piRestricted hσ).injective (him_zero.trans (map_zero _).symm)) ⟨j₀, hj₀⟩
      have h1 : (W j₀).im = 1 := by rw [him_eq j₀ hzj₀, Pi.single_eq_same, Complex.I_im]
      linarith
    refine ⟨σ, hσ, ?_⟩
    let u := unitOfForallNeZero (fun j ↦ if j ∈ T.indexSet σ then 1 else (z : Fin d → ℂ) j)
      fun j ↦ by
        by_cases hj : j ∈ T.indexSet σ
        · simp [hj]
        · simp [hj, T.mem_openConeSet_iff.mp hzσ j hj]
    have huz : u • T.coneOrbitRep (mem_maximalCones_iff.mp hσ).1 = z := by
      ext j
      simp only [units_smul_openFanSet_coe, Pi.mul_apply, coneOrbitRep_coe_apply, u,
        unitOfForallNeZero]
      by_cases hj : j ∈ T.indexSet σ
      · simp only [hj, ↓reduceIte, mul_zero, hzero j hj]
      · simp only [hj, ↓reduceIte, mul_one]
    rw [← huz, ← T.piComplexHom_smul_toricMk, ← fixedPoint_def, smul_fixedPoint]
  · rintro ⟨σ, hσ, rfl⟩ t
    exact T.smul_fixedPoint hσ t

/-- Every fixed point corresponds to a unique maximal cone `σ`. -/
theorem existsUnique_fixedPoint {x : ToricQuasifold T}
    (hx : ∀ t : Multiplicative (ComplexQuasitorus T.quasilattice), t • x = x) :
    ∃! σ, ∃ hσ : σ ∈ maximalCones T.fan, x = T.fixedPoint hσ := by
  obtain ⟨σ, hσ, rfl⟩ := T.isFixedPoint_iff.mp hx
  exact ⟨σ, ⟨hσ, rfl⟩, fun _ ⟨hτ, heq⟩ ↦ ((T.fixedPoint_eq_iff hσ hτ).mp heq).symm⟩

/-- The set of fixed points of the complex quasitorus action on `X_Σ` is finite. -/
theorem finite_fixedPoints :
    {x : ToricQuasifold T |
      ∀ t : Multiplicative (ComplexQuasitorus T.quasilattice), t • x = x}.Finite := by
  have hfin : (maximalCones T.fan).Finite :=
    T.fan.finite_cones.subset fun _ hσ ↦ (mem_maximalCones_iff.mp hσ).1
  have : Finite (maximalCones T.fan) := hfin.to_subtype
  have hrange : {x : ToricQuasifold T |
      ∀ t : Multiplicative (ComplexQuasitorus T.quasilattice), t • x = x} =
      Set.range (fun σ : maximalCones T.fan ↦ T.fixedPoint σ.2) := by
    ext x
    rw [Set.mem_ofPred_eq, T.isFixedPoint_iff]
    exact ⟨fun ⟨σ, hσ, hx⟩ ↦ ⟨⟨σ, hσ⟩, hx.symm⟩, fun ⟨⟨σ, hσ⟩, hx⟩ ↦ ⟨σ, hσ, hx.symm⟩⟩
  rw [hrange]
  exact Set.finite_range _

/-- The quasitorus orbit in `X_Σ` associated to a cone `τ ∈ Σ`. -/
noncomputable def coneOrbit (τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    Set (ToricQuasifold T) :=
  T.toricMk '' {z : T.openFanSet | ∀ j, (z : Fin d → ℂ) j = 0 ↔ j ∈ T.indexSet τ}

/-- Definitional unfolding of `FundamentalTriple.coneOrbit`. -/
theorem coneOrbit_def (τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))) :
    T.coneOrbit τ =
      T.toricMk '' {z : T.openFanSet | ∀ j, (z : Fin d → ℂ) j = 0 ↔ j ∈ T.indexSet τ} := by rfl

/-- Membership of `T.toricMk z` in `T.coneOrbit τ`. -/
@[simp]
theorem toricMk_mem_coneOrbit_iff {τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {z : T.openFanSet} :
    T.toricMk z ∈ T.coneOrbit τ ↔ ∀ j, (z : Fin d → ℂ) j = 0 ↔ j ∈ T.indexSet τ := by
  constructor
  · rintro ⟨w, hw, hwz⟩ j
    obtain ⟨g, _, hg⟩ := T.toricMk_eq_iff.mp hwz
    have hcoord := congrFun hg j
    simp only [Pi.mul_apply] at hcoord
    rw [← hw j, ← hcoord, mul_eq_zero]
    simp [unit_coe_apply_ne_zero g j]
  · exact fun hz ↦ ⟨z, hz, rfl⟩

/-- For every cone `τ ∈ Σ`, `T.coneOrbit τ` is an orbit of the complex quasitorus action. -/
theorem coneOrbit_eq_orbit {τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} (hτ : τ ∈ T.fan.cones) :
    T.coneOrbit τ =
      MulAction.orbit (Multiplicative (ComplexQuasitorus T.quasilattice))
        (T.toricMk (T.coneOrbitRep hτ)) := by
  ext x
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  rw [toricMk_mem_coneOrbit_iff, MulAction.mem_orbit_iff]
  constructor
  · intro hz
    let u := unitOfForallNeZero (fun j ↦ if j ∈ T.indexSet τ then 1 else (z : Fin d → ℂ) j)
      fun j ↦ by
        by_cases hj : j ∈ T.indexSet τ
        · simp [hj]
        · simp [hj, (hz j).not.mpr hj]
    refine ⟨T.piComplexHom u, ?_⟩
    rw [T.piComplexHom_smul_toricMk]
    congr 1; ext j
    simp only [units_smul_openFanSet_coe, Pi.mul_apply, coneOrbitRep_coe_apply, u,
      unitOfForallNeZero]
    by_cases hj : j ∈ T.indexSet τ
    · simp only [hj, ↓reduceIte, mul_zero, (hz j).mpr hj]
    · simp only [hj, ↓reduceIte, mul_one]
  · rintro ⟨t, ht⟩ j
    obtain ⟨u, rfl⟩ := T.piComplexHom_surjective t
    rw [T.piComplexHom_smul_toricMk] at ht
    have hmem : T.toricMk z ∈ T.coneOrbit τ := by
      rw [← ht, toricMk_mem_coneOrbit_iff]
      intro k
      simp only [units_smul_openFanSet_coe, Pi.mul_apply, coneOrbitRep_coe_apply, mul_eq_zero,
        unit_coe_apply_ne_zero u k, false_or]
      by_cases hk : k ∈ T.indexSet τ <;> simp [hk]
    exact (T.toricMk_mem_coneOrbit_iff.mp hmem) j

/-- The orbits `T.coneOrbit τ` (`τ ∈ Σ`) cover all of `ToricQuasifold T`. -/
theorem iUnion_coneOrbit : (⋃ τ ∈ T.fan.cones, T.coneOrbit τ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  obtain ⟨τ, hτ, hzτ⟩ := T.mem_openFanSet_iff_exists_cone.mp z.2
  exact ⟨τ, hτ, T.toricMk_mem_coneOrbit_iff.mpr hzτ⟩

/-- The orbits `T.coneOrbit τ` (`τ ∈ Σ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_coneOrbit : T.fan.cones.PairwiseDisjoint T.coneOrbit := by
  intro τ₁ hτ₁ τ₂ hτ₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  rw [toricMk_mem_coneOrbit_iff] at hx₁ hx₂
  refine T.indexSet_injOn_cones hτ₁ hτ₂ ?_
  ext j
  exact (hx₁ j).symm.trans (hx₂ j)

/-- The orbit `T.coneOrbit ⊥` corresponding to the zero cone is open in `ToricQuasifold T`. -/
theorem isOpen_coneOrbit_bot : IsOpen (T.coneOrbit ⊥) := by
  rw [coneOrbit_def]
  refine T.isOpenMap_toricMk _ ?_
  have heq : {z : T.openFanSet | ∀ j, (z : Fin d → ℂ) j = 0 ↔ j ∈ T.indexSet ⊥} =
      Subtype.val ⁻¹' (⋂ j : Fin d, {z : Fin d → ℂ | z j ≠ 0}) := by
    ext z; simp
  rw [heq]
  exact (isOpen_iInter_of_finite fun j ↦
    isOpen_compl_singleton.preimage (continuous_apply j)).preimage continuous_subtype_val

/-- The orbit `T.coneOrbit ⊥` corresponding to the zero cone is dense in `ToricQuasifold T`. -/
theorem dense_coneOrbit_bot : Dense (T.coneOrbit ⊥) := by
  classical
  intro x
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  let seq : ℕ → Fin d → ℂ := fun k j ↦
    if (z : Fin d → ℂ) j = 0 then ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) else (z : Fin d → ℂ) j
  have hseq_ne : ∀ k j, seq k j ≠ 0 := fun k j ↦ by
    dsimp [seq]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · assumption
  let seqU : ℕ → T.openFanSet := fun k ↦ ⟨seq k, T.mem_openFanSet_of_forall_ne_zero (hseq_ne k)⟩
  have htendU : Filter.Tendsto seqU Filter.atTop (nhds z) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    dsimp [seqU, seq]
    by_cases hj : (z : Fin d → ℂ) j = 0
    · simp only [hj, ↓reduceIte]
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp h0
    · simp only [hj, ↓reduceIte]
      exact tendsto_const_nhds
  refine mem_closure_of_tendsto ((T.continuous_toricMk.tendsto z).comp htendU)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def]
  rw [toricMk_mem_coneOrbit_iff]
  intro j; simp [seqU, hseq_ne k j]

end FundamentalTriple

end ToricQuasifoldConstruction

end Papers.arxiv_2212_11104
