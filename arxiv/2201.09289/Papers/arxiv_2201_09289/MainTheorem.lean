module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09289.FibreBounds
public import Papers.arxiv_2201_09289.MonodromySign
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
import TauCeti.Analysis.Complex.RiemannSurface.Differential.FiniteDimensional
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.FiniteDimensional
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Triangulation.Puncture
import TauCeti.Topology.Triangulable.FiniteCWType

/-!
# Canonical Divisor Degree, Topological Genus, and Main Theorem

Connects the canonical divisor degree on a compact connected Hausdorff Riemann surface `X`
carrying at least two linearly independent holomorphic `1`-forms to its topological genus
`g = TauCeti.surfaceGenus X` unconditionally under standard Lean axioms, and deduces the full
statement of Theorem 1.1 of `arXiv:2201.09289`.

1. **Existence of a nonconstant meromorphic map to `ℙ¹`**: given `2 ≤ dim_ℂ H^{1,0}(X)`, taking
   two linearly independent holomorphic `1`-forms `η₁, η₂` and applying the injective `ℂ`-linear
   ratio map `OneForm.ratioLinearMap` yields a nonconstant meromorphic function and hence a finite
   holomorphic map `φ : FiniteHolomorphicMap X (OnePoint ℂ)`.
2. **Euler characteristic and `surfaceGenus`**: Morse theory (`FiniteCWType.of_isManifold`) gives
   `FiniteCWType X`, the complex orientation gives `χ(X) = 2 - b₁(X)`, triangulability of `ℙ¹`
   and topological Riemann–Hurwitz give `χ(X) = 2 deg(φ) - R(φ)`, and `even_ramificationDegree_aux`
   shows `R(φ)` is even; hence `b₁(X) = 2 * surfaceGenus X` and `χ(X) = 2 - 2 * surfaceGenus X`.
3. **Canonical divisor degree**: analytic Riemann–Hurwitz gives
   `deg K = -2 deg(φ) + R(φ) = -χ(X) = 2 * surfaceGenus X - 2` for every canonical divisor `K` of
   `X`, in particular for `div(f^*(ω))` of any `m = (f, ω) ∈ \mathcal{F}^\bullet(X)`.
4. **Main Theorem (Theorem 1.1 of `arXiv:2201.09289`)**: combines
   `theorem_part_i_of_canonicalDegree` with
   `degree_divisor_pullback_eq_two_mul_surfaceGenus_sub_two` to yield
   `# EquivFibre₁ m ≤ (2g - 2).choose d * (2g - 1) ^ (d - 1)` alongside assertion `(ii)`.

## Main declarations

* `Papers.«arxiv-2201.09289».exists_finiteHolomorphicMap_onePoint`: existence of a finite
  holomorphic map `X → OnePoint ℂ` when `2 ≤ dim_ℂ H^{1,0}(X)`.
* `Papers.«arxiv-2201.09289».degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two`:
  `WeilDivisor.degree K = 2 * (TauCeti.surfaceGenus X : ℤ) - 2` for any canonical divisor `K` on
  a compact connected Hausdorff Riemann surface `X` with `2 ≤ dim_ℂ H^{1,0}(X)`.
* `Papers.«arxiv-2201.09289».two_le_surfaceGenus_of_two_le_finrank_holomorphicOneForms`:
  `2 ≤ TauCeti.surfaceGenus X` whenever `2 ≤ dim_ℂ H^{1,0}(X)`.
* `Papers.«arxiv-2201.09289».degree_divisor_pullback_eq_two_mul_surfaceGenus_sub_two`:
  `WeilDivisor.degree (m.form.pullback m.map).divisor = 2 * (TauCeti.surfaceGenus X : ℤ) - 2`.
* `Papers.«arxiv-2201.09289».theorem_part_i`: Theorem 1.1 `(i)` in terms of `g = surfaceGenus X`.
* `Papers.«arxiv-2201.09289».theorem_main`: combined Theorem 1.1 `(i)` and `(ii)` of
  `arXiv:2201.09289`.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Section 1.3, Theorem 1.1
  (`\label{theorem}`).
-/

public section

open AlgebraicTopology CategoryTheory Filter Function Module Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace Papers.arxiv_2201_09289

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

/-! ### 1. Nonconstant Meromorphic Map to `ℙ¹` -/

section NonconstantSphereMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X]

/-- If `2 ≤ dim_ℂ H^{1,0}(X)`, then `X` admits a finite holomorphic map to the Riemann sphere
`OnePoint ℂ`, obtained from two linearly independent holomorphic `1`-forms via
`OneForm.ratioLinearMap`. -/
theorem exists_finiteHolomorphicMap_onePoint
    (hgen : 2 ≤ Module.finrank ℂ (holomorphicOneForms X)) :
    Nonempty (FiniteHolomorphicMap X (OnePoint ℂ)) := by
  obtain ⟨η₁, η₂, hli⟩ : ∃ η₁ η₂ : holomorphicOneForms X,
      LinearIndependent ℂ ![η₁, η₂] := by
    let b := Module.finBasis ℂ (holomorphicOneForms X)
    let e : Fin 2 ↪ Fin (Module.finrank ℂ (holomorphicOneForms X)) :=
      ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hgen⟩, fun i j hij ↦
        Fin.ext (congrArg (Fin.val (n := Module.finrank ℂ (holomorphicOneForms X))) hij)⟩
    have hli' : LinearIndependent ℂ (b ∘ e) := b.linearIndependent.comp e e.injective
    refine ⟨b (e 0), b (e 1), ?_⟩
    convert hli' using 1
    ext i
    fin_cases i <;> rfl
  have hη₁_ne : η₁ ≠ 0 := hli.ne_zero 0
  have hη₂_ne : η₂.1 ≠ 0 := fun h0 ↦ hli.ne_zero 1 (Subtype.ext h0)
  have hmer₂ : ∀ x, η₂.1.MeromorphicAt x := OneForm.meromorphicAt_of_mem_holomorphicOneForms η₂.2
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hord₂ : η₂.1.order x₀ ≠ ⊤ := fun htop ↦
    hη₂_ne ((OneForm.order_eq_top_iff_eq_zero (mem_holomorphicOneForms.1 η₂.2) x₀).1 htop)
  let L := OneForm.ratioLinearMap η₂.1 hmer₂
  have hL_inj : Injective L := OneForm.ratioLinearMap_injective η₂.1 hmer₂ hord₂
  have hex : ∃ f : MeromorphicFunction X,
      f ∉ Set.range (algebraMap ℂ (MeromorphicFunction X)) := by
    by_contra hall
    push Not at hall
    obtain ⟨c₁, hc₁⟩ := hall (L η₁)
    obtain ⟨c₂, hc₂⟩ := hall (L η₂)
    have hker : L (c₂ • η₁ + (-c₁) • η₂) = 0 := by
      rw [map_add, map_smul, map_smul, ← hc₁, ← hc₂, Algebra.smul_def, Algebra.smul_def,
        ← map_mul, ← map_mul, ← map_add]
      have h0 : c₂ * c₁ + (-c₁) * c₂ = 0 := by ring
      rw [h0, map_zero]
    have hlin : c₂ • η₁ + (-c₁) • η₂ = 0 := hL_inj (hker.trans (map_zero L).symm)
    have hcoeff := Fintype.linearIndependent_iff.1 hli ![c₂, -c₁]
      (by simpa [Fin.sum_univ_two] using hlin)
    have hc₁0 : c₁ = 0 := by
      have h1 : -c₁ = 0 := hcoeff 1
      exact neg_eq_zero.1 h1
    rw [hc₁0, map_zero] at hc₁
    exact hη₁_ne (hL_inj (hc₁.symm.trans (map_zero L).symm))
  obtain ⟨f, hf⟩ := hex
  exact ⟨FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable
    (MeromorphicFunction.exists_apply_ne_of_notMem_range_algebraMap hf)⟩

end NonconstantSphereMap

/-! ### 2. Canonical Divisor Degree and Topological Genus -/

section CanonicalDegreeGenus

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

private theorem isTriangulable_onePoint_complex : IsTriangulable.{0} (OnePoint ℂ) :=
  (((AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere 2).trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
      (by rw [Complex.finrank_real_complex, Fintype.card_fin])).symm).isTriangulable_iff).mp
    (AbstractSimplicialComplex.isTriangulable_realization _)

/-- For any finite holomorphic map `φ : X → OnePoint ℂ` from a compact connected Hausdorff
Riemann surface `X`, the topological Euler characteristic satisfies
`χ(X) = 2 * deg(φ) - R(φ) = 2 - 2 * surfaceGenus X`. -/
private theorem eulerChar_eq_two_sub_two_mul_surfaceGenus_of_sphereMap
    (φ : FiniteHolomorphicMap X (OnePoint ℂ)) :
    let _ : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X :=
      (inferInstance : IsManifold 𝓘(ℂ) 1 X).restrictScalars_of_ne_zero (∞ : ℕ∞ω) (by simp)
    let _ : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := X)
    eulerChar X = 2 - 2 * (TauCeti.surfaceGenus X : ℤ) ∧
      eulerChar X = 2 * (degree φ : ℤ) - (ramificationDegree φ : ℤ) := by
  have : IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 X).restrictScalars_of_ne_zero (∞ : ℕ∞ω) (by simp)
  have : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := X)
  have : IsManifold 𝓘(ℝ, ℂ) 2 (OnePoint ℂ) :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ)).restrictScalars_of_ne_zero 2 (by simp)
  have : FiniteCWType (OnePoint ℂ) := isTriangulable_onePoint_complex.finiteCWType
  have : FiniteCWType ↥φ.branchValuesᶜ :=
    φ.finite_branchValues.finiteCWType_compl_of_isTriangulable (E := ℂ)
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      isTriangulable_onePoint_complex
  have hχ_sphere : eulerChar (OnePoint ℂ) = 2 := by
    rw [eulerChar_onePoint, Complex.finrank_real_complex]
    norm_num
  have hrh : eulerChar X = 2 * (degree φ : ℤ) - (ramificationDegree φ : ℤ) := by
    have h := φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
    rw [hχ_sphere] at h
    linarith
  have ho : HomologicalOrientation X ℂ 2 :=
    ((complexManifoldOrientation ℂ X).reindex
      (finCongr (by rw [finrank_self]))).toHomologicalOrientation Complex.finrank_real_complex
  have hb₁ : eulerChar X = 2 - (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X)) : ℤ) :=
    ho.eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex
  have heven_ram : Even (ramificationDegree φ) := even_ramificationDegree_aux φ
  obtain ⟨k, hk⟩ := heven_ram
  have heven_b₁ : Even (finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of X))) := by
    have hrel : (finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X)) : ℤ) = 2 + (ramificationDegree φ : ℤ) - 2 * (degree φ : ℤ) := by
      linarith
    have hcast : (ramificationDegree φ : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
    rw [hcast] at hrel
    have hmod : ((finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X)) : ℤ) % 2) = 0 := by omega
    rw [Nat.even_iff]
    omega
  obtain ⟨g, hg⟩ := heven_b₁
  have hgenus : TauCeti.surfaceGenus X = g := by
    rw [TauCeti.surfaceGenus_def, hg]
    omega
  refine ⟨?_, hrh⟩
  rw [hb₁, hg, hgenus]
  push_cast
  ring

/-- **Canonical divisor degree equals `2g - 2`:** For any compact connected Hausdorff Riemann
surface `X` with `2 ≤ dim_ℂ H^{1,0}(X)`, every canonical divisor `K` of `X` has degree
`2 * surfaceGenus X - 2`. -/
theorem degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two
    (hgen : 2 ≤ Module.finrank ℂ (holomorphicOneForms X))
    {K : WeilDivisor X} (hK : IsCanonicalDivisor K) :
    WeilDivisor.degree K = 2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  obtain ⟨φ⟩ := exists_finiteHolomorphicMap_onePoint hgen
  have hdegK := hK.degree_eq_neg_two_mul_degree_add_ramificationDegree φ
  obtain ⟨hχ₁, hχ₂⟩ := eulerChar_eq_two_sub_two_mul_surfaceGenus_of_sphereMap φ
  linarith

/-- If `2 ≤ dim_ℂ H^{1,0}(X)`, then `2 ≤ TauCeti.surfaceGenus X`. -/
theorem two_le_surfaceGenus_of_two_le_finrank_holomorphicOneForms
    (hgen : 2 ≤ Module.finrank ℂ (holomorphicOneForms X)) :
    2 ≤ TauCeti.surfaceGenus X := by
  have hpos : 0 < Module.finrank ℂ (holomorphicOneForms X) := by omega
  have hnt : Nontrivial (holomorphicOneForms X) := Module.finrank_pos_iff.1 hpos
  obtain ⟨η, hηne⟩ := exists_ne (0 : holomorphicOneForms X)
  have hη_ne0 : η.1 ≠ 0 := fun h ↦ hηne (Subtype.ext h)
  have hmer : ∀ x, η.1.MeromorphicAt x := OneForm.meromorphicAt_of_mem_holomorphicOneForms η.2
  have hord : ∀ x, η.1.order x ≠ ⊤ := fun x htop ↦
    hη_ne0 ((OneForm.order_eq_top_iff_eq_zero (mem_holomorphicOneForms.1 η.2) x).1 htop)
  have hcan : IsCanonicalDivisor η.1.divisor := isCanonicalDivisor_divisor hmer hord
  have hdeg := degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two hgen hcan
  have heq := (holomorphicOneFormsEquivDivisorSections η.1 hmer hord).finrank_eq
  have hle := divisorSections.finrank_le_one_add_sum_toNat η.1.divisor
  have hnn : 0 ≤ η.1.divisor := OneForm.divisor_nonneg (mem_holomorphicOneForms.1 η.2)
  have hsum : ((∑ x ∈ η.1.divisor.support, (η.1.divisor x).toNat : ℕ) : ℤ) =
      WeilDivisor.degree η.1.divisor := by
    rw [WeilDivisor.degree_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hnn x)
  omega

/-- For any `m = (f, ω)` in `MarkedMap₁ X`, the pullback divisor `div(f^*(ω))` has degree
`2 * surfaceGenus X - 2`. -/
theorem degree_divisor_pullback_eq_two_mul_surfaceGenus_sub_two (m : MarkedMap₁ X) :
    WeilDivisor.degree (m.form.pullback m.map).divisor =
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 := by
  have hgen : 2 ≤ Module.finrank ℂ (holomorphicOneForms X) :=
    m.toSurjectiveRiemannMap.two_le_finrank_source
  have hhol := pullback_mem_holomorphicOneForms m
  have hmer : ∀ x, (m.form.pullback m.map).MeromorphicAt x :=
    OneForm.meromorphicAt_of_mem_holomorphicOneForms hhol
  have hord : ∀ x, (m.form.pullback m.map).order x ≠ ⊤ := fun x htop ↦
    pullback_ne_zero m
      ((OneForm.order_eq_top_iff_eq_zero (mem_holomorphicOneForms.1 hhol) x).1 htop)
  exact degree_canonicalDivisor_eq_two_mul_surfaceGenus_sub_two hgen
    (isCanonicalDivisor_divisor hmer hord)

end CanonicalDegreeGenus

/-! ### 3. Main Fibre Cardinality Bounds -/

section MainTheorem

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- For any singly marked holomorphic map `m = (f, ω)` on a compact connected Hausdorff Riemann
surface `X` of topological genus `g = TauCeti.surfaceGenus X` and map degree `d = deg(f)`, the
classifying fibre `EquivFibre₁ m` containing `[(f, ω)]` is finite and has cardinality at most
`(2g - 2).choose d * (2g - 1) ^ (d - 1)`. -/
theorem theorem_part_i (m : MarkedMap₁ X) :
    Finite (EquivFibre₁ m) ∧
      Nat.card (EquivFibre₁ m) ≤
        (2 * TauCeti.surfaceGenus X - 2).choose (degree m.map) *
          (2 * TauCeti.surfaceGenus X - 1) ^ (degree m.map - 1) := by
  have hgen : 2 ≤ TauCeti.surfaceGenus X :=
    two_le_surfaceGenus_of_two_le_finrank_holomorphicOneForms
      m.toSurjectiveRiemannMap.two_le_finrank_source
  have hdeg : WeilDivisor.degree (m.form.pullback m.map).divisor =
      2 * (TauCeti.surfaceGenus X : ℤ) - 2 :=
    degree_divisor_pullback_eq_two_mul_surfaceGenus_sub_two m
  have htoNat : (WeilDivisor.degree (m.form.pullback m.map).divisor).toNat =
      2 * TauCeti.surfaceGenus X - 2 := by omega
  have hsucc : 2 * TauCeti.surfaceGenus X - 2 + 1 = 2 * TauCeti.surfaceGenus X - 1 := by omega
  have hbound := theorem_part_i_of_canonicalDegree m
  rw [htoNat, hsucc] at hbound
  exact hbound

/-- For any doubly marked holomorphic map `m = (f, ω, y)` on a compact connected Hausdorff Riemann
surface `X` with topological genus `g = TauCeti.surfaceGenus X`, map degree `d = deg(f)`, and
vanishing order `n = ord_y(ω)`:
1. the classifying fibre `EquivFibre₁ m.toMarkedMap₁` containing `[(f, ω)]` is finite and has
   cardinality at most `(2g - 2).choose d * (2g - 1) ^ (d - 1)`;
2. the classifying fibre `EquivFibre₂ m` containing `[(f, ω, y)]` is finite and has cardinality at
   most `(n + 1) ^ (d - 1)`. -/
theorem theorem_main (m : MarkedMap₂ X) :
    (Finite (EquivFibre₁ m.toMarkedMap₁) ∧
      Nat.card (EquivFibre₁ m.toMarkedMap₁) ≤
        (2 * TauCeti.surfaceGenus X - 2).choose (degree m.map) *
          (2 * TauCeti.surfaceGenus X - 1) ^ (degree m.map - 1)) ∧
      (Finite (EquivFibre₂ m) ∧
        Nat.card (EquivFibre₂ m) ≤ (m.vanishingOrder + 1) ^ (degree m.map - 1)) :=
  ⟨theorem_part_i m.toMarkedMap₁, theorem_part_ii m⟩

end MainTheorem

end Papers.arxiv_2201_09289

end
