module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.Convex.Deriv

/-!
# Spherical Potentials, Universal Minima, and Stiff and Sharp Spherical Designs

Foundational definitions, concrete potential benchmarks, symmetrization upgrades, and orthogonal
invariance for discrete potentials and spherical designs on the unit sphere in $\mathbb{R}^D$,
formalizing the framework of Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class
of Spherical Designs* (`arXiv:2212.04594`):

1. **Ambient Euclidean unit sphere and antipodal configurations**:
   `EuclideanSphere`, the chordal-inner-product identity $\|x - y\|^2 = 2 - 2\langle x, y\rangle$,
   inner-product and squared-distance range bounds, and `antipodalPoint` / `antipodalConfig`.
2. **Potential functions, completely monotone potentials, and concrete benchmarks**:
   `IsPotentialFunction`, `IsCompletelyMonotonePotential`, convexity of even-order derivatives and
   concavity of odd-order derivatives, concrete intended-domain potentials (`rieszPotential`,
   `gaussianPotential`, `logPotential`) with strict even-derivative convexity and strict
   odd-derivative concavity, discrete potentials (`sphericalPotential`, `minPotential`,
   `innerPotential`), and `IsUniversalMinimum`.
3. **Dot-product sets, dual configurations, finite-set spherical designs, and orthogonal
   invariance**:
   `dotProductSet`, `dualConfig`, `offDiagDotProducts`, `IsSphericalDesignSet` (bridged at
   $D = d + 1$ to `Quadrature.IsSphericalDesign`, together with antipodal preservation and the
   disjoint-antipodal parity upgrade from $(2k)$ to $(2k + 1)$), `IsStiffConfig`, `IsSharpConfig`,
   `IsStronglySharpConfig`, and invariance under orthogonal transformations
   `EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `Papers.arxiv_2212_04594.EuclideanSphere`,
  `Papers.arxiv_2212_04594.norm_sub_sq_euclideanSphere`,
  `Papers.arxiv_2212_04594.antipodalPoint`, `Papers.arxiv_2212_04594.antipodalConfig`.
* `Papers.arxiv_2212_04594.IsPotentialFunction`,
  `Papers.arxiv_2212_04594.IsCompletelyMonotonePotential`,
  `Papers.arxiv_2212_04594.rieszPotential`, `Papers.arxiv_2212_04594.gaussianPotential`,
  `Papers.arxiv_2212_04594.logPotential`, `Papers.arxiv_2212_04594.sphericalPotential`,
  `Papers.arxiv_2212_04594.minPotential`, `Papers.arxiv_2212_04594.innerPotential`,
  `Papers.arxiv_2212_04594.IsUniversalMinimum`.
* `Papers.arxiv_2212_04594.dotProductSet`, `Papers.arxiv_2212_04594.dualConfig`,
  `Papers.arxiv_2212_04594.offDiagDotProducts`,
  `Papers.arxiv_2212_04594.IsSphericalDesignSet`,
  `Papers.arxiv_2212_04594.IsSphericalDesignSet.union_antipodalConfig`,
  `Papers.arxiv_2212_04594.IsStiffConfig`, `Papers.arxiv_2212_04594.IsSharpConfig`,
  `Papers.arxiv_2212_04594.IsStronglySharpConfig`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 1 (, equations `\eqref{p_s}` and `\eqref{min}`):
    `EuclideanSphere`, `IsPotentialFunction`, `sphericalPotential`, `minPotential`.
  - Section 2 (, equation `\eqref{Rafailov}` and equation `\eqref{design}`):
    `IsCompletelyMonotonePotential`, `IsCompletelyMonotonePotential.convexOn_iteratedDeriv_even`,
    `IsCompletelyMonotonePotential.concaveOn_iteratedDeriv_odd`, `rieszPotential`,
    `gaussianPotential`, `logPotential`, `IsSphericalDesignSet`,
    `isSphericalDesignSet_iff_isSphericalDesign`.
  - Section 3: `IsUniversalMinimum`.
  - Section 4 (, Definitions  and ):
    `dotProductSet`, `dualConfig`, `offDiagDotProducts`, `IsStiffConfig`, `IsSharpConfig`,
    `IsStronglySharpConfig`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Filter Finset MeasureTheory Metric MvPolynomial Quadrature Set TauCeti TauCeti.Probability
open scoped InnerProductSpace Topology

/-! ### 1. Ambient Euclidean Unit Sphere, Chordal Identities, and Antipodal Configurations -/

/-- The unit sphere in $\mathbb{R}^D = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,D)$. For
$D = d + 1$, `EuclideanSphere (d + 1)` is definitionally equal to `Quadrature.UnitSphere d`. -/
abbrev EuclideanSphere (D : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1

/-- Squared Euclidean chordal distance on the unit sphere equals $2 - 2\langle x, y\rangle$. -/
theorem norm_sub_sq_euclideanSphere {D : ℕ} (x y : EuclideanSphere D) :
    ‖(x : EuclideanSpace ℝ (Fin D)) - (y : EuclideanSpace ℝ (Fin D))‖ ^ 2 =
      2 - 2 * ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ := by
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]; ring

/-- The inner product of any two points on `EuclideanSphere D` lies in $[-1, 1]$. -/
theorem inner_mem_Icc {D : ℕ} (x y : EuclideanSphere D) :
    ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ((abs_real_inner_le_norm _ _).trans_eq ?_)
  rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, mul_one]

/-- Squared Euclidean distance between any two points on `EuclideanSphere D` lies in $[0, 4]$. -/
theorem norm_sub_sq_mem_Icc {D : ℕ} (x y : EuclideanSphere D) :
    ‖(x : EuclideanSpace ℝ (Fin D)) - (y : EuclideanSpace ℝ (Fin D))‖ ^ 2 ∈ Set.Icc (0 : ℝ) 4 := by
  have hxy := inner_mem_Icc x y
  rw [norm_sub_sq_euclideanSphere]; exact ⟨by linarith [hxy.2], by linarith [hxy.1]⟩

/-- Two unit vectors on `EuclideanSphere D` have inner product $1$ iff they are equal. -/
theorem inner_eq_one_iff {D : ℕ} (x y : EuclideanSphere D) :
    ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq : ‖(x : EuclideanSpace ℝ (Fin D)) - (y : EuclideanSpace ℝ (Fin D))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_euclideanSphere, h]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  · rintro rfl; rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

/-- Two unit vectors on `EuclideanSphere D` have inner product $-1$ iff they are negatives. -/
theorem inner_eq_neg_one_iff {D : ℕ} (x y : EuclideanSphere D) :
    ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ = -1 ↔ x = -y := by
  have hneg := inner_eq_one_iff x (-y)
  have hcoe : ((-y : EuclideanSphere D) : EuclideanSpace ℝ (Fin D)) =
      -(y : EuclideanSpace ℝ (Fin D)) := rfl
  rwa [hcoe, inner_neg_right, neg_eq_iff_eq_neg] at hneg

/-- The antipodal point $-x$ of $x \in S^{D-1}$. -/
def antipodalPoint {D : ℕ} (x : EuclideanSphere D) : EuclideanSphere D := -x
theorem antipodalPoint_def {D : ℕ} (x : EuclideanSphere D) : antipodalPoint x = -x := by rfl

@[simp, grind =]
theorem coe_antipodalPoint {D : ℕ} (x : EuclideanSphere D) :
    (antipodalPoint x : EuclideanSpace ℝ (Fin D)) = -(x : EuclideanSpace ℝ (Fin D)) := by rfl

@[simp, grind =]
theorem antipodalPoint_antipodalPoint {D : ℕ} (x : EuclideanSphere D) :
    antipodalPoint (antipodalPoint x) = x := by ext; simp

/-- `antipodalPoint` is injective. -/
theorem antipodalPoint_injective {D : ℕ} : Function.Injective (antipodalPoint (D := D)) :=
  Function.Involutive.injective antipodalPoint_antipodalPoint

/-- Two unit vectors have inner product $-1$ iff one is the `antipodalPoint` of the other. -/
theorem inner_eq_neg_one_iff_antipodalPoint {D : ℕ} (x y : EuclideanSphere D) :
    ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ = -1 ↔
      x = antipodalPoint y := by rw [antipodalPoint_def]; exact inner_eq_neg_one_iff x y

/-- The antipodal configuration $-\omega = \{-x : x \in \omega\}$ on `EuclideanSphere D`. -/
def antipodalConfig {D : ℕ} (ω : Finset (EuclideanSphere D)) : Finset (EuclideanSphere D) :=
  ω.map ⟨antipodalPoint, antipodalPoint_injective⟩
theorem antipodalConfig_def {D : ℕ} (ω : Finset (EuclideanSphere D)) :
    antipodalConfig ω = ω.map ⟨antipodalPoint, antipodalPoint_injective⟩ := by rfl

@[simp, grind =]
theorem mem_antipodalConfig {D : ℕ} {ω : Finset (EuclideanSphere D)} {x : EuclideanSphere D} :
    x ∈ antipodalConfig ω ↔ antipodalPoint x ∈ ω := by
  rw [antipodalConfig_def, Finset.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by simpa [← h] using hy,
    fun hx ↦ ⟨antipodalPoint x, hx, antipodalPoint_antipodalPoint x⟩⟩

@[simp, grind =]
theorem card_antipodalConfig {D : ℕ} (ω : Finset (EuclideanSphere D)) :
    (antipodalConfig ω).card = ω.card := by rw [antipodalConfig_def, card_map]

@[simp, grind =]
theorem antipodalConfig_antipodalConfig {D : ℕ} (ω : Finset (EuclideanSphere D)) :
    antipodalConfig (antipodalConfig ω) = ω := by ext x; simp

/-- Summing a function over `antipodalConfig ω` reindexes via `antipodalPoint`. -/
theorem sum_antipodalConfig {D : ℕ} {β : Type*} [AddCommMonoid β]
    (ω : Finset (EuclideanSphere D)) (g : EuclideanSphere D → β) :
    ∑ x ∈ antipodalConfig ω, g x = ∑ x ∈ ω, g (antipodalPoint x) := by
  rw [antipodalConfig_def, sum_map]; rfl

/-! ### 2. Potential Functions, Completely Monotone Potentials, Benchmarks, and Minima -/

/-- A function $f : \mathbb{R} \to [-\infty, \infty]$ is a **potential function** on $[0, 4]$ if
$f(0) > -\infty$, $f$ is finite and continuous on $(0, 4]$, and $\lim_{t \to 0^+} f(t) = f(0)$. -/
def IsPotentialFunction (f : ℝ → EReal) : Prop :=
  f 0 ≠ ⊥ ∧ (∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
    ContinuousOn f (Set.Ioc (0 : ℝ) 4) ∧ Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))
theorem isPotentialFunction_def (f : ℝ → EReal) :
    IsPotentialFunction f = (f 0 ≠ ⊥ ∧ (∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
      ContinuousOn f (Set.Ioc (0 : ℝ) 4) ∧
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))) := by rfl
@[grind =] theorem isPotentialFunction_iff (f : ℝ → EReal) :
    IsPotentialFunction f ↔ f 0 ≠ ⊥ ∧ (∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
      ContinuousOn f (Set.Ioc (0 : ℝ) 4) ∧
      Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by rfl

/-- Every potential function never takes the value $-\infty$ on $[0, 4]$. -/
theorem IsPotentialFunction.ne_bot_of_mem_Icc {f : ℝ → EReal} (hf : IsPotentialFunction f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) : f t ≠ ⊥ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hf.1
  · exact (hf.2.1 t ⟨ht_pos, ht.2⟩).1

/-- On $(0, 4]$, a potential function coincides with the `EReal` coercion of its `toReal`. -/
theorem IsPotentialFunction.coe_toReal_of_mem_Ioc {f : ℝ → EReal} (hf : IsPotentialFunction f)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 4) : ((f t).toReal : EReal) = f t :=
  EReal.coe_toReal (hf.2.1 t ht).2 (hf.2.1 t ht).1

/-- For a potential function $f$, `t ↦ (f t).toReal` is continuous on $(0, 4]$. -/
theorem IsPotentialFunction.continuousOn_toReal_Ioc {f : ℝ → EReal} (hf : IsPotentialFunction f) :
    ContinuousOn (fun t ↦ (f t).toReal) (Set.Ioc (0 : ℝ) 4) := fun t ht ↦
  (EReal.tendsto_toReal (hf.2.1 t ht).2 (hf.2.1 t ht).1).comp (hf.2.2.1 t ht)

/-- For a potential function $f$, `t ↦ (f t).toReal` is continuous on $(0, 4)$. -/
theorem IsPotentialFunction.continuousOn_toReal_Ioo {f : ℝ → EReal} (hf : IsPotentialFunction f) :
    ContinuousOn (fun t ↦ (f t).toReal) (Set.Ioo (0 : ℝ) 4) :=
  hf.continuousOn_toReal_Ioc.mono Set.Ioo_subset_Ioc_self

private lemma continuous_coe_real_ereal : Continuous (fun x : ℝ ↦ (x : EReal)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ EReal.tendsto_coe.mpr continuousAt_id

/-- A potential function is **completely monotone** if its real restriction on $(0, 4)$ is smooth
and satisfies $(-1)^k f^{(k)}(t) \ge 0$ for all $k \in \mathbb{N}$ and $t \in (0, 4)$. -/
def IsCompletelyMonotonePotential (f : ℝ → EReal) : Prop :=
  IsPotentialFunction f ∧ ContDiffOn ℝ ⊤ (fun t ↦ (f t).toReal) (Set.Ioo (0 : ℝ) 4) ∧
    ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4,
      0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (f u).toReal) t
theorem isCompletelyMonotonePotential_def (f : ℝ → EReal) :
    IsCompletelyMonotonePotential f =
      (IsPotentialFunction f ∧ ContDiffOn ℝ ⊤ (fun t ↦ (f t).toReal) (Set.Ioo (0 : ℝ) 4) ∧
        ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4,
          0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (f u).toReal) t) := by rfl
@[grind =] theorem isCompletelyMonotonePotential_iff (f : ℝ → EReal) :
    IsCompletelyMonotonePotential f ↔
      IsPotentialFunction f ∧ ContDiffOn ℝ ⊤ (fun t ↦ (f t).toReal) (Set.Ioo (0 : ℝ) 4) ∧
        ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4,
          0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (f u).toReal) t := by rfl

/-- Underlying `IsPotentialFunction` of a completely monotone potential. -/
theorem IsCompletelyMonotonePotential.isPotentialFunction {f : ℝ → EReal}
    (hf : IsCompletelyMonotonePotential f) : IsPotentialFunction f := hf.1

private lemma contDiffOn_iteratedDeriv_Ioo {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioo (0 : ℝ) 4)) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k g) (Set.Ioo (0 : ℝ) 4) := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioo le_top

private lemma neg_one_pow_two_mul_add_two (j : ℕ) : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
  rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; norm_num
private lemma neg_one_pow_two_mul_add_three (j : ℕ) : (-1 : ℝ) ^ (2 * j + 3) = -1 := by
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring, pow_add, pow_mul]; norm_num

/-- Every iterated derivative of `t ↦ (f t).toReal` of a completely monotone potential is
differentiable on $(0, 4)$. -/
theorem IsCompletelyMonotonePotential.differentiableOn_iteratedDeriv {f : ℝ → EReal}
    (hf : IsCompletelyMonotonePotential f) (k : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Set.Ioo (0 : ℝ) 4) :=
  (contDiffOn_iteratedDeriv_Ioo hf.2.1 k).differentiableOn (by simp)

/-- Even-order iterated derivatives $f^{(2j)}$ of a completely monotone potential are convex on
$(0, 4)$. -/
theorem IsCompletelyMonotonePotential.convexOn_iteratedDeriv_even {f : ℝ → EReal}
    (hf : IsCompletelyMonotonePotential f) (j : ℕ) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 4) (iteratedDeriv (2 * j) (fun u ↦ (f u).toReal)) := by
  have hd0 := hf.differentiableOn_iteratedDeriv (2 * j)
  have hd1 : DifferentiableOn ℝ (deriv (iteratedDeriv (2 * j) (fun u ↦ (f u).toReal)))
      (Set.Ioo (0 : ℝ) 4) := by
    rw [← iteratedDeriv_succ]; exact hf.differentiableOn_iteratedDeriv (2 * j + 1)
  refine convexOn_of_deriv2_nonneg (convex_Ioo 0 4) hd0.continuousOn
    (by rwa [interior_Ioo]) (by rwa [interior_Ioo]) fun t ht ↦ ?_
  rw [interior_Ioo] at ht; have hsign := hf.2.2 (2 * j + 2) t ht
  rw [neg_one_pow_two_mul_add_two, one_mul] at hsign
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    ← iteratedDeriv_succ] using hsign

/-- Odd-order iterated derivatives $f^{(2j+1)}$ of a completely monotone potential are concave on
$(0, 4)$. -/
theorem IsCompletelyMonotonePotential.concaveOn_iteratedDeriv_odd {f : ℝ → EReal}
    (hf : IsCompletelyMonotonePotential f) (j : ℕ) :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) 4) (iteratedDeriv (2 * j + 1) (fun u ↦ (f u).toReal)) := by
  have hd0 := hf.differentiableOn_iteratedDeriv (2 * j + 1)
  have hd1 : DifferentiableOn ℝ (deriv (iteratedDeriv (2 * j + 1) (fun u ↦ (f u).toReal)))
      (Set.Ioo (0 : ℝ) 4) := by
    rw [← iteratedDeriv_succ]; exact hf.differentiableOn_iteratedDeriv (2 * j + 2)
  refine concaveOn_of_deriv2_nonpos (convex_Ioo 0 4) hd0.continuousOn
    (by rwa [interior_Ioo]) (by rwa [interior_Ioo]) fun t ht ↦ ?_
  rw [interior_Ioo] at ht; have hsign := hf.2.2 (2 * j + 3) t ht
  rw [neg_one_pow_two_mul_add_three, neg_one_mul, Left.nonneg_neg_iff] at hsign
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    ← iteratedDeriv_succ] using hsign

private lemma strictConvexOn_even_of_alternating_pos {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioo (0 : ℝ) 4))
    (hpos : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1 : ℝ) ^ k * iteratedDeriv k g t)
    (j : ℕ) : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 4) (iteratedDeriv (2 * j) g) := by
  have hd0 := (contDiffOn_iteratedDeriv_Ioo hg (2 * j)).differentiableOn (by simp)
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 4) hd0.continuousOn fun t ht ↦ ?_
  rw [interior_Ioo] at ht; have hsign := hpos (2 * j + 2) (by omega) t ht
  rw [neg_one_pow_two_mul_add_two, one_mul] at hsign
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    ← iteratedDeriv_succ] using hsign

private lemma strictConcaveOn_odd_of_alternating_pos {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioo (0 : ℝ) 4))
    (hpos : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1 : ℝ) ^ k * iteratedDeriv k g t)
    (j : ℕ) : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 4) (iteratedDeriv (2 * j + 1) g) := by
  have hd0 := (contDiffOn_iteratedDeriv_Ioo hg (2 * j + 1)).differentiableOn (by simp)
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 4) hd0.continuousOn fun t ht ↦ ?_
  rw [interior_Ioo] at ht; have hsign := hpos (2 * j + 3) (by omega) t ht
  rw [neg_one_pow_two_mul_add_three, neg_one_mul, Left.neg_pos_iff] at hsign
  simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    ← iteratedDeriv_succ] using hsign

/-- The Riesz $s$-potential function $f_s(t) = t^{-s/2}$ for $t > 0$, taking the value $+\infty$
for $t \le 0$ so that $K_s(x, y) = f_s(\|x - y\|^2) = \|x - y\|^{-s}$ for $s > 0$. -/
def rieszPotential (s : ℝ) (t : ℝ) : EReal := if t ≤ 0 then ⊤ else ((t ^ (-s / 2) : ℝ) : EReal)
theorem rieszPotential_def (s t : ℝ) :
    rieszPotential s t = if t ≤ 0 then ⊤ else ((t ^ (-s / 2) : ℝ) : EReal) := by rfl
@[simp, grind =] theorem rieszPotential_zero (s : ℝ) : rieszPotential s 0 = ⊤ := by
  simp [rieszPotential_def]

/-- For $t > 0$, `rieszPotential s t` is the coercion of $t^{-s/2}$. -/
theorem rieszPotential_of_pos (s : ℝ) {t : ℝ} (ht : 0 < t) :
    rieszPotential s t = ((t ^ (-s / 2) : ℝ) : EReal) := by simp [rieszPotential_def, ht.not_ge]

/-- For $t > 0$, `(rieszPotential s t).toReal` equals $t^{-s/2}$. -/
theorem toReal_rieszPotential_of_pos (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (rieszPotential s t).toReal = t ^ (-s / 2) := by
  rw [rieszPotential_of_pos s ht, EReal.toReal_coe]

private lemma contDiffOn_toReal_rieszPotential (s : ℝ) :
    ContDiffOn ℝ ⊤ (fun t ↦ (rieszPotential s t).toReal) (Set.Ioo (0 : ℝ) 4) := by
  have hcd : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t ^ (-s / 2)) (Set.Ioo (0 : ℝ) 4) :=
    fun _ ht ↦ (Real.contDiffAt_rpow_const_of_ne ht.1.ne').contDiffWithinAt
  exact hcd.congr fun _ ht ↦ toReal_rieszPotential_of_pos s ht.1

private lemma alternating_pos_rieszPotential {s : ℝ} (hs : 0 < s) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 4) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (rieszPotential s u).toReal) t := by
  have heq : (fun u ↦ (rieszPotential s u).toReal) =ᶠ[𝓝 t] fun u : ℝ ↦ u ^ (-s / 2) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht.1) fun u hu ↦
      toReal_rieszPotential_of_pos s hu
  rw [heq.iteratedDeriv_eq k, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, ← mul_assoc,
    show -s / 2 = -(s / 2) by ring, ← ascPochhammer_eval_neg_eq_descPochhammer ℝ (-(s / 2)) k,
    neg_neg]
  exact mul_pos (ascPochhammer_pos k (s / 2) (half_pos hs)) (Real.rpow_pos_of_pos ht.1 _)

/-- For $s > 0$, `rieszPotential s` is a completely monotone potential function. -/
theorem isCompletelyMonotonePotential_rieszPotential {s : ℝ} (hs : 0 < s) :
    IsCompletelyMonotonePotential (rieszPotential s) := by
  refine ⟨⟨by simp, fun t ht ↦ ?_, ?_, ?_⟩, contDiffOn_toReal_rieszPotential s,
    fun k t ht ↦ (alternating_pos_rieszPotential hs k ht).le⟩
  · rw [rieszPotential_of_pos s ht.1]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hreal : ContinuousOn (fun t : ℝ ↦ t ^ (-s / 2)) (Set.Ioc (0 : ℝ) 4) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
    exact (continuous_coe_real_ereal.comp_continuousOn hreal).congr fun t ht ↦
      rieszPotential_of_pos s ht.1
  · rw [rieszPotential_zero]
    exact (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_rpow_neg_nhdsGT_zero (by linarith))).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦
        (rieszPotential_of_pos s ht).symm))

/-- For $s > 0$, every even-order derivative $f_s^{(2j)}$ of `rieszPotential s` is strictly convex
on $(0, 4)$. -/
theorem strictConvexOn_iteratedDeriv_even_rieszPotential {s : ℝ} (hs : 0 < s) :
    ∀ j : ℕ, StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j) (fun t ↦ (rieszPotential s t).toReal)) :=
  strictConvexOn_even_of_alternating_pos (contDiffOn_toReal_rieszPotential s)
    fun k _ _ ht ↦ alternating_pos_rieszPotential hs k ht

/-- For $s > 0$, every odd-order derivative $f_s^{(2j+1)}$ of `rieszPotential s` is strictly
concave on $(0, 4)$. -/
theorem strictConcaveOn_iteratedDeriv_odd_rieszPotential {s : ℝ} (hs : 0 < s) :
    ∀ j : ℕ, StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j + 1) (fun t ↦ (rieszPotential s t).toReal)) :=
  strictConcaveOn_odd_of_alternating_pos (contDiffOn_toReal_rieszPotential s)
    fun k _ _ ht ↦ alternating_pos_rieszPotential hs k ht

/-- The Gaussian potential function $\widetilde{f}_a(t) = e^{-a t}$, defining the Gaussian kernel
$K(x, y) = e^{-a \|x - y\|^2}$. -/
def gaussianPotential (a : ℝ) (t : ℝ) : EReal := ((Real.exp (-a * t) : ℝ) : EReal)
theorem gaussianPotential_def (a t : ℝ) :
    gaussianPotential a t = ((Real.exp (-a * t) : ℝ) : EReal) := by rfl
@[simp, grind =] theorem toReal_gaussianPotential (a t : ℝ) :
    (gaussianPotential a t).toReal = Real.exp (-a * t) := by
  rw [gaussianPotential_def, EReal.toReal_coe]

private lemma contDiffOn_toReal_gaussianPotential (a : ℝ) :
    ContDiffOn ℝ ⊤ (fun t ↦ (gaussianPotential a t).toReal) (Set.Ioo (0 : ℝ) 4) := by
  simp only [toReal_gaussianPotential]
  exact (by fun_prop : ContDiff ℝ ⊤ fun t : ℝ ↦ Real.exp (-a * t)).contDiffOn

private lemma alternating_pos_gaussianPotential {a : ℝ} (ha : 0 < a) (k : ℕ) (t : ℝ) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (gaussianPotential a u).toReal) t := by
  simp only [toReal_gaussianPotential]
  rw [iteratedDeriv_exp_const_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]; positivity

/-- For $a > 0$, `gaussianPotential a` is a completely monotone potential function. -/
theorem isCompletelyMonotonePotential_gaussianPotential {a : ℝ} (ha : 0 < a) :
    IsCompletelyMonotonePotential (gaussianPotential a) := by
  have hcont : Continuous (gaussianPotential a) :=
    continuous_coe_real_ereal.comp (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-a * t))
  exact ⟨⟨EReal.coe_ne_bot _, fun _ _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    hcont.continuousOn, hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
    contDiffOn_toReal_gaussianPotential a,
    fun k t _ ↦ (alternating_pos_gaussianPotential ha k t).le⟩

/-- For $a > 0$, every even-order derivative of `gaussianPotential a` is strictly convex on
$(0, 4)$. -/
theorem strictConvexOn_iteratedDeriv_even_gaussianPotential {a : ℝ} (ha : 0 < a) :
    ∀ j : ℕ, StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j) (fun t ↦ (gaussianPotential a t).toReal)) :=
  strictConvexOn_even_of_alternating_pos (contDiffOn_toReal_gaussianPotential a)
    fun k _ t _ ↦ alternating_pos_gaussianPotential ha k t

/-- For $a > 0$, every odd-order derivative of `gaussianPotential a` is strictly concave on
$(0, 4)$. -/
theorem strictConcaveOn_iteratedDeriv_odd_gaussianPotential {a : ℝ} (ha : 0 < a) :
    ∀ j : ℕ, StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j + 1) (fun t ↦ (gaussianPotential a t).toReal)) :=
  strictConcaveOn_odd_of_alternating_pos (contDiffOn_toReal_gaussianPotential a)
    fun k _ t _ ↦ alternating_pos_gaussianPotential ha k t

/-- The logarithmic potential function $f_{\log}(t) = \frac{1}{2} \ln(1/t)$ for $t > 0$, taking the
value $+\infty$ for $t \le 0$ so that $K_{\log}(x, y) = f_{\log}(\|x - y\|^2) =
\ln(1 / \|x - y\|)$. -/
def logPotential (t : ℝ) : EReal :=
  if t ≤ 0 then ⊤ else (((1 / 2 : ℝ) * Real.log (1 / t) : ℝ) : EReal)
theorem logPotential_def (t : ℝ) :
    logPotential t = if t ≤ 0 then ⊤ else (((1 / 2 : ℝ) * Real.log (1 / t) : ℝ) : EReal) := by rfl
@[simp, grind =] theorem logPotential_zero : logPotential 0 = ⊤ := by simp [logPotential_def]

/-- For $t > 0$, `logPotential t` is the coercion of $\frac{1}{2} \ln(1/t)$. -/
theorem logPotential_of_pos {t : ℝ} (ht : 0 < t) :
    logPotential t = (((1 / 2 : ℝ) * Real.log (1 / t) : ℝ) : EReal) := by
  simp [logPotential_def, ht.not_ge]

/-- For $t > 0$, `(logPotential t).toReal` equals $\frac{1}{2} \ln(1/t)$. -/
theorem toReal_logPotential_of_pos {t : ℝ} (ht : 0 < t) :
    (logPotential t).toReal = (1 / 2 : ℝ) * Real.log (1 / t) := by
  rw [logPotential_of_pos ht, EReal.toReal_coe]

/-- `logPotential` is a potential function on $[0, 4]$. -/
theorem isPotentialFunction_logPotential : IsPotentialFunction logPotential := by
  refine ⟨by simp, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [logPotential_of_pos ht.1]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hinv : ContinuousOn (fun t : ℝ ↦ 1 / t) (Set.Ioc (0 : ℝ) 4) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ ht.1.ne'
    have hlog : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / t)) (Set.Ioc (0 : ℝ) 4) :=
      continuousOn_const.mul (hinv.log fun t ht ↦ one_div_ne_zero ht.1.ne')
    exact (continuous_coe_real_ereal.comp_continuousOn hlog).congr fun t ht ↦
      logPotential_of_pos ht.1
  · rw [logPotential_zero]
    have hinv_top : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / t)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hinv_top)
    exact (EReal.tendsto_coe_nhds_top_iff.mpr hlog_top).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦
        (logPotential_of_pos ht).symm))

private lemma contDiffOn_toReal_logPotential :
    ContDiffOn ℝ ⊤ (fun t ↦ (logPotential t).toReal) (Set.Ioo (0 : ℝ) 4) := by
  have hcd : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log t) (Set.Ioo (0 : ℝ) 4) :=
    fun _ ht ↦ (contDiffAt_const.mul (Real.contDiffAt_log.mpr ht.1.ne')).contDiffWithinAt
  refine hcd.congr fun t ht ↦ ?_
  rw [toReal_logPotential_of_pos ht.1, one_div t, Real.log_inv]; ring

private lemma alternating_pos_logPotential {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 4) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (fun u ↦ (logPotential u).toReal) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have heq : (fun u ↦ (logPotential u).toReal) =ᶠ[𝓝 t] fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht.1] with u hu
    rw [toReal_logPotential_of_pos hu, one_div u, Real.log_inv]; ring
  have hderiv : deriv (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ -(1 / 2 : ℝ) * u ^ (-1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht.1] with u hu
    rw [deriv_const_mul _ (Real.differentiableAt_log hu.ne'), Real.deriv_log, Real.rpow_neg_one]
  rw [heq.iteratedDeriv_eq (m + 1), iteratedDeriv_succ', hderiv.iteratedDeriv_eq m,
    iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  have hp := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-1) m
  rw [neg_neg] at hp
  have hasc : (-1 : ℝ) ^ (m + 1) * (-(1 / 2 : ℝ) *
      ((descPochhammer ℝ m).eval (-1) * t ^ (-1 - (m : ℝ)))) =
      (1 / 2 : ℝ) * ((ascPochhammer ℝ m).eval 1 * t ^ (-1 - (m : ℝ))) := by rw [hp, pow_succ]; ring
  rw [hasc]
  exact mul_pos (by norm_num)
    (mul_pos (ascPochhammer_pos m 1 one_pos) (Real.rpow_pos_of_pos ht.1 _))

/-- Every even-order derivative $f_{\log}^{(2j)}$ of `logPotential` is strictly convex on
$(0, 4)$. -/
theorem strictConvexOn_iteratedDeriv_even_logPotential :
    ∀ j : ℕ, StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j) (fun t ↦ (logPotential t).toReal)) :=
  strictConvexOn_even_of_alternating_pos contDiffOn_toReal_logPotential
    fun _ hk _ ht ↦ alternating_pos_logPotential hk ht

/-- Every odd-order derivative $f_{\log}^{(2j+1)}$ of `logPotential` is strictly concave on
$(0, 4)$. -/
theorem strictConcaveOn_iteratedDeriv_odd_logPotential :
    ∀ j : ℕ, StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * j + 1) (fun t ↦ (logPotential t).toReal)) :=
  strictConcaveOn_odd_of_alternating_pos contDiffOn_toReal_logPotential
    fun _ hk _ ht ↦ alternating_pos_logPotential hk ht

/-- Discrete $f$-potential $p_f(x, \omega) = \sum_{y \in \omega} f(\|x - y\|^2)$ of a finite point
configuration $\omega \subset S^{D-1}$ evaluated at $x \in S^{D-1}$. -/
def sphericalPotential {D : ℕ} (f : ℝ → EReal) (ω : Finset (EuclideanSphere D))
    (x : EuclideanSphere D) : EReal :=
  ∑ y ∈ ω, f (‖(x : EuclideanSpace ℝ (Fin D)) - (y : EuclideanSpace ℝ (Fin D))‖ ^ 2)
theorem sphericalPotential_def {D : ℕ} (f : ℝ → EReal) (ω : Finset (EuclideanSphere D))
    (x : EuclideanSphere D) : sphericalPotential f ω x =
      ∑ y ∈ ω, f (‖(x : EuclideanSpace ℝ (Fin D)) - (y : EuclideanSpace ℝ (Fin D))‖ ^ 2) := by rfl
@[simp, grind =] theorem sphericalPotential_empty {D : ℕ} (f : ℝ → EReal) (x : EuclideanSphere D) :
    sphericalPotential f ∅ x = 0 := by rfl

/-- Absolute minimum $P_f(\omega; S^{D-1}) = \inf_{x \in S^{D-1}} p_f(x, \omega)$ of the
$f$-potential of $\omega$ over `EuclideanSphere D`. -/
def minPotential {D : ℕ} (f : ℝ → EReal) (ω : Finset (EuclideanSphere D)) : EReal :=
  ⨅ x : EuclideanSphere D, sphericalPotential f ω x
theorem minPotential_def {D : ℕ} (f : ℝ → EReal) (ω : Finset (EuclideanSphere D)) :
    minPotential f ω = ⨅ x : EuclideanSphere D, sphericalPotential f ω x := by rfl

/-- `minPotential f ω` is bounded above by `sphericalPotential f ω x` at every point $x$. -/
theorem minPotential_le_sphericalPotential {D : ℕ} (f : ℝ → EReal)
    (ω : Finset (EuclideanSphere D)) (x : EuclideanSphere D) :
    minPotential f ω ≤ sphericalPotential f ω x := iInf_le (fun y ↦ sphericalPotential f ω y) x

/-- A point $x^*$ attains `minPotential f ω` iff it minimizes `sphericalPotential f ω` over
$S^{D-1}$. -/
theorem sphericalPotential_eq_minPotential_iff {D : ℕ} (f : ℝ → EReal)
    (ω : Finset (EuclideanSphere D)) (xStar : EuclideanSphere D) :
    sphericalPotential f ω xStar = minPotential f ω ↔
      ∀ x : EuclideanSphere D, sphericalPotential f ω xStar ≤ sphericalPotential f ω x := by
  rw [minPotential_def, le_antisymm_iff, le_iInf_iff]
  exact and_iff_left (iInf_le (fun y ↦ sphericalPotential f ω y) xStar)

/-- Inner-product potential $p^g(x, \omega) = \sum_{y \in \omega} g(\langle x, y\rangle)$ of a
finite point configuration $\omega \subset S^{D-1}$. -/
def innerPotential {D : ℕ} (g : ℝ → EReal) (ω : Finset (EuclideanSphere D))
    (x : EuclideanSphere D) : EReal :=
  ∑ y ∈ ω, g ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ
theorem innerPotential_def {D : ℕ} (g : ℝ → EReal) (ω : Finset (EuclideanSphere D))
    (x : EuclideanSphere D) : innerPotential g ω x =
      ∑ y ∈ ω, g ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ := by rfl
@[simp, grind =] theorem innerPotential_empty {D : ℕ} (g : ℝ → EReal) (x : EuclideanSphere D) :
    innerPotential g ∅ x = 0 := by rfl

/-- Chordal-to-inner-product identity $p_f(x, \omega) = p^g(x, \omega)$ for $g(t) = f(2 - 2t)$. -/
theorem sphericalPotential_eq_innerPotential {D : ℕ} (f : ℝ → EReal)
    (ω : Finset (EuclideanSphere D)) (x : EuclideanSphere D) :
    sphericalPotential f ω x = innerPotential (fun t ↦ f (2 - 2 * t)) ω x := by
  rw [sphericalPotential_def, innerPotential_def]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [norm_sub_sq_euclideanSphere]

/-- A point $x^* \in S^{D-1}$ is a **universal minimum** of $\omega \subset S^{D-1}$ if it attains
the global minimum of `sphericalPotential f ω` over `EuclideanSphere D` for every completely
monotone potential function $f$. -/
def IsUniversalMinimum {D : ℕ} (ω : Finset (EuclideanSphere D))
    (xStar : EuclideanSphere D) : Prop :=
  ∀ f : ℝ → EReal, IsCompletelyMonotonePotential f →
    ∀ x : EuclideanSphere D, sphericalPotential f ω xStar ≤ sphericalPotential f ω x
theorem isUniversalMinimum_def {D : ℕ} (ω : Finset (EuclideanSphere D))
    (xStar : EuclideanSphere D) :
    IsUniversalMinimum ω xStar = (∀ f : ℝ → EReal, IsCompletelyMonotonePotential f →
      ∀ x : EuclideanSphere D, sphericalPotential f ω xStar ≤ sphericalPotential f ω x) := by rfl
@[grind =] theorem isUniversalMinimum_iff {D : ℕ} (ω : Finset (EuclideanSphere D))
    (xStar : EuclideanSphere D) :
    IsUniversalMinimum ω xStar ↔ ∀ f : ℝ → EReal, IsCompletelyMonotonePotential f →
      ∀ x : EuclideanSphere D, sphericalPotential f ω xStar ≤ sphericalPotential f ω x := by rfl

/-! ### 3. Dot-Product Sets, Dual Configurations, Spherical Designs, and Orthogonal Invariance -/

/-- The finite set $D(z, \omega) = \{\langle z, x\rangle : x \in \omega\}$ of distinct dot products
formed by $z \in S^{D-1}$ with points of $\omega$. -/
def dotProductSet {D : ℕ} (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D)) : Finset ℝ :=
  ω.image fun x : EuclideanSphere D ↦
    ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ
theorem dotProductSet_def {D : ℕ} (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D)) :
    dotProductSet z ω = ω.image fun x : EuclideanSphere D ↦
      ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ := by rfl
@[simp, grind =] theorem mem_dotProductSet {D : ℕ} {z : EuclideanSphere D}
    {ω : Finset (EuclideanSphere D)} {t : ℝ} : t ∈ dotProductSet z ω ↔
      ∃ x ∈ ω, ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = t := by
  rw [dotProductSet_def, Finset.mem_image]

/-- The set $\mathcal{D}_m(\omega) = \{z \in S^{D-1} \mid |D(z, \omega)| \le m\}$ of sphere points
forming at most $m$ distinct dot products with $\omega$ (the dual configuration when $\omega$ is
$m$-stiff). -/
def dualConfig {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : Set (EuclideanSphere D) :=
  {z : EuclideanSphere D | (dotProductSet z ω).card ≤ m}
theorem dualConfig_def {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) :
    dualConfig m ω = {z : EuclideanSphere D | (dotProductSet z ω).card ≤ m} := by rfl
@[simp, grind =] theorem mem_dualConfig {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    {z : EuclideanSphere D} : z ∈ dualConfig m ω ↔ (dotProductSet z ω).card ≤ m := by rfl

/-- Monotonicity of `dualConfig` in the dot-product count bound $m$. -/
theorem dualConfig_mono {D m₁ m₂ : ℕ} {ω : Finset (EuclideanSphere D)} (h : m₁ ≤ m₂) :
    dualConfig m₁ ω ⊆ dualConfig m₂ ω := fun _ hz ↦ hz.trans h

/-- The finite set of all dot products $\langle x, y\rangle$ occurring between distinct points
$x \ne y$ of $\omega$. -/
def offDiagDotProducts {D : ℕ} (ω : Finset (EuclideanSphere D)) : Finset ℝ := by
  classical exact ω.offDiag.image fun p ↦
    ⟪(p.1 : EuclideanSpace ℝ (Fin D)), (p.2 : EuclideanSpace ℝ (Fin D))⟫_ℝ
theorem offDiagDotProducts_def {D : ℕ} (ω : Finset (EuclideanSphere D)) :
    offDiagDotProducts ω = by
      classical exact ω.offDiag.image fun p ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin D)), (p.2 : EuclideanSpace ℝ (Fin D))⟫_ℝ := by rfl
@[simp, grind =] theorem mem_offDiagDotProducts {D : ℕ} {ω : Finset (EuclideanSphere D)} {t : ℝ} :
    t ∈ offDiagDotProducts ω ↔ ∃ x ∈ ω, ∃ y ∈ ω, x ≠ y ∧
      ⟪(x : EuclideanSpace ℝ (Fin D)), (y : EuclideanSpace ℝ (Fin D))⟫_ℝ = t := by
  classical
  rw [offDiagDotProducts_def, Finset.mem_image]
  exact ⟨fun ⟨⟨x, y⟩, hxy, h⟩ ↦ ⟨x, (mem_offDiag.mp hxy).1, y, (mem_offDiag.mp hxy).2.1,
    (mem_offDiag.mp hxy).2.2, h⟩,
    fun ⟨x, hx, y, hy, hne, h⟩ ↦ ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, h⟩⟩

/-- A nonempty finite configuration $\omega \subset S^{D-1}$ is a **spherical $n$-design** if its
empirical average equals the uniform surface integral on `EuclideanSphere D` for every polynomial
in $D$ variables of total degree at most $n$. -/
def IsSphericalDesignSet {D : ℕ} (n : ℕ) (ω : Finset (EuclideanSphere D)) : Prop :=
  ω.Nonempty ∧ ∀ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ n →
    (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, MvPolynomial.sphereEval P x =
      ∫ y, MvPolynomial.sphereEval P y
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
theorem isSphericalDesignSet_def {D : ℕ} (n : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsSphericalDesignSet n ω = (ω.Nonempty ∧ ∀ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ n →
      (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, MvPolynomial.sphereEval P x =
        ∫ y, MvPolynomial.sphereEval P y
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))) := by rfl
@[grind =] theorem isSphericalDesignSet_iff {D : ℕ} (n : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsSphericalDesignSet n ω ↔ ω.Nonempty ∧ ∀ P : MvPolynomial (Fin D) ℝ, P.totalDegree ≤ n →
      (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, MvPolynomial.sphereEval P x =
        ∫ y, MvPolynomial.sphereEval P y
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by rfl

/-- Every spherical design configuration is nonempty. -/
theorem IsSphericalDesignSet.nonempty {D n : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSphericalDesignSet n ω) : ω.Nonempty := h.1

/-- Every spherical design configuration has strictly positive cardinality. -/
theorem IsSphericalDesignSet.card_pos {D n : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSphericalDesignSet n ω) : 0 < ω.card := h.1.card_pos

/-- Strength monotonicity of `IsSphericalDesignSet`. -/
theorem IsSphericalDesignSet.mono {D n₁ n₂ : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSphericalDesignSet n₂ ω) (hle : n₁ ≤ n₂) : IsSphericalDesignSet n₁ ω :=
  ⟨h.1, fun P hP ↦ h.2 P (hP.trans hle)⟩

/-- Bridge from `IsSphericalDesignSet` on `EuclideanSphere (d + 1)` to
`Quadrature.IsSphericalDesign` along any enumeration `e : Fin N ≃ ω`. -/
theorem isSphericalDesignSet_iff_isSphericalDesign {d n N : ℕ}
    (ω : Finset (EuclideanSphere (d + 1))) (e : Fin N ≃ ω) :
    IsSphericalDesignSet n ω ↔ IsSphericalDesign d n (fun i ↦ (e i).1) := by
  have hcard : N = ω.card := by simpa using Fintype.card_congr e
  subst hcard
  have hsum : ∀ P : MvPolynomial (Fin (d + 1)) ℝ,
      ∑ i : Fin ω.card, MvPolynomial.sphereEval P (e i).1 =
        ∑ x ∈ ω, MvPolynomial.sphereEval P x := fun P ↦
    (Equiv.sum_comp e fun z : ω ↦ MvPolynomial.sphereEval P z.1).trans
      (Finset.sum_coe_sort ω fun x ↦ MvPolynomial.sphereEval P x)
  rw [isSphericalDesignSet_iff, isSphericalDesign_iff, sphereProbMeasure_def]
  exact ⟨fun ⟨hne, hP⟩ ↦ ⟨hne.card_pos, fun P hdeg ↦ by rw [hsum P, ← hP P hdeg]⟩,
    fun ⟨hN, hP⟩ ↦ ⟨Finset.card_pos.mp hN, fun P hdeg ↦ by rw [← hsum P, ← hP P hdeg]⟩⟩

/-- Canonical bridge between `IsSphericalDesignSet` and `Quadrature.IsSphericalDesign` via
`Finset.equivFin`. -/
theorem isSphericalDesignSet_iff_isSphericalDesign_equivFin {d n : ℕ}
    (ω : Finset (EuclideanSphere (d + 1))) :
    IsSphericalDesignSet n ω ↔ IsSphericalDesign d n (fun i ↦ (ω.equivFin.symm i).1) :=
  isSphericalDesignSet_iff_isSphericalDesign ω ω.equivFin.symm

private lemma totalDegree_aeval_le_of_le_one {D : ℕ} (ℓ : Fin D → MvPolynomial (Fin D) ℝ)
    (hℓ : ∀ i : Fin D, (ℓ i).totalDegree ≤ 1) (P : MvPolynomial (Fin D) ℝ) :
    (MvPolynomial.aeval ℓ P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [monomial_eq, map_mul, aeval_C, ← C_eq_algebraMap, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_totalDegree hm))
  rw [map_pow, aeval_X]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hℓ i))

private lemma pullPoly_exists {D : ℕ}
    (L : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (P : MvPolynomial (Fin D) ℝ) :
    ∃ Q : MvPolynomial (Fin D) ℝ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x : EuclideanSphere D,
        MvPolynomial.sphereEval Q x = MvPolynomial.sphereEval P (L.sphereEquiv 1 x) := by
  let ℓ : Fin D → MvPolynomial (Fin D) ℝ := fun i ↦
    ∑ j : Fin D, MvPolynomial.C (L (EuclideanSpace.single j 1) i) * MvPolynomial.X j
  have hℓ : ∀ i : Fin D, (ℓ i).totalDegree ≤ 1 := fun i ↦
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add]))
  refine ⟨MvPolynomial.aeval ℓ P, totalDegree_aeval_le_of_le_one ℓ hℓ P, fun x ↦ ?_⟩
  rw [MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply,
    LinearIsometryEquiv.coe_sphereEquiv_apply, ← MvPolynomial.aeval_eq_eval,
    ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  congr 1; ext i; simp only [ℓ, map_sum, map_mul, aeval_C, aeval_X]
  have hx : (x : EuclideanSpace ℝ (Fin D)) =
      ∑ j : Fin D, (x.1 j) • EuclideanSpace.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  rw [show (∑ j : Fin D, L ((x.1 j) • EuclideanSpace.single j (1 : ℝ))).ofLp i =
    ∑ j : Fin D, (L ((x.1 j) • EuclideanSpace.single j (1 : ℝ))).ofLp i from
    map_sum (EuclideanSpace.proj i) _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]; rfl

private lemma integral_sphereEval_sphereEquiv {D : ℕ}
    (L : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (P : MvPolynomial (Fin D) ℝ) :
    ∫ y, MvPolynomial.sphereEval P (L.sphereEquiv 1 y)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
      ∫ y, MvPolynomial.sphereEval P y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) := by
  have hmap := L.map_uniformSphereMeasure
  have hfun : (Subtype.map L fun x hx ↦ by simpa using hx :
      EuclideanSphere D → EuclideanSphere D) = L.sphereEquiv 1 := by ext x; simp
  rw [hfun] at hmap
  have hmeas : AEMeasurable (L.sphereEquiv 1) (uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
    (L.toLinearIsometry.continuous_sphereMap 1).measurable.aemeasurable.congr
      (Eventually.of_forall fun x ↦ by rw [L.toLinearIsometry_sphereMap])
  have hint : Integrable (MvPolynomial.sphereEval P)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).map (L.sphereEquiv 1)) := by
    rw [hmap]
    exact (MvPolynomial.sphereEval P).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq := integral_map hmeas hint.aestronglyMeasurable
  rw [hmap] at heq; exact heq.symm

/-- Orthogonal / `LinearIsometryEquiv` invariance of `IsSphericalDesignSet`. -/
theorem isSphericalDesignSet_map_sphereEquiv {D n : ℕ}
    (L : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (ω : Finset (EuclideanSphere D)) :
    IsSphericalDesignSet n (ω.map (L.sphereEquiv 1).toEmbedding) ↔ IsSphericalDesignSet n ω := by
  have fwd : ∀ (M : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
      (s : Finset (EuclideanSphere D)),
      IsSphericalDesignSet n s → IsSphericalDesignSet n (s.map (M.sphereEquiv 1).toEmbedding) := by
    intro M s hs; rw [isSphericalDesignSet_iff] at hs ⊢
    refine ⟨hs.1.map, fun P hP ↦ ?_⟩
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := pullPoly_exists M P
    rw [card_map, sum_map, Equiv.coe_toEmbedding,
      Finset.sum_congr rfl fun x _ ↦ (hQ_eval x).symm,
      hs.2 Q (hQ_deg.trans hP), ← integral_sphereEval_sphereEquiv M P]
    exact integral_congr_ae (Eventually.of_forall hQ_eval)
  refine ⟨fun h ↦ ?_, fwd L ω⟩
  have hback := fwd L.symm (ω.map (L.sphereEquiv 1).toEmbedding) h
  rwa [show (ω.map (L.sphereEquiv 1).toEmbedding).map (L.symm.sphereEquiv 1).toEmbedding = ω by
    ext x; simp] at hback

/-- The antipodal configuration of a spherical $n$-design is a spherical $n$-design. -/
theorem IsSphericalDesignSet.antipodal {D n : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSphericalDesignSet n ω) : IsSphericalDesignSet n (antipodalConfig ω) := by
  have heq : antipodalConfig ω =
      ω.map ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin D))).sphereEquiv
        1).toEmbedding := by
    rw [antipodalConfig_def]; congr 1; ext x : 2; simp [antipodalPoint_def]
  rw [heq]; exact (isSphericalDesignSet_map_sphereEquiv _ ω).mpr h

/-- **Antipodal Symmetrization Strength Upgrade**: if $\omega \subset S^{D-1}$ is a spherical
$(2k)$-design disjoint from its antipodal configuration $-\omega$, then $\omega \cup (-\omega)$ is
a spherical $(2k + 1)$-design. -/
theorem IsSphericalDesignSet.union_antipodalConfig {D k : ℕ} {ω : Finset (EuclideanSphere D)}
    (hω : IsSphericalDesignSet (2 * k) ω)
    (hdisj : Disjoint ω (antipodalConfig ω)) :
    IsSphericalDesignSet (2 * k + 1) (ω ∪ antipodalConfig ω) := by
  classical
  rw [isSphericalDesignSet_iff] at hω ⊢
  refine ⟨hω.1.mono subset_union_left, fun P hP ↦ ?_⟩
  let negAlg : MvPolynomial (Fin D) ℝ →ₐ[ℝ] MvPolynomial (Fin D) ℝ :=
    MvPolynomial.aeval fun i : Fin D ↦ -MvPolynomial.X i
  let R : MvPolynomial (Fin D) ℝ := P + negAlg P
  have hneg_monom : ∀ (m : Fin D →₀ ℕ) (c : ℝ),
      negAlg (monomial m c) = monomial m ((-1 : ℝ) ^ (∑ i ∈ m.support, m i) * c) := fun m c ↦ by
    rw [monomial_eq, map_mul, aeval_C, ← C_eq_algebraMap, Finsupp.prod, map_prod]
    have hfac : ∀ i : Fin D, negAlg (X i ^ m i) = C ((-1 : ℝ) ^ m i) * X i ^ m i := fun i ↦ by
      rw [map_pow, aeval_X, show (-X i : MvPolynomial (Fin D) ℝ) = C (-1 : ℝ) * X i by simp,
        mul_pow, ← map_pow]
    simp_rw [hfac, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    rw [monomial_eq, Finsupp.prod, C_mul]; ring
  have hneg_coeff : ∀ m : Fin D →₀ ℕ,
      (negAlg P).coeff m = (-1 : ℝ) ^ (∑ i ∈ m.support, m i) * P.coeff m := fun m ↦ by
    conv_lhs => rw [P.as_sum, map_sum]
    rw [coeff_sum]; simp_rw [hneg_monom, coeff_monomial]; rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.mp hm, mul_zero]
  have hR_deg : R.totalDegree ≤ 2 * k := by
    rw [totalDegree_eq, Finset.sup_le_iff]; intro m hm
    have hcoeff : R.coeff m ≠ 0 := mem_support_iff.mp hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hneg_coeff m] at hcoeff
    have hP_mem : m ∈ P.support := mem_support_iff.mpr fun h0 ↦ hcoeff (by simp [h0])
    have hm_le : m.sum (fun _ e ↦ e) ≤ 2 * k + 1 := (le_totalDegree hP_mem).trans hP
    have hm_ne : ∑ i ∈ m.support, m i ≠ 2 * k + 1 := fun heq ↦ hcoeff <| by
      rw [heq, pow_add, pow_mul]; norm_num
    rw [Finsupp.card_toMultiset]
    change ∑ i ∈ m.support, m i ≤ 2 * k; change ∑ i ∈ m.support, m i ≤ 2 * k + 1 at hm_le; omega
  have hR_eval : ∀ x : EuclideanSphere D, MvPolynomial.sphereEval R x =
      MvPolynomial.sphereEval P x + MvPolynomial.sphereEval P (antipodalPoint x) := fun x ↦ by
    simp only [R, map_add, ContinuousMap.add_apply, MvPolynomial.sphereEval_apply]; congr 1
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    congr 1; ext i; simp
  have hcard : ((ω ∪ antipodalConfig ω).card : ℝ) = 2 * (ω.card : ℝ) := by
    rw [card_union_of_disjoint hdisj, card_antipodalConfig]; push_cast; ring
  have hsum : ∑ x ∈ ω ∪ antipodalConfig ω, MvPolynomial.sphereEval P x =
      ∑ x ∈ ω, MvPolynomial.sphereEval R x := by
    rw [sum_union hdisj, sum_antipodalConfig, ← sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (hR_eval x).symm
  have hint_R : ∫ y, MvPolynomial.sphereEval R y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))
      = 2 * ∫ y, MvPolynomial.sphereEval P y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
    by
    have hint1 : Integrable (MvPolynomial.sphereEval P)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
      (MvPolynomial.sphereEval P).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun y : EuclideanSphere D ↦
        MvPolynomial.sphereEval P (antipodalPoint y))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
      ((MvPolynomial.sphereEval P).continuous.comp
        (continuous_subtype_val.neg.subtype_mk _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hantip : ∫ y, MvPolynomial.sphereEval P (antipodalPoint y)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) =
        ∫ y, MvPolynomial.sphereEval P y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin D))) :=
      (integral_congr_ae (Eventually.of_forall fun y ↦ by congr 1; ext; simp)).trans
        (integral_sphereEval_sphereEquiv (LinearIsometryEquiv.neg ℝ) P)
    rw [funext hR_eval, integral_add hint1 hint2, hantip, two_mul]
  rw [hcard, hsum, mul_inv, mul_assoc, hω.2 R hR_deg, hint_R]; ring

/-- A point configuration $\omega \subset S^{D-1}$ is **$m$-stiff** ($m \ge 1$) if $\omega$ is a
spherical $(2m - 1)$-design and $\mathcal{D}_m(\omega)$ is nonempty. -/
def IsStiffConfig {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : Prop :=
  1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty
theorem isStiffConfig_def {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : IsStiffConfig m ω =
    (1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty) := by rfl
@[grind =] theorem isStiffConfig_iff {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsStiffConfig m ω ↔
      1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty := by rfl
/-- Underlying positivity $1 \le m$ of an $m$-stiff configuration. -/
theorem IsStiffConfig.one_le {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsStiffConfig m ω) : 1 ≤ m := h.1
/-- Underlying spherical $(2m - 1)$-design property of an $m$-stiff configuration. -/
theorem IsStiffConfig.isSphericalDesignSet {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsStiffConfig m ω) : IsSphericalDesignSet (2 * m - 1) ω := h.2.1
/-- Nonemptiness of `dualConfig m ω` for an $m$-stiff configuration. -/
theorem IsStiffConfig.dualConfig_nonempty {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsStiffConfig m ω) : (dualConfig m ω).Nonempty := h.2.2

/-- A point configuration $\omega \subset S^{D-1}$ is **$m$-sharp** ($m \ge 1$) if $\omega$ is a
spherical $(2m - 1)$-design and exactly $m$ distinct dot products occur between distinct points of
$\omega$. -/
def IsSharpConfig {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : Prop :=
  1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (offDiagDotProducts ω).card = m
theorem isSharpConfig_def {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : IsSharpConfig m ω =
    (1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (offDiagDotProducts ω).card = m) := by rfl
@[grind =] theorem isSharpConfig_iff {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsSharpConfig m ω ↔
      1 ≤ m ∧ IsSphericalDesignSet (2 * m - 1) ω ∧ (offDiagDotProducts ω).card = m := by rfl
/-- Underlying positivity $1 \le m$ of an $m$-sharp configuration. -/
theorem IsSharpConfig.one_le {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSharpConfig m ω) : 1 ≤ m := h.1
/-- Underlying spherical $(2m - 1)$-design property of an $m$-sharp configuration. -/
theorem IsSharpConfig.isSphericalDesignSet {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSharpConfig m ω) : IsSphericalDesignSet (2 * m - 1) ω := h.2.1
/-- Off-diagonal dot-product count of an $m$-sharp configuration. -/
theorem IsSharpConfig.card_offDiagDotProducts {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsSharpConfig m ω) : (offDiagDotProducts ω).card = m := h.2.2

/-- A point configuration $\omega \subset S^{D-1}$ is **strongly $m$-sharp** if it is $m$-sharp and
a spherical $(2m)$-design. -/
def IsStronglySharpConfig {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) : Prop :=
  IsSharpConfig m ω ∧ IsSphericalDesignSet (2 * m) ω
theorem isStronglySharpConfig_def {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsStronglySharpConfig m ω = (IsSharpConfig m ω ∧ IsSphericalDesignSet (2 * m) ω) := by rfl
@[grind =] theorem isStronglySharpConfig_iff {D : ℕ} (m : ℕ) (ω : Finset (EuclideanSphere D)) :
    IsStronglySharpConfig m ω ↔ IsSharpConfig m ω ∧ IsSphericalDesignSet (2 * m) ω := by rfl
/-- Underlying `IsSharpConfig` of a strongly $m$-sharp configuration. -/
theorem IsStronglySharpConfig.isSharpConfig {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsStronglySharpConfig m ω) : IsSharpConfig m ω := h.1
/-- Underlying spherical $(2m)$-design property of a strongly $m$-sharp configuration. -/
theorem IsStronglySharpConfig.isSphericalDesignSet {D m : ℕ} {ω : Finset (EuclideanSphere D)}
    (h : IsStronglySharpConfig m ω) : IsSphericalDesignSet (2 * m) ω := h.2

/-! ### 4. Orthogonal (`LinearIsometryEquiv`) Invariance -/

section OrthogonalInvariance
variable {D : ℕ} (L : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))

/-- Orthogonal invariance of `dotProductSet` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem dotProductSet_map_sphereEquiv (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D)) :
    dotProductSet (L.sphereEquiv 1 z) (ω.map (L.sphereEquiv 1).toEmbedding) = dotProductSet z ω :=
  by
  ext t; rw [mem_dotProductSet, mem_dotProductSet]; refine ⟨?_, ?_⟩
  · rintro ⟨x', hx', rfl⟩; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'; refine ⟨x, hx, ?_⟩
    rw [Equiv.coe_toEmbedding, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.coe_sphereEquiv_apply, L.inner_map_map]
  · rintro ⟨x, hx, rfl⟩; refine ⟨(L.sphereEquiv 1).toEmbedding x, Finset.mem_map_of_mem _ hx, ?_⟩
    rw [Equiv.coe_toEmbedding, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.coe_sphereEquiv_apply, L.inner_map_map]

/-- Membership covariance of `dualConfig` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem mem_dualConfig_map_sphereEquiv {m : ℕ} (ω : Finset (EuclideanSphere D))
    (z : EuclideanSphere D) :
    L.sphereEquiv 1 z ∈ dualConfig m (ω.map (L.sphereEquiv 1).toEmbedding) ↔ z ∈ dualConfig m ω :=
  by rw [mem_dualConfig, mem_dualConfig, dotProductSet_map_sphereEquiv]

/-- Set-image covariance of `dualConfig` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem dualConfig_map_sphereEquiv {m : ℕ} (ω : Finset (EuclideanSphere D)) :
    dualConfig m (ω.map (L.sphereEquiv 1).toEmbedding) = L.sphereEquiv 1 '' dualConfig m ω := by
  ext y; refine ⟨fun hy ↦ ⟨(L.sphereEquiv 1).symm y, ?_, (L.sphereEquiv 1).apply_symm_apply y⟩, ?_⟩
  · rwa [← mem_dualConfig_map_sphereEquiv L ω, (L.sphereEquiv 1).apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩; exact (mem_dualConfig_map_sphereEquiv L ω z).mpr hz

/-- Orthogonal invariance of `sphericalPotential` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem sphericalPotential_map_sphereEquiv (f : ℝ → EReal) (ω : Finset (EuclideanSphere D))
    (x : EuclideanSphere D) :
    sphericalPotential f (ω.map (L.sphereEquiv 1).toEmbedding) (L.sphereEquiv 1 x) =
      sphericalPotential f ω x := by
  rw [sphericalPotential_def, sphericalPotential_def, sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Equiv.coe_toEmbedding, LinearIsometryEquiv.coe_sphereEquiv_apply,
    LinearIsometryEquiv.coe_sphereEquiv_apply, ← map_sub, L.norm_map]

/-- Orthogonal invariance of `minPotential` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem minPotential_map_sphereEquiv (f : ℝ → EReal) (ω : Finset (EuclideanSphere D)) :
    minPotential f (ω.map (L.sphereEquiv 1).toEmbedding) = minPotential f ω := by
  rw [minPotential_def, minPotential_def, ← (L.sphereEquiv 1).iInf_comp]
  exact iInf_congr fun x ↦ sphericalPotential_map_sphereEquiv L f ω x

/-- Orthogonal invariance of `offDiagDotProducts` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem offDiagDotProducts_map_sphereEquiv (ω : Finset (EuclideanSphere D)) :
    offDiagDotProducts (ω.map (L.sphereEquiv 1).toEmbedding) = offDiagDotProducts ω := by
  ext t; rw [mem_offDiagDotProducts, mem_offDiagDotProducts]; refine ⟨?_, ?_⟩
  · rintro ⟨x', hx', y', hy', hne, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hy'
    refine ⟨x, hx, y, hy, fun h ↦ hne (h ▸ rfl), ?_⟩
    rw [Equiv.coe_toEmbedding, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.coe_sphereEquiv_apply, L.inner_map_map]
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    refine ⟨(L.sphereEquiv 1).toEmbedding x, Finset.mem_map_of_mem _ hx,
      (L.sphereEquiv 1).toEmbedding y, Finset.mem_map_of_mem _ hy,
      (L.sphereEquiv 1).injective.ne hne, ?_⟩
    rw [Equiv.coe_toEmbedding, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.coe_sphereEquiv_apply, L.inner_map_map]

/-- Orthogonal invariance of `IsStiffConfig` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem isStiffConfig_map_sphereEquiv {m : ℕ} (ω : Finset (EuclideanSphere D)) :
    IsStiffConfig m (ω.map (L.sphereEquiv 1).toEmbedding) ↔ IsStiffConfig m ω := by
  rw [isStiffConfig_iff, isStiffConfig_iff, isSphericalDesignSet_map_sphereEquiv,
    dualConfig_map_sphereEquiv, Set.image_nonempty]

/-- Orthogonal invariance of `IsSharpConfig` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem isSharpConfig_map_sphereEquiv {m : ℕ} (ω : Finset (EuclideanSphere D)) :
    IsSharpConfig m (ω.map (L.sphereEquiv 1).toEmbedding) ↔ IsSharpConfig m ω := by
  rw [isSharpConfig_iff, isSharpConfig_iff, isSphericalDesignSet_map_sphereEquiv,
    offDiagDotProducts_map_sphereEquiv]

/-- Orthogonal invariance of `IsStronglySharpConfig` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem isStronglySharpConfig_map_sphereEquiv {m : ℕ} (ω : Finset (EuclideanSphere D)) :
    IsStronglySharpConfig m (ω.map (L.sphereEquiv 1).toEmbedding) ↔ IsStronglySharpConfig m ω := by
  rw [isStronglySharpConfig_iff, isStronglySharpConfig_iff, isSharpConfig_map_sphereEquiv,
    isSphericalDesignSet_map_sphereEquiv]

/-- Orthogonal covariance of `IsUniversalMinimum` under `LinearIsometryEquiv.sphereEquiv`. -/
theorem isUniversalMinimum_map_sphereEquiv (ω : Finset (EuclideanSphere D))
    (xStar : EuclideanSphere D) :
    IsUniversalMinimum (ω.map (L.sphereEquiv 1).toEmbedding) (L.sphereEquiv 1 xStar) ↔
      IsUniversalMinimum ω xStar := by
  rw [isUniversalMinimum_iff, isUniversalMinimum_iff]
  refine forall₂_congr fun f _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (L.sphereEquiv 1 x)
    rwa [sphericalPotential_map_sphereEquiv, sphericalPotential_map_sphereEquiv] at hx
  · conv_rhs => rw [← (L.sphereEquiv 1).apply_symm_apply y]
    rw [sphericalPotential_map_sphereEquiv, sphericalPotential_map_sphereEquiv]
    exact h ((L.sphereEquiv 1).symm y)
end OrthogonalInvariance

end Papers.arxiv_2212_04594

end
