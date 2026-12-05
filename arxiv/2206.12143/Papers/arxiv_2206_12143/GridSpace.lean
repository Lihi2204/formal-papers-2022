module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rectangular Domain, Cell-Centered Grid, and Weighted Grid Hilbert Space

This module formalizes the geometric and functional-analytic setup for spatial finite-difference
discretizations of two-dimensional second-order parabolic Neumann boundary value problems on a
rectangle, proved strictly under standard Lean axioms:

- **Continuous rectangular geometry and parabolic Neumann problem**: open rectangle
  $\Omega = (0, l_1) \times (0, l_2)$, closure $\overline{\Omega}$, boundary $\partial\Omega$
  decomposed into four faces with unit outward normals, and the pointwise divergence-form
  parabolic homogeneous Neumann initial-boundary value problem together with smooth spatially
  constant and spatially non-constant witnesses.
- **Uniform cell-centered grid $\omega$**: mesh steps $h_d = l_d / N_d$, cell centers
  $x_{ij} = ((i + \tfrac{1}{2}) h_1, (j + \tfrac{1}{2}) h_2)$, interior vertical and horizontal
  cell-face midpoints, injectivity, and strict interiority inside $\Omega$.
- **Weighted grid Hilbert space `GridH`**: specialization of `SimpleGraph.WeightedL2` with
  constant cell-area weight $\sqrt{h_1 h_2}$, finite-sum inner product and squared-norm formulas,
  pointwise and discrete maximum-norm (`gridMaxNorm`) estimates, finite-dimensionality, and
  self-adjoint positive-operator energy inner product and squared norm (`energyInner`,
  `energyNormSq`).
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace

/-! ### 1. Rectangular Domain and Continuous Parabolic Neumann Problem -/

/-- Open rectangular computational domain $\Omega = (0, l_1) \times (0, l_2) \subset \mathbb{R}^2$
modeled in `EuclideanSpace ℝ (Fin 2)`. -/
def rectDomain (l₁ l₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ x 0 < l₁ ∧ 0 < x 1 ∧ x 1 < l₂}

theorem rectDomain_def (l₁ l₂ : ℝ) :
    rectDomain l₁ l₂ = {x | 0 < x 0 ∧ x 0 < l₁ ∧ 0 < x 1 ∧ x 1 < l₂} := by rfl

@[simp, grind =]
theorem mem_rectDomain_iff (l₁ l₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectDomain l₁ l₂ ↔ 0 < x 0 ∧ x 0 < l₁ ∧ 0 < x 1 ∧ x 1 < l₂ := by rfl

/-- The open rectangle `rectDomain l₁ l₂` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rectDomain (l₁ l₂ : ℝ) : IsOpen (rectDomain l₁ l₂) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter <|
    (isOpen_lt h0 continuous_const).inter <|
      (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

/-- For $l_1 > 0$ and $l_2 > 0$, `rectDomain l₁ l₂` contains the rectangle center
$(l_1 / 2, l_2 / 2)$. -/
theorem rectDomain_nonempty {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    (rectDomain l₁ l₂).Nonempty := by
  refine ⟨!₂[l₁ / 2, l₂ / 2], ?_⟩
  rw [mem_rectDomain_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closed rectangle $[0, l_1] \times [0, l_2] \subset \mathbb{R}^2$. -/
def rectClosure (l₁ l₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ l₁ ∧ 0 ≤ x 1 ∧ x 1 ≤ l₂}

theorem rectClosure_def (l₁ l₂ : ℝ) :
    rectClosure l₁ l₂ = {x | 0 ≤ x 0 ∧ x 0 ≤ l₁ ∧ 0 ≤ x 1 ∧ x 1 ≤ l₂} := by rfl

@[simp, grind =]
theorem mem_rectClosure_iff (l₁ l₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectClosure l₁ l₂ ↔ 0 ≤ x 0 ∧ x 0 ≤ l₁ ∧ 0 ≤ x 1 ∧ x 1 ≤ l₂ := by rfl

theorem rectDomain_subset_rectClosure (l₁ l₂ : ℝ) :
    rectDomain l₁ l₂ ⊆ rectClosure l₁ l₂ := fun _ hx ↦
  ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

/-- Boundary $\partial\Omega = \overline{\Omega} \setminus \Omega$ of the rectangle. -/
def rectBoundary (l₁ l₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rectClosure l₁ l₂ \ rectDomain l₁ l₂

theorem rectBoundary_def (l₁ l₂ : ℝ) :
    rectBoundary l₁ l₂ = rectClosure l₁ l₂ \ rectDomain l₁ l₂ := by rfl

@[simp, grind =]
theorem mem_rectBoundary_iff (l₁ l₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectBoundary l₁ l₂ ↔ x ∈ rectClosure l₁ l₂ ∧ x ∉ rectDomain l₁ l₂ := by rfl

/-- One of the four boundary sides of $[0, l_1] \times [0, l_2]$: coordinate `d : Fin 2` fixed at
`0` (`hi = false`) or at `l_d` (`hi = true`). -/
def rectSide (l₁ l₂ : ℝ) (d : Fin 2) (hi : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ rectClosure l₁ l₂ | x d = if hi then ![l₁, l₂] d else 0}

theorem rectSide_def (l₁ l₂ : ℝ) (d : Fin 2) (hi : Bool) :
    rectSide l₁ l₂ d hi = {x ∈ rectClosure l₁ l₂ | x d = if hi then ![l₁, l₂] d else 0} := by
  rfl

@[simp, grind =]
theorem mem_rectSide_iff (l₁ l₂ : ℝ) (d : Fin 2) (hi : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectSide l₁ l₂ d hi ↔
      x ∈ rectClosure l₁ l₂ ∧ x d = if hi then ![l₁, l₂] d else 0 := by rfl

/-- The four boundary sides cover `rectBoundary l₁ l₂`. -/
theorem iUnion_rectSide_eq_rectBoundary (l₁ l₂ : ℝ) :
    (⋃ (d : Fin 2) (hi : Bool), rectSide l₁ l₂ d hi) = rectBoundary l₁ l₂ := by
  ext x
  simp only [Set.mem_iUnion, mem_rectSide_iff, mem_rectBoundary_iff, mem_rectClosure_iff,
    mem_rectDomain_iff]
  constructor
  · rintro ⟨d, hi, hx, hxd⟩
    refine ⟨hx, fun hdom ↦ ?_⟩
    fin_cases d <;> cases hi <;> simp at hxd <;> linarith
  · rintro ⟨⟨hx0, hxl1, hx1, hxl2⟩, hnot⟩
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · exact ⟨0, false, ⟨hx0, hxl1, hx1, hxl2⟩, by simp [← h0]⟩
    rcases eq_or_lt_of_le hxl1 with hl1 | hl1
    · exact ⟨0, true, ⟨hx0, hxl1, hx1, hxl2⟩, by simp [hl1]⟩
    rcases eq_or_lt_of_le hx1 with h1 | h1
    · exact ⟨1, false, ⟨hx0, hxl1, hx1, hxl2⟩, by simp [← h1]⟩
    rcases eq_or_lt_of_le hxl2 with hl2 | hl2
    · exact ⟨1, true, ⟨hx0, hxl1, hx1, hxl2⟩, by simp [hl2]⟩
    exact False.elim (hnot ⟨h0, hl1, h1, hl2⟩)

/-- Unit outward normal vector $\pm e_d \in \mathbb{R}^2$ on the face `rectSide l₁ l₂ d hi`. -/
noncomputable def rectOutwardNormal (d : Fin 2) (hi : Bool) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single d (if hi then (1 : ℝ) else -1)

theorem rectOutwardNormal_def (d : Fin 2) (hi : Bool) :
    rectOutwardNormal d hi = EuclideanSpace.single d (if hi then (1 : ℝ) else -1) := by rfl

@[simp, grind =]
theorem rectOutwardNormal_apply (d i : Fin 2) (hi : Bool) :
    rectOutwardNormal d hi i = if i = d then (if hi then (1 : ℝ) else -1) else 0 := by
  simp [rectOutwardNormal]

@[simp, grind =]
theorem norm_rectOutwardNormal (d : Fin 2) (hi : Bool) :
    ‖rectOutwardNormal d hi‖ = 1 := by
  rw [rectOutwardNormal, PiLp.norm_single]
  cases hi <;> simp

/-- Classical pointwise formulation of the divergence-form second-order parabolic initial-boundary
value problem on $\Omega = (0, l_1) \times (0, l_2)$ over $(0, T]$ with homogeneous Neumann
boundary conditions $k(x) \frac{\partial u}{\partial n} = 0$ on all four sides and initial value
$u(x, 0) = u_0(x)$ on $\Omega$. Every Fréchet and time derivative is paired with explicit
differentiability so totalized zero defaults cannot satisfy the predicate vacuously. -/
def IsContinuousParabolicNeumann (l₁ l₂ T : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x ∈ rectDomain l₁ l₂, ∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (u x) t ∧
    DifferentiableAt ℝ (fun z ↦ u z t) x ∧
    (∀ d : Fin 2, DifferentiableAt ℝ
      (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1)) x) ∧
    deriv (u x) t -
      ∑ d : Fin 2,
        fderiv ℝ (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1))
          x (EuclideanSpace.single d 1) +
      c x * u x t = f x t) ∧
  (∀ (d : Fin 2) (hi : Bool), ∀ x ∈ rectSide l₁ l₂ d hi, ∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (fun z ↦ u z t) x ∧
    k x * fderiv ℝ (fun z ↦ u z t) x (rectOutwardNormal d hi) = 0) ∧
  (∀ x ∈ rectDomain l₁ l₂, u x 0 = u₀ x)

theorem isContinuousParabolicNeumann_def (l₁ l₂ T : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsContinuousParabolicNeumann l₁ l₂ T k c f u₀ u =
      ((∀ x ∈ rectDomain l₁ l₂, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (u x) t ∧
        DifferentiableAt ℝ (fun z ↦ u z t) x ∧
        (∀ d : Fin 2, DifferentiableAt ℝ
          (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1)) x) ∧
        deriv (u x) t -
          ∑ d : Fin 2,
            fderiv ℝ (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1))
              x (EuclideanSpace.single d 1) +
          c x * u x t = f x t) ∧
      (∀ (d : Fin 2) (hi : Bool), ∀ x ∈ rectSide l₁ l₂ d hi, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun z ↦ u z t) x ∧
        k x * fderiv ℝ (fun z ↦ u z t) x (rectOutwardNormal d hi) = 0) ∧
      (∀ x ∈ rectDomain l₁ l₂, u x 0 = u₀ x)) := by rfl

@[simp, grind =]
theorem isContinuousParabolicNeumann_iff (l₁ l₂ T : ℝ) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsContinuousParabolicNeumann l₁ l₂ T k c f u₀ u ↔
      (∀ x ∈ rectDomain l₁ l₂, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (u x) t ∧
        DifferentiableAt ℝ (fun z ↦ u z t) x ∧
        (∀ d : Fin 2, DifferentiableAt ℝ
          (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1)) x) ∧
        deriv (u x) t -
          ∑ d : Fin 2,
            fderiv ℝ (fun y ↦ k y * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single d 1))
              x (EuclideanSpace.single d 1) +
          c x * u x t = f x t) ∧
      (∀ (d : Fin 2) (hi : Bool), ∀ x ∈ rectSide l₁ l₂ d hi, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun z ↦ u z t) x ∧
        k x * fderiv ℝ (fun z ↦ u z t) x (rectOutwardNormal d hi) = 0) ∧
      (∀ x ∈ rectDomain l₁ l₂, u x 0 = u₀ x) := by rfl

/-- Spatially homogeneous decay solution $u(x, t) = e^{-c_0 t}$ of `IsContinuousParabolicNeumann`
for constant coefficients $k(x) = k_0$, $c(x) = c_0$, zero forcing $f = 0$, and unit initial data
$u_0 = 1$. -/
theorem isContinuousParabolicNeumann_exp_decay (l₁ l₂ T k₀ c₀ : ℝ) :
    IsContinuousParabolicNeumann l₁ l₂ T (fun _ ↦ k₀) (fun _ ↦ c₀)
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ t ↦ Real.exp (-c₀ * t)) := by
  rw [isContinuousParabolicNeumann_iff]
  refine ⟨fun x _ t _ ↦ ?_, fun d hi x _ t _ ↦ ?_, fun _ _ ↦ by simp⟩
  · have hdt : HasDerivAt (fun s ↦ Real.exp (-c₀ * s)) (Real.exp (-c₀ * t) * -c₀) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c₀)).exp
    refine ⟨hdt.differentiableAt, differentiableAt_const _, fun d ↦ ?_, ?_⟩
    · have hd : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          k₀ * fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c₀ * t)) y
            (EuclideanSpace.single d 1)) = fun _ ↦ 0 := by ext y; simp
      rw [hd]
      exact differentiableAt_const 0
    · have hsum : (∑ d : Fin 2,
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
            k₀ * fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c₀ * t)) y
              (EuclideanSpace.single d 1)) x (EuclideanSpace.single d 1)) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have hd : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            k₀ * fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c₀ * t)) y
              (EuclideanSpace.single d 1)) = fun _ ↦ 0 := by ext y; simp
        rw [hd]
        simp
      rw [hdt.deriv, hsum]
      ring
  · refine ⟨differentiableAt_const _, ?_⟩
    simp

/-- Concrete unit-coefficient separation witness $u(x, t) = e^{-t}$ with $k = 1$, $c = 1$,
$f = 0$, and $u_0 = 1$. -/
theorem isContinuousParabolicNeumann_exp_neg (l₁ l₂ T : ℝ) :
    IsContinuousParabolicNeumann l₁ l₂ T (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ t ↦ Real.exp (-t)) := by
  simpa using isContinuousParabolicNeumann_exp_decay l₁ l₂ T 1 1

private noncomputable def cubicNeumannProfile (l₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * l₁ * (x 0 * x 0) - 2 * ((x 0 * x 0) * x 0)

private lemma hasFDerivAt_cubicNeumannProfile (l₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cubicNeumannProfile l₁)
      ((6 * l₁ * x 0 - 6 * (x 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hp₀ : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p₀ y * p₀ y)
      (p₀ x • p₀ + p₀ x • p₀) x := hp₀.mul hp₀
  have hcube : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p₀ y * p₀ y) * p₀ y)
      ((p₀ x * p₀ x) • p₀ + p₀ x • (p₀ x • p₀ + p₀ x • p₀)) x := hsq.mul hp₀
  have h1 := hsq.const_mul (3 * l₁)
  have h2 := hcube.const_mul (2 : ℝ)
  have hsub := h1.sub h2
  refine hsub.congr_fderiv ?_
  ext v
  simp [p₀]
  ring

/-- Spatially non-constant smooth witness $u(x, t) = (3 l_1 x_0^2 - 2 x_0^3) e^{-t}$ for $k = 1$,
$c = 1$, with strictly nonzero interior spatial gradient and forcing on `rectDomain l₁ l₂` while
satisfying all four homogeneous Neumann boundary conditions. -/
theorem exists_spatiallyNonconstant_isContinuousParabolicNeumann
    {l₁ l₂ T : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hT : 0 < T) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      IsContinuousParabolicNeumann l₁ l₂ T (fun _ ↦ 1) (fun _ ↦ 1) f u₀ u ∧
      (∃ x ∈ rectDomain l₁ l₂, ∃ t ∈ Set.Ioc 0 T,
        fderiv ℝ (fun z ↦ u z t) x (EuclideanSpace.single 0 1) ≠ 0 ∧ f x t ≠ 0) := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ cubicNeumannProfile l₁ x * Real.exp (-t)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun x t ↦ -(6 * l₁ - 12 * x 0) * Real.exp (-t)
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := cubicNeumannProfile l₁
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hfu : ∀ y t, HasFDerivAt (fun z ↦ u z t)
      ((Real.exp (-t) * (6 * l₁ * y 0 - 6 * (y 0) ^ 2)) • p₀) y := fun y t ↦ by
    refine ((hasFDerivAt_cubicNeumannProfile l₁ y).mul_const (Real.exp (-t))).congr_fderiv ?_
    ext v
    simp [p₀]
    ring
  refine ⟨f, u₀, u, ?_, ?_⟩
  · rw [isContinuousParabolicNeumann_iff]
    refine ⟨fun x _ t _ ↦ ?_, fun d hi x hx t _ ↦ ?_, fun x _ ↦ by simp [u, u₀]⟩
    · have hdt : HasDerivAt (u x) (-cubicNeumannProfile l₁ x * Real.exp (-t)) t := by
        have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        simpa [u, mul_neg] using hexp.const_mul (cubicNeumannProfile l₁ x)
      have hflux0 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (1 : ℝ) * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single 0 1))
          ((Real.exp (-t) * (6 * l₁ - 12 * x 0)) • p₀) x := by
        have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (1 : ℝ) * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single 0 1)) =
            fun y ↦ Real.exp (-t) * (6 * l₁ * p₀ y - 6 * (p₀ y * p₀ y)) := by
          ext y
          rw [(hfu y t).fderiv]
          simp [p₀, sq]
        rw [heq]
        have hp₀ : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
        have hlin := hp₀.const_mul (6 * l₁)
        have hsq := (hp₀.mul hp₀).const_mul (6 : ℝ)
        refine ((hlin.sub hsq).const_mul (Real.exp (-t))).congr_fderiv ?_
        ext v
        simp [p₀]
        ring
      have hflux1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 : ℝ) * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single 1 1)) = fun _ ↦ 0 := by
        ext y
        rw [(hfu y t).fderiv]
        simp [p₀]
      refine ⟨hdt.differentiableAt, (hfu x t).differentiableAt, fun d ↦ ?_, ?_⟩
      · fin_cases d
        · exact hflux0.differentiableAt
        · change DifferentiableAt ℝ
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              (1 : ℝ) * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single 1 1)) x
          rw [hflux1]; exact differentiableAt_const 0
      · rw [hdt.deriv, Fin.sum_univ_two, hflux0.fderiv, hflux1]
        simp [p₀, u, f, cubicNeumannProfile]
        ring
    · refine ⟨(hfu x t).differentiableAt, ?_⟩
      rw [(hfu x t).fderiv]
      rw [mem_rectSide_iff] at hx
      rcases hx with ⟨_, hxd⟩
      fin_cases d
      · cases hi <;> simp at hxd <;> simp [p₀, rectOutwardNormal, hxd]
        ring
      · simp [p₀, rectOutwardNormal]
  · refine ⟨!₂[l₁ / 4, l₂ / 2], ?_, T, Set.right_mem_Ioc.mpr hT, ?_, ?_⟩
    · rw [mem_rectDomain_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [(hfu !₂[l₁ / 4, l₂ / 2] T).fderiv]
      simp only [p₀, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, Matrix.cons_val_zero, smul_eq_mul, mul_one]
      have hpos : 0 < 6 * l₁ * (l₁ / 4) - 6 * (l₁ / 4) ^ 2 := by nlinarith
      exact mul_ne_zero (Real.exp_pos (-T)).ne' hpos.ne'
    · simp only [f, Matrix.cons_val_zero]
      have hlin : -(6 * l₁ - 12 * (l₁ / 4)) = -3 * l₁ := by ring
      rw [hlin]
      exact mul_ne_zero (by linarith) (Real.exp_pos (-T)).ne'

/-! ### 2. Uniform Cell-Centered Grid $\omega$ and Face Midpoints -/

/-- Uniform spatial grid step $h = l / N$ on an interval $(0, l)$ divided into $N$ cells. -/
noncomputable def gridStep (l : ℝ) (N : ℕ) : ℝ := l / (N : ℝ)

theorem gridStep_def (l : ℝ) (N : ℕ) : gridStep l N = l / (N : ℝ) := by rfl

theorem gridStep_pos {l : ℝ} {N : ℕ} (hl : 0 < l) (hN : N ≠ 0) : 0 < gridStep l N :=
  div_pos hl (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

theorem nsmul_gridStep (l : ℝ) {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * gridStep l N = l :=
  mul_div_cancel₀ l (Nat.cast_ne_zero.mpr hN)

theorem gridStep_mul_natCast (l : ℝ) {N : ℕ} (hN : N ≠ 0) : gridStep l N * (N : ℝ) = l :=
  div_mul_cancel₀ l (Nat.cast_ne_zero.mpr hN)

/-- Cell-centered grid node $x_{ij} = ((i + \tfrac{1}{2}) h_1, (j + \tfrac{1}{2}) h_2) \in
\mathbb{R}^2$ for zero-indexed cell indices `p : Fin N₁ × Fin N₂`. -/
noncomputable def gridNode {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (p : Fin N₁ × Fin N₂) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[((p.1.1 : ℝ) + 1 / 2) * h₁, ((p.2.1 : ℝ) + 1 / 2) * h₂]

theorem gridNode_def {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (p : Fin N₁ × Fin N₂) :
    gridNode h₁ h₂ p = !₂[((p.1.1 : ℝ) + 1 / 2) * h₁, ((p.2.1 : ℝ) + 1 / 2) * h₂] := by rfl

@[simp, grind =]
theorem gridNode_apply_zero {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (p : Fin N₁ × Fin N₂) :
    gridNode h₁ h₂ p 0 = ((p.1.1 : ℝ) + 1 / 2) * h₁ := by rfl

@[simp, grind =]
theorem gridNode_apply_one {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (p : Fin N₁ × Fin N₂) :
    gridNode h₁ h₂ p 1 = ((p.2.1 : ℝ) + 1 / 2) * h₂ := by rfl

/-- When both grid steps are nonzero, `gridNode h₁ h₂` is injective on `Fin N₁ × Fin N₂`. -/
theorem gridNode_injective {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    Function.Injective (gridNode (N₁ := N₁) (N₂ := N₂) h₁ h₂) := by
  intro p q hpq
  have h0 : gridNode h₁ h₂ p 0 = gridNode h₁ h₂ q 0 := congrArg (fun x ↦ x 0) hpq
  have h1 : gridNode h₁ h₂ p 1 = gridNode h₁ h₂ q 1 := congrArg (fun x ↦ x 1) hpq
  simp only [gridNode_apply_zero, gridNode_apply_one] at h0 h1
  have hi : (p.1.1 : ℝ) = (q.1.1 : ℝ) := by linarith [mul_right_cancel₀ hh₁ h0]
  have hj : (p.2.1 : ℝ) = (q.2.1 : ℝ) := by linarith [mul_right_cancel₀ hh₂ h1]
  exact Prod.ext (Fin.ext (Nat.cast_injective hi)) (Fin.ext (Nat.cast_injective hj))

/-- Every cell-centered node lies strictly inside `rectDomain l₁ l₂` whenever $h_d > 0$ and
$N_d h_d = l_d$. -/
theorem gridNode_mem_rectDomain_of_mul_eq {N₁ N₂ : ℕ} {h₁ h₂ l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (p : Fin N₁ × Fin N₂) :
    gridNode h₁ h₂ p ∈ rectDomain l₁ l₂ := by
  rw [mem_rectDomain_iff, gridNode_apply_zero, gridNode_apply_one]
  have hi_le : (p.1.1 : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.1.2
  have hj_le : (p.2.1 : ℝ) + 1 ≤ (N₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.2.2
  have hi_nonneg : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
  have hj_nonneg : (0 : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_pos (by linarith) hh₁, ?_, mul_pos (by linarith) hh₂, ?_⟩
  · calc ((p.1.1 : ℝ) + 1 / 2) * h₁ < (N₁ : ℝ) * h₁ :=
          mul_lt_mul_of_pos_right (by linarith) hh₁
      _ = l₁ := hl₁
  · calc ((p.2.1 : ℝ) + 1 / 2) * h₂ < (N₂ : ℝ) * h₂ :=
          mul_lt_mul_of_pos_right (by linarith) hh₂
      _ = l₂ := hl₂

/-- Every cell-centered node with steps `gridStep l₁ N₁` and `gridStep l₂ N₂` lies strictly inside
`rectDomain l₁ l₂`. -/
theorem gridNode_mem_rectDomain {N₁ N₂ : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (p : Fin N₁ × Fin N₂) :
    gridNode (gridStep l₁ N₁) (gridStep l₂ N₂) p ∈ rectDomain l₁ l₂ := by
  have hN₁ : N₁ ≠ 0 := (Fin.pos p.1).ne'
  have hN₂ : N₂ ≠ 0 := (Fin.pos p.2).ne'
  exact gridNode_mem_rectDomain_of_mul_eq (gridStep_pos hl₁ hN₁) (gridStep_pos hl₂ hN₂)
    (nsmul_gridStep l₁ hN₁) (nsmul_gridStep l₂ hN₂) p

/-- Midpoint $((i + 1) h_1, (j + \tfrac{1}{2}) h_2)$ of the interior vertical cell face between
nodes $(i, j)$ and $(i + 1, j)$. -/
noncomputable def faceMidX {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin (N₁ - 1)) (j : Fin N₂) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[((i.1 : ℝ) + 1) * h₁, ((j.1 : ℝ) + 1 / 2) * h₂]

theorem faceMidX_def {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin (N₁ - 1)) (j : Fin N₂) :
    faceMidX h₁ h₂ i j = !₂[((i.1 : ℝ) + 1) * h₁, ((j.1 : ℝ) + 1 / 2) * h₂] := by rfl

@[simp, grind =]
theorem faceMidX_apply_zero {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin (N₁ - 1)) (j : Fin N₂) :
    faceMidX h₁ h₂ i j 0 = ((i.1 : ℝ) + 1) * h₁ := by rfl

@[simp, grind =]
theorem faceMidX_apply_one {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin (N₁ - 1)) (j : Fin N₂) :
    faceMidX h₁ h₂ i j 1 = ((j.1 : ℝ) + 1 / 2) * h₂ := by rfl

theorem faceMidX_mem_rectDomain_of_mul_eq {N₁ N₂ : ℕ} {h₁ h₂ l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (i : Fin (N₁ - 1)) (j : Fin N₂) :
    faceMidX h₁ h₂ i j ∈ rectDomain l₁ l₂ := by
  rw [mem_rectDomain_iff, faceMidX_apply_zero, faceMidX_apply_one]
  have hi_lt : i.1 + 1 < N₁ := by omega
  have hi_cast : (i.1 : ℝ) + 1 < (N₁ : ℝ) := by exact_mod_cast hi_lt
  have hj_le : (j.1 : ℝ) + 1 ≤ (N₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hi_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hj_nonneg : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_pos (by linarith) hh₁, ?_, mul_pos (by linarith) hh₂, ?_⟩
  · calc ((i.1 : ℝ) + 1) * h₁ < (N₁ : ℝ) * h₁ := mul_lt_mul_of_pos_right hi_cast hh₁
      _ = l₁ := hl₁
  · calc ((j.1 : ℝ) + 1 / 2) * h₂ < (N₂ : ℝ) * h₂ :=
          mul_lt_mul_of_pos_right (by linarith) hh₂
      _ = l₂ := hl₂

theorem faceMidX_mem_rectDomain {N₁ N₂ : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (i : Fin (N₁ - 1)) (j : Fin N₂) :
    faceMidX (gridStep l₁ N₁) (gridStep l₂ N₂) i j ∈ rectDomain l₁ l₂ := by
  have hN₁ : N₁ ≠ 0 := by have := i.2; omega
  have hN₂ : N₂ ≠ 0 := (Fin.pos j).ne'
  exact faceMidX_mem_rectDomain_of_mul_eq (gridStep_pos hl₁ hN₁) (gridStep_pos hl₂ hN₂)
    (nsmul_gridStep l₁ hN₁) (nsmul_gridStep l₂ hN₂) i j

/-- Midpoint $((i + \tfrac{1}{2}) h_1, (j + 1) h_2)$ of the interior horizontal cell face between
nodes $(i, j)$ and $(i, j + 1)$. -/
noncomputable def faceMidY {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin N₁) (j : Fin (N₂ - 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[((i.1 : ℝ) + 1 / 2) * h₁, ((j.1 : ℝ) + 1) * h₂]

theorem faceMidY_def {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin N₁) (j : Fin (N₂ - 1)) :
    faceMidY h₁ h₂ i j = !₂[((i.1 : ℝ) + 1 / 2) * h₁, ((j.1 : ℝ) + 1) * h₂] := by rfl

@[simp, grind =]
theorem faceMidY_apply_zero {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin N₁) (j : Fin (N₂ - 1)) :
    faceMidY h₁ h₂ i j 0 = ((i.1 : ℝ) + 1 / 2) * h₁ := by rfl

@[simp, grind =]
theorem faceMidY_apply_one {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) (i : Fin N₁) (j : Fin (N₂ - 1)) :
    faceMidY h₁ h₂ i j 1 = ((j.1 : ℝ) + 1) * h₂ := by rfl

theorem faceMidY_mem_rectDomain_of_mul_eq {N₁ N₂ : ℕ} {h₁ h₂ l₁ l₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (i : Fin N₁) (j : Fin (N₂ - 1)) :
    faceMidY h₁ h₂ i j ∈ rectDomain l₁ l₂ := by
  rw [mem_rectDomain_iff, faceMidY_apply_zero, faceMidY_apply_one]
  have hi_le : (i.1 : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  have hj_lt : j.1 + 1 < N₂ := by omega
  have hj_cast : (j.1 : ℝ) + 1 < (N₂ : ℝ) := by exact_mod_cast hj_lt
  have hi_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hj_nonneg : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_pos (by linarith) hh₁, ?_, mul_pos (by linarith) hh₂, ?_⟩
  · calc ((i.1 : ℝ) + 1 / 2) * h₁ < (N₁ : ℝ) * h₁ :=
          mul_lt_mul_of_pos_right (by linarith) hh₁
      _ = l₁ := hl₁
  · calc ((j.1 : ℝ) + 1) * h₂ < (N₂ : ℝ) * h₂ := mul_lt_mul_of_pos_right hj_cast hh₂
      _ = l₂ := hl₂

theorem faceMidY_mem_rectDomain {N₁ N₂ : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (i : Fin N₁) (j : Fin (N₂ - 1)) :
    faceMidY (gridStep l₁ N₁) (gridStep l₂ N₂) i j ∈ rectDomain l₁ l₂ := by
  have hN₁ : N₁ ≠ 0 := (Fin.pos i).ne'
  have hN₂ : N₂ ≠ 0 := by have := j.2; omega
  exact faceMidY_mem_rectDomain_of_mul_eq (gridStep_pos hl₁ hN₁) (gridStep_pos hl₂ hN₂)
    (nsmul_gridStep l₁ hN₁) (nsmul_gridStep l₂ hN₂) i j

/-! ### 3. Weighted Grid Hilbert Space `GridH` and Norm Bridges -/

/-- Constant vertex weight $\omega(p) = \sqrt{h_1 h_2}$ on `Fin N₁ × Fin N₂` whose square equals
the cell area $h_1 h_2$. -/
noncomputable def gridWeight (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) (_ : Fin N₁ × Fin N₂) : ℝ :=
  Real.sqrt (h₁ * h₂)

theorem gridWeight_def (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) :
    gridWeight N₁ N₂ h₁ h₂ = fun _ ↦ Real.sqrt (h₁ * h₂) := by rfl

@[simp, grind =]
theorem gridWeight_apply (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) (p : Fin N₁ × Fin N₂) :
    gridWeight N₁ N₂ h₁ h₂ p = Real.sqrt (h₁ * h₂) := by rfl

theorem gridWeight_pos (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (p : Fin N₁ × Fin N₂) : 0 < gridWeight N₁ N₂ h₁ h₂ p :=
  Real.sqrt_pos.mpr (mul_pos hh₁ hh₂)

theorem gridWeight_sq (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (p : Fin N₁ × Fin N₂) : (gridWeight N₁ N₂ h₁ h₂ p) ^ 2 = h₁ * h₂ :=
  Real.sq_sqrt (mul_nonneg hh₁ hh₂)

/-- Finite-dimensional Hilbert space $H$ of real grid functions on `Fin N₁ × Fin N₂` equipped with
the cell-area inner product $(y, v) = \sum_{p} y(p) v(p) h_1 h_2$, realized canonically via
`SimpleGraph.WeightedL2`. -/
abbrev GridH (N₁ N₂ : ℕ) (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) : Type :=
  SimpleGraph.WeightedL2 (gridWeight N₁ N₂ h₁ h₂) (gridWeight_pos N₁ N₂ hh₁ hh₂)

theorem gridH_ext {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    {u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂} (h : ∀ p : Fin N₁ × Fin N₂, u p = v p) : u = v :=
  SimpleGraph.weightedL2_ext h

/-- Lift any raw grid function `f : Fin N₁ × Fin N₂ → ℝ` into `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridFunOf {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f : Fin N₁ × Fin N₂ → ℝ) : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  SimpleGraph.weightedL2OfFun (gridWeight N₁ N₂ h₁ h₂) (gridWeight_pos N₁ N₂ hh₁ hh₂) f
    Summable.of_finite

theorem gridFunOf_def {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f : Fin N₁ × Fin N₂ → ℝ) :
    gridFunOf hh₁ hh₂ f =
      SimpleGraph.weightedL2OfFun (gridWeight N₁ N₂ h₁ h₂) (gridWeight_pos N₁ N₂ hh₁ hh₂) f
        Summable.of_finite := by rfl

@[simp, grind =]
theorem gridFunOf_apply {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f : Fin N₁ × Fin N₂ → ℝ) (p : Fin N₁ × Fin N₂) :
    gridFunOf hh₁ hh₂ f p = f p :=
  SimpleGraph.weightedL2OfFun_apply _ _ f _ p

@[simp, grind =]
theorem gridFunOf_add {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f g : Fin N₁ × Fin N₂ → ℝ) :
    gridFunOf hh₁ hh₂ (f + g) = gridFunOf hh₁ hh₂ f + gridFunOf hh₁ hh₂ g := by
  ext p; simp

@[simp, grind =]
theorem gridFunOf_smul {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (c : ℝ) (f : Fin N₁ × Fin N₂ → ℝ) :
    gridFunOf hh₁ hh₂ (c • f) = c • gridFunOf hh₁ hh₂ f := by
  ext p; simp

@[simp, grind =]
theorem gridFunOf_zero {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    gridFunOf (N₁ := N₁) (N₂ := N₂) hh₁ hh₂ 0 = 0 := by
  ext p; simp

@[simp, grind =]
theorem gridFunOf_neg {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f : Fin N₁ × Fin N₂ → ℝ) :
    gridFunOf hh₁ hh₂ (-f) = -gridFunOf hh₁ hh₂ f := by
  ext p; simp

@[simp, grind =]
theorem gridFunOf_sub {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f g : Fin N₁ × Fin N₂ → ℝ) :
    gridFunOf hh₁ hh₂ (f - g) = gridFunOf hh₁ hh₂ f - gridFunOf hh₁ hh₂ g := by
  ext p; simp

@[simp, grind =]
theorem gridFunOf_eq_self {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridFunOf hh₁ hh₂ (v : Fin N₁ × Fin N₂ → ℝ) = v := by
  ext p; simp

/-- Linear equivalence between `Fin N₁ × Fin N₂ → ℝ` and `GridH N₁ N₂ h₁ h₂ hh₁ hh₂`. -/
noncomputable def gridFunLinearEquiv (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    (Fin N₁ × Fin N₂ → ℝ) ≃ₗ[ℝ] GridH N₁ N₂ h₁ h₂ hh₁ hh₂ where
  toFun := gridFunOf hh₁ hh₂
  invFun v := v
  left_inv f := by ext p; simp
  right_inv v := gridFunOf_eq_self hh₁ hh₂ v
  map_add' := gridFunOf_add hh₁ hh₂
  map_smul' := gridFunOf_smul hh₁ hh₂

@[simp, grind =]
theorem gridFunLinearEquiv_apply (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (f : Fin N₁ × Fin N₂ → ℝ) :
    gridFunLinearEquiv N₁ N₂ hh₁ hh₂ f = gridFunOf hh₁ hh₂ f := by rfl

@[simp, grind =]
theorem gridFunLinearEquiv_symm_apply (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (p : Fin N₁ × Fin N₂) :
    (gridFunLinearEquiv N₁ N₂ hh₁ hh₂).symm v p = v p := by rfl

/-- `GridH N₁ N₂ h₁ h₂ hh₁ hh₂` is finite-dimensional over `ℝ`. -/
scoped instance instFiniteDimensionalGridH (N₁ N₂ : ℕ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    FiniteDimensional ℝ (GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :=
  LinearEquiv.finiteDimensional (gridFunLinearEquiv N₁ N₂ hh₁ hh₂)

theorem finrank_gridH (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    Module.finrank ℝ (GridH N₁ N₂ h₁ h₂ hh₁ hh₂) = N₁ * N₂ := by
  rw [← (gridFunLinearEquiv N₁ N₂ hh₁ hh₂).finrank_eq]
  simp

/-- Sample a spatial function `g : EuclideanSpace ℝ (Fin 2) → ℝ` on the cell-centered grid nodes
to obtain an element of `GridH`. -/
noncomputable def gridSample (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : GridH N₁ N₂ h₁ h₂ hh₁ hh₂ :=
  gridFunOf hh₁ hh₂ fun p ↦ g (gridNode h₁ h₂ p)

theorem gridSample_def (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridSample N₁ N₂ hh₁ hh₂ g = gridFunOf hh₁ hh₂ fun p ↦ g (gridNode h₁ h₂ p) := by rfl

@[simp, grind =]
theorem gridSample_apply (N₁ N₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (p : Fin N₁ × Fin N₂) :
    gridSample N₁ N₂ hh₁ hh₂ g p = g (gridNode h₁ h₂ p) := by
  rw [gridSample_def, gridFunOf_apply]

/-- Finite-sum formula for the weighted inner product on `GridH`:
$\langle y, v \rangle = \sum_{p} y(p) v(p) (h_1 h_2)$. -/
theorem gridH_inner_eq_sum {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    (y v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ⟪y, v⟫_ℝ = ∑ p : Fin N₁ × Fin N₂, y p * v p * (h₁ * h₂) := by
  rw [SimpleGraph.weightedL2_inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gridWeight_sq N₁ N₂ hh₁.le hh₂.le p]
  ring

/-- Finite-sum formula for the squared norm on `GridH`:
$\|v\|^2 = \sum_{p} v(p)^2 (h_1 h_2)$. -/
theorem gridH_norm_sq_eq_sum {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖v‖ ^ 2 = ∑ p : Fin N₁ × Fin N₂, v p ^ 2 * (h₁ * h₂) := by
  rw [← real_inner_self_eq_norm_sq, gridH_inner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise bound $|v(p)| \le (h_1 h_2)^{-1/2} \|v\|$ for every grid node `p`. -/
theorem gridH_abs_apply_le {N₁ N₂ : ℕ} {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (p : Fin N₁ × Fin N₂) :
    |v p| ≤ (Real.sqrt (h₁ * h₂))⁻¹ * ‖v‖ := by
  have hprod : 0 < h₁ * h₂ := mul_pos hh₁ hh₂
  have hsqrt : 0 < Real.sqrt (h₁ * h₂) := Real.sqrt_pos.mpr hprod
  have hsingle : v p ^ 2 * (h₁ * h₂) ≤ ‖v‖ ^ 2 := by
    rw [gridH_norm_sq_eq_sum]
    exact Finset.single_le_sum (fun q _ ↦ mul_nonneg (sq_nonneg (v q)) hprod.le)
      (Finset.mem_univ p)
  have hsq : (|v p| * Real.sqrt (h₁ * h₂)) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hprod.le]
    exact hsingle
  have hmul : |v p| * Real.sqrt (h₁ * h₂) ≤ ‖v‖ := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (abs_nonneg _) hsqrt.le),
      Real.sqrt_sq (norm_nonneg v)] at this
  calc |v p| = (Real.sqrt (h₁ * h₂))⁻¹ * (|v p| * Real.sqrt (h₁ * h₂)) := by
        field_simp [hsqrt.ne']
    _ ≤ (Real.sqrt (h₁ * h₂))⁻¹ * ‖v‖ :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hsqrt.le)

section GridMaxNorm

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {h₁ h₂ : ℝ} {hh₁ : 0 < h₁} {hh₂ : 0 < h₂}

/-- Discrete maximum norm $\|v\|_\infty = \max_{p \in \omega} |v(p)|$ on a nonempty grid
(`[NeZero N₁] [NeZero N₂]`). -/
noncomputable def gridMaxNorm (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ |v p|

theorem gridMaxNorm_def (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm v = Finset.univ.sup' Finset.univ_nonempty fun p ↦ |v p| := by rfl

theorem abs_apply_le_gridMaxNorm (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (p : Fin N₁ × Fin N₂) :
    |v p| ≤ gridMaxNorm v :=
  Finset.le_sup' (fun q : Fin N₁ × Fin N₂ ↦ |v q|) (Finset.mem_univ p)

theorem gridMaxNorm_le_iff (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) (M : ℝ) :
    gridMaxNorm v ≤ M ↔ ∀ p : Fin N₁ × Fin N₂, |v p| ≤ M := by
  rw [gridMaxNorm_def]; simp [Finset.sup'_le_iff]

theorem gridMaxNorm_nonneg (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) : 0 ≤ gridMaxNorm v :=
  le_trans (abs_nonneg _) (abs_apply_le_gridMaxNorm v (0, 0))

@[simp, grind =]
theorem gridMaxNorm_zero : gridMaxNorm (0 : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) = 0 := by
  refine le_antisymm ((gridMaxNorm_le_iff 0 0).mpr fun p ↦ by simp) (gridMaxNorm_nonneg 0)

theorem gridMaxNorm_add_le (u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm (u + v) ≤ gridMaxNorm u + gridMaxNorm v := by
  rw [gridMaxNorm_le_iff]; intro p; rw [SimpleGraph.weightedL2_apply_add]
  exact (abs_add_le (u p) (v p)).trans
    (add_le_add (abs_apply_le_gridMaxNorm u p) (abs_apply_le_gridMaxNorm v p))

@[simp, grind =]
theorem gridMaxNorm_neg (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm (-v) = gridMaxNorm v := by
  refine le_antisymm ((gridMaxNorm_le_iff _ _).mpr fun p ↦ by simp [abs_apply_le_gridMaxNorm]) ?_
  rw [gridMaxNorm_le_iff]; intro p; simpa using abs_apply_le_gridMaxNorm (-v) p

theorem gridMaxNorm_sub_le (u v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm (u - v) ≤ gridMaxNorm u + gridMaxNorm v := by
  rw [sub_eq_add_neg, ← gridMaxNorm_neg v]; exact gridMaxNorm_add_le u (-v)

theorem gridMaxNorm_smul (c : ℝ) (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm (c • v) = |c| * gridMaxNorm v := by
  apply le_antisymm
  · rw [gridMaxNorm_le_iff]; intro p; rw [SimpleGraph.weightedL2_apply_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_gridMaxNorm v p) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos, gridMaxNorm_le_iff]; intro p
      have h := abs_apply_le_gridMaxNorm (c • v) p
      rw [SimpleGraph.weightedL2_apply_smul, abs_mul] at h
      exact (le_div_iff₀' hcpos).mpr h

theorem gridMaxNorm_eq_zero_iff (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ gridH_ext fun p ↦ ?_, fun h ↦ by rw [h, gridMaxNorm_zero]⟩
  have hp := abs_apply_le_gridMaxNorm v p
  rw [h, abs_nonpos_iff] at hp; simpa using hp

theorem gridMaxNorm_le_inv_sqrt_mul_norm (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    gridMaxNorm v ≤ (Real.sqrt (h₁ * h₂))⁻¹ * ‖v‖ :=
  (gridMaxNorm_le_iff v _).mpr (gridH_abs_apply_le v)

/-- Comparison $\|v\| \le \sqrt{N_1 N_2 h_1 h_2}\, \|v\|_\infty$ between the weighted $L^2$ grid
norm and the discrete maximum norm. -/
theorem gridH_norm_le_sqrt_area_mul_gridMaxNorm (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖v‖ ≤ Real.sqrt ((N₁ : ℝ) * N₂ * h₁ * h₂) * gridMaxNorm v := by
  have hprod : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  have harea : 0 ≤ (N₁ : ℝ) * N₂ * h₁ * h₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hh₁.le) hh₂.le
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt ((N₁ : ℝ) * N₂ * h₁ * h₂) * gridMaxNorm v) ^ 2 := by
    rw [gridH_norm_sq_eq_sum]
    have hle : ∑ p : Fin N₁ × Fin N₂, v p ^ 2 * (h₁ * h₂) ≤
        ∑ _p : Fin N₁ × Fin N₂, gridMaxNorm v ^ 2 * (h₁ * h₂) := by
      refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ hprod
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_gridMaxNorm v p) 2
    refine hle.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, mul_pow, Real.sq_sqrt harea]
    ring
  have hrhs_nonneg : 0 ≤ Real.sqrt ((N₁ : ℝ) * N₂ * h₁ * h₂) * gridMaxNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (gridMaxNorm_nonneg v)
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq hrhs_nonneg] at this

theorem gridH_norm_le_sqrt_rect_area_mul_gridMaxNorm {l₁ l₂ : ℝ}
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (v : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖v‖ ≤ Real.sqrt (l₁ * l₂) * gridMaxNorm v := by
  have heq : (N₁ : ℝ) * N₂ * h₁ * h₂ = l₁ * l₂ := by
    calc (N₁ : ℝ) * N₂ * h₁ * h₂ = ((N₁ : ℝ) * h₁) * ((N₂ : ℝ) * h₂) := by ring
      _ = l₁ * l₂ := by rw [hl₁, hl₂]
  simpa [heq] using gridH_norm_le_sqrt_area_mul_gridMaxNorm v

end GridMaxNorm

/-! ### 4. Operator Energy Bilinear Form and Energy Norm -/

section EnergyNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operator-weighted energy bilinear form $(y, v)_D = \langle D y, v \rangle$ on a real inner
product space. -/
def energyInner (D : H →L[ℝ] H) (y v : H) : ℝ := ⟪D y, v⟫_ℝ

theorem energyInner_def (D : H →L[ℝ] H) (y v : H) : energyInner D y v = ⟪D y, v⟫_ℝ := by rfl

@[simp, grind =]
theorem energyInner_zero_left (D : H →L[ℝ] H) (v : H) : energyInner D 0 v = 0 := by
  simp [energyInner]

@[simp, grind =]
theorem energyInner_zero_right (D : H →L[ℝ] H) (y : H) : energyInner D y 0 = 0 := by
  simp [energyInner]

theorem energyInner_add_left (D : H →L[ℝ] H) (y₁ y₂ v : H) :
    energyInner D (y₁ + y₂) v = energyInner D y₁ v + energyInner D y₂ v := by
  simp [energyInner, inner_add_left]

theorem energyInner_add_right (D : H →L[ℝ] H) (y v₁ v₂ : H) :
    energyInner D y (v₁ + v₂) = energyInner D y v₁ + energyInner D y v₂ := by
  simp [energyInner, inner_add_right]

theorem energyInner_smul_left (D : H →L[ℝ] H) (c : ℝ) (y v : H) :
    energyInner D (c • y) v = c * energyInner D y v := by
  simp [energyInner, inner_smul_left]

theorem energyInner_smul_right (D : H →L[ℝ] H) (c : ℝ) (y v : H) :
    energyInner D y (c • v) = c * energyInner D y v := by
  simp [energyInner, inner_smul_right]

theorem energyInner_comm {D : H →L[ℝ] H} (hD : D.IsSymmetric) (y v : H) :
    energyInner D y v = energyInner D v y := by
  rw [energyInner_def, energyInner_def]; exact (hD y v).trans (real_inner_comm (D v) y)

theorem energyInner_eq_inner_right {D : H →L[ℝ] H} (hD : D.IsSymmetric) (y v : H) :
    energyInner D y v = ⟪y, D v⟫_ℝ := hD y v

/-- Operator-weighted squared energy norm $\|v\|_D^2 = \langle D v, v \rangle$ on a real inner
product space. -/
def energyNormSq (D : H →L[ℝ] H) (v : H) : ℝ := ⟪D v, v⟫_ℝ

theorem energyNormSq_def (D : H →L[ℝ] H) (v : H) : energyNormSq D v = ⟪D v, v⟫_ℝ := by rfl

theorem energyInner_self_eq_energyNormSq (D : H →L[ℝ] H) (v : H) :
    energyInner D v v = energyNormSq D v := by rfl

@[simp, grind =]
theorem energyNormSq_zero (D : H →L[ℝ] H) : energyNormSq D 0 = 0 := by simp [energyNormSq]

theorem energyNormSq_smul (D : H →L[ℝ] H) (c : ℝ) (v : H) :
    energyNormSq D (c • v) = c ^ 2 * energyNormSq D v := by
  simp [energyNormSq, inner_smul_left, inner_smul_right, sq, mul_assoc]

theorem energyNormSq_eq_inner_right {D : H →L[ℝ] H} (hD : D.IsSymmetric) (v : H) :
    energyNormSq D v = ⟪v, D v⟫_ℝ := hD v v

theorem energyNormSq_nonneg {D : H →L[ℝ] H} (hD : 0 ≤ D) (v : H) : 0 ≤ energyNormSq D v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hD; exact hD.re_inner_nonneg_left v

/-- Operator-weighted energy norm $\|v\|_D = \langle D v, v \rangle^{1/2}$ on a real inner
product space. -/
noncomputable def energyNorm (D : H →L[ℝ] H) (v : H) : ℝ := Real.sqrt (energyNormSq D v)

theorem energyNorm_def (D : H →L[ℝ] H) (v : H) :
    energyNorm D v = Real.sqrt (energyNormSq D v) := by rfl

@[simp, grind =]
theorem energyNorm_zero (D : H →L[ℝ] H) : energyNorm D 0 = 0 := by simp [energyNorm]

theorem energyNorm_nonneg (D : H →L[ℝ] H) (v : H) : 0 ≤ energyNorm D v := Real.sqrt_nonneg _

theorem sq_energyNorm {D : H →L[ℝ] H} (hD : 0 ≤ D) (v : H) :
    energyNorm D v ^ 2 = energyNormSq D v := Real.sq_sqrt (energyNormSq_nonneg hD v)

end EnergyNorm

end Papers.arxiv_2206_12143
