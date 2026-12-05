module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Core Definitions for Exterior Radial Elliptic Equations

Defines the elliptic Hessian operator assumptions, symmetric eigenvalue cones, admissible radial
solution class `Φ`, radial ODE profile problem, and asymptotic mass functional `μ(α)` for the
exterior Dirichlet problem studied in `arXiv:2206.09095`.

## Main declarations

- `Papers.arxiv_2206_09095.OpenConvexSymmetricCone`: open convex permutation-invariant cone
  `Γ ⊆ ℝⁿ` sandwiched between the positive orthant and the positive-trace half-space
  (`\eqref{Gamma}`).
- `Papers.arxiv_2206_09095.NonDegenerateCone`: the non-degeneracy condition `(1, 0, …, 0) ∉ Γ`
  excluding the linear trace cone `Γ₁`.
- `Papers.arxiv_2206_09095.IsEllipticHessianOperator`: smoothness, concavity, permutation
  symmetry, boundary vanishing, and strict ellipticity of `f` on `Γ` (`\eqref{f}`).
- `Papers.arxiv_2206_09095.AdmissibleRadialClass`: admissible radially symmetric `C¹` / `C²`
  functions `Φ` on `ℝⁿ \ B₁(0)`.
- `Papers.arxiv_2206_09095.IsExteriorRadialSolution`: admissible radial solutions to
  `f(λ(D²u)) = 1` in `ℝⁿ \ \overline{B₁(0)}` with `u = b` on `∂B₁(0)` (`\eqref{ns1}`,
  `\eqref{ns2}`).
- `Papers.arxiv_2206_09095.IsRadialOdeSol`: first-order ODE `W'(r) = (g(W(r)) - W(r)) / r` on
  `(1, ∞)` with `W(1) = α` (`\eqref{W}`, `\eqref{Wboun}`).
- `Papers.arxiv_2206_09095.asympMass`: the radial asymptotic mass `μ(α) = ∫₁^∞ s (W(s) - c_*) ds`
  (`\eqref{mualpha}`).

## Source correspondence

- `main.tex`: equations `\eqref{ns1}`, `\eqref{ns2}`,
  `\eqref{Gamma}`, `\eqref{f}`, `\eqref{c*}`, `\eqref{ns3}`, `\eqref{mualpha}`, `\eqref{W}`,
  `\eqref{Wboun}`, and the definition of `Φ` (lines 84–132, 198–206).

## Formalization notes

- `OpenConvexSymmetricCone` captures `\eqref{Gamma}` literally, while `NonDegenerateCone` supplies
  the condition `(1, 0, …, 0) ∉ Γ` needed for Lemma 2.1, Lemma 2.2, and Theorem 1.3 to hold
  (excluding `Γ₁`).
-/

@[expose] public section

namespace Papers.arxiv_2206_09095

/-- The eigenvalue vector `(β, γ, …, γ) ∈ ℝⁿ` with first entry `β` and remaining entries `γ`. -/
def oneAndConst {n : ℕ} [NeZero n] (β γ : ℝ) : Fin n → ℝ :=
  fun j ↦ if j = 0 then β else γ

/-- Definitional unfolding of `oneAndConst`. -/
theorem oneAndConst_def {n : ℕ} [NeZero n] (β γ : ℝ) :
    oneAndConst β γ = fun j : Fin n ↦ if j = 0 then β else γ := rfl

/-- Evaluation of `oneAndConst` at index `0`. -/
@[simp, grind =]
theorem oneAndConst_zero {n : ℕ} [NeZero n] (β γ : ℝ) :
    oneAndConst β γ (0 : Fin n) = β := by
  simp [oneAndConst_def]

/-- Evaluation of `oneAndConst` at an index `j ≠ 0`. -/
@[simp, grind =]
theorem oneAndConst_of_ne {n : ℕ} [NeZero n] {j : Fin n} (hj : j ≠ 0) (β γ : ℝ) :
    oneAndConst β γ j = γ := by
  simp [oneAndConst_def, hj]

/-- `oneAndConst c c` is the constant vector `fun _ ↦ c`. -/
@[simp]
theorem oneAndConst_same {n : ℕ} [NeZero n] (c : ℝ) :
    oneAndConst c c = fun _ : Fin n ↦ c := by
  ext j
  by_cases hj : j = 0 <;> simp [hj]

/-- An open convex symmetric cone `Γ ⊆ ℝⁿ` with vertex at the origin satisfying `\eqref{Gamma}`:
`{λ | ∀ j, 0 < λ j} ⊆ Γ ⊆ {λ | 0 < ∑ j, λ j}`. -/
def OpenConvexSymmetricCone (n : ℕ) (Γ : Set (Fin n → ℝ)) : Prop :=
  IsOpen Γ ∧
  Convex ℝ Γ ∧
  (∀ (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ), lam ∈ Γ → lam ∘ σ ∈ Γ) ∧
  (∀ (t : ℝ), 0 < t → ∀ lam ∈ Γ, t • lam ∈ Γ) ∧
  ({lam : Fin n → ℝ | ∀ j, 0 < lam j} ⊆ Γ) ∧
  (Γ ⊆ {lam : Fin n → ℝ | 0 < ∑ j, lam j})

/-- Definitional unfolding of `OpenConvexSymmetricCone`. -/
theorem openConvexSymmetricCone_def (n : ℕ) (Γ : Set (Fin n → ℝ)) :
    OpenConvexSymmetricCone n Γ =
      (IsOpen Γ ∧
      Convex ℝ Γ ∧
      (∀ (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ), lam ∈ Γ → lam ∘ σ ∈ Γ) ∧
      (∀ (t : ℝ), 0 < t → ∀ lam ∈ Γ, t • lam ∈ Γ) ∧
      ({lam : Fin n → ℝ | ∀ j, 0 < lam j} ⊆ Γ) ∧
      (Γ ⊆ {lam : Fin n → ℝ | 0 < ∑ j, lam j})) := rfl

/-- Non-degeneracy condition `(1, 0, …, 0) ∉ Γ` ruling out the linear trace cone `Γ₁`. -/
def NonDegenerateCone (n : ℕ) [NeZero n] (Γ : Set (Fin n → ℝ)) : Prop :=
  Pi.single (0 : Fin n) (1 : ℝ) ∉ Γ

/-- Definitional unfolding of `NonDegenerateCone`. -/
theorem nonDegenerateCone_def (n : ℕ) [NeZero n] (Γ : Set (Fin n → ℝ)) :
    NonDegenerateCone n Γ = (Pi.single (0 : Fin n) (1 : ℝ) ∉ Γ) := rfl

/-- The operator hypotheses `\eqref{f}`: `Γ` is an open convex symmetric cone, `f` is smooth on
`Γ`, continuous on `closure Γ`, concave and permutation-symmetric, strictly positive on `Γ`, zero
on `frontier Γ`, and strictly increasing in every coordinate on `Γ`. -/
def IsEllipticHessianOperator (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  OpenConvexSymmetricCone n Γ ∧
  ContDiffOn ℝ (⊤ : ℕ∞) f Γ ∧
  ContinuousOn f (closure Γ) ∧
  ConcaveOn ℝ Γ f ∧
  (∀ (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ), lam ∈ closure Γ → f (lam ∘ σ) = f lam) ∧
  (∀ lam ∈ Γ, 0 < f lam) ∧
  (∀ lam ∈ frontier Γ, f lam = 0) ∧
  (∀ (j : Fin n) (lam : Fin n → ℝ), lam ∈ Γ → 0 < fderiv ℝ f lam (Pi.single j 1))

/-- Definitional unfolding of `IsEllipticHessianOperator`. -/
theorem isEllipticHessianOperator_def (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsEllipticHessianOperator n Γ f =
      (OpenConvexSymmetricCone n Γ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f Γ ∧
      ContinuousOn f (closure Γ) ∧
      ConcaveOn ℝ Γ f ∧
      (∀ (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℝ), lam ∈ closure Γ → f (lam ∘ σ) = f lam) ∧
      (∀ lam ∈ Γ, 0 < f lam) ∧
      (∀ lam ∈ frontier Γ, f lam = 0) ∧
      (∀ (j : Fin n) (lam : Fin n → ℝ), lam ∈ Γ → 0 < fderiv ℝ f lam (Pi.single j 1))) := rfl

/-- Normalization condition `\eqref{c*}`: `(c_*, …, c_*) ∈ Γ` and `f(c_*, …, c_*) = 1`. -/
def HasUnitDiagonalValue (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (cStar : ℝ) : Prop :=
  (fun _ : Fin n ↦ cStar) ∈ Γ ∧ f (fun _ : Fin n ↦ cStar) = 1

/-- Definitional unfolding of `HasUnitDiagonalValue`. -/
theorem hasUnitDiagonalValue_def (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (cStar : ℝ) :
    HasUnitDiagonalValue n Γ f cStar =
      ((fun _ : Fin n ↦ cStar) ∈ Γ ∧ f (fun _ : Fin n ↦ cStar) = 1) := rfl

/-- The eigenvalue tuple `λ(D²u(x))` of the symmetric Hessian operator of `u` at `x`. -/
noncomputable def hessianEigenvalues {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hu : ContDiffAt ℝ 2 u x) : Fin n → ℝ :=
  (hu.isSelfAdjoint_hessianOperator.isSymmetric).eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- Definitional unfolding of `hessianEigenvalues`. -/
theorem hessianEigenvalues_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hu : ContDiffAt ℝ 2 u x) :
    hessianEigenvalues u x hu =
      (hu.isSelfAdjoint_hessianOperator.isSymmetric).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ)) := rfl

/-- A function `u` is `Γ`-admissible on `Ω` if it is `C²` on `Ω` and `λ(D²u(x)) ∈ Γ` for all
`x ∈ Ω`. -/
def IsAdmissible {n : ℕ} (Γ : Set (Fin n → ℝ)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, ∀ (hu : ContDiffAt ℝ 2 u x), hessianEigenvalues u x hu ∈ Γ

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def {n : ℕ} (Γ : Set (Fin n → ℝ)) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAdmissible Γ Ω u =
      (ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω, ∀ (hu : ContDiffAt ℝ 2 u x), hessianEigenvalues u x hu ∈ Γ) := rfl

/-- A function `u` on `Ω ⊆ ℝⁿ` is radially symmetric if `u(x) = v(‖x‖)` on `Ω` for some radial
profile `v : ℝ → ℝ`. -/
def IsRadiallySymmetric {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, ∀ x ∈ Ω, u x = v ‖x‖

/-- Definitional unfolding of `IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallySymmetric Ω u = (∃ v : ℝ → ℝ, ∀ x ∈ Ω, u x = v ‖x‖) := rfl

/-- The class `Φ` of admissible radially symmetric functions in
`C¹(ℝⁿ \ B₁(0)) ∩ C²(ℝⁿ \ \overline{B₁(0)})`. -/
def AdmissibleRadialClass (n : ℕ) (Γ : Set (Fin n → ℝ)) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | ContDiffOn ℝ 1 u (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
       IsAdmissible Γ (Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) u ∧
       IsRadiallySymmetric (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u}

/-- Membership characterization for `AdmissibleRadialClass`. -/
@[simp, grind =]
theorem mem_admissibleRadialClass_iff {n : ℕ} {Γ : Set (Fin n → ℝ)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ AdmissibleRadialClass n Γ ↔
      ContDiffOn ℝ 1 u (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
      IsAdmissible Γ (Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) u ∧
      IsRadiallySymmetric (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u :=
  Iff.rfl

/-- `u` is an admissible radial solution to the exterior Dirichlet problem
`\eqref{ns1}`–`\eqref{ns2}`: `u ∈ Φ`, `f(λ(D²u)) = 1` on `ℝⁿ \ \overline{B₁(0)}`, and `u = b` on
`∂B₁(0)`. -/
def IsExteriorRadialSolution (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  u ∈ AdmissibleRadialClass n Γ ∧
  (∀ x ∈ Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ (hu : ContDiffAt ℝ 2 u x), f (hessianEigenvalues u x hu) = 1) ∧
  (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x = b)

/-- Definitional unfolding of `IsExteriorRadialSolution`. -/
theorem isExteriorRadialSolution_def (n : ℕ) (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsExteriorRadialSolution n Γ f b u =
      (u ∈ AdmissibleRadialClass n Γ ∧
      (∀ x ∈ Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ (hu : ContDiffAt ℝ 2 u x), f (hessianEigenvalues u x hu) = 1) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x = b)) := rfl

/-- Prescribed quadratic asymptotic expansion `\eqref{ns3}` as `|x| → ∞`:
`u(x) = (c_*/2) |x|² + c + O(|x|^(2 - n))`. -/
def HasQuadraticAsymptotics (n : ℕ) (cStar c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Asymptotics.IsBigO (Bornology.cobounded (EuclideanSpace ℝ (Fin n)))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ u x - ((cStar / 2) * ‖x‖ ^ 2 + c))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ ((2 : ℝ) - (n : ℝ)))

/-- Definitional unfolding of `HasQuadraticAsymptotics`. -/
theorem hasQuadraticAsymptotics_def (n : ℕ) (cStar c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasQuadraticAsymptotics n cStar c u =
      Asymptotics.IsBigO (Bornology.cobounded (EuclideanSpace ℝ (Fin n)))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ u x - ((cStar / 2) * ‖x‖ ^ 2 + c))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ ((2 : ℝ) - (n : ℝ))) := rfl

/-- `W : ℝ → ℝ` solves the radial initial-value problem `\eqref{W}`–`\eqref{Wboun}` on `[1, ∞)` with
initial value `W(1) = α` and `W(r) > γ₀` for all `r > 1`. -/
def IsRadialOdeSol (g : ℝ → ℝ) (γ₀ α : ℝ) (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Set.Ici 1) ∧
  W 1 = α ∧
  ∀ r ∈ Set.Ioi (1 : ℝ),
    γ₀ < W r ∧ DifferentiableAt ℝ W r ∧ deriv W r = (g (W r) - W r) / r

/-- Definitional unfolding of `IsRadialOdeSol`. -/
theorem isRadialOdeSol_def (g : ℝ → ℝ) (γ₀ α : ℝ) (W : ℝ → ℝ) :
    IsRadialOdeSol g γ₀ α W =
      (ContinuousOn W (Set.Ici 1) ∧
      W 1 = α ∧
      ∀ r ∈ Set.Ioi (1 : ℝ),
        γ₀ < W r ∧ DifferentiableAt ℝ W r ∧ deriv W r = (g (W r) - W r) / r) := rfl

/-- The asymptotic mass functional `\eqref{mualpha}`: `μ(α) = ∫₁^∞ s (W(s) - c_*) ds`. -/
noncomputable def asympMass (cStar : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioi (1 : ℝ), s * (W s - cStar)

/-- Definitional unfolding of `asympMass`. -/
theorem asympMass_def (cStar : ℝ) (W : ℝ → ℝ) :
    asympMass cStar W = ∫ s in Set.Ioi (1 : ℝ), s * (W s - cStar) := rfl

end Papers.arxiv_2206_09095
