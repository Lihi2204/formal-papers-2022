module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Separated and Perturbed Space-Time Damping and $L^1$ Grönwall Lemmas (`arXiv:2212.11072v2`)

Bounded $C^1_b$ function-space predicates and seminorms, separated and $\mu_0$-perturbed
space-time damping hypotheses, radial outward monotonicity, undamped and smooth porous-media
damping witnesses, and half-line $L^1$ Grönwall inequalities for `arXiv:2212.11072v2` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.IsBoundedC1Real`, `Papers.arxiv_2212_11072.linfRealNorm`,
  `Papers.arxiv_2212_11072.c1RealNorm`, `Papers.arxiv_2212_11072.IsBoundedC1HalfLine`,
  `Papers.arxiv_2212_11072.IsBoundedC1HalfSpace`: $C^1_b$ function spaces and norms.
- `Papers.arxiv_2212_11072.IsSeparatedDampingBound`,
  `Papers.arxiv_2212_11072.IsSeparatedDamping`,
  `Papers.arxiv_2212_11072.antitoneOn_Ici_of_isSeparatedDampingBound`,
  `Papers.arxiv_2212_11072.monotoneOn_Iic_of_isSeparatedDampingBound`: separated space-time
  damping and outward radial monotonicity.
- `Papers.arxiv_2212_11072.IsPerturbedDampingBound`,
  `Papers.arxiv_2212_11072.IsPerturbedDamping`,
  `Papers.arxiv_2212_11072.antitoneOn_Ici_of_isPerturbedDampingBound`,
  `Papers.arxiv_2212_11072.monotoneOn_Iic_of_isPerturbedDampingBound`,
  `Papers.arxiv_2212_11072.isPerturbedDampingBound_zero_iff`: $\mu_0$-perturbed space-time
  damping, outward radial monotonicity, and specialization to $\mu_0 = 0$.
- `Papers.arxiv_2212_11072.isSeparatedDampingBound_zero`,
  `Papers.arxiv_2212_11072.canonicalDamping`,
  `Papers.arxiv_2212_11072.isSeparatedDampingBound_canonicalDamping`,
  `Papers.arxiv_2212_11072.constAddCanonicalDamping`,
  `Papers.arxiv_2212_11072.isPerturbedDampingBound_constAddCanonicalDamping`: undamped and
  smooth porous-media damping witnesses.
- `Papers.arxiv_2212_11072.gronwall_of_nonneg_integrable_bound_of_nonneg`,
  `Papers.arxiv_2212_11072.gronwall_of_nonneg_integrable_bound`,
  `Papers.arxiv_2212_11072.gronwall_exp_of_nonneg_integrable_bound`: half-line $L^1$ Grönwall
  inequalities (weighted and shifted-exponential Lemma 2.3).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 117–137 & 547–551 (`\eqref{asg-a}`, `\eqref{asg-b}`, `\eqref{asg-c}`, Notation):
  `IsBoundedC1Real`, `linfRealNorm`, `c1RealNorm`, `IsBoundedC1HalfLine`, `IsBoundedC1HalfSpace`,
  `IsSeparatedDampingBound`, `IsSeparatedDamping`, `IsPerturbedDampingBound`,
  `IsPerturbedDamping`, `isSeparatedDampingBound_zero`, `canonicalDamping`,
  `isSeparatedDampingBound_canonicalDamping`, `constAddCanonicalDamping`,
  `isPerturbedDampingBound_constAddCanonicalDamping`.
- Lines 697–723 (`\label{gr}`, Lemma 2.3): `gronwall_exp_of_nonneg_integrable_bound`, along
  with `gronwall_of_nonneg_integrable_bound_of_nonneg` and `gronwall_of_nonneg_integrable_bound`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. $C^1_b$ Function Spaces and Seminorms -/

section BoundedC1Spaces

/-- Predicate $f \in C^1_b(\mathbb{R})$: $f$ is $C^1$ on $\mathbb{R}$ with uniformly bounded value
and first derivative. -/
def IsBoundedC1Real (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M ∧ |deriv f x| ≤ M

/-- Defining equation for `IsBoundedC1Real`. -/
theorem isBoundedC1Real_def (f : ℝ → ℝ) :
    IsBoundedC1Real f =
      (ContDiff ℝ 1 f ∧ ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M ∧ |deriv f x| ≤ M) := by rfl

@[simp, grind =]
theorem isBoundedC1Real_iff {f : ℝ → ℝ} :
    IsBoundedC1Real f ↔ ContDiff ℝ 1 f ∧ ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M ∧ |deriv f x| ≤ M :=
  by rfl

/-- Uniform supremum seminorm $\|f\|_{L^\infty(\mathbb{R})} = \sup_{x \in \mathbb{R}} |f(x)|$. -/
def linfRealNorm (f : ℝ → ℝ) : ℝ := sSup (range fun x ↦ |f x|)

/-- Canonical $C^1_b(\mathbb{R})$ norm $\|f\|_{C^1_b(\mathbb{R})} =
\sup_{x \in \mathbb{R}} |f(x)| + \sup_{x \in \mathbb{R}} |f'(x)|$. -/
def c1RealNorm (f : ℝ → ℝ) : ℝ :=
  sSup (range fun x ↦ |f x|) + sSup (range fun x ↦ |deriv f x|)

/-- Defining equation for `linfRealNorm`. -/
theorem linfRealNorm_def (f : ℝ → ℝ) : linfRealNorm f = sSup (range fun x ↦ |f x|) := by rfl

/-- Defining equation for `c1RealNorm`. -/
theorem c1RealNorm_def (f : ℝ → ℝ) :
    c1RealNorm f = sSup (range fun x ↦ |f x|) + sSup (range fun x ↦ |deriv f x|) := by rfl

/-- Decomposition `c1RealNorm f = linfRealNorm f + linfRealNorm (deriv f)`. -/
theorem c1RealNorm_eq_linfRealNorm_add (f : ℝ → ℝ) :
    c1RealNorm f = linfRealNorm f + linfRealNorm (deriv f) := by
  rw [c1RealNorm_def, linfRealNorm_def, linfRealNorm_def]

/-- `ContDiff ℝ 1` projection of `IsBoundedC1Real`. -/
theorem IsBoundedC1Real.contDiff {f : ℝ → ℝ} (hf : IsBoundedC1Real f) : ContDiff ℝ 1 f := hf.1

/-- Differentiability of $f \in C^1_b(\mathbb{R})$. -/
theorem IsBoundedC1Real.differentiable {f : ℝ → ℝ} (hf : IsBoundedC1Real f) :
    Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

/-- `BddAbove` for $\{|f(x)| : x \in \mathbb{R}\}$ when `IsBoundedC1Real f` holds. -/
theorem IsBoundedC1Real.bddAbove_range_abs {f : ℝ → ℝ} (hf : IsBoundedC1Real f) :
    BddAbove (range fun x ↦ |f x|) := by
  obtain ⟨_, M, _, hM⟩ := hf
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (hM x).1⟩

/-- `BddAbove` for $\{|f'(x)| : x \in \mathbb{R}\}$ when `IsBoundedC1Real f` holds. -/
theorem IsBoundedC1Real.bddAbove_range_abs_deriv {f : ℝ → ℝ} (hf : IsBoundedC1Real f) :
    BddAbove (range fun x ↦ |deriv f x|) := by
  obtain ⟨_, M, _, hM⟩ := hf
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact (hM x).2⟩

/-- Nonnegativity of `linfRealNorm f`. -/
theorem linfRealNorm_nonneg (f : ℝ → ℝ) : 0 ≤ linfRealNorm f := by
  rw [linfRealNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg (f x))

/-- Nonnegativity of `c1RealNorm f`. -/
theorem c1RealNorm_nonneg (f : ℝ → ℝ) : 0 ≤ c1RealNorm f := by
  rw [c1RealNorm_eq_linfRealNorm_add]
  exact add_nonneg (linfRealNorm_nonneg f) (linfRealNorm_nonneg (deriv f))

/-- Pointwise bound $|f(x)| \le \mathrm{linfRealNorm}\,f$ under `IsBoundedC1Real f`. -/
theorem IsBoundedC1Real.abs_le_linfRealNorm {f : ℝ → ℝ} (hf : IsBoundedC1Real f) (x : ℝ) :
    |f x| ≤ linfRealNorm f := by
  rw [linfRealNorm_def]
  exact le_csSup hf.bddAbove_range_abs (mem_range_self x)

/-- Pointwise bound $|f'(x)| \le \mathrm{linfRealNorm}\,(\mathrm{deriv}\,f)$ under
`IsBoundedC1Real f`. -/
theorem IsBoundedC1Real.abs_deriv_le_linfRealNorm {f : ℝ → ℝ} (hf : IsBoundedC1Real f) (x : ℝ) :
    |deriv f x| ≤ linfRealNorm (deriv f) := by
  rw [linfRealNorm_def]
  exact le_csSup hf.bddAbove_range_abs_deriv (mem_range_self x)

/-- Pointwise bound $|f(x)| \le \mathrm{c1RealNorm}\,f$ under `IsBoundedC1Real f`. -/
theorem IsBoundedC1Real.abs_le_c1RealNorm {f : ℝ → ℝ} (hf : IsBoundedC1Real f) (x : ℝ) :
    |f x| ≤ c1RealNorm f := by
  rw [c1RealNorm_eq_linfRealNorm_add]
  exact (hf.abs_le_linfRealNorm x).trans (le_add_of_nonneg_right (linfRealNorm_nonneg (deriv f)))

/-- Pointwise derivative bound $|f'(x)| \le \mathrm{c1RealNorm}\,f$ under `IsBoundedC1Real f`. -/
theorem IsBoundedC1Real.abs_deriv_le_c1RealNorm {f : ℝ → ℝ} (hf : IsBoundedC1Real f) (x : ℝ) :
    |deriv f x| ≤ c1RealNorm f := by
  rw [c1RealNorm_eq_linfRealNorm_add]
  exact (hf.abs_deriv_le_linfRealNorm x).trans (le_add_of_nonneg_left (linfRealNorm_nonneg f))

/-- Predicate $a_1 \in C^1_b([0, \infty))$: $a_1$ is $C^1$ on $[0, \infty)$ with uniformly bounded
value and half-line derivative. -/
def IsBoundedC1HalfLine (a₁ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 a₁ (Ici 0) ∧
    ∃ M ≥ 0, ∀ t ≥ 0, |a₁ t| ≤ M ∧ |derivWithin a₁ (Ici 0) t| ≤ M

/-- Defining equation for `IsBoundedC1HalfLine`. -/
theorem isBoundedC1HalfLine_def (a₁ : ℝ → ℝ) :
    IsBoundedC1HalfLine a₁ =
      (ContDiffOn ℝ 1 a₁ (Ici 0) ∧
        ∃ M ≥ 0, ∀ t ≥ 0, |a₁ t| ≤ M ∧ |derivWithin a₁ (Ici 0) t| ≤ M) := by rfl

@[simp, grind =]
theorem isBoundedC1HalfLine_iff {a₁ : ℝ → ℝ} :
    IsBoundedC1HalfLine a₁ ↔
      ContDiffOn ℝ 1 a₁ (Ici 0) ∧
        ∃ M ≥ 0, ∀ t ≥ 0, |a₁ t| ≤ M ∧ |derivWithin a₁ (Ici 0) t| ≤ M := by rfl

/-- Predicate $a \in C^1_b([0, \infty) \times \mathbb{R})$: $a$ is jointly $C^1$ on the upper
half-space $[0, \infty) \times \mathbb{R}$ with uniformly bounded value and partial derivatives. -/
def IsBoundedC1HalfSpace (a : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ) ∧
    ∃ M ≥ 0, ∀ t ≥ 0, ∀ x : ℝ,
      |a t x| ≤ M ∧ |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤ M ∧ |deriv (fun y ↦ a t y) x| ≤ M

/-- Defining equation for `IsBoundedC1HalfSpace`. -/
theorem isBoundedC1HalfSpace_def (a : ℝ → ℝ → ℝ) :
    IsBoundedC1HalfSpace a =
      (ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ) ∧
        ∃ M ≥ 0, ∀ t ≥ 0, ∀ x : ℝ,
          |a t x| ≤ M ∧ |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤ M ∧
            |deriv (fun y ↦ a t y) x| ≤ M) := by rfl

@[simp, grind =]
theorem isBoundedC1HalfSpace_iff {a : ℝ → ℝ → ℝ} :
    IsBoundedC1HalfSpace a ↔
      ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ) ∧
        ∃ M ≥ 0, ∀ t ≥ 0, ∀ x : ℝ,
          |a t x| ≤ M ∧ |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤ M ∧
            |deriv (fun y ↦ a t y) x| ≤ M := by rfl

end BoundedC1Spaces

/-! ### 2. Separated Space-Time Damping and Porous-Media Witnesses -/

section SeparatedDamping

/-- Separated space-time integrability and radial monotonicity condition on a damping coefficient
$a(t, x)$ dominated by $a_1(t) + a_2(x)$ with total $L^1$ mass $C_a$. -/
def IsSeparatedDampingBound (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) : Prop :=
  IsBoundedC1HalfSpace a ∧
    IsBoundedC1HalfLine a₁ ∧
    IsBoundedC1Real a₂ ∧
    (∀ t ≥ 0, 0 ≤ a₁ t) ∧
    (∀ x : ℝ, 0 ≤ a₂ x) ∧
    (∀ t ≥ 0, ∀ x : ℝ,
      |a t x| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
        a₁ t + a₂ x) ∧
    (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
      (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
    (∀ x : ℝ, x * deriv a₂ x ≤ 0)

/-- Defining equation for `IsSeparatedDampingBound`. -/
theorem isSeparatedDampingBound_def (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) :
    IsSeparatedDampingBound a a₁ a₂ Ca =
      (IsBoundedC1HalfSpace a ∧
        IsBoundedC1HalfLine a₁ ∧
        IsBoundedC1Real a₂ ∧
        (∀ t ≥ 0, 0 ≤ a₁ t) ∧
        (∀ x : ℝ, 0 ≤ a₂ x) ∧
        (∀ t ≥ 0, ∀ x : ℝ,
          |a t x| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
            a₁ t + a₂ x) ∧
        (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
          (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
        (∀ x : ℝ, x * deriv a₂ x ≤ 0)) := by rfl

@[simp, grind =]
theorem isSeparatedDampingBound_iff {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} :
    IsSeparatedDampingBound a a₁ a₂ Ca ↔
      IsBoundedC1HalfSpace a ∧
        IsBoundedC1HalfLine a₁ ∧
        IsBoundedC1Real a₂ ∧
        (∀ t ≥ 0, 0 ≤ a₁ t) ∧
        (∀ x : ℝ, 0 ≤ a₂ x) ∧
        (∀ t ≥ 0, ∀ x : ℝ,
          |a t x| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
            a₁ t + a₂ x) ∧
        (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
          (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
        (∀ x : ℝ, x * deriv a₂ x ≤ 0) := by rfl

/-- Existential separated-damping predicate on $a : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def IsSeparatedDamping (a : ℝ → ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ Ca, IsSeparatedDampingBound a a₁ a₂ Ca

/-- Defining equation for `IsSeparatedDamping`. -/
theorem isSeparatedDamping_def (a : ℝ → ℝ → ℝ) :
    IsSeparatedDamping a = ∃ a₁ a₂ Ca, IsSeparatedDampingBound a a₁ a₂ Ca := by rfl

@[simp, grind =]
theorem isSeparatedDamping_iff {a : ℝ → ℝ → ℝ} :
    IsSeparatedDamping a ↔ ∃ a₁ a₂ Ca, IsSeparatedDampingBound a a₁ a₂ Ca := by rfl

section DampingConsequences

variable {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}

/-- `IsBoundedC1HalfSpace` projection of `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.boundedC1HalfSpace
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IsBoundedC1HalfSpace a := ha.1

/-- `IsBoundedC1HalfLine` projection of `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.boundedC1HalfLine
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IsBoundedC1HalfLine a₁ := ha.2.1

/-- `IsBoundedC1Real` projection of `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.boundedC1Real
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IsBoundedC1Real a₂ := ha.2.2.1

/-- Nonnegativity $a_1(t) \ge 0$ for $t \ge 0$ under `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.a₁_nonneg
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a₁ t :=
  ha.2.2.2.1 t ht

/-- Nonnegativity $a_2(x) \ge 0$ for $x \in \mathbb{R}$ under `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.a₂_nonneg
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (x : ℝ) : 0 ≤ a₂ x := ha.2.2.2.2.1 x

/-- Pointwise domination $|a| + |a_x| + |a_t| \le a_1(t) + a_2(x)$ for $t \ge 0$. -/
theorem IsSeparatedDampingBound.pointwise_bound
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |a t x| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
      a₁ t + a₂ x :=
  ha.2.2.2.2.2.1 t ht x

/-- Half-line integrability of $a_1$ on $[0, \infty)$ under `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.integrableOn_a₁
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IntegrableOn a₁ (Ici 0) := ha.2.2.2.2.2.2.1.1

/-- Whole-line integrability of $a_2$ on $\mathbb{R}$ under `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.integrable_a₂
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : Integrable a₂ := ha.2.2.2.2.2.2.1.2.1

/-- Total $L^1$ mass identity $\int_0^\infty a_1 + \int_{\mathbb{R}} a_2 = C_a$. -/
theorem IsSeparatedDampingBound.integral_add_eq
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) :
    (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca := ha.2.2.2.2.2.2.1.2.2

/-- Outward monotonicity condition $x a_2'(x) \le 0$ under `IsSeparatedDampingBound`. -/
theorem IsSeparatedDampingBound.mul_deriv_nonpos
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (x : ℝ) : x * deriv a₂ x ≤ 0 :=
  ha.2.2.2.2.2.2.2 x

/-- Any explicit `IsSeparatedDampingBound` witness implies `IsSeparatedDamping a`. -/
theorem IsSeparatedDampingBound.isSeparatedDamping
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IsSeparatedDamping a := ⟨a₁, a₂, Ca, ha⟩

/-- Nonnegativity of the total $L^1$ damping constant $C_a \ge 0$. -/
theorem IsSeparatedDampingBound.ca_nonneg (ha : IsSeparatedDampingBound a a₁ a₂ Ca) :
    0 ≤ Ca := by
  rw [← ha.integral_add_eq]
  exact add_nonneg
    (setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht))
    (integral_nonneg (f := a₂) ha.a₂_nonneg)

/-- Any finite-horizon time integral $\int_0^T a_1(t)\,\mathrm{d}t$ ($T \ge 0$) is bounded by
$C_a$. -/
theorem IsSeparatedDampingBound.intervalIntegral_time_le
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, a₁ t) ≤ Ca := by
  rw [intervalIntegral.integral_of_le hT, ← ha.integral_add_eq]
  have h1 : (∫ t in Ioc (0 : ℝ) T, a₁ t) ≤ ∫ t in Ici (0 : ℝ), a₁ t :=
    setIntegral_mono_set ha.integrableOn_a₁
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht))
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le)
  have h2 : 0 ≤ ∫ x : ℝ, a₂ x := integral_nonneg ha.a₂_nonneg
  linarith

/-- Any finite spatial interval integral $\int_\alpha^\beta a_2(x)\,\mathrm{d}x$
($\alpha \le \beta$) is bounded by $C_a$. -/
theorem IsSeparatedDampingBound.intervalIntegral_space_le
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) {α β : ℝ} (hαβ : α ≤ β) :
    (∫ x in α..β, a₂ x) ≤ Ca := by
  rw [intervalIntegral.integral_of_le hαβ, ← ha.integral_add_eq]
  have h1 : 0 ≤ ∫ t in Ici (0 : ℝ), a₁ t :=
    setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht)
  have h2 : (∫ x in Ioc α β, a₂ x) ≤ ∫ x : ℝ, a₂ x := by
    calc (∫ x in Ioc α β, a₂ x)
      _ ≤ ∫ x in univ, a₂ x :=
          setIntegral_mono_set ha.integrable_a₂.integrableOn
            (Filter.Eventually.of_forall ha.a₂_nonneg) (Filter.Eventually.of_forall (subset_univ _))
      _ = ∫ x : ℝ, a₂ x := setIntegral_univ
  linarith

/-- Under `IsSeparatedDampingBound`, the spatial majorant $a_2$ is antitone on $[0, \infty)$
(from $x a_2'(x) \le 0$). -/
theorem antitoneOn_Ici_of_isSeparatedDampingBound (ha : IsSeparatedDampingBound a a₁ a₂ Ca) :
    AntitoneOn a₂ (Ici 0) := by
  have hdiff : Differentiable ℝ a₂ := ha.boundedC1Real.differentiable
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact nonpos_of_mul_nonpos_right (ha.mul_deriv_nonpos x) hx

/-- Under `IsSeparatedDampingBound`, the spatial majorant $a_2$ is monotone on $(-\infty, 0]$
(from $x a_2'(x) \le 0$). -/
theorem monotoneOn_Iic_of_isSeparatedDampingBound (ha : IsSeparatedDampingBound a a₁ a₂ Ca) :
    MonotoneOn a₂ (Iic 0) := by
  have hdiff : Differentiable ℝ a₂ := ha.boundedC1Real.differentiable
  refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  exact nonneg_of_mul_nonpos_right (ha.mul_deriv_nonpos x) hx

end DampingConsequences

/-- Zero damping $a \equiv 0$ satisfies `IsSeparatedDampingBound` with $a_1 = 0$, $a_2 = 0$,
$C_a = 0$, recovering the undamped compressible Euler equations as a special case. -/
theorem isSeparatedDampingBound_zero : IsSeparatedDampingBound 0 0 0 0 := by
  have huncurry : Function.uncurry (0 : ℝ → ℝ → ℝ) = 0 := by rfl
  refine ⟨⟨huncurry ▸ contDiffOn_const, 0, le_rfl, fun _ _ _ ↦ by simp⟩,
    ⟨contDiffOn_const, 0, le_rfl, fun _ _ ↦ by simp⟩,
    ⟨contDiff_const, 0, le_rfl, fun _ ↦ by simp⟩,
    fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ _ ↦ by simp,
    ⟨integrableOn_zero, integrable_zero ℝ ℝ volume, by simp⟩, fun _ ↦ by simp⟩

/-- Zero damping satisfies `IsSeparatedDamping`. -/
theorem isSeparatedDamping_zero : IsSeparatedDamping 0 :=
  isSeparatedDampingBound_zero.isSeparatedDamping

/-- Smooth porous-media damping coefficient $a(t, x) = (1 + t)^{-2} + (1 + x^2)^{-1}$. -/
def canonicalDamping (t x : ℝ) : ℝ := (1 + t)⁻¹ ^ 2 + (1 + x ^ 2)⁻¹

/-- Temporal majorant $a_1(t) = 3(1 + t)^{-2}$ for `canonicalDamping`. -/
def canonicalDampingTime (t : ℝ) : ℝ := 3 * (1 + t)⁻¹ ^ 2

/-- Spatial majorant $a_2(x) = 2(1 + x^2)^{-1}$ for `canonicalDamping`. -/
def canonicalDampingSpace (x : ℝ) : ℝ := 2 * (1 + x ^ 2)⁻¹

/-- Defining equation for `canonicalDamping`. -/
theorem canonicalDamping_def (t x : ℝ) :
    canonicalDamping t x = (1 + t)⁻¹ ^ 2 + (1 + x ^ 2)⁻¹ := by rfl

/-- Defining equation for `canonicalDampingTime`. -/
theorem canonicalDampingTime_def (t : ℝ) : canonicalDampingTime t = 3 * (1 + t)⁻¹ ^ 2 := by rfl

/-- Defining equation for `canonicalDampingSpace`. -/
theorem canonicalDampingSpace_def (x : ℝ) : canonicalDampingSpace x = 2 * (1 + x ^ 2)⁻¹ := by rfl

private lemma hasDerivAt_inv_one_add_sq_time {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ (1 + τ)⁻¹ ^ 2) (-2 * (1 + t)⁻¹ ^ 3) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hinv : HasDerivAt (fun τ ↦ (1 + τ)⁻¹) (-1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id t).const_add 1).inv h1t
  refine (hinv.pow 2).congr_deriv ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow]; ring

private lemma hasDerivAt_inv_one_add_sq_space (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  exact (hsq.inv h1x).congr_deriv (by ring)

private lemma two_mul_abs_div_sq_le_inv (x : ℝ) :
    2 * |x| / (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2)⁻¹ := by
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (1 - |x|), sq_abs x]
  calc 2 * |x| / (1 + x ^ 2) ^ 2
    _ ≤ (1 + x ^ 2) / (1 + x ^ 2) ^ 2 := by gcongr
    _ = (1 + x ^ 2)⁻¹ := by field_simp [h1x.ne']

/-- Smooth non-zero porous-media witness: `canonicalDamping` satisfies `IsSeparatedDampingBound`
with `canonicalDampingTime`, `canonicalDampingSpace`, and exact mass $C_a = 3 + 2\pi$. -/
theorem isSeparatedDampingBound_canonicalDamping :
    IsSeparatedDampingBound canonicalDamping canonicalDampingTime canonicalDampingSpace
      (3 + 2 * Real.pi) := by
  have hinv_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1t_inv_le {t : ℝ} (ht : 0 ≤ t) : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1x_inv_le (x : ℝ) : (1 + x ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have ha_t {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
      derivWithin (fun τ ↦ canonicalDamping τ x) (Ici 0) t = -2 * (1 + t)⁻¹ ^ 3 :=
    (((hasDerivAt_inv_one_add_sq_time ht).add_const (1 + x ^ 2)⁻¹).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have ha_x (t x : ℝ) :
      deriv (fun y ↦ canonicalDamping t y) x = -(2 * x) / (1 + x ^ 2) ^ 2 :=
    ((hasDerivAt_inv_one_add_sq_space x).const_add ((1 + t)⁻¹ ^ 2)).deriv
  have ha₁_t {t : ℝ} (ht : 0 ≤ t) :
      derivWithin canonicalDampingTime (Ici 0) t = -6 * (1 + t)⁻¹ ^ 3 := by
    have hd : HasDerivAt canonicalDampingTime (-6 * (1 + t)⁻¹ ^ 3) t :=
      ((hasDerivAt_inv_one_add_sq_time ht).const_mul 3).congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have ha₂_x (x : ℝ) : deriv canonicalDampingSpace x = -(4 * x) / (1 + x ^ 2) ^ 2 :=
    (((hasDerivAt_inv_one_add_sq_space x).const_mul 2).congr_deriv (by ring)).deriv
  have hpow2 {t : ℝ} (ht : 0 ≤ t) : (1 + t)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (hinv_nn ht) (h1t_inv_le ht)
  have hpow3_le_pow2 {t : ℝ} (ht : 0 ≤ t) : (1 + t)⁻¹ ^ 3 ≤ (1 + t)⁻¹ ^ 2 := by
    calc (1 + t)⁻¹ ^ 3 = (1 + t)⁻¹ ^ 2 * (1 + t)⁻¹ := by ring
      _ ≤ (1 + t)⁻¹ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (h1t_inv_le ht) (pow_nonneg (hinv_nn ht) 2)
      _ = (1 + t)⁻¹ ^ 2 := mul_one _
  have ha_t_abs {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
      |derivWithin (fun τ ↦ canonicalDamping τ x) (Ici 0) t| = 2 * (1 + t)⁻¹ ^ 3 := by
    rw [ha_t ht x, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (pow_nonneg (hinv_nn ht) 3)]
  have ha_x_abs (t x : ℝ) :
      |deriv (fun y ↦ canonicalDamping t y) x| ≤ (1 + x ^ 2)⁻¹ := by
    rw [ha_x t x, abs_div, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
    exact two_mul_abs_div_sq_le_inv x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, 2, by norm_num, fun t ht x ↦ ?_⟩
    · have ht_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (1 + p.1)⁻¹ ^ 2) (Ici 0 ×ˢ univ) :=
        ((contDiffOn_const.add contDiffOn_fst).inv fun p hp ↦ by
          have hp0 : 0 ≤ p.1 := mem_Ici.mp hp.1; linarith).pow 2
      have hx_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2)⁻¹) (Ici 0 ×ˢ univ) :=
        (contDiffOn_const.add (contDiffOn_snd.pow 2)).inv fun p _ ↦ by positivity
      exact ht_cd.add hx_cd
    · refine ⟨?_, ?_, (ha_x_abs t x).trans (by linarith [h1x_inv_le x])⟩
      · have hnn : 0 ≤ canonicalDamping t x :=
          add_nonneg (pow_nonneg (hinv_nn ht) 2) (by positivity)
        rw [abs_of_nonneg hnn, canonicalDamping_def]
        linarith [hpow2 ht, h1x_inv_le x]
      · rw [ha_t_abs ht x]; linarith [hpow3_le_pow2 ht, hpow2 ht]
  · have ha₁_cd : ContDiffOn ℝ 1 canonicalDampingTime (Ici 0) :=
      contDiffOn_const.mul
        (((contDiffOn_const.add contDiffOn_id).inv fun t ht ↦ by
          dsimp only [id]; linarith [mem_Ici.mp ht]).pow 2)
    refine ⟨ha₁_cd, 6, by norm_num, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [canonicalDampingTime_def,
        abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hinv_nn ht) 2))]
      linarith [hpow2 ht]
    · rw [ha₁_t ht, abs_mul, show |(-6 : ℝ)| = 6 by norm_num,
        abs_of_nonneg (pow_nonneg (hinv_nn ht) 3)]
      linarith [hpow3_le_pow2 ht, hpow2 ht]
  · refine ⟨contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity),
      2, by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [canonicalDampingSpace_def, abs_of_nonneg (by positivity)]; linarith [h1x_inv_le x]
    · rw [ha₂_x x, abs_div, abs_neg, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
        abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
      have h4 : 4 * |x| / (1 + x ^ 2) ^ 2 = 2 * (2 * |x| / (1 + x ^ 2) ^ 2) := by ring
      rw [h4]; linarith [two_mul_abs_div_sq_le_inv x, h1x_inv_le x]
  · intro t ht; rw [canonicalDampingTime_def]
    exact mul_nonneg (by norm_num) (pow_nonneg (hinv_nn ht) 2)
  · intro x; rw [canonicalDampingSpace_def]; positivity
  · intro t ht x
    have hnn : 0 ≤ canonicalDamping t x :=
      add_nonneg (pow_nonneg (hinv_nn ht) 2) (by positivity)
    rw [abs_of_nonneg hnn, canonicalDamping_def, ha_t_abs ht x,
      canonicalDampingTime_def, canonicalDampingSpace_def]
    linarith [ha_x_abs t x, hpow3_le_pow2 ht]
  · have h_eq_rpow : EqOn canonicalDampingTime (fun t : ℝ ↦ 3 * (t + 1) ^ (-2 : ℝ)) (Ioi 0) := by
      intro t ht
      have hpos : 0 < t + 1 := by linarith [mem_Ioi.mp ht]
      dsimp only
      rw [canonicalDampingTime_def, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hpos.le, Real.rpow_natCast, add_comm 1 t, inv_pow]
    have ha₁_int_Ioi : IntegrableOn canonicalDampingTime (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
          (by norm_num : -(1 : ℝ) < 0)).const_mul 3)
        (fun t ht ↦ (h_eq_rpow ht).symm) measurableSet_Ioi
    have ha₁_int : IntegrableOn canonicalDampingTime (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp [canonicalDampingTime_def])).mpr ha₁_int_Ioi
    have hdF : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun τ : ℝ ↦ -3 * (1 + τ)⁻¹) (canonicalDampingTime t) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [mem_Ici.mp ht]
      exact ((((hasDerivAt_id t).const_add 1).inv h1t).const_mul (-3)).congr_deriv
        (by dsimp only [id]; rw [canonicalDampingTime_def]; field_simp [h1t])
    have htendF : Tendsto (fun τ : ℝ ↦ -3 * (1 + τ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_const_nhds.add_atTop tendsto_id)).const_mul (-3 : ℝ)
    have hint_time : (∫ t in Ici (0 : ℝ), canonicalDampingTime t) = 3 := by
      rw [integral_Ici_eq_integral_Ioi,
        integral_Ioi_of_hasDerivAt_of_tendsto' hdF ha₁_int_Ioi htendF]
      norm_num
    have ha₂_int : Integrable canonicalDampingSpace := integrable_inv_one_add_sq.const_mul 2
    have hint_space : (∫ x : ℝ, canonicalDampingSpace x) = 2 * Real.pi := by
      change (∫ x : ℝ, 2 * (1 + x ^ 2)⁻¹) = 2 * Real.pi
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    exact ⟨ha₁_int, ha₂_int, by rw [hint_time, hint_space]⟩
  · intro x
    rw [ha₂_x x]
    have hnum : x * (-(4 * x) / (1 + x ^ 2) ^ 2) = -(4 * x ^ 2 / (1 + x ^ 2) ^ 2) := by ring
    rw [hnum]; exact neg_nonpos.mpr (by positivity)

/-- `canonicalDamping` satisfies `IsSeparatedDamping`. -/
theorem isSeparatedDamping_canonicalDamping : IsSeparatedDamping canonicalDamping :=
  isSeparatedDampingBound_canonicalDamping.isSeparatedDamping

end SeparatedDamping

/-! ### 3. Perturbed Space-Time Damping ($\mu_0 \ge 0$) -/

section PerturbedDamping

/-- $\mu_0$-perturbed separated space-time integrability and radial monotonicity condition on a
damping coefficient $a(t, x)$ with baseline $\mu_0 \ge 0$, dominating $|a - \mu_0| + |a_x| + |a_t|$
by $a_1(t) + a_2(x)$ with total $L^1$ mass $C_a$. -/
def IsPerturbedDampingBound (μ₀ : ℝ) (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) : Prop :=
  0 ≤ μ₀ ∧
    IsBoundedC1HalfSpace a ∧
    IsBoundedC1HalfLine a₁ ∧
    IsBoundedC1Real a₂ ∧
    (∀ t ≥ 0, 0 ≤ a₁ t) ∧
    (∀ x : ℝ, 0 ≤ a₂ x) ∧
    (∀ t ≥ 0, ∀ x : ℝ,
      |a t x - μ₀| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
        a₁ t + a₂ x) ∧
    (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
      (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
    (∀ x : ℝ, x * deriv a₂ x ≤ 0)

/-- Defining equation for `IsPerturbedDampingBound`. -/
theorem isPerturbedDampingBound_def (μ₀ : ℝ) (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) :
    IsPerturbedDampingBound μ₀ a a₁ a₂ Ca =
      (0 ≤ μ₀ ∧
        IsBoundedC1HalfSpace a ∧
        IsBoundedC1HalfLine a₁ ∧
        IsBoundedC1Real a₂ ∧
        (∀ t ≥ 0, 0 ≤ a₁ t) ∧
        (∀ x : ℝ, 0 ≤ a₂ x) ∧
        (∀ t ≥ 0, ∀ x : ℝ,
          |a t x - μ₀| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
            a₁ t + a₂ x) ∧
        (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
          (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
        (∀ x : ℝ, x * deriv a₂ x ≤ 0)) := by rfl

@[simp, grind =]
theorem isPerturbedDampingBound_iff {μ₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} :
    IsPerturbedDampingBound μ₀ a a₁ a₂ Ca ↔
      0 ≤ μ₀ ∧
        IsBoundedC1HalfSpace a ∧
        IsBoundedC1HalfLine a₁ ∧
        IsBoundedC1Real a₂ ∧
        (∀ t ≥ 0, 0 ≤ a₁ t) ∧
        (∀ x : ℝ, 0 ≤ a₂ x) ∧
        (∀ t ≥ 0, ∀ x : ℝ,
          |a t x - μ₀| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
            a₁ t + a₂ x) ∧
        (IntegrableOn a₁ (Ici 0) ∧ Integrable a₂ ∧
          (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca) ∧
        (∀ x : ℝ, x * deriv a₂ x ≤ 0) := by rfl

/-- Existential $\mu_0$-perturbed separated-damping predicate on
$a : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def IsPerturbedDamping (μ₀ : ℝ) (a : ℝ → ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ Ca, IsPerturbedDampingBound μ₀ a a₁ a₂ Ca

/-- Defining equation for `IsPerturbedDamping`. -/
theorem isPerturbedDamping_def (μ₀ : ℝ) (a : ℝ → ℝ → ℝ) :
    IsPerturbedDamping μ₀ a = ∃ a₁ a₂ Ca, IsPerturbedDampingBound μ₀ a a₁ a₂ Ca := by rfl

@[simp, grind =]
theorem isPerturbedDamping_iff {μ₀ : ℝ} {a : ℝ → ℝ → ℝ} :
    IsPerturbedDamping μ₀ a ↔ ∃ a₁ a₂ Ca, IsPerturbedDampingBound μ₀ a a₁ a₂ Ca := by rfl

section PerturbedDampingConsequences

variable {μ₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}

/-- Baseline nonnegativity $\mu_0 \ge 0$ projection of `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.mu0_nonneg
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : 0 ≤ μ₀ := ha.1

/-- `IsBoundedC1HalfSpace` projection of `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.boundedC1HalfSpace
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : IsBoundedC1HalfSpace a := ha.2.1

/-- `IsBoundedC1HalfLine` projection of `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.boundedC1HalfLine
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : IsBoundedC1HalfLine a₁ := ha.2.2.1

/-- `IsBoundedC1Real` projection of `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.boundedC1Real
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : IsBoundedC1Real a₂ := ha.2.2.2.1

/-- Nonnegativity $a_1(t) \ge 0$ for $t \ge 0$ under `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.a₁_nonneg
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a₁ t :=
  ha.2.2.2.2.1 t ht

/-- Nonnegativity $a_2(x) \ge 0$ for $x \in \mathbb{R}$ under `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.a₂_nonneg
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (x : ℝ) : 0 ≤ a₂ x := ha.2.2.2.2.2.1 x

/-- Pointwise domination $|a - \mu_0| + |a_x| + |a_t| \le a_1(t) + a_2(x)$ for $t \ge 0$. -/
theorem IsPerturbedDampingBound.pointwise_bound
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |a t x - μ₀| + |deriv (fun y ↦ a t y) x| + |derivWithin (fun τ ↦ a τ x) (Ici 0) t| ≤
      a₁ t + a₂ x :=
  ha.2.2.2.2.2.2.1 t ht x

/-- Half-line integrability of $a_1$ on $[0, \infty)$ under `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.integrableOn_a₁
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : IntegrableOn a₁ (Ici 0) :=
  ha.2.2.2.2.2.2.2.1.1

/-- Whole-line integrability of $a_2$ on $\mathbb{R}$ under `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.integrable_a₂
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : Integrable a₂ := ha.2.2.2.2.2.2.2.1.2.1

/-- Total $L^1$ mass identity $\int_0^\infty a_1 + \int_{\mathbb{R}} a_2 = C_a$. -/
theorem IsPerturbedDampingBound.integral_add_eq
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) :
    (∫ t in Ici (0 : ℝ), a₁ t) + (∫ x : ℝ, a₂ x) = Ca := ha.2.2.2.2.2.2.2.1.2.2

/-- Outward monotonicity condition $x a_2'(x) \le 0$ under `IsPerturbedDampingBound`. -/
theorem IsPerturbedDampingBound.mul_deriv_nonpos
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (x : ℝ) : x * deriv a₂ x ≤ 0 :=
  ha.2.2.2.2.2.2.2.2 x

/-- Any explicit `IsPerturbedDampingBound` witness implies `IsPerturbedDamping μ₀ a`. -/
theorem IsPerturbedDampingBound.isPerturbedDamping
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) : IsPerturbedDamping μ₀ a := ⟨a₁, a₂, Ca, ha⟩

/-- Nonnegativity of the total $L^1$ damping constant $C_a \ge 0$. -/
theorem IsPerturbedDampingBound.ca_nonneg (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) :
    0 ≤ Ca := by
  rw [← ha.integral_add_eq]
  exact add_nonneg
    (setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht))
    (integral_nonneg (f := a₂) ha.a₂_nonneg)

/-- Any finite-horizon time integral $\int_0^T a_1(t)\,\mathrm{d}t$ ($T \ge 0$) is bounded by
$C_a$. -/
theorem IsPerturbedDampingBound.intervalIntegral_time_le
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, a₁ t) ≤ Ca := by
  rw [intervalIntegral.integral_of_le hT, ← ha.integral_add_eq]
  have h1 : (∫ t in Ioc (0 : ℝ) T, a₁ t) ≤ ∫ t in Ici (0 : ℝ), a₁ t :=
    setIntegral_mono_set ha.integrableOn_a₁
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht))
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le)
  have h2 : 0 ≤ ∫ x : ℝ, a₂ x := integral_nonneg ha.a₂_nonneg
  linarith

/-- Any finite spatial interval integral $\int_\alpha^\beta a_2(x)\,\mathrm{d}x$
($\alpha \le \beta$) is bounded by $C_a$. -/
theorem IsPerturbedDampingBound.intervalIntegral_space_le
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {α β : ℝ} (hαβ : α ≤ β) :
    (∫ x in α..β, a₂ x) ≤ Ca := by
  rw [intervalIntegral.integral_of_le hαβ, ← ha.integral_add_eq]
  have h1 : 0 ≤ ∫ t in Ici (0 : ℝ), a₁ t :=
    setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht)
  have h2 : (∫ x in Ioc α β, a₂ x) ≤ ∫ x : ℝ, a₂ x := by
    calc (∫ x in Ioc α β, a₂ x)
      _ ≤ ∫ x in univ, a₂ x :=
          setIntegral_mono_set ha.integrable_a₂.integrableOn
            (Filter.Eventually.of_forall ha.a₂_nonneg) (Filter.Eventually.of_forall (subset_univ _))
      _ = ∫ x : ℝ, a₂ x := setIntegral_univ
  linarith

/-- Under `IsPerturbedDampingBound`, the spatial majorant $a_2$ is antitone on $[0, \infty)$
(from $x a_2'(x) \le 0$). -/
theorem antitoneOn_Ici_of_isPerturbedDampingBound (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) :
    AntitoneOn a₂ (Ici 0) := by
  have hdiff : Differentiable ℝ a₂ := ha.boundedC1Real.differentiable
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact nonpos_of_mul_nonpos_right (ha.mul_deriv_nonpos x) hx

/-- Under `IsPerturbedDampingBound`, the spatial majorant $a_2$ is monotone on $(-\infty, 0]$
(from $x a_2'(x) \le 0$). -/
theorem monotoneOn_Iic_of_isPerturbedDampingBound (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) :
    MonotoneOn a₂ (Iic 0) := by
  have hdiff : Differentiable ℝ a₂ := ha.boundedC1Real.differentiable
  refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  exact nonneg_of_mul_nonpos_right (ha.mul_deriv_nonpos x) hx

/-- Specialization of `IsPerturbedDampingBound` at baseline $\mu_0 = 0$ coincides with
`IsSeparatedDampingBound`. -/
theorem isPerturbedDampingBound_zero_iff :
    IsPerturbedDampingBound 0 a a₁ a₂ Ca ↔ IsSeparatedDampingBound a a₁ a₂ Ca := by
  simp only [isPerturbedDampingBound_iff, isSeparatedDampingBound_iff, sub_zero, le_refl,
    true_and]

/-- Lifting `IsSeparatedDampingBound` to `IsPerturbedDampingBound 0`. -/
theorem IsSeparatedDampingBound.isPerturbedDampingBound
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) : IsPerturbedDampingBound 0 a a₁ a₂ Ca :=
  isPerturbedDampingBound_zero_iff.mpr ha

/-- Specialization of `IsPerturbedDamping` at baseline $\mu_0 = 0$ coincides with
`IsSeparatedDamping`. -/
theorem isPerturbedDamping_zero_iff : IsPerturbedDamping 0 a ↔ IsSeparatedDamping a := by
  simp only [isPerturbedDamping_iff, isSeparatedDamping_iff, isPerturbedDampingBound_zero_iff]

/-- Lifting `IsSeparatedDamping` to `IsPerturbedDamping 0`. -/
theorem IsSeparatedDamping.isPerturbedDamping (ha : IsSeparatedDamping a) :
    IsPerturbedDamping 0 a :=
  isPerturbedDamping_zero_iff.mpr ha

end PerturbedDampingConsequences

/-- Smooth positive-baseline porous-media damping coefficient
$a(t, x) = \mu_0 + (1 + t)^{-2} + (1 + x^2)^{-1}$. -/
def constAddCanonicalDamping (μ₀ t x : ℝ) : ℝ := μ₀ + canonicalDamping t x

/-- Defining equation for `constAddCanonicalDamping`. -/
theorem constAddCanonicalDamping_def (μ₀ t x : ℝ) :
    constAddCanonicalDamping μ₀ t x = μ₀ + canonicalDamping t x := by rfl

/-- Nonnegativity of `constAddCanonicalDamping μ₀ t x` for $\mu_0 \ge 0$ and $t \ge 0$. -/
theorem constAddCanonicalDamping_nonneg {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ constAddCanonicalDamping μ₀ t x := by
  intro t ht x
  rw [constAddCanonicalDamping_def, canonicalDamping_def]
  have h1t : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  positivity

/-- Smooth witness: `constAddCanonicalDamping μ₀` satisfies `IsPerturbedDampingBound μ₀` with
`canonicalDampingTime`, `canonicalDampingSpace`, and mass $C_a = 3 + 2\pi$ for every
$\mu_0 \ge 0$. -/
theorem isPerturbedDampingBound_constAddCanonicalDamping {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    IsPerturbedDampingBound μ₀ (constAddCanonicalDamping μ₀) canonicalDampingTime
      canonicalDampingSpace (3 + 2 * Real.pi) := by
  have hc := isSeparatedDampingBound_canonicalDamping
  obtain ⟨hcd_can, M₀, hM₀_nn, hM₀⟩ := hc.boundedC1HalfSpace
  have huncurry : Function.uncurry (constAddCanonicalDamping μ₀) =
      fun p : ℝ × ℝ ↦ μ₀ + Function.uncurry canonicalDamping p := by
    ext ⟨t, x⟩; rfl
  refine ⟨hμ₀, ⟨?_, μ₀ + M₀, add_nonneg hμ₀ hM₀_nn, fun t ht x ↦ ⟨?_, ?_, ?_⟩⟩,
    hc.boundedC1HalfLine, hc.boundedC1Real, fun _ ht ↦ hc.a₁_nonneg ht, hc.a₂_nonneg,
    fun t ht x ↦ ?_, ⟨hc.integrableOn_a₁, hc.integrable_a₂, hc.integral_add_eq⟩,
    hc.mul_deriv_nonpos⟩
  · rw [huncurry]; exact contDiffOn_const.add hcd_can
  · rw [constAddCanonicalDamping_def]
    calc |μ₀ + canonicalDamping t x|
      _ ≤ |μ₀| + |canonicalDamping t x| := abs_add_le _ _
      _ = μ₀ + |canonicalDamping t x| := by rw [abs_of_nonneg hμ₀]
      _ ≤ μ₀ + M₀ := add_le_add le_rfl (hM₀ t ht x).1
  · simp only [constAddCanonicalDamping_def, derivWithin_const_add]
    exact (hM₀ t ht x).2.1.trans (le_add_of_nonneg_left hμ₀)
  · simp only [constAddCanonicalDamping_def, deriv_const_add]
    exact (hM₀ t ht x).2.2.trans (le_add_of_nonneg_left hμ₀)
  · simp only [constAddCanonicalDamping_def, add_sub_cancel_left, deriv_const_add,
      derivWithin_const_add]
    exact hc.pointwise_bound ht x

/-- `constAddCanonicalDamping μ₀` satisfies `IsPerturbedDamping μ₀` for every $\mu_0 \ge 0$. -/
theorem isPerturbedDamping_constAddCanonicalDamping {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    IsPerturbedDamping μ₀ (constAddCanonicalDamping μ₀) :=
  (isPerturbedDampingBound_constAddCanonicalDamping hμ₀).isPerturbedDamping

end PerturbedDamping

/-! ### 4. $L^1$ Grönwall Inequalities -/

section Gronwall

/-- Repaired $L^1$ Grönwall inequality on $[0, T]$ with nonnegative constant $C_0 \ge 0$:
if $f \in C([0, T])$ satisfies $f \ge 0$ on $[0, T]$, $b \in L^1([0, \infty))$ is nonnegative on
$[0, \infty)$, and $f(t) \le f(0) + C_0 \int_0^t b(\tau) f(\tau)\,\mathrm{d}\tau$ on $[0, T]$, then
$f(t) \le \exp\bigl(C_0 \int_0^\infty b(\tau)\,\mathrm{d}\tau\bigr) f(0)$ for all $t \in [0, T]$. -/
theorem gronwall_of_nonneg_integrable_bound_of_nonneg {T C₀ : ℝ} {f b : ℝ → ℝ}
    (hC₀ : 0 ≤ C₀)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hb_int : IntegrableOn b (Ici 0))
    (hb_nn : ∀ t ≥ 0, 0 ≤ b t)
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ f 0 + C₀ * ∫ τ in (0 : ℝ)..t, b τ * f τ) :
    ∀ t ∈ Icc 0 T, f t ≤ Real.exp (C₀ * ∫ τ in Ici (0 : ℝ), b τ) * f 0 := by
  have hk_int : IntegrableOn (fun τ ↦ C₀ * b τ) (Icc 0 T) :=
    (hb_int.mono_set Icc_subset_Ici_self).const_mul C₀
  have hk_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ C₀ * b τ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ mul_nonneg hC₀ (hb_nn τ hτ.1)
  have hle' : ∀ t ∈ Icc 0 T, f t ≤ f 0 + ∫ τ in (0 : ℝ)..t, (C₀ * b τ) * f τ := by
    intro t ht
    have hmul : (∫ τ in (0 : ℝ)..t, (C₀ * b τ) * f τ) = C₀ * ∫ τ in (0 : ℝ)..t, b τ * f τ := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul C₀ _
    rw [hmul]; exact hf_le t ht
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hf_cont hk_int hk_nn hle' t ht
  have hint_le : (∫ τ in (0 : ℝ)..t, C₀ * b τ) ≤ C₀ * ∫ τ in Ici (0 : ℝ), b τ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hb_int
        (ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ hb_nn τ hτ)
        (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le))
      hC₀
  have hf0 : 0 ≤ f 0 := hf_nn 0 ⟨le_rfl, ht.1.trans ht.2⟩
  calc f t
    _ ≤ f 0 * Real.exp (∫ τ in (0 : ℝ)..t, C₀ * b τ) := hgr
    _ ≤ f 0 * Real.exp (C₀ * ∫ τ in Ici (0 : ℝ), b τ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hf0
    _ = Real.exp (C₀ * ∫ τ in Ici (0 : ℝ), b τ) * f 0 := mul_comm _ _

/-- Repaired $L^1$ Grönwall inequality on $[0, T]$ with half-line $L^1$ weight: if
$f \in C([0, T])$ satisfies $f \ge 0$ on $[0, T]$, $b \in L^1([0, \infty))$ is nonnegative on
$[0, \infty)$, and $f(t) \le f(0) + C_0 \int_0^t b(\tau) f(\tau)\,\mathrm{d}\tau$ on $[0, T]$, then
$f(t) \le \exp\bigl(\max(C_0, 0) \int_0^\infty b(\tau)\,\mathrm{d}\tau\bigr) f(0)$ for all
$t \in [0, T]$. -/
theorem gronwall_of_nonneg_integrable_bound {T C₀ : ℝ} {f b : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hb_int : IntegrableOn b (Ici 0))
    (hb_nn : ∀ t ≥ 0, 0 ≤ b t)
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ f 0 + C₀ * ∫ τ in (0 : ℝ)..t, b τ * f τ) :
    ∀ t ∈ Icc 0 T, f t ≤ Real.exp (max C₀ 0 * ∫ τ in Ici (0 : ℝ), b τ) * f 0 := by
  refine gronwall_of_nonneg_integrable_bound_of_nonneg (le_max_right C₀ 0) hf_cont hf_nn hb_int
    hb_nn fun t ht ↦ (hf_le t ht).trans ?_
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, b τ * f τ :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
      mul_nonneg (hb_nn τ hτ.1) (hf_nn τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hint_nn) (f 0)

/-- Shifted-exponential half-line $L^1$ Grönwall inequality on $[0, T]$ with baseline
$\mu_0 \ge 0$ (`\label{gr}`, Lemma 2.3): if $f \in C([0, T])$ satisfies $f \ge 0$ on $[0, T]$,
$b \in L^1([0, \infty))$ is nonnegative on $[0, \infty)$, and
$e^{\mu_0 t} f(t) \le f(0) + \int_0^t (\mu_0 + b(\tau)) e^{\mu_0 \tau} f(\tau)\,\mathrm{d}\tau$
on $[0, T]$, then $f(t) \le \exp\bigl(\int_0^\infty b(\tau)\,\mathrm{d}\tau\bigr) f(0)$ for all
$t \in [0, T]$. -/
theorem gronwall_exp_of_nonneg_integrable_bound {T μ₀ : ℝ} {f b : ℝ → ℝ}
    (hμ₀ : 0 ≤ μ₀)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hb_int : IntegrableOn b (Ici 0))
    (hb_nn : ∀ t ≥ 0, 0 ≤ b t)
    (hf_le : ∀ t ∈ Icc 0 T,
      Real.exp (μ₀ * t) * f t ≤
        f 0 + ∫ τ in (0 : ℝ)..t, (μ₀ + b τ) * Real.exp (μ₀ * τ) * f τ) :
    ∀ t ∈ Icc 0 T, f t ≤ Real.exp (∫ τ in Ici (0 : ℝ), b τ) * f 0 := by
  let u : ℝ → ℝ := fun τ ↦ Real.exp (μ₀ * τ) * f τ
  let k : ℝ → ℝ := fun τ ↦ μ₀ + b τ
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
  have hk_int : IntegrableOn k (Icc 0 T) :=
    continuousOn_const.integrableOn_Icc.add (hb_int.mono_set Icc_subset_Ici_self)
  have hk_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ k τ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ add_nonneg hμ₀ (hb_nn τ hτ.1)
  have hle' : ∀ t ∈ Icc 0 T, u t ≤ f 0 + ∫ τ in (0 : ℝ)..t, k τ * u τ := by
    intro t ht
    have h := hf_le t ht
    simp only [k, u, mul_assoc] at h ⊢
    exact h
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int hk_nn hle' t ht
  have hb_ii : IntervalIntegrable b volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hb_int.mono_set Icc_subset_Ici_self)
  have hk_eq : (∫ τ in (0 : ℝ)..t, k τ) = μ₀ * t + ∫ τ in (0 : ℝ)..t, b τ := by
    dsimp only [k]
    rw [intervalIntegral.integral_add intervalIntegrable_const hb_ii,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t μ₀]
  have hint_le : (∫ τ in (0 : ℝ)..t, b τ) ≤ ∫ τ in Ici (0 : ℝ), b τ := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set hb_int
      (ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ hb_nn τ hτ)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1.le)
  have hf0 : 0 ≤ f 0 := hf_nn 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hmain : Real.exp (μ₀ * t) * f t ≤
      Real.exp (μ₀ * t) * (Real.exp (∫ τ in Ici (0 : ℝ), b τ) * f 0) := by
    calc Real.exp (μ₀ * t) * f t
      _ = u t := rfl
      _ ≤ f 0 * Real.exp (∫ τ in (0 : ℝ)..t, k τ) := hgr
      _ = f 0 * (Real.exp (μ₀ * t) * Real.exp (∫ τ in (0 : ℝ)..t, b τ)) := by
          rw [hk_eq, Real.exp_add]
      _ ≤ f 0 * (Real.exp (μ₀ * t) * Real.exp (∫ τ in Ici (0 : ℝ), b τ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (Real.exp_nonneg _)) hf0
      _ = Real.exp (μ₀ * t) * (Real.exp (∫ τ in Ici (0 : ℝ), b τ) * f 0) := by ring
  exact le_of_mul_le_mul_left hmain (Real.exp_pos (μ₀ * t))

end Gronwall

end Papers.arxiv_2212_11072
