module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamics analysis of the
   fractional-order Lagrange system", arXiv:2211.11459, https://arxiv.org/abs/2211.11459.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2211_11459.Defs

import PaperLib.Analysis.FractionalCalculus.CaputoODE
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional Euler Numerical Integration of the Lagrange System

Formalizes Section 4 of Mihai Ivan, *Dynamics analysis of the fractional-order Lagrange system*,
`arXiv:2211.11459` (2022), under standard Lean axioms:

- General Fractional Euler discretization `(4.4)` on uniform grids $t_j = t_0 + j h$:
  $y_{j+1} = y_j + \frac{h^q}{\Gamma(q + 1)} f(t_j, y_j)$.
- Componentwise Fractional Euler iteration `(4.8)` for the feedback-controlled fractional-order
  Lagrange system `(3.3)` / `(4.5)` from perturbed equilibrium initial data
  $x^i(0) = x_e^i + \varepsilon$.
- Exact one-step Riemann–Liouville quadrature on constant functions and the Volterra integral
  increment decomposition `(4.2)` $\to$ `(4.4)`.
- Quantitative local truncation error estimate, discrete Lipschitz error propagation, uniform-error
  geometric bound, and explicit $O(h)$ convergence at order $q = 1$.
- Formal disproof of the Section 4 convergence claim
  (`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 427–428: "the numerical algorithm
  given by (4.9) [i.e., (4.8)] is convergent") for all fractional orders $q \in (0, 1)$,
  demonstrated both on the constant-RHS Caputo IVP $D_0^q y = 1$, $y(0) = 0$ and on the invariant
  system `(3.3)` / `(4.8)` (for both $c_2 < 0$ and $c_2 > 0$, since the memoryless step factor
  $h^q / \Gamma(q + 1)$ yields cumulative exponent $N^{1 - q} \to +\infty$ as $N \to \infty$),
  paired with a non-vacuity witness at the Example 4.1 parameters.
- Concrete parameter setup and step evaluation for Example 4.1
  ($c_1 = -1.75$, $c_2 = -2$, $h = 0.01$, $e_3^{1.75} = (0, 0, 1.75)^T$, $\varepsilon = 0.01$).

## Main declarations

- `Papers.arxiv_2211_11459.eulerGrid`, `Papers.arxiv_2211_11459.fractionalEulerStep`,
  `Papers.arxiv_2211_11459.fractionalEulerSeq`: uniform grid and Fractional Euler scheme `(4.4)`.
- `Papers.arxiv_2211_11459.perturbedEquilibrium`,
  `Papers.arxiv_2211_11459.controlledLagrangeEulerSeq`,
  `Papers.arxiv_2211_11459.controlledLagrangeEulerSeq_zero_coord`,
  `Papers.arxiv_2211_11459.controlledLagrangeEulerSeq_one_coord`,
  `Papers.arxiv_2211_11459.controlledLagrangeEulerSeq_two_coord`: controlled Lagrange Euler
  iteration `(4.8)` and its three coordinate recurrences.
- `Papers.arxiv_2211_11459.riemannLiouvilleIntegral_const_step`,
  `Papers.arxiv_2211_11459.volterra_step_decomp`: exact constant-step Riemann–Liouville
  quadrature and Volterra increment decomposition.
- `Papers.arxiv_2211_11459.fractionalEulerTruncationError`,
  `Papers.arxiv_2211_11459.norm_fractionalEulerTruncationError_le`,
  `Papers.arxiv_2211_11459.norm_fractionalEuler_error_step`,
  `Papers.arxiv_2211_11459.norm_fractionalEuler_error_bound_of_uniform_trunc`,
  `Papers.arxiv_2211_11459.norm_fractionalEuler_order_one_le`,
  `Papers.arxiv_2211_11459.tendsto_fractionalEuler_order_one`: truncation error, discrete
  Gronwall propagation, and $O(h)$ convergence at $q = 1$.
- `Papers.arxiv_2211_11459.example41Seq`, `Papers.arxiv_2211_11459.example41Seq_zero`,
  `Papers.arxiv_2211_11459.example41Seq_one_at_one`: Example 4.1 sequence and initial step.
- `Papers.arxiv_2211_11459.fractionalEulerSeq_const_one`,
  `Papers.arxiv_2211_11459.refute_fractionalEuler_convergent_const_rhs`,
  `Papers.arxiv_2211_11459.controlledLagrangeEulerSeq_eqPt3_exact`,
  `Papers.arxiv_2211_11459.controlledLagrange_axis3_isCaputoSol`,
  `Papers.arxiv_2211_11459.refute_controlledLagrangeEuler_convergent_of_neg`,
  `Papers.arxiv_2211_11459.refute_controlledLagrangeEuler_convergent_of_pos`,
  `Papers.arxiv_2211_11459.refute_controlledLagrangeEuler_hypotheses_nonvacuous`,
  `Papers.arxiv_2211_11459.refute_controlledLagrangeEuler_pos_hypotheses_nonvacuous`: formal
  refutation of Section 4 convergence for $q \in (0, 1)$.

## Source correspondence

* `MI-stability_fractional-order-Lagrange_system-2022.tex`:
  - Equation `(4.4)`: `eulerGrid`, `fractionalEulerStep`, `fractionalEulerSeq`,
    `riemannLiouvilleIntegral_const_step`.
  - Equation `(4.8)`: `perturbedEquilibrium`, `controlledLagrangeEulerSeq`,
    `controlledLagrangeEulerSeq_zero_coord`, `controlledLagrangeEulerSeq_one_coord`,
    `controlledLagrangeEulerSeq_two_coord`.
  - Section 4 convergence claim (`lines 427–428`): `tendsto_fractionalEuler_order_one` (order
    $q = 1$) and `refute_fractionalEuler_convergent_const_rhs`,
    `refute_controlledLagrangeEuler_convergent_of_neg`,
    `refute_controlledLagrangeEuler_convergent_of_pos` (refutation for $q \in (0, 1)$).
  - Example 4.1 and Remark 4.1: `example41Seq`, `example41Seq_zero`, `example41Seq_one_at_one`,
    `controlledLagrangeEulerSeq_eq_of_equilibrium`,
    `refute_controlledLagrangeEuler_hypotheses_nonvacuous`,
    `refute_controlledLagrangeEuler_pos_hypotheses_nonvacuous`.

## Formalization notes

Section 4 (`lines 427–428`) asserts convergence of the memoryless Fractional Euler algorithm
`(4.8)` for $q \in (0, 1)$, which is formally refuted in this module; see
`Papers/arxiv_2211_11459/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_11459

open Filter MeasureTheory Metric Set Topology

private lemma gamma_two : Real.Gamma ((1 : ℝ) + 1) = 1 := by
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

/-! ### Uniform Time Grid and General Fractional Euler Method `(4.4)` -/

/-- Uniform time grid $t_n = t_0 + n h$ for the Fractional Euler method `(4.4)`. -/
@[expose] def eulerGrid (t₀ h : ℝ) (n : ℕ) : ℝ :=
  t₀ + (n : ℝ) * h

/-- Definitional unfolding of `eulerGrid`. -/
lemma eulerGrid_def (t₀ h : ℝ) (n : ℕ) : eulerGrid t₀ h n = t₀ + (n : ℝ) * h := rfl

@[simp] lemma eulerGrid_zero (t₀ h : ℝ) : eulerGrid t₀ h 0 = t₀ := by simp [eulerGrid]

lemma eulerGrid_succ (t₀ h : ℝ) (n : ℕ) : eulerGrid t₀ h (n + 1) = eulerGrid t₀ h n + h := by
  simp only [eulerGrid, Nat.cast_add, Nat.cast_one]; ring

lemma eulerGrid_nonneg {t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h) (n : ℕ) :
    0 ≤ eulerGrid t₀ h n := by
  unfold eulerGrid; positivity

lemma eulerGrid_mono {t₀ h : ℝ} (hh : 0 ≤ h) {m n : ℕ} (hmn : m ≤ n) :
    eulerGrid t₀ h m ≤ eulerGrid t₀ h n := by
  unfold eulerGrid; gcongr

lemma eulerGrid_lt_succ {t₀ h : ℝ} (hh : 0 < h) (n : ℕ) :
    eulerGrid t₀ h n < eulerGrid t₀ h (n + 1) := by
  rw [eulerGrid_succ]; linarith

section GeneralEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single Fractional Euler step `(4.4)`:
$y_{j+1} = y_j + \frac{h^q}{\Gamma(q + 1)} f(t_j, y_j)$. -/
@[expose] noncomputable def fractionalEulerStep (q h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) : E :=
  y + (h ^ q / Real.Gamma (q + 1)) • f t y

/-- Definitional unfolding of `fractionalEulerStep`. -/
lemma fractionalEulerStep_def (q h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) :
    fractionalEulerStep q h f t y = y + (h ^ q / Real.Gamma (q + 1)) • f t y := rfl

/-- At order $q = 1$, `fractionalEulerStep` reduces to the classical forward Euler step
$y + h f(t, y)$ since $\Gamma(2) = 1$. -/
@[simp] theorem fractionalEulerStep_order_one (h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) :
    fractionalEulerStep 1 h f t y = y + h • f t y := by
  rw [fractionalEulerStep_def, Real.rpow_one, gamma_two, div_one]

/-- Fractional Euler sequence `(4.4)` generated recursively from $y_0$ on the uniform grid
$t_j = t_0 + j h$: $y_{j+1} = y_j + \frac{h^q}{\Gamma(q + 1)} f(t_j, y_j)$. -/
@[expose] noncomputable def fractionalEulerSeq (q h : ℝ) (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) :
    ℕ → E
  | 0 => y₀
  | j + 1 =>
      fractionalEulerStep q h f (eulerGrid t₀ h j) (fractionalEulerSeq q h f t₀ y₀ j)

@[simp] lemma fractionalEulerSeq_zero (q h : ℝ) (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) :
    fractionalEulerSeq q h f t₀ y₀ 0 = y₀ := rfl

@[simp] lemma fractionalEulerSeq_succ (q h : ℝ) (f : ℝ → E → E) (t₀ : ℝ) (y₀ : E) (j : ℕ) :
    fractionalEulerSeq q h f t₀ y₀ (j + 1) =
      fractionalEulerStep q h f (eulerGrid t₀ h j) (fractionalEulerSeq q h f t₀ y₀ j) := rfl

/-- If $y_0$ is a common zero of $f(t_j, \cdot)$ along all grid points, the Fractional Euler
sequence remains stationary at $y_0$. -/
theorem fractionalEulerSeq_const_of_field_eq_zero {q h : ℝ} {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E}
    (hf : ∀ j : ℕ, f (eulerGrid t₀ h j) y₀ = 0) (n : ℕ) :
    fractionalEulerSeq q h f t₀ y₀ n = y₀ := by
  induction n with
  | zero => rfl
  | succ j ih => simp [ih, fractionalEulerStep_def, hf j]

end GeneralEuler

/-! ### Fractional Euler Iteration `(4.8)` for the Controlled Lagrange System -/

/-- Perturbed initial state $x(0) = x_e + (\varepsilon, \varepsilon, \varepsilon)^T$ in `(4.8)`. -/
@[expose] noncomputable def perturbedEquilibrium (xe : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  xe + vec3 eps eps eps

/-- Definitional unfolding of `perturbedEquilibrium`. -/
lemma perturbedEquilibrium_def (xe : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    perturbedEquilibrium xe eps = xe + vec3 eps eps eps := rfl

@[simp] lemma perturbedEquilibrium_zero_coord (xe : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    perturbedEquilibrium xe eps 0 = xe 0 + eps := rfl

@[simp] lemma perturbedEquilibrium_one_coord (xe : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    perturbedEquilibrium xe eps 1 = xe 1 + eps := rfl

@[simp] lemma perturbedEquilibrium_two_coord (xe : EuclideanSpace ℝ (Fin 3)) (eps : ℝ) :
    perturbedEquilibrium xe eps 2 = xe 2 + eps := rfl

@[simp] lemma perturbedEquilibrium_zero_eps (xe : EuclideanSpace ℝ (Fin 3)) :
    perturbedEquilibrium xe 0 = xe :=
  euclidean3_ext (add_zero _) (add_zero _) (add_zero _)

/-- Fractional Euler iteration `(4.8)` for the feedback-controlled fractional-order Lagrange
system `(3.3)` / `(4.5)` starting from $x_0$ at $t_0 = 0$. -/
@[expose] noncomputable def controlledLagrangeEulerSeq (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ℕ → EuclideanSpace ℝ (Fin 3) :=
  fractionalEulerSeq q h (fun _ x ↦ controlledLagrangeField c₁ c₂ x) 0 x₀

/-- Definitional unfolding of `controlledLagrangeEulerSeq`. -/
lemma controlledLagrangeEulerSeq_def (c₁ c₂ q h : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ =
      fractionalEulerSeq q h (fun _ x ↦ controlledLagrangeField c₁ c₂ x) 0 x₀ := rfl

@[simp] lemma controlledLagrangeEulerSeq_zero (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ 0 = x₀ := rfl

lemma controlledLagrangeEulerSeq_succ (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ (j + 1) =
      fractionalEulerStep q h (fun _ x ↦ controlledLagrangeField c₁ c₂ x) (eulerGrid 0 h j)
        (controlledLagrangeEulerSeq c₁ c₂ q h x₀ j) := rfl

/-- First coordinate recurrence of `(4.8)`:
$x^1(j+1) = x^1(j) + \frac{h^q}{\Gamma(q + 1)}(x^2(j) x^3(j) + c_1 x^1(j))$. -/
theorem controlledLagrangeEulerSeq_zero_coord (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ (j + 1) 0 =
      controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 0 +
        (h ^ q / Real.Gamma (q + 1)) *
          (controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 1 *
              controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 2 +
            c₁ * controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 0) := rfl

/-- Second coordinate recurrence of `(4.8)`:
$x^2(j+1) = x^2(j) + \frac{h^q}{\Gamma(q + 1)}(x^1(j) x^3(j) + c_2 x^2(j))$. -/
theorem controlledLagrangeEulerSeq_one_coord (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ (j + 1) 1 =
      controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 1 +
        (h ^ q / Real.Gamma (q + 1)) *
          (controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 0 *
              controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 2 +
            c₂ * controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 1) := rfl

/-- Third coordinate recurrence of `(4.8)`:
$x^3(j+1) = x^3(j) + \frac{h^q}{\Gamma(q + 1)}(x^1(j) x^2(j) + c_2 x^3(j))$. -/
theorem controlledLagrangeEulerSeq_two_coord (c₁ c₂ q h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h x₀ (j + 1) 2 =
      controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 2 +
        (h ^ q / Real.Gamma (q + 1)) *
          (controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 0 *
              controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 1 +
            c₂ * controlledLagrangeEulerSeq c₁ c₂ q h x₀ j 2) := rfl

/-- Exact equilibrium stationarity for `(4.8)`: when $\varepsilon = 0$ and $x_e$ is an
equilibrium of `controlledLagrangeField c₁ c₂`, every Fractional Euler iterate equals $x_e$. -/
theorem controlledLagrangeEulerSeq_eq_of_equilibrium {c₁ c₂ q h : ℝ}
    {xe : EuclideanSpace ℝ (Fin 3)} (hxe : controlledLagrangeField c₁ c₂ xe = 0) (n : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h (perturbedEquilibrium xe 0) n = xe := by
  rw [perturbedEquilibrium_zero_eps]
  exact fractionalEulerSeq_const_of_field_eq_zero (fun _ ↦ hxe) n

/-! ### Exact Constant-Step Riemann–Liouville Quadrature and Volterra Splitting -/

/-- Exact one-step Riemann–Liouville quadrature on a constant function:
for $q > 0$ and $h \ge 0$,
$(I_{t_j^+}^q (s \mapsto v))(t_j + h) = \frac{h^q}{\Gamma(q + 1)} v$,
which yields the Fractional Euler update `(4.4)` from the Volterra equation `(4.2)` by freezing
$s \mapsto f(s, y(s))$ at $s = t_j$ on $[t_j, t_{j+1}]$. -/
theorem riemannLiouvilleIntegral_const_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q h : ℝ} (hq : 0 < q) (hh : 0 ≤ h)
    (t_j : ℝ) (v : E) :
    riemannLiouvilleIntegral q t_j (fun _ ↦ v) (t_j + h) =
      (h ^ q / Real.Gamma (q + 1)) • v := by
  rw [MeasureTheory.riemannLiouvilleIntegral_const hq (by linarith) v, add_sub_cancel_left]

/-- Exact Volterra increment decomposition across $[t_j, t_{j+1}]$: for any solution of
$y(t) = y(0) + (I_{0^+}^q (s \mapsto f(s, y(s))))(t)$ on $[0, T]$ with continuous $s \mapsto
f(s, y(s))$, $y(t_{j+1}) - y(t_j)$ splits into the local fractional integral over $(t_j, t_{j+1})$
plus the memory-kernel tail integral over $(0, t_j)$. -/
theorem volterra_step_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q h T : ℝ} {f : ℝ → E → E} {y : ℝ → E} {j : ℕ}
    (hq : 0 < q) (hh : 0 ≤ h) (hT : eulerGrid 0 h (j + 1) ≤ T)
    (hf_cont : ContinuousOn (fun s ↦ f s (y s)) (Icc 0 T))
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      y t = y 0 + riemannLiouvilleIntegral q 0 (fun s ↦ f s (y s)) t) :
    y (eulerGrid 0 h (j + 1)) - y (eulerGrid 0 h j) =
      riemannLiouvilleIntegral q (eulerGrid 0 h j) (fun s ↦ f s (y s)) (eulerGrid 0 h (j + 1)) +
        ∫ s in Ioo (0 : ℝ) (eulerGrid 0 h j),
          (((eulerGrid 0 h (j + 1) - s) ^ (q - 1) - (eulerGrid 0 h j - s) ^ (q - 1)) /
            Real.Gamma q) • f s (y s) := by
  let g : ℝ → E := fun s ↦ f s (y s)
  let t₁ : ℝ := eulerGrid 0 h j
  let t₂ : ℝ := eulerGrid 0 h (j + 1)
  have ht₁_nn : 0 ≤ t₁ := eulerGrid_nonneg le_rfl hh j
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; rw [eulerGrid_succ]; linarith
  have ht₁_T : t₁ ≤ T := ht₁₂.trans hT
  rw [hy t₂ ⟨ht₁_nn.trans ht₁₂, hT⟩, hy t₁ ⟨ht₁_nn, ht₁_T⟩, add_sub_add_left_eq_sub]
  have hint_t₂ : IntegrableOn (fun s ↦ ((t₂ - s) ^ (q - 1) / Real.Gamma q) • g s) (Ioc 0 t₂) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      (ContinuousOn.riemannLiouvilleIntegrable hq (hf_cont.mono (Icc_subset_Icc_right hT)))
  have hint_t₁ : IntegrableOn (fun s ↦ ((t₁ - s) ^ (q - 1) / Real.Gamma q) • g s) (Ioo 0 t₁) :=
    ContinuousOn.riemannLiouvilleIntegrable hq (hf_cont.mono (Icc_subset_Icc_right ht₁_T))
  have hint_left : IntegrableOn (fun s ↦ ((t₂ - s) ^ (q - 1) / Real.Gamma q) • g s) (Ioc 0 t₁) :=
    hint_t₂.mono_set (Ioc_subset_Ioc_right ht₁₂)
  have hint_right :
      IntegrableOn (fun s ↦ ((t₂ - s) ^ (q - 1) / Real.Gamma q) • g s) (Ioc t₁ t₂) :=
    hint_t₂.mono_set (Ioc_subset_Ioc_left ht₁_nn)
  have hdisj : Disjoint (Ioc (0 : ℝ) t₁) (Ioc t₁ t₂) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    ← integral_Ioc_eq_integral_Ioo, ← (Ioc_union_Ioc_eq_Ioc ht₁_nn ht₁₂),
    setIntegral_union hdisj measurableSet_Ioc hint_left hint_right,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, add_comm, add_sub_assoc]
  congr 1
  rw [← integral_sub ((integrableOn_Ioc_iff_integrableOn_Ioo).mp hint_left) hint_t₁]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← sub_smul, sub_div]

/-! ### Local Truncation Error and Discrete Convergence Analysis -/

/-- Local truncation error
$T_j = y(t_{j+1}) - \bigl(y(t_j) + \frac{h^q}{\Gamma(q + 1)} f(t_j, y(t_j))\bigr)$
of the Fractional Euler scheme `(4.4)` along a trajectory $y$. -/
@[expose] noncomputable def fractionalEulerTruncationError {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q h : ℝ) (f : ℝ → E → E) (y : ℝ → E) (j : ℕ) : E :=
  y (eulerGrid 0 h (j + 1)) -
    fractionalEulerStep q h f (eulerGrid 0 h j) (y (eulerGrid 0 h j))

/-- Definitional unfolding of `fractionalEulerTruncationError`. -/
lemma fractionalEulerTruncationError_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q h : ℝ) (f : ℝ → E → E) (y : ℝ → E) (j : ℕ) :
    fractionalEulerTruncationError q h f y j =
      y (eulerGrid 0 h (j + 1)) -
        fractionalEulerStep q h f (eulerGrid 0 h j) (y (eulerGrid 0 h j)) := rfl

private lemma continuousOn_of_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {s : Set ℝ} {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ x ∈ s, ∀ z ∈ s, ‖g x - g z‖ ≤ K * |x - z|) :
    ContinuousOn g s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun z hz hxz ↦ ?_⟩
  rw [dist_eq_norm, Real.norm_eq_abs] at hxz
  rw [dist_eq_norm]
  calc ‖g z - g x‖ ≤ K * |z - x| := hK z hz x hx
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hxz.le hK_nn
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma integrableOn_rlKernel_Ioo {q t x : ℝ} (hq : 0 < q) (hx : x ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (q - 1) / Real.Gamma q) (Ioo 0 x) := by
  have h : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (q - 1) / Real.Gamma q) (Ioc 0 t) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    simpa [riemannLiouvilleIntegrable_iff] using
      (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hq (continuousOn_const (c := (1 : ℝ))))
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp (h.mono_set (Ioc_subset_Ioc_right hx))

private lemma integral_kernel_diff_Ioo {q h : ℝ} (hq : 0 < q) (hh : 0 ≤ h) (t_j : ℝ)
    (ht_j : 0 ≤ t_j) :
    (∫ s in Ioo (0 : ℝ) t_j,
      ((t_j - s) ^ (q - 1) - (t_j + h - s) ^ (q - 1)) / Real.Gamma q) =
      (t_j ^ q + h ^ q - (t_j + h) ^ q) / Real.Gamma (q + 1) := by
  have hint2_all :
      IntegrableOn (fun s : ℝ ↦ (t_j + h - s) ^ (q - 1) / Real.Gamma q) (Ioc 0 (t_j + h)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_rlKernel_Ioo hq le_rfl)
  have hdisj : Disjoint (Ioc (0 : ℝ) t_j) (Ioc t_j (t_j + h)) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  have hval1 : (∫ s in Ioo (0 : ℝ) t_j, (t_j - s) ^ (q - 1) / Real.Gamma q) =
      t_j ^ q / Real.Gamma (q + 1) := by
    simpa [riemannLiouvilleIntegral_def] using
      MeasureTheory.riemannLiouvilleIntegral_const hq ht_j (1 : ℝ)
  have hval_all : (∫ s in Ioo (0 : ℝ) (t_j + h), (t_j + h - s) ^ (q - 1) / Real.Gamma q) =
      (t_j + h) ^ q / Real.Gamma (q + 1) := by
    simpa [riemannLiouvilleIntegral_def] using
      MeasureTheory.riemannLiouvilleIntegral_const hq (by linarith : (0 : ℝ) ≤ t_j + h) (1 : ℝ)
  have hval_right : (∫ s in Ioo t_j (t_j + h), (t_j + h - s) ^ (q - 1) / Real.Gamma q) =
      h ^ q / Real.Gamma (q + 1) := by
    simpa [riemannLiouvilleIntegral_def] using riemannLiouvilleIntegral_const_step hq hh t_j (1 : ℝ)
  have hsplit : (∫ s in Ioo (0 : ℝ) (t_j + h), (t_j + h - s) ^ (q - 1) / Real.Gamma q) =
      (∫ s in Ioo (0 : ℝ) t_j, (t_j + h - s) ^ (q - 1) / Real.Gamma q) +
        (∫ s in Ioo t_j (t_j + h), (t_j + h - s) ^ (q - 1) / Real.Gamma q) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← (Ioc_union_Ioc_eq_Ioc ht_j (by linarith : t_j ≤ t_j + h)),
      setIntegral_union hdisj measurableSet_Ioc
        (hint2_all.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hint2_all.mono_set (Ioc_subset_Ioc_left ht_j)),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hval2 : (∫ s in Ioo (0 : ℝ) t_j, (t_j + h - s) ^ (q - 1) / Real.Gamma q) =
      (t_j + h) ^ q / Real.Gamma (q + 1) - h ^ q / Real.Gamma (q + 1) := by
    linarith [hval_all, hsplit, hval_right]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ sub_div _ _ _),
    integral_sub (integrableOn_rlKernel_Ioo hq le_rfl)
      (integrableOn_rlKernel_Ioo hq (by linarith)), hval1, hval2]
  ring

/-- Quantitative local truncation error bound for the Fractional Euler method `(4.4)`:
for $0 < q \le 1$, step size $h > 0$, and a Volterra trajectory $y$ on $[0, T]$ along which
$s \mapsto f(s, y(s))$ is bounded by $M$ and $K$-Lipschitz on $[0, T]$,
$$\|T_j\| \le \frac{K h^{q + 1} + M (t_j^q + h^q - t_{j+1}^q)}{\Gamma(q + 1)}$$
whenever $t_{j+1} \le T$. -/
theorem norm_fractionalEulerTruncationError_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q h T M K : ℝ} {f : ℝ → E → E} {y : ℝ → E} {j : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hh : 0 < h) (hT : eulerGrid 0 h (j + 1) ≤ T)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      y t = y 0 + riemannLiouvilleIntegral q 0 (fun s ↦ f s (y s)) t)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, ‖f s (y s)‖ ≤ M)
    (hK : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ‖f s (y s) - f u (y u)‖ ≤ K * |s - u|) :
    ‖fractionalEulerTruncationError q h f y j‖ ≤
      (K * h ^ (q + 1) +
        M * (eulerGrid 0 h j ^ q + h ^ q - eulerGrid 0 h (j + 1) ^ q)) / Real.Gamma (q + 1) := by
  let g : ℝ → E := fun s ↦ f s (y s)
  let t₁ : ℝ := eulerGrid 0 h j
  let t₂ : ℝ := eulerGrid 0 h (j + 1)
  have ht₁_nn : 0 ≤ t₁ := eulerGrid_nonneg le_rfl hh.le j
  have ht₂_eq : t₂ = t₁ + h := eulerGrid_succ 0 h j
  have ht₁_lt : t₁ < t₂ := eulerGrid_lt_succ hh j
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁_nn, ht₁_lt.le.trans hT⟩
  have ht₂_mem : t₂ ∈ Icc (0 : ℝ) T := ⟨ht₁_nn.trans ht₁_lt.le, hT⟩
  have hK_nn : 0 ≤ K := by
    have h1 := (norm_nonneg (g t₂ - g t₁)).trans (hK t₂ ht₂_mem t₁ ht₁_mem)
    rw [ht₂_eq, add_sub_cancel_left, abs_of_pos hh] at h1
    nlinarith
  have hg_cont : ContinuousOn g (Icc 0 T) := continuousOn_of_lipschitzOn hK_nn hK
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hdecomp := volterra_step_decomp hq0 hh.le hT hg_cont hy
  have hquad : (h ^ q / Real.Gamma (q + 1)) • g t₁ =
      riemannLiouvilleIntegral q t₁ (fun _ ↦ g t₁) t₂ := by
    rw [ht₂_eq, riemannLiouvilleIntegral_const_step hq0 hh.le t₁ (g t₁)]
  have hint_g : RiemannLiouvilleIntegrable q t₁ g t₂ :=
    ContinuousOn.riemannLiouvilleIntegrable hq0 (hg_cont.mono (Icc_subset_Icc ht₁_nn hT))
  have hint_c : RiemannLiouvilleIntegrable q t₁ (fun _ ↦ g t₁) t₂ :=
    ContinuousOn.riemannLiouvilleIntegrable hq0 continuousOn_const
  have herr_eq : fractionalEulerTruncationError q h f y j =
      riemannLiouvilleIntegral q t₁ (fun s ↦ g s - g t₁) t₂ +
        ∫ s in Ioo (0 : ℝ) t₁,
          (((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q) • g s := by
    rw [fractionalEulerTruncationError_def, fractionalEulerStep_def, ← sub_sub, hdecomp,
      add_sub_right_comm, hquad, ← riemannLiouvilleIntegral_sub hint_g hint_c]
    rfl
  have hterm1 : ‖riemannLiouvilleIntegral q t₁ (fun s ↦ g s - g t₁) t₂‖ ≤
      K * h ^ (q + 1) / Real.Gamma (q + 1) := by
    have hbound : ∀ s ∈ Ioo t₁ t₂, ‖g s - g t₁‖ ≤ K * h := by
      intro s hs
      calc ‖g s - g t₁‖ ≤ K * |s - t₁| :=
            hK s ⟨ht₁_nn.trans hs.1.le, hs.2.le.trans hT⟩ t₁ ht₁_mem
        _ ≤ K * h := by
            gcongr; rw [abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2, ht₂_eq]
    calc ‖riemannLiouvilleIntegral q t₁ (fun s ↦ g s - g t₁) t₂‖
        ≤ (K * h) * (t₂ - t₁) ^ q / Real.Gamma (q + 1) :=
          MeasureTheory.norm_riemannLiouvilleIntegral_le hq0 ht₁_lt.le hbound
      _ = K * h ^ (q + 1) / Real.Gamma (q + 1) := by
          rw [ht₂_eq, add_sub_cancel_left, Real.rpow_add hh, Real.rpow_one]; ring
  have hdom2 : IntegrableOn
      (fun s : ℝ ↦ M * (((t₁ - s) ^ (q - 1) - (t₂ - s) ^ (q - 1)) / Real.Gamma q)) (Ioo 0 t₁) := by
    have hmul : IntegrableOn
        (fun s : ℝ ↦ M * ((t₁ - s) ^ (q - 1) / Real.Gamma q - (t₂ - s) ^ (q - 1) / Real.Gamma q))
        (Ioo 0 t₁) :=
      ((integrableOn_rlKernel_Ioo hq0 le_rfl).sub
        (integrableOn_rlKernel_Ioo hq0 ht₁_lt.le)).const_mul M
    exact hmul.congr_fun (fun s _ ↦ by simp [sub_div]) measurableSet_Ioo
  have hterm2 :
      ‖∫ s in Ioo (0 : ℝ) t₁,
        (((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q) • g s‖ ≤
        M * (t₁ ^ q + h ^ q - t₂ ^ q) / Real.Gamma (q + 1) := by
    calc ‖∫ s in Ioo (0 : ℝ) t₁,
          (((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q) • g s‖
        ≤ ∫ s in Ioo (0 : ℝ) t₁,
            M * (((t₁ - s) ^ (q - 1) - (t₂ - s) ^ (q - 1)) / Real.Gamma q) := by
          refine norm_integral_le_of_norm_le hdom2 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
          have hrpow : (t₂ - s) ^ (q - 1) ≤ (t₁ - s) ^ (q - 1) :=
            Real.rpow_le_rpow_of_nonpos hs1 (by linarith) (by linarith)
          have hker_nonpos : ((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrpow) hG.le
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hker_nonpos, ← neg_div, neg_sub]
          calc ((t₁ - s) ^ (q - 1) - (t₂ - s) ^ (q - 1)) / Real.Gamma q * ‖g s‖
              ≤ ((t₁ - s) ^ (q - 1) - (t₂ - s) ^ (q - 1)) / Real.Gamma q * M :=
                mul_le_mul_of_nonneg_left
                  (hM s ⟨hs.1.le, hs.2.le.trans (ht₁_lt.le.trans hT)⟩)
                  (div_nonneg (sub_nonneg.mpr hrpow) hG.le)
            _ = M * (((t₁ - s) ^ (q - 1) - (t₂ - s) ^ (q - 1)) / Real.Gamma q) := by ring
      _ = M * (t₁ ^ q + h ^ q - t₂ ^ q) / Real.Gamma (q + 1) := by
          rw [integral_const_mul, ht₂_eq, integral_kernel_diff_Ioo hq0 hh.le t₁ ht₁_nn,
            ← mul_div_assoc]
  rw [herr_eq]
  calc ‖riemannLiouvilleIntegral q t₁ (fun s ↦ g s - g t₁) t₂ +
        ∫ s in Ioo (0 : ℝ) t₁,
          (((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q) • g s‖
      ≤ ‖riemannLiouvilleIntegral q t₁ (fun s ↦ g s - g t₁) t₂‖ +
          ‖∫ s in Ioo (0 : ℝ) t₁,
            (((t₂ - s) ^ (q - 1) - (t₁ - s) ^ (q - 1)) / Real.Gamma q) • g s‖ := norm_add_le _ _
    _ ≤ K * h ^ (q + 1) / Real.Gamma (q + 1) +
          M * (t₁ ^ q + h ^ q - t₂ ^ q) / Real.Gamma (q + 1) := add_le_add hterm1 hterm2
    _ = (K * h ^ (q + 1) + M * (t₁ ^ q + h ^ q - t₂ ^ q)) / Real.Gamma (q + 1) := by ring

/-- At order $q = 1$, the history-tail term $t_j^1 + h^1 - t_{j+1}^1$ vanishes identically and
$\Gamma(2) = 1$, yielding the classical quadratic local truncation error $\|T_j\| \le K h^2$. -/
theorem norm_fractionalEulerTruncationError_order_one_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h T M K : ℝ} {f : ℝ → E → E} {y : ℝ → E} {j : ℕ}
    (hh : 0 < h) (hT : eulerGrid 0 h (j + 1) ≤ T)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      y t = y 0 + riemannLiouvilleIntegral 1 0 (fun s ↦ f s (y s)) t)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, ‖f s (y s)‖ ≤ M)
    (hK : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ‖f s (y s) - f u (y u)‖ ≤ K * |s - u|) :
    ‖fractionalEulerTruncationError 1 h f y j‖ ≤ K * h ^ 2 := by
  have hbound := norm_fractionalEulerTruncationError_le zero_lt_one le_rfl hh hT hy hM hK
  have hgrid : eulerGrid 0 h j ^ (1 : ℝ) + h ^ (1 : ℝ) - eulerGrid 0 h (j + 1) ^ (1 : ℝ) = 0 := by
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, eulerGrid_succ]; ring
  rw [hgrid, mul_zero, add_zero, gamma_two, div_one] at hbound
  norm_num at hbound
  exact hbound

/-- Single-step discrete error propagation for the Fractional Euler method `(4.4)`:
under an $L$-Lipschitz condition in the state variable,
$e_{j+1} \le \left(1 + \frac{L h^q}{\Gamma(q + 1)}\right) e_j + \|T_j\|$. -/
theorem norm_fractionalEuler_error_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q h L : ℝ} {f : ℝ → E → E} {y : ℝ → E}
    (hq : 0 < q) (hh : 0 ≤ h) (hL : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (j : ℕ) :
    ‖y (eulerGrid 0 h (j + 1)) - fractionalEulerSeq q h f 0 (y 0) (j + 1)‖ ≤
      (1 + L * h ^ q / Real.Gamma (q + 1)) *
        ‖y (eulerGrid 0 h j) - fractionalEulerSeq q h f 0 (y 0) j‖ +
        ‖fractionalEulerTruncationError q h f y j‖ := by
  let t_j : ℝ := eulerGrid 0 h j
  let y_j : E := fractionalEulerSeq q h f 0 (y 0) j
  have hcoeff : 0 ≤ h ^ q / Real.Gamma (q + 1) :=
    div_nonneg (Real.rpow_nonneg hh q) (Real.Gamma_pos_of_pos (by linarith)).le
  have hsplit : y (eulerGrid 0 h (j + 1)) - fractionalEulerSeq q h f 0 (y 0) (j + 1) =
      (y t_j - y_j) + (h ^ q / Real.Gamma (q + 1)) • (f t_j (y t_j) - f t_j y_j) +
        fractionalEulerTruncationError q h f y j := by
    rw [fractionalEulerSeq_succ, fractionalEulerTruncationError_def,
      fractionalEulerStep_def, fractionalEulerStep_def, smul_sub]; abel
  rw [hsplit]
  calc ‖(y t_j - y_j) + (h ^ q / Real.Gamma (q + 1)) • (f t_j (y t_j) - f t_j y_j) +
        fractionalEulerTruncationError q h f y j‖
      ≤ ‖(y t_j - y_j) + (h ^ q / Real.Gamma (q + 1)) • (f t_j (y t_j) - f t_j y_j)‖ +
          ‖fractionalEulerTruncationError q h f y j‖ := norm_add_le _ _
    _ ≤ ‖y t_j - y_j‖ + ‖(h ^ q / Real.Gamma (q + 1)) • (f t_j (y t_j) - f t_j y_j)‖ +
          ‖fractionalEulerTruncationError q h f y j‖ := by gcongr; exact norm_add_le _ _
    _ = ‖y t_j - y_j‖ + (h ^ q / Real.Gamma (q + 1)) * ‖f t_j (y t_j) - f t_j y_j‖ +
          ‖fractionalEulerTruncationError q h f y j‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    _ ≤ ‖y t_j - y_j‖ + (h ^ q / Real.Gamma (q + 1)) * (L * ‖y t_j - y_j‖) +
          ‖fractionalEulerTruncationError q h f y j‖ := by gcongr; exact hL t_j (y t_j) y_j
    _ = (1 + L * h ^ q / Real.Gamma (q + 1)) * ‖y t_j - y_j‖ +
          ‖fractionalEulerTruncationError q h f y j‖ := by ring

/-- Discrete Gronwall geometric error bound: if $\|T_j\| \le \tau_{\max}$ for all $j < N$, then
for all $j \le N$,
$$\|y(t_j) - \tilde{y}_j\| \le \tau_{\max} \frac{(1 + L h^q / \Gamma(q + 1))^j - 1}
{L h^q / \Gamma(q + 1)}.$$ -/
theorem norm_fractionalEuler_error_bound_of_uniform_trunc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q h L τ_max : ℝ} {f : ℝ → E → E} {y : ℝ → E} {N : ℕ}
    (hq : 0 < q) (hh : 0 < h) (hL_pos : 0 < L)
    (hL : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (htrunc : ∀ j < N, ‖fractionalEulerTruncationError q h f y j‖ ≤ τ_max) :
    ∀ j ≤ N, ‖y (eulerGrid 0 h j) - fractionalEulerSeq q h f 0 (y 0) j‖ ≤
      τ_max * ((1 + L * h ^ q / Real.Gamma (q + 1)) ^ j - 1) /
        (L * h ^ q / Real.Gamma (q + 1)) := by
  let α : ℝ := L * h ^ q / Real.Gamma (q + 1)
  have hα : 0 < α :=
    div_pos (mul_pos hL_pos (Real.rpow_pos_of_pos hh q)) (Real.Gamma_pos_of_pos (by linarith))
  have hr : 0 ≤ 1 + α := by linarith
  intro j hj
  induction j with
  | zero => simp
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hj
      calc ‖y (eulerGrid 0 h (k + 1)) - fractionalEulerSeq q h f 0 (y 0) (k + 1)‖
          ≤ (1 + α) * ‖y (eulerGrid 0 h k) - fractionalEulerSeq q h f 0 (y 0) k‖ +
              ‖fractionalEulerTruncationError q h f y k‖ :=
            norm_fractionalEuler_error_step (y := y) hq hh.le hL k
        _ ≤ (1 + α) * (τ_max * ((1 + α) ^ k - 1) / α) + τ_max := by
            have := ih hkN.le
            have := htrunc k hkN
            gcongr
        _ = τ_max * ((1 + α) ^ (k + 1) - 1) / α := by
            rw [pow_succ']; field_simp [hα.ne']; ring

/-- Explicit $O(h)$ global error bound at order $q = 1$: on $[0, T]$ with
$(j : \mathbb{R}) h \le T$, $\|y(t_j) - \tilde{y}_j\| \le \frac{K}{L} (e^{L T} - 1) h$. -/
theorem norm_fractionalEuler_order_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h T M K L : ℝ} {f : ℝ → E → E} {y : ℝ → E} {j : ℕ}
    (hh : 0 < h) (hL_pos : 0 < L) (hK_nn : 0 ≤ K) (hjT : eulerGrid 0 h j ≤ T)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      y t = y 0 + riemannLiouvilleIntegral 1 0 (fun s ↦ f s (y s)) t)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, ‖f s (y s)‖ ≤ M)
    (hK : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ‖f s (y s) - f u (y u)‖ ≤ K * |s - u|)
    (hL : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖) :
    ‖y (eulerGrid 0 h j) - fractionalEulerSeq 1 h f 0 (y 0) j‖ ≤
      K / L * (Real.exp (L * T) - 1) * h := by
  have htrunc : ∀ k < j, ‖fractionalEulerTruncationError 1 h f y k‖ ≤ K * h ^ 2 := fun k hk ↦
    norm_fractionalEulerTruncationError_order_one_le hh
      ((eulerGrid_mono hh.le hk).trans hjT) hy hM hK
  have hgronwall :=
    norm_fractionalEuler_error_bound_of_uniform_trunc zero_lt_one hh hL_pos hL htrunc j le_rfl
  rw [Real.rpow_one, gamma_two, div_one] at hgronwall
  have hexp : (1 + L * h) ^ j ≤ Real.exp (L * T) := by
    calc (1 + L * h) ^ j ≤ Real.exp (L * h) ^ j :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L * h)]) j
      _ = Real.exp ((j : ℝ) * (L * h)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (L * T) := by
          apply Real.exp_le_exp.mpr
          have : (j : ℝ) * h ≤ T := by simpa [eulerGrid] using hjT
          nlinarith
  have hquot : K * h ^ 2 * ((1 + L * h) ^ j - 1) / (L * h) =
      K / L * ((1 + L * h) ^ j - 1) * h := by
    field_simp [hL_pos.ne', hh.ne']
  rw [hquot] at hgronwall
  refine hgronwall.trans ?_
  have : (1 + L * h) ^ j - 1 ≤ Real.exp (L * T) - 1 := by linarith
  gcongr

/-- Order-$1$ convergence of the Fractional Euler scheme: as step sizes $h_k \to 0^+$ with grid
points $t_{j_k} = j_k h_k \le T$, the numerical approximations converge to the exact Volterra
trajectory $y(t_{j_k})$. -/
theorem tendsto_fractionalEuler_order_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T M K L : ℝ} {f : ℝ → E → E} {y : ℝ → E}
    (hL_pos : 0 < L) (hK_nn : 0 ≤ K)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      y t = y 0 + riemannLiouvilleIntegral 1 0 (fun s ↦ f s (y s)) t)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, ‖f s (y s)‖ ≤ M)
    (hK : ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ‖f s (y s) - f u (y u)‖ ≤ K * |s - u|)
    (hL : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    {h : ℕ → ℝ} {j : ℕ → ℕ}
    (hh_pos : ∀ k, 0 < h k) (hh_lim : Tendsto h atTop (𝓝 0))
    (hjT : ∀ k, eulerGrid 0 (h k) (j k) ≤ T) :
    Tendsto
      (fun k ↦ ‖y (eulerGrid 0 (h k) (j k)) - fractionalEulerSeq 1 (h k) f 0 (y 0) (j k)‖)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_fractionalEuler_order_one_le (hh_pos k) hL_pos hK_nn (hjT k) hy hM hK hL)
    (by simpa using hh_lim.const_mul (K / L * (Real.exp (L * T) - 1)))

/-! ### Example 4.1 Numerical Setup and First-Step Evaluation -/

/-- Fractional Euler sequence for Example 4.1 with feedback gains $c_1 = -1.75$, $c_2 = -2$,
step size $h = 0.01$, equilibrium $e_3^{1.75} = (0, 0, 1.75)^T$, and perturbation
$\varepsilon = 0.01$. -/
@[expose] noncomputable def example41Seq (q : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3) :=
  controlledLagrangeEulerSeq (-1.75) (-2) q 0.01 (perturbedEquilibrium (eqPt3 1.75) 0.01)

/-- Definitional unfolding of `example41Seq`. -/
lemma example41Seq_def (q : ℝ) :
    example41Seq q =
      controlledLagrangeEulerSeq (-1.75) (-2) q 0.01 (perturbedEquilibrium (eqPt3 1.75) 0.01) :=
  rfl

/-- Perturbed initial state $x(0) = e_3^{1.75} + (0.01, 0.01, 0.01)^T = (0.01, 0.01, 1.76)^T$ in
Example 4.1. -/
theorem example41Seq_zero (q : ℝ) :
    example41Seq q 0 = vec3 0.01 0.01 1.76 := by
  apply euclidean3_ext
  · change (0 : ℝ) + 0.01 = 0.01; norm_num
  · change (0 : ℝ) + 0.01 = 0.01; norm_num
  · change (1.75 : ℝ) + 0.01 = 1.76; norm_num

/-- First Fractional Euler step $x(1)$ in Example 4.1 for general fractional order $q$. -/
theorem example41Seq_one (q : ℝ) :
    example41Seq q 1 =
      vec3
        (0.01 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) * 0.0001)
        (0.01 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) * (-0.0024))
        (1.76 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) * (-3.5199)) := by
  have h0 := example41Seq_zero q
  apply euclidean3_ext
  · rw [example41Seq_def, controlledLagrangeEulerSeq_zero_coord]
    change example41Seq q 0 0 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) *
      (example41Seq q 0 1 * example41Seq q 0 2 + (-1.75) * example41Seq q 0 0) = _
    rw [h0]; simp only [vec3_zero, vec3_one, vec3_two]; norm_num
  · rw [example41Seq_def, controlledLagrangeEulerSeq_one_coord]
    change example41Seq q 0 1 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) *
      (example41Seq q 0 0 * example41Seq q 0 2 + (-2) * example41Seq q 0 1) = _
    rw [h0]; simp only [vec3_zero, vec3_one, vec3_two]; norm_num
  · rw [example41Seq_def, controlledLagrangeEulerSeq_two_coord]
    change example41Seq q 0 2 + ((0.01 : ℝ) ^ q / Real.Gamma (q + 1)) *
      (example41Seq q 0 0 * example41Seq q 0 1 + (-2) * example41Seq q 0 2) = _
    rw [h0]; simp only [vec3_zero, vec3_one, vec3_two]; norm_num

/-- Exact value of the first iterate $x(1) = (0.010001, 0.009976, 1.724801)^T$ in Example 4.1 at
order $q = 1$ ($\Gamma(2) = 1$). -/
theorem example41Seq_one_at_one :
    example41Seq 1 1 = vec3 0.010001 0.009976 1.724801 := by
  rw [example41Seq_one 1, Real.rpow_one, gamma_two, div_one]
  apply euclidean3_ext <;> simp only [vec3_zero, vec3_one, vec3_two] <;> norm_num

/-! ### Formal Refutation of Section 4 Convergence for $q \in (0, 1)$ -/

private lemma tendsto_natCast_rpow_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

private lemma natCast_mul_div_rpow {q T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hN : 1 ≤ N) :
    (N : ℝ) * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1)) =
      (N : ℝ) ^ (1 - q) * (T ^ q / Real.Gamma (q + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.div_rpow hT hNpos.le]
  calc (N : ℝ) * (T ^ q / (N : ℝ) ^ q / Real.Gamma (q + 1))
      = ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ q) * (T ^ q / Real.Gamma (q + 1)) := by
          rw [Real.rpow_one]; ring
    _ = (N : ℝ) ^ (1 - q) * (T ^ q / Real.Gamma (q + 1)) := by
          rw [← Real.rpow_sub hNpos]

private lemma norm_eqPt3 (r : ℝ) : ‖eqPt3 r‖ = |r| := by
  have hsq : ‖eqPt3 r‖ ^ 2 = |r| ^ 2 := by
    rw [norm_sq_euclidean3, eqPt3_zero, eqPt3_one, eqPt3_two, sq_abs]; ring
  nlinarith [norm_nonneg (eqPt3 r), abs_nonneg r]

private lemma contDiff_controlledLagrangeField (c₁ c₂ : ℝ) :
    ContDiff ℝ 1 (controlledLagrangeField c₁ c₂) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hpi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ![y 1 * y 2 + c₁ * y 0, y 0 * y 2 + c₂ * y 1, y 0 * y 1 + c₂ * y 2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (p1.contDiff.mul p2.contDiff).add (contDiff_const.mul p0.contDiff)
    · exact (p0.contDiff.mul p2.contDiff).add (contDiff_const.mul p1.contDiff)
    · exact (p0.contDiff.mul p1.contDiff).add (contDiff_const.mul p2.contDiff)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

/-- Closed-form formula for the Fractional Euler sequence `(4.4)` applied to the constant
right-hand side $f(t, y) = 1$ with $t_0 = 0$, $y_0 = 0$:
$$\tilde{y}_n = n \frac{h^q}{\Gamma(q + 1)}.$$ -/
theorem fractionalEulerSeq_const_one (q h : ℝ) (n : ℕ) :
    fractionalEulerSeq q h (fun _ _ ↦ (1 : ℝ)) 0 0 n =
      (n : ℝ) * (h ^ q / Real.Gamma (q + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [fractionalEulerSeq_succ, ih, fractionalEulerStep_def, smul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Refutation of Fractional Euler convergence for $q \in (0, 1)$ on the constant-RHS Caputo IVP
$D_0^q y(t) = 1$, $y(0) = 0$ on $[0, T]$: the exact solution is
$y(t) = \max(0, t)^q / \Gamma(q + 1)$, whereas with step size $h = T / N$ the $N$-th Fractional
Euler iterate equals $\frac{T^q}{\Gamma(q + 1)} N^{1 - q} \to +\infty$ as $N \to \infty$ and
therefore fails to converge to $y(T)$. -/
theorem refute_fractionalEuler_convergent_const_rhs {q T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hT : 0 < T) :
    ∃ y : ℝ → ℝ,
      y 0 = 0 ∧
      (∀ t > 0, caputoDeriv q 0 y t = 1) ∧
      Tendsto (fun N : ℕ ↦ fractionalEulerSeq q (T / (N : ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 0 N)
        atTop atTop ∧
      ¬ Tendsto (fun N : ℕ ↦ fractionalEulerSeq q (T / (N : ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 0 N)
        atTop (𝓝 (y T)) := by
  let y : ℝ → ℝ := fun t ↦ max 0 t ^ q / Real.Gamma (q + 1)
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hy0 : y 0 = 0 := by simp [y, Real.zero_rpow hq0.ne']
  have hy_caputo : ∀ t > 0, caputoDeriv q 0 y t = 1 := by
    intro t ht
    have hderiv : EqOn (deriv y)
        (((Real.Gamma (q + 1))⁻¹) • deriv (fun u : ℝ ↦ (u - 0) ^ q)) (Ioo 0 t) := by
      intro s hs
      have hev : y =ᶠ[𝓝 s] fun u : ℝ ↦ (Real.Gamma (q + 1))⁻¹ * (u - 0) ^ q := by
        filter_upwards [Ioi_mem_nhds hs.1] with u hu
        dsimp only [y]
        rw [max_eq_right (le_of_lt hu), sub_zero, div_eq_inv_mul]
      have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ (u - 0) ^ q) s :=
        (differentiableAt_id.sub_const (0 : ℝ)).rpow_const (Or.inl (sub_ne_zero.mpr hs.1.ne'))
      rw [hev.deriv_eq, deriv_const_mul _ hdiff, Pi.smul_apply, smul_eq_mul]
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv, riemannLiouvilleIntegral_const_smul,
      ← caputoDeriv_def, MeasureTheory.caputoDeriv_sub_rpow hq1 hq0 ht, sub_self, Real.rpow_zero,
      mul_one, show q + 1 - q = 1 by ring, Real.Gamma_one, div_one, smul_eq_mul,
      inv_mul_cancel₀ hG.ne']
  have hC : 0 < T ^ q / Real.Gamma (q + 1) := div_pos (Real.rpow_pos_of_pos hT q) hG
  have hlim_aux :
      Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - q) * (T ^ q / Real.Gamma (q + 1))) atTop atTop :=
    (tendsto_natCast_rpow_atTop (sub_pos.mpr hq1)).atTop_mul_const hC
  have htends_top :
      Tendsto (fun N : ℕ ↦ fractionalEulerSeq q (T / (N : ℝ)) (fun _ _ ↦ (1 : ℝ)) 0 0 N)
        atTop atTop := by
    refine hlim_aux.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [fractionalEulerSeq_const_one, natCast_mul_div_rpow hT.le hN]
  exact ⟨y, hy0, hy_caputo, htends_top, not_tendsto_nhds_of_tendsto_atTop htends_top (y T)⟩

/-- Exact closed-form Fractional Euler trajectory `(4.8)` along the invariant $x^3$-axis
$e_3^m = (0, 0, m)^T$:
$$x(n) = \left(0, 0, \left(1 + c_2 \frac{h^q}{\Gamma(q + 1)}\right)^n m\right)^T.$$ -/
theorem controlledLagrangeEulerSeq_eqPt3_exact (c₁ c₂ q h m : ℝ) (n : ℕ) :
    controlledLagrangeEulerSeq c₁ c₂ q h (eqPt3 m) n =
      eqPt3 ((1 + c₂ * (h ^ q / Real.Gamma (q + 1))) ^ n * m) := by
  induction n with
  | zero => simp
  | succ k ih =>
      apply euclidean3_ext
      · rw [controlledLagrangeEulerSeq_zero_coord, ih]
        simp only [eqPt3_zero, eqPt3_one, eqPt3_two]; ring
      · rw [controlledLagrangeEulerSeq_one_coord, ih]
        simp only [eqPt3_zero, eqPt3_one, eqPt3_two]; ring
      · rw [controlledLagrangeEulerSeq_two_coord, ih]
        simp only [eqPt3_zero, eqPt3_one, eqPt3_two, pow_succ']; ring

/-- Exact global Caputo solution of the feedback-controlled fractional-order Lagrange system
`(3.3)` on $[0, \infty)$ starting on the invariant $x^3$-axis $x(0) = e_3^m = (0, 0, m)^T$:
$$x(t) = e_3^{m E_q(c_2 t^q)} = \bigl(0, 0, m E_q(c_2 t^q)\bigr)^T.$$ -/
theorem controlledLagrange_axis3_isCaputoSol {c₁ c₂ q m : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m)
      (fun t ↦ eqPt3 (m * Real.causalMittagLeffler q c₂ 0 t)) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ eqPt3 (m * Real.causalMittagLeffler q c₂ 0 t)
  have hx_smul : x = fun t ↦ Real.causalMittagLeffler q c₂ 0 t • eqPt3 m := by
    ext t i
    fin_cases i <;> simp [x, mul_comm]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    c₂ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hLv : L (eqPt3 m) = c₂ • eqPt3 m := by simp [L]
  have hlin : ODE.IsCaputoLinearSol q 0 L x := by
    rw [hx_smul]
    exact ODE.isCaputoLinearSol_causalMittagLeffler_smul hq0 hq1 hLv
  have hx0 : x 0 = eqPt3 m := by
    simp [x, Real.causalMittagLeffler_same hq0]
  have hfield : ∀ s : ℝ, L (x s) = controlledLagrangeField c₁ c₂ (x s) := by
    intro s
    apply euclidean3_ext <;> simp [L, x]
  have hvol : ODE.IsVolterraCaputoSolutionOn q 0 (Ici 0) univ
      (controlledLagrangeField c₁ c₂) (eqPt3 m) x := by
    refine ⟨hlin.1, hx0, mapsTo_univ _ _, fun t _ hat ↦ ?_⟩
    have heq := hlin.eq_add_riemannLiouvilleIntegral hq0 hq1 hat
    rw [hx0] at heq
    rw [heq]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s _ ↦ hfield s
  have hlip : LocallyLipschitzOn univ (controlledLagrangeField c₁ c₂) :=
    (contDiff_controlledLagrangeField c₁ c₂).contDiffOn.locallyLipschitzOn convex_univ
  exact (ODE.isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hq0 hq1 hlip).mpr hvol

/-- Formal refutation of Section 4 convergence
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 427–428) for all $q \in (0, 1)$
when $c_2 < 0$: along the invariant $x^3$-axis from $x(0) = e_3^m$ ($m \ne 0$), the exact Caputo
trajectory $x(t) = e_3^{m E_q(c_2 t^q)}$ satisfies $x(T) \ne e_0$ at every $T > 0$, whereas the
Fractional Euler iterates `(4.8)` with step $h = T / N$ decay super-algebraically like
$\exp(-K N^{1 - q}) \to 0$ and converge to $e_0 \ne x(T)$ as $N \to \infty$. -/
theorem refute_controlledLagrangeEuler_convergent_of_neg {c₁ c₂ q m T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc₂ : c₂ < 0) (hm : m ≠ 0) (hT : 0 < T) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m) x ∧
      x T ≠ eqPt0 ∧
      Tendsto (fun N : ℕ ↦ controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N)
        atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun N : ℕ ↦ controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N)
        atTop (𝓝 (x T)) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ eqPt3 (m * Real.causalMittagLeffler q c₂ 0 t)
  have hsol := controlledLagrange_axis3_isCaputoSol (c₁ := c₁) (c₂ := c₂) (m := m) hq0 hq1
  have hml_pos : 0 < Real.causalMittagLeffler q c₂ 0 T := by
    rw [Real.causalMittagLeffler_of_ge hT.le, sub_zero, Real.mittagLefflerOne_def,
      show c₂ * T ^ q = -((-c₂) * T ^ q) by ring]
    exact Real.mittagLeffler_neg_pos hq0 hq1.le hq1.le
      (mul_nonneg (neg_nonneg.mpr hc₂.le) (Real.rpow_nonneg hT.le q))
  have hxT_ne : x T ≠ eqPt0 := by
    intro h
    have h2 : m * Real.causalMittagLeffler q c₂ 0 T = 0 := by
      simpa [x] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    rcases mul_eq_zero.mp h2 with rfl | h0
    · exact hm rfl
    · exact hml_pos.ne' h0
  let K : ℝ := (-c₂) * T ^ q / Real.Gamma (q + 1)
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 < K := div_pos (mul_pos (neg_pos.mpr hc₂) (Real.rpow_pos_of_pos hT q)) hG
  have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-K * (N : ℝ) ^ (1 - q))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - q) * K) atTop atTop :=
      (tendsto_natCast_rpow_atTop (sub_pos.mpr hq1)).atTop_mul_const hK
    have h2 : Tendsto (fun N : ℕ ↦ -((N : ℝ) ^ (1 - q) * K)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    simpa [mul_comm, neg_mul] using h2
  have hpow_lim :
      Tendsto (fun N : ℕ ↦ (1 + c₂ * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1))) ^ N)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim
    have hev_K : ∀ᶠ N : ℕ in atTop, K ≤ (N : ℝ) ^ q :=
      (tendsto_natCast_rpow_atTop hq0).eventually_ge_atTop K
    filter_upwards [eventually_ge_atTop 1, hev_K] with N hN hKN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNq_pos : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hNpos q
    let a : ℝ := (-c₂) * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1))
    have ha_eq : a = K / (N : ℝ) ^ q := by
      dsimp only [a, K]
      rw [Real.div_rpow hT.le hNpos.le]; ring
    have ha_le_one : a ≤ 1 := by
      rw [ha_eq, div_le_one hNq_pos]; exact hKN
    have hNa : (N : ℝ) * a = K * (N : ℝ) ^ (1 - q) := by
      dsimp only [a, K]
      calc (N : ℝ) * ((-c₂) * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1)))
          = (-c₂) * ((N : ℝ) * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1))) := by ring
        _ = (-c₂) * ((N : ℝ) ^ (1 - q) * (T ^ q / Real.Gamma (q + 1))) := by
            rw [natCast_mul_div_rpow hT.le hN]
        _ = ((-c₂) * T ^ q / Real.Gamma (q + 1)) * (N : ℝ) ^ (1 - q) := by ring
    have hbase : 1 + c₂ * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1)) = 1 - a := by
      dsimp only [a]; ring
    rw [Real.norm_eq_abs, hbase, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha_le_one) N)]
    calc (1 - a) ^ N ≤ Real.exp (-a) ^ N :=
          pow_le_pow_left₀ (sub_nonneg.mpr ha_le_one)
            (by linarith [Real.add_one_le_exp (-a)]) N
      _ = Real.exp (-((N : ℝ) * a)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-K * (N : ℝ) ^ (1 - q)) := by
          rw [hNa]; congr 1; ring
  have hseq_lim :
      Tendsto (fun N : ℕ ↦ controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N)
        atTop (𝓝 eqPt0) := by
    have hcont : Continuous (fun r : ℝ ↦ eqPt3 (r * m)) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    have hlim := (hcont.tendsto 0).comp hpow_lim
    simpa [Function.comp_def, controlledLagrangeEulerSeq_eqPt3_exact] using hlim
  exact ⟨x, hsol, hxT_ne, hseq_lim,
    fun hconv ↦ hxT_ne (tendsto_nhds_unique hconv hseq_lim)⟩

/-- Formal refutation of Section 4 convergence for all $q \in (0, 1)$ when $c_2 > 0$: along the
invariant $x^3$-axis from $x(0) = e_3^m$ ($m \ne 0$), the exact Caputo trajectory
$x(t) = e_3^{m E_q(c_2 t^q)}$ is defined globally on $[0, \infty)$, whereas the norms of the
Fractional Euler iterates `(4.8)` with step $h = T / N$ blow up to $+\infty$ like
$(1 + K N^{1 - q}) |m| \to +\infty$ as $N \to \infty$ and therefore fail to converge to $x(T)$. -/
theorem refute_controlledLagrangeEuler_convergent_of_pos {c₁ c₂ q m T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc₂ : 0 < c₂) (hm : m ≠ 0) (hT : 0 < T) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m) x ∧
      Tendsto (fun N : ℕ ↦ ‖controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N‖)
        atTop atTop ∧
      ¬ Tendsto (fun N : ℕ ↦ controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N)
        atTop (𝓝 (x T)) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ eqPt3 (m * Real.causalMittagLeffler q c₂ 0 t)
  have hsol := controlledLagrange_axis3_isCaputoSol (c₁ := c₁) (c₂ := c₂) (m := m) hq0 hq1
  let K : ℝ := c₂ * T ^ q / Real.Gamma (q + 1)
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 < K := div_pos (mul_pos hc₂ (Real.rpow_pos_of_pos hT q)) hG
  have hm_abs : 0 < |m| := abs_pos.mpr hm
  have hlow_lim :
      Tendsto (fun N : ℕ ↦ (1 + K * (N : ℝ) ^ (1 - q)) * |m|) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - q) * K) atTop atTop :=
      (tendsto_natCast_rpow_atTop (sub_pos.mpr hq1)).atTop_mul_const hK
    have h2 : Tendsto (fun N : ℕ ↦ 1 + K * (N : ℝ) ^ (1 - q)) atTop atTop := by
      simpa [mul_comm] using Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) h1
    exact h2.atTop_mul_const hm_abs
  have hnorm_lim :
      Tendsto (fun N : ℕ ↦ ‖controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N‖)
        atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hlow_lim
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [controlledLagrangeEulerSeq_eqPt3_exact, norm_eqPt3, abs_mul]
    let a : ℝ := c₂ * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1))
    have ha_nn : 0 ≤ a := by
      dsimp only [a]
      exact mul_nonneg hc₂.le
        (div_nonneg (Real.rpow_nonneg (div_nonneg hT.le (Nat.cast_nonneg N)) q) hG.le)
    have hNa : (N : ℝ) * a = K * (N : ℝ) ^ (1 - q) := by
      dsimp only [a, K]
      calc (N : ℝ) * (c₂ * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1)))
          = c₂ * ((N : ℝ) * ((T / (N : ℝ)) ^ q / Real.Gamma (q + 1))) := by ring
        _ = c₂ * ((N : ℝ) ^ (1 - q) * (T ^ q / Real.Gamma (q + 1))) := by
            rw [natCast_mul_div_rpow hT.le hN]
        _ = (c₂ * T ^ q / Real.Gamma (q + 1)) * (N : ℝ) ^ (1 - q) := by ring
    have hbern : 1 + K * (N : ℝ) ^ (1 - q) ≤ |(1 + a) ^ N| := by
      rw [abs_of_nonneg (pow_nonneg (by linarith) N), ← hNa]
      exact one_add_mul_le_pow (by linarith) N
    exact mul_le_mul_of_nonneg_right hbern hm_abs.le
  refine ⟨x, hsol, hnorm_lim, fun hconv ↦ ?_⟩
  have hnorm_nhds :
      Tendsto (fun N : ℕ ↦ ‖controlledLagrangeEulerSeq c₁ c₂ q (T / (N : ℝ)) (eqPt3 m) N‖)
        atTop (𝓝 ‖x T‖) :=
    (continuous_norm.tendsto (x T)).comp hconv
  exact not_tendsto_nhds_of_tendsto_atTop hnorm_lim ‖x T‖ hnorm_nhds

/-- Unconditional non-vacuity witness for the hypotheses of
`refute_controlledLagrangeEuler_convergent_of_neg` at the Example 4.1 parameters
$c_1 = -1.75$, $c_2 = -2$, $q = 0.65$, $m = 1.75$, $T = 5$. -/
theorem refute_controlledLagrangeEuler_hypotheses_nonvacuous :
    ∃ (c₁ c₂ q m T : ℝ),
      c₁ = -1.75 ∧ c₂ = -2 ∧ q = 0.65 ∧ m = 1.75 ∧ T = 5 ∧
      0 < q ∧ q < 1 ∧ c₂ < 0 ∧ m ≠ 0 ∧ 0 < T :=
  ⟨-1.75, -2, 0.65, 1.75, 5, rfl, rfl, rfl, rfl, rfl, by norm_num⟩

/-- Unconditional non-vacuity witness for the hypotheses of
`refute_controlledLagrangeEuler_convergent_of_pos` at parameters
$c_1 = 1$, $c_2 = 2$, $q = 0.65$, $m = 1$, $T = 5$. -/
theorem refute_controlledLagrangeEuler_pos_hypotheses_nonvacuous :
    ∃ (c₁ c₂ q m T : ℝ),
      c₁ = 1 ∧ c₂ = 2 ∧ q = 0.65 ∧ m = 1 ∧ T = 5 ∧
      0 < q ∧ q < 1 ∧ 0 < c₂ ∧ m ≠ 0 ∧ 0 < T :=
  ⟨1, 2, 0.65, 1, 5, rfl, rfl, rfl, rfl, rfl, by norm_num⟩

end Papers.arxiv_2211_11459
