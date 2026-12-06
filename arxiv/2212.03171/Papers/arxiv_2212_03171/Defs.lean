module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Core Definitions for Exponential Taylor Series (`arXiv:2212.03171v5`)

This module defines the one-dimensional and multi-dimensional $\lambda$-exponential differential
operators, exponential Taylor series, partial sums, integral remainders, symmetric modulus
suprema, coordinate boxes, and ratio-test convergence radii from `arXiv:2212.03171v5`.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Definition 1 (lines 42–48): `iterExpDeriv`.
  - Theorem 1 & Definition 2 (lines 51–62, 99–102): `expTaylorTerm`, `expTaylorFormalSeries`,
    `expTaylorPoly`, `expTaylorSeriesSum`, `expTaylorRemainder`, `expModulusSup`.
  - Theorem 2 (lines 104–112): `expTaylorRatioRadius`.
  - Definition 3 & Theorem 3 (lines 201–222): `coordExpDeriv`, `multiExpDeriv`,
    `expSubOneMonomial`, `coordBox`, `multiDegLtFinset`, `multiDegEqFinset`,
    `expTaylorMultiTerm`, `expTaylorMultiPoly`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. One-dimensional exponential differential operators and Taylor series -/

/-- The recursively defined one-dimensional exponential differential operator $D^{\lambda,(j)}$
acting on functions $a : \mathbb{R} \to \mathbb{C}$, given by $D^{\lambda,(0)} a = a$ and
$D^{\lambda,(j+1)} a(x) = \frac{1}{\lambda} a_j'(x) - j \, a_j(x)$ where $a_j = D^{\lambda,(j)} a$.
-/
@[expose, nolint defsWithUnderscore] def iterExpDeriv (lam : ℂ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, a => a
  | j + 1, a =>
    fun x ↦ (1 / lam) * deriv (iterExpDeriv lam j a) x - (j : ℂ) * iterExpDeriv lam j a x

/-- Pattern-matching characterization of `iterExpDeriv`. -/
theorem iterExpDeriv_def (lam : ℂ) (j : ℕ) (a : ℝ → ℂ) :
    iterExpDeriv lam j a =
      match j with
      | 0 => a
      | j + 1 =>
        fun x ↦
          (1 / lam) * deriv (iterExpDeriv lam j a) x - (j : ℂ) * iterExpDeriv lam j a x := by
  cases j <;> rfl

@[simp, grind =]
theorem iterExpDeriv_zero (lam : ℂ) (a : ℝ → ℂ) : iterExpDeriv lam 0 a = a := rfl

theorem iterExpDeriv_zero_apply (lam : ℂ) (a : ℝ → ℂ) (x : ℝ) :
    iterExpDeriv lam 0 a x = a x := rfl

theorem iterExpDeriv_succ (lam : ℂ) (j : ℕ) (a : ℝ → ℂ) :
    iterExpDeriv lam (j + 1) a =
      fun x ↦ (1 / lam) * deriv (iterExpDeriv lam j a) x - (j : ℂ) * iterExpDeriv lam j a x := rfl

@[simp, grind =]
theorem iterExpDeriv_succ_apply (lam : ℂ) (j : ℕ) (a : ℝ → ℂ) (x : ℝ) :
    iterExpDeriv lam (j + 1) a x =
      (1 / lam) * deriv (iterExpDeriv lam j a) x - (j : ℂ) * iterExpDeriv lam j a x := rfl

/-- The $j$-th summand $\frac{1}{j!} D^{\lambda,(j)} a(x_0)\, (e^{\lambda(x - x_0)} - 1)^j$ of the
one-dimensional $\lambda$-exponential Taylor expansion of $a$ centered at $x_0$. -/
@[expose, nolint defsWithUnderscore] def expTaylorTerm (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ)
    (j : ℕ) : ℂ :=
  (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a x₀ * (Complex.exp (lam * (x - x₀)) - 1) ^ j

/-- Defining formula for `expTaylorTerm`. -/
theorem expTaylorTerm_def (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) (j : ℕ) :
    expTaylorTerm lam a x₀ x j =
      (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a x₀ *
        (Complex.exp (lam * (x - x₀)) - 1) ^ j := rfl

@[simp, grind =]
theorem expTaylorTerm_zero (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) :
    expTaylorTerm lam a x₀ x 0 = a x₀ := by simp [expTaylorTerm_def]

/-- The formal power series $\sum_{j \ge 0} \frac{1}{j!} D^{\lambda,(j)} a(x_0)\, X^j \in
\mathbb{C}\llbracket X \rrbracket$ in the variable $X = e^{\lambda(x - x_0)} - 1$. -/
@[expose, nolint defsWithUnderscore] def expTaylorFormalSeries (lam : ℂ) (a : ℝ → ℂ)
    (x₀ : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a x₀

/-- Defining formula for `expTaylorFormalSeries`. -/
theorem expTaylorFormalSeries_def (lam : ℂ) (a : ℝ → ℂ) (x₀ : ℝ) :
    expTaylorFormalSeries lam a x₀ =
      PowerSeries.mk fun j ↦ (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a x₀ := rfl

@[simp, grind =]
theorem coeff_expTaylorFormalSeries (lam : ℂ) (a : ℝ → ℂ) (x₀ : ℝ) (j : ℕ) :
    PowerSeries.coeff j (expTaylorFormalSeries lam a x₀) =
      (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a x₀ :=
  PowerSeries.coeff_mk j _

/-- The order-$N$ partial sum $\sum_{j=0}^{N-1} \frac{1}{j!} D^{\lambda,(j)} a(x_0)\,
(e^{\lambda(x - x_0)} - 1)^j$ of the one-dimensional $\lambda$-exponential Taylor series. -/
@[expose, nolint defsWithUnderscore] def expTaylorPoly (lam : ℂ) (N : ℕ) (a : ℝ → ℂ)
    (x₀ x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, expTaylorTerm lam a x₀ x j

/-- Defining sum formula for `expTaylorPoly`. -/
theorem expTaylorPoly_def (lam : ℂ) (N : ℕ) (a : ℝ → ℂ) (x₀ x : ℝ) :
    expTaylorPoly lam N a x₀ x = ∑ j ∈ Finset.range N, expTaylorTerm lam a x₀ x j := rfl

@[simp, grind =]
theorem expTaylorPoly_zero (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) :
    expTaylorPoly lam 0 a x₀ x = 0 := by simp [expTaylorPoly_def]

/-- Recurrence splitting off the index-$N$ term of `expTaylorPoly`. -/
theorem expTaylorPoly_succ (lam : ℂ) (N : ℕ) (a : ℝ → ℂ) (x₀ x : ℝ) :
    expTaylorPoly lam (N + 1) a x₀ x =
      expTaylorPoly lam N a x₀ x + expTaylorTerm lam a x₀ x N :=
  Finset.sum_range_succ _ N

/-- The infinite sum $S_{a,\lambda,x_0}(x) = \sum_{j=0}^{\infty} \frac{1}{j!} D^{\lambda,(j)} a(x_0)
(e^{\lambda(x - x_0)} - 1)^j$ of the one-dimensional $\lambda$-exponential Taylor series. -/
@[expose, nolint defsWithUnderscore] def expTaylorSeriesSum (lam : ℂ) (a : ℝ → ℂ)
    (x₀ x : ℝ) : ℂ :=
  ∑' j : ℕ, expTaylorTerm lam a x₀ x j

/-- Defining `tsum` formula for `expTaylorSeriesSum`. -/
theorem expTaylorSeriesSum_def (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) :
    expTaylorSeriesSum lam a x₀ x = ∑' j : ℕ, expTaylorTerm lam a x₀ x j := rfl

/-- The explicit integral remainder
$R_N(x, x_0) = \frac{\lambda}{(N - 1)!} \int_0^1 D^{\lambda,(N)} a((1 - \theta) x_0 + \theta x)
(e^{\lambda(1 - \theta)(x - x_0)} - 1)^{N - 1} (x - x_0)\, d\theta$. -/
@[expose, nolint defsWithUnderscore] def expTaylorRemainder (lam : ℂ) (N : ℕ) (a : ℝ → ℂ)
    (x x₀ : ℝ) : ℂ :=
  (lam / ((N - 1).factorial : ℂ)) *
    ∫ θ in (0 : ℝ)..1,
      iterExpDeriv lam N a ((1 - θ) * x₀ + θ * x) *
        (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ (N - 1) * (x - x₀)

/-- Defining interval-integral formula for `expTaylorRemainder`. -/
theorem expTaylorRemainder_def (lam : ℂ) (N : ℕ) (a : ℝ → ℂ) (x x₀ : ℝ) :
    expTaylorRemainder lam N a x x₀ =
      (lam / ((N - 1).factorial : ℂ)) *
        ∫ θ in (0 : ℝ)..1,
          iterExpDeriv lam N a ((1 - θ) * x₀ + θ * x) *
            (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ (N - 1) * (x - x₀) := rfl

@[simp, grind =]
theorem expTaylorRemainder_self (lam : ℂ) (N : ℕ) (a : ℝ → ℂ) (x₀ : ℝ) :
    expTaylorRemainder lam N a x₀ x₀ = 0 := by simp [expTaylorRemainder_def]

/-- The symmetric exponential modulus supremum
$\epsilon(\lambda, r) := \sup_{-r \le z \le r} |e^{\lambda z} - 1|$. -/
@[expose, nolint defsWithUnderscore] def expModulusSup (lam : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) '' Set.Icc (-r) r)

/-- Defining supremum formula for `expModulusSup`. -/
theorem expModulusSup_def (lam : ℂ) (r : ℝ) :
    expModulusSup lam r =
      sSup ((fun z : ℝ ↦ ‖Complex.exp (lam * z) - 1‖) '' Set.Icc (-r) r) := rfl

@[simp, grind =]
theorem expModulusSup_zero (lam : ℂ) : expModulusSup lam 0 = 0 := by simp [expModulusSup_def]

/-- The ratio-test convergence radius in $[0, \infty]$ of the one-dimensional
$\lambda$-exponential Taylor series of $a$ centered at $x_0$, defined by
$\liminf_{j \to \infty}
\frac{(j + 1) \, \|D^{\lambda,(j)} a(x_0)\|}{\|D^{\lambda,(j+1)} a(x_0)\|}$. -/
@[expose, nolint defsWithUnderscore] def expTaylorRatioRadius (lam : ℂ) (a : ℝ → ℂ)
    (x₀ : ℝ) : ENNReal :=
  Filter.liminf
    (fun j : ℕ ↦
      (((j + 1 : ℕ) : ENNReal) * (‖iterExpDeriv lam j a x₀‖₊ : ENNReal)) /
        (‖iterExpDeriv lam (j + 1) a x₀‖₊ : ENNReal))
    atTop

/-- Defining `liminf` formula for `expTaylorRatioRadius`. -/
theorem expTaylorRatioRadius_def (lam : ℂ) (a : ℝ → ℂ) (x₀ : ℝ) :
    expTaylorRatioRadius lam a x₀ =
      Filter.liminf
        (fun j : ℕ ↦
          (((j + 1 : ℕ) : ENNReal) * (‖iterExpDeriv lam j a x₀‖₊ : ENNReal)) /
            (‖iterExpDeriv lam (j + 1) a x₀‖₊ : ENNReal))
        atTop := rfl

/-! ### 2. Multi-dimensional partial exponential operators, boxes, and polynomials -/

/-- The partial exponential differential operator $D_{x_i}^{\lambda,(j)}$ applying `iterExpDeriv`
of order $j$ along coordinate $i \in \mathrm{Fin}\, n$ of $a : (\mathrm{Fin}\, n \to \mathbb{R})
\to \mathbb{C}$. -/
@[expose, nolint defsWithUnderscore] def coordExpDeriv {n : ℕ} (lam : ℂ) (i : Fin n) (j : ℕ)
    (a : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  iterExpDeriv lam j (fun t : ℝ ↦ a (Function.update x i t)) (x i)

/-- Defining slice formula for `coordExpDeriv`. -/
theorem coordExpDeriv_def {n : ℕ} (lam : ℂ) (i : Fin n) (j : ℕ) (a : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) :
    coordExpDeriv lam i j a x =
      iterExpDeriv lam j (fun t : ℝ ↦ a (Function.update x i t)) (x i) := rfl

@[simp, grind =]
theorem coordExpDeriv_zero {n : ℕ} (lam : ℂ) (i : Fin n) (a : (Fin n → ℝ) → ℂ) :
    coordExpDeriv lam i 0 a = a := by ext x; simp [coordExpDeriv_def]

theorem coordExpDeriv_zero_apply {n : ℕ} (lam : ℂ) (i : Fin n) (a : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : coordExpDeriv lam i 0 a x = a x := by simp

/-- The multi-index partial exponential differential operator
$D^{\lambda,(\gamma)} := D_{x_0}^{\lambda,(\gamma_0)} \cdots D_{x_{n-1}}^{\lambda,(\gamma_{n-1})}$
acting on $a : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{C}$. -/
@[expose, nolint defsWithUnderscore] def multiExpDeriv {n : ℕ} (lam : ℂ) (γ : MultiIndex n)
    (a : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  Fin.foldr n (fun i f ↦ coordExpDeriv lam i (γ i) f) a

/-- Defining `Fin.foldr` formula for `multiExpDeriv`. -/
theorem multiExpDeriv_def {n : ℕ} (lam : ℂ) (γ : MultiIndex n) (a : (Fin n → ℝ) → ℂ) :
    multiExpDeriv lam γ a = Fin.foldr n (fun i f ↦ coordExpDeriv lam i (γ i) f) a := rfl

@[simp, grind =]
theorem multiExpDeriv_zero_dim (lam : ℂ) (γ : MultiIndex 0) (a : (Fin 0 → ℝ) → ℂ) :
    multiExpDeriv lam γ a = a := rfl

private lemma fin_foldr_const_id {α : Type*} :
    ∀ (m : ℕ) (init : α), Fin.foldr m (fun _ x ↦ x) init = init
  | 0, _ => rfl
  | m + 1, init => by rw [Fin.foldr_succ, fin_foldr_const_id m init]

@[simp, grind =]
theorem multiExpDeriv_zero {n : ℕ} (lam : ℂ) (a : (Fin n → ℝ) → ℂ) :
    multiExpDeriv lam (0 : MultiIndex n) a = a := by
  rw [multiExpDeriv_def]
  simpa using fin_foldr_const_id n a

/-- The multi-dimensional exponential monomial
$(e^{\lambda x} - 1)^\gamma := \prod_{i=0}^{n-1} (e^{\lambda x_i} - 1)^{\gamma_i}$. -/
@[expose, nolint defsWithUnderscore] def expSubOneMonomial {n : ℕ} (lam : ℂ) (x : Fin n → ℝ)
    (γ : MultiIndex n) : ℂ :=
  MultiIndex.monomial (fun i ↦ Complex.exp (lam * x i) - 1) γ

/-- Defining monomial formula for `expSubOneMonomial`. -/
theorem expSubOneMonomial_def {n : ℕ} (lam : ℂ) (x : Fin n → ℝ) (γ : MultiIndex n) :
    expSubOneMonomial lam x γ =
      MultiIndex.monomial (fun i ↦ Complex.exp (lam * x i) - 1) γ := rfl

@[simp, grind =]
theorem expSubOneMonomial_zero {n : ℕ} (lam : ℂ) (x : Fin n → ℝ) :
    expSubOneMonomial lam x 0 = 1 := by simp [expSubOneMonomial_def]

/-- The closed coordinate box
$Q(x, \tilde{x}) := \{y \in \mathbb{R}^n \mid \forall i,\, y_i \in
\overline{[[x_i, \tilde{x}_i]]}\}$ spanned coordinatewise between $x$ and $\tilde{x}$. -/
@[expose, nolint defsWithUnderscore] def coordBox {n : ℕ} (x xTilde : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {y | ∀ i : Fin n, y i ∈ closure (openSegment ℝ (x i) (xTilde i))}

/-- Defining set-builder formula for `coordBox`. -/
theorem coordBox_def {n : ℕ} (x xTilde : Fin n → ℝ) :
    coordBox x xTilde =
      {y | ∀ i : Fin n, y i ∈ closure (openSegment ℝ (x i) (xTilde i))} := rfl

/-- The finite set $\{\gamma \in \mathbb{N}_0^n \mid |\gamma| < N\}$ of multi-indices of total
degree strictly below $N$. -/
@[expose, nolint defsWithUnderscore] def multiDegLtFinset (n N : ℕ) : Finset (MultiIndex n) :=
  (MultiIndex.iicFinset fun _ : Fin n ↦ N).filter fun γ ↦ γ.degree < N

/-- Defining filter formula for `multiDegLtFinset`. -/
theorem multiDegLtFinset_def (n N : ℕ) :
    multiDegLtFinset n N =
      (MultiIndex.iicFinset fun _ : Fin n ↦ N).filter fun γ ↦ γ.degree < N := rfl

@[simp, grind =]
theorem mem_multiDegLtFinset {n N : ℕ} {γ : MultiIndex n} :
    γ ∈ multiDegLtFinset n N ↔ γ.degree < N := by
  simp only [multiDegLtFinset_def, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
    MultiIndex.le_iff, and_iff_right_iff_imp]
  exact fun hlt i ↦ (MultiIndex.apply_le_degree γ i).trans hlt.le

/-- The finite set $\{\gamma \in \mathbb{N}_0^n \mid |\gamma| = N\}$ of multi-indices of total
degree equal to $N$. -/
@[expose, nolint defsWithUnderscore] def multiDegEqFinset (n N : ℕ) : Finset (MultiIndex n) :=
  (MultiIndex.iicFinset fun _ : Fin n ↦ N).filter fun γ ↦ γ.degree = N

/-- Defining filter formula for `multiDegEqFinset`. -/
theorem multiDegEqFinset_def (n N : ℕ) :
    multiDegEqFinset n N =
      (MultiIndex.iicFinset fun _ : Fin n ↦ N).filter fun γ ↦ γ.degree = N := rfl

@[simp, grind =]
theorem mem_multiDegEqFinset {n N : ℕ} {γ : MultiIndex n} :
    γ ∈ multiDegEqFinset n N ↔ γ.degree = N := by
  simp only [multiDegEqFinset_def, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
    MultiIndex.le_iff, and_iff_right_iff_imp]
  exact fun heq i ↦ (MultiIndex.apply_le_degree γ i).trans heq.le

/-- The multi-index summand $\frac{1}{\gamma!} D^{\lambda,(\gamma)} a(\tilde{x})\,
(e^{\lambda(x - \tilde{x})} - 1)^\gamma$ of the multi-dimensional exponential Taylor expansion. -/
@[expose, nolint defsWithUnderscore] def expTaylorMultiTerm {n : ℕ} (lam : ℂ)
    (a : (Fin n → ℝ) → ℂ) (xTilde x : Fin n → ℝ) (γ : MultiIndex n) : ℂ :=
  (1 / (γ.factorial : ℂ)) * multiExpDeriv lam γ a xTilde * expSubOneMonomial lam (x - xTilde) γ

/-- Defining formula for `expTaylorMultiTerm`. -/
theorem expTaylorMultiTerm_def {n : ℕ} (lam : ℂ) (a : (Fin n → ℝ) → ℂ)
    (xTilde x : Fin n → ℝ) (γ : MultiIndex n) :
    expTaylorMultiTerm lam a xTilde x γ =
      (1 / (γ.factorial : ℂ)) * multiExpDeriv lam γ a xTilde *
        expSubOneMonomial lam (x - xTilde) γ := rfl

@[simp, grind =]
theorem expTaylorMultiTerm_zero {n : ℕ} (lam : ℂ) (a : (Fin n → ℝ) → ℂ)
    (xTilde x : Fin n → ℝ) : expTaylorMultiTerm lam a xTilde x 0 = a xTilde := by
  simp [expTaylorMultiTerm_def]

/-- The order-$N$ multi-dimensional exponential Taylor polynomial
$\sum_{|\gamma| < N} \frac{1}{\gamma!} D^{\lambda,(\gamma)} a(\tilde{x})\,
(e^{\lambda(x - \tilde{x})} - 1)^\gamma$. -/
@[expose, nolint defsWithUnderscore] def expTaylorMultiPoly {n : ℕ} (lam : ℂ) (N : ℕ)
    (a : (Fin n → ℝ) → ℂ) (xTilde x : Fin n → ℝ) : ℂ :=
  ∑ γ ∈ multiDegLtFinset n N, expTaylorMultiTerm lam a xTilde x γ

/-- Defining sum formula for `expTaylorMultiPoly`. -/
theorem expTaylorMultiPoly_def {n : ℕ} (lam : ℂ) (N : ℕ) (a : (Fin n → ℝ) → ℂ)
    (xTilde x : Fin n → ℝ) :
    expTaylorMultiPoly lam N a xTilde x =
      ∑ γ ∈ multiDegLtFinset n N, expTaylorMultiTerm lam a xTilde x γ := rfl

@[simp, grind =]
theorem expTaylorMultiPoly_zero {n : ℕ} (lam : ℂ) (a : (Fin n → ℝ) → ℂ)
    (xTilde x : Fin n → ℝ) : expTaylorMultiPoly lam 0 a xTilde x = 0 := by
  have hempty : multiDegLtFinset n 0 = ∅ := by ext γ; simp
  simp [expTaylorMultiPoly_def, hempty]

@[simp, grind =]
theorem expTaylorMultiPoly_zero_dim (lam : ℂ) (N : ℕ) (a : (Fin 0 → ℝ) → ℂ)
    (xTilde x : Fin 0 → ℝ) :
    expTaylorMultiPoly lam N a xTilde x = if N = 0 then 0 else a xTilde := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hset : multiDegLtFinset 0 N = {(0 : MultiIndex 0)} := by
      ext γ
      rw [Subsingleton.elim γ (0 : MultiIndex 0), Finset.mem_singleton, mem_multiDegLtFinset,
        MultiIndex.degree_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Nat.pos_of_ne_zero hN⟩
    rw [ite_eq_right hN, expTaylorMultiPoly_def, hset, Finset.sum_singleton,
      expTaylorMultiTerm_zero]

end

end

end Papers.arxiv_2212_03171
