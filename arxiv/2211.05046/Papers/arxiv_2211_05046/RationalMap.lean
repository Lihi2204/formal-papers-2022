module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v2), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Reduced Complex Rational Maps, Fibers, and Punctured-Disk Pole Decomposition

This module provides the complex rational map carrier `Papers.«arxiv-2211.05046».ComplexRatMap`, its
holomorphicity on the Riemann sphere `OnePoint ℂ`, fiber multiplicities, generic fiber and pole
theorems (Section 2.3, lines 185–214 of `arXiv:2211.05046v2`), and the punctured-disk
decomposition of superlevel sets $\Omega(r, T) = \{z \in \overline{\mathbb{C}} \setminus
r^{-1}(\infty) : |r(z)| > T\}$ (Lemma 2.2, `\label{analysis}`).

## Main declarations

* `Papers.«arxiv-2211.05046».fibK`, `Papers.«arxiv-2211.05046».shearTerm`: the shifted Fibonacci
  sequence
  $k_0 = k_1 = 1$, $k_{n+2} = k_{n+1} + k_n$, and the shear term $g(z) = \varepsilon / (z - a)$.
* `Papers.«arxiv-2211.05046».ComplexRatMap`: reduced complex rational map represented by coprime
  polynomials
  `num` and `den ≠ 0`, with `Papers.«arxiv-2211.05046».ComplexRatMap.eval`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.deg`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.fiberMult`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.fiberFinset`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.poleFinset`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.HasSimplePoles`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.wronskian`, and
  `Papers.«arxiv-2211.05046».ComplexRatMap.badValues`.
* `Papers.«arxiv-2211.05046».ComplexRatMap.sum_fiberMult_eq_deg`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.exists_perturbed_simple_fiber`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.hasSimplePoles_iff_card_poleFinset_eq_deg`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.exists_perturbed_disjoint_fiber`: counting solutions with
  multiplicity and generic simple/disjoint fibers.
* `Papers.«arxiv-2211.05046».ComplexRatMap.omegaSet`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.omegaSetWithPoles`:
  superlevel sets $\Omega(r, T)$ and $\Omega(r, T) \cup r^{-1}(\infty)$ (used by the
  punctured-disk decomposition in `Papers.arxiv-2211.05046.RationalRecurrence`).

## Source correspondence

* Shifted Fibonacci sequence $k_n$ and shear term $g_n$ (`main.tex`, lines 185–202):
  `Papers.«arxiv-2211.05046».fibK`, `Papers.«arxiv-2211.05046».shearTerm`.
* `\label{rational}`, `\label{zerisemplici}`, `\label{polisemplici}`, `\label{disjointsolutions}`
  (`main.tex`, lines 204–214): `Papers.«arxiv-2211.05046».ComplexRatMap.sum_fiberMult_eq_deg`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.exists_perturbed_simple_fiber`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.hasSimplePoles_iff_card_poleFinset_eq_deg`,
  `Papers.«arxiv-2211.05046».ComplexRatMap.exists_perturbed_disjoint_fiber`.
-/

public section

open Filter Function Metric Polynomial Set Topology
open scoped Manifold OnePoint

namespace Papers.arxiv_2211_05046

/-! ### 1. Shifted Fibonacci sequence and shear term -/

/-- Shifted Fibonacci sequence $k_0 = 1$, $k_1 = 1$, $k_{n+2} = k_{n+1} + k_n$ governing pole
counts and degrees of the recursive rational functions $r_n$. -/
def fibK : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => fibK (n + 1) + fibK n

/-- Defining three-way recurrence formula for `fibK`. -/
theorem fibK_def (n : ℕ) :
    fibK n = match n with | 0 => 1 | 1 => 1 | m + 2 => fibK (m + 1) + fibK m := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =] theorem fibK_zero : fibK 0 = 1 := by rfl
@[simp, grind =] theorem fibK_one : fibK 1 = 1 := by rfl
@[simp, grind =] theorem fibK_add_two (n : ℕ) : fibK (n + 2) = fibK (n + 1) + fibK n := by rfl

/-- Comparison with Mathlib's `Nat.fib`: $k_n = F_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem fibK_eq_fib_succ (n : ℕ) : fibK n = Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [fibK_add_two, ih (m + 1) (by omega), ih m (by omega)]
      calc
        Nat.fib (m + 1 + 1) + Nat.fib (m + 1)
            = Nat.fib (m + 1) + Nat.fib ((m + 1) + 1) := add_comm _ _
        _ = Nat.fib ((m + 1) + 2) := (Nat.fib_add_two (n := m + 1)).symm

/-- Every term $k_n$ of `fibK` is strictly positive. -/
theorem fibK_pos (n : ℕ) : 0 < fibK n := by
  rw [fibK_eq_fib_succ]; exact Nat.fib_pos.mpr (Nat.succ_pos n)

/-- Every term $k_n$ of `fibK` is at least $1$. -/
theorem one_le_fibK (n : ℕ) : 1 ≤ fibK n := fibK_pos n

/-- For every $n \ge 2$, the shifted Fibonacci number $k_n$ is at least $2$. -/
theorem two_le_fibK_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ fibK n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := Nat.exists_eq_add_of_le' hn
  rw [fibK_add_two]; have h1 := one_le_fibK (m + 1); have h2 := one_le_fibK m; omega

/-- The shifted Fibonacci sequence `fibK` is monotone on $\mathbb{N}$. -/
theorem fibK_mono : Monotone fibK :=
  monotone_nat_of_le_succ fun n ↦ by cases n with | zero => simp | succ m => simp

/-- The shifted Fibonacci sequence `fibK` is strictly increasing for $n \ge 1$. -/
theorem fibK_strictMonoOn : StrictMonoOn fibK (Ici 1) := by
  intro m hm n _ hmn
  have hstep : ∀ k ≥ 1, fibK k < fibK (k + 1) := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show j + 1 + 1 = j + 2 by omega, fibK_add_two]; have := fibK_pos j; omega
  induction hmn with
  | refl => exact hstep m hm
  | @step b hlt ih =>
    have hge : 1 ≤ b := le_trans hm (Nat.le_of_lt (Nat.lt_of_succ_le hlt))
    exact Nat.lt_trans (ih hge) (hstep b hge)

/-- Elementary complex rational shear term $g(z) = \varepsilon / (z - a)$ on $\mathbb{C}$. -/
noncomputable def shearTerm (ε : ℝ) (a z : ℂ) : ℂ := (ε : ℂ) / (z - a)

/-- Explicit formula for `shearTerm`. -/
theorem shearTerm_def (ε : ℝ) (a z : ℂ) : shearTerm ε a z = (ε : ℂ) / (z - a) := by rfl

@[simp, grind =] theorem shearTerm_self (ε : ℝ) (a : ℂ) : shearTerm ε a a = 0 := by simp [shearTerm]
@[simp, grind =] theorem shearTerm_zero_left (a z : ℂ) : shearTerm 0 a z = 0 := by simp [shearTerm]

/-- Off the pole $z = a$, `shearTerm ε a z` is nonzero whenever $\varepsilon \ne 0$. -/
theorem shearTerm_ne_zero {ε : ℝ} {a z : ℂ} (hε : ε ≠ 0) (hz : z ≠ a) :
    shearTerm ε a z ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr hε) (sub_ne_zero.mpr hz)

/-- Norm formula $\|g(z)\| = |\varepsilon| / \|z - a\|$ for `shearTerm`. -/
theorem norm_shearTerm (ε : ℝ) (a z : ℂ) : ‖shearTerm ε a z‖ = |ε| / ‖z - a‖ := by simp [shearTerm]

/-! ### 2. Reduced complex rational maps on `OnePoint ℂ` and fiber multiplicities -/

/-- Coprimality of two complex polynomials is equivalent to having no common complex root. -/
theorem isCoprime_iff_no_common_root {P Q : ℂ[X]} :
    IsCoprime P Q ↔ ∀ z : ℂ, ¬(P.eval z = 0 ∧ Q.eval z = 0) := by
  refine ⟨fun ⟨u, v, huv⟩ z ⟨hP, hQ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hev := congrArg (Polynomial.eval z) huv; simp [hP, hQ] at hev
  · classical
    rw [← EuclideanDomain.gcd_isUnit_iff]; by_contra hnu
    have h0 : EuclideanDomain.gcd P Q ≠ 0 := fun hg ↦ by
      rw [EuclideanDomain.gcd_eq_zero_iff] at hg; exact h 0 ⟨by simp [hg.1], by simp [hg.2]⟩
    have hdeg : 0 < (EuclideanDomain.gcd P Q).degree := by
      rw [← natDegree_pos_iff_degree_pos, Nat.pos_iff_ne_zero]
      exact fun hd0 ↦ hnu (isUnit_iff_degree_eq_zero.mpr ((degree_eq_natDegree h0).trans
        (by simp [hd0])))
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    exact h z ⟨eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left P Q) hz,
      eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right P Q) hz⟩

/-- A reduced complex rational map $r = P / Q : \overline{\mathbb{C}} \to \overline{\mathbb{C}}$,
represented by coprime complex polynomials `num` and `den` with `den ≠ 0`. -/
@[ext]
structure ComplexRatMap where
  /-- Numerator polynomial $P \in \mathbb{C}[X]$. -/
  num : ℂ[X]
  /-- Nonzero denominator polynomial $Q \in \mathbb{C}[X]$. -/
  den : ℂ[X]
  /-- Nonvanishing of the denominator polynomial. -/
  den_ne_zero : den ≠ 0
  /-- Coprimality of numerator and denominator in $\mathbb{C}[X]$. -/
  isCoprime : IsCoprime num den

namespace ComplexRatMap

/-- Algebraic degree $\max(\deg P, \deg Q)$ of a reduced complex rational map. -/
def deg (r : ComplexRatMap) : ℕ :=
  max r.num.natDegree r.den.natDegree

/-- Explicit formula for `ComplexRatMap.deg`. -/
theorem deg_def (r : ComplexRatMap) : r.deg = max r.num.natDegree r.den.natDegree := by rfl

/-- Numerator and denominator of a reduced complex rational map have no common complex root. -/
theorem not_both_eval_eq_zero (r : ComplexRatMap) (z : ℂ) :
    ¬(r.num.eval z = 0 ∧ r.den.eval z = 0) :=
  isCoprime_iff_no_common_root.mp r.isCoprime z

/-- Any reduced complex rational map of positive degree has a nonzero numerator. -/
theorem num_ne_zero_of_one_le_deg {r : ComplexRatMap} (hr : 1 ≤ r.deg) : r.num ≠ 0 := fun h0 ↦ by
  have hd0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp (h0 ▸ r.isCoprime))
  have hdeg : r.deg = 0 := by simp [deg, h0, hd0]
  omega

/-- Evaluation of a reduced complex rational map $r : \overline{\mathbb{C}} \to
\overline{\mathbb{C}}$ on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def eval (r : ComplexRatMap) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim
    (if r.den.natDegree < r.num.natDegree then ∞
      else if r.num.natDegree < r.den.natDegree then ((0 : ℂ) : OnePoint ℂ)
      else ((r.num.leadingCoeff / r.den.leadingCoeff : ℂ) : OnePoint ℂ))
    fun z ↦ if r.den.eval z = 0 then ∞ else ((r.num.eval z / r.den.eval z : ℂ) : OnePoint ℂ)

/-- Defining formula for `ComplexRatMap.eval`. -/
theorem eval_def (r : ComplexRatMap) (x : OnePoint ℂ) :
    r.eval x = x.elim
      (if r.den.natDegree < r.num.natDegree then ∞
        else if r.num.natDegree < r.den.natDegree then ((0 : ℂ) : OnePoint ℂ)
        else ((r.num.leadingCoeff / r.den.leadingCoeff : ℂ) : OnePoint ℂ))
      fun z ↦ if r.den.eval z = 0 then ∞
        else ((r.num.eval z / r.den.eval z : ℂ) : OnePoint ℂ) := by rfl

/-- Evaluation of `r` at a finite complex point `z : ℂ`. -/
theorem eval_coe (r : ComplexRatMap) (z : ℂ) :
    r.eval (z : OnePoint ℂ) =
      if r.den.eval z = 0 then ∞ else ((r.num.eval z / r.den.eval z : ℂ) : OnePoint ℂ) := by rfl

@[simp, grind =] theorem eval_coe_of_den_eq_zero (r : ComplexRatMap) {z : ℂ}
    (hz : r.den.eval z = 0) : r.eval (z : OnePoint ℂ) = ∞ := by simp [eval, hz]

@[simp, grind =] theorem eval_coe_of_den_ne_zero (r : ComplexRatMap) {z : ℂ}
    (hz : r.den.eval z ≠ 0) :
    r.eval (z : OnePoint ℂ) = ((r.num.eval z / r.den.eval z : ℂ) : OnePoint ℂ) := by simp [eval, hz]

/-- Evaluation of `r` at $\infty \in \overline{\mathbb{C}}$. -/
theorem eval_infty_def (r : ComplexRatMap) :
    r.eval ∞ =
      if r.den.natDegree < r.num.natDegree then ∞
      else if r.num.natDegree < r.den.natDegree then ((0 : ℂ) : OnePoint ℂ)
      else ((r.num.leadingCoeff / r.den.leadingCoeff : ℂ) : OnePoint ℂ) := by rfl

@[simp, grind =] theorem eval_infty_of_den_lt_num (r : ComplexRatMap)
    (h : r.den.natDegree < r.num.natDegree) : r.eval ∞ = ∞ := by simp [eval, h]

@[simp, grind =] theorem eval_infty_of_num_lt_den (r : ComplexRatMap)
    (h : r.num.natDegree < r.den.natDegree) : r.eval ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  simp [eval, Nat.not_lt.mpr h.le, h]

@[simp, grind =] theorem eval_infty_of_natDegree_eq (r : ComplexRatMap)
    (h : r.num.natDegree = r.den.natDegree) :
    r.eval ∞ = ((r.num.leadingCoeff / r.den.leadingCoeff : ℂ) : OnePoint ℂ) := by simp [eval, h]

/-- Evaluation of `P.reflect N` at nonzero `w` equals `P.eval w⁻¹ * w ^ N` when
`P.natDegree ≤ N`. -/
theorem eval_reflect_eq_mul_pow {N : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ N) {w : ℂ}
    (hw : w ≠ 0) : (P.reflect N).eval w = P.eval w⁻¹ * w ^ N := by
  let _ : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h1 := eval₂_reflect_mul_pow (RingHom.id ℂ) (w⁻¹) N P hP
  have hinv : (⅟(w⁻¹) : ℂ) = w :=
    mul_left_cancel₀ (inv_ne_zero hw) (by rw [mul_invOf_self, inv_mul_cancel₀ hw])
  rw [hinv, eval₂_id, eval₂_id] at h1
  have hpow : (w⁻¹) ^ N * w ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw, one_pow]
  calc (P.reflect N).eval w = (P.reflect N).eval w * ((w⁻¹) ^ N * w ^ N) := by rw [hpow, mul_one]
    _ = ((P.reflect N).eval w * (w⁻¹) ^ N) * w ^ N := by ring
    _ = P.eval w⁻¹ * w ^ N := by rw [h1]

/-- Constant term of `P.reflect N` equals `P.coeff N`. -/
theorem eval_reflect_zero (N : ℕ) (P : ℂ[X]) : (P.reflect N).eval 0 = P.coeff N := by
  rw [eval_eq_sum_range, Finset.sum_eq_single 0] <;> simp +contextual

private lemma reflect_eq_reverse_mul_X_pow {N : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ N) :
    P.reflect N = P.reverse * X ^ (N - P.natDegree) := by
  have hmul := reflect_mul P 1 le_rfl (by simp : (1 : ℂ[X]).natDegree ≤ N - P.natDegree)
  rwa [Nat.add_sub_cancel' hP, mul_one, reflect_one] at hmul

private lemma rootMultiplicity_zero_reflect {N : ℕ} {P : ℂ[X]} (hP0 : P ≠ 0)
    (hPN : P.natDegree ≤ N) : (P.reflect N).rootMultiplicity 0 = N - P.natDegree := by
  rw [reflect_eq_reverse_mul_X_pow hPN]
  have hrev0 : P.reverse.eval 0 ≠ 0 := by
    rw [eval_eq_sum_range, Finset.sum_eq_single 0]
    · simp [leadingCoeff_ne_zero.mpr hP0]
    · intro b _ hb; simp [zero_pow hb]
    · simp
  have hrev_ne : P.reverse ≠ 0 := fun h ↦ by simp [h] at hrev0
  rw [rootMultiplicity_mul (mul_ne_zero hrev_ne (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_eq_zero hrev0, zero_add]
  simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) (N - P.natDegree)

/-- Away from zeros of the numerator, `r.eval (z : OnePoint ℂ)` factors through
`OnePoint.invChart.symm (r.den.eval z / r.num.eval z)`. -/
theorem eval_coe_eq_invChart_symm (r : ComplexRatMap) {z : ℂ} (hz : r.num.eval z ≠ 0) :
    r.eval (z : OnePoint ℂ) = OnePoint.invChart.symm (r.den.eval z / r.num.eval z) := by
  by_cases hden : r.den.eval z = 0
  · simp [hden]
  · rw [eval_coe_of_den_ne_zero r hden, OnePoint.invChart_symm_of_ne_zero (div_ne_zero hden hz),
      inv_div]

/-- In `OnePoint.invChart` coordinates near `∞`, when `r.den.natDegree < r.num.natDegree`,
`r.eval (OnePoint.invChart.symm w)` factors through `OnePoint.invChart.symm` via reflected
polynomials. -/
theorem eval_invChart_symm_of_den_lt_num (r : ComplexRatMap)
    (h : r.den.natDegree < r.num.natDegree) {w : ℂ} (hw : (r.num.reflect r.deg).eval w ≠ 0) :
    r.eval (OnePoint.invChart.symm w) =
      OnePoint.invChart.symm ((r.den.reflect r.deg).eval w / (r.num.reflect r.deg).eval w) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have hd : r.deg = r.num.natDegree := max_eq_left h.le
    have hcoeff : r.den.coeff r.deg = 0 := coeff_eq_zero_of_natDegree_lt (hd ▸ h)
    rw [OnePoint.invChart_symm_zero, eval_infty_of_den_lt_num r h, eval_reflect_zero, hcoeff,
      zero_div, OnePoint.invChart_symm_zero]
  · rw [OnePoint.invChart_symm_of_ne_zero hw0]
    have hP := eval_reflect_eq_mul_pow (N := r.deg) (P := r.num) (le_max_left _ _) hw0
    have hQ := eval_reflect_eq_mul_pow (N := r.deg) (P := r.den) (le_max_right _ _) hw0
    have hnum_inv : r.num.eval w⁻¹ ≠ 0 := fun h0 ↦ by apply hw; rw [hP, h0, zero_mul]
    rw [eval_coe_eq_invChart_symm r hnum_inv]; congr 1
    rw [hQ, hP, mul_div_mul_right _ _ (pow_ne_zero _ hw0)]

private lemma eval_invChart_symm_of_num_le_den (r : ComplexRatMap)
    (h : r.num.natDegree ≤ r.den.natDegree) {w : ℂ} (hw : (r.den.reflect r.deg).eval w ≠ 0) :
    r.eval (OnePoint.invChart.symm w) =
      (((r.num.reflect r.deg).eval w / (r.den.reflect r.deg).eval w : ℂ) : OnePoint ℂ) := by
  have hd : r.deg = r.den.natDegree := max_eq_right h
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [OnePoint.invChart_symm_zero, eval_reflect_zero, eval_reflect_zero, hd]
    rcases lt_or_eq_of_le h with hlt | heq
    · rw [eval_infty_of_num_lt_den r hlt, coeff_eq_zero_of_natDegree_lt hlt, zero_div]
    · rw [eval_infty_of_natDegree_eq r heq, ← heq, coeff_natDegree, heq, coeff_natDegree]
  · rw [OnePoint.invChart_symm_of_ne_zero hw0]
    have hP := eval_reflect_eq_mul_pow (N := r.deg) (P := r.num) (le_max_left _ _) hw0
    have hQ := eval_reflect_eq_mul_pow (N := r.deg) (P := r.den) (le_max_right _ _) hw0
    have hden_inv : r.den.eval w⁻¹ ≠ 0 := fun h0 ↦ by apply hw; rw [hQ, h0, zero_mul]
    rw [eval_coe_of_den_ne_zero r hden_inv]; congr 1
    rw [hP, hQ, mul_div_mul_right _ _ (pow_ne_zero _ hw0)]

/-- Every reduced complex rational map is holomorphic (`MDifferentiable`) on `OnePoint ℂ`. -/
theorem mdifferentiable_eval (r : ComplexRatMap) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) r.eval := by
  intro x
  induction x using OnePoint.rec with
  | coe z₀ =>
    have hchart : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (z₀ : OnePoint ℂ) := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inl rfl) (by simp)
    by_cases hden : r.den.eval z₀ = 0
    · have hnum : r.num.eval z₀ ≠ 0 := fun h ↦ r.not_both_eval_eq_zero z₀ ⟨h, hden⟩
      have hrat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ r.den.eval z / r.num.eval z)
          (OnePoint.affineChart (z₀ : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact (r.den.differentiableAt.div r.num.differentiableAt hnum).mdifferentiableAt
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : OnePoint ℂ ↦ OnePoint.invChart.symm
            (r.den.eval (OnePoint.affineChart y) / r.num.eval (OnePoint.affineChart y)))
          (z₀ : OnePoint ℂ) :=
        ((OnePoint.contMDiff_invChart_symm _).mdifferentiableAt
          (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).comp _
          (MDifferentiableAt.comp (z₀ : OnePoint ℂ) hrat hchart)
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen (OnePoint.affineChart.source ∩
          OnePoint.affineChart ⁻¹' {z : ℂ | r.num.eval z ≠ 0}) :=
        OnePoint.affineChart.continuousOn.isOpen_inter_preimage
          OnePoint.affineChart.open_source (isOpen_ne.preimage r.num.continuous)
      filter_upwards [hopen.mem_nhds ⟨by simp, by simpa using hnum⟩] with y hy
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hy.1 : y ≠ ∞)
      simpa using eval_coe_eq_invChart_symm r (by simpa using hy.2)
    · have hrat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ r.num.eval z / r.den.eval z)
          (OnePoint.affineChart (z₀ : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact (r.num.differentiableAt.div r.den.differentiableAt hden).mdifferentiableAt
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : OnePoint ℂ ↦ ((r.num.eval (OnePoint.affineChart y) /
            r.den.eval (OnePoint.affineChart y) : ℂ) : OnePoint ℂ))
          (z₀ : OnePoint ℂ) :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr
          (MDifferentiableAt.comp (z₀ : OnePoint ℂ) hrat hchart)
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen (OnePoint.affineChart.source ∩
          OnePoint.affineChart ⁻¹' {z : ℂ | r.den.eval z ≠ 0}) :=
        OnePoint.affineChart.continuousOn.isOpen_inter_preimage
          OnePoint.affineChart.open_source (isOpen_ne.preimage r.den.continuous)
      filter_upwards [hopen.mem_nhds ⟨by simp, by simpa using hden⟩] with y hy
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hy.1 : y ≠ ∞)
      simpa using eval_coe_of_den_ne_zero r (by simpa using hy.2)
  | infty =>
    have hchart : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart : OnePoint ℂ → ℂ)
        (∞ : OnePoint ℂ) := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inr rfl) (by simp)
    rcases lt_or_ge r.den.natDegree r.num.natDegree with hlt | hle
    · have hd : r.deg = r.num.natDegree := max_eq_left hlt.le
      have hp0 : (r.num.reflect r.deg).eval 0 ≠ 0 := by
        rw [eval_reflect_zero, hd, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (num_ne_zero_of_one_le_deg (by rw [deg]; omega))
      have hrat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun w : ℂ ↦ (r.den.reflect r.deg).eval w / (r.num.reflect r.deg).eval w)
          (OnePoint.invChart (∞ : OnePoint ℂ)) := by
        rw [OnePoint.invChart_infty]
        exact ((r.den.reflect r.deg).differentiableAt.div
          (r.num.reflect r.deg).differentiableAt hp0).mdifferentiableAt
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : OnePoint ℂ ↦ OnePoint.invChart.symm
            ((r.den.reflect r.deg).eval (OnePoint.invChart y) /
              (r.num.reflect r.deg).eval (OnePoint.invChart y))) (∞ : OnePoint ℂ) :=
        ((OnePoint.contMDiff_invChart_symm _).mdifferentiableAt
          (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).comp _
          (MDifferentiableAt.comp (∞ : OnePoint ℂ) hrat hchart)
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen (OnePoint.invChart.source ∩
          OnePoint.invChart ⁻¹' {w : ℂ | (r.num.reflect r.deg).eval w ≠ 0}) :=
        OnePoint.invChart.continuousOn.isOpen_inter_preimage
          OnePoint.invChart.open_source (isOpen_ne.preimage (r.num.reflect r.deg).continuous)
      filter_upwards [hopen.mem_nhds ⟨by simp, by simpa using hp0⟩] with y hy
      conv_lhs => rw [(OnePoint.invChart.left_inv hy.1).symm]
      exact eval_invChart_symm_of_den_lt_num r hlt hy.2
    · have hd : r.deg = r.den.natDegree := max_eq_right hle
      have hq0 : (r.den.reflect r.deg).eval 0 ≠ 0 := by
        rw [eval_reflect_zero, hd, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr r.den_ne_zero
      have hrat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun w : ℂ ↦ (r.num.reflect r.deg).eval w / (r.den.reflect r.deg).eval w)
          (OnePoint.invChart (∞ : OnePoint ℂ)) := by
        rw [OnePoint.invChart_infty]
        exact ((r.num.reflect r.deg).differentiableAt.div
          (r.den.reflect r.deg).differentiableAt hq0).mdifferentiableAt
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y : OnePoint ℂ ↦ (((r.num.reflect r.deg).eval (OnePoint.invChart y) /
            (r.den.reflect r.deg).eval (OnePoint.invChart y) : ℂ) : OnePoint ℂ))
          (∞ : OnePoint ℂ) :=
        OnePoint.mdifferentiableAt_coe_comp_iff.mpr
          (MDifferentiableAt.comp (∞ : OnePoint ℂ) hrat hchart)
      refine hcomp.congr_of_eventuallyEq ?_
      have hopen : IsOpen (OnePoint.invChart.source ∩
          OnePoint.invChart ⁻¹' {w : ℂ | (r.den.reflect r.deg).eval w ≠ 0}) :=
        OnePoint.invChart.continuousOn.isOpen_inter_preimage
          OnePoint.invChart.open_source (isOpen_ne.preimage (r.den.reflect r.deg).continuous)
      filter_upwards [hopen.mem_nhds ⟨by simp, by simpa using hq0⟩] with y hy
      conv_lhs => rw [(OnePoint.invChart.left_inv hy.1).symm]
      exact eval_invChart_symm_of_num_le_den r hle hy.2

/-- Every reduced complex rational map is complex-analytic (`ContMDiff` of every order `n`) on the
Riemann sphere `OnePoint ℂ`. -/
theorem contMDiff_eval (r : ComplexRatMap) {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n r.eval := r.mdifferentiable_eval.contMDiff

/-- Every reduced complex rational map is continuous on the Riemann sphere `OnePoint ℂ`. -/
theorem continuous_eval (r : ComplexRatMap) : Continuous r.eval := r.mdifferentiable_eval.continuous

/-- Auxiliary fiber polynomial for `a : OnePoint ℂ`, equal to `r.num - C w * r.den` at a finite
value `a = (w : ℂ)` and `r.den` at `a = ∞`. -/
noncomputable def fiberPoly (r : ComplexRatMap) (a : OnePoint ℂ) : ℂ[X] :=
  a.elim r.den fun w ↦ r.num - C w * r.den

/-- Defining formula for `ComplexRatMap.fiberPoly`. -/
theorem fiberPoly_def (r : ComplexRatMap) (a : OnePoint ℂ) :
    r.fiberPoly a = a.elim r.den fun w ↦ r.num - C w * r.den := by rfl

@[simp, grind =] theorem fiberPoly_infty (r : ComplexRatMap) : r.fiberPoly ∞ = r.den := by rfl
@[simp, grind =] theorem fiberPoly_coe (r : ComplexRatMap) (w : ℂ) :
    r.fiberPoly (w : OnePoint ℂ) = r.num - C w * r.den := by rfl

/-- For every value `a : OnePoint ℂ`, `(r.fiberPoly a).natDegree ≤ r.deg`. -/
theorem natDegree_fiberPoly_le_deg (r : ComplexRatMap) (a : OnePoint ℂ) :
    (r.fiberPoly a).natDegree ≤ r.deg := by
  induction a using OnePoint.rec with
  | infty => exact le_max_right _ _
  | coe w =>
    rw [fiberPoly_coe, deg]
    exact (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_C_mul_le w r.den))

/-- For a rational map of degree `1 ≤ r.deg`, `r.fiberPoly a ≠ 0` for every `a : OnePoint ℂ`. -/
theorem fiberPoly_ne_zero {r : ComplexRatMap} (hr : 1 ≤ r.deg) (a : OnePoint ℂ) :
    r.fiberPoly a ≠ 0 := by
  induction a using OnePoint.rec with
  | infty => exact r.den_ne_zero
  | coe w =>
    rw [fiberPoly_coe, ne_eq, sub_eq_zero]; intro h
    have hu : IsUnit r.den := r.isCoprime.symm.isUnit_of_dvd' dvd_rfl ⟨C w, by rw [h, mul_comm]⟩
    have hden0 : r.den.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hnum0 : r.num.natDegree ≤ 0 := by rw [h]; exact (natDegree_C_mul_le w r.den).trans_eq hden0
    rw [deg] at hr; omega

/-- At any finite point `x : ℂ`, `r.eval x = a` holds if and only if `x` is a root of
`r.fiberPoly a`. -/
theorem eval_coe_eq_iff_fiberPoly_eval_eq_zero (r : ComplexRatMap) (a : OnePoint ℂ) (x : ℂ) :
    r.eval (x : OnePoint ℂ) = a ↔ (r.fiberPoly a).eval x = 0 := by
  induction a using OnePoint.rec with
  | infty => by_cases hx : r.den.eval x = 0 <;> simp [hx]
  | coe w =>
    rw [fiberPoly_coe, eval_sub, eval_mul, eval_C]
    by_cases hden : r.den.eval x = 0
    · rw [eval_coe_of_den_eq_zero r hden, hden, mul_zero, sub_zero]
      exact ⟨fun h ↦ (OnePoint.infty_ne_coe w h).elim,
        fun hnum ↦ (r.not_both_eval_eq_zero x ⟨hnum, hden⟩).elim⟩
    · rw [eval_coe_of_den_ne_zero r hden, OnePoint.coe_eq_coe, div_eq_iff hden, sub_eq_zero]

/-- At $\infty \in \overline{\mathbb{C}}$, `r.eval ∞ = a` holds if and only if the degree-`r.deg`
coefficient of `r.fiberPoly a` vanishes. -/
theorem eval_infty_eq_iff_fiberPoly_coeff_eq_zero (r : ComplexRatMap) (a : OnePoint ℂ) :
    r.eval ∞ = a ↔ (r.fiberPoly a).coeff r.deg = 0 := by
  induction a using OnePoint.rec with
  | infty =>
    rw [fiberPoly_infty]
    rcases lt_or_ge r.den.natDegree r.num.natDegree with hlt | hle
    · have hd : r.deg = r.num.natDegree := max_eq_left hlt.le
      simp [eval_infty_of_den_lt_num r hlt, hd, coeff_eq_zero_of_natDegree_lt hlt]
    · have hd : r.deg = r.den.natDegree := max_eq_right hle
      rw [hd, coeff_natDegree]
      have hne : r.eval ∞ ≠ ∞ := by
        rcases lt_or_eq_of_le hle with hlt' | heq
        · simp [eval_infty_of_num_lt_den r hlt']
        · simp [eval_infty_of_natDegree_eq r heq]
      exact ⟨fun h ↦ (hne h).elim, fun h ↦ (leadingCoeff_ne_zero.mpr r.den_ne_zero h).elim⟩
  | coe w =>
    rw [fiberPoly_coe, coeff_sub, coeff_C_mul]
    rcases lt_trichotomy r.num.natDegree r.den.natDegree with hlt | heq | hgt
    · have hd : r.deg = r.den.natDegree := max_eq_right hlt.le
      rw [eval_infty_of_num_lt_den r hlt, OnePoint.coe_eq_coe, hd,
        coeff_eq_zero_of_natDegree_lt hlt, coeff_natDegree, zero_sub, neg_eq_zero,
        mul_eq_zero_iff_right (leadingCoeff_ne_zero.mpr r.den_ne_zero), eq_comm]
    · have hd : r.deg = r.den.natDegree := max_eq_right heq.le
      rw [eval_infty_of_natDegree_eq r heq, OnePoint.coe_eq_coe, hd, ← heq, coeff_natDegree,
        heq, coeff_natDegree, div_eq_iff (leadingCoeff_ne_zero.mpr r.den_ne_zero), sub_eq_zero]
    · have hd : r.deg = r.num.natDegree := max_eq_left hgt.le
      have hnum0 : r.num ≠ 0 := num_ne_zero_of_one_le_deg (by rw [deg]; omega)
      rw [eval_infty_of_den_lt_num r hgt, hd, coeff_eq_zero_of_natDegree_lt hgt,
        coeff_natDegree, mul_zero, sub_zero]
      exact ⟨fun h ↦ (OnePoint.infty_ne_coe w h).elim,
        fun h ↦ (leadingCoeff_ne_zero.mpr hnum0 h).elim⟩

/-- Multiplicity of `z : OnePoint ℂ` in the fiber $r^{-1}(a)$, read as the root multiplicity of
`r.fiberPoly a` at finite points and of `(r.fiberPoly a).reflect r.deg` at $0$ for $z = \infty$. -/
noncomputable def fiberMult (r : ComplexRatMap) (a z : OnePoint ℂ) : ℕ :=
  z.elim (((r.fiberPoly a).reflect r.deg).rootMultiplicity 0)
    fun x ↦ (r.fiberPoly a).rootMultiplicity x

/-- Defining formula for `ComplexRatMap.fiberMult`. -/
theorem fiberMult_def (r : ComplexRatMap) (a z : OnePoint ℂ) :
    r.fiberMult a z = z.elim (((r.fiberPoly a).reflect r.deg).rootMultiplicity 0)
      fun x ↦ (r.fiberPoly a).rootMultiplicity x := by rfl

@[simp, grind =] theorem fiberMult_coe (r : ComplexRatMap) (a : OnePoint ℂ) (x : ℂ) :
    r.fiberMult a (x : OnePoint ℂ) = (r.fiberPoly a).rootMultiplicity x := by rfl

/-- Whenever `r.fiberPoly a ≠ 0`, the fiber multiplicity at $\infty$ equals
`r.deg - (r.fiberPoly a).natDegree`. -/
theorem fiberMult_infty_of_fiberPoly_ne_zero {r : ComplexRatMap} {a : OnePoint ℂ}
    (h : r.fiberPoly a ≠ 0) : r.fiberMult a ∞ = r.deg - (r.fiberPoly a).natDegree :=
  rootMultiplicity_zero_reflect h (r.natDegree_fiberPoly_le_deg a)

/-- For a nonconstant rational map (`1 ≤ r.deg`), the fiber multiplicity at $\infty$ equals
`r.deg - (r.fiberPoly a).natDegree`. -/
theorem fiberMult_infty {r : ComplexRatMap} (hr : 1 ≤ r.deg) (a : OnePoint ℂ) :
    r.fiberMult a ∞ = r.deg - (r.fiberPoly a).natDegree :=
  r.fiberMult_infty_of_fiberPoly_ne_zero (r.fiberPoly_ne_zero hr a)

@[simp, grind =] theorem fiberMult_pole_infty (r : ComplexRatMap) :
    r.fiberMult ∞ ∞ = r.deg - r.den.natDegree :=
  r.fiberMult_infty_of_fiberPoly_ne_zero (a := ∞) r.den_ne_zero

private lemma finite_pos_fiberMult (r : ComplexRatMap) (a : OnePoint ℂ) :
    {z : OnePoint ℂ | 0 < r.fiberMult a z}.Finite := by
  by_cases hP : r.fiberPoly a = 0
  · refine Set.finite_empty.subset fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq] at hz; exfalso
    induction z using OnePoint.rec <;> simp [fiberMult, hP] at hz
  · refine (((r.fiberPoly a).rootSet_finite ℂ).image (fun x : ℂ ↦ (x : OnePoint ℂ)) |>.union
      (Set.finite_singleton (∞ : OnePoint ℂ))).subset fun z hz ↦ ?_
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      left; refine ⟨x, ?_, rfl⟩
      rw [mem_rootSet_of_ne hP, aeval_def, eval₂_eq_eval_map]
      simpa using (rootMultiplicity_pos hP).mp hz

/-- Finite support `{z ∈ OnePoint ℂ | 0 < r.fiberMult a z}` of the fiber $r^{-1}(a)$. For
`1 ≤ r.deg` (and for `a = ∞` unconditionally), this is precisely `{z | r.eval z = a}`. -/
noncomputable def fiberFinset (r : ComplexRatMap) (a : OnePoint ℂ) : Finset (OnePoint ℂ) :=
  (r.finite_pos_fiberMult a).toFinset

@[simp, grind =] theorem mem_fiberFinset_iff_pos (r : ComplexRatMap) (a z : OnePoint ℂ) :
    z ∈ r.fiberFinset a ↔ 0 < r.fiberMult a z := by simp [fiberFinset]

/-- Whenever `r.fiberPoly a ≠ 0`, `z ∈ r.fiberFinset a` holds if and only if `r.eval z = a`. -/
theorem mem_fiberFinset_iff_of_fiberPoly_ne_zero {r : ComplexRatMap} {a : OnePoint ℂ}
    (hP : r.fiberPoly a ≠ 0) (z : OnePoint ℂ) : z ∈ r.fiberFinset a ↔ r.eval z = a := by
  rw [mem_fiberFinset_iff_pos]
  induction z using OnePoint.rec with
  | coe x =>
    rw [fiberMult_coe, rootMultiplicity_pos hP, IsRoot.def,
      eval_coe_eq_iff_fiberPoly_eval_eq_zero]
  | infty =>
    have href : (r.fiberPoly a).reflect r.deg ≠ 0 := reflect_eq_zero_iff.not.mpr hP
    rw [fiberMult, OnePoint.elim_infty, rootMultiplicity_pos href, IsRoot.def, eval_reflect_zero,
      eval_infty_eq_iff_fiberPoly_coeff_eq_zero]

/-- For a rational map of degree `1 ≤ r.deg`, `z ∈ r.fiberFinset a ↔ r.eval z = a`. -/
theorem mem_fiberFinset_iff {r : ComplexRatMap} (hr : 1 ≤ r.deg) {a z : OnePoint ℂ} :
    z ∈ r.fiberFinset a ↔ r.eval z = a :=
  r.mem_fiberFinset_iff_of_fiberPoly_ne_zero (r.fiberPoly_ne_zero hr a) z

/-- Finite set $r^{-1}(\infty) \subset \overline{\mathbb{C}}$ of poles of `r`. -/
noncomputable def poleFinset (r : ComplexRatMap) : Finset (OnePoint ℂ) := r.fiberFinset ∞

/-- Defining formula `r.poleFinset = r.fiberFinset ∞`. -/
theorem poleFinset_def (r : ComplexRatMap) : r.poleFinset = r.fiberFinset ∞ := by rfl

@[simp, grind =] theorem mem_poleFinset (r : ComplexRatMap) (z : OnePoint ℂ) :
    z ∈ r.poleFinset ↔ r.eval z = ∞ :=
  r.mem_fiberFinset_iff_of_fiberPoly_ne_zero (a := ∞) r.den_ne_zero z

/-- A finite point `z : ℂ` lies in `r.poleFinset` if and only if `r.den.eval z = 0`. -/
@[grind =] theorem coe_mem_poleFinset (r : ComplexRatMap) (z : ℂ) :
    (z : OnePoint ℂ) ∈ r.poleFinset ↔ r.den.eval z = 0 := by
  rw [mem_poleFinset, eval_coe_eq_iff_fiberPoly_eval_eq_zero, fiberPoly_infty]

/-- The point at infinity `∞` lies in `r.poleFinset` if and only if
`r.den.natDegree < r.num.natDegree`. -/
@[grind =] theorem infty_mem_poleFinset (r : ComplexRatMap) :
    (∞ : OnePoint ℂ) ∈ r.poleFinset ↔ r.den.natDegree < r.num.natDegree := by
  rw [mem_poleFinset]
  rcases lt_or_ge r.den.natDegree r.num.natDegree with hlt | hle
  · simp [hlt]
  · rcases lt_or_eq_of_le hle with hlt' | heq
    · simp [eval_infty_of_num_lt_den r hlt', Nat.not_lt.mpr hle]
    · simp [eval_infty_of_natDegree_eq r heq, heq]

/-- Predicate asserting that every pole of `r` in $\overline{\mathbb{C}}$ has multiplicity $1$. -/
def HasSimplePoles (r : ComplexRatMap) : Prop := ∀ z ∈ r.poleFinset, r.fiberMult ∞ z = 1

/-- Defining formula for `ComplexRatMap.HasSimplePoles`. -/
theorem hasSimplePoles_def (r : ComplexRatMap) :
    r.HasSimplePoles ↔ ∀ z ∈ r.poleFinset, r.fiberMult ∞ z = 1 := by rfl

/-- `r.HasSimplePoles` is equivalent to bounding all pole multiplicities on `OnePoint ℂ` by `1`. -/
theorem hasSimplePoles_iff_le_one (r : ComplexRatMap) :
    r.HasSimplePoles ↔ ∀ z : OnePoint ℂ, r.fiberMult ∞ z ≤ 1 := by
  refine ⟨fun h z ↦ ?_, fun h z hz ↦ ?_⟩
  · by_cases hz : z ∈ r.poleFinset
    · exact (h z hz).le
    · rw [poleFinset_def, mem_fiberFinset_iff_pos, not_lt, Nat.le_zero] at hz; omega
  · have hpos : 0 < r.fiberMult ∞ z := by rwa [← mem_fiberFinset_iff_pos, ← poleFinset_def]
    have := h z; omega

/-- Algebraic characterization of `HasSimplePoles`: `r.den` is separable and
`r.num.natDegree ≤ r.den.natDegree + 1`. -/
theorem hasSimplePoles_iff_separable_and_natDegree_le (r : ComplexRatMap) :
    r.HasSimplePoles ↔ r.den.Separable ∧ r.num.natDegree ≤ r.den.natDegree + 1 := by
  rw [hasSimplePoles_iff_le_one]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hsep, hdeg⟩ z ↦ ?_⟩
  · rw [← nodup_roots_iff_of_splits r.den_ne_zero (IsAlgClosed.splits r.den),
      Multiset.nodup_iff_count_le_one]
    exact fun x ↦ by rw [count_roots]; simpa [fiberMult_coe] using h (x : OnePoint ℂ)
  · have hinf := h ∞; rw [fiberMult_pole_infty, deg] at hinf; omega
  · induction z using OnePoint.rec with
    | coe x =>
      rw [fiberMult_coe, fiberPoly_infty]
      exact rootMultiplicity_le_one_of_separable hsep x
    | infty => rw [fiberMult_pole_infty, deg]; omega

private lemma sum_fiberMult_of_fiberPoly_ne_zero {r : ComplexRatMap} {a : OnePoint ℂ}
    (hP : r.fiberPoly a ≠ 0) : ∑ z ∈ r.fiberFinset a, r.fiberMult a z = r.deg := by
  classical
  set P := r.fiberPoly a
  let Sfin : Finset (OnePoint ℂ) := P.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hmem_Sfin : ∀ z : OnePoint ℂ, z ∈ Sfin ↔ ∃ x : ℂ, z = ↑x ∧ 0 < P.rootMultiplicity x := by
    intro z; simp only [Sfin, Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset,
      mem_roots hP, IsRoot.def]
    exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hzx.symm, (rootMultiplicity_pos hP).mpr hx⟩,
      fun ⟨x, hzx, hx⟩ ↦ ⟨x, (rootMultiplicity_pos hP).mp hx, hzx.symm⟩⟩
  have hinf_not : (∞ : OnePoint ℂ) ∉ Sfin := by simp [hmem_Sfin]
  have hsum_fin : ∑ z ∈ Sfin, r.fiberMult a z = P.natDegree := by
    rw [Finset.sum_map]
    calc ∑ x ∈ P.roots.toFinset, r.fiberMult a (x : OnePoint ℂ)
        = ∑ x ∈ P.roots.toFinset, P.roots.count x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [fiberMult_coe, count_roots]
      _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
      _ = P.natDegree := (Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  have hle : P.natDegree ≤ r.deg := r.natDegree_fiberPoly_le_deg a
  have hinf_eq : r.fiberMult a ∞ = r.deg - P.natDegree :=
    r.fiberMult_infty_of_fiberPoly_ne_zero hP
  by_cases hinf : 0 < r.fiberMult a ∞
  · have hfib_eq : r.fiberFinset a = insert (∞ : OnePoint ℂ) Sfin := by
      ext z; rw [mem_fiberFinset_iff_pos, Finset.mem_insert, hmem_Sfin]
      induction z using OnePoint.rec with
      | infty => simp [hinf]
      | coe x =>
        simp only [OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, exists_eq_left', false_or, P]; rfl
    rw [hfib_eq, Finset.sum_insert hinf_not, hsum_fin, hinf_eq]; omega
  · have hfib_eq : r.fiberFinset a = Sfin := by
      ext z; rw [mem_fiberFinset_iff_pos, hmem_Sfin]
      induction z using OnePoint.rec with
      | infty => simp [hinf]
      | coe x => simp only [OnePoint.coe_eq_coe, exists_eq_left', P]; rfl
    have hinf0 : r.fiberMult a ∞ = 0 := Nat.eq_zero_of_not_pos hinf
    rw [hinf_eq] at hinf0; rw [hfib_eq, hsum_fin]; omega

/-- Counting solutions with multiplicity: for any complex rational map of degree `1 ≤ r.deg` and
every `a : OnePoint ℂ`, the sum of `r.fiberMult a z` over `r.fiberFinset a` equals `r.deg`. -/
theorem sum_fiberMult_eq_deg {r : ComplexRatMap} (hr : 1 ≤ r.deg) (a : OnePoint ℂ) :
    ∑ z ∈ r.fiberFinset a, r.fiberMult a z = r.deg :=
  sum_fiberMult_of_fiberPoly_ne_zero (r.fiberPoly_ne_zero hr a)

/-- The sum of pole multiplicities of `r` over `r.poleFinset` equals `r.deg`. -/
theorem sum_pole_fiberMult_eq_deg (r : ComplexRatMap) :
    ∑ z ∈ r.poleFinset, r.fiberMult ∞ z = r.deg :=
  sum_fiberMult_of_fiberPoly_ne_zero (a := ∞) r.den_ne_zero

/-- Wronskian polynomial $P' Q - P Q'$ of a reduced complex rational map $r = P / Q$, whose roots
are the finite critical points of $r$. -/
noncomputable def wronskian (r : ComplexRatMap) : ℂ[X] :=
  derivative r.num * r.den - r.num * derivative r.den

/-- Defining formula for `ComplexRatMap.wronskian`. -/
theorem wronskian_def (r : ComplexRatMap) :
    r.wronskian = derivative r.num * r.den - r.num * derivative r.den := by rfl

/-- For every nonconstant reduced complex rational map (`1 ≤ r.deg`), `r.wronskian ≠ 0`. -/
theorem wronskian_ne_zero {r : ComplexRatMap} (hr : 1 ≤ r.deg) : r.wronskian ≠ 0 := by
  intro hw
  have heq : derivative r.num * r.den = r.num * derivative r.den := sub_eq_zero.mp hw
  have hmax : 1 ≤ r.num.natDegree ∨ 1 ≤ r.den.natDegree := by rw [deg] at hr; omega
  rcases hmax with hnum1 | hden1
  · have hd_ne : derivative r.num ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    exact Nat.not_le_of_gt (natDegree_derivative_lt (by omega))
      (natDegree_le_of_dvd (r.isCoprime.dvd_of_dvd_mul_right ⟨derivative r.den, heq⟩) hd_ne)
  · have hd_ne : derivative r.den ≠ 0 := fun h0 ↦ by
      have := Polynomial.derivative_eq_zero.mp h0; omega
    exact Nat.not_le_of_gt (natDegree_derivative_lt (by omega))
      (natDegree_le_of_dvd (r.isCoprime.symm.dvd_of_dvd_mul_left
        ⟨derivative r.num, heq.symm.trans (mul_comm _ _)⟩) hd_ne)

private lemma finite_badValueSet (r : ComplexRatMap) (S : Finset (OnePoint ℂ)) :
    ({a : ℂ | r.eval ∞ = (a : OnePoint ℂ)} ∪
      {a : ℂ | ∃ z ∈ S, r.eval z = (a : OnePoint ℂ)} ∪
      ((fun z : ℂ ↦ r.num.eval z / r.den.eval z) '' (r.wronskian.rootSet ℂ))).Finite := by
  have h1 : {a : ℂ | r.eval ∞ = (a : OnePoint ℂ)}.Finite :=
    Set.Subsingleton.finite fun a ha b hb ↦ OnePoint.coe_injective (ha.symm.trans hb)
  have h2 : {a : ℂ | ∃ z ∈ S, r.eval z = (a : OnePoint ℂ)}.Finite := by
    have heq : {a : ℂ | ∃ z ∈ S, r.eval z = (a : OnePoint ℂ)} =
        ⋃ z ∈ (S : Set (OnePoint ℂ)), {a : ℂ | r.eval z = (a : OnePoint ℂ)} := by ext a; simp
    rw [heq]
    exact S.finite_toSet.biUnion fun z _ ↦
      Set.Subsingleton.finite fun a ha b hb ↦ OnePoint.coe_injective (ha.symm.trans hb)
  exact (h1.union h2).union ((r.wronskian.rootSet_finite ℂ).image _)

/-- Finite set of exceptional complex values `a : ℂ` for `r` relative to a finite set
`S : Finset (OnePoint ℂ)`, comprising the finite value (if any) of `r` at `∞` or on `S`, together
with the finite critical values of `r`. -/
noncomputable def badValues (r : ComplexRatMap) (S : Finset (OnePoint ℂ)) : Finset ℂ :=
  (r.finite_badValueSet S).toFinset

@[simp] theorem mem_badValues_iff (r : ComplexRatMap) (S : Finset (OnePoint ℂ)) (a : ℂ) :
    a ∈ r.badValues S ↔
      (r.eval ∞ = (a : OnePoint ℂ) ∨ ∃ z ∈ S, r.eval z = (a : OnePoint ℂ)) ∨
        ∃ z ∈ r.wronskian.rootSet ℂ, r.num.eval z / r.den.eval z = a := by
  simp [badValues, Set.mem_union]

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, $\infty$ does not lie in $r^{-1}(a)$. -/
theorem infty_notMem_fiberFinset_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) :
    (∞ : OnePoint ℂ) ∉ r.fiberFinset (a : OnePoint ℂ) := by
  rw [r.mem_fiberFinset_iff hr]
  exact fun hinf ↦ ha (by rw [mem_badValues_iff]; exact Or.inl (Or.inl hinf))

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, `(r.num - C a * r.den).natDegree = r.deg`. -/
theorem natDegree_sub_C_mul_eq_deg_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) :
    (r.num - C a * r.den).natDegree = r.deg := by
  have hinf := r.infty_notMem_fiberFinset_of_notMem_badValues hr ha
  rw [mem_fiberFinset_iff_pos, r.fiberMult_infty hr, fiberPoly_coe, not_lt, Nat.le_zero] at hinf
  have hle := r.natDegree_fiberPoly_le_deg (a : OnePoint ℂ)
  rw [fiberPoly_coe] at hle; omega

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, the polynomial `r.num - C a * r.den` is separable. -/
theorem separable_sub_C_mul_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) :
    (r.num - C a * r.den).Separable := by
  rw [separable_def, isCoprime_iff_no_common_root]
  rintro z ⟨hz0, hzd⟩
  rw [eval_sub, eval_mul, eval_C, sub_eq_zero] at hz0
  rw [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, sub_eq_zero] at hzd
  have hden : r.den.eval z ≠ 0 := fun hd0 ↦ by
    rw [hd0, mul_zero] at hz0; exact r.not_both_eval_eq_zero z ⟨hz0, hd0⟩
  have hw0 : r.wronskian.eval z = 0 := by
    rw [wronskian_def, eval_sub, eval_mul, eval_mul, hz0, hzd]; ring
  have hz_mem : z ∈ r.wronskian.rootSet ℂ := by
    rw [mem_rootSet_of_ne (r.wronskian_ne_zero hr), aeval_def, eval₂_eq_eval_map]; simpa using hw0
  exact ha (by rw [mem_badValues_iff]; exact Or.inr ⟨z, hz_mem, (div_eq_iff hden).mpr hz0⟩)

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, every point in `r.fiberFinset (a : OnePoint ℂ)` has
multiplicity `1`. -/
theorem fiberMult_eq_one_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) {z : OnePoint ℂ}
    (hz : z ∈ r.fiberFinset (a : OnePoint ℂ)) : r.fiberMult (a : OnePoint ℂ) z = 1 := by
  have hpos : 0 < r.fiberMult (a : OnePoint ℂ) z := (r.mem_fiberFinset_iff_pos _ _).mp hz
  induction z using OnePoint.rec with
  | infty => exact (r.infty_notMem_fiberFinset_of_notMem_badValues hr ha hz).elim
  | coe x =>
    have hle : r.fiberMult (a : OnePoint ℂ) (x : OnePoint ℂ) ≤ 1 := by
      rw [fiberMult_coe, fiberPoly_coe]
      exact rootMultiplicity_le_one_of_separable (r.separable_sub_C_mul_of_notMem_badValues hr ha) x
    omega

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, `(r.fiberFinset (a : OnePoint ℂ)).card = r.deg`. -/
theorem card_fiberFinset_eq_deg_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) :
    (r.fiberFinset (a : OnePoint ℂ)).card = r.deg := by
  rw [← r.sum_fiberMult_eq_deg hr (a : OnePoint ℂ), Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun z hz ↦ (r.fiberMult_eq_one_of_notMem_badValues hr ha hz).symm

/-- For `a ∉ r.badValues S` and `1 ≤ r.deg`, `S` and `r.fiberFinset (a : OnePoint ℂ)` are
disjoint. -/
theorem disjoint_fiberFinset_of_notMem_badValues {r : ComplexRatMap} (hr : 1 ≤ r.deg)
    {S : Finset (OnePoint ℂ)} {a : ℂ} (ha : a ∉ r.badValues S) :
    Disjoint S (r.fiberFinset (a : OnePoint ℂ)) := by
  rw [Finset.disjoint_left]
  intro z hzS hzf; rw [r.mem_fiberFinset_iff hr] at hzf
  exact ha (by rw [mem_badValues_iff]; exact Or.inl (Or.inr ⟨z, hzS, hzf⟩))

/-- For a nonconstant reduced complex rational map (`1 ≤ r.deg`), only finitely many values
`a : OnePoint ℂ` admit a multiple root in $r^{-1}(a)$. -/
theorem finite_multiple_values {r : ComplexRatMap} (hr : 1 ≤ r.deg) :
    {a : OnePoint ℂ | ∃ z ∈ r.fiberFinset a, 1 < r.fiberMult a z}.Finite := by
  refine (((r.badValues ∅).finite_toSet.image (fun w : ℂ ↦ (w : OnePoint ℂ))).union
    (Set.finite_singleton (∞ : OnePoint ℂ))).subset fun a ⟨z, hz, hmult⟩ ↦ ?_
  induction a using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe w =>
    left; refine ⟨w, ?_, rfl⟩
    by_contra hw
    have h1 := r.fiberMult_eq_one_of_notMem_badValues hr hw hz; omega

/-- Given a base point `a₀ : ℂ`, `η > 0`, and a finite exceptional set `B : Finset ℂ`, there
exists `a ∉ B` with `‖a - a₀‖ < η`. -/
theorem exists_norm_sub_lt_and_notMem (a₀ : ℂ) {η : ℝ} (hη : 0 < η) (B : Finset ℂ) :
    ∃ a : ℂ, ‖a - a₀‖ < η ∧ a ∉ B := by
  let f : ℕ → ℂ := fun k ↦ a₀ + ((η / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun j k hjk ↦ by
    have h2 : η / ((j : ℝ) + 2) = η / ((k : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel hjk)
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hj.ne' hk.ne', mul_eq_mul_left_iff] at h2
    rcases h2 with h2 | h0
    · exact Nat.cast_injective (by linarith : (j : ℝ) = k)
    · linarith
  obtain ⟨k, -, hk⟩ := (Set.infinite_univ.sdiff (B.finite_toSet.preimage hf_inj.injOn)).nonempty
  refine ⟨f k, ?_, hk⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  simp only [f, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hη hpos)]
  exact (div_le_div_of_nonneg_left hη.le (by norm_num) hk2).trans_lt (half_lt_self hη)

/-- Up to an arbitrarily small perturbation of $a_0 \in \mathbb{C}$, all solutions of $r(z) = a$
are finite, simple, and equal in number to `r.deg`. -/
theorem exists_perturbed_simple_fiber {r : ComplexRatMap} (hr : 1 ≤ r.deg) (a₀ : ℂ)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℂ, ‖a - a₀‖ < η ∧ (r.num - C a * r.den).Separable ∧
      (r.fiberFinset (a : OnePoint ℂ)).card = r.deg ∧
      (∞ : OnePoint ℂ) ∉ r.fiberFinset (a : OnePoint ℂ) ∧
      ∀ z ∈ r.fiberFinset (a : OnePoint ℂ), r.fiberMult (a : OnePoint ℂ) z = 1 := by
  obtain ⟨a, haη, haB⟩ := exists_norm_sub_lt_and_notMem a₀ hη (r.badValues ∅)
  exact ⟨a, haη, r.separable_sub_C_mul_of_notMem_badValues hr haB,
    r.card_fiberFinset_eq_deg_of_notMem_badValues hr haB,
    r.infty_notMem_fiberFinset_of_notMem_badValues hr haB,
    fun z hz ↦ r.fiberMult_eq_one_of_notMem_badValues hr haB hz⟩

/-- For a nonconstant rational map (`1 ≤ r.deg`), the number of zeros counted with multiplicity
equals the number of poles counted with multiplicity. -/
theorem sum_zero_fiberMult_eq_sum_pole_fiberMult {r : ComplexRatMap} (hr : 1 ≤ r.deg) :
    ∑ z ∈ r.fiberFinset ((0 : ℂ) : OnePoint ℂ), r.fiberMult ((0 : ℂ) : OnePoint ℂ) z =
      ∑ z ∈ r.poleFinset, r.fiberMult ∞ z := by
  rw [r.sum_fiberMult_eq_deg hr, r.sum_pole_fiberMult_eq_deg]

/-- The poles of `r` are all simple if and only if `r` has `r.deg` distinct poles. -/
theorem hasSimplePoles_iff_card_poleFinset_eq_deg (r : ComplexRatMap) :
    r.HasSimplePoles ↔ r.poleFinset.card = r.deg := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [← r.sum_pole_fiberMult_eq_deg, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun z hz ↦ (h z hz).symm
  · by_contra hne
    have hpos : 0 < r.fiberMult ∞ z := by rwa [← mem_fiberFinset_iff_pos, ← poleFinset_def]
    have hgt : 1 < r.fiberMult ∞ z := by omega
    have hlt : ∑ w ∈ r.poleFinset, 1 < ∑ w ∈ r.poleFinset, r.fiberMult ∞ w :=
      Finset.sum_lt_sum (fun w hw ↦ (r.mem_fiberFinset_iff_pos ∞ w).mp hw) ⟨z, hz, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, r.sum_pole_fiberMult_eq_deg] at hlt; omega

/-- Given nonconstant complex rational maps `r` and `t`, a point `w : OnePoint ℂ`, and `η > 0`, an
arbitrarily small perturbation `a` of `a₀` makes the solution sets of `t(z) = w` and `r(z) = a`
disjoint. -/
theorem exists_perturbed_disjoint_fiber {r t : ComplexRatMap} (hr : 1 ≤ r.deg) (ht : 1 ≤ t.deg)
    (w : OnePoint ℂ) (a₀ : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℂ, ‖a - a₀‖ < η ∧ Disjoint (t.fiberFinset w) (r.fiberFinset (a : OnePoint ℂ)) ∧
      ∀ z : OnePoint ℂ, ¬(t.eval z = w ∧ r.eval z = (a : OnePoint ℂ)) := by
  obtain ⟨a, haη, haB⟩ := exists_norm_sub_lt_and_notMem a₀ hη (r.badValues (t.fiberFinset w))
  have hdisj := r.disjoint_fiberFinset_of_notMem_badValues hr haB
  refine ⟨a, haη, hdisj, fun z ⟨htz, hrz⟩ ↦ Finset.disjoint_left.mp hdisj
    ((t.mem_fiberFinset_iff ht).mpr htz) ((r.mem_fiberFinset_iff hr).mpr hrz)⟩

/-- Superlevel set $\Omega(r, T) = \{z \in \overline{\mathbb{C}} \setminus r^{-1}(\infty) :
|r(z)| > T\}$ of a reduced complex rational map. -/
noncomputable def omegaSet (r : ComplexRatMap) (T : ℝ) : Set (OnePoint ℂ) :=
  {z | z ∉ (r.poleFinset : Set (OnePoint ℂ)) ∧ ∃ w : ℂ, r.eval z = (w : OnePoint ℂ) ∧ T < ‖w‖}

/-- Union of the poles of `r` and $\Omega(r, T)$. -/
noncomputable def omegaSetWithPoles (r : ComplexRatMap) (T : ℝ) : Set (OnePoint ℂ) :=
  (r.poleFinset : Set (OnePoint ℂ)) ∪ r.omegaSet T

/-- Defining characterization of `omegaSet`. -/
@[simp, grind =] theorem mem_omegaSet_iff (r : ComplexRatMap) (T : ℝ) (z : OnePoint ℂ) :
    z ∈ r.omegaSet T ↔
      z ∉ (r.poleFinset : Set (OnePoint ℂ)) ∧ ∃ w : ℂ, r.eval z = (w : OnePoint ℂ) ∧ T < ‖w‖ := by
  rfl

/-- Defining characterization of `omegaSetWithPoles`. -/
@[simp, grind =] theorem mem_omegaSetWithPoles_iff (r : ComplexRatMap) (T : ℝ) (z : OnePoint ℂ) :
    z ∈ r.omegaSetWithPoles T ↔ z ∈ r.poleFinset ∨ z ∈ r.omegaSet T := by rfl

end ComplexRatMap

end Papers.arxiv_2211_05046
