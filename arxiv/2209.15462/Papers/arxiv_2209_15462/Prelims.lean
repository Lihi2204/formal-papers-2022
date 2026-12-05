module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Edelman, Avigayil Helman,
   "Asymptotically periodic points, bifurcations, and transition to chaos in fractional
   difference maps", arXiv:2209.15462 (v1), https://arxiv.org/abs/2209.15462. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Preliminaries on Generalized Fractional Difference Maps

This module formalizes the Section 2 operator, kernel, and initial-value-problem preliminaries
of Edelman and Helman (`arXiv:2209.15462v1`): the forward difference operator, the sequence
spaces $\mathbb{D}^i(\mathbb{N}_1)$, falling factorials $t^{(\alpha)}$ and $h$-falling
factorials $t^{(\alpha)}_h$, the Gamma-ratio power asymptotic
$\lim_{t\to\infty} \Gamma(t+1)/(\Gamma(t+1-\alpha)t^\alpha) = 1$, the Caputo
falling-factorial kernel $U_\alpha(n)$ together with a direct proof that $U_\alpha \in
\mathbb{D}^0(\mathbb{N}_1)$ for $0 < \alpha < 1$, and the generalized universal $\alpha$-family
of maps together with its equivalence with the Caputo $h$-difference initial value problem.

## Main declarations

* `Papers.arxiv_2209_15462.forwardDiff`: forward difference operator $\Delta f(n) = f(n+1)-f(n)$.
* `Papers.arxiv_2209_15462.MemDDeltaSpace`: sequence space $\mathbb{D}^i(\mathbb{N}_1)$.
* `Papers.arxiv_2209_15462.fallingFactorial`, `Papers.arxiv_2209_15462.hFallingFactorial`:
  real falling factorial $t^{(\alpha)}$ and $h$-falling factorial $t^{(\alpha)}_h$.
* `Papers.arxiv_2209_15462.tendsto_gamma_ratio_rpow`: Gamma-ratio asymptotic limit.
* `Papers.arxiv_2209_15462.caputoKernel`, `Papers.arxiv_2209_15462.caputoKernel_memDDeltaSpace`:
  Caputo kernel $U_\alpha(n)$ and membership in $\mathbb{D}^0(\mathbb{N}_1)$.
* `Papers.arxiv_2209_15462.univAlphaOrbit`, `Papers.arxiv_2209_15462.caputoHDiff`,
  `Papers.arxiv_2209_15462.caputoHDiff_eq_iff_univAlphaOrbit`: generalized universal
  $\alpha$-maps and equivalence with the Caputo $h$-difference initial value problem.

## Source correspondence

* `PerPointLetCorr.tex` (`arXiv:2209.15462v1`, Section 2):
  - Eq.: `gZero`, `univAlphaOrbit`.
  - Eq.: `MemDDeltaSpace`.
  - Eq.: `forwardDiff`.
  - Eqs.: `hForwardDiff`, `caputoHDiff`,
    `caputoHDiff_eq_iff_univAlphaOrbit`.
  - Eq.: `caputoKernel`, `caputoKernel_memDDeltaSpace`.
  - Eq.: `fallingFactorial`.
  - Eq.: `tendsto_gamma_ratio_rpow`.
  - Eq.: `hFallingFactorial`.

## Formalization Notes

None for Section 2 definitions and identities (for $0 < \alpha < 1$, the Caputo $h$-difference
grid for $(_0\Delta^\alpha_{h,*} x)(t)$ is $t = (k + 1 - \alpha)h$ so that
$t + (\alpha - 1)h = k h \in h\mathbb{N}$).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2209_15462

/-! ### Forward difference operator and spaces $\mathbb{D}^i(\mathbb{N}_1)$ -/

/-- Forward difference operator `\Delta f(n) = f(n + 1) - f(n)` on real sequences. -/
def forwardDiff (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - f n

theorem forwardDiff_def (f : ℕ → ℝ) : forwardDiff f = fun n ↦ f (n + 1) - f n := by rfl

@[simp]
theorem forwardDiff_apply (f : ℕ → ℝ) (n : ℕ) : forwardDiff f n = f (n + 1) - f n := by rfl

/-- Sequence space `\mathbb{D}^i(\mathbb{N}_1)`: sequences `f : ℕ → ℝ` whose `i`-th forward
difference has divergent partial sums on `ℕ₁ = {1, 2, ...}` (`|∑_{k=1}^M Δ^i f(k)| → ∞`) and
whose `(i + 1)`-th forward difference is absolutely summable on `ℕ₁`. -/
def MemDDeltaSpace (i : ℕ) (f : ℕ → ℝ) : Prop :=
  Tendsto (fun M : ℕ ↦ |∑ k ∈ Finset.Icc 1 M, forwardDiff^[i] f k|) atTop atTop ∧
    Summable fun k : ℕ ↦ |forwardDiff^[i + 1] f (k + 1)|

theorem memDDeltaSpace_iff (i : ℕ) (f : ℕ → ℝ) :
    MemDDeltaSpace i f ↔
      Tendsto (fun M : ℕ ↦ |∑ k ∈ Finset.Icc 1 M, forwardDiff^[i] f k|) atTop atTop ∧
        Summable fun k : ℕ ↦ |forwardDiff^[i + 1] f (k + 1)| := by rfl

/-- Unboundedness of partial sums in `\mathbb{D}^i(\mathbb{N}_1)`: for every `N : ℕ`, there
exists `M` with `N < |∑ k ∈ Finset.Icc 1 M, Δ^i f(k)|`. -/
theorem MemDDeltaSpace.exists_abs_sum_gt {i : ℕ} {f : ℕ → ℝ} (hf : MemDDeltaSpace i f) (N : ℕ) :
    ∃ M : ℕ, (N : ℝ) < |∑ k ∈ Finset.Icc 1 M, forwardDiff^[i] f k| :=
  ((Filter.tendsto_atTop.mp hf.1 ((N : ℝ) + 1)).exists).imp fun _ hM ↦ by linarith

/-! ### Falling factorials and Gamma-ratio power asymptotic -/

/-- Real falling factorial `t^{(\alpha)} = \Gamma(t + 1) / \Gamma(t + 1 - \alpha)`. -/
noncomputable def fallingFactorial (t α : ℝ) : ℝ := Real.Gamma (t + 1) / Real.Gamma (t + 1 - α)

theorem fallingFactorial_def (t α : ℝ) :
    fallingFactorial t α = Real.Gamma (t + 1) / Real.Gamma (t + 1 - α) := by rfl

@[simp]
theorem fallingFactorial_apply (t α : ℝ) :
    fallingFactorial t α = Real.Gamma (t + 1) / Real.Gamma (t + 1 - α) := by rfl

/-- Real `h`-falling factorial
`t^{(\alpha)}_h = h^\alpha \Gamma(t / h + 1) / \Gamma(t / h + 1 - \alpha)`. -/
noncomputable def hFallingFactorial (h t α : ℝ) : ℝ :=
  h ^ α * Real.Gamma (t / h + 1) / Real.Gamma (t / h + 1 - α)

theorem hFallingFactorial_def (h t α : ℝ) :
    hFallingFactorial h t α = h ^ α * Real.Gamma (t / h + 1) / Real.Gamma (t / h + 1 - α) := by
  rfl

/-- Relation between the `h`-falling factorial and the unit-step falling factorial:
`t^{(\alpha)}_h = h^\alpha (t / h)^{(\alpha)}`. -/
theorem hFallingFactorial_eq_rpow_mul_fallingFactorial (h t α : ℝ) :
    hFallingFactorial h t α = h ^ α * fallingFactorial (t / h) α := by
  simp only [hFallingFactorial_def, fallingFactorial_def, mul_div_assoc]

/-- Asymptotic power equivalence of the Gamma ratio for every `α : ℝ`:
`\lim_{t \to \infty} \Gamma(t + 1) / (\Gamma(t + 1 - \alpha) t^\alpha) = 1`. -/
theorem tendsto_gamma_ratio_rpow (α : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α))
      atTop (𝓝 1) := by
  obtain ⟨R, _, C, hCpos, hbound⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
      (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (1 : ℂ) ((1 - α : ℝ) : ℂ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (max R (C / ε))
  refine ⟨max (T : ℝ) 1, fun t ht ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := (le_max_right (T : ℝ) 1).trans ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hRT : R < (T : ℝ) := (le_max_left R (C / ε)).trans_lt hT
  have hRt : R ≤ t := hRT.le.trans ((le_max_left (T : ℝ) 1).trans ht)
  have hCT : C / ε < (T : ℝ) := (le_max_right R (C / ε)).trans_lt hT
  have hCt : C / ε < t := hCT.trans_le ((le_max_left (T : ℝ) 1).trans ht)
  have hs_arg : |(t : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg htpos.le, abs_zero]
    linarith [Real.pi_pos]
  have hs_norm : R ≤ ‖(t : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg htpos.le] using hRt
  have hC_bound := hbound (t : ℂ) hs_arg hs_norm
  have hcast :
      Complex.Gamma ((t : ℂ) + 1) /
          (Complex.Gamma ((t : ℂ) + ((1 - α : ℝ) : ℂ)) *
            (t : ℂ) ^ ((1 : ℂ) - ((1 - α : ℝ) : ℂ))) =
        ((Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α) : ℝ) : ℂ) := by
    have hexp : (1 : ℂ) - ((1 - α : ℝ) : ℂ) = (α : ℂ) := by push_cast; ring
    have hadd : (t : ℂ) + ((1 - α : ℝ) : ℂ) = ((t + 1 - α : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, hadd, ← Complex.ofReal_cpow htpos.le,
      show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg htpos.le] at hC_bound
  rw [Real.dist_eq]
  calc
    |Real.Gamma (t + 1) / (Real.Gamma (t + 1 - α) * t ^ α) - 1| ≤ C / t := hC_bound
    _ < ε := (div_lt_iff₀ htpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hCt)

/-! ### Caputo falling-factorial kernel $U_\alpha$ and membership in $\mathbb{D}^0(\mathbb{N}_1)$ -/

/-- Caputo fractional difference kernel `U_\alpha(n)`: `0` for `n ≤ 0`, and
`(n + \alpha - 2)^{(\alpha - 1)}` for `n ≥ 1`. -/
noncomputable def caputoKernel (α : ℝ) (n : ℤ) : ℝ :=
  if n ≤ 0 then 0 else fallingFactorial ((n : ℝ) + α - 2) (α - 1)

@[simp]
theorem caputoKernel_nonpos (α : ℝ) {n : ℤ} (hn : n ≤ 0) : caputoKernel α n = 0 := by
  simp [caputoKernel, hn]

/-- Evaluation of `caputoKernel α n` on positive natural numbers `n ≥ 1`. -/
theorem caputoKernel_pos_nat (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    caputoKernel α (n : ℤ) = fallingFactorial ((n : ℝ) + α - 2) (α - 1) := by
  rw [caputoKernel]
  split_ifs with h
  · exfalso; omega
  · simp

/-- Exact Gamma-quotient expression for `U_\alpha(n + 1)` (`n : ℕ`):
`U_\alpha(n + 1) = \Gamma(n + \alpha) / \Gamma(n + 1)`. -/
theorem caputoKernel_nat_succ (α : ℝ) (n : ℕ) :
    caputoKernel α ((n + 1 : ℕ) : ℤ) = Real.Gamma ((n : ℝ) + α) / Real.Gamma ((n : ℝ) + 1) := by
  rw [caputoKernel_pos_nat α (Nat.succ_pos n), fallingFactorial_def]
  congr 2 <;> push_cast <;> ring

@[simp]
theorem caputoKernel_one (α : ℝ) : caputoKernel α 1 = Real.Gamma α := by
  have h := caputoKernel_nat_succ α 0
  simpa using h

/-- Specialization of `U_\alpha(n)` at `α = 1`: `U_1(0) = 0` and `U_1(n) = 1` for `n ≥ 1`. -/
theorem caputoKernel_one_nat (n : ℕ) :
    caputoKernel 1 (n : ℤ) = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero m, ite_false]
    rw [caputoKernel_nat_succ]
    have hpos : 0 < Real.Gamma ((m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact div_self hpos.ne'

/-- Positivity of `U_\alpha(n)` for `0 < α` and `n ≥ 1`. -/
theorem caputoKernel_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    0 < caputoKernel α (n : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [caputoKernel_nat_succ]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- Nonnegativity of `U_\alpha(n)` on `ℕ` for `0 < α`. -/
theorem caputoKernel_nonneg {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 ≤ caputoKernel α (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (caputoKernel_pos hα hn).le

/-- Recurrence `U_\alpha(n + 1) = ((n - 1 + α) / n) * U_\alpha(n)` for `0 < α` and `n ≥ 1`. -/
theorem caputoKernel_succ_div {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    caputoKernel α ((n + 1 : ℕ) : ℤ) =
      (((n : ℝ) - 1 + α) / (n : ℝ)) * caputoKernel α (n : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [caputoKernel_nat_succ, caputoKernel_nat_succ]
  have hm1 : (m : ℝ) + α ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((m + 1 : ℕ) : ℝ) + α = ((m : ℝ) + α) + 1 by push_cast; ring]
  rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring]
  rw [Real.Gamma_add_one hm1, Real.Gamma_add_one hm2]
  push_cast
  field_simp
  ring

/-- Strict monotonicity (decreasing) of `n ↦ U_\alpha(n)` on `n ≥ 1` for `0 < α < 1`. -/
theorem caputoKernel_strictAntiOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun n : ℕ ↦ caputoKernel α (n : ℤ)) (Set.Ici 1) := by
  refine strictAntiOn_of_add_one_lt Set.ordConnected_Ici fun n _ hn _ ↦ ?_
  rw [caputoKernel_succ_div hα0 hn]
  have hpos := caputoKernel_pos hα0 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : ((n : ℝ) - 1 + α) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
  simpa using mul_lt_mul_of_pos_right hlt hpos

/-- Harmonic lower bound `α Γ(α) / (n - 1) ≤ U_\alpha(n)` for `0 < α` and `n ≥ 2`. -/
theorem caputoKernel_ge_inv_of_ge_two {α : ℝ} (hα0 : 0 < α) :
    ∀ {n : ℕ}, 2 ≤ n → α * Real.Gamma α / ((n : ℝ) - 1) ≤ caputoKernel α (n : ℤ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : caputoKernel α ((2 : ℕ) : ℤ) = α * Real.Gamma α := by
      have hdiv := caputoKernel_succ_div hα0 (n := 1) le_rfl
      norm_num at hdiv
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, hdiv]
    rw [h2]
    norm_num
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans (by omega) hk
    rw [caputoKernel_succ_div hα0 hk1]
    have hnum : (k : ℝ) - 1 ≤ (k : ℝ) - 1 + α := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hUpos := caputoKernel_pos hα0 hk1
    calc
      α * Real.Gamma α / (((k + 1 : ℕ) : ℝ) - 1)
          = ((k : ℝ) - 1) / (k : ℝ) * (α * Real.Gamma α / ((k : ℝ) - 1)) := by
            push_cast; field_simp [hk_pos.ne', hkm1_pos.ne']; ring
      _ ≤ ((k : ℝ) - 1) / (k : ℝ) * caputoKernel α (k : ℤ) := by
            gcongr
      _ ≤ ((k : ℝ) - 1 + α) / (k : ℝ) * caputoKernel α (k : ℤ) := by
            gcongr

/-- Vanishing limit `U_\alpha(n) → 0` as `n → ∞` for `0 < α < 1`. -/
theorem tendsto_caputoKernel_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ caputoKernel α (n : ℤ)) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦
      Real.Gamma (((n : ℝ) + α - 1) + 1) /
        (Real.Gamma (((n : ℝ) + α - 1) + 1 - (α - 1)) * ((n : ℝ) + α - 1) ^ (α - 1)))
      atTop (𝓝 1) := by
    have ht := (tendsto_gamma_ratio_rpow (α - 1)).comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := α - 1)))
    refine ht.congr fun n ↦ ?_
    simp [Function.comp_apply, sub_eq_add_neg, add_assoc]
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + α - 1) ^ (α - 1)) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)
    refine (ht.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := α - 1)))).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    simp only [Function.comp_apply]
    congr 1 <;> ring
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.Gamma (((n : ℝ) + α - 1) + 1) /
        (Real.Gamma (((n : ℝ) + α - 1) + 1 - (α - 1)) * ((n : ℝ) + α - 1) ^ (α - 1))) *
      ((n : ℝ) + α - 1) ^ (α - 1)) atTop (𝓝 (1 * 0)) := hratio.mul hpow
  rw [mul_zero] at hprod
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < (n : ℝ) + α - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hpow_ne : ((n : ℝ) + α - 1) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hadd : ((n : ℝ) + α - 1) + 1 = (n : ℝ) + α := by ring
  have hsub : (n : ℝ) + α - (α - 1) = (n : ℝ) + 1 := by ring
  rw [hadd, hsub, ← div_div, div_mul_cancel₀ _ hpow_ne, caputoKernel_nat_succ]

/-- For `0 < α < 1`, the Caputo kernel `n ↦ U_\alpha(n)` belongs to `\mathbb{D}^0(\mathbb{N}_1)`. -/
theorem caputoKernel_memDDeltaSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MemDDeltaSpace 0 (fun n : ℕ ↦ caputoKernel α (n : ℤ)) := by
  rw [memDDeltaSpace_iff]
  constructor
  · have hlower : ∀ M : ℕ,
        α * Real.Gamma α * (∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹) ≤
          |∑ k ∈ Finset.Icc 1 M, forwardDiff^[0] (fun n : ℕ ↦ caputoKernel α (n : ℤ)) k| := by
      intro M
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 M, caputoKernel α (k : ℤ) :=
        Finset.sum_nonneg fun k hk ↦ (caputoKernel_pos hα0 (Finset.mem_Icc.mp hk).1).le
      simp only [Function.iterate_zero, id_eq, abs_of_nonneg hnonneg, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp only [Nat.cast_one, inv_one, mul_one, caputoKernel_one]
        nlinarith [Real.Gamma_pos_of_pos hα0]
      · have hk2' : 2 ≤ k := hk2
        have hkm1_le : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
        have hkm1_pos : 0 < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2'
          linarith
        calc
          α * Real.Gamma α * (k : ℝ)⁻¹
              ≤ α * Real.Gamma α / ((k : ℝ) - 1) := by
                rw [← div_eq_mul_inv]
                gcongr
          _ ≤ caputoKernel α (k : ℤ) := caputoKernel_ge_inv_of_ge_two hα0 hk2'
    have hharm : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹) atTop atTop := by
      refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun M ↦ ?_
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; push_cast; rw [one_div]
    have hconst_pos : 0 < α * Real.Gamma α := mul_pos hα0 (Real.Gamma_pos_of_pos hα0)
    have hscaled : Tendsto (fun M : ℕ ↦ α * Real.Gamma α * ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹)
        atTop atTop := Tendsto.const_mul_atTop hconst_pos hharm
    exact tendsto_atTop_mono hlower hscaled
  · refine summable_of_sum_range_le (c := Real.Gamma α) (fun _ ↦ abs_nonneg _) fun M ↦ ?_
    have hneg : ∀ k : ℕ, forwardDiff^[1] (fun n : ℕ ↦ caputoKernel α (n : ℤ)) (k + 1) =
        caputoKernel α ((k + 2 : ℕ) : ℤ) - caputoKernel α ((k + 1 : ℕ) : ℤ) := fun k ↦ by
      change caputoKernel α ((k + 1 + 1 : ℕ) : ℤ) - caputoKernel α ((k + 1 : ℕ) : ℤ) = _
      rw [show k + 1 + 1 = k + 2 by omega]
    have hstep : ∀ k : ℕ, |forwardDiff^[1] (fun n : ℕ ↦ caputoKernel α (n : ℤ)) (k + 1)| =
        caputoKernel α ((k + 1 : ℕ) : ℤ) - caputoKernel α ((k + 2 : ℕ) : ℤ) := fun k ↦ by
      rw [hneg k, abs_of_nonpos]
      · ring
      · have hlt := caputoKernel_strictAntiOn hα0 hα1 (Set.mem_Ici.mpr (by omega : 1 ≤ k + 1))
          (Set.mem_Ici.mpr (by omega : 1 ≤ k + 2)) (by omega)
        linarith
    simp_rw [hstep]
    have htel : ∑ k ∈ Finset.range M,
        (caputoKernel α ((k + 1 : ℕ) : ℤ) - caputoKernel α ((k + 2 : ℕ) : ℤ)) =
        caputoKernel α ((1 : ℕ) : ℤ) - caputoKernel α ((M + 1 : ℕ) : ℤ) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel]
    have hpos_tail := (caputoKernel_pos hα0 (by omega : 1 ≤ M + 1)).le
    have h1 : caputoKernel α ((1 : ℕ) : ℤ) = Real.Gamma α := by simp
    linarith

/-! ### Generalized universal $\alpha$-family and Caputo $h$-difference IVP equivalence -/

/-- Normalized forcing term `G^0(x) = h^\alpha G(x) / \Gamma(\alpha)`. -/
noncomputable def gZero (G : ℝ → ℝ) (h α x : ℝ) : ℝ := h ^ α * G x / Real.Gamma α

theorem gZero_def (G : ℝ → ℝ) (h α x : ℝ) :
    gZero G h α x = h ^ α * G x / Real.Gamma α := by rfl

@[simp]
theorem gZero_apply (G : ℝ → ℝ) (h α x : ℝ) :
    gZero G h α x = h ^ α * G x / Real.Gamma α := by rfl

/-- Orbit of the generalized universal `\alpha`-family of maps:
`x_n = x_0 - \sum_{k=0}^{n-1} G^0(x_k) U(n - k)`. -/
noncomputable def univAlphaOrbit (G : ℝ → ℝ) (U : ℕ → ℝ) (h α x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
      x₀ - (Finset.range (n + 1)).attach.sum fun ⟨k, hk⟩ ↦
        have : k < n + 1 := Finset.mem_range.mp hk
        gZero G h α (univAlphaOrbit G U h α x₀ k) * U (n + 1 - k)

@[simp]
theorem univAlphaOrbit_zero (G : ℝ → ℝ) (U : ℕ → ℝ) (h α x₀ : ℝ) :
    univAlphaOrbit G U h α x₀ 0 = x₀ := by
  simp [univAlphaOrbit]

theorem univAlphaOrbit_apply (G : ℝ → ℝ) (U : ℕ → ℝ) (h α x₀ : ℝ) (n : ℕ) :
    univAlphaOrbit G U h α x₀ n =
      x₀ - ∑ k ∈ Finset.range n,
        gZero G h α (univAlphaOrbit G U h α x₀ k) * U (n - k) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [univAlphaOrbit]
    congr 1
    exact Finset.sum_attach (Finset.range (m + 1)) fun k ↦
      gZero G h α (univAlphaOrbit G U h α x₀ k) * U (m + 1 - k)

/-- Forward `h`-difference `(\Delta_h x)(k h) = (x_{k+1} - x_k) / h`. -/
noncomputable def hForwardDiff (h : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ := (x (k + 1) - x k) / h

theorem hForwardDiff_apply (h : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    hForwardDiff h x k = (x (k + 1) - x k) / h := by rfl

/-- Discrete Caputo `h`-fractional difference `(_0 \Delta^\alpha_{h,*} x)((k + 1 - \alpha)h)`
for `0 < \alpha < 1` (`m = \lceil \alpha \rceil = 1`). -/
noncomputable def caputoHDiff (h α : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (h / Real.Gamma (1 - α)) *
    ∑ r ∈ Finset.range (k + 1),
      hFallingFactorial h (((k - r : ℕ) : ℝ) * h - α * h) (-α) * hForwardDiff h x r

theorem caputoHDiff_def (h α : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    caputoHDiff h α x k =
      (h / Real.Gamma (1 - α)) *
        ∑ r ∈ Finset.range (k + 1),
          hFallingFactorial h (((k - r : ℕ) : ℝ) * h - α * h) (-α) * hForwardDiff h x r := by rfl

private lemma gamma_sub_div_eq_neg_one_pow_mul_ringChoose (a : ℝ) (ha : ∀ m : ℕ, (m : ℝ) + a ≠ 0)
    (m : ℕ) :
    Real.Gamma ((m : ℝ) + a) / (Real.Gamma a * Real.Gamma ((m : ℝ) + 1)) =
      (-1 : ℝ) ^ m * Ring.choose (-a) m := by
  have hGamma_a : Real.Gamma a ≠ 0 := by
    intro h0
    rcases (Real.Gamma_eq_zero_iff a).mp h0 with ⟨k, hk⟩
    have hcontra := ha k
    rw [hk, add_neg_cancel] at hcontra
    exact hcontra rfl
  induction m with
  | zero =>
    simp [Real.Gamma_one, hGamma_a]
  | succ m ih =>
    have hstep_Gamma :
        Real.Gamma (((m + 1 : ℕ) : ℝ) + a) / (Real.Gamma a * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1)) =
          (((m : ℝ) + a) / ((m : ℝ) + 1)) *
            (Real.Gamma ((m : ℝ) + a) / (Real.Gamma a * Real.Gamma ((m : ℝ) + 1))) := by
      have hm1 : (m : ℝ) + a ≠ 0 := ha m
      have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((m + 1 : ℕ) : ℝ) + a = ((m : ℝ) + a) + 1 by push_cast; ring]
      rw [show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring]
      rw [Real.Gamma_add_one hm1, Real.Gamma_add_one hm2]
      field_simp [hGamma_a]
    have hstep_choose :
        Ring.choose (-a) (m + 1) = (-a - (m : ℝ)) / ((m : ℝ) + 1) * Ring.choose (-a) m := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-a) (m + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-a) m
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, h2, Nat.factorial_succ,
        nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
      simp only [pow_one, pow_zero] at h1
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
      exact mul_left_cancel₀ hfac (by linear_combination -h1)
    rw [hstep_Gamma, ih, hstep_choose, pow_succ]
    ring

private lemma ringChoose_neg_one (M : ℕ) : Ring.choose (-1 : ℝ) M = (-1 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hstep := Ring.choose_succ_succ (-1 : ℝ) m
    rw [neg_add_cancel, Ring.choose_zero_succ] at hstep
    have heq : Ring.choose (-1 : ℝ) (m + 1) = -Ring.choose (-1 : ℝ) m := by linarith
    rw [heq, ih, pow_succ]
    ring

private lemma caputo_kernel_hDiff_convolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1),
        (caputoKernel α ((M - j + 1 : ℕ) : ℤ) / Real.Gamma α) *
          (Real.Gamma ((j : ℝ) + 1 - α) / (Real.Gamma (1 - α) * Real.Gamma ((j : ℝ) + 1))) = 1 := by
  have h1 : ∀ k : ℕ, caputoKernel α ((k + 1 : ℕ) : ℤ) / Real.Gamma α =
      (-1 : ℝ) ^ k * Ring.choose (-α) k := fun k ↦ by
    rw [caputoKernel_nat_succ, div_div, mul_comm (Real.Gamma ((k : ℝ) + 1))]
    exact gamma_sub_div_eq_neg_one_pow_mul_ringChoose α (fun m ↦ by positivity) k
  have h2 : ∀ j : ℕ,
      Real.Gamma ((j : ℝ) + 1 - α) / (Real.Gamma (1 - α) * Real.Gamma ((j : ℝ) + 1)) =
        (-1 : ℝ) ^ j * Ring.choose (α - 1) j := fun j ↦ by
    have ha : ∀ m : ℕ, (m : ℝ) + (1 - α) ≠ 0 := fun m ↦ by
      have : 0 < 1 - α := by linarith
      positivity
    simpa [sub_eq_add_neg, add_assoc, neg_sub] using
      gamma_sub_div_eq_neg_one_pow_mul_ringChoose (1 - α) ha j
  have hterm : ∀ j ∈ Finset.range (M + 1),
      (caputoKernel α ((M - j + 1 : ℕ) : ℤ) / Real.Gamma α) *
          (Real.Gamma ((j : ℝ) + 1 - α) / (Real.Gamma (1 - α) * Real.Gamma ((j : ℝ) + 1))) =
        (-1 : ℝ) ^ M * (Ring.choose (-α) (M - j) * Ring.choose (α - 1) j) := by
    intro j hj
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [h1 (M - j), h2 j]
    have hpow : (-1 : ℝ) ^ (M - j) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hjM]
    calc
      ((-1 : ℝ) ^ (M - j) * Ring.choose (-α) (M - j)) * ((-1 : ℝ) ^ j * Ring.choose (α - 1) j)
          = ((-1 : ℝ) ^ (M - j) * (-1 : ℝ) ^ j) *
              (Ring.choose (-α) (M - j) * Ring.choose (α - 1) j) := by
            ring
      _ = (-1 : ℝ) ^ M * (Ring.choose (-α) (M - j) * Ring.choose (α - 1) j) := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hanti : ∑ j ∈ Finset.range (M + 1), Ring.choose (-α) (M - j) * Ring.choose (α - 1) j =
      Ring.choose (-α + (α - 1)) M := by
    rw [Ring.add_choose_eq M (Commute.all (-α) (α - 1))]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose (-α) a * Ring.choose (α - 1) b) M]
    rw [← Finset.sum_range_reflect
      (fun a ↦ Ring.choose (-α) a * Ring.choose (α - 1) (M - a)) (M + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : M + 1 - 1 - j = M - j := by omega
    rw [hsub, Nat.sub_sub_self hjM]
  rw [hanti, show -α + (α - 1) = (-1 : ℝ) by ring, ringChoose_neg_one, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

/-- **Discrete fundamental theorem of Caputo fractional difference calculus**: for `0 < α < 1` and
`h > 0`, every sequence `x : ℕ → ℝ` satisfies
`x n = x 0 + ∑ k ∈ range n, (h^\alpha * (_0 \Delta^\alpha_{h,*} x)((k+1-\alpha)h) / \Gamma(\alpha))
* U_\alpha(n - k)`. -/
theorem discrete_caputo_fundamental {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h)
    (x : ℕ → ℝ) (n : ℕ) :
    x n = x 0 + ∑ k ∈ Finset.range n,
      (h ^ α * caputoHDiff h α x k / Real.Gamma α) * caputoKernel α ((n - k : ℕ) : ℤ) := by
  have hterm_cap : ∀ k r : ℕ, r ≤ k →
      (h / Real.Gamma (1 - α)) *
          (hFallingFactorial h (((k - r : ℕ) : ℝ) * h - α * h) (-α) * hForwardDiff h x r) =
        h ^ (-α) *
          (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
            (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) *
          (x (r + 1) - x r) := by
    intro k r _
    rw [hFallingFactorial_def, hForwardDiff_apply]
    have hdiv : (((k - r : ℕ) : ℝ) * h - α * h) / h = ((k - r : ℕ) : ℝ) - α := by
      field_simp [hh.ne']
    rw [hdiv]
    have harg1 : ((k - r : ℕ) : ℝ) - α + 1 = ((k - r : ℕ) : ℝ) + 1 - α := by ring
    have harg2 : ((k - r : ℕ) : ℝ) + 1 - α - -α = ((k - r : ℕ) : ℝ) + 1 := by ring
    rw [harg1, harg2]
    field_simp [hh.ne']
  have hcap_expand : ∀ k : ℕ,
      h ^ α * caputoHDiff h α x k / Real.Gamma α =
        ∑ r ∈ Finset.range (k + 1),
          (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
            (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) *
          (x (r + 1) - x r) / Real.Gamma α := by
    intro k
    rw [caputoHDiff, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hterm_cap k r hrk]
    have hpow : h ^ α * h ^ (-α) = 1 := by
      rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
    calc
      h ^ α * (h ^ (-α) * (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
          (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) * (x (r + 1) - x r)) /
          Real.Gamma α
          = (h ^ α * h ^ (-α)) *
              ((Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
                (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) *
              (x (r + 1) - x r)) / Real.Gamma α := by ring
      _ = _ := by rw [hpow, one_mul]
  simp_rw [hcap_expand]
  have hswap :
      ∑ k ∈ Finset.range n,
          (∑ r ∈ Finset.range (k + 1),
            (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
              (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) *
            (x (r + 1) - x r) / Real.Gamma α) *
          caputoKernel α ((n - k : ℕ) : ℤ) =
        ∑ r ∈ Finset.range n, (x (r + 1) - x r) *
          ∑ k ∈ Finset.Ico r n,
            (caputoKernel α ((n - k : ℕ) : ℤ) / Real.Gamma α) *
              (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
                (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    have hsigma :
        ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (k + 1)),
            (Real.Gamma (((p.1 - p.2 : ℕ) : ℝ) + 1 - α) /
              (Real.Gamma (1 - α) * Real.Gamma (((p.1 - p.2 : ℕ) : ℝ) + 1))) *
              (x (p.2 + 1) - x p.2) / Real.Gamma α *
              caputoKernel α ((n - p.1 : ℕ) : ℤ) =
          ∑ p ∈ (Finset.range n).sigma (fun r ↦ Finset.Ico r n),
            (x (p.1 + 1) - x p.1) *
              ((caputoKernel α ((n - p.2 : ℕ) : ℤ) / Real.Gamma α) *
                (Real.Gamma (((p.2 - p.1 : ℕ) : ℝ) + 1 - α) /
                  (Real.Gamma (1 - α) * Real.Gamma (((p.2 - p.1 : ℕ) : ℝ) + 1)))) := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, r⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ h
        cases h; rfl
      · intro ⟨r, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
        exact ⟨⟨k, r⟩, by simp [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
      · intro ⟨k, r⟩ _
        ring
    rw [hsigma]
    symm
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' (Finset.range n) (fun r ↦ Finset.Ico r n) fun r k ↦
      (x (r + 1) - x r) *
        (caputoKernel α ((n - k : ℕ) : ℤ) / Real.Gamma α *
          (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
            (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))))
  rw [hswap]
  have hinner : ∀ r ∈ Finset.range n,
      ∑ k ∈ Finset.Ico r n,
          (caputoKernel α ((n - k : ℕ) : ℤ) / Real.Gamma α) *
            (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
              (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) = 1 := by
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    have hshift :
        ∑ k ∈ Finset.Ico r n,
            (caputoKernel α ((n - k : ℕ) : ℤ) / Real.Gamma α) *
              (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
                (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) =
          ∑ j ∈ Finset.range ((n - 1 - r) + 1),
            (caputoKernel α (((n - 1 - r) - j + 1 : ℕ) : ℤ) / Real.Gamma α) *
              (Real.Gamma ((j : ℝ) + 1 - α) /
                (Real.Gamma (1 - α) * Real.Gamma ((j : ℝ) + 1))) := by
      refine Finset.sum_bij (fun k _ ↦ k - r) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨r + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have heq1 : n - k = n - 1 - r - (k - r) + 1 := by omega
        rw [heq1]
    rw [hshift]
    exact caputo_kernel_hDiff_convolution hα0 hα1 (n - 1 - r)
  have htel : ∑ r ∈ Finset.range n, (x (r + 1) - x r) *
      ∑ k ∈ Finset.Ico r n,
        (caputoKernel α ((n - k : ℕ) : ℤ) / Real.Gamma α) *
          (Real.Gamma (((k - r : ℕ) : ℝ) + 1 - α) /
            (Real.Gamma (1 - α) * Real.Gamma (((k - r : ℕ) : ℝ) + 1))) = x n - x 0 := by
    calc
      _ = ∑ r ∈ Finset.range n, (x (r + 1) - x r) := by
          refine Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr, mul_one]
      _ = x n - x 0 := Finset.sum_range_sub x n
  rw [htel]
  ring

/-- **Equivalence of the Caputo `h`-difference IVP and the universal `\alpha`-map**:
for `0 < α < 1`, `h > 0`, and `G : ℝ → ℝ`, a sequence `x : ℕ → ℝ` satisfies
`(_0 \Delta^\alpha_{h,*} x)((k + 1 - \alpha)h) = -G(x_k)` with `x_0 = x₀` if and only if
`x = univAlphaOrbit G (fun n ↦ caputoKernel α n) h α x₀`. -/
theorem caputoHDiff_eq_iff_univAlphaOrbit {α h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h)
    (G : ℝ → ℝ) (x : ℕ → ℝ) (x₀ : ℝ) :
    ((∀ k : ℕ, caputoHDiff h α x k = -G (x k)) ∧ x 0 = x₀) ↔
      x = univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ := by
  constructor
  · rintro ⟨heq, hx0⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [discrete_caputo_fundamental hα0 hα1 hh x n, hx0, univAlphaOrbit_apply]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [heq k, ih k hkn, gZero_apply]
      ring
  · rintro rfl
    refine ⟨fun k ↦ ?_, univAlphaOrbit_zero G _ h α x₀⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h1 := discrete_caputo_fundamental hα0 hα1 hh
        (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) (k + 1)
      have h2 := univAlphaOrbit_apply G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ (k + 1)
      rw [univAlphaOrbit_zero] at h1
      have hdiff :
          (∑ j ∈ Finset.range (k + 1),
            (h ^ α * caputoHDiff h α
              (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) j / Real.Gamma α +
              gZero G h α (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ j)) *
            caputoKernel α ((k + 1 - j : ℕ) : ℤ)) = 0 := by
        have heq_sums :
            ∑ j ∈ Finset.range (k + 1),
              (h ^ α * caputoHDiff h α
                (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) j / Real.Gamma α) *
                caputoKernel α ((k + 1 - j : ℕ) : ℤ) =
            -∑ j ∈ Finset.range (k + 1),
              gZero G h α (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ j) *
                caputoKernel α ((k + 1 - j : ℕ) : ℤ) := by
          linarith
        simp_rw [add_mul, Finset.sum_add_distrib, heq_sums, neg_add_cancel]
      rw [Finset.sum_range_succ] at hdiff
      have hprefix :
          ∑ j ∈ Finset.range k,
            (h ^ α * caputoHDiff h α
              (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) j / Real.Gamma α +
              gZero G h α (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ j)) *
            caputoKernel α ((k + 1 - j : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [ih j hjk, gZero_apply]
        have h0 : h ^ α * -G (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ j) /
            Real.Gamma α +
            h ^ α * G (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ j) /
            Real.Gamma α = 0 := by ring
        rw [h0, zero_mul]
      rw [hprefix, zero_add, show k + 1 - k = 1 by omega, Nat.cast_one, caputoKernel_one] at hdiff
      have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
      have hh_ne : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh α).ne'
      rcases mul_eq_zero.mp hdiff with hzero | hcontra
      · rw [gZero_apply] at hzero
        have hnum : h ^ α * (caputoHDiff h α
            (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) k +
            G (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ k)) / Real.Gamma α = 0 := by
          rw [← hzero]; ring
        have hmul0 : h ^ α * (caputoHDiff h α
            (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀) k +
            G (univAlphaOrbit G (fun n ↦ caputoKernel α (n : ℤ)) h α x₀ k)) = 0 :=
          (div_eq_zero_iff.mp hnum).resolve_right hG_ne
        have hadd0 := (mul_eq_zero.mp hmul0).resolve_left hh_ne
        linarith
      · exact absurd hcontra hG_ne


end Papers.arxiv_2209_15462
