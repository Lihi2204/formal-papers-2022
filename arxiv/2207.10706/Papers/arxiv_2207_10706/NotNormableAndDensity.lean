module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Fabius
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_10706.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_10706.FrechetSpace

/-!
# Non-Normability and Compactly Supported Density in $\mathcal{S}(\mathbb{R}_+)$

This module proves that the positive-real Schwartz space $\mathcal{S}(\mathbb{R}_+)$ is not a
normable topological vector space over $\mathbb{R}$ and that the subspace of functions with
compact support in $(0, \infty)$ is dense in $\mathcal{S}(\mathbb{R}_+)$.

## Main declarations

* `Papers.arxiv_2207_10706.superBump`, `Papers.arxiv_2207_10706.contDiff_superBump`,
  `Papers.arxiv_2207_10706.tsupport_superBump`, `Papers.arxiv_2207_10706.deriv_superBump`,
  `Papers.arxiv_2207_10706.iteratedDeriv_superBump_eq`,
  `Papers.arxiv_2207_10706.abs_iteratedDeriv_superBump_le`,
  `Papers.arxiv_2207_10706.superBumpNode`,
  `Papers.arxiv_2207_10706.iteratedDeriv_superBump_node`: the symmetric smooth Rvachev–Fabius
  bump function $\eta$ supported on $[-1, 1]$, its delay-differential equation, Arias de Reyna's
  iterated-derivative formula, its disjoint-support derivative bound, and its peak nodes $t_\beta$.
* `Papers.arxiv_2207_10706.superBumpShifted`,
  `Papers.arxiv_2207_10706.not_isNormableSpace`: proof that `SchwartzPos` is not normable.
* `Papers.arxiv_2207_10706.smoothUnitStep`, `Papers.arxiv_2207_10706.cutoffSeq`,
  `Papers.arxiv_2207_10706.tsupport_cutoffSeq`,
  `Papers.arxiv_2207_10706.cutoffSeq_eq_one_of_mem_Icc`,
  `Papers.arxiv_2207_10706.abs_iteratedDeriv_cutoffSeq_le`: smooth cutoff sequence $(\theta_n)$
  supported in $[1/n, n + 1]$, identically $1$ on $[2/n, n]$, with uniform derivative bounds.
* `Papers.arxiv_2207_10706.mulCutoff`, `Papers.arxiv_2207_10706.tendsto_mulCutoff_cutoffSeq`,
  `Papers.arxiv_2207_10706.dense_hasCompactPosSupport`: approximation of arbitrary elements of
  `SchwartzPos` by $\theta_n \cdot f$ and density of compactly supported functions in `SchwartzPos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, lines 231–437):

* Section 2 (`\label{existenceofsuperfunction}`,
  lines 233–269): `Papers.arxiv_2207_10706.superBump`,
  `Papers.arxiv_2207_10706.contDiff_superBump`, `Papers.arxiv_2207_10706.tsupport_superBump`,
  `Papers.arxiv_2207_10706.superBump_zero`, `Papers.arxiv_2207_10706.deriv_superBump`,
  `Papers.arxiv_2207_10706.iteratedDeriv_superBump_eq`,
  `Papers.arxiv_2207_10706.abs_iteratedDeriv_superBump_le`,
  `Papers.arxiv_2207_10706.superBumpNode`,
  `Papers.arxiv_2207_10706.iteratedDeriv_superBump_node`.
* Section 2 (`\label{Schwartzspacenotnormable}`, lines 273–341):
  `Papers.arxiv_2207_10706.superBumpShifted`, `Papers.arxiv_2207_10706.not_isNormableSpace`.
* Section 2 (`\label{sequencethetan}`, lines 348–378):
  `Papers.arxiv_2207_10706.smoothUnitStep`, `Papers.arxiv_2207_10706.cutoffSeq`,
  `Papers.arxiv_2207_10706.tsupport_cutoffSeq`,
  `Papers.arxiv_2207_10706.cutoffSeq_eq_one_of_mem_Icc`,
  `Papers.arxiv_2207_10706.abs_iteratedDeriv_cutoffSeq_le`.
* Section 2 (`\label{densesubsetinSchwartz}`, lines 382–436):
  `Papers.arxiv_2207_10706.mulCutoff`, `Papers.arxiv_2207_10706.tendsto_mulCutoff_cutoffSeq`,
  `Papers.arxiv_2207_10706.dense_hasCompactPosSupport`.

## Formalization Notes

* In Section 2, Lemma `\label{existenceofsuperfunction}` (lines 252 and 264), the recurrence
  relating $t_\beta$ and $t_{\beta+1}$ is written as $t_{\beta+1} := 2 t_\beta + 1$ with
  $t_1 := -1/2$, whereas the inductive step requires $2 t_{\beta+1} + 1 = t_\beta$, i.e.,
  $t_{\beta+1} = (t_\beta - 1)/2 = -1 + 2^{-(\beta+1)}$. With $t_{\beta+1} = 2 t_\beta + 1$,
  $t_2 = 0$ gives $\eta^{(2)}(0) = 0 \ne 2^{\binom{3}{2}}$ (recorded in
  `Papers.arxiv_2207_10706.iteratedDeriv_two_superBump_zero`), and $t_\beta \ge 1$ for
  $\beta \ge 3$ leaves the support $(-1, 1)$. `Papers.arxiv_2207_10706.superBumpNode` uses
  the corrected recurrence $t_{\beta+1} = (t_\beta - 1)/2$.
* In Section 2, Theorem `\label{Schwartzspacenotnormable}` (line 313), the weight factor
  $x^\alpha$ on the support $[m^{-1/(\beta_n+1)}, 3 m^{-1/(\beta_n+1)}]$ of $f_m$ is bounded by
  $3^{|\alpha|}$, which does not hold when $\alpha < 0$ and $m^{1/(\beta_n+1)} > 3$ (where
  $x^\alpha \le m^{|\alpha|/(\beta_n+1)}$; witnessed by
  `Papers.arxiv_2207_10706.erratum_support_zpow_bound_counterexample`).
  `Papers.arxiv_2207_10706.not_isNormableSpace` includes the factor
  $m^{-|\alpha|_{\max}/(\beta_n+1)}$ in the scaling of $f_m$ and evaluates the unbounded seminorm
  at order $\beta_n + |\alpha|_{\max} + 2$.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal Topology

/-! ### Smooth symmetric Fabius bump on `[-1, 1]` -/

/-- Symmetric smooth Rvachev–Fabius bump function $\eta$ supported on $[-1, 1]$, defined from
`Real.fabius` by $\eta(t) = \mathrm{fabius}(t + 1)$ for $t \le 0$ and
$\eta(t) = \mathrm{fabius}(1 - t)$ for $t > 0$. -/
@[expose]
noncomputable def superBump : ℝ → ℝ :=
  fun t ↦ if t ≤ 0 then Real.fabius (t + 1) else Real.fabius (1 - t)

/-- Unapplied defining equation for `Papers.arxiv_2207_10706.superBump`. -/
theorem superBump_def :
    superBump = fun t ↦ if t ≤ 0 then Real.fabius (t + 1) else Real.fabius (1 - t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.superBump`. -/
theorem superBump_apply (t : ℝ) :
    superBump t = if t ≤ 0 then Real.fabius (t + 1) else Real.fabius (1 - t) :=
  rfl

/-- `superBump` is an even function on `ℝ`. -/
theorem superBump_even (t : ℝ) : superBump (-t) = superBump t := by
  simp only [superBump_apply]
  split_ifs with h1 h2 h3
  · have ht0 : t = 0 := by linarith
    subst ht0; ring_nf
  · ring_nf
  · ring_nf
  · exfalso; linarith

/-- On `(-∞, 1)`, `superBump t` agrees with `Real.fabius (t + 1)`. -/
theorem superBump_eq_fabius_one_add {t : ℝ} (ht : t < 1) :
    superBump t = Real.fabius (t + 1) := by
  rw [superBump_apply]
  split_ifs with ht0
  · rfl
  · push Not at ht0
    have h := Real.fabius_one_add (x := t) ⟨ht0.le, ht.le⟩
    rw [show 1 + t = t + 1 by ring] at h
    exact h.symm

/-- On `(-1, ∞)`, `superBump t` agrees with `Real.fabius (1 - t)`. -/
theorem superBump_eq_fabius_one_sub {t : ℝ} (ht : -1 < t) :
    superBump t = Real.fabius (1 - t) := by
  rw [← superBump_even, superBump_eq_fabius_one_add (by linarith)]
  ring_nf

/-- `superBump` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_superBump : ContDiff ℝ (⊤ : ℕ∞) superBump := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t 1 with ht | ht
  · have hev : superBump =ᶠ[𝓝 t] fun s : ℝ ↦ Real.fabius (s + 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact superBump_eq_fabius_one_add hs
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.fabius (s + 1)) t :=
      (Real.contDiff_fabius.comp (contDiff_id.add contDiff_const)).contDiffAt
    exact hd.congr_of_eventuallyEq hev
  · have hev : superBump =ᶠ[𝓝 t] fun s : ℝ ↦ Real.fabius (1 - s) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
      exact superBump_eq_fabius_one_sub hs
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.fabius (1 - s)) t :=
      (Real.contDiff_fabius.comp (contDiff_const.sub contDiff_id)).contDiffAt
    exact hd.congr_of_eventuallyEq hev

/-- `superBump` is everywhere nonnegative on `ℝ`. -/
theorem superBump_nonneg (t : ℝ) : 0 ≤ superBump t := by
  rw [superBump_apply]
  split_ifs with ht0
  · rcases le_or_gt (t + 1) 0 with h1 | h1
    · rw [Real.fabius_of_nonpos h1]
    · exact Real.fabius_nonneg_of_mem_Icc ⟨h1.le, by linarith⟩
  · push Not at ht0
    rcases le_or_gt (1 - t) 0 with h1 | h1
    · rw [Real.fabius_of_nonpos h1]
    · exact Real.fabius_nonneg_of_mem_Icc ⟨h1.le, by linarith⟩

/-- `superBump` is bounded above by `1` everywhere on `ℝ`. -/
theorem superBump_le_one (t : ℝ) : superBump t ≤ 1 := by
  rw [superBump_apply]
  split_ifs with ht0
  · rcases le_or_gt (t + 1) 0 with h1 | h1
    · rw [Real.fabius_of_nonpos h1]; exact zero_le_one
    · exact Real.fabius_le_one_of_mem_Icc ⟨h1.le, by linarith⟩
  · push Not at ht0
    rcases le_or_gt (1 - t) 0 with h1 | h1
    · rw [Real.fabius_of_nonpos h1]; exact zero_le_one
    · exact Real.fabius_le_one_of_mem_Icc ⟨h1.le, by linarith⟩

/-- `superBump` vanishes identically outside the open interval `(-1, 1)`. -/
theorem superBump_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (-1 : ℝ) 1) :
    superBump t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rw [superBump_apply]
  split_ifs with ht0
  · exact Real.fabius_of_nonpos (by rcases ht with hle | hge <;> linarith)
  · exact Real.fabius_of_nonpos (by rcases ht with hle | hge <;> linarith)

/-- `superBump` is strictly positive on the open interval `(-1, 1)`. -/
theorem superBump_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < superBump t := by
  rw [superBump_apply]
  split_ifs with ht0
  · exact Real.fabius_pos_of_mem_Ioc ⟨by linarith [ht.1], by linarith⟩
  · push Not at ht0
    exact Real.fabius_pos_of_mem_Ioc ⟨by linarith [ht.2], by linarith⟩

/-- The topological support of `superBump` is `[-1, 1]`. -/
theorem tsupport_superBump : tsupport superBump = Set.Icc (-1 : ℝ) 1 := by
  have hsupp : Function.support superBump = Set.Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [Function.mem_support, ne_eq]
    exact ⟨fun h ↦ by by_contra hnot; exact h (superBump_eq_zero_of_notMem_Ioo hnot),
      fun ht ↦ (superBump_pos_of_mem_Ioo ht).ne'⟩
  rw [tsupport, hsupp, closure_Ioo (by norm_num)]

/-- `superBump` takes the value `1` at `0`. -/
theorem superBump_zero : superBump 0 = 1 := by
  simp [superBump_apply]

private theorem hasDerivAt_superBump_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt superBump (2 * (superBump (2 * t + 1) - superBump (2 * t - 1))) t := by
  have hev : superBump =ᶠ[𝓝 t] fun s : ℝ ↦ Real.fabius (s + 1) := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : t < 1)] with s hs
    exact superBump_eq_fabius_one_add hs
  have hd : HasDerivAt (fun s : ℝ ↦ Real.fabius (s + 1)) (2 * Real.fabius (2 * (t + 1))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_fabius (t + 1)).comp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hneg1 : superBump (2 * t - 1) = 0 :=
    superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]
  rw [hneg1, sub_zero]
  rcases ht.eq_or_lt with rfl | hlt
  · have h1 : superBump (2 * (0 : ℝ) + 1) = 0 :=
      superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]
    have hf2 : Real.fabius (2 * ((0 : ℝ) + 1)) = 0 := by
      have h := Real.fabius_one_add_eq_one_sub (x := 1) (right_mem_Icc.mpr zero_le_one)
      rw [show 2 * ((0 : ℝ) + 1) = 1 + 1 by ring, h]
      norm_num
    rw [h1, hf2]
  · rw [superBump_eq_fabius_one_add (by linarith : 2 * t + 1 < 1),
      show 2 * t + 1 + 1 = 2 * (t + 1) by ring]

/-- `superBump` satisfies the delay-differential equation
$\eta'(t) = 2(\eta(2t + 1) - \eta(2t - 1))$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_superBump (t : ℝ) :
    HasDerivAt superBump (2 * (superBump (2 * t + 1) - superBump (2 * t - 1))) t := by
  rcases le_or_gt t 0 with ht | ht
  · exact hasDerivAt_superBump_of_nonpos ht
  · have hd := (hasDerivAt_superBump_of_nonpos (by linarith : -t ≤ 0)).comp t (hasDerivAt_neg t)
    change HasDerivAt (fun s : ℝ ↦ superBump (-s)) _ t at hd
    rw [show (fun s : ℝ ↦ superBump (-s)) = superBump from funext superBump_even] at hd
    refine hd.congr_deriv ?_
    have h1 : 2 * -t + 1 = -(2 * t - 1) := by ring
    have h2 : 2 * -t - 1 = -(2 * t + 1) := by ring
    rw [h1, h2, superBump_even, superBump_even]
    ring

/-- Explicit derivative formula for `superBump`. -/
theorem deriv_superBump (t : ℝ) :
    deriv superBump t = 2 * (superBump (2 * t + 1) - superBump (2 * t - 1)) :=
  (hasDerivAt_superBump t).deriv

private theorem contDiff_iteratedDeriv_superBump (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k superBump) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using contDiff_superBump
  | succ k ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    exact (contDiff_succ_iff_deriv.mp ((contDiff_infty.mp ih) (n + 1))).2.2

private theorem digits_two_sum_two_mul (l : ℕ) :
    (Nat.digits 2 (2 * l)).sum = (Nat.digits 2 l).sum := by
  cases l with
  | zero => simp
  | succ l =>
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
      Nat.mul_div_right _ (by norm_num)]
    simp

private theorem digits_two_sum_two_mul_add_one (l : ℕ) :
    (Nat.digits 2 (2 * l + 1)).sum = (Nat.digits 2 l).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have hmod : (2 * l + 1) % 2 = 1 := by omega
  have hdiv : (2 * l + 1) / 2 = l := by omega
  rw [hmod, hdiv, List.sum_cons]
  ring

private theorem sum_range_two_pow_even_odd (k : ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ Finset.range (2 ^ k + 1), (g (2 * l) + g (2 * l + 1))) =
      ∑ m ∈ Finset.range (2 ^ (k + 1) + 2), g m := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) + 1 = (2 ^ k + 1) + 2 ^ k := by
      rw [pow_succ]; ring
    have hsplit2 : 2 ^ (k + 2) + 2 = (2 ^ (k + 1) + 2) + 2 ^ (k + 1) := by
      rw [pow_succ (2 : ℕ) (k + 1)]; ring
    rw [hsplit, Finset.sum_range_add, ih]
    conv_rhs => rw [hsplit2, Finset.sum_range_add]
    congr 1
    have hlen : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    suffices htail : ∀ N : ℕ,
        (∑ l ∈ Finset.range N, (g (2 * (2 ^ k + 1 + l)) + g (2 * (2 ^ k + 1 + l) + 1))) =
          ∑ m ∈ Finset.range (2 * N), g (2 * 2 ^ k + 2 + m) by
      rw [hlen]
      exact htail (2 ^ k)
    intro N
    induction N with
    | zero => simp
    | succ N ihN =>
      have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [Finset.sum_range_succ, ihN, h2, Finset.sum_range_succ, Finset.sum_range_succ]
      have ha : 2 * (2 ^ k + 1 + N) = 2 * 2 ^ k + 2 + 2 * N := by omega
      have hb : 2 * 2 ^ k + 2 + 2 * N + 1 = 2 * 2 ^ k + 2 + (2 * N + 1) := by omega
      rw [ha, hb]
      ring

private theorem choose_succ_succ_two (k : ℕ) :
    Nat.choose (k + 2) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Arias de Reyna's explicit formula for the $\beta$-th iterated derivative of `superBump` on
$[-1, 1]$ for all $\beta \ge 1$. -/
theorem iteratedDeriv_superBump_eq {β : ℕ} (hβ : 1 ≤ β) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDeriv β superBump t =
      (2 : ℝ) ^ (Nat.choose (β + 1) 2) *
        ∑ l ∈ Finset.range (2 ^ β + 1),
          (-1 : ℝ) ^ (Nat.digits 2 l).sum *
            superBump ((2 : ℝ) ^ β * t + (2 : ℝ) ^ β - 2 * (l : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  clear hβ
  revert t ht
  induction k with
  | zero =>
    intro t ht
    rw [iteratedDeriv_one, deriv_superBump]
    have hd0 : (Nat.digits 2 0).sum = 0 := by
      rw [digits_two_sum_two_mul 0]; simp
    have hd1 : (Nat.digits 2 1).sum = 1 := by
      rw [digits_two_sum_two_mul_add_one 0, hd0]
    have hd2 : (Nat.digits 2 2).sum = 1 := by
      rw [digits_two_sum_two_mul 1, hd1]
    have hzero2 : superBump ((2 : ℝ) ^ 1 * t + (2 : ℝ) ^ 1 - 2 * (2 : ℝ) - 1) = 0 :=
      superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [ht.2, h.1]
    rw [show 2 ^ (0 + 1) + 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hd0, hd1, hd2, hzero2]
    norm_num
    ring_nf
  | succ k ih =>
    let rhs : ℕ → ℝ → ℝ := fun m x ↦
      (2 : ℝ) ^ (Nat.choose (m + 1) 2) *
        ∑ l ∈ Finset.range (2 ^ m + 1),
          (-1 : ℝ) ^ (Nat.digits 2 l).sum *
            superBump ((2 : ℝ) ^ m * x + (2 : ℝ) ^ m - 2 * (l : ℝ) - 1)
    have hstep_open : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        iteratedDeriv (k + 2) superBump t = rhs (k + 2) t := by
      intro t ht
      have hev : iteratedDeriv (k + 1) superBump =ᶠ[𝓝 t] rhs (k + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih ⟨hs.1.le, hs.2.le⟩
      have hd_lhs : HasDerivAt (iteratedDeriv (k + 1) superBump)
          (iteratedDeriv (k + 2) superBump t) t := by
        have hdiff : DifferentiableAt ℝ (iteratedDeriv (k + 1) superBump) t :=
          (((contDiff_infty.mp (contDiff_iteratedDeriv_superBump (k + 1))) 1).differentiable
            (by norm_num)).differentiableAt
        rw [iteratedDeriv_succ (n := k + 1)]
        exact hdiff.hasDerivAt
      have hd_term : ∀ l : ℕ, HasDerivAt
          (fun s : ℝ ↦ (-1 : ℝ) ^ (Nat.digits 2 l).sum *
            superBump ((2 : ℝ) ^ (k + 1) * s + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1))
          ((-1 : ℝ) ^ (Nat.digits 2 l).sum *
            ((2 : ℝ) *
              (superBump (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) + 1) -
               superBump (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) - 1)) *
              (2 : ℝ) ^ (k + 1))) t := by
        intro l
        have hlin : HasDerivAt
            (fun s : ℝ ↦ (2 : ℝ) ^ (k + 1) * s + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1)
            ((2 : ℝ) ^ (k + 1)) t := by
          simpa using (((hasDerivAt_id' t).const_mul ((2 : ℝ) ^ (k + 1))).add_const
            ((2 : ℝ) ^ (k + 1))).sub_const (2 * (l : ℝ)) |>.sub_const (1 : ℝ)
        exact ((hasDerivAt_superBump _).comp t hlin).const_mul _
      have hd_rhs : HasDerivAt (rhs (k + 1))
          ((2 : ℝ) ^ (Nat.choose (k + 2) 2) *
            ∑ l ∈ Finset.range (2 ^ (k + 1) + 1),
              (-1 : ℝ) ^ (Nat.digits 2 l).sum *
                ((2 : ℝ) *
                  (superBump
                      (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) + 1) -
                   superBump
                      (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) - 1)) *
                  (2 : ℝ) ^ (k + 1))) t := by
        dsimp only [rhs]
        exact (HasDerivAt.fun_sum fun l _ ↦ hd_term l).const_mul
          ((2 : ℝ) ^ (Nat.choose (k + 1 + 1) 2))
      have heq_deriv := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
      rw [heq_deriv]
      dsimp only [rhs]
      rw [choose_succ_succ_two (k + 1), pow_add (2 : ℝ) (Nat.choose (k + 2) 2) (k + 2)]
      have hfactor :
          (2 : ℝ) ^ (Nat.choose (k + 2) 2) *
            ∑ l ∈ Finset.range (2 ^ (k + 1) + 1),
              (-1 : ℝ) ^ (Nat.digits 2 l).sum *
                ((2 : ℝ) *
                  (superBump
                      (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) + 1) -
                   superBump
                      (2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) - 1)) *
                  (2 : ℝ) ^ (k + 1)) =
          ((2 : ℝ) ^ (Nat.choose (k + 2) 2) * (2 : ℝ) ^ (k + 2)) *
            ∑ l ∈ Finset.range (2 ^ (k + 1) + 1),
              ((-1 : ℝ) ^ (Nat.digits 2 (2 * l)).sum *
                  superBump
                    ((2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) - 2 * ((2 * l : ℕ) : ℝ) - 1) +
                (-1 : ℝ) ^ (Nat.digits 2 (2 * l + 1)).sum *
                  superBump ((2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) -
                    2 * ((2 * l + 1 : ℕ) : ℝ) - 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [digits_two_sum_two_mul l, digits_two_sum_two_mul_add_one l, pow_add _ (k + 1) 1,
          pow_one]
        have harg1 : 2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) + 1 =
            (2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) - 2 * ((2 * l : ℕ) : ℝ) - 1 := by
          rw [pow_succ]; push_cast; ring
        have harg2 : 2 * ((2 : ℝ) ^ (k + 1) * t + (2 : ℝ) ^ (k + 1) - 2 * (l : ℝ) - 1) - 1 =
            (2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) - 2 * ((2 * l + 1 : ℕ) : ℝ) - 1 := by
          rw [pow_succ]; push_cast; ring
        rw [harg1, harg2]
        ring_nf
      rw [hfactor]
      congr 1
      let term : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (Nat.digits 2 m).sum *
        superBump ((2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) - 2 * (m : ℝ) - 1)
      change (∑ l ∈ Finset.range (2 ^ (k + 1) + 1), (term (2 * l) + term (2 * l + 1))) =
        ∑ m ∈ Finset.range (2 ^ (k + 2) + 1), term m
      rw [sum_range_two_pow_even_odd (k + 1) term, Finset.sum_range_succ]
      have hlast : term (2 ^ (k + 2) + 1) = 0 := by
        dsimp only [term]
        have harg : (2 : ℝ) ^ (k + 2) * t + (2 : ℝ) ^ (k + 2) -
            2 * ((2 ^ (k + 2) + 1 : ℕ) : ℝ) - 1 ∉ Set.Ioo (-1 : ℝ) 1 := by
          push_cast
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
          intro hmem
          have hlt1 : (2 : ℝ) ^ (k + 2) * t < (2 : ℝ) ^ (k + 2) * 1 :=
            mul_lt_mul_of_pos_left ht.2 hpow_pos
          linarith [hmem.1]
        rw [superBump_eq_zero_of_notMem_Ioo harg, mul_zero]
      rw [hlast, add_zero]
    have hcont_lhs : Continuous (iteratedDeriv (k + 2) superBump) :=
      (contDiff_iteratedDeriv_superBump (k + 2)).continuous
    have hcont_rhs : Continuous (rhs (k + 2)) := by
      dsimp only [rhs]
      refine continuous_const.mul ?_
      induction Finset.range (2 ^ (k + 2) + 1) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ihs =>
        simp only [Finset.sum_insert ha]
        refine (continuous_const.mul ?_).add ihs
        exact contDiff_superBump.continuous.comp (by fun_prop)
    intro t ht
    have hmem : t ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; exact ht
    exact isClosed_eq hcont_lhs hcont_rhs |>.closure_subset_iff.mpr hstep_open hmem

/-- Uniform bound on all iterated derivatives of `superBump`: for every $\beta \in \mathbb{N}$ and
$t \in \mathbb{R}$, $|\eta^{(\beta)}(t)| \le 2^{\binom{\beta+1}{2}}$. -/
theorem abs_iteratedDeriv_superBump_le (β : ℕ) (t : ℝ) :
    |iteratedDeriv β superBump t| ≤ (2 : ℝ) ^ (Nat.choose (β + 1) 2) := by
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [iteratedDeriv_zero, Nat.choose_eq_zero_of_lt (by norm_num), pow_zero,
      abs_of_nonneg (superBump_nonneg t)]
    exact superBump_le_one t
  · have hβ : 1 ≤ β := Nat.one_le_iff_ne_zero.mpr hβ0
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [iteratedDeriv_superBump_eq hβ ht, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.choose (β + 1) 2))]
      suffices hsum : |∑ l ∈ Finset.range (2 ^ β + 1),
          (-1 : ℝ) ^ (Nat.digits 2 l).sum *
            superBump ((2 : ℝ) ^ β * t + (2 : ℝ) ^ β - 2 * (l : ℝ) - 1)| ≤ 1 by
        exact mul_le_of_le_one_right (by positivity) hsum
      let term : ℕ → ℝ := fun l ↦ (-1 : ℝ) ^ (Nat.digits 2 l).sum *
        superBump ((2 : ℝ) ^ β * t + (2 : ℝ) ^ β - 2 * (l : ℝ) - 1)
      have hterm_le : ∀ l : ℕ, |term l| ≤ 1 := fun l ↦ by
        dsimp only [term]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (superBump_nonneg _)]
        exact superBump_le_one _
      by_cases hex : ∃ l₀ ∈ Finset.range (2 ^ β + 1),
          (2 : ℝ) ^ β * t + (2 : ℝ) ^ β - 2 * (l₀ : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 1
      · obtain ⟨l₀, hl₀, hmem₀⟩ := hex
        have huniq : ∀ l ∈ Finset.range (2 ^ β + 1), l ≠ l₀ → term l = 0 := by
          intro l _ hne
          dsimp only [term]
          have hnot : (2 : ℝ) ^ β * t + (2 : ℝ) ^ β - 2 * (l : ℝ) - 1 ∉ Set.Ioo (-1 : ℝ) 1 := by
            intro hmem
            have hdiff : |(2 : ℝ) * ((l : ℝ) - (l₀ : ℝ))| < 2 := by
              rw [abs_lt]
              constructor <;> linarith [hmem.1, hmem.2, hmem₀.1, hmem₀.2]
            rw [abs_mul, abs_of_pos zero_lt_two] at hdiff
            have habs : |(l : ℝ) - (l₀ : ℝ)| < 1 := by linarith
            rw [abs_lt] at habs
            have h1 : l < l₀ + 1 := by
              exact_mod_cast (by linarith [habs.2] : (l : ℝ) < (l₀ : ℝ) + 1)
            have h2 : l₀ < l + 1 := by
              exact_mod_cast (by linarith [habs.1] : (l₀ : ℝ) < (l : ℝ) + 1)
            exact hne (by omega)
          rw [superBump_eq_zero_of_notMem_Ioo hnot, mul_zero]
        rw [Finset.sum_eq_single l₀ huniq (fun h ↦ absurd hl₀ h)]
        exact hterm_le l₀
      · push Not at hex
        have hall : ∑ l ∈ Finset.range (2 ^ β + 1), term l = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            dsimp only [term]
            rw [superBump_eq_zero_of_notMem_Ioo (hex l hl), mul_zero]
        rw [hall, abs_zero]
        exact zero_le_one
    · have hopen : IsOpen ((Set.Icc (-1 : ℝ) 1)ᶜ) := isClosed_Icc.isOpen_compl
      have hev : superBump =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact superBump_eq_zero_of_notMem_Ioo fun hmem ↦ hs ⟨hmem.1.le, hmem.2.le⟩
      rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero, abs_zero]
      positivity

/-- Peak evaluation nodes $t_{k+1} = -1 + 2^{-(k+1)}$ for `superBump`: `superBumpNode 0 = -1/2`
and `superBumpNode (k + 1) = (superBumpNode k - 1) / 2`. -/
noncomputable def superBumpNode : ℕ → ℝ
  | 0 => -(1 / 2 : ℝ)
  | k + 1 => (superBumpNode k - 1) / 2

/-- Every peak evaluation node lies in `(-1, 0)`. -/
theorem superBumpNode_mem_Ioo (k : ℕ) : superBumpNode k ∈ Set.Ioo (-1 : ℝ) 0 := by
  induction k with
  | zero =>
    simp only [superBumpNode, Set.mem_Ioo]
    constructor <;> norm_num
  | succ k ih =>
    simp only [superBumpNode, Set.mem_Ioo] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

private theorem iteratedDeriv_superBump_of_lt_neg_one (β : ℕ) {t : ℝ} (ht : t < -1) :
    iteratedDeriv β superBump t = 0 := by
  have hev : superBump =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1, show s < -1 from hs]
  rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero]

private theorem iteratedDeriv_succ_superBump (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) superBump t =
      (2 : ℝ) ^ (m + 1) * (iteratedDeriv m superBump (2 * t + 1) -
        iteratedDeriv m superBump (2 * t - 1)) := by
  rw [iteratedDeriv_succ', funext deriv_superBump, iteratedDeriv_const_mul_field]
  have hsub : iteratedDeriv m (fun x : ℝ ↦ superBump (2 * x + 1) - superBump (2 * x - 1)) t =
      iteratedDeriv m (fun x : ℝ ↦ superBump (2 * x + 1)) t -
        iteratedDeriv m (fun x : ℝ ↦ superBump (2 * x - 1)) t :=
    iteratedDeriv_sub
      (((contDiff_superBump.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffAt).of_le (mod_cast le_top))
      (((contDiff_superBump.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).of_le (mod_cast le_top))
  rw [hsub]
  have h1 : iteratedDeriv m (fun x : ℝ ↦ superBump (2 * x + 1)) t =
      (2 : ℝ) ^ m * iteratedDeriv m superBump (2 * t + 1) := by
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (f := fun z : ℝ ↦ superBump (z + 1))
      (n := m) ((contDiff_infty.mp (contDiff_superBump.comp (contDiff_id.add contDiff_const))) m)
      (2 : ℝ)) t
    have hshift : iteratedDeriv m (fun z : ℝ ↦ superBump (z + 1)) (2 * t) =
        iteratedDeriv m superBump (2 * t + 1) := by
      simpa using congrFun (iteratedDeriv_comp_add_const m superBump (1 : ℝ)) (2 * t)
    rw [hcomp, hshift]
  have h2 : iteratedDeriv m (fun x : ℝ ↦ superBump (2 * x - 1)) t =
      (2 : ℝ) ^ m * iteratedDeriv m superBump (2 * t - 1) := by
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (f := fun z : ℝ ↦ superBump (z - 1))
      (n := m) ((contDiff_infty.mp (contDiff_superBump.comp (contDiff_id.sub contDiff_const))) m)
      (2 : ℝ)) t
    have hshift : iteratedDeriv m (fun z : ℝ ↦ superBump (z - 1)) (2 * t) =
        iteratedDeriv m superBump (2 * t - 1) := by
      simpa using congrFun (iteratedDeriv_comp_sub_const m superBump (1 : ℝ)) (2 * t)
    rw [hcomp, hshift]
  rw [h1, h2, pow_succ]
  ring

/-- At the peak node `superBumpNode (β - 1)`, the `β`-th derivative of `superBump` attains
`2 ^ Nat.choose (β + 1) 2`. -/
theorem iteratedDeriv_superBump_node {β : ℕ} (hβ : 1 ≤ β) :
    iteratedDeriv β superBump (superBumpNode (β - 1)) = (2 : ℝ) ^ (Nat.choose (β + 1) 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  clear hβ
  induction k with
  | zero =>
    rw [iteratedDeriv_one, deriv_superBump, superBumpNode]
    have h1 : 2 * -(1 / 2 : ℝ) + 1 = 0 := by ring
    have h2 : superBump (2 * -(1 / 2 : ℝ) - 1) = 0 :=
      superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]
    rw [h1, h2, superBump_zero]
    norm_num
  | succ k ih =>
    change iteratedDeriv (k + 1) superBump (superBumpNode k) =
      (2 : ℝ) ^ (Nat.choose (k + 2) 2) at ih
    change iteratedDeriv (k + 2) superBump (superBumpNode (k + 1)) =
      (2 : ℝ) ^ (Nat.choose (k + 3) 2)
    rw [iteratedDeriv_succ_superBump (k + 1) (superBumpNode (k + 1))]
    have hplus : 2 * superBumpNode (k + 1) + 1 = superBumpNode k := by
      simp only [superBumpNode]; ring
    have hminus : 2 * superBumpNode (k + 1) - 1 < -1 := by
      have hk := (superBumpNode_mem_Ioo k).2
      simp only [superBumpNode]
      linarith
    rw [hplus, iteratedDeriv_superBump_of_lt_neg_one (k + 1) hminus, sub_zero, ih,
      choose_succ_succ_two (k + 1), pow_add]
    ring

/-- Erratum witness for Lemma `\label{existenceofsuperfunction}`: at `t = 0` (the second node
produced by the paper's sign-inverted recurrence $t_{\beta+1} = 2t_\beta + 1$),
`iteratedDeriv 2 superBump 0 = 0`, not $2^{\binom{3}{2}} = 8$. -/
theorem iteratedDeriv_two_superBump_zero : iteratedDeriv 2 superBump 0 = 0 := by
  rw [iteratedDeriv_succ_superBump 1 0, iteratedDeriv_one, deriv_superBump, deriv_superBump]
  have h1 : superBump (2 * (2 * (0 : ℝ) + 1) + 1) = 0 :=
    superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]
  have h2 : superBump (2 * (2 * (0 : ℝ) + 1) - 1) = 0 :=
    superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]
  have h3 : superBump (2 * (2 * (0 : ℝ) - 1) + 1) = 0 :=
    superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]
  have h4 : superBump (2 * (2 * (0 : ℝ) - 1) - 1) = 0 :=
    superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]
  rw [h1, h2, h3, h4]
  ring

/-- Erratum witness for Theorem `\label{Schwartzspacenotnormable}`: for `β = 0`, `m = 4 > 3`, and
`x = 1 / 4` in the scaled support `[m ^ (-1 / (β + 1)), 3 * m ^ (-1 / (β + 1))] = [1 / 4, 3 / 4]`,
one has `x ^ (-1 : ℤ) = 4 > 3 = 3 ^ |(-1 : ℤ)|`, refuting `x ^ α ≤ 3 ^ |α|` for negative `α`. -/
theorem erratum_support_zpow_bound_counterexample :
    ∃ (m x : ℝ), 1 ≤ m ∧ x ∈ Set.Icc (m ^ (-(1 : ℝ))) (3 * m ^ (-(1 : ℝ))) ∧
      ¬ x ^ (-1 : ℤ) ≤ (3 : ℝ) ^ ((-1 : ℤ).natAbs) := by
  refine ⟨4, 1 / 4, by norm_num, ⟨?_, ?_⟩, ?_⟩ <;> norm_num

/-! ### Non-normability of `SchwartzPos` -/

/-- Shifted Rvachev–Fabius bump $f(x) = \eta(x - 2)$ supported on $[1, 3]$, viewed as an element
of `SchwartzPos`. -/
noncomputable def superBumpShifted : SchwartzPos :=
  SchwartzPos.ofCompactSupportOnIoi (fun x : ℝ ↦ superBump (x - 2))
    (contDiff_superBump.comp (contDiff_id.sub contDiff_const)).contDiffOn
    (a := 1) (b := 3) zero_lt_one (by norm_num) fun _ _ hx ↦
      superBump_eq_zero_of_notMem_Ioo fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.superBumpShifted` on all of `ℝ`. -/
theorem superBumpShifted_apply (x : ℝ) : superBumpShifted x = superBump (x - 2) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [superBumpShifted.eq_zero_of_nonpos hx,
      superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]]
  · exact SchwartzPos.ofCompactSupportOnIoi_apply_of_pos _ _ (a := 1) (b := 3)
      zero_lt_one (by norm_num) _ hx

private theorem iteratedDeriv_superBumpShifted (β : ℕ) (x : ℝ) :
    iteratedDeriv β superBumpShifted x = iteratedDeriv β superBump (x - 2) := by
  have heq : (⇑superBumpShifted) = fun t : ℝ ↦ superBump (t - 2) :=
    funext superBumpShifted_apply
  rw [heq]
  simpa using congrFun (iteratedDeriv_comp_sub_const β superBump (2 : ℝ)) x

/-- Theorem `\label{Schwartzspacenotnormable}`: `SchwartzPos` is not a normable space over `ℝ`. -/
theorem not_isNormableSpace : ¬ IsNormableSpace ℝ SchwartzPos := by
  intro hn
  let p : Seminorm ℝ SchwartzPos := hn.seminorm ℝ SchwartzPos
  have hp : WithSeminorms (fun _ : Unit ↦ p) := hn.withSeminorms_seminorm
  have hp_ball_nhds : p.ball 0 1 ∈ 𝓝 (0 : SchwartzPos) := by
    have hmem := hp.hasBasis_zero_ball.mem_of_mem (i := ({()}, 1)) zero_lt_one
    simpa [Finset.sup_singleton] using hmem
  obtain ⟨⟨s, ε⟩, hs_mem, hsub⟩ :=
    withSeminorms_schwartzSeminormFamily.hasBasis_zero_ball.mem_iff.mp hp_ball_nhds
  have hε : 0 < ε := Set.mem_Ioi.mp hs_mem
  let βmax : ℕ := s.sup Prod.snd
  let αmax : ℕ := s.sup (fun k ↦ k.1.natAbs)
  let M : ℝ := ∑ k ∈ s, seminorm k.1 k.2 superBumpShifted
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun k _ ↦ seminorm_nonneg k.1 k.2 superBumpShifted
  let c : ℝ := ε / (M + 1)
  have hc_pos : 0 < c := by positivity
  let βstar : ℕ := βmax + αmax + 2
  let xstar : ℝ := superBumpNode (βstar - 1) + 2
  have hxstar_pos : 0 < xstar := by
    have hnode := (superBumpNode_mem_Ioo (βstar - 1)).1
    dsimp only [xstar]
    linarith
  have hsem_star_pos : 0 < seminorm 0 βstar superBumpShifted := by
    have hval : iteratedDeriv βstar superBumpShifted xstar =
        (2 : ℝ) ^ (Nat.choose (βstar + 1) 2) := by
      rw [iteratedDeriv_superBumpShifted]
      have hsub2 : xstar - 2 = superBumpNode (βstar - 1) := by dsimp only [xstar]; ring
      rw [hsub2]
      exact iteratedDeriv_superBump_node (by omega)
    have hle := le_seminorm 0 βstar superBumpShifted hxstar_pos
    rw [zpow_zero, one_mul, hval,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.choose (βstar + 1) 2))] at hle
    exact lt_of_lt_of_le (by positivity) hle
  let fseq : ℕ → SchwartzPos := fun m ↦
    let rm : ℝ := ((m + 1 : ℕ) : ℝ) ^ (-(1 / ((βmax : ℝ) + 1)))
    have hrm : 0 < rm := Real.rpow_pos_of_pos (by positivity) _
    (c * ((m + 1 : ℕ) : ℝ) ^ (-(((βmax : ℝ) + (αmax : ℝ)) / ((βmax : ℝ) + 1)))) •
      dilate rm hrm superBumpShifted
  have hfseq_in_ball : ∀ m : ℕ, fseq m ∈ p.ball 0 1 := by
    intro m
    refine hsub ?_
    change fseq m ∈ (s.sup schwartzSeminormFamily).ball 0 ε
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun k hk ↦ ?_
    rw [schwartzSeminormFamily_apply]
    dsimp only [fseq]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
      seminorm_dilate k.1 k.2]
    have hpow_comb :
        ((m + 1 : ℕ) : ℝ) ^ (-(((βmax : ℝ) + (αmax : ℝ)) / ((βmax : ℝ) + 1))) *
          (((m + 1 : ℕ) : ℝ) ^ (-(1 / ((βmax : ℝ) + 1)))) ^ (k.1 - (k.2 : ℤ)) =
        ((m + 1 : ℕ) : ℝ) ^
          ((((k.2 : ℝ) - (βmax : ℝ)) + (-(k.1 : ℝ) - (αmax : ℝ))) / ((βmax : ℝ) + 1)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0]
      congr 1
      push_cast
      have hden : (βmax : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    rw [mul_assoc, ← mul_assoc (((m + 1 : ℕ) : ℝ) ^ _), hpow_comb]
    have hk_beta : (k.2 : ℝ) ≤ (βmax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := Prod.snd) hk
    have hk_alpha : -(k.1 : ℝ) ≤ (αmax : ℝ) := by
      have habs : k.1.natAbs ≤ αmax := Finset.le_sup (f := fun j : ℤ × ℕ ↦ j.1.natAbs) hk
      have h3 : (k.1.natAbs : ℝ) ≤ (αmax : ℝ) := by exact_mod_cast habs
      have h1 : -(k.1 : ℝ) ≤ |(k.1 : ℝ)| := neg_le_abs _
      have h2 : |(k.1 : ℝ)| = (k.1.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hexp_nonpos :
        (((k.2 : ℝ) - (βmax : ℝ)) + (-(k.1 : ℝ) - (αmax : ℝ))) / ((βmax : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hpow_le_one :
        ((m + 1 : ℕ) : ℝ) ^
          ((((k.2 : ℝ) - (βmax : ℝ)) + (-(k.1 : ℝ) - (αmax : ℝ))) / ((βmax : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hm1 hexp_nonpos
    have hsem_le_M : seminorm k.1 k.2 superBumpShifted ≤ M :=
      Finset.single_le_sum (fun j _ ↦ seminorm_nonneg j.1 j.2 superBumpShifted) hk
    calc
      c * (((m + 1 : ℕ) : ℝ) ^
          ((((k.2 : ℝ) - (βmax : ℝ)) + (-(k.1 : ℝ) - (αmax : ℝ))) / ((βmax : ℝ) + 1)) *
          seminorm k.1 k.2 superBumpShifted)
          ≤ c * (1 * M) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
            exact (mul_le_mul_of_nonneg_right hpow_le_one (seminorm_nonneg _ _ _)).trans
              (mul_le_mul_of_nonneg_left hsem_le_M zero_le_one)
      _ = ε * (M / (M + 1)) := by dsimp only [c]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (lt_add_one M)) hε
      _ = ε := mul_one ε
  have hvonn : Bornology.IsVonNBounded ℝ (p.ball 0 1) :=
    hp.isVonNBounded_iff_seminorm_bounded.mpr fun _ ↦ ⟨1, zero_lt_one, fun _ hg ↦ by
      simpa [Seminorm.mem_ball_zero] using hg⟩
  obtain ⟨R, _, hR⟩ :=
    withSeminorms_schwartzSeminormFamily.isVonNBounded_iff_seminorm_bounded.mp hvonn (0, βstar)
  have hbdd : ∀ m : ℕ, seminorm 0 βstar (fseq m) < R := fun m ↦ by
    simpa only [schwartzSeminormFamily_apply] using hR (fseq m) (hfseq_in_ball m)
  have htendsto : Tendsto (fun m : ℕ ↦ seminorm 0 βstar (fseq m)) atTop atTop := by
    have heq : (fun m : ℕ ↦ seminorm 0 βstar (fseq m)) =
        fun m : ℕ ↦ (c * seminorm 0 βstar superBumpShifted) *
          ((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / ((βmax : ℝ) + 1)) := by
      ext m
      dsimp only [fseq]
      have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
        seminorm_dilate 0 βstar, ← Real.rpow_intCast, ← Real.rpow_mul hm0.le,
        mul_assoc, ← mul_assoc (((m + 1 : ℕ) : ℝ) ^ _), ← Real.rpow_add hm0]
      have hexp : -(((βmax : ℝ) + (αmax : ℝ)) / ((βmax : ℝ) + 1)) +
          -(1 / ((βmax : ℝ) + 1)) * ((0 : ℤ) - (βstar : ℤ) : ℝ) =
          (2 : ℝ) / ((βmax : ℝ) + 1) := by
        dsimp only [βstar]
        push_cast
        have hden : (βmax : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]
        ring
      simp only [Int.cast_sub, Int.cast_zero, Int.cast_natCast] at hexp ⊢
      rw [hexp]
      ring
    rw [heq]
    have hnat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < (2 : ℝ) / ((βmax : ℝ) + 1))).comp hnat)
      |>.const_mul_atTop (mul_pos hc_pos hsem_star_pos)
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htendsto R).exists
  linarith [hbdd m]

/-! ### Smooth cutoff sequence `cutoffSeq` in `SchwartzPos` -/

/-- Smooth transition function on `ℝ` equal to `0` on `(-∞, 0]`, `Real.fabius x` on `[0, 1]`, and
`1` on `[1, ∞)`, defined as $\int_0^x 2\eta(2t - 1)\,dt$. -/
@[expose]
noncomputable def smoothUnitStep (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, 2 * superBump (2 * t - 1)

/-- Unapplied defining equation for `Papers.arxiv_2207_10706.smoothUnitStep`. -/
theorem smoothUnitStep_def :
    smoothUnitStep = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, 2 * superBump (2 * t - 1) :=
  rfl

private theorem continuous_smoothUnitStepIntegrand :
    Continuous fun t : ℝ ↦ 2 * superBump (2 * t - 1) :=
  continuous_const.mul (contDiff_superBump.continuous.comp
    ((continuous_const.mul continuous_id).sub continuous_const))

/-- `smoothUnitStep` vanishes identically on `(-∞, 0]`. -/
theorem smoothUnitStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothUnitStep x = 0 := by
  dsimp only [smoothUnitStep]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  intro t ht
  rw [Set.uIcc_of_ge hx] at ht
  dsimp only
  rw [superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [ht.2, h.1], mul_zero]

/-- On `(-∞, 1]`, `smoothUnitStep` agrees with `Real.fabius`. -/
theorem smoothUnitStep_eq_fabius {x : ℝ} (hx : x ≤ 1) : smoothUnitStep x = Real.fabius x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothUnitStep_of_nonpos hx0, Real.fabius_of_nonpos hx0]
  · have hhalf : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → smoothUnitStep y = Real.fabius y := by
      intro y hy0 hyhalf
      dsimp only [smoothUnitStep]
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ 2 * Real.fabius (2 * t)) ?_]
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left Real.fabius (two_ne_zero : (2 : ℝ) ≠ 0),
          smul_eq_mul, mul_zero, ← Real.fabius_eq_integral]
        ring
      · intro t ht
        rw [Set.uIcc_of_le hy0] at ht
        dsimp only
        rw [superBump_eq_fabius_one_add (by linarith [ht.2])]
        ring_nf
    have hsymm : ∀ y : ℝ, smoothUnitStep (1 - y) = smoothUnitStep 1 - smoothUnitStep y := by
      intro y
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ 2 * superBump (2 * t - 1)) (1 : ℝ) (a := y) (b := 1)
      have hev : (fun t : ℝ ↦ 2 * superBump (2 * (1 - t) - 1)) =
          fun t : ℝ ↦ 2 * superBump (2 * t - 1) := by
        ext t
        have harg : 2 * (1 - t) - 1 = -(2 * t - 1) := by ring
        rw [harg, superBump_even]
      rw [hev, sub_self] at hcomp
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (continuous_smoothUnitStepIntegrand.intervalIntegrable 0 y)
        (continuous_smoothUnitStepIntegrand.intervalIntegrable y 1)
      dsimp only [smoothUnitStep]
      linarith
    have hone : smoothUnitStep 1 = 1 := by
      have h12 := hsymm (1 / 2)
      have hhalf_val := hhalf (1 / 2) (by norm_num) le_rfl
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf_val, Real.fabius_one_half] at h12
      linarith
    rcases le_or_gt x (1 / 2) with hx12 | hx12
    · exact hhalf x hx0.le hx12
    · have h1 := Real.fabius_one_sub (x := x) ⟨hx0.le, hx⟩
      rw [← sub_sub_cancel 1 x, hsymm (1 - x), hone,
        hhalf (1 - x) (by linarith) (by linarith), h1]
      ring_nf

/-- `smoothUnitStep` equals `1` identically on `[1, ∞)`. -/
theorem smoothUnitStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothUnitStep x = 1 := by
  have hone : smoothUnitStep 1 = 1 := by
    rw [smoothUnitStep_eq_fabius le_rfl, Real.fabius_one]
  have htail : ∫ t in (1 : ℝ)..x, 2 * superBump (2 * t - 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [superBump_eq_zero_of_notMem_Ioo fun h ↦ by linarith [ht.1, h.2], mul_zero]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_smoothUnitStepIntegrand.intervalIntegrable 0 1)
    (continuous_smoothUnitStepIntegrand.intervalIntegrable 1 x)
  dsimp only [smoothUnitStep] at hone ⊢
  linarith

/-- `smoothUnitStep` is everywhere nonnegative. -/
theorem smoothUnitStep_nonneg (x : ℝ) : 0 ≤ smoothUnitStep x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothUnitStep_of_nonpos hx0]
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [smoothUnitStep_eq_fabius hx1]
      exact Real.fabius_nonneg_of_mem_Icc ⟨hx0.le, hx1⟩
    · rw [smoothUnitStep_of_one_le hx1.le]; exact zero_le_one

/-- `smoothUnitStep` is bounded above by `1`. -/
theorem smoothUnitStep_le_one (x : ℝ) : smoothUnitStep x ≤ 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothUnitStep_of_nonpos hx0]; exact zero_le_one
  · rcases le_or_gt x 1 with hx1 | hx1
    · rw [smoothUnitStep_eq_fabius hx1]
      exact Real.fabius_le_one_of_mem_Icc ⟨hx0.le, hx1⟩
    · rw [smoothUnitStep_of_one_le hx1.le]

/-- `smoothUnitStep` is strictly positive on `(0, ∞)`. -/
theorem smoothUnitStep_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < smoothUnitStep x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [smoothUnitStep_eq_fabius hx1]
    exact Real.fabius_pos_of_mem_Ioc ⟨hx, hx1⟩
  · rw [smoothUnitStep_of_one_le hx1.le]; exact zero_lt_one

/-- `smoothUnitStep` has derivative `2 * superBump (2 * x - 1)` everywhere on `ℝ`. -/
theorem hasDerivAt_smoothUnitStep (x : ℝ) :
    HasDerivAt smoothUnitStep (2 * superBump (2 * x - 1)) x := by
  simpa [smoothUnitStep_def] using intervalIntegral.integral_hasDerivAt_right
    (continuous_smoothUnitStepIntegrand.intervalIntegrable 0 x)
    (continuous_smoothUnitStepIntegrand.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_smoothUnitStepIntegrand.continuousAt

/-- `smoothUnitStep` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothUnitStep : ContDiff ℝ (⊤ : ℕ∞) smoothUnitStep := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_smoothUnitStep x).continuousAt)
  | succ n =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_smoothUnitStep x).differentiableAt, by simp, ?_⟩
    rw [funext fun x ↦ (hasDerivAt_smoothUnitStep x).deriv]
    exact ((contDiff_infty.mp (contDiff_const.mul (contDiff_superBump.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))) n)

/-- Uniform bound on all iterated derivatives of `smoothUnitStep`:
$|(\mathrm{smoothUnitStep})^{(\beta)}(x)| \le 2^{\beta(\beta+1)/2}$. -/
theorem abs_iteratedDeriv_smoothUnitStep_le (β : ℕ) (x : ℝ) :
    |iteratedDeriv β smoothUnitStep x| ≤ (2 : ℝ) ^ (β * (β + 1) / 2) := by
  cases β with
  | zero =>
    simp [abs_of_nonneg (smoothUnitStep_nonneg x), smoothUnitStep_le_one x]
  | succ k =>
    rw [iteratedDeriv_succ', funext fun t ↦ (hasDerivAt_smoothUnitStep t).deriv,
      iteratedDeriv_const_mul_field]
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (f := fun z : ℝ ↦ superBump (z - 1))
      (n := k) ((contDiff_infty.mp (contDiff_superBump.comp (contDiff_id.sub contDiff_const))) k)
      (2 : ℝ)) x
    have hshift : iteratedDeriv k (fun z : ℝ ↦ superBump (z - 1)) (2 * x) =
        iteratedDeriv k superBump (2 * x - 1) := by
      simpa using congrFun (iteratedDeriv_comp_sub_const k superBump (1 : ℝ)) (2 * x)
    rw [hcomp, hshift, abs_mul, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hpow : (2 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.choose (k + 1) 2)) =
        (2 : ℝ) ^ ((k + 1) * (k + 1 + 1) / 2) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', ← pow_add]
      congr 1
      have hdiv : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + (k + 1) * k := by ring
      omega
    calc
      2 * ((2 : ℝ) ^ k * |iteratedDeriv k superBump (2 * x - 1)|)
          ≤ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (Nat.choose (k + 1) 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_superBump_le k _) (by positivity))
              zero_le_two
      _ = (2 : ℝ) ^ ((k + 1) * (k + 1 + 1) / 2) := hpow

private noncomputable def cutoffSeqRaw (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 2 / (n : ℝ) then smoothUnitStep ((n : ℝ) * x - 1) else smoothUnitStep ((n : ℝ) + 1 - x)

private theorem cutoffSeqRaw_eventuallyEq_left {n : ℕ} (hn : 2 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ < (n : ℝ)) :
    cutoffSeqRaw n =ᶠ[𝓝 x₀] fun x : ℝ ↦ smoothUnitStep ((n : ℝ) * x - 1) := by
  filter_upwards [isOpen_Iio.mem_nhds hx₀] with x hx
  dsimp only [cutoffSeqRaw]
  split_ifs with hle
  · rfl
  · push Not at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : 1 ≤ (n : ℝ) * x - 1 := by
      have h2lt : 2 < x * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hle
      linarith
    have h2 : 1 ≤ (n : ℝ) + 1 - x := by linarith [show x < (n : ℝ) from hx]
    rw [smoothUnitStep_of_one_le h1, smoothUnitStep_of_one_le h2]

private theorem cutoffSeqRaw_eventuallyEq_right {n : ℕ} (hn : 2 ≤ n) {x₀ : ℝ}
    (hx₀ : (n : ℝ) ≤ x₀) :
    cutoffSeqRaw n =ᶠ[𝓝 x₀] fun x : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 - x) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hgt : 2 / (n : ℝ) < x₀ := by
    have hle1 : 2 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn_ge2
    linarith
  filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
  dsimp only [cutoffSeqRaw]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

private theorem contDiff_cutoffSeqRaw {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffSeqRaw n) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  rcases lt_or_ge x₀ (n : ℝ) with hx₀ | hx₀
  · exact (contDiff_smoothUnitStep.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (cutoffSeqRaw_eventuallyEq_left hn hx₀)
  · exact (contDiff_smoothUnitStep.comp
      (contDiff_const.sub contDiff_id)).contDiffAt.congr_of_eventuallyEq
      (cutoffSeqRaw_eventuallyEq_right hn hx₀)

private theorem cutoffSeqRaw_eq_zero_of_notMem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / (n : ℝ)) ((n : ℝ) + 1)) : cutoffSeqRaw n x = 0 := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  dsimp only [cutoffSeqRaw]
  split_ifs with hle
  · rcases hx with hlt | hgt
    · have hmul : x * (n : ℝ) < 1 := (lt_div_iff₀ hn_pos).mp hlt
      exact smoothUnitStep_of_nonpos (by linarith)
    · have hle1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge2
      linarith
  · push Not at hle
    rcases hx with hlt | hgt
    · have h12 : 1 / (n : ℝ) < 2 / (n : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hn_pos
      linarith
    · exact smoothUnitStep_of_nonpos (by linarith)

/-- Lemma `\label{sequencethetan}`: smooth compactly supported cutoff sequence
$(\theta_n)_{n \ge 2}$ in `SchwartzPos` supported on $[1/n, n + 1]$ and identically $1$ on
$[2/n, n]$ (set to `0` for $n < 2$). -/
noncomputable def cutoffSeq (n : ℕ) : SchwartzPos :=
  if hn : 2 ≤ n then
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    SchwartzPos.ofCompactSupportOnIoi (cutoffSeqRaw n) (contDiff_cutoffSeqRaw hn).contDiffOn
      (by positivity)
      (by
        have hle1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith)
      fun _ _ hx ↦ cutoffSeqRaw_eq_zero_of_notMem_Icc hn hx
  else 0

/-- Evaluation formula for `cutoffSeq n` when `2 ≤ n`. -/
theorem cutoffSeq_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    cutoffSeq n x =
      if x ≤ 2 / (n : ℝ) then smoothUnitStep ((n : ℝ) * x - 1)
      else smoothUnitStep ((n : ℝ) + 1 - x) := by
  have hcut : cutoffSeq n =
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      SchwartzPos.ofCompactSupportOnIoi (cutoffSeqRaw n) (contDiff_cutoffSeqRaw hn).contDiffOn
        (by positivity)
        (by
          have hle1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith)
        fun _ _ hx ↦ cutoffSeqRaw_eq_zero_of_notMem_Icc hn hx := by
    dsimp only [cutoffSeq]
    split_ifs
    rfl
  rw [hcut]
  split_ifs with hle
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [SchwartzPos.eq_zero_of_nonpos _ hx0]
      exact (smoothUnitStep_of_nonpos (by nlinarith)).symm
    · rw [SchwartzPos.ofCompactSupportOnIoi_apply_of_pos _ _ _ _ _ hx0]
      dsimp only [cutoffSeqRaw]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  · rcases le_or_gt x 0 with hx0 | hx0
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exfalso; linarith [div_nonneg zero_le_two hn_pos.le]
    · rw [SchwartzPos.ofCompactSupportOnIoi_apply_of_pos _ _ _ _ _ hx0]
      dsimp only [cutoffSeqRaw]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hle

/-- `cutoffSeq n` vanishes outside `[1/n, n + 1]` for `2 ≤ n`. -/
theorem cutoffSeq_eq_zero_of_notMem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / (n : ℝ)) ((n : ℝ) + 1)) : cutoffSeq n x = 0 := by
  rw [cutoffSeq_apply_of_two_le hn]
  exact cutoffSeqRaw_eq_zero_of_notMem_Icc hn hx

/-- `cutoffSeq n` is strictly positive on `(1/n, n + 1)` for `2 ≤ n`. -/
theorem cutoffSeq_pos_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (n : ℝ)) ((n : ℝ) + 1)) : 0 < cutoffSeq n x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [cutoffSeq_apply_of_two_le hn]
  split_ifs with hle
  · have hmul : 1 < x * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hx.1
    exact smoothUnitStep_pos_of_pos (by linarith)
  · exact smoothUnitStep_pos_of_pos (by linarith [hx.2])

/-- Property 1 of Lemma `\label{sequencethetan}`: the topological support of `cutoffSeq n` in
`(0, ∞)` is `[1/n, n + 1]` for `2 ≤ n`. -/
theorem tsupport_cutoffSeq {n : ℕ} (hn : 2 ≤ n) :
    tsupport (fun x : Set.Ioi (0 : ℝ) ↦ cutoffSeq n x.1) =
      Subtype.val ⁻¹' Set.Icc (1 / (n : ℝ)) ((n : ℝ) + 1) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsupp : Function.support (fun x : Set.Ioi (0 : ℝ) ↦ cutoffSeq n x.1) =
      Subtype.val ⁻¹' Set.Ioo (1 / (n : ℝ)) ((n : ℝ) + 1) := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_preimage]
    refine ⟨fun h ↦ ?_, fun hx ↦ (cutoffSeq_pos_of_mem_Ioo hn hx).ne'⟩
    have hcc : x.1 ∈ Set.Icc (1 / (n : ℝ)) ((n : ℝ) + 1) := by
      by_contra hnot
      exact h (cutoffSeq_eq_zero_of_notMem_Icc hn hnot)
    refine ⟨lt_of_le_of_ne hcc.1 fun heq ↦ h ?_, lt_of_le_of_ne hcc.2 fun heq ↦ h ?_⟩
    · rw [cutoffSeq_apply_of_two_le hn, ← heq]
      have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      rw [ite_eq_left_iff.mpr fun hlt ↦ absurd h12 hlt]
      have hzero : (n : ℝ) * (1 / (n : ℝ)) - 1 = 0 := by field_simp [hn_pos.ne']; ring
      rw [hzero, smoothUnitStep_of_nonpos le_rfl]
    · rw [cutoffSeq_apply_of_two_le hn, heq]
      have h2n : ¬ ((n : ℝ) + 1 ≤ 2 / (n : ℝ)) := by
        have hle1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge2
        linarith
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle h2n, sub_self, smoothUnitStep_of_nonpos le_rfl]
  rw [tsupport, hsupp, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have himg : Subtype.val '' (Subtype.val ⁻¹' Set.Ioo (1 / (n : ℝ)) ((n : ℝ) + 1) :
      Set (Set.Ioi (0 : ℝ))) = Set.Ioo (1 / (n : ℝ)) ((n : ℝ) + 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    have hy0 : (0 : ℝ) < y := (by positivity : (0 : ℝ) < 1 / (n : ℝ)).trans hy.1
    exact ⟨⟨y, hy0⟩, hy, rfl⟩
  rw [himg, closure_Ioo]
  have hle1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  linarith

/-- Every `cutoffSeq n` has compact positive support in `(0, ∞)`. -/
theorem hasCompactPosSupport_cutoffSeq (n : ℕ) : HasCompactPosSupport (cutoffSeq n) := by
  dsimp only [cutoffSeq]
  split_ifs with hn
  · exact hasCompactPosSupport_ofCompactSupportOnIoi _ _ _ _ _
  · exact hasCompactPosSupport_zero

/-- Property 2 of Lemma `\label{sequencethetan}`: `cutoffSeq n x = 1` for all $x \in [2/n, n]$
when `2 ≤ n`. -/
theorem cutoffSeq_eq_one_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (2 / (n : ℝ)) (n : ℝ)) : cutoffSeq n x = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [cutoffSeq_apply_of_two_le hn]
  split_ifs with hle
  · have hmul : 2 ≤ x * (n : ℝ) := (div_le_iff₀ hn_pos).mp hx.1
    exact smoothUnitStep_of_one_le (by linarith)
  · exact smoothUnitStep_of_one_le (by linarith [hx.2])

/-- Property 3 of Lemma `\label{sequencethetan}`: for all $n \ge 2$, $\beta \in \mathbb{N}$, and
$x \in \mathbb{R}$, $|\theta_n^{(\beta)}(x)| \le n^\beta 2^{(\beta + 1)\beta / 2}$. -/
theorem abs_iteratedDeriv_cutoffSeq_le {n : ℕ} (hn : 2 ≤ n) (β : ℕ) {x : ℝ} :
    |iteratedDeriv β (cutoffSeq n) x| ≤ (n : ℝ) ^ β * (2 : ℝ) ^ ((β + 1) * β / 2) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heq_raw : (⇑(cutoffSeq n)) = cutoffSeqRaw n := funext (cutoffSeq_apply_of_two_le hn)
  rw [heq_raw, Nat.mul_comm (β + 1) β]
  rcases lt_or_ge x (n : ℝ) with hx_lt | hx_ge
  · rw [(cutoffSeqRaw_eventuallyEq_left hn hx_lt).iteratedDeriv_eq β]
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (f := fun z : ℝ ↦ smoothUnitStep (z - 1))
      (n := β)
      ((contDiff_infty.mp (contDiff_smoothUnitStep.comp (contDiff_id.sub contDiff_const))) β)
      (n : ℝ)) x
    have hshift : iteratedDeriv β (fun z : ℝ ↦ smoothUnitStep (z - 1)) ((n : ℝ) * x) =
        iteratedDeriv β smoothUnitStep ((n : ℝ) * x - 1) := by
      simpa using congrFun (iteratedDeriv_comp_sub_const β smoothUnitStep (1 : ℝ)) ((n : ℝ) * x)
    rw [hcomp, hshift, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ β)]
    exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_smoothUnitStep_le β _) (by positivity)
  · rw [(cutoffSeqRaw_eventuallyEq_right hn hx_ge).iteratedDeriv_eq β]
    have hcomp := iteratedDeriv_comp_neg β
      (fun z : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 + z)) x
    have hfn : (fun z : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 - z)) =
        fun z : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 + -z) := by
      ext z; ring_nf
    have hshift : iteratedDeriv β (fun z : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 + z)) (-x) =
        iteratedDeriv β smoothUnitStep ((n : ℝ) + 1 + -x) := by
      have hcomm : (fun z : ℝ ↦ smoothUnitStep ((n : ℝ) + 1 + z)) =
          fun z : ℝ ↦ smoothUnitStep (z + ((n : ℝ) + 1)) := by
        ext z; ring_nf
      rw [hcomm]
      simpa [add_comm] using congrFun
        (iteratedDeriv_comp_add_const β smoothUnitStep ((n : ℝ) + 1)) (-x)
    rw [hfn, hcomp, smul_eq_mul, hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ β := one_le_pow₀ (by linarith)
    calc
      |iteratedDeriv β smoothUnitStep ((n : ℝ) + 1 + -x)|
          ≤ (2 : ℝ) ^ (β * (β + 1) / 2) := abs_iteratedDeriv_smoothUnitStep_le β _
      _ = 1 * (2 : ℝ) ^ (β * (β + 1) / 2) := (one_mul _).symm
      _ ≤ (n : ℝ) ^ β * (2 : ℝ) ^ (β * (β + 1) / 2) :=
          mul_le_mul_of_nonneg_right h1_le_pow (by positivity)

/-! ### Pointwise cutoff multiplication and density of compactly supported functions -/

/-- Pointwise product of two elements of `SchwartzPos`, verified by the Leibniz rule. -/
noncomputable def mulCutoff (θ f : SchwartzPos) : SchwartzPos where
  toFun x := θ x * f x
  eq_zero_of_nonpos' _ hx := by simp [θ.eq_zero_of_nonpos hx]
  smoothOn' := θ.smoothOn'.mul f.smoothOn'
  decay' α β := by
    refine ⟨∑ i ∈ Finset.range (β + 1),
      (β.choose i : ℝ) * seminorm 0 i θ * seminorm α (β - i) f, fun x hx ↦ ?_⟩
    have hleib : iteratedDeriv β (fun t : ℝ ↦ θ t * f t) x =
        ∑ i ∈ Finset.range (β + 1),
          (β.choose i : ℝ) * iteratedDeriv i θ x * iteratedDeriv (β - i) f x :=
      iteratedDeriv_mul ((θ.contDiffAt hx).of_le (mod_cast le_top))
        ((f.contDiffAt hx).of_le (mod_cast le_top))
    rw [hleib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hterm : x ^ α * ((β.choose i : ℝ) * iteratedDeriv i θ x * iteratedDeriv (β - i) f x) =
        (β.choose i : ℝ) * ((x ^ (0 : ℤ) * iteratedDeriv i θ x) *
          (x ^ α * iteratedDeriv (β - i) f x)) := by
      rw [zpow_zero, one_mul]
      ring
    have hchoose_nn : (0 : ℝ) ≤ (β.choose i : ℝ) := by positivity
    rw [hterm, abs_mul, abs_mul, abs_of_nonneg hchoose_nn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hchoose_nn
    exact mul_le_mul (le_seminorm 0 i θ hx) (le_seminorm α (β - i) f hx)
      (abs_nonneg _) (seminorm_nonneg 0 i θ)

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.mulCutoff`. -/
@[simp]
theorem mulCutoff_apply (θ f : SchwartzPos) (x : ℝ) : mulCutoff θ f x = θ x * f x := by
  dsimp only [mulCutoff]
  rfl

/-- Multiplying any `f : SchwartzPos` by a cutoff `θ` with compact positive support yields a
function with compact positive support. -/
theorem hasCompactPosSupport_mulCutoff {θ : SchwartzPos} (hθ : HasCompactPosSupport θ)
    (f : SchwartzPos) : HasCompactPosSupport (mulCutoff θ f) := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := (hasCompactPosSupport_iff_exists_Icc θ).mp hθ
  refine (hasCompactPosSupport_iff_exists_Icc _).mpr ⟨a, b, ha, hab, fun x hx ↦ ?_⟩
  simp [hsupp x hx]

private theorem exists_small_x_bound (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ M₁ > 0, ∀ k ≤ β, ∀ x ∈ Set.Ioi (0 : ℝ),
      |x ^ α * iteratedDeriv k f x| ≤ M₁ * x ^ (β + 1) := by
  choose M hMpos hM using fun k : ℕ ↦ f.decay_lt_pos (α - ((β + 1 : ℕ) : ℤ)) k
  refine ⟨1 + ∑ k ∈ Finset.range (β + 1), M k, ?_, fun k hk x hx ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (β + 1), M k :=
      Finset.sum_nonneg fun k _ ↦ (hMpos k).le
    linarith
  · have hfac : x ^ α * iteratedDeriv k f x =
        x ^ (β + 1) * (x ^ (α - ((β + 1 : ℕ) : ℤ)) * iteratedDeriv k f x) := by
      rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hx.ne']
      congr 2
      ring
    have hMk : M k ≤ 1 + ∑ j ∈ Finset.range (β + 1), M j := by
      have hmem := Finset.single_le_sum (fun j _ ↦ (hMpos j).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    rw [hfac, abs_mul, abs_of_pos (pow_pos hx (β + 1)), mul_comm (x ^ (β + 1))]
    exact mul_le_mul_of_nonneg_right ((hM k x hx).le.trans hMk) (pow_nonneg hx.le _)

private theorem exists_large_x_bound (f : SchwartzPos) (α : ℤ) (β : ℕ) :
    ∃ M₂ > 0, ∀ k ≤ β, ∀ x ∈ Set.Ioi (0 : ℝ),
      |x ^ α * iteratedDeriv k f x| ≤ M₂ / x ^ (β + 1) := by
  choose M hMpos hM using fun k : ℕ ↦ f.decay_lt_pos (α + ((β + 1 : ℕ) : ℤ)) k
  refine ⟨1 + ∑ k ∈ Finset.range (β + 1), M k, ?_, fun k hk x hx ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (β + 1), M k :=
      Finset.sum_nonneg fun k _ ↦ (hMpos k).le
    linarith
  · have hfac : x ^ α * iteratedDeriv k f x =
        (x ^ (α + ((β + 1 : ℕ) : ℤ)) * iteratedDeriv k f x) / x ^ (β + 1) := by
      rw [← zpow_natCast, div_eq_mul_inv, ← zpow_neg, mul_right_comm, ← zpow_add₀ hx.ne']
      congr 2
      ring
    have hMk : M k ≤ 1 + ∑ j ∈ Finset.range (β + 1), M j := by
      have hmem := Finset.single_le_sum (fun j _ ↦ (hMpos j).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    rw [hfac, abs_div, abs_of_pos (pow_pos hx (β + 1))]
    exact div_le_div_of_nonneg_right ((hM k x hx).le.trans hMk) (pow_nonneg hx.le _)

private theorem abs_zpow_mul_iteratedDeriv_mulCutoff_sub_le_of_bdry (f : SchwartzPos) (α : ℤ)
    (β : ℕ) {M₁ M₂ x : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hx : 0 < x) {n : ℕ} (hn : 2 ≤ n)
    (hfk_le : ∀ k ≤ β,
      |x ^ α * iteratedDeriv k f x| ≤ (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) ^ (β + 1)) :
    |x ^ α * iteratedDeriv β (mulCutoff (cutoffSeq n) f - f) x| ≤
      ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
        (∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ))) / (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hpow2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((β + 1) * β / 2) := one_le_pow₀ one_le_two
  rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hx]
  have hleib : iteratedDeriv β (mulCutoff (cutoffSeq n) f) x =
      ∑ k ∈ Finset.range (β + 1),
        (β.choose k : ℝ) * iteratedDeriv (β - k) (cutoffSeq n) x *
          iteratedDeriv k f x := by
    have hfn : (⇑(mulCutoff (cutoffSeq n) f)) = ⇑(cutoffSeq n) * ⇑f :=
      funext fun t ↦ mulCutoff_apply _ _ t
    have hraw := iteratedDeriv_mul (n := β)
      (((cutoffSeq n).contDiffAt hx).of_le (mod_cast le_top))
      ((f.contDiffAt hx).of_le (mod_cast le_top))
    rw [hfn, hraw, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
  rw [hleib, Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    one_mul, iteratedDeriv_zero, add_sub_assoc, ← sub_one_mul, mul_add]
  refine (abs_add_le _ _).trans ?_
  have hsum_part :
      |x ^ α * ∑ k ∈ Finset.range β,
        (β.choose k : ℝ) * iteratedDeriv (β - k) (cutoffSeq n) x *
          iteratedDeriv k f x| ≤
      ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
        ∑ k ∈ Finset.range β, (β.choose k : ℝ)) / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ k ∈ Finset.range β,
        |x ^ α * ((β.choose k : ℝ) * iteratedDeriv (β - k) (cutoffSeq n) x *
          iteratedDeriv k f x)| ≤
        (β.choose k : ℝ) * ((2 : ℝ) ^ ((β + 1) * β / 2) *
          (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ)) := by
      intro k hk
      have hk_lt : k < β := Finset.mem_range.mp hk
      have hrew : x ^ α * ((β.choose k : ℝ) * iteratedDeriv (β - k) (cutoffSeq n) x *
          iteratedDeriv k f x) =
          (β.choose k : ℝ) * (iteratedDeriv (β - k) (cutoffSeq n) x *
            (x ^ α * iteratedDeriv k f x)) := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have htheta : |iteratedDeriv (β - k) (cutoffSeq n) x| ≤
          (n : ℝ) ^ β * (2 : ℝ) ^ ((β + 1) * β / 2) :=
        (abs_iteratedDeriv_cutoffSeq_le hn (β - k)).trans
          (mul_le_mul (pow_le_pow_right₀ hn1 (Nat.sub_le β k))
            (pow_le_pow_right₀ one_le_two
              (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (Nat.sub_le β k))))
            (by positivity) (by positivity))
      calc
        |iteratedDeriv (β - k) (cutoffSeq n) x| * |x ^ α * iteratedDeriv k f x|
            ≤ ((n : ℝ) ^ β * (2 : ℝ) ^ ((β + 1) * β / 2)) *
                ((M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) ^ (β + 1)) :=
              mul_le_mul htheta (hfk_le k hk_lt.le) (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) := by
              rw [pow_succ]; have hne : (n : ℝ) ^ β ≠ 0 := by positivity
              field_simp [hne, hn_pos.ne']; ring
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [← Finset.sum_mul]; ring
  have hlast_part :
      |x ^ α * ((cutoffSeq n x - 1) * iteratedDeriv β f x)| ≤
      ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
        (β.choose β : ℝ)) / (n : ℝ) := by
    have hrew : x ^ α * ((cutoffSeq n x - 1) * iteratedDeriv β f x) =
        (cutoffSeq n x - 1) * (x ^ α * iteratedDeriv β f x) := by ring
    have hcut_le1 : |cutoffSeq n x - 1| ≤ 1 := by
      rw [cutoffSeq_apply_of_two_le hn, abs_le]
      split_ifs <;> constructor <;> linarith [smoothUnitStep_nonneg ((n : ℝ) * x - 1),
        smoothUnitStep_le_one ((n : ℝ) * x - 1),
        smoothUnitStep_nonneg ((n : ℝ) + 1 - x),
        smoothUnitStep_le_one ((n : ℝ) + 1 - x)]
    rw [hrew, abs_mul]
    calc
      |cutoffSeq n x - 1| * |x ^ α * iteratedDeriv β f x|
          ≤ 1 * ((M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) ^ (β + 1)) :=
            mul_le_mul hcut_le1 (hfk_le β le_rfl) (abs_nonneg _) zero_le_one
      _ = (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) ^ (β + 1) := one_mul _
      _ ≤ (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos (le_self_pow₀ hn1 (Nat.succ_ne_zero β))
      _ ≤ ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
            (β.choose β : ℝ)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          rw [Nat.choose_self, Nat.cast_one, mul_one]
          calc
            M₁ * (2 : ℝ) ^ (β + 1) + M₂
                = 1 * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) :=
                mul_le_mul_of_nonneg_right hpow2_ge1 (by positivity)
  calc
    |x ^ α * ∑ k ∈ Finset.range β, _| + |x ^ α * ((cutoffSeq n x - 1) * _)|
        ≤ ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
            ∑ k ∈ Finset.range β, (β.choose k : ℝ)) / (n : ℝ) +
          ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
            (β.choose β : ℝ)) / (n : ℝ) := add_le_add hsum_part hlast_part
    _ = ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
          (∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ))) / (n : ℝ) := by
        rw [Finset.sum_range_succ, ← add_div]; ring

private theorem seminorm_mulCutoff_cutoffSeq_sub_le (f : SchwartzPos) (α : ℤ) (β : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hsmall : ∀ k ≤ β, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv k f x| ≤ M₁ * x ^ (β + 1))
    (hlarge : ∀ k ≤ β, ∀ x ∈ Set.Ioi (0 : ℝ), |x ^ α * iteratedDeriv k f x| ≤ M₂ / x ^ (β + 1))
    {n : ℕ} (hn : 2 ≤ n) :
    seminorm α β (mulCutoff (cutoffSeq n) f - f) ≤
      ((2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
        (∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ))) / (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hMsum_pos : 0 < M₁ * (2 : ℝ) ^ (β + 1) + M₂ := by positivity
  let C : ℝ := (2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
    (∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ))
  have hC_nonneg : 0 ≤ C := by positivity
  have hsmall_n : ∀ k ≤ β, ∀ x : ℝ, 0 < x → x ≤ 2 / (n : ℝ) →
      |x ^ α * iteratedDeriv k f x| ≤ M₁ * (2 : ℝ) ^ (β + 1) / (n : ℝ) ^ (β + 1) := by
    intro k hk x hx0 hxn
    calc
      |x ^ α * iteratedDeriv k f x| ≤ M₁ * x ^ (β + 1) := hsmall k hk x hx0
      _ ≤ M₁ * (2 / (n : ℝ)) ^ (β + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxn _) hM₁.le
      _ = M₁ * (2 : ℝ) ^ (β + 1) / (n : ℝ) ^ (β + 1) := by rw [div_pow]; ring
  have hlarge_n : ∀ k ≤ β, ∀ x : ℝ, (n : ℝ) ≤ x →
      |x ^ α * iteratedDeriv k f x| ≤ M₂ / (n : ℝ) ^ (β + 1) := by
    intro k hk x hnx
    calc
      |x ^ α * iteratedDeriv k f x| ≤ M₂ / x ^ (β + 1) :=
        hlarge k hk x (lt_of_lt_of_le hn_pos hnx)
      _ ≤ M₂ / (n : ℝ) ^ (β + 1) :=
          div_le_div_of_nonneg_left hM₂.le (pow_pos hn_pos _) (pow_le_pow_left₀ hn_pos.le hnx _)
  have htail_le_C : (M₁ * (2 : ℝ) ^ (β + 1) + M₂) / (n : ℝ) ^ (β + 1) ≤ C / (n : ℝ) := by
    have hsum_ge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ) := by
      simpa using Finset.single_le_sum (fun k _ ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ β.choose k))
        (Finset.mem_range.mpr (Nat.zero_lt_succ β))
    have h1 := div_le_div_of_nonneg_left hMsum_pos.le hn_pos
      (le_self_pow₀ hn1 (Nat.succ_ne_zero β))
    have h2 : M₁ * (2 : ℝ) ^ (β + 1) + M₂ ≤ C := by
      dsimp only [C]
      calc
        M₁ * (2 : ℝ) ^ (β + 1) + M₂ = 1 * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) * 1 := by ring
        _ ≤ (2 : ℝ) ^ ((β + 1) * β / 2) * (M₁ * (2 : ℝ) ^ (β + 1) + M₂) *
              (∑ k ∈ Finset.range (β + 1), (β.choose k : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (one_le_pow₀ one_le_two) hMsum_pos.le)
              hsum_ge1 zero_le_one (by positivity)
    exact h1.trans (div_le_div_of_nonneg_right h2 hn_pos.le)
  rw [seminorm_le_iff]
  intro x hx
  by_cases hlt1 : x < 1 / (n : ℝ)
  · rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hx]
    have hev : (⇑(mulCutoff (cutoffSeq n) f)) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1 / (n : ℝ))).mem_nhds ⟨hx, hlt1⟩] with y hy
      simp [cutoffSeq_eq_zero_of_notMem_Icc hn fun hmem ↦ not_lt.mpr hmem.1 hy.2]
    rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero, zero_sub, mul_neg, abs_neg]
    have h2n : x ≤ 2 / (n : ℝ) := by
      linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hn_pos]
    exact (hsmall_n β le_rfl x hx h2n).trans ((div_le_div_of_nonneg_right
      (by linarith [hM₂.le]) (by positivity)).trans htail_le_C)
  · push Not at hlt1
    by_cases hgt2 : (n : ℝ) + 1 < x
    · rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hx]
      have hev : (⇑(mulCutoff (cutoffSeq n) f)) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt2] with y hy
        simp [cutoffSeq_eq_zero_of_notMem_Icc hn fun hmem ↦ not_lt.mpr hmem.2 hy]
      rw [hev.iteratedDeriv_eq β, iteratedDeriv_const_zero, zero_sub, mul_neg, abs_neg]
      exact (hlarge_n β le_rfl x (by linarith)).trans ((div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)).trans htail_le_C)
    · push Not at hgt2
      by_cases hmid : x ∈ Set.Ioo (2 / (n : ℝ)) (n : ℝ)
      · rw [SchwartzPos.iteratedDeriv_sub_apply _ _ β hx]
        have hev : (⇑(mulCutoff (cutoffSeq n) f)) =ᶠ[𝓝 x] (⇑f) := by
          filter_upwards [isOpen_Ioo.mem_nhds hmid] with y hy
          simp [cutoffSeq_eq_one_of_mem_Icc hn ⟨hy.1.le, hy.2.le⟩]
        rw [hev.iteratedDeriv_eq β, sub_self, mul_zero, abs_zero]
        exact div_nonneg hC_nonneg hn_pos.le
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hmid
        refine abs_zpow_mul_iteratedDeriv_mulCutoff_sub_le_of_bdry f α β hM₁ hM₂ hx hn ?_
        intro k hk
        rcases hmid with hle2 | hgen
        · exact (hsmall_n k hk x hx hle2).trans
            (div_le_div_of_nonneg_right (by linarith [hM₂.le]) (by positivity))
        · exact (hlarge_n k hk x hgen).trans
            (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- For every $f \in \mathcal{S}(\mathbb{R}_+)$, the truncated products $\theta_n \cdot f$
converge to $f$ in $\mathcal{S}(\mathbb{R}_+)$ as $n \to \infty$. -/
theorem tendsto_mulCutoff_cutoffSeq (f : SchwartzPos) :
    Tendsto (fun n : ℕ ↦ mulCutoff (cutoffSeq n) f) atTop (𝓝 f) := by
  rw [tendsto_iff_forall_seminorm_tendsto]
  intro α β
  obtain ⟨M₁, hM₁, hsmall⟩ := exists_small_x_bound f α β
  obtain ⟨M₂, hM₂, hlarge⟩ := exists_large_x_bound f α β
  refine squeeze_zero' (Eventually.of_forall fun n ↦ seminorm_nonneg α β _)
    (eventually_atTop.mpr ⟨2, fun n hn ↦
      seminorm_mulCutoff_cutoffSeq_sub_le f α β hM₁ hM₂ hsmall hlarge hn⟩) ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Theorem `\label{densesubsetinSchwartz}`: the subset of functions with compact support in
`(0, ∞)` is dense in `SchwartzPos`. -/
theorem dense_hasCompactPosSupport : Dense {f : SchwartzPos | HasCompactPosSupport f} := by
  intro f
  rw [mem_closure_iff_seq_limit]
  exact ⟨fun n ↦ mulCutoff (cutoffSeq n) f,
    fun n ↦ hasCompactPosSupport_mulCutoff (hasCompactPosSupport_cutoffSeq n) f,
    tendsto_mulCutoff_cutoffSeq f⟩

end Papers.arxiv_2207_10706
