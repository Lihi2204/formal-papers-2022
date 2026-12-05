module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2204_13947.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exponential Tail Functions and Infinite-Product Bounds

Analytic regularity, convexity constants, and infinite-product tail estimates for the exponential
tail family $f_\delta(x) = \exp(x^\delta)$ and the finite-box product
$A_L(x) = \prod_{n \in \Lambda_L} (1 - \exp(-\langle n \rangle_\infty^{\alpha \delta} x^\delta))$
of Kawaai, Maruyama, and Nakano (`arXiv:2204.13947`, Sections 1 and 5).

## Main declarations

* `fExp`: exponential tail function $f_\delta(x) = \exp(x^\delta)$, with monotonicity
  `strictMonoOn_fExp`, divergence `tendsto_fExp_atTop`, $C^1$ regularity `contDiffOn_fExp`,
  derivative formula `deriv_fExp`, subexponential growth `isLittleO_deriv_fExp`, shift bound
  `shift_bound_fExp`, and sharpness at $\delta = 1$ `not_isLittleO_deriv_fExp_one`.
* `expDConst`: convexity constant $D_{\alpha, \delta} = \max(1, 2^{\alpha \delta - 1})$ and the
  power inequality `one_add_rpow_le_expDConst`.
* `expProd` and `expProdLim`: finite-box product $A_L(x)$ on `box d L` using `bracketInf` and its
  infinite-volume limit $\lim_{L \to \infty} A_L(x)$, together with monotonicity `antitone_expProd`,
  convergence `tendsto_expProd`, lower bound `expProdLim_lower_bound`, and upper bound
  `expProdLim_upper_bound`.

## Source correspondence

* Section 1 (`main.tex` lines 743–842): exponential family $f_\delta$, $\ell^\infty$ bracket
  $\langle n \rangle = 1 + |n|_\infty$, and constant $D_{\alpha, \delta}$.
* Section 5.1 (`main.tex` lines 3166–3260): $A_L(x)$ and monotone limit $\lim_{L \to \infty} A_L$.
* Section 5.2 (`main.tex` lines 3279–3556): asymptotic lower bound `expProdLim_lower_bound`.
* Section 5.3 (`main.tex` lines 3560–3756): asymptotic upper bound `expProdLim_upper_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13947

open scoped BigOperators Topology

/-! ### 1. Exponential tail function $f_\delta(x) = \exp(x^\delta)$ -/

/-- Exponential tail function $f_\delta(x) = \exp(x^\delta)$. -/
noncomputable def fExp (δ x : ℝ) : ℝ :=
  Real.exp (x ^ δ)

/-- Definitional unfolding of `fExp`. -/
theorem fExp_def (δ x : ℝ) : fExp δ x = Real.exp (x ^ δ) :=
  rfl

@[simp]
theorem fExp_zero_right {δ : ℝ} (hδ : δ ≠ 0) : fExp δ 0 = 1 := by
  simp [fExp, Real.zero_rpow hδ]

/-- Positivity of $f_\delta(x)$ for all real $\delta$ and $x$. -/
theorem fExp_pos (δ x : ℝ) : 0 < fExp δ x :=
  Real.exp_pos _

/-- Strict monotonicity of $f_\delta$ on $[0, \infty)$ for $\delta > 0$. -/
theorem strictMonoOn_fExp {δ : ℝ} (hδ : 0 < δ) : StrictMonoOn (fExp δ) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact Real.exp_lt_exp.mpr (Real.rpow_lt_rpow hx hxy hδ)

/-- Divergence $f_\delta(x) \to \infty$ as $x \to \infty$ for $\delta > 0$. -/
theorem tendsto_fExp_atTop {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fExp δ) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hδ)

/-- Continuous differentiability of $f_\delta$ on $(0, \infty)$ for all $\delta \in \mathbb{R}$. -/
theorem contDiffOn_fExp (δ : ℝ) : ContDiffOn ℝ 1 (fExp δ) (Set.Ioi 0) :=
  Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx)

/-- Pointwise derivative of $f_\delta$ on $(0, \infty)$. -/
theorem deriv_fExp {δ x : ℝ} (hx : 0 < x) :
    deriv (fExp δ) x = δ * x ^ (δ - 1) * Real.exp (x ^ δ) := by
  have hd : HasDerivAt (fExp δ) (Real.exp (x ^ δ) * (δ * x ^ (δ - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).exp
  rw [hd.deriv]
  ring

/-- Subexponential derivative growth $f_\delta'(x) = o(f_\delta(x))$ as $x \to \infty$ when
$0 < \delta < 1$. -/
theorem isLittleO_deriv_fExp {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (fun x ↦ deriv (fExp δ) x) =o[Filter.atTop] fExp δ := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hlim : Filter.Tendsto (fun x : ℝ ↦ δ * x ^ (-(1 - δ))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hδ1)).const_mul δ
  filter_upwards [(tendsto_order.mp hlim).2 c hc, Filter.eventually_gt_atTop (0 : ℝ)] with x hxc hx
  rw [deriv_fExp hx, fExp_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos hδ0 (Real.rpow_pos_of_pos hx _)), abs_of_pos (Real.exp_pos _)]
  have hexp : δ - 1 = -(1 - δ) := by ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_right hxc.le (Real.exp_pos _).le

/-- Uniform shift bound for $f_\delta$ when $0 < \delta < 1$ and $M \ge 0$: for all sufficiently
large $x$ and all $y$ with $|x - y| \le M$, one has $|f_\delta(y)| \le C |f_\delta(x)|$. -/
theorem shift_bound_fExp {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ᶠ x in Filter.atTop, ∀ y, |x - y| ≤ M → |fExp δ y| ≤ C * |fExp δ x| := by
  refine ⟨Real.exp (M ^ δ), Real.exp_pos _, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop M] with x hxM y hxy
  have hx0 : 0 ≤ x := hM.trans hxM
  have hy0 : 0 ≤ y := by linarith [le_abs_self (x - y)]
  have hy_le : y ≤ x + M := by linarith [neg_le_abs (x - y)]
  rw [abs_of_pos (fExp_pos δ y), abs_of_pos (fExp_pos δ x), fExp_def, fExp_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc
    y ^ δ ≤ (x + M) ^ δ := Real.rpow_le_rpow hy0 hy_le hδ0.le
    _ ≤ x ^ δ + M ^ δ := Real.rpow_add_le_add_rpow hx0 hM hδ0.le hδ1.le
    _ = M ^ δ + x ^ δ := add_comm _ _

/-- Sharpness of $\delta < 1$: at the boundary $\delta = 1$, the derivative
$f_1'(x) = e^x$ is not $o(f_1(x))$ as $x \to \infty$. -/
theorem not_isLittleO_deriv_fExp_one :
    ¬ ((fun x ↦ deriv (fExp 1) x) =o[Filter.atTop] fExp 1) := by
  intro h
  have h1 : ∀ᶠ x in Filter.atTop, ‖deriv (fExp 1) x‖ ≤ (1 / 2 : ℝ) * ‖fExp 1 x‖ :=
    h.bound (by norm_num)
  rcases (h1.and (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨x, hxbound, hxpos⟩
  rw [deriv_fExp hxpos, fExp_def] at hxbound
  simp only [one_mul, sub_self, Real.rpow_zero, Real.rpow_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos x)] at hxbound
  linarith [Real.exp_pos x]

/-! ### 2. Convexity constant $D_{\alpha, \delta} = \max(1, 2^{\alpha \delta - 1})$ -/

/-- Convexity constant $D_{\alpha, \delta} = \max(1, 2^{\alpha \delta - 1})$. -/
noncomputable def expDConst (α δ : ℝ) : ℝ :=
  max 1 (2 ^ (α * δ - 1))

/-- Definitional unfolding of `expDConst`. -/
theorem expDConst_def (α δ : ℝ) : expDConst α δ = max 1 (2 ^ (α * δ - 1)) :=
  rfl

/-- Lower bound $1 \le D_{\alpha, \delta}$. -/
theorem one_le_expDConst (α δ : ℝ) : 1 ≤ expDConst α δ :=
  le_max_left _ _

/-- Strict positivity of $D_{\alpha, \delta}$. -/
theorem expDConst_pos (α δ : ℝ) : 0 < expDConst α δ :=
  zero_lt_one.trans_le (one_le_expDConst α δ)

/-- Elementary convexity and concavity power bound
$(1 + y)^{\alpha \delta} \le D_{\alpha, \delta} (1 + y^{\alpha \delta})$ for $y \ge 0$,
$\alpha > 0$, and $\delta > 0$. -/
theorem one_add_rpow_le_expDConst {α δ y : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hy : 0 ≤ y) :
    (1 + y) ^ (α * δ) ≤ expDConst α δ * (1 + y ^ (α * δ)) := by
  have hs0 : 0 ≤ α * δ := mul_nonneg hα.le hδ.le
  have hrhs_nonneg : 0 ≤ 1 + y ^ (α * δ) := by positivity
  rcases le_or_gt (α * δ) 1 with hs1 | hs1
  · calc
      (1 + y) ^ (α * δ) ≤ 1 ^ (α * δ) + y ^ (α * δ) :=
        Real.rpow_add_le_add_rpow zero_le_one hy hs0 hs1
      _ = 1 * (1 + y ^ (α * δ)) := by simp
      _ ≤ expDConst α δ * (1 + y ^ (α * δ)) :=
        mul_le_mul_of_nonneg_right (one_le_expDConst α δ) hrhs_nonneg
  · have hconv : ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * y) ^ (α * δ) ≤
        (1 / 2 : ℝ) * 1 ^ (α * δ) + (1 / 2 : ℝ) * y ^ (α * δ) :=
      (convexOn_rpow hs1.le).2 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hy)
        (by norm_num) (by norm_num) (by norm_num)
    have hdiv : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * y = (1 + y) / 2 := by ring
    rw [hdiv, Real.div_rpow (by linarith) zero_le_two, Real.one_rpow] at hconv
    have htwo_pos : (0 : ℝ) < 2 ^ (α * δ) := Real.rpow_pos_of_pos zero_lt_two _
    have hmul : (1 + y) ^ (α * δ) ≤ 2 ^ (α * δ) * (2⁻¹ * (1 + y ^ (α * δ))) := by
      rw [div_le_iff₀ htwo_pos] at hconv
      linarith
    have hpow : 2 ^ (α * δ) * (2⁻¹ * (1 + y ^ (α * δ))) =
        2 ^ (α * δ - 1) * (1 + y ^ (α * δ)) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
      ring
    rw [hpow] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nonneg)

/-! ### 3. Finite-box product `expProd` and infinite-volume limit `expProdLim` -/

private lemma box_zero (d : ℕ) : box d 0 = {0} := by
  ext n
  simp only [mem_box_iff, Nat.cast_zero, abs_nonpos_iff, Finset.mem_singleton, funext_iff,
    Pi.zero_apply]

/-- Finite-box product
$A_L(x) = \prod_{n \in \Lambda_L} (1 - \exp(-\langle n \rangle_\infty^{\alpha \delta} x^\delta))$
on `box d L`. -/
noncomputable def expProd (d : ℕ) (α δ : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  ∏ n ∈ box d L, (1 - Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ))

/-- Definitional unfolding of `expProd`. -/
theorem expProd_def (d : ℕ) (α δ : ℝ) (L : ℕ) (x : ℝ) :
    expProd d α δ L x =
      ∏ n ∈ box d L, (1 - Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ)) :=
  rfl

@[simp]
theorem expProd_zero (d : ℕ) (α δ x : ℝ) :
    expProd d α δ 0 x = 1 - Real.exp (- x ^ δ) := by
  simp [expProd, box_zero]

/-- Infinite-volume limit $\lim_{L \to \infty} A_L(x) = \inf_{L \in \mathbb{N}} A_L(x)$. -/
noncomputable def expProdLim (d : ℕ) (α δ x : ℝ) : ℝ :=
  ⨅ L : ℕ, expProd d α δ L x

/-- Definitional unfolding of `expProdLim`. -/
theorem expProdLim_def (d : ℕ) (α δ x : ℝ) :
    expProdLim d α δ x = ⨅ L : ℕ, expProd d α δ L x :=
  rfl

private lemma exp_term_pos {d : ℕ} (α δ : ℝ) (n : Fin d → ℤ) {x : ℝ} (hx : 0 < x) :
    0 < (bracketInf n) ^ (α * δ) * x ^ δ :=
  mul_pos (Real.rpow_pos_of_pos (bracketInf_pos n) _) (Real.rpow_pos_of_pos hx _)

private lemma exp_factor_nonneg {d : ℕ} (α δ : ℝ) (n : Fin d → ℤ) {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 - Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ) := by
  have hle : Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ) ≤ 1 := by
    rw [neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (exp_term_pos α δ n hx).le)
  linarith

private lemma exp_factor_le_one {d : ℕ} (α δ : ℝ) (n : Fin d → ℤ) (x : ℝ) :
    1 - Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ) ≤ 1 := by
  linarith [Real.exp_pos (- (bracketInf n) ^ (α * δ) * x ^ δ)]

section ProductBasic

variable {d : ℕ} {α δ : ℝ}

/-- Nonnegativity of the finite-box product $A_L(x)$ for $x > 0$. -/
theorem expProd_nonneg {x : ℝ} (hx : 0 < x) (L : ℕ) : 0 ≤ expProd d α δ L x :=
  Finset.prod_nonneg fun n _ ↦ exp_factor_nonneg α δ n hx

/-- Upper bound $A_L(x) \le 1$ for $x > 0$. -/
theorem expProd_le_one {x : ℝ} (hx : 0 < x) (L : ℕ) : expProd d α δ L x ≤ 1 :=
  Finset.prod_le_one₀ (fun n _ ↦ exp_factor_nonneg α δ n hx)
    (fun n _ ↦ exp_factor_le_one α δ n x)

/-- Monotone decreasing property of $L \mapsto A_L(x)$ for $x > 0$. -/
theorem antitone_expProd {x : ℝ} (hx : 0 < x) : Antitone (fun L ↦ expProd d α δ L x) := by
  intro L₁ L₂ hL
  exact Finset.prod_le_prod_of_subset_of_le_one₀ (box_mono hL)
    (fun n _ ↦ exp_factor_nonneg α δ n hx)
    (fun n _ _ ↦ exp_factor_le_one α δ n x)

/-- Convergence $\lim_{L \to \infty} A_L(x) = \inf_{L \in \mathbb{N}} A_L(x)$ for $x > 0$. -/
theorem tendsto_expProd {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun L ↦ expProd d α δ L x) Filter.atTop (𝓝 (expProdLim d α δ x)) :=
  tendsto_atTop_ciInf (antitone_expProd hx) ⟨0, Set.forall_mem_range.mpr (expProd_nonneg hx)⟩

end ProductBasic

/-! ### 4. Asymptotic lower and upper bounds on `expProdLim` -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.prod_insert hjt]
    have hj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j t)
    have hj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j t)
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hprod_ge : 1 - ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 - a i) := ih ht0 ht1
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg ht0
    calc
      1 - (a j + ∑ i ∈ t, a i)
        ≤ 1 - a j - ∑ i ∈ t, a i + a j * ∑ i ∈ t, a i := by
          linarith [mul_nonneg hj0 hsum_nonneg]
      _ = (1 - a j) * (1 - ∑ i ∈ t, a i) := by ring
      _ ≤ (1 - a j) * ∏ i ∈ t, (1 - a i) :=
          mul_le_mul_of_nonneg_left hprod_ge (by linarith)

private lemma infNorm_ge_succ_of_mem_sdiff {d k : ℕ} {n : Fin d → ℤ}
    (hn : n ∈ box d (k + 1) \ box d k) :
    (k : ℝ) + 1 ≤ infNorm n := by
  rcases Finset.mem_sdiff.mp hn with ⟨hn1, hn0⟩
  rw [mem_box_iff] at hn1 hn0
  push Not at hn0
  rcases hn0 with ⟨i, hi⟩
  have habs : k + 1 ≤ Int.natAbs (n i) := by
    have h1 := hn1 i
    rw [abs_le] at h1
    rw [lt_abs] at hi
    rcases hi with hgt | hlt <;> omega
  have hsup : k + 1 ≤ Finset.univ.sup (fun j : Fin d ↦ Int.natAbs (n j)) :=
    habs.trans (Finset.le_sup (f := fun j : Fin d ↦ Int.natAbs (n j)) (Finset.mem_univ i))
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ infNorm n := by
    rw [infNorm_def]
    exact Nat.cast_le.mpr hsup
  simpa only [Nat.cast_add, Nat.cast_one] using hcast

private lemma sum_box_eq_zero_add_sdiff {d : ℕ} (f : (Fin d → ℤ) → ℝ) (L : ℕ) :
    ∑ n ∈ box d L, f n =
      f 0 + ∑ k ∈ Finset.range L, ∑ n ∈ box d (k + 1) \ box d k, f n := by
  induction L with
  | zero => simp [box_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have hsub : box d L ⊆ box d (L + 1) := box_mono (Nat.le_succ L)
    have hunion : box d L ∪ (box d (L + 1) \ box d L) = box d (L + 1) :=
      Finset.union_sdiff_of_subset hsub
    rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]

private lemma summable_shell_exp (d : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
      Real.exp (- c * (2 + (k : ℝ)) ^ s)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((d + 2 : ℝ) / s)
  have hNs : (d + 2 : ℝ) < (N : ℝ) * s := (div_lt_iff₀ hs).mp hN
  have hpseries : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  have hpseries_shift : Summable (fun k : ℕ ↦
      ((3 : ℝ) ^ d * ((N.factorial : ℝ) / c ^ N)) * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 2).mpr hpseries).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hpseries_shift
  set u : ℝ := 2 + (k : ℝ)
  have hu_eq : ((k + 2 : ℕ) : ℝ) = u := by
    simp only [u, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hu_eq]
  have hu1 : 1 ≤ u := by
    simp only [u]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hcard_le : ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d ≤ (3 : ℝ) ^ d * u ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcus_nonneg : 0 ≤ c * u ^ s := by positivity
  have hexp_ge : (c * u ^ s) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * u ^ s) :=
    Real.pow_div_factorial_le_exp (x := c * u ^ s) hcus_nonneg N
  have hpow_pos : 0 < (c * u ^ s) ^ N / (N.factorial : ℝ) := by positivity
  have hexp_neg_le :
      Real.exp (- c * u ^ s) ≤ ((N.factorial : ℝ) / c ^ N) * (u ^ s) ^ (- (N : ℝ)) := by
    rw [neg_mul, Real.exp_neg]
    have hinv : (Real.exp (c * u ^ s))⁻¹ ≤ ((c * u ^ s) ^ N / (N.factorial : ℝ))⁻¹ :=
      inv_anti₀ hpow_pos hexp_ge
    calc
      (Real.exp (c * u ^ s))⁻¹ ≤ ((c * u ^ s) ^ N / (N.factorial : ℝ))⁻¹ := hinv
      _ = ((N.factorial : ℝ) / c ^ N) * ((u ^ s) ^ N)⁻¹ := by
          rw [inv_div, mul_pow]
          ring
      _ = ((N.factorial : ℝ) / c ^ N) * (u ^ s) ^ (- (N : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hrpow_le : (u ^ s) ^ (- (N : ℝ)) ≤ u ^ (- (d + 2 : ℝ)) := by
    rw [← Real.rpow_mul hu_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    linarith
  calc
    ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * Real.exp (- c * u ^ s)
      ≤ ((3 : ℝ) ^ d * u ^ d) * (((N.factorial : ℝ) / c ^ N) * u ^ (- (d + 2 : ℝ))) := by
        refine mul_le_mul hcard_le (hexp_neg_le.trans ?_) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = ((3 : ℝ) ^ d * ((N.factorial : ℝ) / c ^ N)) * (u ^ d * u ^ (- (d + 2 : ℝ))) := by ring
    _ = ((3 : ℝ) ^ d * ((N.factorial : ℝ) / c ^ N)) * (u ^ 2)⁻¹ := by
        congr 1
        rw [← Real.rpow_natCast u d, ← Real.rpow_add hu_pos]
        have hexp : (d : ℝ) + - (d + 2 : ℝ) = - (2 : ℝ) := by ring
        rw [hexp, Real.rpow_neg hu_pos.le, Real.rpow_ofNat]

/-- Lower bound for $\lim_{L \to \infty} A_L(x)$: for $d \ge 1$, $\alpha > 0$, and $\delta > 0$,
there exists $C_1 > 0$ such that $1 - C_1 e^{-x^\delta} \le \lim_{L \to \infty} A_L(x)$ for all
$x \ge 1$. -/
theorem expProdLim_lower_bound {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C₁ > 0, ∀ x ≥ 1, 1 - C₁ * Real.exp (- x ^ δ) ≤ expProdLim d α δ x := by
  have hs : 0 < α * δ := mul_pos hα hδ
  set c₀ : ℝ := 1 - (2 : ℝ) ^ (- (α * δ))
  have hc₀ : 0 < c₀ := by
    have hlt : (2 : ℝ) ^ (- (α * δ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
    linarith
  have hsum : Summable (fun k : ℕ ↦ ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
      Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) :=
    summable_shell_exp d hs hc₀
  set S : ℝ := ∑' k : ℕ, ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
    Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  refine ⟨(d : ℝ) + S, by positivity, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxd1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
  refine le_ciInf fun L ↦ ?_
  let a : (Fin d → ℤ) → ℝ := fun n ↦ Real.exp (- (bracketInf n) ^ (α * δ) * x ^ δ)
  have hprod : 1 - ∑ n ∈ box d L, a n ≤ expProd d α δ L x := by
    refine one_sub_sum_le_prod_one_sub (box d L) a (fun n _ ↦ (Real.exp_pos _).le)
      (fun n _ ↦ ?_)
    have hpos := exp_term_pos α δ n hx0
    dsimp only [a]
    rw [neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le)
  have hdecomp : ∑ n ∈ box d L, a n =
      a 0 + ∑ k ∈ Finset.range L, ∑ n ∈ box d (k + 1) \ box d k, a n :=
    sum_box_eq_zero_add_sdiff a L
  have ha0 : a 0 = Real.exp (- x ^ δ) := by
    simp [a]
  have hshell_le : ∀ k ∈ Finset.range L,
      ∑ n ∈ box d (k + 1) \ box d k, a n ≤
        Real.exp (- x ^ δ) * (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
          Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) := by
    intro k _
    have hterm_le : ∀ n ∈ box d (k + 1) \ box d k,
        a n ≤ Real.exp (- x ^ δ) * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ)) := by
      intro n hn
      have hnorm : (k : ℝ) + 1 ≤ infNorm n := infNorm_ge_succ_of_mem_sdiff hn
      have h1norm : 2 + (k : ℝ) ≤ bracketInf n := by
        rw [bracketInf_def]
        linarith
      have hrpow_ge : (2 + (k : ℝ)) ^ (α * δ) ≤ (bracketInf n) ^ (α * δ) :=
        Real.rpow_le_rpow (by positivity) h1norm hs.le
      have htwo_le : (2 : ℝ) ≤ 2 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow_two : (2 : ℝ) ^ (α * δ) ≤ (2 + (k : ℝ)) ^ (α * δ) :=
        Real.rpow_le_rpow zero_le_two htwo_le hs.le
      have htwo_pos : 0 < (2 : ℝ) ^ (α * δ) := Real.rpow_pos_of_pos zero_lt_two _
      have hc₀_mul : 1 ≤ (1 - c₀) * (2 + (k : ℝ)) ^ (α * δ) := by
        have h1c : 1 - c₀ = ((2 : ℝ) ^ (α * δ))⁻¹ := by
          simp only [c₀, sub_sub_cancel, Real.rpow_neg zero_le_two]
        rw [h1c, inv_mul_eq_div, one_le_div htwo_pos]
        exact hrpow_two
      dsimp only [a]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hu_sub : 1 + c₀ * (2 + (k : ℝ)) ^ (α * δ) ≤ (2 + (k : ℝ)) ^ (α * δ) := by linarith
      have hx_mul :
          x ^ δ + c₀ * (2 + (k : ℝ)) ^ (α * δ) ≤ (bracketInf n) ^ (α * δ) * x ^ δ := by
        calc
          x ^ δ + c₀ * (2 + (k : ℝ)) ^ (α * δ)
            ≤ x ^ δ + (c₀ * (2 + (k : ℝ)) ^ (α * δ)) * x ^ δ := by
              have hnonneg : 0 ≤ c₀ * (2 + (k : ℝ)) ^ (α * δ) := by positivity
              nlinarith
          _ = (1 + c₀ * (2 + (k : ℝ)) ^ (α * δ)) * x ^ δ := by ring
          _ ≤ (2 + (k : ℝ)) ^ (α * δ) * x ^ δ :=
              mul_le_mul_of_nonneg_right hu_sub (by positivity)
          _ ≤ (bracketInf n) ^ (α * δ) * x ^ δ :=
              mul_le_mul_of_nonneg_right hrpow_ge (by positivity)
      linarith
    have hcard : (box d (k + 1) \ box d k).card ≤ (2 * (k + 1) + 1) ^ d :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_box d (k + 1))
    calc
      ∑ n ∈ box d (k + 1) \ box d k, a n
        ≤ ∑ _n ∈ box d (k + 1) \ box d k,
            Real.exp (- x ^ δ) * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((box d (k + 1) \ box d k).card : ℝ) *
            (Real.exp (- x ^ δ) * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) := by
          simp
      _ ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
            (Real.exp (- x ^ δ) * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) := by
          have hcard_cast : ((box d (k + 1) \ box d k).card : ℝ) ≤
              ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_cast (by positivity)
      _ = Real.exp (- x ^ δ) * (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d *
            Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) := by ring
  have hsum_shells :
      ∑ k ∈ Finset.range L, ∑ n ∈ box d (k + 1) \ box d k, a n ≤
        Real.exp (- x ^ δ) * S := by
    calc
      ∑ k ∈ Finset.range L, ∑ n ∈ box d (k + 1) \ box d k, a n
        ≤ ∑ k ∈ Finset.range L, Real.exp (- x ^ δ) *
            (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ))) :=
          Finset.sum_le_sum hshell_le
      _ = Real.exp (- x ^ δ) * ∑ k ∈ Finset.range L,
            ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ d * Real.exp (- c₀ * (2 + (k : ℝ)) ^ (α * δ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (- x ^ δ) * S := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact hsum.sum_le_tsum (Finset.range L) (fun k _ ↦ by positivity)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have htotal : ∑ n ∈ box d L, a n ≤ ((d : ℝ) + S) * Real.exp (- x ^ δ) := by
    rw [hdecomp, ha0]
    have hexp_pos : 0 < Real.exp (- x ^ δ) := Real.exp_pos _
    nlinarith
  linarith

/-- Upper bound for $\lim_{L \to \infty} A_L(x)$: for $d \ge 1$, $\alpha > 0$, and $\delta > 0$,
there exists $C_2 > 0$ such that
$\lim_{L \to \infty} A_L(x) \le \exp(- C_2 x^{-d / \alpha} e^{- 2 D_{\alpha, \delta} x^\delta})$
for all $x \ge 1$. -/
theorem expProdLim_upper_bound {d : ℕ} (hd : 1 ≤ d) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C₂ > 0, ∀ x ≥ 1, expProdLim d α δ x ≤
      Real.exp (- C₂ * x ^ (-(d : ℝ) / α) * Real.exp (- 2 * expDConst α δ * x ^ δ)) := by
  classical
  refine ⟨1, zero_lt_one, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let i₀ : Fin d := ⟨0, by omega⟩
  let n₀ : Fin d → ℤ := Pi.single i₀ 1
  have hn₀_mem : n₀ ∈ box d 1 := by
    rw [mem_box_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [n₀]
    · simp [n₀, hi]
  have hinf_le : infNorm n₀ ≤ 1 := by
    rw [infNorm_def]
    have hsup : Finset.univ.sup (fun i : Fin d ↦ Int.natAbs (n₀ i)) ≤ 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [n₀]
      · simp [n₀, hi]
    exact_mod_cast hsup
  have hbr_pow : (bracketInf n₀) ^ (α * δ) ≤ 2 * expDConst α δ := by
    rw [bracketInf_def]
    calc
      (1 + infNorm n₀) ^ (α * δ)
        ≤ expDConst α δ * (1 + (infNorm n₀) ^ (α * δ)) :=
          one_add_rpow_le_expDConst hα hδ (infNorm_nonneg n₀)
      _ ≤ expDConst α δ * (1 + 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (expDConst_pos α δ).le
          exact Real.rpow_le_one (infNorm_nonneg n₀) hinf_le (mul_pos hα hδ).le
      _ = 2 * expDConst α δ := by ring
  have hlim_le_one : expProdLim d α δ x ≤ expProd d α δ 1 x :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr (expProd_nonneg hx0)⟩ 1
  have hprod_le_single : expProd d α δ 1 x ≤
      1 - Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ) := by
    rw [expProd_def, ← Finset.mul_prod_erase (box d 1) _ hn₀_mem]
    refine mul_le_of_le_one_right (exp_factor_nonneg α δ n₀ hx0) ?_
    exact Finset.prod_le_one₀ (fun n _ ↦ exp_factor_nonneg α δ n hx0)
      (fun n _ ↦ exp_factor_le_one α δ n x)
  have h1_sub_le_exp : 1 - Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ) ≤
      Real.exp (- Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ)) := by
    linarith [Real.add_one_le_exp (- Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ))]
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrpow_le_one : x ^ (- (d : ℝ) / α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd_pos.le) hα.le)
  have hxd_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hexp_inner_le : Real.exp (- 2 * expDConst α δ * x ^ δ) ≤
      Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod_le : 1 * x ^ (- (d : ℝ) / α) * Real.exp (- 2 * expDConst α δ * x ^ δ) ≤
      Real.exp (- (bracketInf n₀) ^ (α * δ) * x ^ δ) := by
    rw [one_mul]
    exact (mul_le_mul hrpow_le_one hexp_inner_le (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul _)
  exact ((hlim_le_one.trans hprod_le_single).trans h1_sub_le_exp).trans
    (Real.exp_le_exp.mpr (by linarith))

end Papers.arxiv_2204_13947
