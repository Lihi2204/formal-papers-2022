module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   vaccination at high reproductive numbers: sharp transitions and counter-intuitive
   allocations", arXiv:2202.03909 (v1), https://arxiv.org/abs/2202.03909, DOI:
   https://doi.org/10.1098/rspb.2022.1525. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_03909.HighR0FixedPoint
public import Papers.arxiv_2202_03909.ModelAndFinalSize
public import Papers.arxiv_2202_03909.TwoGroupSetup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# High-$R_0$ Asymptotics, Theorem 1, and Conjecture 1 Analysis

This module formalizes the single-term survivor asymptotics (including the two-group counterexample
showing why the uniform single-term ratio lemma requires an exposure-gap hypothesis), the
unconditional high-$R_0$ optimality proof of Theorem 1 for the greedy low-exposure allocation
$\vec{v}^*$, the threshold reproduction number $R_{\mathrm{threshold}}$, and Conjecture 1
(verified in the two-group homogeneous-mixing model) from Sections 2, 4, 5.3, Appendix A.2--A.3,
and Appendix C of Nir Gavish and Guy Katriel, *"Optimal vaccination at high reproductive numbers:
sharp transitions and counter-intuitive allocations"* (`arXiv:2202.03909v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2202_03909.asymptotic_survivor_ratio_uniform_of_gap`,
  `Papers.arxiv_2202_03909.asymptotic_survivor_ratio_at_asymptoticAllocation`, and
  `Papers.arxiv_2202_03909.lemma_SIasymptotic_counterexample`: repaired single-term vaccinated
  survivor asymptotics (uniformly on $\mathcal{V}$ under $\varepsilon \max_k e_k < \min_j e_j$,
  and unconditionally at $\vec{v}^*$) together with a counterexample in the two-group model showing
  that the single-term ratio diverges to $+\infty$ when $\varepsilon e_2 > e_1$ and $v_1 = 0$.
* `Papers.arxiv_2202_03909.asymptoticAllocation_nearly_optimal_beta`,
  `Papers.arxiv_2202_03909.asymptoticAllocation_nearly_optimal_R0`, and
  `Papers.arxiv_2202_03909.relativeSurvivorError_isBigO_exp_R0`: unconditional proof that
  $\vec{v}^*$ achieves relative survivor error $O(e^{-c R_0})$ as $R_0 \to \infty$.
* `Papers.arxiv_2202_03909.nextGenerationR0_homogeneousMixing`,
  `Papers.arxiv_2202_03909.nextGenerationR0_twoGroup_eq_twoGroupR0`, and
  `Papers.arxiv_2202_03909.nextGenerationR0_twoGroup_lt_multiGroupR0`: exact spectral-radius
  evaluations for rank-1/diagonal matrices and homogeneous mixing, agreement of
  `nextGenerationR0` with `twoGroupR0` on the two-group homogeneous-mixing model, and strict
  discrepancy with Section 5.1's `multiGroupR0`.
* `Papers.arxiv_2202_03909.thresholdR0`,
  `Papers.arxiv_2202_03909.IsEventuallyExactOptimalAllocation`, and
  `Papers.arxiv_2202_03909.isEventuallyExactOptimalAllocation_twoGroup`: Appendix C threshold
  $R_{\mathrm{threshold}}$ (in terms of `nextGenerationR0`), Section 4 Conjecture 1, and
  verification of Conjecture 1 in the two-group homogeneous-mixing model.

## Source correspondence

* Section 5.3, Lemma `\label{lem:asymptotic}` and Appendix A.2, Lemma `\label{lem:SIasymptotic}`:
  `asymptotic_survivor_ratio_uniform_of_gap`,
  `asymptotic_survivor_ratio_at_asymptoticAllocation`, `lemma_SIasymptotic_counterexample`.
* Section 2, Theorem `\label{thm:main_asymptotic}`, Equation `\label{eq:error}`, and Appendix A.3,
  Equations `\label{ee1}`--`\label{ee4}`: `relativeSurvivorError`,
  `one_sub_finalSize_le_one_sub_asymptoticAllocation`,
  `asymptoticAllocation_nearly_optimal_beta`, `asymptoticAllocation_nearly_optimal_R0`,
  `relativeSurvivorError_isBigO_exp_beta`, `relativeSurvivorError_isBigO_exp_R0`.
* Section 4 Conjecture 1 and Appendix C Equation `\label{eq:SIerror}`:
  `minMultiGroupFinalSize`, `optimalRelativeSurvivorError`, `thresholdR0`,
  `exists_lt_tol_of_thresholdR0`, `thresholdR0_reducible_pos`,
  `IsEventuallyExactOptimalAllocation`, `isEventuallyExactOptimalAllocation_twoGroup`.
-/

public section

open Filter Topology BigOperators Matrix Asymptotics

namespace Papers.arxiv_2202_03909

/-! ### Section 4: Single-term survivor asymptotics and two-group counterexample -/

/-- Shared upper bound for the unvaccinated survivor sum $\sum_j (N_j - v_j)
\exp(-(\beta/\gamma) e_j) \le \exp(-(\beta/\gamma) e_0)$ when $e_0 \le e_j$ for all $j$. -/
private theorem unvac_sum_le_exp_min {n : ℕ} {N e alloc : Fin n → ℝ} {β γ e₀ : ℝ}
    (hN_sum : ∑ j, N j = 1) (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : 0 ≤ β) (hγ : 0 < γ) (he₀ : ∀ j, e₀ ≤ e j) :
    ∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j) ≤ Real.exp (-(β / γ) * e₀) := by
  calc
    ∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j)
        ≤ ∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e₀) := by
      refine Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sub_nonneg.2 (halloc j).2)
      nlinarith [mul_le_mul_of_nonneg_left (he₀ j) (div_nonneg hβ hγ.le)]
    _ = (∑ j, (N j - alloc j)) * Real.exp (-(β / γ) * e₀) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j, N j) * Real.exp (-(β / γ) * e₀) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ by linarith [(halloc j).1])
        (Real.exp_pos _).le
    _ = Real.exp (-(β / γ) * e₀) := by rw [hN_sum, one_mul]

/-- Shared exponential product bound: $(1 + C_1 e^{-c_1 \beta})(1 + C_2 e^{-c_2 \beta}) \le 1 +
(C_1 + C_2 (1 + C_1)) e^{-\min(c_1, c_2)\beta}$ for $\beta \ge 0$. -/
private theorem one_add_exp_mul_one_add_exp_le {c₁ c₂ C₁ C₂ β : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hβ : 0 ≤ β) :
    (1 + C₁ * Real.exp (-c₁ * β)) * (1 + C₂ * Real.exp (-c₂ * β)) ≤
      1 + (C₁ + C₂ * (1 + C₁)) * Real.exp (-min c₁ c₂ * β) := by
  have hexp₁ : Real.exp (-c₁ * β) ≤ Real.exp (-min c₁ c₂ * β) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hβ)
  have hexp₂ : Real.exp (-c₂ * β) ≤ Real.exp (-min c₁ c₂ * β) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hβ)
  have hexp₁_le1 : Real.exp (-c₁ * β) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc₁.le) hβ)
  have hmid : 1 + C₁ * Real.exp (-c₁ * β) ≤ 1 + C₁ := by
    linarith [mul_le_mul_of_nonneg_left hexp₁_le1 hC₁]
  have h1 := mul_le_mul_of_nonneg_left hexp₁ hC₁
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hmid hC₂) hexp₂ (Real.exp_pos _).le
    (mul_nonneg hC₂ (by linarith))
  linarith

/-- Shared quotient-of-exponentials identity
$\exp(-a \beta) / (v_0 \exp(-b \beta)) = (1 / v_0) \exp(-(a - b)\beta)$. -/
private theorem exp_div_mul_exp_eq (v₀ a b β : ℝ) :
    Real.exp (-a * β) / (v₀ * Real.exp (-b * β)) = (1 / v₀) * Real.exp (-(a - b) * β) := by
  rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show -(-b * β) = b * β by ring]
  calc
    Real.exp (-a * β) * (v₀⁻¹ * Real.exp (b * β))
        = (1 / v₀) * (Real.exp (-a * β) * Real.exp (b * β)) := by ring
    _ = (1 / v₀) * Real.exp (-(a - b) * β) := by
      rw [← Real.exp_add]; congr 2; ring

/-- Repaired uniform single-term asymptotic: under the exposure-gap condition
$\varepsilon \max_k e_k < \min_j e_j$, the ratio $(1 - Z(\beta, \vec{v})) /
\mathrm{linearSurvivorObjective}(e, \varepsilon, \beta, \gamma, \vec{v})$ satisfies $1 +
O(e^{-c\beta})$ uniformly over all feasible allocations $\vec{v} \in \mathcal{V}$. -/
theorem asymptotic_survivor_ratio_uniform_of_gap {n : ℕ} [NeZero n] {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ) (hv₀ : 0 < v)
    (hgap : ∀ j k, ε * exposureIndex C σ η k < exposureIndex C σ η j) :
    let D := transmissionMatrix N σ η C
    let e := exposureIndex C σ η
    ∃ c > 0, ∃ C₀ > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε,
      ∀ β ≥ β₀, ∀ alloc ∈ feasibleAllocations N v,
        0 ≤ (1 - multiGroupFinalSize N D β γ ε alloc) /
            linearSurvivorObjective e ε β γ alloc - 1 ∧
        |(1 - multiGroupFinalSize N D β γ ε alloc) /
            linearSurvivorObjective e ε β γ alloc - 1| ≤ C₀ * Real.exp (-c * β) := by
  let D := transmissionMatrix N σ η C
  let e := exposureIndex C σ η
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have he_eq : ∀ j, ∑ k, D j k * N k = e j := sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ (he_eq j).symm ▸ he j
  obtain ⟨c₁, hc₁, C₁, hC₁, β₁, hβ₁, htwo⟩ :=
    one_sub_finalSize_le_twoTermSurvivor_mul hN hN_sum hD hrow he_eq hε₀ hε₁ hγ
  let eMin := Finset.univ.inf' Finset.univ_nonempty e
  let eMax := Finset.univ.sup' Finset.univ_nonempty e
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty e
  have hgap_ext : ε * eMax < eMin := by
    dsimp only [eMin, eMax]; rw [hj₀, hk₀]; exact hgap j₀ k₀
  let c₂ := (eMin - ε * eMax) / γ
  have hc₂ : 0 < c₂ := div_pos (sub_pos.2 hgap_ext) hγ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + (1 / v) * (1 + C₁), by positivity,
    max β₁ 0, le_trans hβ₁ (le_max_left _ _), fun β hβ alloc halloc ↦ ?_⟩
  rw [mem_feasibleAllocations_iff] at halloc
  have hβ₁_le : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_nn : 0 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans hβ₁ hβ₁_le
  have hlin_ge : v * Real.exp (-ε * (β / γ) * eMax) ≤ linearSurvivorObjective e ε β γ alloc := by
    rw [linearSurvivorObjective_apply]
    calc
      v * Real.exp (-ε * (β / γ) * eMax)
          = ∑ j, alloc j * Real.exp (-ε * (β / γ) * eMax) := by rw [← Finset.sum_mul, halloc.2]
      _ ≤ ∑ j, alloc j * Real.exp (-ε * (β / γ) * e j) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (halloc.1 j).1
        nlinarith [mul_le_mul_of_nonneg_left (Finset.le_sup' e (Finset.mem_univ j))
          (mul_nonneg hε₀.le (div_nonneg hβ_nn hγ.le))]
  have hlin_pos : 0 < linearSurvivorObjective e ε β γ alloc :=
    lt_of_lt_of_le (mul_pos hv₀ (Real.exp_pos _)) hlin_ge
  have hlow_lin : linearSurvivorObjective e ε β γ alloc ≤
      1 - multiGroupFinalSize N D β γ ε alloc := le_trans
    (linearSurvivorObjective_le_twoTermSurvivor fun j ↦ (halloc.1 j).2)
    (twoTermSurvivor_le_one_sub_finalSize hN hN_sum hD hrow he_eq hε₀ hε₁ hγ halloc.1 hβ_box)
  have hge1 : 0 ≤ (1 - multiGroupFinalSize N D β γ ε alloc) /
      linearSurvivorObjective e ε β γ alloc - 1 := by linarith [(one_le_div hlin_pos).2 hlow_lin]
  refine ⟨hge1, ?_⟩
  rw [abs_of_nonneg hge1]
  have hunvac_le := unvac_sum_le_exp_min (e := e) (e₀ := eMin) hN_sum halloc.1 hβ_nn hγ
    fun j ↦ Finset.inf'_le e (Finset.mem_univ j)
  have hunvac_div : (∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j)) /
      linearSurvivorObjective e ε β γ alloc ≤ (1 / v) * Real.exp (-c₂ * β) := by
    refine le_trans (div_le_div₀ (Real.exp_pos _).le hunvac_le
      (mul_pos hv₀ (Real.exp_pos _)) hlin_ge) (le_of_eq ?_)
    rw [show -(β / γ) * eMin = -(eMin / γ) * β by ring,
      show -ε * (β / γ) * eMax = -(ε * eMax / γ) * β by ring,
      exp_div_mul_exp_eq]
    congr 2; dsimp only [c₂]; ring
  have htwo_eq : twoTermSurvivor N e ε β γ alloc =
      (∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j)) +
        linearSurvivorObjective e ε β γ alloc := by
    rw [twoTermSurvivor_apply, linearSurvivorObjective_apply, ← Finset.sum_add_distrib]
  have htwo_div : twoTermSurvivor N e ε β γ alloc / linearSurvivorObjective e ε β γ alloc ≤
      1 + (1 / v) * Real.exp (-c₂ * β) := by
    rw [htwo_eq, add_div, div_self hlin_pos.ne']; linarith
  have hprod : (1 - multiGroupFinalSize N D β γ ε alloc) / linearSurvivorObjective e ε β γ alloc ≤
      (1 + C₁ * Real.exp (-c₁ * β)) * (1 + (1 / v) * Real.exp (-c₂ * β)) := by
    have h1 := div_le_div_of_nonneg_right (htwo β hβ₁_le alloc halloc.1) hlin_pos.le
    rw [← mul_div_assoc'] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left htwo_div (by positivity))
  linarith [one_add_exp_mul_one_add_exp_le hc₁ hC₁.le (one_div_nonneg.2 hv₀.le) hβ_nn
    (c₂ := c₂)]

/-- Unconditional single-term vaccinated survivor asymptotic at the greedy low-exposure
allocation $\vec{v}^*$, requiring only monotone exposure indices $e_0 \le \dots \le e_{n-1}$ and
$0 < \varepsilon < 1$. -/
theorem asymptotic_survivor_ratio_at_asymptoticAllocation {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1) :
    let D := transmissionMatrix N σ η C
    let e := exposureIndex C σ η
    let vStar := asymptoticAllocation N v
    ∃ c > 0, ∃ C₀ > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε, ∀ β ≥ β₀,
      0 ≤ (1 - multiGroupFinalSize N D β γ ε vStar) /
          linearSurvivorObjective e ε β γ vStar - 1 ∧
      |(1 - multiGroupFinalSize N D β γ ε vStar) /
          linearSurvivorObjective e ε β γ vStar - 1| ≤ C₀ * Real.exp (-c * β) := by
  let D := transmissionMatrix N σ η C
  let e := exposureIndex C σ η
  let vStar := asymptoticAllocation N v
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have he_eq : ∀ j, ∑ k, D j k * N k = e j := sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ (he_eq j).symm ▸ he j
  obtain ⟨c₁, hc₁, C₁, hC₁, β₁, hβ₁, htwo⟩ :=
    one_sub_finalSize_le_twoTermSurvivor_mul hN hN_sum hD hrow he_eq hε₀ hε₁.le hγ
  have hvStar_mem := mem_feasibleAllocations_iff.1
    (asymptoticAllocation_mem_feasibleAllocations (fun j ↦ (hN j).le) hv₀.le (hN_sum.symm ▸ hvN))
  have hvStar0 : 0 < vStar 0 := asymptoticAllocation_zero_pos (hN 0) hv₀
  let c₂ := (1 - ε) * e 0 / γ
  have hc₂ : 0 < c₂ := div_pos (mul_pos (sub_pos.2 hε₁) (he 0)) hγ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + (1 / vStar 0) * (1 + C₁), by positivity,
    max β₁ 0, le_trans hβ₁ (le_max_left _ _), fun β hβ ↦ ?_⟩
  have hβ₁_le : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_nn : 0 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans hβ₁ hβ₁_le
  have hlin_ge : vStar 0 * Real.exp (-ε * (β / γ) * e 0) ≤
      linearSurvivorObjective e ε β γ vStar := by
    rw [linearSurvivorObjective_apply]
    exact Finset.single_le_sum (f := fun j ↦ vStar j * Real.exp (-ε * (β / γ) * e j))
      (fun j _ ↦ mul_nonneg (hvStar_mem.1 j).1 (Real.exp_pos _).le) (Finset.mem_univ 0)
  have hlin_pos : 0 < linearSurvivorObjective e ε β γ vStar :=
    lt_of_lt_of_le (mul_pos hvStar0 (Real.exp_pos _)) hlin_ge
  have hlow_lin : linearSurvivorObjective e ε β γ vStar ≤
      1 - multiGroupFinalSize N D β γ ε vStar := le_trans
    (linearSurvivorObjective_le_twoTermSurvivor fun j ↦ (hvStar_mem.1 j).2)
    (twoTermSurvivor_le_one_sub_finalSize hN hN_sum hD hrow he_eq hε₀ hε₁.le hγ
      hvStar_mem.1 hβ_box)
  have hge1 : 0 ≤ (1 - multiGroupFinalSize N D β γ ε vStar) /
      linearSurvivorObjective e ε β γ vStar - 1 := by linarith [(one_le_div hlin_pos).2 hlow_lin]
  refine ⟨hge1, ?_⟩
  rw [abs_of_nonneg hge1]
  have hunvac_le := unvac_sum_le_exp_min (e := e) (e₀ := e 0) hN_sum hvStar_mem.1 hβ_nn hγ
    fun j ↦ he_mono (Fin.zero_le j)
  have hunvac_div : (∑ j, (N j - vStar j) * Real.exp (-(β / γ) * e j)) /
      linearSurvivorObjective e ε β γ vStar ≤ (1 / vStar 0) * Real.exp (-c₂ * β) := by
    refine le_trans (div_le_div₀ (Real.exp_pos _).le hunvac_le
      (mul_pos hvStar0 (Real.exp_pos _)) hlin_ge) (le_of_eq ?_)
    rw [show -(β / γ) * e 0 = -(e 0 / γ) * β by ring,
      show -ε * (β / γ) * e 0 = -(ε * e 0 / γ) * β by ring, exp_div_mul_exp_eq]
    congr 2; dsimp only [c₂]; ring
  have htwo_eq : twoTermSurvivor N e ε β γ vStar =
      (∑ j, (N j - vStar j) * Real.exp (-(β / γ) * e j)) +
        linearSurvivorObjective e ε β γ vStar := by
    rw [twoTermSurvivor_apply, linearSurvivorObjective_apply, ← Finset.sum_add_distrib]
  have htwo_div : twoTermSurvivor N e ε β γ vStar / linearSurvivorObjective e ε β γ vStar ≤
      1 + (1 / vStar 0) * Real.exp (-c₂ * β) := by
    rw [htwo_eq, add_div, div_self hlin_pos.ne']; linarith
  have hprod : (1 - multiGroupFinalSize N D β γ ε vStar) / linearSurvivorObjective e ε β γ vStar ≤
      (1 + C₁ * Real.exp (-c₁ * β)) * (1 + (1 / vStar 0) * Real.exp (-c₂ * β)) := by
    have h1 := div_le_div_of_nonneg_right (htwo β hβ₁_le vStar hvStar_mem.1) hlin_pos.le
    rw [← mul_div_assoc'] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left htwo_div (by positivity))
  linarith [one_add_exp_mul_one_add_exp_le hc₁ hC₁.le (one_div_nonneg.2 hvStar0.le) hβ_nn
    (c₂ := c₂)]

/-- Two-group counterexample population vector $N = (1/2, 1/2)$. -/
noncomputable def counterexampleN : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Two-group counterexample susceptibility vector $\sigma = (1, 2)$. -/
def counterexampleSigma : Fin 2 → ℝ := ![1, 2]

/-- Two-group counterexample infectivity vector $\eta = (1, 1)$. -/
def counterexampleEta : Fin 2 → ℝ := ![1, 1]

/-- Two-group counterexample homogeneous contact matrix $C_{jk} = 1/2$. -/
noncomputable def counterexampleC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

/-- Two-group counterexample feasible vaccine allocation $\vec{v} = (0, 2/5)$ leaving the
low-exposure group unvaccinated. -/
noncomputable def counterexampleAlloc : Fin 2 → ℝ := ![0, 2 / 5]

/-- Explicit counterexample showing that the uniform single-term asymptotic statement fails without
an exposure-gap hypothesis: on the two-group model with $N = (1/2, 1/2)$, $e = (1, 2)$,
$\varepsilon = 4/5 \in (0, 1)$, $\gamma = 1$, $v = 2/5$, and $\vec{v} = (0, 2/5) \in \mathcal{V}$,
the ratio $(1 - Z(\beta, \vec{v})) / \sum_j v_j \exp(-\varepsilon \beta e_j)$ grows at least as
$(5/4) e^{3\beta/5} \to +\infty$ as $\beta \to \infty$ and is not $1 + O(e^{-c\beta})$. -/
theorem lemma_SIasymptotic_counterexample :
    let N := counterexampleN
    let σ := counterexampleSigma
    let η := counterexampleEta
    let C := counterexampleC
    let D := transmissionMatrix N σ η C
    let e := exposureIndex C σ η
    let ε : ℝ := 4 / 5
    let γ : ℝ := 1
    let v : ℝ := 2 / 5
    let alloc := counterexampleAlloc
    (∀ j, 0 < N j) ∧ ∑ j, N j = 1 ∧ (∀ j, 0 < σ j) ∧ (∀ j, 0 < η j) ∧
      (∀ j k, 0 < C j k) ∧ (0 < ε ∧ ε < 1) ∧ (0 < v ∧ v < 1 / 2) ∧
      e 0 = 1 ∧ e 1 = 2 ∧ StrictMono e ∧ alloc ∈ feasibleAllocations N v ∧
      (∀ β ≥ highBetaThreshold N D γ ε,
        (5 / 4 : ℝ) * Real.exp ((3 / 5 : ℝ) * β) ≤
          (1 - multiGroupFinalSize N D β γ ε alloc) / linearSurvivorObjective e ε β γ alloc) ∧
      Tendsto (fun β ↦ (1 - multiGroupFinalSize N D β γ ε alloc) /
          linearSurvivorObjective e ε β γ alloc) atTop atTop ∧
      ¬ ∃ c > 0, (fun β ↦ (1 - multiGroupFinalSize N D β γ ε alloc) /
          linearSurvivorObjective e ε β γ alloc - 1) =O[atTop] fun β ↦ Real.exp (-c * β) := by
  dsimp only
  have hN : ∀ j, 0 < counterexampleN j := fun j ↦ by fin_cases j <;> simp [counterexampleN]
  have hN_sum : ∑ j, counterexampleN j = 1 := by
    simp [counterexampleN, Fin.sum_univ_two]; norm_num
  have hσ : ∀ j, 0 < counterexampleSigma j := fun j ↦ by
    fin_cases j <;> simp [counterexampleSigma]
  have hη : ∀ j, 0 < counterexampleEta j := fun j ↦ by
    fin_cases j <;> simp [counterexampleEta]
  have hC : ∀ j k, 0 < counterexampleC j k := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [counterexampleC]
  have he0 : exposureIndex counterexampleC counterexampleSigma counterexampleEta 0 = 1 := by
    simp [exposureIndex_apply, counterexampleC, counterexampleSigma, counterexampleEta,
      Fin.sum_univ_two]
    norm_num
  have he1 : exposureIndex counterexampleC counterexampleSigma counterexampleEta 1 = 2 := by
    simp [exposureIndex_apply, counterexampleC, counterexampleSigma, counterexampleEta,
      Fin.sum_univ_two]
    norm_num
  have he_strict :
      StrictMono (exposureIndex counterexampleC counterexampleSigma counterexampleEta) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have halloc : counterexampleAlloc ∈ feasibleAllocations counterexampleN (2 / 5) := by
    rw [mem_feasibleAllocations_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [counterexampleAlloc, counterexampleN]; norm_num
    · simp [counterexampleAlloc, Fin.sum_univ_two]
  have halloc_mem := mem_feasibleAllocations_iff.1 halloc
  let D := transmissionMatrix counterexampleN counterexampleSigma counterexampleEta counterexampleC
  let e := exposureIndex counterexampleC counterexampleSigma counterexampleEta
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦
    transmissionMatrix_nonneg (hN k).le (hσ j).le (hη k).le (hC j k).le
  have he_eq : ∀ j, ∑ k, D j k * counterexampleN k = e j :=
    sum_transmissionMatrix_mul counterexampleC (fun k ↦ (hN k).ne')
  have he0' : e 0 = 1 := he0
  have he1' : e 1 = 2 := he1
  have hrow : ∀ j, 0 < ∑ k, D j k * counterexampleN k := fun j ↦ by
    rw [he_eq j]; fin_cases j
    · simp [he0']
    · simp [he1']
  have hlow_ratio : ∀ β ≥ highBetaThreshold counterexampleN D 1 (4 / 5),
      (5 / 4 : ℝ) * Real.exp ((3 / 5 : ℝ) * β) ≤
        (1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5) counterexampleAlloc) /
          linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc := by
    intro β hβ
    have htwo_le := twoTermSurvivor_le_one_sub_finalSize hN hN_sum hD hrow he_eq
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) ≤ 1) one_pos halloc_mem.1 hβ
    have hterm0 : (1 / 2 : ℝ) * Real.exp (-β) ≤
        twoTermSurvivor counterexampleN e (4 / 5) β 1 counterexampleAlloc := by
      rw [twoTermSurvivor_apply, Fin.sum_univ_two]
      have ha0 : counterexampleN 0 - counterexampleAlloc 0 = 1 / 2 := by
        simp [counterexampleN, counterexampleAlloc]
      have ha1_nn : 0 ≤ (counterexampleN 1 - counterexampleAlloc 1) * Real.exp (-(β / 1) * e 1) +
          counterexampleAlloc 1 * Real.exp (-(4 / 5) * (β / 1) * e 1) :=
        add_nonneg (mul_nonneg (sub_nonneg.2 (halloc_mem.1 1).2) (Real.exp_pos _).le)
          (mul_nonneg (halloc_mem.1 1).1 (Real.exp_pos _).le)
      have ha0_nn : 0 ≤ counterexampleAlloc 0 * Real.exp (-(4 / 5) * (β / 1) * e 0) :=
        mul_nonneg (halloc_mem.1 0).1 (Real.exp_pos _).le
      rw [ha0, div_one, he0'] at *; simp only [mul_one] at ha0_nn ⊢; linarith
    have hlin_eq : linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc =
        (2 / 5 : ℝ) * Real.exp (-(8 / 5 : ℝ) * β) := by
      rw [linearSurvivorObjective_apply, Fin.sum_univ_two]
      have hc0 : counterexampleAlloc 0 = 0 := rfl
      have hc1 : counterexampleAlloc 1 = 2 / 5 := rfl
      rw [hc0, hc1, zero_mul, zero_add, div_one, he1']; ring_nf
    rw [hlin_eq, le_div_iff₀ (by positivity : 0 < (2 / 5 : ℝ) * Real.exp (-(8 / 5 : ℝ) * β))]
    calc
      (5 / 4 : ℝ) * Real.exp ((3 / 5 : ℝ) * β) * ((2 / 5 : ℝ) * Real.exp (-(8 / 5 : ℝ) * β))
          = (1 / 2 : ℝ) * (Real.exp ((3 / 5 : ℝ) * β) * Real.exp (-(8 / 5 : ℝ) * β)) := by ring
      _ = (1 / 2 : ℝ) * Real.exp (-β) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5) counterexampleAlloc :=
        le_trans hterm0 htwo_le
  have htend : Tendsto (fun β ↦ (1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5)
      counterexampleAlloc) / linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc)
      atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨_, hlow_ratio⟩)
      (Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))))
  have hnot : ¬ ∃ c > 0, (fun β ↦ (1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5)
      counterexampleAlloc) / linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc - 1)
      =O[atTop] fun β ↦ Real.exp (-c * β) := by
    rintro ⟨c, hc, hO⟩
    obtain ⟨M, hM⟩ := hO.bound
    have hev : ∀ᶠ β : ℝ in atTop, Real.exp (-c * β) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) hβ)
    have hbdd : ∀ᶠ β : ℝ in atTop,
        (1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5) counterexampleAlloc) /
          linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc ≤ max M 0 + 1 := by
      filter_upwards [hM, hev] with β hMβ hexp1
      have h1 : ‖(1 - multiGroupFinalSize counterexampleN D β 1 (4 / 5) counterexampleAlloc) /
            linearSurvivorObjective e (4 / 5) β 1 counterexampleAlloc - 1‖ ≤ max M 0 * 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hMβ
        exact le_trans hMβ (le_trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
          (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left hexp1 (le_max_right M 0)))
      rw [Real.norm_eq_abs, abs_le] at h1; linarith
    obtain ⟨β, hβ1, hβ2⟩ := ((htend.eventually_gt_atTop (max M 0 + 1)).and hbdd).exists
    linarith
  exact ⟨hN, hN_sum, hσ, hη, hC, by norm_num, by norm_num, he0, he1, he_strict, halloc,
    hlow_ratio, htend, hnot⟩

/-! ### Section 5: Unconditional proof of Theorem 1 ($\beta \to \infty$ and $R_0 \to \infty$) -/

/-- Relative survivor error $E = \frac{Z(R_0, \vec{v}^*) - Z(R_0, \vec{v}_{\mathrm{optimal}})}{1 -
Z(R_0, \vec{v}_{\mathrm{optimal}})}$ measuring the sub-optimality of $\vec{v}^*$ relative to an
optimal vaccine allocation $\vec{v}_{\mathrm{optimal}}$. -/
noncomputable def relativeSurvivorError {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (vStar vOpt : Fin n → ℝ) : ℝ :=
  (multiGroupFinalSize N D β γ ε vStar - multiGroupFinalSize N D β γ ε vOpt) /
    (1 - multiGroupFinalSize N D β γ ε vOpt)

/-- Unfolding lemma for `relativeSurvivorError`. -/
theorem relativeSurvivorError_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (vStar vOpt : Fin n → ℝ) :
    relativeSurvivorError N D β γ ε vStar vOpt =
      (multiGroupFinalSize N D β γ ε vStar - multiGroupFinalSize N D β γ ε vOpt) /
        (1 - multiGroupFinalSize N D β γ ε vOpt) := by
  rfl

/-- Evaluation simp lemma for `relativeSurvivorError`. -/
@[simp]
theorem relativeSurvivorError_apply {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (vStar vOpt : Fin n → ℝ) :
    relativeSurvivorError N D β γ ε vStar vOpt =
      (multiGroupFinalSize N D β γ ε vStar - multiGroupFinalSize N D β γ ε vOpt) /
        (1 - multiGroupFinalSize N D β γ ε vOpt) := by
  rfl

/-- Unconditional uniform survivor comparison: assuming non-decreasing exposure indices
$e_0 \le \dots \le e_{n-1}$, for every feasible allocation $\vec{v} \in \mathcal{V}$,
$1 - Z(\beta, \vec{v}) \le (1 + C e^{-c\beta}) (1 - Z(\beta, \vec{v}^*))$. -/
theorem one_sub_finalSize_le_one_sub_asymptoticAllocation {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1) :
    let D := transmissionMatrix N σ η C
    let vStar := asymptoticAllocation N v
    ∃ c > 0, ∃ C₀ > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε,
      ∀ β ≥ β₀, ∀ alloc ∈ feasibleAllocations N v,
        1 - multiGroupFinalSize N D β γ ε alloc ≤
          (1 + C₀ * Real.exp (-c * β)) * (1 - multiGroupFinalSize N D β γ ε vStar) := by
  let D := transmissionMatrix N σ η C
  let e := exposureIndex C σ η
  let vStar := asymptoticAllocation N v
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have he_eq : ∀ j, ∑ k, D j k * N k = e j := sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ (he_eq j).symm ▸ he j
  obtain ⟨c₁, hc₁, C₁, hC₁, β₁, hβ₁, htwo⟩ :=
    one_sub_finalSize_le_twoTermSurvivor_mul hN hN_sum hD hrow he_eq hε₀ hε₁.le hγ
  have hvStar_mem := mem_feasibleAllocations_iff.1
    (asymptoticAllocation_mem_feasibleAllocations (fun j ↦ (hN j).le) hv₀.le (hN_sum.symm ▸ hvN))
  have hvStar0 : 0 < vStar 0 := asymptoticAllocation_zero_pos (hN 0) hv₀
  let c₂ := (1 - ε) * e 0 / γ
  have hc₂ : 0 < c₂ := div_pos (mul_pos (sub_pos.2 hε₁) (he 0)) hγ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + (1 / vStar 0) * (1 + C₁), by positivity,
    max β₁ 0, le_trans hβ₁ (le_max_left _ _), fun β hβ alloc halloc ↦ ?_⟩
  have hβ₁_le : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_nn : 0 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans hβ₁ hβ₁_le
  have halloc_mem := mem_feasibleAllocations_iff.1 halloc
  have hunvac_le := unvac_sum_le_exp_min (e := e) hN_sum halloc_mem.1 hβ_nn hγ
    fun j ↦ he_mono (Fin.zero_le j)
  have hlin_ge : vStar 0 * Real.exp (-ε * (β / γ) * e 0) ≤
      linearSurvivorObjective e ε β γ vStar := by
    rw [linearSurvivorObjective_apply]
    exact Finset.single_le_sum (f := fun j ↦ vStar j * Real.exp (-ε * (β / γ) * e j))
      (fun j _ ↦ mul_nonneg (hvStar_mem.1 j).1 (Real.exp_pos _).le) (Finset.mem_univ 0)
  have hunvac_le_lin : (∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j)) ≤
      ((1 / vStar 0) * Real.exp (-c₂ * β)) * linearSurvivorObjective e ε β γ vStar := by
    have hexp_eq : Real.exp (-(β / γ) * e 0) =
        ((1 / vStar 0) * Real.exp (-c₂ * β)) * (vStar 0 * Real.exp (-ε * (β / γ) * e 0)) := by
      have hv0_ne : vStar 0 ≠ 0 := hvStar0.ne'; have hγ_ne : γ ≠ 0 := hγ.ne'
      rw [mul_assoc, ← mul_assoc (Real.exp (-c₂ * β)), mul_comm (Real.exp (-c₂ * β)) (vStar 0),
        mul_assoc (vStar 0), ← Real.exp_add]
      have hpow : -c₂ * β + -ε * (β / γ) * e 0 = -(β / γ) * e 0 := by
        dsimp only [c₂]; field_simp; ring
      rw [hpow]; field_simp
    exact le_trans hunvac_le (le_trans (le_of_eq hexp_eq)
      (mul_le_mul_of_nonneg_left hlin_ge (mul_nonneg (one_div_nonneg.2 hvStar0.le)
        (Real.exp_pos _).le)))
  have hlp := linearSurvivorObjective_le_asymptoticAllocation he_mono hε₀.le hβ_nn hγ
    (fun j ↦ (hN j).le) hv₀.le (hN_sum.symm ▸ hvN) halloc
  have htwo_eq : twoTermSurvivor N e ε β γ alloc =
      (∑ j, (N j - alloc j) * Real.exp (-(β / γ) * e j)) +
        linearSurvivorObjective e ε β γ alloc := by
    rw [twoTermSurvivor_apply, linearSurvivorObjective_apply, ← Finset.sum_add_distrib]
  have htwo_le_lin : twoTermSurvivor N e ε β γ alloc ≤
      (1 + (1 / vStar 0) * Real.exp (-c₂ * β)) * linearSurvivorObjective e ε β γ vStar := by
    rw [htwo_eq]; linarith
  have hlin_le_1Z : linearSurvivorObjective e ε β γ vStar ≤
      1 - multiGroupFinalSize N D β γ ε vStar := le_trans
    (linearSurvivorObjective_le_twoTermSurvivor fun j ↦ (hvStar_mem.1 j).2)
    (twoTermSurvivor_le_one_sub_finalSize hN hN_sum hD hrow he_eq hε₀ hε₁.le hγ
      hvStar_mem.1 hβ_box)
  have hprod : 1 - multiGroupFinalSize N D β γ ε alloc ≤
      (1 + C₁ * Real.exp (-c₁ * β)) * (1 + (1 / vStar 0) * Real.exp (-c₂ * β)) *
        (1 - multiGroupFinalSize N D β γ ε vStar) := by
    have h1 := le_trans (htwo β hβ₁_le alloc halloc_mem.1)
      (mul_le_mul_of_nonneg_left htwo_le_lin (by positivity))
    rw [← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlin_le_1Z (by positivity))
  have hcoeff := one_add_exp_mul_one_add_exp_le hc₁ hC₁.le (one_div_nonneg.2 hvStar0.le) hβ_nn
    (c₂ := c₂)
  have h1Z_nn := (one_sub_multiGroupFinalSize_pos hN hN_sum hD hrow hε₀ hε₁.le hγ
    hvStar_mem.1 hβ_box).le
  exact le_trans hprod (mul_le_mul_of_nonneg_right hcoeff h1Z_nn)

/-- Unconditional high-$\beta$ optimality bound: for every global minimizer $\vec{v}_{\mathrm{opt}}$
of $Z(\beta, \cdot)$ on $\mathcal{V}$, $0 \le E(\beta) \le C e^{-c\beta}$ when $\beta \ge \beta_0$.
-/
theorem asymptoticAllocation_nearly_optimal_beta {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1) :
    let D := transmissionMatrix N σ η C
    let vStar := asymptoticAllocation N v
    ∃ c > 0, ∃ C₀ > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε,
      ∀ β ≥ β₀, ∀ vOpt ∈ feasibleAllocations N v,
        IsMinOn (multiGroupFinalSize N D β γ ε) (feasibleAllocations N v) vOpt →
        0 ≤ relativeSurvivorError N D β γ ε vStar vOpt ∧
        |relativeSurvivorError N D β γ ε vStar vOpt| ≤ C₀ * Real.exp (-c * β) := by
  let D := transmissionMatrix N σ η C
  let vStar := asymptoticAllocation N v
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have he_eq : ∀ j, ∑ k, D j k * N k = exposureIndex C σ η j :=
    sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ (he_eq j).symm ▸ he j
  obtain ⟨c, hc, C₀, hC₀, β₀, hβ₀, hle⟩ :=
    one_sub_finalSize_le_one_sub_asymptoticAllocation hN hN_sum hσ hη hC he he_mono hε₀ hε₁ hγ
      hv₀ hvN
  have hvStar_mem : vStar ∈ feasibleAllocations N v :=
    asymptoticAllocation_mem_feasibleAllocations (fun j ↦ (hN j).le) hv₀.le (hN_sum.symm ▸ hvN)
  refine ⟨c, hc, C₀, hC₀, β₀, hβ₀, fun β hβ vOpt hvOpt_mem hmin ↦ ?_⟩
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans hβ₀ hβ
  have hmin_le : multiGroupFinalSize N D β γ ε vOpt ≤
      multiGroupFinalSize N D β γ ε vStar := hmin hvStar_mem
  have hvOpt_box := (mem_feasibleAllocations_iff.1 hvOpt_mem).1
  have hden_pos := one_sub_multiGroupFinalSize_pos hN hN_sum hD hrow hε₀ hε₁.le hγ hvOpt_box hβ_box
  have herr_nn : 0 ≤ relativeSurvivorError N D β γ ε vStar vOpt := by
    rw [relativeSurvivorError_apply]; exact div_nonneg (sub_nonneg.2 hmin_le) hden_pos.le
  refine ⟨herr_nn, ?_⟩
  rw [abs_of_nonneg herr_nn, relativeSurvivorError_apply, div_le_iff₀ hden_pos]
  have h1Z : 1 - multiGroupFinalSize N D β γ ε vOpt ≤
      (1 + C₀ * Real.exp (-c * β)) * (1 - multiGroupFinalSize N D β γ ε vStar) :=
    hle β hβ vOpt hvOpt_mem
  have h3 := mul_le_mul_of_nonneg_left
    (by linarith : 1 - multiGroupFinalSize N D β γ ε vStar ≤
      1 - multiGroupFinalSize N D β γ ε vOpt) (mul_nonneg hC₀.le (Real.exp_pos (-c * β)).le)
  linarith

/-- Exact real spectral radius of a non-negative rank-1 matrix with constant rows
($A_{jk} = u_j$ for all $j, k$ with $u_j \ge 0$): $\rho(A) = \sum_j u_j$. -/
theorem spectralRadiusReal_of_row_const {n : ℕ} [NeZero n] {u : Fin n → ℝ}
    (hu : ∀ j, 0 ≤ u j) :
    spectralRadiusReal (Matrix.of fun j (_ : Fin n) ↦ u j) = ∑ j, u j := by
  have : Nonempty (Fin n) := ⟨0⟩
  by_cases hu0 : u = 0
  · have hA0 : (Matrix.of fun (j _ : Fin n) ↦ u j) = 0 := by
      ext j k; simp [hu0]
    rw [hA0, spectralRadiusReal_zero, hu0]
    simp
  · let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j _ ↦ u j
    have hsum_nn : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun j _ ↦ hu j
    have hAu : A *ᵥ u = (∑ k, u k) • u := by
      ext j
      simp only [A, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm (u j) (u k)
    have hspec : ∀ (μ : ℂ) (z : Fin n → ℂ),
        z ≠ 0 → A.map (↑) *ᵥ z = μ • z → ‖μ‖ ≤ ∑ j, u j := by
      intro μ z hz hAz
      have hcoord : ∀ j, (u j : ℂ) * (∑ k, z k) = μ * z j := fun j ↦ by
        have hj := congrFun hAz j
        simpa [A, mulVec, dotProduct, Finset.mul_sum] using hj
      by_cases hs : (∑ k, z k) = 0
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
        have hμz : μ * z j = 0 := by rw [← hcoord j, hs, mul_zero]
        have hμ0 : μ = 0 := (mul_eq_zero.1 hμz).resolve_right hj
        simp [hμ0, hsum_nn]
      · have hsum_eq : (∑ j, (u j : ℂ)) * (∑ k, z k) = μ * (∑ j, z j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hcoord j
        have hμ : μ = ((∑ j, u j : ℝ) : ℂ) := by
          have h := mul_right_cancel₀ hs hsum_eq
          simpa using h.symm
        rw [hμ, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    have hρ := Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hu0 hAu hspec
    rw [spectralRadiusReal_def, hρ, ENNReal.toReal_ofReal hsum_nn]

/-- Exact real spectral radius of a non-negative diagonal matrix:
$\rho(\mathrm{diag}(d)) = \max_j d_j$. -/
theorem spectralRadiusReal_diagonal {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd : ∀ j, 0 ≤ d j) :
    spectralRadiusReal (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  have : Nonempty (Fin n) := ⟨0⟩
  let dMax := Finset.univ.sup' Finset.univ_nonempty d
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hdMax_nn : 0 ≤ dMax := le_trans (hd 0) (Finset.le_sup' d (Finset.mem_univ 0))
  let v : Fin n → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h j₀
    simp [v] at this
  have hAv : Matrix.diagonal d *ᵥ v = dMax • v := by
    ext j
    simp only [mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, v]
    split_ifs with hj
    · subst hj; simp [dMax, hj₀]
    · simp
  have hspec : ∀ (μ : ℂ) (z : Fin n → ℂ),
      z ≠ 0 → (Matrix.diagonal d).map (↑) *ᵥ z = μ • z → ‖μ‖ ≤ dMax := by
    intro μ z hz hAz
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    have hdiag : ((Matrix.diagonal d).map (↑) *ᵥ z) j = (d j : ℂ) * z j := by
      rw [mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        simp [Ne.symm hxj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hcoord := congrFun hAz j
    rw [hdiag] at hcoord
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hμ : μ = (d j : ℂ) := (mul_right_cancel₀ hj hcoord).symm
    rw [hμ, Complex.norm_real, Real.norm_of_nonneg (hd j)]
    exact Finset.le_sup' d (Finset.mem_univ j)
  have hρ := Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv0 hAv hspec
  rw [spectralRadiusReal_def, hρ, ENNReal.toReal_ofReal hdMax_nn]

/-- Exact epidemiological next-generation basic reproduction number under homogeneous mixing
($C_{jk} = c N_k$, $\eta_k = 1$):
$\mathrm{nextGenerationR0}\,N\,D\,\beta\,\gamma = (c \beta / \gamma) \sum_j N_j \sigma_j$. -/
theorem nextGenerationR0_homogeneousMixing {n : ℕ} [NeZero n] {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {c β γ : ℝ}
    (hN : ∀ j, 0 < N j) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ k, η k = 1)
    (hC : ∀ j k, C j k = c * N k) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    nextGenerationR0 N (transmissionMatrix N σ η C) β γ =
      (c * β / γ) * ∑ j, N j * σ j := by
  have hD : ∀ j k, 0 ≤ transmissionMatrix N σ η C j k := fun j k ↦
    transmissionMatrix_nonneg (hN k).le (hσ j) (by rw [hη k]; exact zero_le_one)
      (by rw [hC j k]; exact mul_nonneg hc (hN k).le)
  rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ hγ]
  have hmat : Matrix.diagonal N * transmissionMatrix N σ η C =
      Matrix.of fun j (_ : Fin n) ↦ c * (N j * σ j) := by
    rw [← nextGenerationMatrix_def]
    ext j k
    rw [nextGenerationMatrix_apply, transmissionMatrix_apply, hη k, hC j k, mul_one,
      mul_div_cancel_right₀ c (hN k).ne', Matrix.of_apply]
    ring
  rw [hmat, spectralRadiusReal_of_row_const fun j ↦ mul_nonneg hc (mul_nonneg (hN j).le (hσ j)),
    ← Finset.mul_sum]
  ring

/-- Exact value of Section 5.1's `multiGroupR0` (omitting $\mathrm{diag}(N)$) under
homogeneous mixing ($C_{jk} = c N_k$, $\eta_k = 1$):
$\mathrm{multiGroupR0}\,D\,\beta\,\gamma = (c \beta / \gamma) \sum_j \sigma_j$. -/
theorem multiGroupR0_homogeneousMixing {n : ℕ} [NeZero n] {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {c β γ : ℝ}
    (hN : ∀ j, 0 < N j) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ k, η k = 1)
    (hC : ∀ j k, C j k = c * N k) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    multiGroupR0 (transmissionMatrix N σ η C) β γ =
      (c * β / γ) * ∑ j, σ j := by
  have hD : ∀ j k, 0 ≤ transmissionMatrix N σ η C j k := fun j k ↦
    transmissionMatrix_nonneg (hN k).le (hσ j) (by rw [hη k]; exact zero_le_one)
      (by rw [hC j k]; exact mul_nonneg hc (hN k).le)
  rw [multiGroupR0_eq_mul_spectralRadiusReal hD hβ hγ]
  have hmat : transmissionMatrix N σ η C = Matrix.of fun j (_ : Fin n) ↦ c * σ j := by
    ext j k
    rw [transmissionMatrix_apply, hη k, hC j k, mul_one, mul_div_cancel_right₀ c (hN k).ne',
      Matrix.of_apply]
    ring
  rw [hmat, spectralRadiusReal_of_row_const fun j ↦ mul_nonneg hc (hσ j), ← Finset.mul_sum]
  ring

/-- Exact agreement of the epidemiological next-generation reproduction number `nextGenerationR0`
with the two-group reproduction number `twoGroupR0` on the two-group homogeneous-mixing model
($N = (N_1, N_2)$, $\sigma = (1, \sigma_2)$, $\eta = (1, 1)$, $C_{jk} = c N_k$). -/
theorem nextGenerationR0_twoGroup_eq_twoGroupR0 {N₁ N₂ σ₂ c β γ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hσ : 0 ≤ σ₂) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    let N : Fin 2 → ℝ := ![N₁, N₂]
    let σ : Fin 2 → ℝ := ![1, σ₂]
    let η : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ c * N k
    nextGenerationR0 N (transmissionMatrix N σ η C) β γ =
      twoGroupR0 N₁ N₂ σ₂ (c * β / γ) := by
  dsimp only
  have hN : ∀ j : Fin 2, 0 < (![N₁, N₂] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j
    · exact hN₁
    · exact hN₂
  have hσ' : ∀ j : Fin 2, 0 ≤ (![1, σ₂] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j
    · exact zero_le_one
    · exact hσ
  have hη : ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hC : ∀ j k : Fin 2,
      (Matrix.of fun (_ : Fin 2) (k : Fin 2) ↦ c * (![N₁, N₂] : Fin 2 → ℝ) k) j k =
        c * (![N₁, N₂] : Fin 2 → ℝ) k := fun _ _ ↦ rfl
  rw [nextGenerationR0_homogeneousMixing hN hσ' hη hC hc hβ hγ,
    Fin.sum_univ_two, twoGroupR0_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On the two-group homogeneous-mixing model with $N_1 + N_2 = 1$, $N_1, N_2 > 0$, $\sigma_2 > 0$,
and $c, \beta, \gamma > 0$, Section 5.1's `multiGroupR0` (which omits $\mathrm{diag}(N)$)
strictly exceeds the true epidemiological reproduction number `nextGenerationR0 = twoGroupR0`. -/
theorem nextGenerationR0_twoGroup_lt_multiGroupR0 {N₁ N₂ σ₂ c β γ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN_sum : N₁ + N₂ = 1) (hσ : 0 < σ₂)
    (hc : 0 < c) (hβ : 0 < β) (hγ : 0 < γ) :
    let N : Fin 2 → ℝ := ![N₁, N₂]
    let σ : Fin 2 → ℝ := ![1, σ₂]
    let η : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ c * N k
    let D := transmissionMatrix N σ η C
    nextGenerationR0 N D β γ < multiGroupR0 D β γ := by
  dsimp only
  have hN : ∀ j : Fin 2, 0 < (![N₁, N₂] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j
    · exact hN₁
    · exact hN₂
  have hσ' : ∀ j : Fin 2, 0 ≤ (![1, σ₂] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j
    · exact zero_le_one
    · exact hσ.le
  have hη : ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hC : ∀ j k : Fin 2,
      (Matrix.of fun (_ : Fin 2) (k : Fin 2) ↦ c * (![N₁, N₂] : Fin 2 → ℝ) k) j k =
        c * (![N₁, N₂] : Fin 2 → ℝ) k := fun _ _ ↦ rfl
  rw [nextGenerationR0_twoGroup_eq_twoGroupR0 hN₁ hN₂ hσ.le hc.le hβ.le hγ, twoGroupR0_def,
    multiGroupR0_homogeneousMixing hN hσ' hη hC hc.le hβ.le hγ, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr : 0 < c * β / γ := div_pos (mul_pos hc hβ) hγ
  have hlt : N₁ + σ₂ * N₂ < 1 + σ₂ := by nlinarith
  exact mul_lt_mul_of_pos_left hlt hr

/-- Unconditional high-$R_0$ optimality theorem: assuming non-decreasing exposure indices
$e_0 \le \dots \le e_{n-1}$, for sufficiently large epidemiological next-generation reproduction
number $R_0 = \mathrm{nextGenerationR0}\,N\,D\,\beta\,\gamma$ and every minimizer
$\vec{v}_{\mathrm{optimal}} \in \mathcal{V}$, $0 \le E \le C e^{-c R_0}$. -/
theorem asymptoticAllocation_nearly_optimal_R0 {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1) :
    let D := transmissionMatrix N σ η C
    let vStar := asymptoticAllocation N v
    ∃ c > 0, ∃ C₀ > 0, ∃ R₀_min > 0,
      ∀ β > 0, R₀_min ≤ nextGenerationR0 N D β γ →
      ∀ vOpt ∈ feasibleAllocations N v,
        IsMinOn (multiGroupFinalSize N D β γ ε) (feasibleAllocations N v) vOpt →
        0 ≤ relativeSurvivorError N D β γ ε vStar vOpt ∧
        |relativeSurvivorError N D β γ ε vStar vOpt| ≤
          C₀ * Real.exp (-c * nextGenerationR0 N D β γ) := by
  let D := transmissionMatrix N σ η C
  let vStar := asymptoticAllocation N v
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have hρ := spectralRadiusReal_nextGenerationMatrix_transmissionMatrix_pos hN hσ hη hC he
  obtain ⟨cβ, hcβ, C₀, hC₀, β₀, hβ₀, hopt⟩ :=
    asymptoticAllocation_nearly_optimal_beta hN hN_sum hσ hη hC he he_mono hε₀ hε₁ hγ hv₀ hvN
  have he_eq : ∀ j, ∑ k, D j k * N k = exposureIndex C σ η j :=
    sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le
    (highBetaThreshold_pos (fun j ↦ (he_eq j).symm ▸ he j) hγ hε₀) hβ₀
  let cR := cβ * γ / spectralRadiusReal (Matrix.diagonal N * D)
  let R₀_min := (β₀ / γ) * spectralRadiusReal (Matrix.diagonal N * D)
  refine ⟨cR, div_pos (mul_pos hcβ hγ) hρ, C₀, hC₀, R₀_min,
    mul_pos (div_pos hβ₀_pos hγ) hρ, fun β hβ_pos hR₀ vOpt hvOpt_mem hmin ↦ ?_⟩
  have hR0_eq := nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ_pos.le hγ
  have hβ_ge : β₀ ≤ β := by
    rw [hR0_eq] at hR₀
    exact (div_le_div_iff_of_pos_right hγ).1 ((mul_le_mul_iff_left₀ hρ).1 hR₀)
  have hres := hopt β hβ_ge vOpt hvOpt_mem hmin
  refine ⟨hres.1, le_trans hres.2 (le_of_eq ?_)⟩
  congr 2; rw [hR0_eq]; dsimp only [cR]
  have : γ ≠ 0 := hγ.ne'
  have : spectralRadiusReal (Matrix.diagonal N * D) ≠ 0 := hρ.ne'
  field_simp

/-- Big-$O$ formulation in $\beta$ of the high-$\beta$ optimality bound for any choice of optimal
vaccine allocations $\vec{v}_{\mathrm{optimal}}(\beta)$. -/
theorem relativeSurvivorError_isBigO_exp_beta {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1)
    (vOptFun : ℝ → Fin n → ℝ)
    (hvOpt : ∀ᶠ β in atTop, vOptFun β ∈ feasibleAllocations N v ∧
      IsMinOn (multiGroupFinalSize N (transmissionMatrix N σ η C) β γ ε)
        (feasibleAllocations N v) (vOptFun β)) :
    ∃ c > 0,
      (fun β ↦ relativeSurvivorError N (transmissionMatrix N σ η C) β γ ε
          (asymptoticAllocation N v) (vOptFun β)) =O[atTop]
        fun β ↦ Real.exp (-c * β) := by
  obtain ⟨c, hc, C₀, -, β₀, -, hopt⟩ :=
    asymptoticAllocation_nearly_optimal_beta hN hN_sum hσ hη hC he he_mono hε₀ hε₁ hγ hv₀ hvN
  refine ⟨c, hc, Asymptotics.IsBigO.of_bound C₀ ?_⟩
  filter_upwards [hvOpt, eventually_ge_atTop β₀] with β ⟨hmem, hmin⟩ hβ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hopt β hβ (vOptFun β) hmem hmin).2

/-- Big-$O$ formulation in $R_0$ of Theorem 1: for any choice of optimal vaccine allocations
$\vec{v}_{\mathrm{optimal}}(\beta)$ on $\mathcal{V}$, the relative survivor error satisfies
$E(\beta) = O(e^{-c R_0(\beta)})$ as $\beta \to \infty$ with the epidemiological next-generation
reproduction number $R_0(\beta) = \mathrm{nextGenerationR0}\,N\,D\,\beta\,\gamma$. -/
theorem relativeSurvivorError_isBigO_exp_R0 {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1)
    (vOptFun : ℝ → Fin n → ℝ)
    (hvOpt : ∀ᶠ β in atTop, vOptFun β ∈ feasibleAllocations N v ∧
      IsMinOn (multiGroupFinalSize N (transmissionMatrix N σ η C) β γ ε)
        (feasibleAllocations N v) (vOptFun β)) :
    ∃ c > 0,
      (fun β ↦ relativeSurvivorError N (transmissionMatrix N σ η C) β γ ε
          (asymptoticAllocation N v) (vOptFun β)) =O[atTop]
        fun β ↦ Real.exp (-c * nextGenerationR0 N (transmissionMatrix N σ η C) β γ) := by
  let D := transmissionMatrix N σ η C
  obtain ⟨c, hc, C₀, -, R₀_min, -, hopt⟩ :=
    asymptoticAllocation_nearly_optimal_R0 hN hN_sum hσ hη hC he he_mono hε₀ hε₁ hγ hv₀ hvN
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have hρ := spectralRadiusReal_nextGenerationMatrix_transmissionMatrix_pos hN hσ hη hC he
  refine ⟨c, hc, Asymptotics.IsBigO.of_bound C₀ ?_⟩
  filter_upwards
    [hvOpt, eventually_ge_atTop (max 1 (R₀_min * γ / spectralRadiusReal (Matrix.diagonal N * D)))]
    with β ⟨hmem, hmin⟩ hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hβ)
  have hR₀_ge : R₀_min ≤ nextGenerationR0 N D β γ := by
    rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ_pos.le hγ]
    have h2 := (div_le_iff₀ hρ).1 (le_trans (le_max_right _ _) hβ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]; linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hopt β hβ_pos hR₀_ge (vOptFun β) hmem hmin).2

/-! ### Section 6: Threshold reproduction number $R_{\mathrm{threshold}}$ and Conjecture 1 -/

/-- Infimum final epidemic size $\inf_{\vec{v} \in \mathcal{V}} Z(\beta, \vec{v})$ over all
feasible allocations. -/
noncomputable def minMultiGroupFinalSize {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε v : ℝ) : ℝ :=
  sInf (multiGroupFinalSize N D β γ ε '' feasibleAllocations N v)

/-- Unfolding lemma for `minMultiGroupFinalSize`. -/
theorem minMultiGroupFinalSize_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε v : ℝ) :
    minMultiGroupFinalSize N D β γ ε v =
      sInf (multiGroupFinalSize N D β γ ε '' feasibleAllocations N v) := by
  rfl

/-- Intrinsic relative survivor error of $\vec{v}^*$ measured against the optimal final size
`minMultiGroupFinalSize N D β γ ε v`. -/
noncomputable def optimalRelativeSurvivorError {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε v : ℝ) : ℝ :=
  (multiGroupFinalSize N D β γ ε (asymptoticAllocation N v) -
      minMultiGroupFinalSize N D β γ ε v) /
    (1 - minMultiGroupFinalSize N D β γ ε v)

/-- Unfolding lemma for `optimalRelativeSurvivorError`. -/
theorem optimalRelativeSurvivorError_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε v : ℝ) :
    optimalRelativeSurvivorError N D β γ ε v =
      (multiGroupFinalSize N D β γ ε (asymptoticAllocation N v) -
          minMultiGroupFinalSize N D β γ ε v) /
        (1 - minMultiGroupFinalSize N D β γ ε v) := by
  rfl

/-- For any global minimizer `vOpt` of `multiGroupFinalSize` on `feasibleAllocations N v`, the
intrinsic error `optimalRelativeSurvivorError` agrees with `relativeSurvivorError`. -/
theorem optimalRelativeSurvivorError_eq_relativeSurvivorError {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε v : ℝ} {vOpt : Fin n → ℝ}
    (hvOpt : vOpt ∈ feasibleAllocations N v)
    (hmin : IsMinOn (multiGroupFinalSize N D β γ ε) (feasibleAllocations N v) vOpt) :
    optimalRelativeSurvivorError N D β γ ε v =
      relativeSurvivorError N D β γ ε (asymptoticAllocation N v) vOpt := by
  have hbdd : BddBelow (multiGroupFinalSize N D β γ ε '' feasibleAllocations N v) :=
    ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ multiGroupFinalSize_nonneg N D β γ ε _⟩
  have heq : minMultiGroupFinalSize N D β γ ε v = multiGroupFinalSize N D β γ ε vOpt := by
    rw [minMultiGroupFinalSize_def]
    exact le_antisymm (csInf_le hbdd ⟨vOpt, hvOpt, rfl⟩)
      (le_csInf ⟨_, ⟨vOpt, hvOpt, rfl⟩⟩ fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ hmin ha)
  rw [optimalRelativeSurvivorError_def, relativeSurvivorError_apply, heq]

/-- Threshold basic reproduction number $R_{\mathrm{threshold}}$ (`tol = 1/100` corresponds to 1%
error): the infimum of epidemiological next-generation reproduction numbers $R_0 > 0$ from which
the relative survivor error of $\vec{v}^*$ stays strictly below `tol` for all larger $R_0$. -/
noncomputable def thresholdR0 {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (γ ε v tol : ℝ) : ℝ :=
  sInf {R₀ : ℝ | 0 < R₀ ∧ ∀ β > 0, R₀ ≤ nextGenerationR0 N D β γ →
    optimalRelativeSurvivorError N D β γ ε v < tol}

/-- Unfolding lemma for `thresholdR0`. -/
theorem thresholdR0_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (γ ε v tol : ℝ) :
    thresholdR0 N D γ ε v tol =
      sInf {R₀ : ℝ | 0 < R₀ ∧ ∀ β > 0, R₀ ≤ nextGenerationR0 N D β γ →
        optimalRelativeSurvivorError N D β γ ε v < tol} := by
  rfl

/-- Non-negativity and finiteness of `thresholdR0`: for every positive tolerance `tol > 0`
(including `tol = 1 / 100`), the threshold set is nonempty and bounded below by `0`, so
`0 ≤ thresholdR0` and for every `R > thresholdR0`, all `β > 0` with `nextGenerationR0 N D β γ ≥ R`
satisfy `optimalRelativeSurvivorError < tol`. -/
theorem exists_lt_tol_of_thresholdR0 {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {γ ε v tol : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1)
    (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) (he_mono : Monotone (exposureIndex C σ η))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hγ : 0 < γ) (hv₀ : 0 < v) (hvN : v ≤ 1) (htol : 0 < tol) :
    let D := transmissionMatrix N σ η C
    let S := {R₀ : ℝ | 0 < R₀ ∧ ∀ β > 0, R₀ ≤ nextGenerationR0 N D β γ →
      optimalRelativeSurvivorError N D β γ ε v < tol}
    S.Nonempty ∧ 0 ≤ thresholdR0 N D γ ε v tol ∧
      ∀ R > thresholdR0 N D γ ε v tol, ∀ β > 0, R ≤ nextGenerationR0 N D β γ →
        optimalRelativeSurvivorError N D β γ ε v < tol := by
  let D := transmissionMatrix N σ η C
  let S := {R₀ : ℝ | 0 < R₀ ∧ ∀ β > 0, R₀ ≤ nextGenerationR0 N D β γ →
    optimalRelativeSurvivorError N D β γ ε v < tol}
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have hρ := spectralRadiusReal_nextGenerationMatrix_transmissionMatrix_pos hN hσ hη hC he
  have he_eq : ∀ j, ∑ k, D j k * N k = exposureIndex C σ η j :=
    sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ (he_eq j).symm ▸ he j
  obtain ⟨c, hc, C₀, hC₀, R₀_min, hR₀_min, hopt⟩ :=
    asymptoticAllocation_nearly_optimal_R0 hN hN_sum hσ hη hC he he_mono hε₀ hε₁ hγ hv₀ hvN
  let R_box := (highBetaThreshold N D γ ε / γ) * spectralRadiusReal (Matrix.diagonal N * D)
  let R_tol := max R₀_min (max R_box (Real.log (2 * C₀ / tol) / c))
  have hmem : R_tol ∈ S := by
    refine ⟨lt_of_lt_of_le hR₀_min (le_max_left _ _), fun β hβ_pos hR_ge ↦ ?_⟩
    have hβ_box : highBetaThreshold N D γ ε ≤ β := by
      have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge
      rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ_pos.le hγ] at h1
      exact (div_le_div_iff_of_pos_right hγ).1 ((mul_le_mul_iff_left₀ hρ).1 h1)
    obtain ⟨vOpt, hvOpt_mem, hmin⟩ := exists_isMinOn_multiGroupFinalSize hN hD hrow hε₀
      hε₁.le hγ hv₀.le (hN_sum.symm ▸ hvN) hβ_box
    rw [optimalRelativeSurvivorError_eq_relativeSurvivorError hvOpt_mem hmin]
    have hres := hopt β hβ_pos (le_trans (le_max_left _ _) hR_ge) vOpt hvOpt_mem hmin
    rw [abs_of_nonneg hres.1] at hres
    have hmul : Real.log (2 * C₀ / tol) ≤ c * nextGenerationR0 N D β γ := by
      have hlog := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_ge
      linarith [(div_le_iff₀ hc).1 hlog]
    have hpos_ratio : 0 < 2 * C₀ / tol := by positivity
    have hle_exp : 2 * C₀ / tol ≤ Real.exp (c * nextGenerationR0 N D β γ) := by
      rw [← Real.exp_log hpos_ratio, Real.exp_le_exp]; exact hmul
    have hexp : Real.exp (-c * nextGenerationR0 N D β γ) ≤ tol / (2 * C₀) := by
      rw [show -c * nextGenerationR0 N D β γ = -(c * nextGenerationR0 N D β γ) by ring,
        Real.exp_neg]
      calc
        (Real.exp (c * nextGenerationR0 N D β γ))⁻¹ ≤ (2 * C₀ / tol)⁻¹ :=
          inv_anti₀ hpos_ratio hle_exp
        _ = tol / (2 * C₀) := inv_div _ _
    have hexp_lt : C₀ * Real.exp (-c * nextGenerationR0 N D β γ) < tol := by
      have : C₀ ≠ 0 := hC₀.ne'
      calc
        C₀ * Real.exp (-c * nextGenerationR0 N D β γ) ≤ C₀ * (tol / (2 * C₀)) :=
          mul_le_mul_of_nonneg_left hexp hC₀.le
        _ = tol / 2 := by field_simp
        _ < tol := half_lt_self htol
    exact lt_of_le_of_lt hres.2 hexp_lt
  have hne : S.Nonempty := ⟨R_tol, hmem⟩
  refine ⟨hne, le_csInf hne fun _ hx ↦ hx.1.le, fun R hR β hβ_pos hR_le ↦ ?_⟩
  obtain ⟨R', hR'_mem, hR'_lt⟩ := exists_lt_of_csInf_lt hne hR
  exact hR'_mem.2 β hβ_pos (le_trans hR'_lt.le hR_le)

/-- Non-trivial lower bound on `thresholdR0` in a reducible two-group contact regime: for
$N = (1/2, 1/2)$, $\sigma = \eta = (1, 1)$, $C = \mathrm{diag}(1, 100)$, $\gamma = 1$,
$\varepsilon = 1/5$, $v = 2/5$, and $\mathrm{tol} = 1/100$, the greedy low-exposure allocation
yields epidemic size $\ge 1/4$ at $\beta = 1/50$ (where the true next-generation reproduction
number is $R_0 = 2$) while vaccinating group $1$ gives zero final size, forcing
`2 ≤ thresholdR0 N D γ ε v tol`. -/
theorem thresholdR0_reducible_pos :
    let N : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σ : Fin 2 → ℝ := ![1, 1]
    let η : Fin 2 → ℝ := ![1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 100]]
    let D := transmissionMatrix N σ η C
    let γ : ℝ := 1
    let ε : ℝ := 1 / 5
    let v : ℝ := 2 / 5
    let tol : ℝ := 1 / 100
    (∀ j, 0 < N j) ∧ ∑ j, N j = 1 ∧ (∀ j, 0 ≤ σ j) ∧ (∀ j, 0 ≤ η j) ∧
      (∀ j k, 0 ≤ C j k) ∧ (∀ j, 0 < exposureIndex C σ η j) ∧
      Monotone (exposureIndex C σ η) ∧
      multiGroupFinalSize N D (1 / 50) γ ε ![0, 2 / 5] = 0 ∧
      minMultiGroupFinalSize N D (1 / 50) γ ε v = 0 ∧
      1 / 4 ≤ multiGroupFinalSize N D (1 / 50) γ ε (asymptoticAllocation N v) ∧
      1 / 4 ≤ optimalRelativeSurvivorError N D (1 / 50) γ ε v ∧
      tol < optimalRelativeSurvivorError N D (1 / 50) γ ε v ∧
      nextGenerationR0 N D (1 / 50) γ = 2 ∧
      2 ≤ thresholdR0 N D γ ε v tol := by
  dsimp only
  let N : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let σ : Fin 2 → ℝ := ![1, 1]
  let η : Fin 2 → ℝ := ![1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 100]]
  let D := transmissionMatrix N σ η C
  let γ : ℝ := 1
  let ε : ℝ := 1 / 5
  let v : ℝ := 2 / 5
  let tol : ℝ := 1 / 100
  have hN : ∀ j, 0 < N j := fun j ↦ by fin_cases j <;> norm_num [N]
  have hN_sum : ∑ j, N j = 1 := by simp [N, Fin.sum_univ_two]; norm_num
  have hσ : ∀ j, 0 ≤ σ j := fun j ↦ by fin_cases j <;> norm_num [σ]
  have hη : ∀ j, 0 ≤ η j := fun j ↦ by fin_cases j <;> norm_num [η]
  have hC : ∀ j k, 0 ≤ C j k := fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [C]
  have he0 : exposureIndex C σ η 0 = 1 := by
    simp [exposureIndex_apply, C, σ, η, Fin.sum_univ_two]
  have he1 : exposureIndex C σ η 1 = 100 := by
    simp [exposureIndex_apply, C, σ, η, Fin.sum_univ_two]
  have he : ∀ j, 0 < exposureIndex C σ η j := fun j ↦ by
    fin_cases j
    · change 0 < exposureIndex C σ η 0; rw [he0]; norm_num
    · change 0 < exposureIndex C σ η 1; rw [he1]; norm_num
  have he_mono : Monotone (exposureIndex C σ η) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change exposureIndex C σ η 0 ≤ exposureIndex C σ η 1; rw [he0, he1]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦
    transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)
  have hD00 : D 0 0 = 2 := by
    simp [D, transmissionMatrix_apply, σ, η, C, N]
  have hD01 : D 0 1 = 0 := by
    simp [D, transmissionMatrix_apply, σ, η, C, N]
  have hD10 : D 1 0 = 0 := by
    simp [D, transmissionMatrix_apply, σ, η, C, N]
  have hD11 : D 1 1 = 200 := by
    simp [D, transmissionMatrix_apply, σ, η, C, N]; norm_num
  let alloc₁ : Fin 2 → ℝ := ![0, 2 / 5]
  have halloc₁_box : ∀ j, 0 ≤ alloc₁ j ∧ alloc₁ j ≤ N j := fun j ↦ by
    fin_cases j <;> norm_num [alloc₁, N]
  have halloc₁_mem : alloc₁ ∈ feasibleAllocations N v := by
    rw [mem_feasibleAllocations_iff]
    refine ⟨halloc₁_box, ?_⟩
    simp [alloc₁, v, Fin.sum_univ_two]
  have hZ_alloc₁ : multiGroupFinalSize N D (1 / 50) γ ε alloc₁ = 0 := by
    obtain ⟨hz_box, hz_eq, _⟩ := multiGroupFinalSizeVec_spec (fun j ↦ (hN j).le) hD
      (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num : (0 : ℝ) < γ)
      (by norm_num : (0 : ℝ) ≤ ε) halloc₁_box
    set z := multiGroupFinalSizeVec N D (1 / 50) γ ε alloc₁
    have hone_sub : ∀ x : ℝ, 1 - Real.exp (-x) ≤ x := fun x ↦ by
      linarith [Real.add_one_le_exp (-x)]
    have hz0_eq := (satisfiesFinalSizeEq_def N D (1 / 50) γ ε alloc₁ z).1 hz_eq 0
    rw [finalSizeRHS_apply, Fin.sum_univ_two, hD00, hD01] at hz0_eq
    have hN0 : N 0 = 1 / 2 := rfl
    have ha0 : alloc₁ 0 = 0 := rfl
    rw [hN0, ha0] at hz0_eq
    have hz0_eq' : z 0 = (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 25 * z 0))) := by
      have harg : -((1 / 50 : ℝ) / γ) * (2 * z 0 + 0 * z 1) = -(1 / 25 * z 0) := by
        dsimp only [γ]; ring
      rw [harg] at hz0_eq
      linarith
    have hz0_le : z 0 ≤ (1 / 50 : ℝ) * z 0 := by
      have h1 := hone_sub (1 / 25 * z 0)
      nlinarith
    have hz0_zero : z 0 = 0 := le_antisymm (by linarith [(hz_box 0).1]) (hz_box 0).1
    have hz1_eq := (satisfiesFinalSizeEq_def N D (1 / 50) γ ε alloc₁ z).1 hz_eq 1
    rw [finalSizeRHS_apply, Fin.sum_univ_two, hD10, hD11] at hz1_eq
    have hN1 : N 1 = 1 / 2 := rfl
    have ha1 : alloc₁ 1 = 2 / 5 := rfl
    rw [hN1, ha1] at hz1_eq
    have hz1_eq' : z 1 = (1 / 10 : ℝ) * (1 - Real.exp (-(4 * z 1))) +
        (2 / 5 : ℝ) * (1 - Real.exp (-(4 / 5 * z 1))) := by
      have harg1 : -((1 / 50 : ℝ) / γ) * (0 * z 0 + 200 * z 1) = -(4 * z 1) := by
        dsimp only [γ]; ring
      have harg2 : -ε * ((1 / 50 : ℝ) / γ) * (0 * z 0 + 200 * z 1) = -(4 / 5 * z 1) := by
        dsimp only [γ, ε]; ring
      rw [harg1, harg2] at hz1_eq
      linarith
    have hz1_le : z 1 ≤ (18 / 25 : ℝ) * z 1 := by
      have h1 := hone_sub (4 * z 1)
      have h2 := hone_sub (4 / 5 * z 1)
      linarith
    have hz1_zero : z 1 = 0 := le_antisymm (by linarith [(hz_box 1).1]) (hz_box 1).1
    rw [multiGroupFinalSize_def, Fin.sum_univ_two]
    change z 0 + z 1 = 0
    linarith
  have hmin_eq : minMultiGroupFinalSize N D (1 / 50) γ ε v = 0 := by
    rw [minMultiGroupFinalSize_def]
    have hbdd : BddBelow (multiGroupFinalSize N D (1 / 50) γ ε '' feasibleAllocations N v) :=
      ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ multiGroupFinalSize_nonneg N D (1 / 50) γ ε _⟩
    exact le_antisymm
      (le_trans (csInf_le hbdd ⟨alloc₁, halloc₁_mem, rfl⟩) (le_of_eq hZ_alloc₁))
      (le_csInf ⟨0, alloc₁, halloc₁_mem, hZ_alloc₁⟩ fun _ ⟨_, _, hy⟩ ↦
        hy ▸ multiGroupFinalSize_nonneg N D (1 / 50) γ ε _)
  have hZ_star : 1 / 4 ≤ multiGroupFinalSize N D (1 / 50) γ ε (asymptoticAllocation N v) := by
    let vStar := asymptoticAllocation N v
    have hvStar_box : ∀ j, 0 ≤ vStar j ∧ vStar j ≤ N j := fun j ↦
      ⟨asymptoticAllocation_nonneg v (hN j).le, asymptoticAllocation_le N v j⟩
    have hvStar1 : vStar 1 = 0 := asymptoticAllocation_eq_zero (hN 1).le (by
      have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
        ext k; fin_cases k <;> simp
      rw [hfilt, Finset.sum_singleton]
      norm_num [N, v])
    let y : Fin 2 → ℝ := ![0, 1 / 4]
    have hy_box : ∀ j, 0 ≤ y j ∧ y j ≤ N j := fun j ↦ by fin_cases j <;> norm_num [y, N]
    have hy_pre : ∀ j, y j ≤ finalSizeFixedPointMap N D (1 / 50) γ ε vStar y j := by
      intro j
      fin_cases j
      · change y 0 ≤ finalSizeFixedPointMap N D (1 / 50) γ ε vStar y 0
        have hy0 : y 0 = 0 := rfl
        have hy1 : y 1 = 1 / 4 := rfl
        rw [hy0, finalSizeFixedPointMap_apply, finalSizeRHS_apply, Fin.sum_univ_two, hD00, hD01,
          hy0, hy1]
        simp
      · change y 1 ≤ finalSizeFixedPointMap N D (1 / 50) γ ε vStar y 1
        have hy0 : y 0 = 0 := rfl
        have hy1 : y 1 = 1 / 4 := rfl
        have hN1 : N 1 = 1 / 2 := rfl
        rw [hy1, finalSizeFixedPointMap_apply, finalSizeRHS_apply, Fin.sum_univ_two, hD10, hD11,
          hy0, hy1, hvStar1, hN1]
        have harg : -((1 / 50 : ℝ) / γ) * (0 * 0 + 200 * (1 / 4)) = -1 := by
          dsimp only [γ]; norm_num
        rw [harg, sub_zero, zero_mul, add_zero]
        have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
        have hexp_neg1 : Real.exp (-1) ≤ 2 / 5 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact (div_le_iff₀ (Real.exp_pos 1)).2 (by linarith)
        linarith
    have hle := le_multiGroupFinalSizeVec_of_preFixedPoint (fun j ↦ (hN j).le) hD
      (by norm_num) (by norm_num) (by norm_num) hvStar_box hy_box hy_pre
    rw [multiGroupFinalSize_def, Fin.sum_univ_two]
    have hy0_le := hle 0
    have hy1_le := hle 1
    have hy0 : y 0 = 0 := rfl
    have hy1 : y 1 = 1 / 4 := rfl
    linarith
  have herr_ge : 1 / 4 ≤ optimalRelativeSurvivorError N D (1 / 50) γ ε v := by
    rw [optimalRelativeSurvivorError_def, hmin_eq, sub_zero, sub_zero, div_one]
    exact hZ_star
  have htol_lt : tol < optimalRelativeSurvivorError N D (1 / 50) γ ε v := by
    have htol_val : tol = 1 / 100 := rfl
    linarith
  have hND_diag : Matrix.diagonal N * D = Matrix.diagonal (![1, 100] : Fin 2 → ℝ) := by
    rw [← nextGenerationMatrix_def]
    ext j k
    rw [nextGenerationMatrix_apply]
    fin_cases j <;> fin_cases k <;>
      simp [N, hD00, hD01, hD10, hD11]; norm_num
  have hspec_eq : spectralRadiusReal (Matrix.diagonal N * D) = 100 := by
    rw [hND_diag, spectralRadiusReal_diagonal (fun j ↦ by fin_cases j <;> simp)]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      fin_cases j <;> simp
    · exact Finset.le_sup' (![1, 100] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2))
  have hR0_eq : nextGenerationR0 N D (1 / 50) γ = 2 := by
    rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD (by norm_num)
      (by norm_num), hspec_eq]
    dsimp only [γ]
    norm_num
  have hthresh : 2 ≤ thresholdR0 N D γ ε v tol := by
    have hS_ne := (exists_lt_tol_of_thresholdR0 (γ := γ) (ε := ε) (v := v) (tol := tol)
      hN hN_sum hσ hη hC he he_mono (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < tol)).1
    rw [thresholdR0_def]
    refine le_csInf hS_ne fun R₀ hR₀ ↦ ?_
    by_contra hlt
    push Not at hlt
    have herr_lt := hR₀.2 (1 / 50) (by norm_num) (by linarith [hR0_eq])
    linarith
  exact ⟨hN, hN_sum, hσ, hη, hC, he, he_mono, hZ_alloc₁, hmin_eq, hZ_star, herr_ge, htol_lt,
    hR0_eq, hthresh⟩

/-- Open conjecture on exact high-$R_0$ optimality of the greedy low-exposure allocation: for
sufficiently large epidemiological next-generation reproduction number $R_0$,
`asymptoticAllocation N v` is an exact minimizer of `multiGroupFinalSize` on
`feasibleAllocations N v`. -/
def IsEventuallyExactOptimalAllocation {n : ℕ} (N σ η : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (γ ε v : ℝ) : Prop :=
  ∃ R₀_min : ℝ, ∀ β > 0,
    R₀_min ≤ nextGenerationR0 N (transmissionMatrix N σ η C) β γ →
      IsMinOn (multiGroupFinalSize N (transmissionMatrix N σ η C) β γ ε)
        (feasibleAllocations N v) (asymptoticAllocation N v)

/-- Unfolding lemma for `IsEventuallyExactOptimalAllocation`. -/
theorem isEventuallyExactOptimalAllocation_def {n : ℕ} (N σ η : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (γ ε v : ℝ) :
    IsEventuallyExactOptimalAllocation N σ η C γ ε v ↔
      ∃ R₀_min : ℝ, ∀ β > 0,
        R₀_min ≤ nextGenerationR0 N (transmissionMatrix N σ η C) β γ →
          IsMinOn (multiGroupFinalSize N (transmissionMatrix N σ η C) β γ ε)
            (feasibleAllocations N v) (asymptoticAllocation N v) := by
  rfl

/-- Verification of `IsEventuallyExactOptimalAllocation` in the two-group homogeneous-mixing model
with strictly higher susceptibility $\sigma_2 > 1$ in group $2$ and vaccine supply $0 < v < N_1$. -/
theorem isEventuallyExactOptimalAllocation_twoGroup {N₁ N₂ σ₂ c γ ε v : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN_sum : N₁ + N₂ = 1) (hσ : 1 < σ₂)
    (hc : 0 < c) (hγ : 0 < γ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hv₀ : 0 < v) (hv₁ : v < N₁) :
    IsEventuallyExactOptimalAllocation ![N₁, N₂] ![1, σ₂] ![1, 1]
      (Matrix.of fun _ k ↦ c * (![N₁, N₂] k)) γ ε v := by
  let N : Fin 2 → ℝ := ![N₁, N₂]
  let σ : Fin 2 → ℝ := ![1, σ₂]
  let η : Fin 2 → ℝ := ![1, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ c * N k
  let D := transmissionMatrix N σ η C
  have hN : ∀ j, 0 < N j := fun j ↦ by
    fin_cases j
    · exact hN₁
    · exact hN₂
  have hN_sum' : ∑ j, N j = 1 := by simpa [N, Fin.sum_univ_two] using hN_sum
  have hσ_pos : ∀ j, 0 ≤ σ j := fun j ↦ by
    fin_cases j <;> [exact zero_le_one; exact (zero_lt_one.trans hσ).le]
  have hη_pos : ∀ j, 0 ≤ η j := fun j ↦ by fin_cases j <;> exact zero_le_one
  have hC_nn : ∀ j k, 0 ≤ C j k := fun j k ↦ mul_nonneg hc.le (hN k).le
  have he_eq : ∀ j, ∑ k, D j k * N k = exposureIndex C σ η j :=
    sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne')
  have he0 : exposureIndex C σ η 0 = c := by
    simp only [exposureIndex_apply, σ, η, C, Matrix.of_apply, Matrix.cons_val_zero, mul_one,
      Fin.sum_univ_two, N, Matrix.cons_val_one]
    rw [← mul_add, hN_sum]; ring
  have he1 : exposureIndex C σ η 1 = σ₂ * c := by
    simp only [exposureIndex_apply, σ, η, C, Matrix.of_apply, Matrix.cons_val_one, mul_one,
      Fin.sum_univ_two, N, Matrix.cons_val_zero]
    rw [← mul_add, hN_sum]; ring
  have hrow : ∀ j, 0 < ∑ k, D j k * N k := fun j ↦ by
    rw [he_eq j]; fin_cases j
    · change 0 < exposureIndex C σ η 0; rw [he0]; exact hc
    · change 0 < exposureIndex C σ η 1; rw [he1]; exact mul_pos (zero_lt_one.trans hσ) hc
  have hD : ∀ j k, 0 ≤ D j k := fun j k ↦
    transmissionMatrix_nonneg (hN k).le (hσ_pos j) (hη_pos k) (hC_nn j k)
  have hρ := spectralRadiusReal_nextGenerationMatrix_pos hN hD hrow
  let m : ℝ := min (1 - ε) ((σ₂ - 1) * ε)
  have hm : 0 < m := lt_min (sub_pos.2 hε₁) (mul_pos (sub_pos.2 hσ) hε₀)
  let β_min : ℝ := max (highBetaThreshold N D γ ε) (4 * γ / (c * m))
  refine ⟨(β_min / γ) * spectralRadiusReal (Matrix.diagonal N * D),
    fun β hβ_pos hR₀ alloc halloc ↦ ?_⟩
  have hβ_ge : β_min ≤ β := by
    rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ_pos.le hγ] at hR₀
    exact (div_le_div_iff_of_pos_right hγ).1 ((mul_le_mul_iff_left₀ hρ).1 hR₀)
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans (le_max_left _ _) hβ_ge
  have hβ_cut : 4 * γ / (c * m) ≤ β := le_trans (le_max_right _ _) hβ_ge
  let vStar := asymptoticAllocation N v
  have hv_le_sum : v ≤ ∑ j, N j := by rw [hN_sum']; linarith [hv₁, hN₂]
  have hvStar_mem := mem_feasibleAllocations_iff.1
    (asymptoticAllocation_mem_feasibleAllocations (fun j ↦ (hN j).le) hv₀.le hv_le_sum)
  have halloc_mem := mem_feasibleAllocations_iff.1 halloc
  have hbox_star := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁.le hγ hvStar_mem.1 hβ_box
  have hbox_alloc := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁.le hγ halloc_mem.1 hβ_box
  let ZStar := multiGroupFinalSize N D β γ ε vStar
  let ZAlloc := multiGroupFinalSize N D β γ ε alloc
  have hN01 : N 0 + N 1 = 1 := by simpa [Fin.sum_univ_two] using hN_sum'
  have hZStar_half : 1 / 2 ≤ ZStar := by
    dsimp only [ZStar]; rw [multiGroupFinalSize_def, Fin.sum_univ_two]
    linarith [(hbox_star.1 0).1, (hbox_star.1 1).1]
  have hZAlloc_pos : 0 < ZAlloc := by
    dsimp only [ZAlloc]; rw [multiGroupFinalSize_def, Fin.sum_univ_two]
    linarith [lt_of_lt_of_le (half_pos (hN 0)) (hbox_alloc.1 0).1,
      lt_of_lt_of_le (half_pos (hN 1)) (hbox_alloc.1 1).1]
  have hvStar0 : vStar 0 = v := by
    dsimp only [vStar]; rw [asymptoticAllocation_zero N hv₀.le]; exact min_eq_right hv₁.le
  have hvStar1 : vStar 1 = 0 := asymptoticAllocation_eq_zero (hN 1).le (by
    have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton]; exact hv₁.le)
  let r := c * β / γ
  have hr_pos : 0 < r := div_pos (mul_pos hc hβ_pos) hγ
  have hη_one : ∀ k, η k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hF_star := homogeneousMixing_finalSize_sum (C := C) (σ := σ) (η := η) (c := c)
    (fun _ _ ↦ rfl) hη_one (fun k ↦ (hN k).ne') hN_sum' hbox_star.2
  have hF_alloc := homogeneousMixing_finalSize_sum (C := C) (σ := σ) (η := η) (c := c)
    (fun _ _ ↦ rfl) hη_one (fun k ↦ (hN k).ne') hN_sum' hbox_alloc.2
  simp only [Fin.sum_univ_two, N, σ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    at hF_star hF_alloc
  let v₁ := alloc 0; let v₂ := alloc 1
  have hv₁_v₂ : v₁ + v₂ = v := by simpa [v₁, v₂, Fin.sum_univ_two] using halloc_mem.2
  have hv₁_le : v₁ ≤ v := by linarith [(halloc_mem.1 1).1]
  let F : ℝ → ℝ := fun Z ↦ 1 - ((N₁ - v₁) * Real.exp (-r * Z) +
    (N₂ - (v - v₁)) * Real.exp (-(σ₂ * r) * Z) +
    v₁ * Real.exp (-(ε * r) * Z) + (v - v₁) * Real.exp (-(σ₂ * ε * r) * Z))
  have hFZ_alloc : F ZAlloc = ZAlloc := by
    dsimp only [F, ZAlloc, N] at *; rw [multiGroupFinalSize_def, Fin.sum_univ_two] at *
    have hv1_eq : alloc 0 = v₁ := rfl
    have hv2_eq : alloc 1 = v - v₁ := by linarith
    have heq1 : ∀ Z : ℝ, -(c * β / γ) * Z = -r * Z := fun Z ↦ by dsimp only [r]
    have heq2 : ∀ Z : ℝ, -ε * (c * β / γ) * Z = -(ε * r) * Z := fun Z ↦ by dsimp only [r]; ring
    have heq3 : ∀ Z : ℝ, -(c * β * σ₂ / γ) * Z = -(σ₂ * r) * Z := fun Z ↦ by dsimp only [r]; ring
    have heq4 : ∀ Z : ℝ, -ε * (c * β * σ₂ / γ) * Z = -(σ₂ * ε * r) * Z := fun Z ↦ by
      dsimp only [r]; ring
    rw [hv1_eq, hv2_eq, heq1, heq2, heq3, heq4] at hF_alloc; linarith
  have h_gap_exp : Real.exp (-(ε * r) * ZStar) + Real.exp (-(σ₂ * r) * ZStar) -
      Real.exp (-r * ZStar) - Real.exp (-(σ₂ * ε * r) * ZStar) > 0 := by
    have hmZ : 2 ≤ m * (r * ZStar) := by
      have h1 : 4 ≤ c * m * (β / γ) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hγ).2 (by linarith [(div_le_iff₀ (mul_pos hc hm)).1 hβ_cut])
      have h2 : 4 ≤ m * r := by
        dsimp only [r]
        calc
          4 ≤ c * m * (β / γ) := h1
          _ = m * (c * β / γ) := by ring
      calc
        2 = 4 * (1 / 2) := by norm_num
        _ ≤ (m * r) * ZStar := mul_le_mul h2 hZStar_half (by norm_num) (by linarith)
        _ = m * (r * ZStar) := by ring
    have hrZ_nn : 0 ≤ r * ZStar := mul_nonneg hr_pos.le (by linarith)
    have ha₁ : 2 ≤ (1 - ε) * (r * ZStar) :=
      le_trans hmZ (mul_le_mul_of_nonneg_right (min_le_left _ _) hrZ_nn)
    have ha₂ : 2 ≤ (σ₂ - 1) * ε * (r * ZStar) :=
      le_trans hmZ (mul_le_mul_of_nonneg_right (min_le_right _ _) hrZ_nn)
    have he1_lt : Real.exp (-((1 - ε) * (r * ZStar))) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one two_pos
        (by linarith [Real.add_one_le_exp ((1 - ε) * (r * ZStar))])
    have he2_lt : Real.exp (-((σ₂ - 1) * ε * (r * ZStar))) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one two_pos
        (by linarith [Real.add_one_le_exp ((σ₂ - 1) * ε * (r * ZStar))])
    have hs1 : Real.exp (-r * ZStar) =
        Real.exp (-(ε * r) * ZStar) * Real.exp (-((1 - ε) * (r * ZStar))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : Real.exp (-(σ₂ * ε * r) * ZStar) =
        Real.exp (-(ε * r) * ZStar) * Real.exp (-((σ₂ - 1) * ε * (r * ZStar))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hs1, hs2]
    have hsum_lt : Real.exp (-(ε * r) * ZStar) *
        (Real.exp (-((1 - ε) * (r * ZStar))) + Real.exp (-((σ₂ - 1) * ε * (r * ZStar)))) <
        Real.exp (-(ε * r) * ZStar) := by
      have h1 : Real.exp (-((1 - ε) * (r * ZStar))) +
          Real.exp (-((σ₂ - 1) * ε * (r * ZStar))) < 1 := by linarith
      simpa using mul_lt_mul_of_pos_left h1 (Real.exp_pos (-(ε * r) * ZStar))
    linarith [Real.exp_pos (-(σ₂ * r) * ZStar)]
  have hFZ_star : ZStar ≤ F ZStar := by
    have heqZ : ZStar = 1 - ((N₁ - v) * Real.exp (-r * ZStar) +
        N₂ * Real.exp (-(σ₂ * r) * ZStar) + v * Real.exp (-(ε * r) * ZStar)) := by
      have hvStar0' : asymptoticAllocation ![N₁, N₂] v 0 = v := hvStar0
      have hvStar1' : asymptoticAllocation ![N₁, N₂] v 1 = 0 := hvStar1
      dsimp only [ZStar, N] at *; rw [multiGroupFinalSize_def, Fin.sum_univ_two] at *
      rw [hvStar0', hvStar1', sub_zero, zero_mul, add_zero] at hF_star
      have heq1 : ∀ Z : ℝ, -(c * β / γ) * Z = -r * Z := fun Z ↦ by dsimp only [r]
      have heq2 : ∀ Z : ℝ, -ε * (c * β / γ) * Z = -(ε * r) * Z := fun Z ↦ by
        dsimp only [r]; ring
      have heq3 : ∀ Z : ℝ, -(c * β * σ₂ / γ) * Z = -(σ₂ * r) * Z := fun Z ↦ by
        dsimp only [r]; ring
      rw [heq1, heq2, heq3] at hF_star; linarith
    have hdiff : F ZStar - ZStar = (v - v₁) * (Real.exp (-(ε * r) * ZStar) +
        Real.exp (-(σ₂ * r) * ZStar) - Real.exp (-r * ZStar) -
        Real.exp (-(σ₂ * ε * r) * ZStar)) := by
      nth_rw 2 [heqZ]; dsimp only [F]; ring
    linarith [mul_nonneg (sub_nonneg.2 hv₁_le) h_gap_exp.le]
  by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt; change ZAlloc < ZStar at hlt
  let t := ZAlloc / ZStar
  have ht0 : 0 < t := div_pos hZAlloc_pos (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 hlt
  have htZ : t * ZStar = ZAlloc := div_mul_cancel₀ ZAlloc (by linarith)
  have hF_form : ∀ Z : ℝ, F Z = (N₁ - v₁) * (1 - Real.exp (-r * Z)) +
      (N₂ - (v - v₁)) * (1 - Real.exp (-(σ₂ * r) * Z)) +
      v₁ * (1 - Real.exp (-(ε * r) * Z)) + (v - v₁) * (1 - Real.exp (-(σ₂ * ε * r) * Z)) := by
    intro Z; dsimp only [F]; linarith
  have hm_conc : ∀ s > 0, t * (1 - Real.exp (-s * ZStar)) < 1 - Real.exp (-s * ZAlloc) := by
    intro s hs
    have h0 := one_sub_exp_strictConcave_mul ht0 ht1 (mul_pos hs (by linarith : 0 < ZStar))
    rw [show -(s * ZStar) = -s * ZStar by ring,
      show -t * (s * ZStar) = -s * (t * ZStar) by ring, htZ] at h0
    exact h0
  have hm1 := hm_conc r hr_pos
  have hm2 := hm_conc (σ₂ * r) (mul_pos (zero_lt_one.trans hσ) hr_pos)
  have hm3 := hm_conc (ε * r) (mul_pos hε₀ hr_pos)
  have hm4 := hm_conc (σ₂ * ε * r) (mul_pos (mul_pos (zero_lt_one.trans hσ) hε₀) hr_pos)
  have hv1_lt_N1 : 0 < N₁ - v₁ := by
    have h := (halloc_mem.1 0).2; simp only [Matrix.cons_val_zero] at h; linarith
  have hv2_le_N2 : 0 ≤ N₂ - (v - v₁) := by
    have h := (halloc_mem.1 1).2; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have h1 := mul_lt_mul_of_pos_left hm1 hv1_lt_N1
  have h2 := mul_le_mul_of_nonneg_left hm2.le hv2_le_N2
  have h3 := mul_le_mul_of_nonneg_left hm3.le ((halloc_mem.1 0).1)
  have h4 := mul_le_mul_of_nonneg_left hm4.le (sub_nonneg.2 hv₁_le)
  have hF_strict : t * F ZStar < F ZAlloc := by rw [hF_form ZStar, hF_form ZAlloc]; linarith
  have hlt_F : F ZStar < ZStar := (mul_lt_mul_iff_right₀ ht0).1 (by linarith [hFZ_alloc, htZ])
  linarith

end Papers.arxiv_2202_03909
