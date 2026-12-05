/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v1),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Section 4 Counterexample: Non-uniqueness of Classical HJB Solutions

Formalization of Section 4 (`Proposition 2`) of Hosoya (`arXiv:2203.10595v1`), studying the
Ramsey--Cass--Koopmans optimal growth problem with $\rho = 1$, $u(c) = c + \sqrt{c}$, and
$f(k) = k$. In this model, the value function $\bar{V}(k) = k + \sqrt{k}$ is a classical
solution to the HJB equation and an optimal trajectory with continuous consumption exists for
every $k > 0$, yet the Clairaut family $V_A(k) = A k + \frac{1}{4(A - 1)}$ ($A > 1$) yields
infinitely many additional classical solutions to the HJB equation whose induced policy fails
to solve the optimization problem whenever $k \neq \frac{1}{4(A - 1)^2}$.

## Main declarations

* `Papers.arxiv_2203_10595.uEx2`, `Papers.arxiv_2203_10595.fEx2`:
  instantaneous utility $u(c) = c + \sqrt{c}$ and linear production $f(k) = k$, together with
  `assumptionR_one`, `assumptionU_uEx2`, and `assumptionF_fEx2`.
* `Papers.arxiv_2203_10595.hjbHamiltonian_uEx2_fEx2`,
  `Papers.arxiv_2203_10595.hjbHamiltonian_uEx2_fEx2_eq_top`:
  exact HJB Hamiltonian calculation for $u(c) = c + \sqrt{c}$ and $f(k) = k$.
* `Papers.arxiv_2203_10595.isOptimalSolution_const_ex2`,
  `Papers.arxiv_2203_10595.valueFunction_ex2`,
  `Papers.arxiv_2203_10595.valueFunctionReal_ex2`,
  `Papers.arxiv_2203_10595.isClassicalHJBSolution_valueFunctionReal_ex2`:
  steady-state optimality of $(k^*(t), c^*(t)) \equiv (k, k)$, evaluation
  $\bar{V}(k) = k + \sqrt{k}$ on $(0, \infty)$, and verification that $\bar{V}$ solves the HJB
  equation classically.
* `Papers.arxiv_2203_10595.clairautSolEx2`,
  `Papers.arxiv_2203_10595.isClassicalHJBSolution_clairautSolEx2`,
  `Papers.arxiv_2203_10595.clairautSolEx2_ne_valueFunctionReal`,
  `Papers.arxiv_2203_10595.clairautPolicy_not_isOptimalSolution`:
  Clairaut family $V_A(k) = A k + \frac{1}{4(A - 1)}$ for $A > 1$, distinctness from
  $\bar{V}$, and failure of the induced policy off $k = \frac{1}{4(A - 1)^2}$.
* `Papers.arxiv_2203_10595.proposition2`:
  Section 4 proposition combining $\bar{V}(k) = k + \sqrt{k}$, classical HJB satisfaction,
  existence of continuous-consumption optimal solutions, and infinitely many distinct classical
  HJB solutions on $(0, \infty)$ (and on $\mathbb{R}$).

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`, Section 4):
  `Proposition 2`, equations , , and .

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section Primitives

/-- Instantaneous utility $u(c) = c + \sqrt{c}$ on $\mathbb{R}_+$ in Section 4. -/
@[expose] noncomputable def uEx2 (c : ℝ) : EReal := ((c + √c : ℝ) : EReal)

/-- Definitional unfolding of `uEx2`. -/
theorem uEx2_def (c : ℝ) : uEx2 c = ((c + √c : ℝ) : EReal) := rfl

@[simp]
theorem uEx2_apply (c : ℝ) : uEx2 c = ((c + √c : ℝ) : EReal) := rfl

/-- Linear production function $f(k) = k$ in Section 4. -/
@[expose] def fEx2 (k : ℝ) : ℝ := k

/-- Definitional unfolding of `fEx2`. -/
theorem fEx2_def (k : ℝ) : fEx2 k = k := rfl

@[simp]
theorem fEx2_apply (k : ℝ) : fEx2 k = k := rfl

/-- Discount rate $\rho = 1$ satisfies Assumption R. -/
theorem assumptionR_one : AssumptionR 1 := zero_lt_one

/-- Utility $u(c) = c + \sqrt{c}$ satisfies Assumption U. -/
theorem assumptionU_uEx2 : AssumptionU uEx2 := by
  have hcont_real : Continuous (fun c : ℝ ↦ c + √c) := continuous_id.add Real.continuous_sqrt
  have hconc_Ioi : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun c : ℝ ↦ c + √c) :=
    (concaveOn_id (convex_Ioi (0 : ℝ))).add
      (Real.strictConcaveOn_sqrt.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ)))
  have htoReal : (fun c : ℝ ↦ (uEx2 c).toReal) = fun c ↦ c + √c :=
    funext fun c ↦ EReal.toReal_coe _
  refine ⟨fun c _ ↦ by simp only [uEx2, EReal.coe_lt_top],
    fun c _ ↦ by simp [uEx2], ?_, ?_, ?_, ?_, ?_⟩
  · exact (EReal.continuous_coe_iff.mpr hcont_real).continuousOn
  · rw [htoReal]; exact hconc_Ioi
  · intro c₁ c₂ a b hc₁ hc₂ ha hb hab
    have hsqrt : a * √c₁ + b * √c₂ ≤ √(a * c₁ + b * c₂) := by
      simpa [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.2 hc₁ hc₂ ha hb hab
    simp only [uEx2, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · intro c₁ _ c₂ _ hle
    simp only [uEx2, EReal.coe_le_coe_iff]
    exact add_le_add hle (Real.sqrt_le_sqrt hle)
  · rw [htoReal]
    exact contDiff_id.contDiffOn.add (ContDiffOn.sqrt contDiffOn_id fun _ hx ↦ ne_of_gt hx)

/-- Linear production $f(k) = k$ satisfies Assumption F. -/
theorem assumptionF_fEx2 : AssumptionF fEx2 :=
  ⟨continuous_id.continuousOn, concaveOn_id (convex_Ici (0 : ℝ)), rfl⟩

end Primitives

section Hamiltonian

/-- Exact HJB Hamiltonian $H(k, p) = k p + \frac{1}{4(p - 1)}$ for $u(c) = c + \sqrt{c}$,
$f(k) = k$, and slope $p > 1$, attained uniquely at $c = \frac{1}{4(p - 1)^2}$. -/
theorem hjbHamiltonian_uEx2_fEx2 {k p : ℝ} (hp : 1 < p) :
    hjbHamiltonian uEx2 fEx2 k p = ((k * p + 1 / (4 * (p - 1)) : ℝ) : EReal) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1.ne'
  apply le_antisymm
  · refine iSup₂_le fun c hc ↦ ?_
    simp only [uEx2_apply, fEx2_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq_nn : 0 ≤ (p - 1) * (√c - 1 / (2 * (p - 1))) ^ 2 := by positivity
    have hsq_c : √c ^ 2 = c := Real.sq_sqrt hc
    have hid : (p - 1) * (√c - 1 / (2 * (p - 1))) ^ 2 =
        (k * p + 1 / (4 * (p - 1))) - ((k - c) * p + (c + √c)) := by
      calc (p - 1) * (√c - 1 / (2 * (p - 1))) ^ 2
          = (p - 1) * √c ^ 2 - √c + 1 / (4 * (p - 1)) := by field_simp [hp1_ne]; ring
        _ = (p - 1) * c - √c + 1 / (4 * (p - 1)) := by rw [hsq_c]
        _ = (k * p + 1 / (4 * (p - 1))) - ((k - c) * p + (c + √c)) := by ring
    linarith
  · let c₀ : ℝ := 1 / (4 * (p - 1) ^ 2)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hsqrt_c₀ : √c₀ = 1 / (2 * (p - 1)) := by
      have hsq : c₀ = (1 / (2 * (p - 1))) ^ 2 := by dsimp [c₀]; field_simp [hp1_ne]; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have heq : (fEx2 k - c₀) * p + (c₀ + √c₀) = k * p + 1 / (4 * (p - 1)) := by
      rw [fEx2_apply, hsqrt_c₀]
      dsimp [c₀]
      field_simp [hp1_ne]; ring
    have hle := le_hjbHamiltonian_of_nonneg (u := uEx2) (f := fEx2) (k := k) (p := p) hc₀_pos.le
    simpa only [uEx2_apply, ← EReal.coe_add, heq] using hle

/-- For slope $p \le 1$, the HJB Hamiltonian $H(k, p)$ for $u(c) = c + \sqrt{c}$ and $f(k) = k$
diverges to $+\infty$. -/
theorem hjbHamiltonian_uEx2_fEx2_eq_top {k p : ℝ} (hp : p ≤ 1) :
    hjbHamiltonian uEx2 fEx2 k p = ⊤ := by
  cases hx : hjbHamiltonian uEx2 fEx2 k p with
  | top => rfl
  | bot =>
    have h0 := le_hjbHamiltonian_of_nonneg (u := uEx2) (f := fEx2) (k := k) (p := p) le_rfl
    rw [hx] at h0
    simp only [fEx2_apply, uEx2_apply, sub_zero, Real.sqrt_zero, add_zero, ← EReal.coe_add,
      le_bot_iff] at h0
    exact absurd h0 (EReal.coe_ne_bot _)
  | coe M =>
    let R : ℝ := max 0 (M - k * p + 1)
    have hR_nn : 0 ≤ R := le_max_left _ _
    let c : ℝ := R ^ 2
    have hc_nn : 0 ≤ c := sq_nonneg R
    have hsqrt_c : √c = R := Real.sqrt_sq hR_nn
    have hle := le_hjbHamiltonian_of_nonneg (u := uEx2) (f := fEx2) (k := k) (p := p) hc_nn
    rw [hx] at hle
    simp only [uEx2_apply, fEx2_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, hsqrt_c] at hle
    have h1 : 0 ≤ (1 - p) * c := mul_nonneg (sub_nonneg.mpr hp) hc_nn
    have h2 : M - k * p + 1 ≤ R := le_max_right _ _
    nlinarith

end Hamiltonian

section SteadyStateOptimality

private lemma coe_eq_coe_ennreal_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (x : EReal) = (ENNReal.ofReal x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private lemma integrableOn_exp_neg_mul {T : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ Real.exp (-1 * t) * g t) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine (hg.norm.mul_const (max M 0)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_sqrt_of_integrableOn {T : ℝ} {c : ℝ → ℝ}
    (hc : IntegrableOn c (Icc 0 T)) :
    IntegrableOn (fun t ↦ √(c t)) (Icc 0 T) := by
  refine (hc.norm.add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  rcases le_or_gt (c t) 0 with hle0 | hgt0
  · rw [Real.sqrt_eq_zero'.mpr hle0]; linarith [abs_nonneg (c t)]
  · have hle_abs : c t ≤ |c t| := le_abs_self _
    nlinarith [Real.sq_sqrt hgt0.le, Real.sqrt_nonneg (c t)]

private lemma lintegral_Ioi_ofReal_eq_iSup {g : ℝ → ℝ}
    (hg_aem : ∀ n : ℕ, AEMeasurable g (volume.restrict (Ioc (0 : ℝ) (n + 1 : ℝ)))) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) =
      ⨆ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℝ), ENNReal.ofReal (g t) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (0 : ℝ) (n + 1 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (g t))
  have hF_mono : Monotone F := fun m n hmn t ↦
    Set.indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_right
        (by exact_mod_cast Nat.add_le_add_right hmn 1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1))
      (fun _ ↦ zero_le) t
  have hF_sup : ∀ t : ℝ, (⨆ n : ℕ, F n t) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (g t)) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      rw [Set.indicator_of_mem ht]
      refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ t) ?_
      have hmem : t ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
      exact le_iSup_of_le n (by simp [F, hmem])
    · have hnot : ∀ n : ℕ, t ∉ Ioc (0 : ℝ) ((n : ℝ) + 1) := fun n h ↦ ht h.1
      simp [F, ht, hnot]
  have hFn_aem : ∀ n : ℕ, AEMeasurable (F n) volume := fun n ↦
    (aemeasurable_indicator_iff measurableSet_Ioc).mpr
      (ENNReal.measurable_ofReal.comp_aemeasurable (hg_aem n))
  simp_rw [← hF_sup]
  rw [lintegral_iSup' hFn_aem (Eventually.of_forall fun _ _ _ hmn ↦ hF_mono hmn _)]
  exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Ioc _

/-- Tangent line upper bound
$x + \sqrt{x} \le (k + \sqrt{k}) + \left(1 + \frac{1}{2\sqrt{k}}\right)(x - k)$
for $k > 0$ and $x \ge 0$. -/
private lemma add_sqrt_le_tangent {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    x + √x ≤ k + √k + (1 + 1 / (2 * √k)) * (x - k) := by
  have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr hk
  have hsq_nn : 0 ≤ (√x - √k) ^ 2 / (2 * √k) := by positivity
  have hid : (√x - √k) ^ 2 / (2 * √k) =
      (k + √k + (1 + 1 / (2 * √k)) * (x - k)) - (x + √x) := by
    have hne : √k ≠ 0 := hsqrt_pos.ne'
    have hxx : √x ^ 2 = x := Real.sq_sqrt hx
    have hkk : √k ^ 2 = k := Real.sq_sqrt hk.le
    calc (√x - √k) ^ 2 / (2 * √k)
        = (√x ^ 2 - 2 * √x * √k + √k ^ 2) / (2 * √k) := by ring
      _ = (k + √k + (1 + 1 / (2 * √k)) * (x - k)) - (x + √x) := by
          field_simp [hne]; linear_combination hxx - hkk
  linarith

private lemma discountedUtility_const_ex2 {k : ℝ} (hk : 0 ≤ k) :
    discountedUtility 1 uEx2 (fun _ ↦ k) = ((k + √k : ℝ) : EReal) := by
  have hnn : 0 ≤ k + √k := add_nonneg hk (Real.sqrt_nonneg k)
  rw [discountedUtility_eq_pos_of_nonneg fun _ _ ↦ by
    simp only [uEx2, EReal.coe_nonneg]; exact hnn, posDiscountedIntegral_def]
  have hpos_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 * t)) *
      (uEx2 k).toENNReal) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 * t) * (k + √k)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    change ENNReal.ofReal (Real.exp (-1 * t)) * ENNReal.ofReal (k + √k) = _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hpos_eq,
    lintegral_Ioi_ofReal_eq_iSup (g := fun t ↦ Real.exp (-1 * t) * (k + √k)) fun _ ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).aemeasurable]
  have hval_n : ∀ n : ℕ,
      (∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-1 * t) * (k + √k))) =
        ENNReal.ofReal ((1 - Real.exp (-((n : ℝ) + 1))) * (k + √k)) := by
    intro n
    have hT : (0 : ℝ) < n + 1 := by positivity
    have hint_c : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 * t) * (k + √k))
        volume 0 (n + 1 : ℝ) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 (n + 1 : ℝ)
    have hprod_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * (k + √k))
        (Ioc 0 (n + 1 : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hint_c
    have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) (n + 1 : ℝ)))]
        fun t : ℝ ↦ Real.exp (-1 * t) * (k + √k) :=
      Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hnonneg,
      ← intervalIntegral.integral_of_le hT.le]
    let Ψ : ℝ → ℝ := fun t ↦ -Real.exp (-1 * t) * (k + √k)
    have hΨ_deriv : ∀ t ∈ uIcc (0 : ℝ) (n + 1 : ℝ),
        HasDerivAt Ψ (Real.exp (-1 * t) * (k + √k)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 * s)) (-1 * Real.exp (-1 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).exp
      exact (hd.neg.mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hint_c]
    dsimp [Ψ]
    simp only [mul_zero, Real.exp_zero, neg_mul, one_mul]
    congr 1; ring
  have hsup_eq : (⨆ n : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) (n + 1 : ℝ), ENNReal.ofReal (Real.exp (-1 * t) * (k + √k))) =
      ENNReal.ofReal (k + √k) := by
    simp_rw [hval_n]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have hexp_pos : 0 ≤ Real.exp (-((n : ℝ) + 1)) := Real.exp_nonneg _
      nlinarith
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rcases eq_or_lt_of_le hk with rfl | hk_pos
      · simp
      have hval_pos : 0 < k + √k := add_pos hk_pos (Real.sqrt_pos.mpr hk_pos)
      have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      obtain ⟨n, hn⟩ := exists_nat_gt ((k + √k) / (ε : ℝ))
      have hexp_lt : Real.exp (-((n : ℝ) + 1)) < (ε : ℝ) / (k + √k) := by
        have h1 : Real.exp (-((n : ℝ) + 1)) = (Real.exp ((n : ℝ) + 1))⁻¹ := Real.exp_neg _
        have h2 : (n : ℝ) + 1 < Real.exp ((n : ℝ) + 1) := by
          linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
        have h3 : (k + √k) / (ε : ℝ) < Real.exp ((n : ℝ) + 1) := by linarith
        rw [h1, inv_lt_comm₀ (Real.exp_pos _) (div_pos hε_pos hval_pos), inv_div]
        exact h3
      have hmul : Real.exp (-((n : ℝ) + 1)) * (k + √k) < (ε : ℝ) :=
        (lt_div_iff₀ hval_pos).mp hexp_lt
      calc ENNReal.ofReal (k + √k)
          ≤ ENNReal.ofReal ((1 - Real.exp (-((n : ℝ) + 1))) * (k + √k) + (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal ((1 - Real.exp (-((n : ℝ) + 1))) * (k + √k)) + ENNReal.ofReal ε :=
            ENNReal.ofReal_add_le
        _ ≤ (⨆ m : ℕ, ENNReal.ofReal ((1 - Real.exp (-((m : ℝ) + 1))) * (k + √k))) + ε := by
            rw [ENNReal.ofReal_coe_nnreal]
            gcongr
            exact le_iSup
              (fun m : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-((m : ℝ) + 1))) * (k + √k))) n
  rw [hsup_eq, ← coe_eq_coe_ennreal_ofReal hnn]

private lemma intervalIntegral_exp_neg_utility_le {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {k₁ c₁ : ℝ → ℝ} (hadm : IsAdmissible 1 uEx2 fEx2 k k₁ c₁) :
    (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t + √(c₁ t))) ≤ k + √k := by
  let m : ℝ := 1 + 1 / (2 * √k)
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hc_int : IntegrableOn c₁ (Icc 0 T) :=
    (hadm.c_locallyIntegrableOn.mono_set Icc_subset_Ici_self).integrableOn_isCompact
      isCompact_Icc
  have hu_int : IntegrableOn (fun t ↦ c₁ t + √(c₁ t)) (Icc 0 T) :=
    hc_int.add (integrableOn_sqrt_of_integrableOn hc_int)
  have hlin_int : IntegrableOn (fun t ↦ k + √k + m * (c₁ t - k)) (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((hc_int.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul m)
  have hu_i : IntervalIntegrable (fun t ↦ Real.exp (-1 * t) * (c₁ t + √(c₁ t))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_exp_neg_mul hu_int)
  have hlin_i : IntervalIntegrable (fun t ↦ Real.exp (-1 * t) * (k + √k + m * (c₁ t - k)))
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_exp_neg_mul hlin_int)
  have hstep1 : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t + √(c₁ t))) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (k + √k + m * (c₁ t - k)) := by
    refine intervalIntegral.integral_mono_on hT.le hu_i hlin_i fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (add_sqrt_le_tangent hk (hadm.c_nonneg ht.1))
      (Real.exp_nonneg _)
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-1 * t) * (k₁ t - k)
  have hk₁_ac : AbsolutelyContinuousOnInterval k₁ 0 T := hadm.k_ac hT
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T := by
    have hexp_cd : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-1 * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    obtain ⟨K, hK⟩ := hexp_cd.contDiffOn.exists_lipschitzOnWith
      (n := 1) (by decide) (convex_Icc 0 T) isCompact_Icc
    exact (uIcc_of_le hT.le ▸ hK).absolutelyContinuousOnInterval.mul
      (hk₁_ac.sub (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval)
  let rhs : ℝ → ℝ := fun t ↦ Real.exp (-1 * t) * (k - c₁ t)
  have hrhs_int : IntegrableOn rhs (Icc 0 T) :=
    integrableOn_exp_neg_mul ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hc_int)
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Φ (rhs t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hadm.ae_hasDerivAt, hne0] with
      t hdk ht0 ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 * s)) (-1 * Real.exp (-1 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).exp
    refine (hd_exp.mul ((hdk (lt_of_le_of_ne ht.1 ht0.symm)).sub_const k)).congr_deriv ?_
    simp only [rhs, fEx2]; ring
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT.le hrhs_int).mp ⟨hΦ_ac, hae_deriv⟩ T (right_mem_Icc.mpr hT.le)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hadm.apply_zero]
  have hΦT_ge : -Real.exp (-1 * T) * k ≤ Φ T := by
    dsimp [Φ]; have hkT : 0 ≤ k₁ T := hadm.k_nonneg hT.le; nlinarith [Real.exp_nonneg (-1 * T)]
  have hconst_i : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 * t) * (k + √k)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 T
  have hdiff_i : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-1 * t) * (c₁ t - k)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (integrableOn_exp_neg_mul (hc_int.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))))
  have hsub_eq : (∫ t in (0 : ℝ)..T, rhs t) =
      -(∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t - k)) := by
    have hfun : rhs = fun t ↦ -(Real.exp (-1 * t) * (c₁ t - k)) := by ext t; dsimp [rhs]; ring
    rw [hfun, intervalIntegral.integral_neg]
  rw [hΦ0, hsub_eq] at hftc
  have hdiff_le : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t - k)) ≤ k * Real.exp (-1 * T) := by
    linarith [hftc, hΦT_ge]
  have hint_const : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (k + √k)) =
      (1 - Real.exp (-1 * T)) * (k + √k) := by
    let Ψ : ℝ → ℝ := fun t ↦ -Real.exp (-1 * t) * (k + √k)
    have hΨ_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt Ψ (Real.exp (-1 * t) * (k + √k)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 * s)) (-1 * Real.exp (-1 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).exp
      exact (hd.neg.mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hconst_i]
    dsimp [Ψ]; simp only [mul_zero, Real.exp_zero]; ring
  have hsplit : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (k + √k + m * (c₁ t - k))) =
      (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (k + √k)) +
        m * ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t - k) := by
    have hfun : (fun t ↦ Real.exp (-1 * t) * (k + √k + m * (c₁ t - k))) =
        fun t ↦ Real.exp (-1 * t) * (k + √k) + m * (Real.exp (-1 * t) * (c₁ t - k)) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add hconst_i (hdiff_i.const_mul m),
      intervalIntegral.integral_const_mul]
  have hmk_le : m * k ≤ k + √k := by
    have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr hk
    have hne : √k ≠ 0 := hsqrt_pos.ne'
    have hkk : √k ^ 2 = k := Real.sq_sqrt hk.le
    have hmk_eq : m * k = k + √k / 2 := by
      dsimp [m]
      calc (1 + 1 / (2 * √k)) * k = (1 + 1 / (2 * √k)) * √k ^ 2 := by rw [hkk]
        _ = √k ^ 2 + √k / 2 := by field_simp [hne]
        _ = k + √k / 2 := by rw [hkk]
    linarith
  have hstep2 : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (k + √k + m * (c₁ t - k))) ≤ k + √k := by
    rw [hsplit, hint_const]
    have h1 : m * (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t - k)) ≤
        (m * k) * Real.exp (-1 * T) := by
      calc m * (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * (c₁ t - k))
          ≤ m * (k * Real.exp (-1 * T)) := mul_le_mul_of_nonneg_left hdiff_le hm_pos.le
        _ = (m * k) * Real.exp (-1 * T) := by ring
    have h2 : (m * k) * Real.exp (-1 * T) ≤ (k + √k) * Real.exp (-1 * T) :=
      mul_le_mul_of_nonneg_right hmk_le (Real.exp_nonneg _)
    linarith
  exact hstep1.trans hstep2

private lemma discountedUtility_le_const_ex2 {k : ℝ} (hk : 0 < k)
    {k₁ c₁ : ℝ → ℝ} (hadm : IsAdmissible 1 uEx2 fEx2 k k₁ c₁) :
    discountedUtility 1 uEx2 c₁ ≤ ((k + √k : ℝ) : EReal) := by
  rw [discountedUtility_eq_pos_of_nonneg fun t ht ↦ by
    have hc := hadm.c_nonneg (le_of_lt ht)
    simp only [uEx2, EReal.coe_nonneg]
    exact add_nonneg hc (Real.sqrt_nonneg _)]
  suffices hpos : posDiscountedIntegral 1 uEx2 c₁ ≤ ENNReal.ofReal (k + √k) by
    calc (posDiscountedIntegral 1 uEx2 c₁ : EReal)
        ≤ (ENNReal.ofReal (k + √k) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos
      _ = ((k + √k : ℝ) : EReal) :=
          (coe_eq_coe_ennreal_ofReal (add_nonneg hk.le (Real.sqrt_nonneg _))).symm
  have hpos_eq : posDiscountedIntegral 1 uEx2 c₁ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-1 * t) * (c₁ t + √(c₁ t))) := by
    rw [posDiscountedIntegral_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    change ENNReal.ofReal (Real.exp (-1 * t)) * ENNReal.ofReal (c₁ t + √(c₁ t)) = _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hpos_eq, lintegral_Ioi_ofReal_eq_iSup fun n ↦ by
    have hc_int : IntegrableOn c₁ (Icc 0 (n + 1 : ℝ)) :=
      (hadm.c_locallyIntegrableOn.mono_set Icc_subset_Ici_self).integrableOn_isCompact
        isCompact_Icc
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aemeasurable).mul
      ((hc_int.mono_set Ioc_subset_Icc_self).aemeasurable.add
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          (hc_int.mono_set Ioc_subset_Icc_self).aemeasurable))]
  refine iSup_le fun n ↦ ?_
  have hT : (0 : ℝ) < n + 1 := by positivity
  have hc_int : IntegrableOn c₁ (Icc 0 (n + 1 : ℝ)) :=
    (hadm.c_locallyIntegrableOn.mono_set Icc_subset_Ici_self).integrableOn_isCompact
      isCompact_Icc
  have hprod_int : IntegrableOn (fun t ↦ Real.exp (-1 * t) * (c₁ t + √(c₁ t)))
      (Ioc 0 (n + 1 : ℝ)) :=
    (integrableOn_exp_neg_mul
      (hc_int.add (integrableOn_sqrt_of_integrableOn hc_int))).mono_set Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) (n + 1 : ℝ)))]
      fun t ↦ Real.exp (-1 * t) * (c₁ t + √(c₁ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (hadm.c_nonneg ht.1.le) (Real.sqrt_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hnonneg,
    ← intervalIntegral.integral_of_le hT.le]
  exact ENNReal.ofReal_le_ofReal (intervalIntegral_exp_neg_utility_le hk hT hadm)

/-- **Steady-state optimality in Section 4.**
For $\rho = 1$, $u(c) = c + \sqrt{c}$, $f(k) = k$, and any $k > 0$, the constant path
$k^*(t) \equiv k$, $c^*(t) \equiv k$ is an optimal solution with value $k + \sqrt{k}$. -/
theorem isOptimalSolution_const_ex2 {k : ℝ} (hk : 0 < k) :
    IsOptimalSolution 1 uEx2 fEx2 k (fun _ ↦ k) (fun _ ↦ k) := by
  have hutil : discountedUtility 1 uEx2 (fun _ ↦ k) = ((k + √k : ℝ) : EReal) :=
    discountedUtility_const_ex2 hk.le
  have hadm : IsAdmissible 1 uEx2 fEx2 k (fun _ ↦ k) (fun _ ↦ k) := by
    refine ⟨fun _ _ ↦ hk.le, fun _ _ ↦ hk.le, ?_, locallyIntegrableOn_const k, ?_, ?_, rfl⟩
    · intro T _
      exact (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
    · exact integralDefined_of_nonneg measurable_const fun _ _ ↦ by
        simp only [uEx2, EReal.coe_nonneg]
        exact add_nonneg hk.le (Real.sqrt_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simpa [fEx2] using hasDerivAt_const t k
  refine ⟨hadm, ⟨k + √k, hutil⟩, fun k' c' hadm' ↦ ?_⟩
  rw [hutil]
  exact discountedUtility_le_const_ex2 hk hadm'

/-- Exact value function $\bar{V}(k) = k + \sqrt{k}$ for $k > 0$ when $\rho = 1$,
$u(c) = c + \sqrt{c}$, and $f(k) = k$. -/
theorem valueFunction_ex2 {k : ℝ} (hk : 0 < k) :
    valueFunction 1 uEx2 fEx2 k = ((k + √k : ℝ) : EReal) :=
  ((isOptimalSolution_const_ex2 hk).valueFunction_eq.1).trans (discountedUtility_const_ex2 hk.le)

/-- Real-valued value function $\bar{V}(k) = k + \sqrt{k}$ for $k > 0$ when $\rho = 1$,
$u(c) = c + \sqrt{c}$, and $f(k) = k$. -/
theorem valueFunctionReal_ex2 {k : ℝ} (hk : 0 < k) :
    valueFunctionReal 1 uEx2 fEx2 k = k + √k := by
  rw [valueFunctionReal_def, valueFunction_ex2 hk, EReal.toReal_coe]

/-- The value function $\bar{V}(k) = k + \sqrt{k}$ is a classical solution to the HJB equation
when $\rho = 1$, $u(c) = c + \sqrt{c}$, and $f(k) = k$. -/
theorem isClassicalHJBSolution_valueFunctionReal_ex2 :
    IsClassicalHJBSolution 1 uEx2 fEx2 (valueFunctionReal 1 uEx2 fEx2) := by
  let W : ℝ → ℝ := fun k ↦ k + √k
  have heq_on : EqOn (valueFunctionReal 1 uEx2 fEx2) W (Ioi 0) := fun k hk ↦
    valueFunctionReal_ex2 hk
  have hW_cd : ContDiffOn ℝ 1 W (Ioi 0) :=
    contDiff_id.contDiffOn.add (ContDiffOn.sqrt contDiffOn_id fun _ hx ↦ ne_of_gt hx)
  refine ⟨hW_cd.congr heq_on, fun k hk ↦ ?_⟩
  have hev : valueFunctionReal 1 uEx2 fEx2 =ᶠ[𝓝 k] W := by
    filter_upwards [Ioi_mem_nhds hk] with x hx; exact heq_on hx
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * √k)) k :=
    (Real.hasDerivAt_sqrt hk.ne').congr_deriv (by ring)
  have hd_W : HasDerivAt W (1 + 1 / (2 * √k)) k := (hasDerivAt_id k).add hd_sqrt
  have hderiv : deriv (valueFunctionReal 1 uEx2 fEx2) k = 1 + 1 / (2 * √k) :=
    (hd_W.congr_of_eventuallyEq hev).deriv
  have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr hk
  have hp_gt : 1 < deriv (valueFunctionReal 1 uEx2 fEx2) k := by
    rw [hderiv]; linarith [show (0 : ℝ) < 1 / (2 * √k) by positivity]
  rw [hjbHamiltonian_uEx2_fEx2 hp_gt, hderiv, valueFunctionReal_ex2 hk, EReal.coe_eq_coe_iff]
  have hne : √k ≠ 0 := hsqrt_pos.ne'
  have hkk : √k ^ 2 = k := Real.sq_sqrt hk.le
  calc k * (1 + 1 / (2 * √k)) + 1 / (4 * (1 + 1 / (2 * √k) - 1))
      = √k ^ 2 * (1 + 1 / (2 * √k)) + 1 / (4 * (1 + 1 / (2 * √k) - 1)) := by rw [hkk]
    _ = √k ^ 2 + √k := by field_simp [hne]; ring
    _ = 1 * (k + √k) := by rw [hkk]; ring

end SteadyStateOptimality

section ClairautSolutions

/-- Clairaut family of classical HJB solutions $V_A(k) = A k + \frac{1}{4(A - 1)}$ in
Section 4 for slope parameter $A > 1$. -/
@[expose] noncomputable def clairautSolEx2 (A k : ℝ) : ℝ :=
  A * k + 1 / (4 * (A - 1))

/-- Definitional unfolding of `clairautSolEx2`. -/
theorem clairautSolEx2_def (A k : ℝ) :
    clairautSolEx2 A k = A * k + 1 / (4 * (A - 1)) := rfl

@[simp]
theorem clairautSolEx2_apply (A k : ℝ) :
    clairautSolEx2 A k = A * k + 1 / (4 * (A - 1)) := rfl

/-- For every slope parameter $A > 1$, the affine function
$V_A(k) = A k + \frac{1}{4(A - 1)}$ is a classical solution to the HJB equation. -/
theorem isClassicalHJBSolution_clairautSolEx2 {A : ℝ} (hA : 1 < A) :
    IsClassicalHJBSolution 1 uEx2 fEx2 (clairautSolEx2 A) := by
  have hcd : ContDiffOn ℝ 1 (clairautSolEx2 A) (Ioi 0) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  refine ⟨hcd, fun k _ ↦ ?_⟩
  have hderiv : deriv (clairautSolEx2 A) k = A := by
    have hd : HasDerivAt (clairautSolEx2 A) A k :=
      (((hasDerivAt_id k).const_mul A).add_const (1 / (4 * (A - 1)))).congr_deriv (mul_one A)
    exact hd.deriv
  rw [hderiv, hjbHamiltonian_uEx2_fEx2 hA, clairautSolEx2_apply, EReal.coe_eq_coe_iff]
  ring

/-- For every $A > 1$, $V_A(k) \ge \bar{V}(k)$ on $(0, \infty)$ with strict inequality away from
the tangency point $k = \frac{1}{4(A - 1)^2}$, so $V_A$ differs from $\bar{V}$ on $(0, \infty)$. -/
theorem clairautSolEx2_ne_valueFunctionReal {A : ℝ} (hA : 1 < A) :
    ∃ k > 0, clairautSolEx2 A k ≠ valueFunctionReal 1 uEx2 fEx2 k := by
  have hA1 : 0 < A - 1 := sub_pos.mpr hA
  have hA1_ne : A - 1 ≠ 0 := hA1.ne'
  let k : ℝ := 1 / (4 * (A - 1) ^ 2) + 1
  have hk_pos : 0 < k := by dsimp [k]; positivity
  refine ⟨k, hk_pos, ?_⟩
  rw [clairautSolEx2_apply, valueFunctionReal_ex2 hk_pos]
  have hsqrt_ne : √k ≠ 1 / (2 * (A - 1)) := by
    intro heq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [Real.sq_sqrt hk_pos.le] at hsq
    have h1 : k = 1 / (4 * (A - 1) ^ 2) := by
      calc k = (1 / (2 * (A - 1))) ^ 2 := hsq
        _ = 1 / (4 * (A - 1) ^ 2) := by field_simp [hA1_ne]; ring
    dsimp [k] at h1
    linarith
  have hpos_diff : 0 < (A - 1) * (√k - 1 / (2 * (A - 1))) ^ 2 :=
    mul_pos hA1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne))
  have hid : (A - 1) * (√k - 1 / (2 * (A - 1))) ^ 2 =
      (A * k + 1 / (4 * (A - 1))) - (k + √k) := by
    have hkk : √k ^ 2 = k := Real.sq_sqrt hk_pos.le
    calc (A - 1) * (√k - 1 / (2 * (A - 1))) ^ 2
        = (A - 1) * √k ^ 2 - √k + 1 / (4 * (A - 1)) := by field_simp [hA1_ne]; ring
      _ = (A - 1) * k - √k + 1 / (4 * (A - 1)) := by rw [hkk]
      _ = (A * k + 1 / (4 * (A - 1))) - (k + √k) := by ring
  linarith

/-- For any slope $A > 1$ and $k > 0$, the Clairaut feedback ODE
$\dot{k}(t) = f(k(t)) - (u')^{-1}(V_A'(k(t))) = k(t) - \frac{1}{4(A - 1)^2}$ is solved globally
by $k_A(t) = \bar{k}_A + (k - \bar{k}_A)e^t$ with $c_A(t) \equiv \bar{k}_A$ satisfying
$u'(c_A(t)) = V_A'(k_A(t))$. -/
theorem clairautPolicy_solves_feedback_ode {A k : ℝ} (hA : 1 < A) :
    let kBar : ℝ := 1 / (4 * (A - 1) ^ 2)
    let kA : ℝ → ℝ := fun t ↦ kBar + (k - kBar) * Real.exp t
    kA 0 = k ∧
      (∀ t : ℝ, HasDerivAt kA (fEx2 (kA t) - kBar) t) ∧
      (∀ t : ℝ, deriv (fun x ↦ (uEx2 x).toReal) kBar = deriv (clairautSolEx2 A) (kA t)) := by
  intro kBar kA
  have hA1 : 0 < A - 1 := sub_pos.mpr hA
  have hkBar_pos : 0 < kBar := by dsimp [kBar]; positivity
  refine ⟨by simp [kA], fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd : HasDerivAt kA ((k - kBar) * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).const_mul (k - kBar)).const_add kBar
    refine hd.congr_deriv ?_
    simp [kA, fEx2]
  · have hsqrt_pos : 0 < √kBar := Real.sqrt_pos.mpr hkBar_pos
    have hsqrt_kBar : √kBar = 1 / (2 * (A - 1)) := by
      have hsq : kBar = (1 / (2 * (A - 1))) ^ 2 := by
        dsimp [kBar]; field_simp [hA1.ne']; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hu_deriv : HasDerivAt (fun x ↦ (uEx2 x).toReal) (1 + 1 / (2 * √kBar)) kBar := by
      have heq : (fun x : ℝ ↦ (uEx2 x).toReal) = fun x ↦ x + √x := by
        ext x; simp only [uEx2, EReal.toReal_coe]
      rw [heq]
      exact (hasDerivAt_id kBar).add ((Real.hasDerivAt_sqrt hkBar_pos.ne').congr_deriv (by ring))
    have hV_deriv : HasDerivAt (clairautSolEx2 A) A (kA t) :=
      (((hasDerivAt_id _).const_mul A).add_const (1 / (4 * (A - 1)))).congr_deriv (mul_one A)
    rw [hu_deriv.deriv, hV_deriv.deriv, hsqrt_kBar]
    field_simp [hA1.ne']; ring

/-- **Non-optimality of the HJB policy induced by $V_A$ ($A > 1$) off the tangency point.**
Solving $\dot{k}(t) = f(k(t)) - (u')^{-1}(V_A'(k(t))) = k(t) - \frac{1}{4(A - 1)^2}$ from
$k(0) = k > 0$ yields $k_A(t) = \bar{k}_A + (k - \bar{k}_A)e^t$ and $c_A(t) = \bar{k}_A$
with $\bar{k}_A = \frac{1}{4(A - 1)^2}$, which is never an optimal solution when
$k \neq \bar{k}_A$. -/
theorem clairautPolicy_not_isOptimalSolution {A k : ℝ} (hA : 1 < A) (hk : 0 < k)
    (hk_ne : k ≠ 1 / (4 * (A - 1) ^ 2)) :
    let kBar : ℝ := 1 / (4 * (A - 1) ^ 2)
    ¬ IsOptimalSolution 1 uEx2 fEx2 k
        (fun t ↦ kBar + (k - kBar) * Real.exp t) (fun _ ↦ kBar) := by
  intro kBar hopt
  have hkBar_pos : 0 < kBar := by
    have : 0 < A - 1 := sub_pos.mpr hA
    dsimp [kBar]; positivity
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hdiff_pos : 0 < kBar - k := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (kBar / (kBar - k))
    have hexp_gt : kBar / (kBar - k) < Real.exp ((n : ℝ) + 1) := by
      have h1 : (n : ℝ) + 1 < Real.exp ((n : ℝ) + 1) := by
        linarith [Real.add_one_le_exp ((n : ℝ) + 1)]
      linarith
    have hmul : kBar < Real.exp ((n : ℝ) + 1) * (kBar - k) :=
      (div_lt_iff₀ hdiff_pos).mp hexp_gt
    have hk_nn := hopt.isAdmissible.k_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    linarith [mul_comm (Real.exp ((n : ℝ) + 1)) (kBar - k)]
  · have hval_eq := hopt.valueFunction_eq.1
    rw [valueFunction_ex2 hk, discountedUtility_const_ex2 hkBar_pos.le,
      EReal.coe_eq_coe_iff] at hval_eq
    have hsqrt_lt : √kBar < √k := Real.sqrt_lt_sqrt hkBar_pos.le hgt
    linarith

/-- **Proposition 2 (Section 4).**
For $\rho = 1$, $u(c) = c + \sqrt{c}$, and $f(k) = k$:
1. The value function is $\bar{V}(k) = k + \sqrt{k}$ on $(0, \infty)$ and is a classical
   solution to the HJB equation.
2. For every $k > 0$, there exists an optimal solution $(k^*, c^*)$ with continuous
   consumption $c^*$.
3. There exist infinitely many classical solutions to the HJB equation distinct from $\bar{V}$
   on $(0, \infty)$ (and hence also on $\mathbb{R}$). -/
theorem proposition2 :
    (∀ k > 0, valueFunction 1 uEx2 fEx2 k = ((k + √k : ℝ) : EReal) ∧
      valueFunctionReal 1 uEx2 fEx2 k = k + √k) ∧
    IsClassicalHJBSolution 1 uEx2 fEx2 (valueFunctionReal 1 uEx2 fEx2) ∧
    (∀ k > 0, ∃ kstar cstar, IsOptimalSolution 1 uEx2 fEx2 k kstar cstar ∧
      ContinuousOn cstar (Ici 0)) ∧
    ((Ioi (0 : ℝ)).domRestrict '' {V : ℝ → ℝ | IsClassicalHJBSolution 1 uEx2 fEx2 V ∧
      ¬ EqOn V (valueFunctionReal 1 uEx2 fEx2) (Ioi 0)}).Infinite ∧
    {V : ℝ → ℝ | IsClassicalHJBSolution 1 uEx2 fEx2 V ∧
      V ≠ valueFunctionReal 1 uEx2 fEx2}.Infinite := by
  refine ⟨fun k hk ↦ ⟨valueFunction_ex2 hk, valueFunctionReal_ex2 hk⟩,
    isClassicalHJBSolution_valueFunctionReal_ex2,
    fun k hk ↦ ⟨fun _ ↦ k, fun _ ↦ k, isOptimalSolution_const_ex2 hk, continuousOn_const⟩,
    ?_, ?_⟩
  · have hsub : (fun A ↦ (Ioi (0 : ℝ)).domRestrict (clairautSolEx2 A)) '' Ioi (1 : ℝ) ⊆
        (Ioi (0 : ℝ)).domRestrict '' {V : ℝ → ℝ | IsClassicalHJBSolution 1 uEx2 fEx2 V ∧
          ¬ EqOn V (valueFunctionReal 1 uEx2 fEx2) (Ioi 0)} := by
      rintro _ ⟨A, hA, rfl⟩
      refine ⟨clairautSolEx2 A, ⟨isClassicalHJBSolution_clairautSolEx2 hA, fun heq ↦ ?_⟩, rfl⟩
      obtain ⟨k, hk, hne⟩ := clairautSolEx2_ne_valueFunctionReal hA
      exact hne (heq hk)
    have hinj : InjOn (fun A ↦ (Ioi (0 : ℝ)).domRestrict (clairautSolEx2 A)) (Ioi (1 : ℝ)) := by
      intro A₁ _ A₂ _ heq
      have h1 : clairautSolEx2 A₁ 1 = clairautSolEx2 A₂ 1 := by
        simpa [Set.domRestrict_apply] using congrFun heq ⟨1, zero_lt_one⟩
      have h2 : clairautSolEx2 A₁ 2 = clairautSolEx2 A₂ 2 := by
        simpa [Set.domRestrict_apply] using congrFun heq ⟨2, zero_lt_two⟩
      simp only [clairautSolEx2_apply] at h1 h2
      linarith
    exact ((Set.Ioi_infinite (1 : ℝ)).image hinj).mono hsub
  · have hsub : clairautSolEx2 '' Ioi (1 : ℝ) ⊆
        {V : ℝ → ℝ | IsClassicalHJBSolution 1 uEx2 fEx2 V ∧
          V ≠ valueFunctionReal 1 uEx2 fEx2} := by
      rintro _ ⟨A, hA, rfl⟩
      refine ⟨isClassicalHJBSolution_clairautSolEx2 hA, fun heq ↦ ?_⟩
      obtain ⟨k, _, hne⟩ := clairautSolEx2_ne_valueFunctionReal hA
      exact hne (congrFun heq k)
    have hinj : InjOn clairautSolEx2 (Ioi (1 : ℝ)) := by
      intro A₁ _ A₂ _ heq
      have h1 : clairautSolEx2 A₁ 1 = clairautSolEx2 A₂ 1 := congrFun heq 1
      have h2 : clairautSolEx2 A₁ 2 = clairautSolEx2 A₂ 2 := congrFun heq 2
      simp only [clairautSolEx2_apply] at h1 h2
      linarith
    exact ((Set.Ioi_infinite (1 : ℝ)).image hinj).mono hsub

end ClairautSolutions

end Papers.arxiv_2203_10595
