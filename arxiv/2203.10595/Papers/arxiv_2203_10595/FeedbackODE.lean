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

public import PaperLib.Analysis.Convex.ScalarSubdifferential
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Bellman
public import Papers.arxiv_2203_10595.ComparisonAndPureAccum
public import Papers.arxiv_2203_10595.Defs
public import Papers.arxiv_2203_10595.TheoremOne

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Feedback ODE Helpers: Marginal Utility Inverse, Growth Condition, and Positive Value Slope

Inada-type marginal utility condition `(i)`, inverse marginal utility `(u')⁻¹`, growth condition
( / ), strict positivity of $\bar{V}'$, existence of optimal trajectories
via the feedback ordinary differential equation (, Theorem 2), and uniqueness of the
concave increasing classical solution to the HJB equation (Theorem 3).

## Main declarations

* `Papers.arxiv_2203_10595.Theorem2HypI`, `Papers.arxiv_2203_10595.uPrimeInv`:
  assumption `(i)` on marginal utility $u'$ and its inverse $(u')^{-1}$ on $\mathbb{R}_{++}$.
* `Papers.arxiv_2203_10595.tendsto_exp_mul_pureAccumPath_zero`,
  `Papers.arxiv_2203_10595.valueFunction_le_upper_of_ii`,
  `Papers.arxiv_2203_10595.valueFunction_finite_of_ii`,
  `Papers.arxiv_2203_10595.deriv_valueFunctionReal_pos`:
  asymptotic growth condition  / , finiteness of $\bar{V}$ under `(i)`
  and `(ii)`, and strict positivity of $\bar{V}'$.
* `Papers.arxiv_2203_10595.tendsto_exp_mul_of_bounds`:
  asymptotic transversality decay $e^{-\rho T} V(k^*(T)) \to 0$ under pure-accumulation bounds.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`):
  Section 4 (`Theorem 2`, `Theorem 3`, ), Appendix Subsection C.3, and Appendix Subsection C.4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section MarginalUtilityInverse

/-- **Condition (i) of Theorem 2.**
The marginal utility $u'$ is strictly decreasing on $\mathbb{R}_{++}$ and maps
$\mathbb{R}_{++}$ onto $\mathbb{R}_{++}$. -/
@[expose] def Theorem2HypI (u : ℝ → EReal) : Prop :=
  StrictAntiOn (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) ∧
    Set.image (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) = Ioi 0

theorem theorem2HypI_def (u : ℝ → EReal) :
    Theorem2HypI u =
      (StrictAntiOn (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) ∧
        Set.image (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) = Ioi 0) := rfl

theorem theorem2HypI_iff {u : ℝ → EReal} :
    Theorem2HypI u ↔
      StrictAntiOn (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) ∧
        Set.image (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) = Ioi 0 := Iff.rfl

theorem Theorem2HypI.strictAntiOn {u : ℝ → EReal} (hi : Theorem2HypI u) :
    StrictAntiOn (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) := hi.1

theorem Theorem2HypI.image_eq {u : ℝ → EReal} (hi : Theorem2HypI u) :
    Set.image (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) = Ioi 0 := hi.2

/-- Inverse marginal utility $(u')^{-1}(p)$ for $p > 0$. -/
noncomputable def uPrimeInv (u : ℝ → EReal) (p : ℝ) : ℝ := by
  classical
  exact if h : ∃ c > 0, deriv (fun x ↦ (u x).toReal) c = p then Classical.choose h else 0

private lemma exists_deriv_u_eq {u : ℝ → EReal} (hi : Theorem2HypI u) {p : ℝ} (hp : 0 < p) :
    ∃ c > 0, deriv (fun x ↦ (u x).toReal) c = p := by
  have hp_mem : p ∈ Set.image (fun c ↦ deriv (fun x ↦ (u x).toReal) c) (Ioi 0) := by
    rw [hi.2]; exact hp
  exact hp_mem

private lemma uPrimeInv_spec_aux {u : ℝ → EReal} (hi : Theorem2HypI u) {p : ℝ} (hp : 0 < p) :
    0 < uPrimeInv u p ∧ deriv (fun x ↦ (u x).toReal) (uPrimeInv u p) = p := by
  classical
  have hex := exists_deriv_u_eq hi hp
  have heq : uPrimeInv u p = Classical.choose hex := by
    dsimp only [uPrimeInv]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [heq]; exact Classical.choose_spec hex

/-- Positivity $(u')^{-1}(p) > 0$ for every $p > 0$. -/
theorem uPrimeInv_pos {u : ℝ → EReal} (hi : Theorem2HypI u) {p : ℝ} (hp : 0 < p) :
    0 < uPrimeInv u p := (uPrimeInv_spec_aux hi hp).1

/-- Right-inverse identity $u'((u')^{-1}(p)) = p$ for every $p > 0$. -/
@[simp]
theorem deriv_uPrimeInv {u : ℝ → EReal} (hi : Theorem2HypI u) {p : ℝ} (hp : 0 < p) :
    deriv (fun x ↦ (u x).toReal) (uPrimeInv u p) = p := (uPrimeInv_spec_aux hi hp).2

/-- Left-inverse identity $(u')^{-1}(u'(c)) = c$ for every $c > 0$. -/
theorem uPrimeInv_deriv {u : ℝ → EReal} (hi : Theorem2HypI u) {c : ℝ} (hc : 0 < c) :
    uPrimeInv u (deriv (fun x ↦ (u x).toReal) c) = c := by
  have hp : 0 < deriv (fun x ↦ (u x).toReal) c := by
    have hmem : deriv (fun x ↦ (u x).toReal) c ∈
        Set.image (fun x ↦ deriv (fun y ↦ (u y).toReal) x) (Ioi 0) := mem_image_of_mem _ hc
    rwa [hi.2] at hmem
  exact hi.1.injOn (uPrimeInv_pos hi hp) hc (deriv_uPrimeInv hi hp)

/-- Strict antitonicity of $(u')^{-1}$ on $\mathbb{R}_{++}$. -/
theorem uPrimeInv_strictAntiOn {u : ℝ → EReal} (hi : Theorem2HypI u) :
    StrictAntiOn (uPrimeInv u) (Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hc₁ : 0 < uPrimeInv u p₁ := uPrimeInv_pos hi hp₁
  have hc₂ : 0 < uPrimeInv u p₂ := uPrimeInv_pos hi hp₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h1 := deriv_uPrimeInv hi hp₁; rw [heq, deriv_uPrimeInv hi hp₂] at h1; linarith
  · have hgt := hi.1 hc₁ hc₂ hlt
    dsimp only at hgt; rw [deriv_uPrimeInv hi hp₁, deriv_uPrimeInv hi hp₂] at hgt; linarith

/-- Continuity of $(u')^{-1}$ on $\mathbb{R}_{++}$. -/
theorem uPrimeInv_continuousOn {u : ℝ → EReal} (hi : Theorem2HypI u) :
    ContinuousOn (uPrimeInv u) (Ioi 0) := by
  rw [Metric.continuousOn_iff]; intro p₀ hp₀ ε hε
  set c₀ : ℝ := uPrimeInv u p₀
  have hc₀ : 0 < c₀ := uPrimeInv_pos hi hp₀
  set ε' : ℝ := min ε (c₀ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hc₀)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hc_lo : 0 < c₀ - ε' := by linarith [min_le_right ε (c₀ / 2)]
  have hc_hi : 0 < c₀ + ε' := by linarith
  let u' : ℝ → ℝ := fun x ↦ deriv (fun y ↦ (u y).toReal) x
  have h0 : u' c₀ = p₀ := deriv_uPrimeInv hi hp₀
  have hp_hi : p₀ < u' (c₀ - ε') := by
    have h1 := hi.1 hc_lo hc₀ (by linarith); dsimp [u'] at h1 h0; linarith
  have hp_lo : u' (c₀ + ε') < p₀ := by
    have h1 := hi.1 hc₀ hc_hi (by linarith); dsimp [u'] at h1 h0; linarith
  refine ⟨min (u' (c₀ - ε') - p₀) (p₀ - u' (c₀ + ε')),
    lt_min (sub_pos.mpr hp_hi) (sub_pos.mpr hp_lo), fun p hp hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist ⊢
  have hlt_hi : p < u' (c₀ - ε') := by
    linarith [hdist.1, min_le_left (u' (c₀ - ε') - p₀) (p₀ - u' (c₀ + ε'))]
  have hgt_lo : u' (c₀ + ε') < p := by
    linarith [hdist.2, min_le_right (u' (c₀ - ε') - p₀) (p₀ - u' (c₀ + ε'))]
  have hup_lo : u' (c₀ + ε') ∈ Ioi (0 : ℝ) := by
    have hm : u' (c₀ + ε') ∈ Set.image u' (Ioi 0) := mem_image_of_mem _ hc_hi; rwa [hi.2] at hm
  have hup_hi : u' (c₀ - ε') ∈ Ioi (0 : ℝ) := by
    have hm : u' (c₀ - ε') ∈ Set.image u' (Ioi 0) := mem_image_of_mem _ hc_lo; rwa [hi.2] at hm
  have hc_lt : uPrimeInv u p < c₀ + ε' := by
    simpa [u', uPrimeInv_deriv hi hc_hi] using uPrimeInv_strictAntiOn hi hup_lo hp hgt_lo
  have hc_gt : c₀ - ε' < uPrimeInv u p := by
    simpa [u', uPrimeInv_deriv hi hc_lo] using uPrimeInv_strictAntiOn hi hp hup_hi hlt_hi
  exact ⟨by linarith, by linarith⟩

end MarginalUtilityInverse

section GrowthAndPositivity

private lemma continuous_exp_neg_mul {ρ : ℝ} : Continuous (fun s : ℝ ↦ Real.exp (-ρ * s)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma hasDerivAt_exp_neg_mul {ρ t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ρ)).exp

/-- Bound a Lebesgue integral over $(0, \infty)$ by uniform bounds over $(0, n + 1]$. -/
theorem lintegral_Ioi_le_of_Ioc_nat_le {φ : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ (volume.restrict (Ioi (0 : ℝ)))) {B : ℝ≥0∞}
    (hbound : ∀ n : ℕ, (∫⁻ t in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), φ t) ≤ B) :
    (∫⁻ t in Ioi (0 : ℝ), φ t) ≤ B := by
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator φ
  have hseq_mono : Monotone seq := fun m n hmn t ↦ by
    dsimp [seq, indicator]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩ h2
    · exact zero_le
    · exact le_rfl
  have hsup_eq : (∫⁻ t in Ioi (0 : ℝ), φ t) = ⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), seq n t := by
    rw [← lintegral_iSup' (fun n ↦ hφ.indicator measurableSet_Ioc)
      (Eventually.of_forall fun t m n hmn ↦ hseq_mono hmn t)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hmem : t ∈ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨ht, hn.le.trans (by push_cast; linarith)⟩
    refine le_antisymm ?_ (iSup_le fun m ↦ indicator_le_self _ _ t)
    calc φ t = seq n t := by dsimp [seq]; rw [indicator_of_mem hmem]
      _ ≤ ⨆ m : ℕ, seq m t := le_iSup (fun m ↦ seq m t) n
  rw [hsup_eq]
  refine iSup_le fun n ↦ ?_
  have hind : (∫⁻ t in Ioi (0 : ℝ), seq n t) = ∫⁻ t in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), φ t := by
    dsimp [seq]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  rw [hind]; exact hbound n

/-- Closed-form interval integral $\int_0^T e^{-\rho t}\,dt = (1 - e^{-\rho T})/\rho$. -/
theorem integral_exp_neg_mul_Ioc {ρ T : ℝ} (hρ : ρ ≠ 0) :
    (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t)) = (1 - Real.exp (-ρ * T)) / ρ := by
  have hd_prim : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ (-1 / ρ) * Real.exp (-ρ * r)) (Real.exp (-ρ * s)) s := fun s _ ↦ by
    refine (hasDerivAt_exp_neg_mul.const_mul (-1 / ρ)).congr_deriv ?_; field_simp [hρ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
    (continuous_exp_neg_mul.intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- Uniform bound $\int_0^\infty e^{-\rho t} B\,dt \le B/\rho$ for $B \ge 0$ and $\rho > 0$. -/
theorem lintegral_exp_neg_mul_const_Ioi_le {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * B)) ≤ ENNReal.ofReal (B / ρ) := by
  refine lintegral_Ioi_le_of_Ioc_nat_le (by fun_prop) fun n ↦ ?_
  let T : ℝ := (n + 1 : ℕ); have hT : 0 < T := by dsimp [T]; positivity
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-ρ * t) * B) :=
    continuous_exp_neg_mul.mul continuous_const
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hcont.intervalIntegrable 0 T))
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) hB),
    ← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_mul_const,
    integral_exp_neg_mul_Ioc hρ.ne']
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ρ * T)]) hρ.le) hB).trans_eq
    (one_div_mul_eq_div ρ B))

/-- Convergence of finite-horizon integrals $\int_0^{n+1} g$ to $\int_{(0, \infty)} g$. -/
theorem tendsto_intervalIntegral_to_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
  have heq_set : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), g t) =
      fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator g t := by
    ext n
    rw [intervalIntegral.integral_of_le (by positivity), integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  rw [heq_set]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun _ ↦ hg.1.indicator measurableSet_Ioc)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t)
    hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨N, hN⟩ := exists_nat_gt t
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
    indicator_of_mem (show t ∈ Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) from
      ⟨ht, hN.le.trans (Nat.cast_le.mpr (Nat.le_succ_of_le hn))⟩) g

/-- **Asymptotic growth condition.**
For any concave nondecreasing function $V : \mathbb{R}_{++} \to \mathbb{R}$, under Assumptions R
and F and condition `(ii)` of Theorem 2, $\lim_{t \to \infty} e^{-\rho t} V(\hat{k}(t, k)) = 0$
for every $k > 0$. -/
theorem tendsto_exp_mul_pureAccumPath_zero {ρ : ℝ} {f V : ℝ → ℝ}
    (hR : AssumptionR ρ) (hF : AssumptionF f) (hii : Theorem2ConditionII ρ f)
    (hV_conc : ConcaveOn ℝ (Ioi 0) V) (hV_mono : MonotoneOn V (Ioi 0))
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t ↦ Real.exp (-ρ * t) * V (pureAccumPath f k t)) atTop (𝓝 0) := by
  obtain ⟨k₁, hk₁, k₂, _, p₂, hp₂_sub, hd₁_gt, hρ_gt, hp₂⟩ := hii
  have hd₁ : 0 < derivWithin f (Ioi k₁) k₁ := hR.trans hd₁_gt
  obtain ⟨hA_nn, _⟩ := hF.le_tangent_of_mem_scalarSubdiff hp₂_sub
  let ε : ℝ := min k k₁ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hk hk₁)
  have hk_int : k ∈ interior (Ioi (0 : ℝ)) := by rwa [interior_Ioi]
  obtain ⟨q, hq⟩ := hV_conc.nonempty_scalarSubdiff_of_mem_interior hk_int
  set A : ℝ := (f k₂ - p₂ * k₂) / p₂
  have hA_div_nn : 0 ≤ A := div_nonneg hA_nn hp₂.le
  have hlo : ∀ᶠ t in atTop, Real.exp (-ρ * t) * V ε ≤
      Real.exp (-ρ * t) * V (pureAccumPath f k t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hge := pureAccumPath_ge_pos hF hk₁ hp₂_sub hd₁ hp₂ hk ht
    exact mul_le_mul_of_nonneg_left (hV_mono hε_pos (hε_pos.trans_le hge) hge) (Real.exp_nonneg _)
  have hhi : ∀ᶠ t in atTop, Real.exp (-ρ * t) * V (pureAccumPath f k t) ≤
      Real.exp (-ρ * t) * (V k + |q| * k) + |q| * (k + A) * Real.exp (-(ρ - p₂) * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hpos := pureAccumPath_pos hF hk₁ hp₂_sub hd₁ hp₂ hk ht
    have hle_kp := pureAccumPath_le_kPlus hF hk₁ hp₂_sub hd₁ hp₂ hk ht
    have hV_ub : V (pureAccumPath f k t) ≤ V k + |q| * (pureAccumPath f k t + k) := by
      have hsub := hq (pureAccumPath f k t) hpos
      have habs : q * (pureAccumPath f k t - k) ≤ |q| * (pureAccumPath f k t + k) :=
        (le_abs_self _).trans ((abs_mul q _).le.trans (mul_le_mul_of_nonneg_left
          (by rw [abs_sub_le_iff]; constructor <;> linarith) (abs_nonneg q)))
      linarith
    have hkp_ub : kPlus f p₂ k₂ k t ≤ (k + A) * Real.exp (p₂ * t) := by
      rw [kPlus_apply]; dsimp [A]
      have hexp1 : 1 - Real.exp (-p₂ * t) ≤ 1 := by linarith [Real.exp_pos (-p₂ * t)]
      calc Real.exp (p₂ * t) * (k + ((f k₂ - p₂ * k₂) / p₂) * (1 - Real.exp (-p₂ * t)))
        _ ≤ Real.exp (p₂ * t) * (k + ((f k₂ - p₂ * k₂) / p₂) * 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left hexp1 hA_div_nn) k) (Real.exp_nonneg _)
        _ = (k + ((f k₂ - p₂ * k₂) / p₂)) * Real.exp (p₂ * t) := by ring
    have hexp_prod : Real.exp (-ρ * t) * Real.exp (p₂ * t) = Real.exp (-(ρ - p₂) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-ρ * t) * V (pureAccumPath f k t)
      _ ≤ Real.exp (-ρ * t) * (V k + |q| * (kPlus f p₂ k₂ k t + k)) :=
          mul_le_mul_of_nonneg_left (hV_ub.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (add_le_add_left hle_kp k) (abs_nonneg q)) _))
            (Real.exp_nonneg _)
      _ ≤ Real.exp (-ρ * t) * (V k + |q| * ((k + A) * Real.exp (p₂ * t) + k)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left (add_le_add_left hkp_ub k) (abs_nonneg q)) _)
            (Real.exp_nonneg _)
      _ = Real.exp (-ρ * t) * (V k + |q| * k) +
            |q| * (k + A) * (Real.exp (-ρ * t) * Real.exp (p₂ * t)) := by ring
      _ = Real.exp (-ρ * t) * (V k + |q| * k) + |q| * (k + A) * Real.exp (-(ρ - p₂) * t) := by
          rw [hexp_prod]
  have hlim_exp1 : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR))
  have hlim_exp2 : Tendsto (fun t : ℝ ↦ Real.exp (-(ρ - p₂) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hρ_gt)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hlo hhi
  · simpa using hlim_exp1.mul_const (V ε)
  · simpa using (hlim_exp1.mul_const (V k + |q| * k)).add (hlim_exp2.const_mul (|q| * (k + A)))

private lemma u_le_linear_of_assumptionU {u : ℝ → EReal} (hU : AssumptionU u)
    {c₁ c : ℝ} (hc₁ : 0 < c₁) (hc : 0 ≤ c) :
    u c ≤ (((u c₁).toReal + deriv (fun x ↦ (u x).toReal) c₁ * (c - c₁) : ℝ) : EReal) := by
  let g : ℝ → ℝ := fun x ↦ (u x).toReal
  set m : ℝ := deriv g c₁
  have hg_diff : DifferentiableAt ℝ g c₁ :=
    (hU.contDiffOn_toReal.differentiableOn one_ne_zero c₁ hc₁).differentiableAt (Ioi_mem_nhds hc₁)
  have hpos : ∀ x > 0, u x ≤ ((g c₁ + m * (x - c₁) : ℝ) : EReal) := fun x hx ↦ by
    have hm_sub : m ∈ ConcaveOn.scalarSubdiff (Ioi 0) g c₁ := by
      rw [hU.concaveOn_toReal.scalarSubdiff_eq_Icc_of_mem_interior (by rwa [interior_Ioi]),
        hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi c₁),
        hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio c₁)]
      exact ⟨le_rfl, le_rfl⟩
    rw [← hU.coe_toReal hx, EReal.coe_le_coe_iff]; linarith [hm_sub x hx]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos zero_lt_one (by positivity)
    have hseq_tend : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n ↦ u (seq n)) atTop (𝓝 (u 0)) :=
      (hU.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall fun n ↦ (hseq_pos n).le))
    have h2 : Tendsto (fun n ↦ ((g c₁ + m * (seq n - c₁) : ℝ) : EReal)) atTop
        (𝓝 ((g c₁ + m * (0 - c₁) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.mul (hseq_tend.sub tendsto_const_nhds)))
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n ↦ hpos (seq n) (hseq_pos n))
  · exact hpos c hc_pos

private lemma lintegral_exp_mul_c_le_of_isAdmissible {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hF : AssumptionF f)
    {k₂ p₂ : ℝ} (hp₂_sub : p₂ ∈ ConcaveOn.scalarSubdiff (Ici 0) f k₂) (hρ_gt : p₂ < ρ)
    {k : ℝ} {k_path c_path : ℝ → ℝ} (hadm : IsAdmissible ρ u f k k_path c_path) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * c_path t)) ≤
      ENNReal.ofReal (k + (f k₂ - p₂ * k₂) / ρ) := by
  obtain ⟨hA_nn, htan⟩ := hF.le_tangent_of_mem_scalarSubdiff hp₂_sub
  set A : ℝ := f k₂ - p₂ * k₂
  have hf_ub : ∀ x ≥ 0, f x ≤ ρ * x + A := fun x hx ↦ by
    have h1 := htan x hx; have h2 : p₂ * x ≤ ρ * x := mul_le_mul_of_nonneg_right hρ_gt.le hx
    dsimp [A]; linarith
  have hfin_T : ∀ T : ℝ, 0 < T →
      (∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (Real.exp (-ρ * t) * c_path t)) ≤
        ENNReal.ofReal (k + A / ρ) := fun T hT ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.exp (-ρ * s) * k_path s
    have hexp_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-ρ * s)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-ρ * s)) 0 T :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
        fun _ _ ↦ hexp_cd.contDiffAt
    have hg_ac : AbsolutelyContinuousOnInterval g 0 T := hexp_ac.mul (hadm.k_ac hT)
    have hg_ftc : ∫ s in (0 : ℝ)..T, deriv g s = Real.exp (-ρ * T) * k_path T - k := by
      simpa [g, hadm.apply_zero] using hg_ac.integral_deriv_eq_sub
    have hc_int : IntegrableOn c_path (Icc 0 T) :=
      (hadm.c_locallyIntegrableOn.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-ρ * s)) (Icc 0 T) :=
      continuous_exp_neg_mul.continuousOn
    have hec_int : IntegrableOn (fun s ↦ Real.exp (-ρ * s) * c_path s) (Icc 0 T) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
      refine (hc_int.norm.mul_const (max M 0)).mono'
        ((hexp_cont.aestronglyMeasurable measurableSet_Icc).mul hc_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
    have heA_int : IntegrableOn (fun s ↦ Real.exp (-ρ * s) * A) (Icc 0 T) :=
      (hexp_cont.mul continuousOn_const).integrableOn_Icc
    have hae_le : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        deriv g s ≤ Real.exp (-ρ * s) * (A - c_path s) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hadm.ae_hasDerivAt, hne0] with
        s hs hs0 hst
      have hd_g : HasDerivAt g
          (Real.exp (-ρ * s) * (-ρ * k_path s + (f (k_path s) - c_path s))) s :=
        (hasDerivAt_exp_neg_mul.mul (hs (lt_of_le_of_ne hst.1 hs0.symm))).congr_deriv (by ring)
      rw [hd_g.deriv]
      exact mul_le_mul_of_nonneg_left (by linarith [hf_ub (k_path s) (hadm.k_nonneg hst.1)])
        (Real.exp_nonneg _)
    have hint_le : (∫ s in (0 : ℝ)..T, deriv g s) ≤
        ∫ s in (0 : ℝ)..T, Real.exp (-ρ * s) * (A - c_path s) := by
      have hrhs_int :
          IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * (A - c_path s)) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
        exact (heA_int.sub hec_int).congr_fun (fun s _ ↦ (mul_sub _ _ _).symm) measurableSet_Icc
      exact intervalIntegral.integral_mono_ae_restrict hT.le hg_ac.intervalIntegrable_deriv
        hrhs_int hae_le
    have hint_rhs : (∫ s in (0 : ℝ)..T, Real.exp (-ρ * s) * (A - c_path s)) =
        A * (∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) -
          ∫ s in (0 : ℝ)..T, Real.exp (-ρ * s) * c_path s := by
      have h1 : (fun s ↦ Real.exp (-ρ * s) * (A - c_path s)) =
          fun s ↦ A * Real.exp (-ρ * s) - Real.exp (-ρ * s) * c_path s := by ext s; ring
      rw [h1, intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (heA_int.congr_fun
          (fun s _ ↦ mul_comm _ _) measurableSet_Icc))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hec_int),
        intervalIntegral.integral_const_mul]
    have hint_exp : (∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) ≤ 1 / ρ := by
      rw [integral_exp_neg_mul_Ioc hR.ne']
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ρ * T)]) hR.le
    have hkT_nn : 0 ≤ Real.exp (-ρ * T) * k_path T :=
      mul_nonneg (Real.exp_nonneg _) (hadm.k_nonneg hT.le)
    have hA_mul : A * (∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) ≤ A / ρ :=
      (mul_le_mul_of_nonneg_left hint_exp hA_nn).trans_eq (mul_one_div A ρ)
    have hEC_le : (∫ s in (0 : ℝ)..T, Real.exp (-ρ * s) * c_path s) ≤ k + A / ρ := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hec_int))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hadm.c_nonneg hs.1.le))),
      ← intervalIntegral.integral_of_le hT.le]
    exact ENNReal.ofReal_le_ofReal hEC_le
  refine lintegral_Ioi_le_of_Ioc_nat_le ?_ fun n ↦ hfin_T ((n + 1 : ℕ) : ℝ) (by positivity)
  have hc_aem : AEMeasurable c_path (volume.restrict (Ioi (0 : ℝ))) :=
    (hadm.c_locallyIntegrableOn.aestronglyMeasurable.aemeasurable).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  exact ENNReal.measurable_ofReal.comp_aemeasurable
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aemeasurable.mul hc_aem)

private lemma isCompact_Icc_sep_le {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (hψ : ContinuousOn ψ (Icc a b)) :
    IsCompact {t ∈ Icc a b | φ t ≤ ψ t} := by
  have heq : {t ∈ Icc a b | φ t ≤ ψ t} =
      (fun t : Icc a b ↦ (t : ℝ)) '' {t : Icc a b | φ t ≤ ψ t} := by
    ext x; simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact ((isCompact_iff_isCompact_univ.mp isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hφ)
      (continuousOn_iff_continuous_domRestrict.mp hψ)) (subset_univ _)).image
    continuous_subtype_val

/-- **Upper bound on $\bar{V}(k)$ under Theorem 2 conditions `(i)` and `(ii)`.**
Under Assumptions R, U, and F and conditions `(i)` and `(ii)`, for every $k > 0$ there exists
$c_1 > 0$ with $m := u'(c_1) > 0$ such that every admissible pair in $A_k$ has discounted utility
at most $(u(c_1) - m)/\rho$, and hence $\bar{V}(k) \le (u(c_1) - m)/\rho$. -/
theorem valueFunction_le_upper_of_ii {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    {k : ℝ} (hk : 0 < k) :
    ∃ c₁ > 0,
      0 < deriv (fun x ↦ (u x).toReal) c₁ ∧
      valueFunction ρ u f k ≤
        ((((u c₁).toReal - deriv (fun x ↦ (u x).toReal) c₁) / ρ : ℝ) : EReal) := by
  obtain ⟨_, _, k₂, _, p₂, hp₂_sub, _, hρ_gt, _⟩ := hii
  obtain ⟨hA_nn, _⟩ := hF.le_tangent_of_mem_scalarSubdiff hp₂_sub
  set C_k : ℝ := k + (f k₂ - p₂ * k₂) / ρ
  have hCk_pos : 0 < C_k := add_pos_of_pos_of_nonneg hk (div_nonneg hA_nn hR.le)
  set c₁ : ℝ := ρ * C_k + 1
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; nlinarith
  set m : ℝ := deriv (fun x ↦ (u x).toReal) c₁
  have hm_pos : 0 < m := by
    have hm_mem : m ∈ Set.image (fun x ↦ deriv (fun y ↦ (u y).toReal) x) (Ioi 0) :=
      mem_image_of_mem _ hc₁_pos
    rwa [hi.2] at hm_mem
  have hub_adm : ∀ k_path c_path : ℝ → ℝ, IsAdmissible ρ u f k k_path c_path →
      discountedUtility ρ u c_path ≤ ((((u c₁).toReal - m) / ρ : ℝ) : EReal) := by
    intro k_path c_path hadm
    have hEC := lintegral_exp_mul_c_le_of_isAdmissible hR hF hp₂_sub hρ_gt hadm
    let B : ℝ := |(u c₁).toReal - m * c₁|
    have h_expB := lintegral_exp_neg_mul_const_Ioi_le hR (abs_nonneg ((u c₁).toReal - m * c₁))
    have hpos_lt : posDiscountedIntegral ρ u c_path < ⊤ := by
      have hle : posDiscountedIntegral ρ u c_path ≤
          ENNReal.ofReal (B / ρ) + ENNReal.ofReal m * ENNReal.ofReal C_k := by
        calc posDiscountedIntegral ρ u c_path
          _ ≤ ∫⁻ t in Ioi (0 : ℝ),
                (ENNReal.ofReal (Real.exp (-ρ * t) * B) +
                  ENNReal.ofReal m * ENNReal.ofReal (Real.exp (-ρ * t) * c_path t)) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have hlin_ub : u (c_path t) ≤ ((B + m * c_path t : ℝ) : EReal) :=
                (u_le_linear_of_assumptionU hU hc₁_pos (hadm.c_nonneg ht.le)).trans
                  (EReal.coe_le_coe_iff.mpr (by linarith [le_abs_self ((u c₁).toReal - m * c₁)]))
              have htoenn : (u (c_path t)).toENNReal ≤ ENNReal.ofReal (B + m * c_path t) := by
                cases huc : u (c_path t) with
                | bot => simp
                | top =>
                  rw [huc] at hlin_ub; exact absurd hlin_ub (not_le_of_gt (EReal.coe_lt_top _))
                | coe r =>
                  rw [huc, EReal.coe_le_coe_iff] at hlin_ub
                  rw [EReal.real_coe_toENNReal]; exact ENNReal.ofReal_le_ofReal hlin_ub
              calc ENNReal.ofReal (Real.exp (-ρ * t)) * (u (c_path t)).toENNReal
                _ ≤ ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (B + m * c_path t) :=
                    mul_le_mul_right htoenn _
                _ = ENNReal.ofReal (Real.exp (-ρ * t) * B) +
                      ENNReal.ofReal m * ENNReal.ofReal (Real.exp (-ρ * t) * c_path t) := by
                    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
                      show Real.exp (-ρ * t) * (B + m * c_path t) =
                        Real.exp (-ρ * t) * B + m * (Real.exp (-ρ * t) * c_path t) by ring,
                      ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
                        (mul_nonneg hm_pos.le (mul_nonneg (Real.exp_nonneg _)
                          (hadm.c_nonneg ht.le))), ENNReal.ofReal_mul hm_pos.le]
          _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * B)) +
                ENNReal.ofReal m *
                  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * c_path t) := by
              rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (B / ρ) + ENNReal.ofReal m * ENNReal.ofReal C_k :=
              add_le_add h_expB (mul_le_mul_right hEC _)
      exact hle.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
    by_cases hneg_top : negDiscountedIntegral ρ u c_path = ⊤
    · rw [discountedUtility_def, hneg_top, ← EReal.coe_ennreal_toReal hpos_lt.ne]; simp
    have hneg_lt : negDiscountedIntegral ρ u c_path < ⊤ := lt_top_iff_ne_top.mpr hneg_top
    rw [discountedUtility_eq_integral_of_integrableOn
      hadm.integralDefined.measurable hpos_lt hneg_lt, EReal.coe_le_coe_iff]
    obtain ⟨hint_u, hae_fin⟩ := integrableOn_discounted_toReal_of_finite_parts
      hadm.integralDefined.measurable hpos_lt hneg_lt
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-ρ * t)) (Ioi 0) := by
      refine ⟨continuous_exp_neg_mul.aestronglyMeasurable, ?_⟩; dsimp [HasFiniteIntegral]
      have heq : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-ρ * t)‖ₑ) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * 1) :=
        lintegral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), mul_one])
      rw [heq]
      exact (lintegral_exp_neg_mul_const_Ioi_le hR zero_le_one).trans_lt ENNReal.ofReal_lt_top
    have hint_exp_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t)) = 1 / ρ := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-ρ * ((n + 1 : ℕ) : ℝ))) / ρ)
          atTop (𝓝 (1 / ρ)) := by
        have he1 : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
            (neg_lt_zero.mpr hR))).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he1).div_const ρ
      have heq_fn : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-ρ * t)) =
          fun n : ℕ ↦ (1 - Real.exp (-ρ * ((n + 1 : ℕ) : ℝ))) / ρ := by
        ext n; exact integral_exp_neg_mul_Ioc hR.ne'
      exact tendsto_nhds_unique (tendsto_intervalIntegral_to_Ioi hint_exp) (heq_fn ▸ hlim)
    have hint_c : IntegrableOn (fun t ↦ Real.exp (-ρ * t) * c_path t) (Ioi 0) := by
      refine ⟨continuous_exp_neg_mul.aestronglyMeasurable.mul
        ((hadm.c_locallyIntegrableOn.aestronglyMeasurable).mono_measure
          (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)), ?_⟩
      dsimp [HasFiniteIntegral]
      have heq_nn : (∫⁻ t in Ioi (0 : ℝ), ‖Real.exp (-ρ * t) * c_path t‖ₑ) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * c_path t) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hadm.c_nonneg ht.le))]
      rw [heq_nn]; exact hEC.trans_lt ENNReal.ofReal_lt_top
    have hint_c_le : (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * c_path t) ≤ C_k := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_c
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
          mul_nonneg (Real.exp_nonneg _) (hadm.c_nonneg ht.le)))
      rw [← hof] at hEC; exact (ENNReal.ofReal_le_ofReal_iff hCk_pos.le).mp hEC
    let lin : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * ((u c₁).toReal - m * c₁) +
      m * (Real.exp (-ρ * t) * c_path t)
    have hmono_int : (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (u (c_path t)).toReal) ≤
        ∫ t in Ioi (0 : ℝ), lin t := by
      refine integral_mono_ae hint_u ((hint_exp.mul_const _).add (hint_c.const_mul m)) ?_
      filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ioi] with t ⟨hb, ht_top⟩ ht0
      have hulin := u_le_linear_of_assumptionU hU hc₁_pos (hadm.c_nonneg ht0.le)
      cases huc : u (c_path t) with
      | bot => rw [huc] at hb; simp at hb
      | top => rw [huc] at ht_top; simp at ht_top
      | coe r =>
        rw [huc, EReal.coe_le_coe_iff] at hulin; simp only [EReal.toReal_coe, lin]
        have hmul := mul_le_mul_of_nonneg_left hulin (Real.exp_nonneg (-ρ * t))
        linarith [show Real.exp (-ρ * t) * ((u c₁).toReal + m * (r - c₁)) =
          Real.exp (-ρ * t) * ((u c₁).toReal - m * c₁) + m * (Real.exp (-ρ * t) * r) by ring]
    calc (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (u (c_path t)).toReal)
      _ ≤ ∫ t in Ioi (0 : ℝ), lin t := hmono_int
      _ = ((u c₁).toReal - m * c₁) * (1 / ρ) +
            m * ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * c_path t := by
          dsimp [lin]
          rw [integral_add (hint_exp.mul_const _) (hint_c.const_mul m), integral_mul_const,
            integral_const_mul, mul_comm _ ((u c₁).toReal - m * c₁), hint_exp_eq]
      _ ≤ ((u c₁).toReal - m * c₁) * (1 / ρ) + m * C_k := by
            linarith [mul_le_mul_of_nonneg_left hint_c_le hm_pos.le]
      _ = ((u c₁).toReal - m) / ρ := by dsimp [c₁]; field_simp [hR.ne']; ring
  exact ⟨c₁, hc₁_pos, hm_pos, valueFunction_le_iff.mpr hub_adm⟩

/-- **Finiteness of $\bar{V}(k)$ under Theorem 2 conditions `(i)` and `(ii)`.**
Under Assumptions R, U, and F and conditions `(i)` and `(ii)`, $\bar{V}(k) \in \mathbb{R}$ is
finite for every $k > 0$. -/
theorem valueFunction_finite_of_ii {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    {k : ℝ} (hk : 0 < k) :
    ∃ v : ℝ, valueFunction ρ u f k = (v : EReal) := by
  obtain ⟨c₁, _, _, hV_ub⟩ := valueFunction_le_upper_of_ii hR hU hF hi hii hk
  obtain ⟨k₁, hk₁, k₂, _, p₂, hp₂_sub, hd₁_gt, _, hp₂⟩ := hii
  have hd₁ : 0 < derivWithin f (Ioi k₁) k₁ := hR.trans hd₁_gt
  obtain ⟨hA_nn, htan⟩ := hF.le_tangent_of_mem_scalarSubdiff hp₂_sub
  let ε : ℝ := min k k₁ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hk hk₁)
  have hε_lt_k : ε < k := by dsimp [ε]; linarith [min_le_left k k₁]
  have hε_lt_k₁ : ε < k₁ := by dsimp [ε]; linarith [min_le_right k k₁]
  have hfε_pos : 0 < f ε := hF.pos_of_lt_of_rightDeriv_pos hk₁ hd₁ hε_pos hε_lt_k₁
  let c₀ : ℝ := f ε / 2
  have hc₀_pos : 0 < c₀ := half_pos hfε_pos
  let g_const : ℝ → ℝ := fun x ↦ f x - c₀
  have hg_cont : ContinuousOn g_const (Ioi 0) :=
    (hF.continuousOn.mono Ioi_subset_Ici_self).sub continuousOn_const
  have hk_le_kPlus : ∀ T : ℝ, 0 < T → k ≤ kPlus f p₂ k₂ k T := fun T hT ↦ by
    simpa only [kPlus_zero] using
      kPlus_monotoneOn hp₂ hk hA_nn (le_rfl : (0 : ℝ) ∈ Ici 0) hT.le hT.le
  obtain ⟨y, hy0, hy_all⟩ := ODE.exists_forall_ge_hasDerivWithinAt_Ici_of_bounds
    hk hg_cont (fun _ _ ↦ hε_pos) (fun T hT ↦ hε_lt_k.le.trans (hk_le_kPlus T hT))
    (fun _ _ _ _ _ ↦ le_rfl) ((kPlus_monotoneOn hp₂ hk hA_nn).mono fun _ hx ↦ le_of_lt hx)
    (fun T hT ↦ ⟨hε_lt_k.le, hk_le_kPlus T hT⟩)
    (fun T hT z hz0 hz_pos hz_deriv t ht ↦ by
      rw [zero_add] at hz_pos hz_deriv ht
      have hz_cont : ContinuousOn z (Icc 0 T) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
      have hupper_t : z t ≤ kPlus f p₂ k₂ k t :=
        lemma1_comparison_of_hasDerivWithinAt
          (h₁ := fun _ x ↦ g_const x) (h₂ := fun _ x ↦ p₂ * (x - k₂) + f k₂)
          hT.le le_rfl
          (fun _ _ x hx ↦ by dsimp [g_const]; linarith [htan x hx.le])
          (Or.inr ⟨((continuous_const.mul (continuous_snd.sub continuous_const)).add
              continuous_const).continuousOn,
            fun _ _ _ _ ↦ ⟨univ, Filter.univ_mem, p₂, fun _ x y _ _ ↦ by
              rw [show p₂ * (x - k₂) + f k₂ - (p₂ * (y - k₂) + f k₂) = p₂ * (x - y) by ring,
                abs_mul, abs_of_pos hp₂]⟩⟩)
          hz0 (kPlus_zero f p₂ k₂ k) hz_pos (fun s hs ↦ kPlus_pos hp₂ hk hA_nn hs.1)
          hz_cont (fun s _ ↦ (kPlus_hasDerivAt hp₂.ne' s).continuousAt.continuousWithinAt)
          ((hF.continuousOn.comp hz_cont fun s hs ↦ (hz_pos s hs).le).sub continuousOn_const)
          (fun s _ ↦ ((continuousAt_const.mul ((kPlus_hasDerivAt hp₂.ne' s).continuousAt.sub
            continuousAt_const)).add continuousAt_const).continuousWithinAt)
          hz_deriv (fun s _ ↦ (kPlus_hasDerivAt hp₂.ne' s).hasDerivWithinAt) t ht
      have hlower_t : ε ≤ z t := by
        by_contra hnot; push Not at hnot
        let S : Set ℝ := {s ∈ Icc 0 t | ε ≤ z s}
        have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
        have hS_comp : IsCompact S := isCompact_Icc_sep_le continuousOn_const (hz_cont.mono hsub)
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h0 ↦ by subst h0; linarith)
        set t_plus : ℝ := sSup S
        have ht_plus_mem : t_plus ∈ S :=
          hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht_pos.le⟩, hε_lt_k.le.trans hz0.ge⟩
        have ht_plus_lt : t_plus < t := lt_of_le_of_ne ht_plus_mem.1.2 (fun heq ↦ by
          have hle := ht_plus_mem.2; rw [heq] at hle; linarith)
        have hlt_after : ∀ s ∈ Ioc t_plus t, z s < ε := fun s hs ↦ by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (le_csSup hS_comp.bddAbove
            ⟨⟨ht_plus_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
        have hz_plus : z t_plus = ε := by
          refine le_antisymm ?_ ht_plus_mem.2
          have hnhds : (𝓝[Ioc t_plus t] t_plus).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht_plus_lt.ne]
            exact left_mem_Icc.mpr ht_plus_lt.le
          have hc_ioc : ContinuousWithinAt z (Ioc t_plus t) t_plus :=
            (hz_cont t_plus (hsub ht_plus_mem.1)).mono
              fun s hs ↦ ⟨ht_plus_mem.1.1.trans hs.1.le, hs.2.trans ht.2⟩
          exact le_of_tendsto hc_ioc
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
        have hd_right : HasDerivWithinAt z (f ε - c₀) (Ioi t_plus) t_plus := by
          have hd0 := hz_deriv t_plus (hsub ht_plus_mem.1)
          dsimp [g_const] at hd0; rw [hz_plus] at hd0
          refine hd0.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioo (-1) t, isOpen_Ioo,
            ⟨by linarith [ht_plus_mem.1.1], ht_plus_lt⟩, fun s ⟨⟨_, hsb⟩, hsp⟩ ↦
              ⟨ht_plus_mem.1.1.trans hsp.le, hsb.le.trans ht.2⟩⟩)
        have hsl_tend := hasDerivWithinAt_iff_tendsto_slope.mp hd_right
        simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
          at hsl_tend
        obtain ⟨s, hs_sl, hs_ioo⟩ :=
          ((hsl_tend.eventually (lt_mem_nhds (by dsimp [c₀]; linarith : 0 < f ε - c₀))).and
            (Ioo_mem_nhdsGT ht_plus_lt)).exists
        rw [slope_def_field, hz_plus] at hs_sl
        have := (div_pos_iff_of_pos_right (sub_pos.mpr hs_ioo.1)).mp hs_sl
        exact not_lt_of_ge (hlt_after s ⟨hs_ioo.1, hs_ioo.2.le⟩).le (by linarith)
      exact ⟨hlower_t, hupper_t.trans (kPlus_monotoneOn hp₂ hk hA_nn ht.1 hT.le ht.2)⟩)
  set u₀ : ℝ := (u c₀).toReal
  have hu0_coe : u c₀ = (u₀ : EReal) := (hU.coe_toReal hc₀_pos).symm
  have hpos_lt : posDiscountedIntegral ρ u (fun _ ↦ c₀) < ⊤ := by
    have hle : posDiscountedIntegral ρ u (fun _ ↦ c₀) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * |u₀|) := by
      rw [posDiscountedIntegral_def]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [hu0_coe, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_abs_self u₀) (Real.exp_nonneg _))
    exact hle.trans_lt
      ((lintegral_exp_neg_mul_const_Ioi_le hR (abs_nonneg u₀)).trans_lt ENNReal.ofReal_lt_top)
  have hneg_lt : negDiscountedIntegral ρ u (fun _ ↦ c₀) < ⊤ := by
    have hle : negDiscountedIntegral ρ u (fun _ ↦ c₀) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * |u₀|) := by
      rw [negDiscountedIntegral_def]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [hu0_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (neg_le_abs u₀) (Real.exp_nonneg _))
    exact hle.trans_lt
      ((lintegral_exp_neg_mul_const_Ioi_le hR (abs_nonneg u₀)).trans_lt ENNReal.ofReal_lt_top)
  have hy_ci_cont : ContinuousOn y (Ici 0) := fun t ht ↦ (hy_all t ht).2.continuousWithinAt
  have hadm : IsAdmissible ρ u f k y (fun _ ↦ c₀) := by
    refine isAdmissible_iff.mpr ⟨fun t ht ↦ (hy_all t ht).1.le, fun _ _ ↦ hc₀_pos.le,
      fun T hT ↦ ?_, locallyIntegrableOn_const c₀,
      integralDefined_iff.mpr ⟨measurable_const, Or.inl hpos_lt⟩, ?_, hy0⟩
    · have hg_y_cont : ContinuousOn (fun t ↦ f (y t) - c₀) (Icc 0 T) :=
        (hF.continuousOn.comp (hy_ci_cont.mono Icc_subset_Ici_self)
          fun t ht ↦ (hy_all t ht.1).1.le).sub continuousOn_const
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le hg_y_cont.integrableOn_Icc).mpr fun t ht ↦ ?_).1
      rw [hy0]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hy0]
      have hd_ioo : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt y (f (y s) - c₀) s := fun s hs ↦
        (hy_all s hs.1.le).2.hasDerivAt
          (Filter.mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hd_ioo
        ((hg_y_cont.mono (uIcc_of_le ht_pos.le ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
        ((hy_ci_cont 0 le_rfl).mono Ioi_subset_Ici_self)
        ((hy_ci_cont t ht.1).continuousAt (Ici_mem_nhds ht_pos)).continuousWithinAt
      linarith [hy0]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht ↦ (hy_all t ht.le).2.hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
  have hval_lb : ((∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * u₀ : ℝ) : EReal) ≤
      valueFunction ρ u f k := by
    have hutil := discountedUtility_eq_integral_of_integrableOn
      (ρ := ρ) (u := u) (c := fun _ ↦ c₀) measurable_const hpos_lt hneg_lt
    dsimp [u₀]
    rw [← hutil]
    exact le_valueFunction_of_isAdmissible hadm
  cases hval : valueFunction ρ u f k with
  | bot => rw [hval] at hval_lb; exact absurd hval_lb (not_le_of_gt (EReal.bot_lt_coe _))
  | top => rw [hval] at hV_ub; exact absurd hV_ub (not_le_of_gt (EReal.coe_lt_top _))
  | coe v => exact ⟨v, rfl⟩

/-- **Strict positivity of marginal value $\bar{V}'(k) > 0$.**
Under Assumptions R, U, and F and conditions `(i)` and `(ii)` of Theorem 2, if the value function
$\bar{V}$ is a classical solution to the HJB equation, then $\bar{V}'(k) > 0$ for every $k > 0$. -/
theorem deriv_valueFunctionReal_pos {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    (hsol : IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f))
    {k : ℝ} (hk : 0 < k) :
    0 < deriv (valueFunctionReal ρ u f) k := by
  let V : ℝ → ℝ := valueFunctionReal ρ u f
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦
    valueFunction_finite_of_ii hR hU hF hi hii hx
  have hV_mono : MonotoneOn V (Ioi 0) := valueFunctionReal_monoOn hR hF hii hfin
  have hV_diff : DifferentiableAt ℝ V k :=
    (hsol.contDiffOn.differentiableOn one_ne_zero k hk).differentiableAt (Ioi_mem_nhds hk)
  have hV_nonneg : 0 ≤ deriv V k := by
    have htend : Tendsto (slope V k) (𝓝[>] k) (𝓝 (deriv V k)) :=
      (hasDerivAt_iff_tendsto_slope.mp hV_diff.hasDerivAt).mono_left
        (nhdsWithin_mono k fun _ hx ↦ ne_of_gt hx)
    refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hV_mono hk (hk.trans hy) hy.le)) (sub_nonneg.mpr hy.le)
  by_contra hnot_pos
  have hd_zero : deriv V k = 0 := le_antisymm (not_lt.mp hnot_pos) hV_nonneg
  have hhjb0 := hsol.hjb_eq hk
  rw [hd_zero] at hhjb0
  obtain ⟨c₁, hc₁_pos, hm_pos, hV_le⟩ := valueFunction_le_upper_of_ii hR hU hF hi hii hk
  rw [← coe_valueFunctionReal_of_finite (hfin k hk), EReal.coe_le_coe_iff] at hV_le
  have hu_c1_le : u c₁ ≤ ((ρ * V k : ℝ) : EReal) := by
    simpa [hhjb0] using le_hjbHamiltonian_of_nonneg (u := u) (f := f) (k := k) (p := 0) hc₁_pos.le
  rw [← hU.coe_toReal hc₁_pos, EReal.coe_le_coe_iff] at hu_c1_le
  have hrho_le : ρ * V k ≤ (u c₁).toReal - deriv (fun x ↦ (u x).toReal) c₁ := by
    have h1 := (le_div_iff₀ hR).mp hV_le; linarith [mul_comm ρ (V k)]
  linarith

end GrowthAndPositivity

section FeedbackODEAndTheorems2And3

/-- Exact evaluation of the HJB Hamiltonian at a positive interior maximizer $c^*$ satisfying
$u'(c^*) = p$. -/
theorem hjbHamiltonian_eq_of_deriv_u_eq {u : ℝ → EReal} {f : ℝ → ℝ}
    (hU : AssumptionU u) {k p cstar : ℝ} (hcstar : 0 < cstar)
    (hderiv : deriv (fun x ↦ (u x).toReal) cstar = p) :
    hjbHamiltonian u f k p = (((f k - cstar) * p + (u cstar).toReal : ℝ) : EReal) := by
  apply le_antisymm
  · rw [hjbHamiltonian_le_iff]; intro c hc
    have hulin := u_le_linear_of_assumptionU hU hcstar hc; rw [hderiv] at hulin
    calc (((f k - c) * p : ℝ) : EReal) + u c
      _ ≤ (((f k - c) * p : ℝ) : EReal) +
            (((u cstar).toReal + p * (c - cstar) : ℝ) : EReal) := add_le_add_right hulin _
      _ = (((f k - cstar) * p + (u cstar).toReal : ℝ) : EReal) := by norm_cast; ring
  · have h1 := le_hjbHamiltonian_of_nonneg (u := u) (f := f) (k := k) (p := p) hcstar.le
    rwa [← hU.coe_toReal hcstar, ← EReal.coe_add] at h1

private lemma exists_shrinking_interval_of_lt_eps {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (hF : AssumptionF f) (hi : Theorem2HypI u) {k₁ : ℝ}
    (hV_pos_deriv : ∀ x > 0, 0 < deriv V x) (hV_hjb : IsClassicalHJBSolution ρ u f V)
    {k : ℝ} (hk : 0 < k) {T : ℝ} {y : ℝ → ℝ}
    (hy0 : y 0 = k) (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hy_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y (f (y t) - uPrimeInv u (deriv V (y t))) (Icc 0 T) t)
    (hlt_eps : ∃ t₀ ∈ Icc 0 T, y t₀ < min k k₁ / 2) :
    ∃ a b c₀ : ℝ, 0 < a ∧ a < b ∧ b < T ∧ 0 < c₀ ∧
      (∀ s ∈ Icc a b, y s < min k k₁ / 2) ∧
      (∀ s ∈ Icc a b, HasDerivAt y (f (y s) - uPrimeInv u (deriv V (y s))) s) ∧
      (∀ s ∈ Icc a b, f (y s) - uPrimeInv u (deriv V (y s)) ≤ -c₀) := by
  let ε' : ℝ := min k k₁ / 2
  have hε'_lt_k : ε' < k := by dsimp [ε']; linarith [min_le_left k k₁]
  let g : ℝ → ℝ := fun x ↦ f x - uPrimeInv u (deriv V x)
  have hdV_cont : ContinuousOn (deriv V) (Ioi 0) :=
    hV_hjb.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (hF.continuousOn.mono Ioi_subset_Ici_self).sub
      ((uPrimeInv_continuousOn hi).comp hdV_cont fun x hx ↦ hV_pos_deriv x hx)
  have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  obtain ⟨t₀, ht₀, hy_t₀⟩ := hlt_eps
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (fun h0 ↦ by subst h0; linarith [min_le_left k k₁])
  let S : Set ℝ := {s ∈ Icc 0 t₀ | ε' ≤ y s}
  have hsub₀ : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hS_comp : IsCompact S := isCompact_Icc_sep_le continuousOn_const (hy_cont.mono hsub₀)
  set t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_comp.sSup_mem ⟨0, ⟨le_rfl, ht₀_pos.le⟩, hε'_lt_k.le.trans hy0.ge⟩
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 (fun heq ↦ by
    have hle := ht₁_mem.2; rw [heq] at hle; dsimp [ε'] at hle; linarith)
  have hlt_after : ∀ s ∈ Ioc t₁ t₀, y s < ε' := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_comp.bddAbove ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
  have hy_t₁ : y t₁ = ε' := by
    refine le_antisymm ?_ ht₁_mem.2
    have hnhds : (𝓝[Ioc t₁ t₀] t₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc ht₁_lt.ne]
      exact left_mem_Icc.mpr ht₁_lt.le
    have hc_ioc : ContinuousWithinAt y (Ioc t₁ t₀) t₁ :=
      (hy_cont t₁ (hsub₀ ht₁_mem.1)).mono fun s hs ↦ ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.trans ht₀.2⟩
    exact le_of_tendsto hc_ioc (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
  have hy_hasDeriv_ioo : ∀ s ∈ Ioo t₁ t₀, HasDerivAt y (g (y s)) s := fun s hs ↦ by
    have hs_ioo : s ∈ Ioo 0 T := ⟨ht₁_mem.1.1.trans_lt hs.1, hs.2.trans_le ht₀.2⟩
    exact (hy_deriv s (Ioo_subset_Icc_self hs_ioo)).hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
  obtain ⟨t₂, ht₂, ht₂_slope⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ g (y s)) ht₁_lt
    (hy_cont.mono (Icc_subset_Icc ht₁_mem.1.1 ht₀.2)) (fun s hs ↦ hy_hasDeriv_ioo s hs)
  have hg_t₂_neg : g (y t₂) < 0 := by
    rw [ht₂_slope, hy_t₁]; exact div_neg_of_neg_of_pos (sub_neg.mpr hy_t₀) (sub_pos.mpr ht₁_lt)
  set c₀ : ℝ := -g (y t₂) / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hgy_cont : ContinuousOn (fun s ↦ g (y s)) (Ioo t₁ t₀) :=
    hg_cont.comp (hy_cont.mono fun s hs ↦ ⟨ht₁_mem.1.1.trans hs.1.le, (hs.2.trans_le ht₀.2).le⟩)
      fun s hs ↦ hy_pos s ⟨ht₁_mem.1.1.trans hs.1.le, (hs.2.trans_le ht₀.2).le⟩
  have hgy_nhds := Metric.tendsto_nhds.mp
    ((hgy_cont t₂ ht₂).continuousAt (Ioo_mem_nhds ht₂.1 ht₂.2)) c₀ hc₀_pos
  rw [Metric.eventually_nhds_iff] at hgy_nhds
  obtain ⟨δ₀, hδ₀, hball_gy⟩ := hgy_nhds
  let δ : ℝ := min (δ₀ / 2) (min ((t₂ - t₁) / 2) ((t₀ - t₂) / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀)
    (lt_min (half_pos (sub_pos.mpr ht₂.1)) (half_pos (sub_pos.mpr ht₂.2)))
  let a : ℝ := t₂ - δ
  let b : ℝ := t₂ + δ
  have hab : a < b := by dsimp [a, b]; linarith
  have hab_sub_ioo : Icc a b ⊆ Ioo t₁ t₀ := fun s hs ↦ by
    have hd1 : δ ≤ (t₂ - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : δ ≤ (t₀ - t₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by dsimp [a] at hs; linarith [hs.1, sub_pos.mpr ht₂.1],
      by dsimp [b] at hs; linarith [hs.2, sub_pos.mpr ht₂.2]⟩
  refine ⟨a, b, c₀, ht₁_mem.1.1.trans_lt (hab_sub_ioo (left_mem_Icc.mpr hab.le)).1, hab,
    (hab_sub_ioo (right_mem_Icc.mpr hab.le)).2.trans_le ht₀.2, hc₀_pos,
    fun s hs ↦ hlt_after s ⟨(hab_sub_ioo hs).1, (hab_sub_ioo hs).2.le⟩,
    fun s hs ↦ hy_hasDeriv_ioo s (hab_sub_ioo hs), fun s hs ↦ ?_⟩
  have hd : dist s t₂ < δ₀ := by
    rw [Real.dist_eq, abs_sub_lt_iff]; have hd0 : δ ≤ δ₀ / 2 := min_le_left _ _
    dsimp [a, b] at hs; constructor <;> linarith [hs.1, hs.2, hδ₀]
  have hb := abs_sub_lt_iff.mp (hball_gy hd); dsimp [c₀] at hb ⊢; linarith [hb.1]

private lemma evalp_contradiction_at_diff_point {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) {k₁ : ℝ} (hk₁ : 0 < k₁) (hd₁_gt : derivWithin f (Ioi k₁) k₁ > ρ)
    (hV_conc : ConcaveOn ℝ (Ioi 0) V) (hV_pos_deriv : ∀ x > 0, 0 < deriv V x)
    (hV_hjb : IsClassicalHJBSolution ρ u f V)
    {k T : ℝ} {y : ℝ → ℝ} (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    {a b c₀ : ℝ} (ha0 : 0 < a) (hab : a < b) (hbT : b < T) (hc₀ : 0 < c₀)
    (hy_lt : ∀ s ∈ Icc a b, y s < min k k₁ / 2)
    (hy_hd : ∀ s ∈ Icc a b, HasDerivAt y (f (y s) - uPrimeInv u (deriv V (y s))) s)
    (hy_neg : ∀ s ∈ Icc a b, f (y s) - uPrimeInv u (deriv V (y s)) ≤ -c₀) : False := by
  let g : ℝ → ℝ := fun x ↦ f x - uPrimeInv u (deriv V x)
  have hab_sub_T : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha0.le.trans hs.1, hs.2.trans hbT.le⟩
  have hy_cont : ContinuousOn y (Icc a b) := fun s hs ↦ (hy_hd s hs).continuousAt.continuousWithinAt
  have hε'_lt_k₁ : min k k₁ / 2 < k₁ := by linarith [min_le_right k k₁, hk₁]
  have hy_ab_santi : StrictAntiOn y (Icc a b) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
    obtain ⟨ξ, hξ, hξ_sl⟩ := exists_hasDerivAt_eq_slope y (fun r ↦ g (y r)) hs₁₂
      (hy_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2))
      (fun r hr ↦ hy_hd r ⟨hs₁.1.trans hr.1.le, hr.2.le.trans hs₂.2⟩)
    have hneg : (y s₂ - y s₁) / (s₂ - s₁) < 0 := by
      rw [← hξ_sl]; linarith [hy_neg ξ ⟨hs₁.1.trans hξ.1.le, hξ.2.le.trans hs₂.2⟩]
    have hnum := (div_neg_iff.mp hneg).resolve_left (fun h ↦ by linarith [sub_pos.mpr hs₁₂])
    linarith [hnum.2]
  have hy_ab_gap : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ → c₀ * (s₂ - s₁) ≤ y s₁ - y s₂ := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hξ_sl⟩ := exists_hasDerivAt_eq_slope y (fun r ↦ g (y r)) hlt
      (hy_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2))
      (fun r hr ↦ hy_hd r ⟨hs₁.1.trans hr.1.le, hr.2.le.trans hs₂.2⟩)
    have hle_neg : (y s₂ - y s₁) / (s₂ - s₁) ≤ -c₀ := by
      rw [← hξ_sl]; exact hy_neg ξ ⟨hs₁.1.trans hξ.1.le, hξ.2.le.trans hs₂.2⟩
    linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hle_neg]
  have hyba_lt_ya : y b < y a :=
    hy_ab_santi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  classical
  let φ : ℝ → ℝ := fun x ↦ if h : ∃ s ∈ Icc a b, y s = x then Classical.choose h else a
  have hφ_mem : ∀ x ∈ Icc (y b) (y a), φ x ∈ Icc a b ∧ y (φ x) = x := fun x hx ↦ by
    have hex : ∃ s ∈ Icc a b, y s = x := intermediate_value_Icc' hab.le hy_cont hx
    have heq : φ x = Classical.choose hex := by
      dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [heq]; exact Classical.choose_spec hex
  have hφ_left_inv : ∀ s ∈ Icc a b, φ (y s) = s := fun s hs ↦ by
    have hy_mem : y s ∈ Icc (y b) (y a) :=
      ⟨hy_ab_santi.antitoneOn hs (right_mem_Icc.mpr hab.le) hs.2,
       hy_ab_santi.antitoneOn (left_mem_Icc.mpr hab.le) hs hs.1⟩
    exact hy_ab_santi.injOn (hφ_mem (y s) hy_mem).1 hs (hφ_mem (y s) hy_mem).2
  have hφ_cont : ContinuousOn φ (Icc (y b) (y a)) := by
    rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
    refine ⟨ε * c₀, mul_pos hε hc₀, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨hs, hys⟩ := hφ_mem x hx; obtain ⟨hs₀, hys₀⟩ := hφ_mem x₀ hx₀
    have habs_le : |φ x - φ x₀| ≤ (1 / c₀) * |x - x₀| := by
      rcases le_total (φ x) (φ x₀) with h12 | h21
      · have hgap := hy_ab_gap (φ x) hs (φ x₀) hs₀ h12; rw [hys, hys₀] at hgap
        rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, one_div_mul_eq_div, le_div_iff₀' hc₀]
        exact hgap.trans (le_abs_self _)
      · have hgap := hy_ab_gap (φ x₀) hs₀ (φ x) hs h21; rw [hys, hys₀] at hgap
        rw [abs_of_nonneg (sub_nonneg.mpr h21), one_div_mul_eq_div, le_div_iff₀' hc₀]
        exact hgap.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    calc |φ x - φ x₀| ≤ (1 / c₀) * |x - x₀| := habs_le
      _ < (1 / c₀) * (ε * c₀) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [hc₀.ne']
  have hφ_diff : DifferentiableOn ℝ φ (Ioo (y b) (y a)) := fun x hx ↦ by
    have hx_icc : x ∈ Icc (y b) (y a) := Ioo_subset_Icc_self hx
    obtain ⟨hφx_ab, _⟩ := hφ_mem x hx_icc
    have hne0 : g (y (φ x)) ≠ 0 := by linarith [hy_neg (φ x) hφx_ab]
    have hev_inv : ∀ᶠ z in 𝓝 x, y (φ z) = z :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun z hz ↦
        (hφ_mem z (Ioo_subset_Icc_self hz)).2
    exact ((hy_hd (φ x) hφx_ab).of_local_left_inverse
      ((hφ_cont x hx_icc).continuousAt (Icc_mem_nhds hx.1 hx.2))
      hne0 hev_inv).differentiableAt.differentiableWithinAt
  have hV_diff_all : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V x := fun x hx ↦
    (hV_hjb.contDiffOn.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
  let E : Set ℝ := {x ∈ Ioo (y b) (y a) | ¬ DifferentiableAt ℝ (deriv V) x}
  have hE_null : volume E = 0 := by
    have hsub_ioi : Ioo (y b) (y a) ⊆ Ioi 0 := fun x hx ↦
      (hy_pos b (hab_sub_T (right_mem_Icc.mpr hab.le))).trans hx.1
    have hae_ioo : ∀ᵐ x ∂volume.restrict (Ioo (y b) (y a)), DifferentiableAt ℝ (deriv V) x :=
      ae_mono (Measure.restrict_mono hsub_ioi le_rfl)
        ((interior_Ioi (a := (0 : ℝ))) ▸ (hV_conc.ae_differentiableAt_deriv
          fun x hx ↦ hV_diff_all x ((interior_Ioi (a := (0 : ℝ))) ▸ hx)))
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_ioo
    have heq : E = {x | ¬(x ∈ Ioo (y b) (y a) → DifferentiableAt ℝ (deriv V) x)} := by
      ext x; simp [E, and_assoc]
    rwa [heq]
  have himg_null : volume (φ '' E) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (hφ_diff.mono (sep_subset _ _)) hE_null
  have hex_tstar : ∃ t_star ∈ Ioo a b, t_star ∉ φ '' E := by
    by_contra hall; push Not at hall
    have hvol0 : volume (Ioo a b) = 0 := measure_mono_null (fun t ht ↦ hall t ht) himg_null
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith
  obtain ⟨t_star, ht_star, ht_star_not⟩ := hex_tstar
  have ht_star_ab : t_star ∈ Icc a b := Ioo_subset_Icc_self ht_star
  have hy_tstar_ioo : y t_star ∈ Ioo (y b) (y a) :=
    ⟨hy_ab_santi ht_star_ab (right_mem_Icc.mpr hab.le) ht_star.2,
     hy_ab_santi (left_mem_Icc.mpr hab.le) ht_star_ab ht_star.1⟩
  have hd2V_tstar : DifferentiableAt ℝ (deriv V) (y t_star) := by
    by_contra hnot_d2
    exact ht_star_not ⟨y t_star, ⟨hy_tstar_ioo, hnot_d2⟩, hφ_left_inv t_star ht_star_ab⟩
  let c : ℝ → ℝ := fun t ↦ uPrimeInv u (deriv V (y t))
  have hc_pos : ∀ t ∈ Icc a b, 0 < c t := fun t ht ↦
    uPrimeInv_pos hi (hV_pos_deriv (y t) (hy_pos t (hab_sub_T ht)))
  have hhjb_id : ∀ t ∈ Icc a b,
      ρ * V (y t) = (f (y t) - c t) * deriv V (y t) + (u (c t)).toReal := fun t ht ↦ by
    have hyt_pos : 0 < y t := hy_pos t (hab_sub_T ht)
    have h1 := hV_hjb.hjb_eq hyt_pos
    rw [hjbHamiltonian_eq_of_deriv_u_eq hU (hc_pos t ht)
      (deriv_uPrimeInv hi (hV_pos_deriv (y t) hyt_pos))] at h1
    exact EReal.coe_eq_coe_iff.mp h1.symm
  have hd_tstar : HasDerivAt y (g (y t_star)) t_star := hy_hd t_star ht_star_ab
  have hg_tstar_le : g (y t_star) ≤ -c₀ := hy_neg t_star ht_star_ab
  have hdV_tstar_pos : 0 < deriv V (y t_star) :=
    hV_pos_deriv (y t_star) (hy_pos t_star (hab_sub_T ht_star_ab))
  have hρ_pos : 0 < ρ := hR
  have hgap_pos : 0 < derivWithin f (Ioi k₁) k₁ - ρ := sub_pos.mpr hd₁_gt
  let δ_lim : ℝ := ((derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) / 2) * (-g (y t_star) / 2)
  have hδ_lim_pos : 0 < δ_lim :=
    mul_pos (half_pos (mul_pos hgap_pos hdV_tstar_pos)) (half_pos (by linarith))
  have hshift_tend : Tendsto (fun h : ℝ ↦ t_star + h) (𝓝[>] (0 : ℝ)) (𝓝 t_star) := by
    have hc_add : Continuous (fun h : ℝ ↦ t_star + h) := continuous_const.add continuous_id
    simpa using (hc_add.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hy_tend : Tendsto (fun h ↦ y (t_star + h)) (𝓝[>] (0 : ℝ)) (𝓝 (y t_star)) :=
    hd_tstar.continuousAt.tendsto.comp hshift_tend
  have hIoo_b : Ioo (0 : ℝ) (b - t_star) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr ht_star.2)
  have hlhs_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ k₃ ∈ Ioo (y (t_star + h)) (y t_star), ∃ p : ℝ,
        derivWithin f (Ioi k₁) k₁ ≤ p ∧
        f (y (t_star + h)) - f (y t_star) = p * (y (t_star + h) - y t_star) ∧
        V (y (t_star + h)) - V (y t_star) = deriv V k₃ * (y (t_star + h) - y t_star) ∧
        δ_lim ≤ (ρ * deriv V k₃ - p * deriv V (y (t_star + h))) *
          ((y (t_star + h) - y t_star) / h) := by
    have hslope_y : Tendsto (fun h ↦ (y (t_star + h) - y t_star) / h) (𝓝[>] (0 : ℝ))
        (𝓝 (g (y t_star))) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd_tstar).mono_left
        (nhdsWithin_mono (s := Ioi t_star) t_star fun ⦃_⦄ (hx : t_star < _) ↦ ne_of_gt hx)
      have hcomp : Tendsto (fun h : ℝ ↦ t_star + h) (𝓝[>] (0 : ℝ)) (𝓝[>] t_star) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hshift_tend
          (eventually_nhdsWithin_of_forall fun h hh ↦ by simp [mem_Ioi] at hh ⊢; linarith)
      refine (ht.comp hcomp).congr fun h ↦ ?_; simp [slope_def_field]
    have hev_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ), (y (t_star + h) - y t_star) / h ≤ g (y t_star) / 2 :=
      hslope_y.eventually (ge_mem_nhds (by linarith : g (y t_star) < g (y t_star) / 2))
    set M_err : ℝ :=
      (derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) / (2 * (ρ + derivWithin f (Ioi k₁) k₁))
    have hball_dV := Metric.tendsto_nhds.mp hd2V_tstar.continuousAt M_err
      (div_pos (mul_pos hgap_pos hdV_tstar_pos) (by linarith))
    rw [Metric.eventually_nhds_iff] at hball_dV
    obtain ⟨η, hη, hη_ball⟩ := hball_dV
    have hev_y_close : ∀ᶠ h in 𝓝[>] (0 : ℝ), |y (t_star + h) - y t_star| < η :=
      (Metric.tendsto_nhds.mp hy_tend η hη).mono fun h hh ↦ by simpa [Real.dist_eq] using hh
    filter_upwards [hIoo_b, hev_slope, hev_y_close] with h hh hsl_h hy_cl
    have hth_ab : t_star + h ∈ Icc a b := ⟨by linarith [ht_star.1, hh.1], by linarith [hh.2]⟩
    have hyth_lt : y (t_star + h) < y t_star := hy_ab_santi ht_star_ab hth_ab (by linarith [hh.1])
    have hyth_pos : 0 < y (t_star + h) := hy_pos (t_star + h) (hab_sub_T hth_ab)
    have hyt_pos : 0 < y t_star := hy_pos t_star (hab_sub_T ht_star_ab)
    obtain ⟨k₃, hk₃, hk₃_sl⟩ := exists_hasDerivAt_eq_slope V (deriv V) hyth_lt
      (hV_hjb.contDiffOn.continuousOn.mono fun x hx ↦ hyth_pos.trans_le hx.1)
      fun x hx ↦ (hV_diff_all x (hyth_pos.trans hx.1)).hasDerivAt
    have hk₃_eq : V (y (t_star + h)) - V (y t_star) = deriv V k₃ * (y (t_star + h) - y t_star) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hyth_lt))).mp hk₃_sl.symm; linarith
    have hyth_int : y (t_star + h) ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
    have hyt_int : y t_star ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
    obtain ⟨k₄, hk₄, hp_sub⟩ := hF.2.1.exists_slope_mem_scalarSubdiff hyth_int hyt_int hyth_lt
    set p : ℝ := (f (y t_star) - f (y (t_star + h))) / (y t_star - y (t_star + h))
    have hp_eq : f (y (t_star + h)) - f (y t_star) = p * (y (t_star + h) - y t_star) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hyth_lt))).mp (rfl : p = p); linarith
    have hk₄_int : k₄ ∈ interior (Ici (0 : ℝ)) := by
      rw [interior_Ici]; exact hyth_pos.trans_le hk₄.1
    have hk₁_int : k₁ ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hk₁
    rw [hF.2.1.scalarSubdiff_eq_Icc_of_mem_interior hk₄_int] at hp_sub
    have hp_ge : derivWithin f (Ioi k₁) k₁ ≤ p :=
      (hF.2.1.antitoneOn_rightDeriv hk₄_int hk₁_int
        (hk₄.2.trans ((hy_lt t_star ht_star_ab).le.trans hε'_lt_k₁.le))).trans hp_sub.1
    have hk₃_cl : |k₃ - y t_star| < η := by
      rw [abs_sub_lt_iff] at hy_cl ⊢; constructor <;> linarith [hk₃.1, hk₃.2, hy_cl.1, hy_cl.2]
    have hd₃_err := abs_sub_lt_iff.mp (hη_ball (by simpa [Real.dist_eq] using hk₃_cl))
    have hdyh_err := abs_sub_lt_iff.mp (hη_ball (by simpa [Real.dist_eq] using hy_cl))
    have hfac_ub : ρ * deriv V k₃ - p * deriv V (y (t_star + h)) ≤
        -((derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) / 2) := by
      have hp_mul := mul_le_mul_of_nonneg_right hp_ge (hV_pos_deriv _ hyth_pos).le
      have herr_sum : (ρ + derivWithin f (Ioi k₁) k₁) * M_err =
          (derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) / 2 := by
        dsimp [M_err]; rw [← mul_div_assoc, mul_comm (ρ + _), mul_div_mul_right _ _ (by linarith)]
      have hd₁_nn : 0 ≤ derivWithin f (Ioi k₁) k₁ := by linarith [hρ_pos, hd₁_gt]
      calc ρ * deriv V k₃ - p * deriv V (y (t_star + h))
        _ ≤ ρ * (deriv V (y t_star) + M_err) -
              derivWithin f (Ioi k₁) k₁ * (deriv V (y t_star) - M_err) :=
            sub_le_sub (mul_le_mul_of_nonneg_left (by linarith [hd₃_err.1]) hρ_pos.le)
              (hp_mul.trans' (mul_le_mul_of_nonneg_left (by linarith [hdyh_err.2]) hd₁_nn))
        _ = (ρ + derivWithin f (Ioi k₁) k₁) * M_err -
              (derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) := by ring
        _ = -((derivWithin f (Ioi k₁) k₁ - ρ) * deriv V (y t_star) / 2) := by rw [herr_sum]; ring
    have hsl_neg : (y (t_star + h) - y t_star) / h ≤ -(-g (y t_star) / 2) := by linarith
    refine ⟨k₃, hk₃, p, hp_ge, hp_eq, hk₃_eq, ?_⟩; dsimp [δ_lim]
    nlinarith [half_pos (mul_pos hgap_pos hdV_tstar_pos),
      half_pos (by linarith : 0 < -g (y t_star))]
  have hrhs_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ (k₃ : ℝ) (p : ℝ),
        f (y (t_star + h)) - f (y t_star) = p * (y (t_star + h) - y t_star) →
        V (y (t_star + h)) - V (y t_star) = deriv V k₃ * (y (t_star + h) - y t_star) →
        (ρ * deriv V k₃ - p * deriv V (y (t_star + h))) * ((y (t_star + h) - y t_star) / h) <
          δ_lim := by
    have hc_cont_at : ContinuousAt c t_star :=
      (((uPrimeInv_continuousOn hi).continuousAt (Ioi_mem_nhds hdV_tstar_pos)).comp
        hd2V_tstar.continuousAt).comp hd_tstar.continuousAt
    have hc_tend : Tendsto (fun h ↦ c (t_star + h) - c t_star) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hc_cont_at.tendsto.comp hshift_tend).sub (tendsto_const_nhds (x := c t_star))
    have hcomp_deriv : HasDerivAt (fun h : ℝ ↦ deriv V (y (t_star + h)))
        (deriv (deriv V) (y t_star) * g (y t_star)) 0 := by
      have hd_shift : HasDerivAt (fun h : ℝ ↦ y (t_star + h)) (g (y t_star)) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ y (h + t_star)) (g (y t_star)) 0 :=
          (hd_tstar.comp_of_eq (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_const (0 : ℝ) t_star))
            (zero_add t_star).symm).congr_deriv (by ring)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by ring_nf)
      exact hd2V_tstar.hasDerivAt.comp_of_eq (0 : ℝ) hd_shift (by simp)
    have hdV_slope : Tendsto (fun h ↦ (deriv V (y t_star) - deriv V (y (t_star + h))) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(deriv (deriv V) (y t_star) * g (y t_star)))) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hcomp_deriv).mono_left
        (nhdsWithin_mono (s := Ioi (0 : ℝ)) (0 : ℝ) fun ⦃_⦄ (hx : (0 : ℝ) < _) ↦ ne_of_gt hx)
      refine ht.neg.congr fun h ↦ ?_; simp only [slope_def_field, sub_zero]; ring_nf
    have hprod_tend : Tendsto (fun h ↦
        ((deriv V (y t_star) - deriv V (y (t_star + h))) / h) * (c (t_star + h) - c t_star))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hdV_slope.mul hc_tend
    filter_upwards [hIoo_b, hprod_tend.eventually (gt_mem_nhds hδ_lim_pos)] with
      h hh hprod_lt k₃ p hp_eq hk₃_eq
    have hth_ab : t_star + h ∈ Icc a b := ⟨by linarith [ht_star.1, hh.1], by linarith [hh.2]⟩
    have hyth_lt : y (t_star + h) < y t_star := hy_ab_santi ht_star_ab hth_ab (by linarith [hh.1])
    have hyth_pos : 0 < y (t_star + h) := hy_pos (t_star + h) (hab_sub_T hth_ab)
    have hyt_pos : 0 < y t_star := hy_pos t_star (hab_sub_T ht_star_ab)
    have hdV_anti : deriv V (y t_star) ≤ deriv V (y (t_star + h)) :=
      hV_conc.antitoneOn_deriv hV_diff_all hyth_pos hyt_pos hyth_lt.le
    have hc_le : c (t_star + h) ≤ c t_star := (uPrimeInv_strictAntiOn hi).antitoneOn
      (hV_pos_deriv _ hyt_pos) (hV_pos_deriv _ hyth_pos) hdV_anti
    have hu_rem_le : (u (c (t_star + h))).toReal - (u (c t_star)).toReal -
        deriv V (y (t_star + h)) * (c (t_star + h) - c t_star) ≤
        (deriv V (y t_star) - deriv V (y (t_star + h))) * (c (t_star + h) - c t_star) := by
      rcases eq_or_lt_of_le hc_le with heq | hlt_c
      · simp [heq]
      have hcth_pos : 0 < c (t_star + h) := hc_pos (t_star + h) hth_ab
      obtain ⟨cm, hcm, hcm_sl⟩ := exists_hasDerivAt_eq_slope (fun x ↦ (u x).toReal)
        (fun x ↦ deriv (fun z ↦ (u z).toReal) x) hlt_c
        (hU.contDiffOn_toReal.continuousOn.mono fun x hx ↦ hcth_pos.trans_le hx.1)
        (fun x hx ↦ ((hU.contDiffOn_toReal.differentiableOn one_ne_zero x
          (hcth_pos.trans hx.1)).differentiableAt (Ioi_mem_nhds (hcth_pos.trans hx.1))).hasDerivAt)
      have hcm_eq : (u (c (t_star + h))).toReal - (u (c t_star)).toReal =
          deriv (fun z ↦ (u z).toReal) cm * (c (t_star + h) - c t_star) := by
        have h1 := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hlt_c))).mp hcm_sl.symm; linarith
      have hcm_ge : deriv V (y t_star) ≤ deriv (fun z ↦ (u z).toReal) cm := by
        have h1 := (hi.1 (hcth_pos.trans hcm.1) (hc_pos t_star ht_star_ab) hcm.2).le
        dsimp only at h1; rwa [deriv_uPrimeInv hi (hV_pos_deriv _ hyt_pos)] at h1
      rw [hcm_eq]; nlinarith [sub_nonpos.mpr hc_le]
    have h_alg : (ρ * deriv V k₃ - p * deriv V (y (t_star + h))) * (y (t_star + h) - y t_star) =
        g (y t_star) * (deriv V (y (t_star + h)) - deriv V (y t_star)) +
          ((u (c (t_star + h))).toReal - (u (c t_star)).toReal -
            deriv V (y (t_star + h)) * (c (t_star + h) - c t_star)) := by
      have hh1 := hhjb_id (t_star + h) hth_ab; have hh2 := hhjb_id t_star ht_star_ab
      dsimp [g, c] at hh1 hh2 ⊢
      linear_combination -ρ * hk₃_eq + hh1 - hh2 + deriv V (y (t_star + h)) * hp_eq
    have h_div : (ρ * deriv V k₃ - p * deriv V (y (t_star + h))) *
        ((y (t_star + h) - y t_star) / h) =
        g (y t_star) * ((deriv V (y (t_star + h)) - deriv V (y t_star)) / h) +
          ((u (c (t_star + h))).toReal - (u (c t_star)).toReal -
            deriv V (y (t_star + h)) * (c (t_star + h) - c t_star)) / h := by
      rw [← mul_div_assoc, h_alg, add_div, mul_div_assoc]
    have hterm1_nonpos : g (y t_star) * ((deriv V (y (t_star + h)) - deriv V (y t_star)) / h) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (sub_nonneg.mpr hdV_anti) hh.1.le)
    have hterm2_le : ((u (c (t_star + h))).toReal - (u (c t_star)).toReal -
        deriv V (y (t_star + h)) * (c (t_star + h) - c t_star)) / h ≤
        ((deriv V (y t_star) - deriv V (y (t_star + h))) / h) * (c (t_star + h) - c t_star) := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hu_rem_le hh.1.le
    linarith
  obtain ⟨h, ⟨k₃, _, p, _, hp_eq, hk₃_eq, hge_δ⟩, hlt_δ⟩ := (hlhs_ev.and hrhs_ev).exists
  exact not_lt_of_ge hge_δ (hlt_δ k₃ p hp_eq hk₃_eq)

/-- Uniform positive lower bound $\min(k, k_1)/2 \le y(t)$ for finite-horizon solutions to
the feedback ODE. -/
theorem feedback_finite_horizon_lower_bound {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) {k₁ : ℝ} (hk₁ : 0 < k₁) (hd₁_gt : derivWithin f (Ioi k₁) k₁ > ρ)
    (hV_conc : ConcaveOn ℝ (Ioi 0) V) (hV_pos_deriv : ∀ x > 0, 0 < deriv V x)
    (hV_hjb : IsClassicalHJBSolution ρ u f V)
    {k : ℝ} (hk : 0 < k) {T : ℝ} {y : ℝ → ℝ}
    (hy0 : y 0 = k) (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hy_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y (f (y t) - uPrimeInv u (deriv V (y t))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, min k k₁ / 2 ≤ y t := by
  by_contra hnot; push Not at hnot
  obtain ⟨a, b, c₀, ha0, hab, hbT, hc₀, hy_lt, hy_hd, hy_neg⟩ :=
    exists_shrinking_interval_of_lt_eps hF hi hV_pos_deriv hV_hjb hk hy0 hy_pos hy_deriv hnot
  exact evalp_contradiction_at_diff_point hR hU hF hi hk₁ hd₁_gt hV_conc hV_pos_deriv hV_hjb
    hy_pos ha0 hab hbT hc₀ hy_lt hy_hd hy_neg

/-- **Asymptotic Decay Along Bounded Positive Trajectories.**
If $0 < \varepsilon' \le k^*(t) \le \hat{k}(t, k)$ for all $t \ge 0$ and $V$ is concave and
nondecreasing on $(0, \infty)$, then $\lim_{T \to \infty} e^{-\rho T} V(k^*(T)) = 0$. -/
theorem tendsto_exp_mul_of_bounds {ρ : ℝ} {f V : ℝ → ℝ}
    (hR : AssumptionR ρ) (hF : AssumptionF f) (hii : Theorem2ConditionII ρ f)
    (hV_conc : ConcaveOn ℝ (Ioi 0) V) (hV_mono : MonotoneOn V (Ioi 0))
    {k ε' : ℝ} (hk : 0 < k) (hε' : 0 < ε') {kstar : ℝ → ℝ}
    (hbnd : ∀ t ≥ 0, ε' ≤ kstar t ∧ kstar t ≤ pureAccumPath f k t) :
    Tendsto (fun T ↦ Real.exp (-ρ * T) * V (kstar T)) atTop (𝓝 0) := by
  have ⟨k₁, hk₁, _, _, p₂, hp₂_sub, hd₁_gt, _, hp₂⟩ := hii
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR))).mul_const (V ε'))
    (tendsto_exp_mul_pureAccumPath_zero hR hF hii hV_conc hV_mono hk) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simpa [neg_mul] using mul_le_mul_of_nonneg_left
      (hV_mono hε' (hε'.trans_le (hbnd T hT).1) (hbnd T hT).1) (Real.exp_nonneg (-ρ * T))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact mul_le_mul_of_nonneg_left
      (hV_mono (hε'.trans_le (hbnd T hT).1)
        (pureAccumPath_pos hF hk₁ hp₂_sub (hR.trans hd₁_gt) hp₂ hk hT) (hbnd T hT).2)
      (Real.exp_nonneg (-ρ * T))

end FeedbackODEAndTheorems2And3

end Papers.arxiv_2203_10595
