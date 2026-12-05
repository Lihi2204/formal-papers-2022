module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2207_09410.AppendixPhiIntegrals
public import Papers.arxiv_2207_09410.PrimorialSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix B: Estimating $\phi(\delta)$ and $\Phi(\delta)$ via the Prime Number Theorem

Formalization of the series-to-integral and PNT comparison chains in Appendix B (`\label{sec:phi}`,
lines 602–630) and the associated Prime Number Theorem remarks (Section 1.2 line 204; Section 3
footnote line 312) of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Proof of a Theorem of
Hardy and Ramanujan* (`main.tex`), proved unconditionally under
standard Lean axioms via `Papers.arxiv_2207_09410.AppendixPhiIntegrals`.

## Main declarations

* `approxPrimorialSeries` ($\sum_{k \ge 2} e^{-\delta k \log k}$) and
  `approxPrimorialLogSeries` ($\sum_{k \ge 2} (k \log k) e^{-\delta k \log k}$), with
  unfolding formulas and summability for $\delta > 0$.
* `approxPrimorialSeries_isEquivalent_integral`, `approxPrimorialSeries_isEquivalent`:
  $$\sum_{k \ge 2} e^{-\delta k \log k} \sim \int_1^{\infty} e^{-\delta x \log x}\,dx
    \sim \frac{\delta^{-1}}{\log(1/\delta)} \qquad (\delta \to 0^+).$$
* `approxPrimorialLogSeries_isEquivalent_integral`, `approxPrimorialLogSeries_isEquivalent`:
  $$\sum_{k \ge 2} (k \log k) e^{-\delta k \log k} \sim
    \int_1^{\infty} (x \log x) e^{-\delta x \log x}\,dx \sim \frac{\delta^{-2}}{\log(1/\delta)}
    \qquad (\delta \to 0^+).$$
* `primorialSeries_isEquivalent_of_log_isEquivalent`,
  `primorialSeries_isEquivalent_approx_of_log_isEquivalent`, `primorialSeries_isEquivalent`,
  `primorialSeries_isEquivalent_rpow`, `primorialSeries_isEquivalent_approx`,
  `primorialSeries_isEquivalent_integral`:
  the Appendix B asymptotic $\phi(\delta) \sim \delta^{-1}/\log(1/\delta)$ both conditionally on
  $\log \ell_k \sim k \log k$ and unconditionally from the Prime Number Theorem.
* `primorialLogSeries_isEquivalent_of_log_isEquivalent`,
  `primorialLogSeries_isEquivalent_via_pnt`:
  the Appendix B parallel proof of Lemma 1.1 (`\label{lem:technical}`,
  $\Phi(\delta) \sim \delta^{-2}/\log(1/\delta)$).

## Source correspondence

* Appendix B `\label{sec:phi}` (lines 602–630): all declarations above.
* Section 1.2 (line 204) & Section 3 footnote (line 312): `primorialSeries_isEquivalent` and
  `primorialLogSeries_isEquivalent_via_pnt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09410

open Real Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### 1. Approximation series and elementary limit helpers -/

/-- The approximating series $\sum_{k=2}^{\infty} e^{-\delta k \log k}$ used to estimate
$\phi(\delta)$ as $\delta \to 0^+$. -/
noncomputable def approxPrimorialSeries (δ : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))

/-- Unfolding formula for `approxPrimorialSeries`. -/
theorem approxPrimorialSeries_def (δ : ℝ) :
    approxPrimorialSeries δ =
      ∑' k : ℕ, Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by
  rfl

/-- The approximating series $\sum_{k=2}^{\infty} (k \log k) e^{-\delta k \log k}$ used to
estimate $\Phi(\delta)$ as $\delta \to 0^+$. -/
noncomputable def approxPrimorialLogSeries (δ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) *
    Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))

/-- Unfolding formula for `approxPrimorialLogSeries`. -/
theorem approxPrimorialLogSeries_def (δ : ℝ) :
    approxPrimorialLogSeries δ =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) *
        Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by
  rfl

private lemma tendsto_inv_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.congr fun δ ↦ (one_div δ).symm)

private lemma tendsto_mul_log_one_div_nhdsGT :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlog : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.log (1 / δ) * δ = -(Real.log δ * δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    rw [one_div, Real.log_inv]; ring
  rw [Filter.tendsto_congr' hlog]
  simpa using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg

private lemma tendsto_inv_div_log_atTop :
    Filter.Tendsto (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
    tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
    tendsto_mul_log_one_div_nhdsGT.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / max b 1))]
    with δ ⟨hδ_pos, _⟩ hlog hmul
  have hb1 : 0 < max b 1 := by positivity
  have h1 : δ * Real.log (1 / δ) < 1 / max b 1 := by simpa [mul_comm] using hmul
  have h2 : max b 1 ≤ 1 / (δ * Real.log (1 / δ)) := by
    rw [le_div_iff₀ (mul_pos hδ_pos hlog)]
    have := (lt_div_iff₀ hb1).mp h1
    linarith
  have h3 : 1 / (δ * Real.log (1 / δ)) = δ⁻¹ / Real.log (1 / δ) := by
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hLne : Real.log (1 / δ) ≠ 0 := hlog.ne'
    field_simp
  exact (le_max_left b 1).trans (h2.trans_eq h3)

private lemma tendsto_rpow_neg_two_div_log_atTop :
    Filter.Tendsto (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
    tendsto_inv_div_log_atTop.eventually_ge_atTop (max b 1)]
    with δ ⟨hδ_pos, hδ_half⟩ hle
  have hδ1 : δ ≤ 1 := by linarith
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos (by linarith))
  have hinv_le : δ⁻¹ ≤ δ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ_pos.le,
      Real.rpow_natCast, inv_le_inv₀ hδ_pos (sq_pos_of_pos hδ_pos)]
    nlinarith
  exact (le_max_left b 1).trans (hle.trans (div_le_div_of_nonneg_right hinv_le hlog_pos.le))

private lemma mul_exp_neg_le_one {t : ℝ} (_ht : 0 ≤ t) : t * Real.exp (-t) ≤ 1 := by
  have h := Real.add_one_le_exp t
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
  linarith

/-! ### 2. Summability and sum-to-integral comparisons (`\label{sec:phi}` lines 613–615) -/

/-- Summability of `approxPrimorialSeries δ` for every $\delta > 0$. -/
theorem summable_approxPrimorialSeries {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let r : ℝ := Real.exp (-δ * Real.log 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + 2)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
  have hlog_ge : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_le_log zero_lt_two hk2
  have hexp_eq : r ^ (k + 2) = Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log 2) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp_eq, Real.exp_le_exp]
  rw [show -δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) =
      -(δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) by ring,
    show -δ * ((k + 2 : ℕ) : ℝ) * Real.log 2 =
      -(δ * ((k + 2 : ℕ) : ℝ) * Real.log 2) by ring,
    neg_le_neg_iff, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)) hδ.le

/-- Summability of `approxPrimorialLogSeries δ` for every $\delta > 0$. -/
theorem summable_approxPrimorialLogSeries {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) *
      Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_approxPrimorialSeries (half_pos hδ)).mul_left (2 / δ))
  · have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hlog : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    positivity
  · set u : ℝ := ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hlog : 0 < Real.log ((k + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hu_nn : 0 ≤ u := by positivity
    have hhalf := mul_exp_neg_le_one (by positivity : 0 ≤ (δ / 2) * u)
    have hsplit : Real.exp (-δ * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) =
        Real.exp (-((δ / 2) * u)) * Real.exp (-(δ / 2) * ((k + 2 : ℕ) : ℝ) *
          Real.log ((k + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    rw [hsplit]
    calc
      u * (Real.exp (-((δ / 2) * u)) *
          Real.exp (-(δ / 2) * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)))
          = (2 / δ) * (((δ / 2) * u * Real.exp (-((δ / 2) * u))) *
              Real.exp (-(δ / 2) * ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))) := by
            have hδne : δ ≠ 0 := hδ.ne'; field_simp
      _ ≤ (2 / δ) * (1 * Real.exp (-(δ / 2) * ((k + 2 : ℕ) : ℝ) *
            Real.log ((k + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le) (by positivity)
      _ = (2 / δ) * Real.exp (-(δ / 2) * ((k + 2 : ℕ) : ℝ) *
            Real.log ((k + 2 : ℕ) : ℝ)) := by rw [one_mul]

private lemma monotoneOn_mul_log_Ici_one :
    MonotoneOn (fun x : ℝ ↦ x * Real.log x) (Set.Ici 1) := by
  have hlog_c : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
    Real.continuousOn_log.mono fun x (hx : 1 ≤ x) ↦ ne_of_gt (by linarith)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (continuousOn_id.mul hlog_c) ?_ fun x hx ↦ ?_
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [hx.out]
    exact ((hasDerivWithinAt_id x _).mul
      (Real.hasDerivAt_log hx0.ne').hasDerivWithinAt).differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [hx.out]
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
      refine h.congr_deriv ?_
      dsimp only [id_eq]
      rw [one_mul, mul_inv_cancel₀ hx0.ne']
    rw [hd.deriv]
    linarith [Real.log_nonneg (by linarith [hx.out] : 1 ≤ x)]

private lemma approxPrimorialSeries_bounds_integral {δ : ℝ} (hδ : 0 < δ) :
    approxPrimorialSeries δ ≤ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x) ∧
      (∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x)) ≤
        1 + approxPrimorialSeries δ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-δ * x * Real.log x)
  have hg_anti : AntitoneOn g (Set.Ici 1) := by
    intro x hx y hy hxy
    dsimp [g]
    rw [Real.exp_le_exp]
    have hu := monotoneOn_mul_log_Ici_one hx hy hxy
    nlinarith
  have hsum_le_int : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, g ((k + 2 : ℕ) : ℝ)) ≤
        ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), g x := by
    intro N
    have hg_Icc : AntitoneOn g (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      hg_anti.mono fun _ hx ↦ by simpa using hx.1
    have h1 := hg_Icc.sum_le_integral_Ico (Nat.le_add_left 1 N)
    refine (le_of_eq ?_).trans h1
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  have hint_le_sum : ∀ N : ℕ,
      (∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), g x) ≤
        1 + ∑ k ∈ Finset.range N, g ((k + 2 : ℕ) : ℝ) := by
    intro N
    have hg_Icc : AntitoneOn g (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      hg_anti.mono fun _ hx ↦ by simpa using hx.1
    have h1 := hg_Icc.integral_le_sum_Ico (Nat.le_add_left 1 N)
    cases N with
    | zero =>
      simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, Finset.range_zero] at h1 ⊢
      linarith
    | succ M =>
      refine h1.trans ?_
      rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ M + 1 + 1)]
      have hI12 : Finset.Ico 1 2 = {1} := by decide
      have hg1 : g ((1 : ℕ) : ℝ) = 1 := by simp [g]
      have hsum_eq : (∑ i ∈ Finset.Ico 2 (M + 1 + 1), g (i : ℝ)) =
          ∑ k ∈ Finset.range M, g ((k + 2 : ℕ) : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range, show M + 1 + 1 - 2 = M by omega]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; push_cast; ring
      rw [hI12, Finset.sum_singleton, hg1, hsum_eq, Finset.sum_range_succ]
      have hg_nn : 0 ≤ g ((M + 2 : ℕ) : ℝ) := (Real.exp_pos _).le
      linarith
  have hint_full : MeasureTheory.IntegrableOn g (Set.Ioi (1 : ℝ)) :=
    integrableOn_exp_neg_mul_log hδ
  have htend_int : Filter.Tendsto (fun N : ℕ ↦ ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), g x)
      Filter.atTop (nhds (∫ x in Set.Ioi (1 : ℝ), g x)) := by
    simpa only [Nat.cast_one, Function.comp_def] using
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
        hint_full (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_sum : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g ((k + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (approxPrimorialSeries δ)) :=
    (summable_approxPrimorialSeries hδ).hasSum.tendsto_sum_nat
  refine ⟨le_of_tendsto_of_tendsto' htend_sum htend_int hsum_le_int,
    le_of_tendsto_of_tendsto' htend_int (htend_sum.const_add 1) hint_le_sum⟩

/-- Series-to-integral asymptotic comparison for $\phi(\delta)$:
$$\sum_{k \ge 2} e^{-\delta k \log k} \sim \int_1^{\infty} e^{-\delta x \log x}\,dx
  \qquad (\delta \to 0^+).$$ -/
theorem approxPrimorialSeries_isEquivalent_integral :
    approxPrimorialSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x)) := by
  have hdiff_isBigO :
      (fun δ : ℝ ↦ approxPrimorialSeries δ -
          ∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    obtain ⟨h1, h2⟩ := approxPrimorialSeries_bounds_integral hδ
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hone_isLittleO :
      (fun _ : ℝ ↦ (1 : ℝ)) =o[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_div_log_atTop.eventually_ge_atTop (1 / c)] with δ ⟨_, _⟩ hle
    have hc_pos : 0 < δ⁻¹ / Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hle
    rw [norm_one, Real.norm_eq_abs, abs_of_pos hc_pos]
    calc
      (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
      _ ≤ c * (δ⁻¹ / Real.log (1 / δ)) := mul_le_mul_of_nonneg_left hle hc.le
  exact (hdiff_isBigO.trans_isLittleO hone_isLittleO).trans_isEquivalent
    integral_exp_neg_mul_log_isEquivalent.symm

/-- Asymptotic formula for `approxPrimorialSeries` as $\delta \to 0^+$:
$$\sum_{k \ge 2} e^{-\delta k \log k} \sim \frac{\delta^{-1}}{\log(1/\delta)}
  \qquad (\delta \to 0^+).$$ -/
theorem approxPrimorialSeries_isEquivalent :
    approxPrimorialSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) :=
  approxPrimorialSeries_isEquivalent_integral.trans integral_exp_neg_mul_log_isEquivalent

private lemma abs_approxPrimorialLogSeries_sub_integral_le {δ : ℝ} (hδ : 0 < δ) :
    |approxPrimorialLogSeries δ -
        ∫ x in Set.Ioi (1 : ℝ), x * Real.log x * Real.exp (-δ * x * Real.log x)| ≤ 2 / δ := by
  let h : ℝ → ℝ := fun x ↦ x * Real.log x * Real.exp (-δ * x * Real.log x)
  let u : ℝ → ℝ := fun x ↦ x * Real.log x
  let ψ : ℝ → ℝ := fun t ↦ t * Real.exp (-δ * t)
  have hlog_c1 : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
    Real.continuousOn_log.mono fun x (hx : 1 ≤ x) ↦ ne_of_gt (by linarith)
  have hu_cont : ContinuousOn u (Set.Ici 1) := continuousOn_id.mul hlog_c1
  have hu_tend : Filter.Tendsto u Filter.atTop Filter.atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have h1_mem : 1 / δ ∈ Set.Ici (u 1) := by
    dsimp [u]; simp only [Real.log_one, mul_zero, Set.mem_Ici]; positivity
  obtain ⟨xStar, hxStar_ge, hxStar_eq⟩ := intermediate_value_Ici hu_cont hu_tend h1_mem
  have hxStar_1 : 1 ≤ xStar := hxStar_ge
  let mStar : ℕ := ⌊xStar⌋₊
  have hmStar_pos : 1 ≤ mStar := Nat.floor_pos.mpr hxStar_1
  have hmStar_le : (mStar : ℝ) ≤ xStar := Nat.floor_le (by linarith)
  have hxStar_lt : xStar < ((mStar + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one xStar
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (1 / δ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / δ)) (by fun_prop) (by fun_prop)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt ψ ((1 - δ * t) * Real.exp (-δ * t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s)) (-δ * Real.exp (-δ * t)) t := by
        refine (((hasDerivAt_id t).const_mul (-δ)).exp).congr_deriv ?_
        dsimp only [id_eq]; ring
      refine (ha.mul hb).congr_deriv ?_; ring
    rw [hd.deriv]
    have h1 : δ * t ≤ 1 := by
      nlinarith [ht.2, show (1 / δ) * δ = 1 from one_div_mul_cancel hδ.ne']
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hψ_anti : AntitoneOn ψ (Set.Ici (1 / δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (1 / δ)) (by fun_prop) (by fun_prop)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt ψ ((1 - δ * t) * Real.exp (-δ * t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s)) (-δ * Real.exp (-δ * t)) t := by
        refine (((hasDerivAt_id t).const_mul (-δ)).exp).congr_deriv ?_
        dsimp only [id_eq]; ring
      refine (ha.mul hb).congr_deriv ?_; ring
    rw [hd.deriv]
    have h1 : 1 ≤ δ * t := by
      nlinarith [ht.out, show (1 / δ) * δ = 1 from one_div_mul_cancel hδ.ne']
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hh_eq : ∀ x : ℝ, h x = ψ (u x) := fun x ↦
    congrArg (fun t ↦ x * Real.log x * Real.exp t) (by ring)
  have hh_mono : MonotoneOn h (Set.Icc 1 (mStar : ℝ)) := by
    intro x hx y hy hxy
    rw [hh_eq, hh_eq]
    refine hψ_mono ⟨?_, ?_⟩ ⟨?_, ?_⟩ (monotoneOn_mul_log_Ici_one hx.1 hy.1 hxy)
    · have : 0 ≤ Real.log x := Real.log_nonneg hx.1
      have : 0 ≤ x := by linarith [hx.1]
      dsimp [u]; positivity
    · exact (monotoneOn_mul_log_Ici_one hx.1 hxStar_1 (hx.2.trans hmStar_le)).trans hxStar_eq.le
    · have : 0 ≤ Real.log y := Real.log_nonneg hy.1
      have : 0 ≤ y := by linarith [hy.1]
      dsimp [u]; positivity
    · exact (monotoneOn_mul_log_Ici_one hy.1 hxStar_1 (hy.2.trans hmStar_le)).trans hxStar_eq.le
  have hh_anti : AntitoneOn h (Set.Ici ((mStar + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    rw [hh_eq, hh_eq]
    have hx_ge : xStar ≤ x := hxStar_lt.le.trans hx
    have hy_ge : xStar ≤ y := hxStar_lt.le.trans hy
    refine hψ_anti ?_ ?_ (monotoneOn_mul_log_Ici_one (hxStar_1.trans hx_ge)
      (hxStar_1.trans hy_ge) hxy)
    · exact hxStar_eq.symm.le.trans
        (monotoneOn_mul_log_Ici_one hxStar_1 (hxStar_1.trans hx_ge) hx_ge)
    · exact hxStar_eq.symm.le.trans
        (monotoneOn_mul_log_Ici_one hxStar_1 (hxStar_1.trans hy_ge) hy_ge)
  have hh_bds : ∀ x : ℝ, 1 ≤ x → 0 ≤ h x ∧ h x ≤ 1 / δ := by
    intro x hx
    have hx_pos : 0 ≤ x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hu_nn : 0 ≤ x * Real.log x := mul_nonneg hx_pos hlog_nn
    refine ⟨by dsimp [h]; positivity, ?_⟩
    have hz := mul_exp_neg_le_one (by positivity : 0 ≤ δ * (x * Real.log x))
    have hmul := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 / δ)
    dsimp [h]
    have hrew : δ * (x * Real.log x) * Real.exp (-(δ * (x * Real.log x))) =
        δ * (x * Real.log x * Real.exp (-δ * x * Real.log x)) := by
      rw [mul_assoc δ]
      exact congrArg (fun t ↦ δ * (x * Real.log x * Real.exp t)) (by ring)
    rw [hrew] at hmul
    rw [mul_one, ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul] at hmul
    exact hmul
  have hh_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable h volume a b := by
    intro a b ha hab
    have hlog_c : ContinuousOn Real.log (Set.Icc a b) :=
      Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1, ha])
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact (continuousOn_id.mul hlog_c).mul
      (((continuousOn_const.mul continuousOn_id).mul hlog_c).rexp)
  have hh1 : h 1 = 0 := by simp [h]
  have hint_full : MeasureTheory.IntegrableOn h (Set.Ioi (1 : ℝ)) :=
    integrableOn_mul_log_exp_neg_mul_log hδ
  have hcomp_bound : ∀ N : ℕ, mStar + 1 ≤ N →
      (∑ k ∈ Finset.range (N - 1), h ((k + 2 : ℕ) : ℝ)) - 2 / δ ≤
        (∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x) ∧
      (∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x) ≤
        (∑ k ∈ Finset.range (N - 1), h ((k + 2 : ℕ) : ℝ)) + 1 / δ := by
    intro N hN
    have hm_le_N1 : (mStar : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : mStar ≤ N + 1)
    have hm1_le_N1 : ((mStar + 1 : ℕ) : ℝ) ≤ (N + 1 : ℕ) := by
      exact_mod_cast (by omega : mStar + 1 ≤ N + 1)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hh_int ((1 : ℕ) : ℝ) (mStar : ℝ) (by exact_mod_cast le_rfl) (by exact_mod_cast hmStar_pos))
      (hh_int (mStar : ℝ) ((N + 1 : ℕ) : ℝ) (by exact_mod_cast hmStar_pos) hm_le_N1)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hh_int (mStar : ℝ) ((mStar + 1 : ℕ) : ℝ) (by exact_mod_cast hmStar_pos)
        (by exact_mod_cast Nat.le_succ mStar))
      (hh_int ((mStar + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)
        (by exact_mod_cast (by omega : 1 ≤ mStar + 1)) hm1_le_N1)
    have hh_mono_Icc : MonotoneOn h (Set.Icc ((1 : ℕ) : ℝ) (mStar : ℝ)) :=
      hh_mono.mono fun _ hx ↦ ⟨by simpa using hx.1, hx.2⟩
    have hh_anti_Icc : AntitoneOn h (Set.Icc ((mStar + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      hh_anti.mono fun _ hx ↦ hx.1
    have hpiece1_lo :
        (∑ i ∈ Finset.Ico 1 mStar, h i) ≤ ∫ x in ((1 : ℕ) : ℝ)..(mStar : ℝ), h x :=
      hh_mono_Icc.sum_le_integral_Ico hmStar_pos
    have hpiece1_hi :
        (∫ x in ((1 : ℕ) : ℝ)..(mStar : ℝ), h x) ≤ ∑ i ∈ Finset.Ico 1 mStar, h (i + 1) := by
      simpa using hh_mono_Icc.integral_le_sum_Ico hmStar_pos
    have hpiece2_lo : 0 ≤ ∫ x in (mStar : ℝ)..((mStar + 1 : ℕ) : ℝ), h x := by
      refine intervalIntegral.integral_nonneg (by exact_mod_cast Nat.le_succ mStar) fun x hx ↦ ?_
      exact (hh_bds x (le_trans (by exact_mod_cast hmStar_pos) hx.1)).1
    have hpiece2_hi : (∫ x in (mStar : ℝ)..((mStar + 1 : ℕ) : ℝ), h x) ≤ 1 / δ := by
      have hconst := intervalIntegral.integral_mono_on
        (by exact_mod_cast Nat.le_succ mStar : (mStar : ℝ) ≤ ((mStar + 1 : ℕ) : ℝ))
        (hh_int mStar ((mStar + 1 : ℕ) : ℝ) (by exact_mod_cast hmStar_pos)
          (by exact_mod_cast Nat.le_succ mStar))
        intervalIntegrable_const
        fun x hx ↦ (hh_bds x (le_trans (by exact_mod_cast hmStar_pos) hx.1)).2
      simpa [Nat.cast_add, Nat.cast_one, sub_add_cancel_left] using hconst
    have hpiece3_lo : (∑ i ∈ Finset.Ico (mStar + 1) (N + 1), h (i + 1)) ≤
        ∫ x in ((mStar + 1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x := by
      simpa using hh_anti_Icc.sum_le_integral_Ico (by omega : mStar + 1 ≤ N + 1)
    have hpiece3_hi : (∫ x in ((mStar + 1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x) ≤
        ∑ i ∈ Finset.Ico (mStar + 1) (N + 1), h i :=
      hh_anti_Icc.integral_le_sum_Ico (by omega : mStar + 1 ≤ N + 1)
    have hsum_full : (∑ k ∈ Finset.range (N - 1), h ((k + 2 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico 2 (N + 1), h k := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub : N + 1 - 2 = N - 1 := by omega
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    have hsum_all : (∑ k ∈ Finset.Ico 2 (N + 1), h k) + h (N + 1) =
        ∑ k ∈ Finset.Ico 2 (N + 2), h k := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Finset.sum_Ico_succ_top (by omega : 2 ≤ N + 1) (fun k : ℕ ↦ h (k : ℝ))).symm
    have hsum_p1_lo : (∑ i ∈ Finset.Ico 1 mStar, h i) = ∑ k ∈ Finset.Ico 2 mStar, h k := by
      by_cases hm : mStar = 1
      · simp [hm]
      · have hm2 : 2 ≤ mStar := by omega
        rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hm2]
        have hI12 : Finset.Ico 1 2 = {1} := by decide
        simp [hI12, hh1]
    have hsum_p1_hi : (∑ i ∈ Finset.Ico 1 mStar, h (i + 1)) =
        ∑ k ∈ Finset.Ico 2 (mStar + 1), h k := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have hs : mStar + 1 - 2 = mStar - 1 := by omega
      rw [hs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    have hsum_p3_lo : (∑ i ∈ Finset.Ico (mStar + 1) (N + 1), h (i + 1)) =
        ∑ k ∈ Finset.Ico (mStar + 2) (N + 2), h k := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have hs : N + 2 - (mStar + 2) = N + 1 - (mStar + 1) := by omega
      rw [hs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; push_cast; ring
    have hm_bound : h mStar ≤ 1 / δ := (hh_bds mStar (by exact_mod_cast hmStar_pos)).2
    have hm1_bound : h (mStar + 1) ≤ 1 / δ :=
      (hh_bds (mStar + 1) (by exact_mod_cast (by omega : 1 ≤ mStar + 1))).2
    have hN1_nn : 0 ≤ h (N + 1) := (hh_bds (N + 1) (by exact_mod_cast (by omega : 1 ≤ N + 1))).1
    have hsplit_full_sum : (∑ k ∈ Finset.Ico 2 (N + 2), h k) =
        (∑ k ∈ Finset.Ico 2 mStar, h k) + h mStar + h (mStar + 1) +
          ∑ k ∈ Finset.Ico (mStar + 2) (N + 2), h k := by
      by_cases hm : mStar = 1
      · rw [hm]
        have h21 : Finset.Ico 2 1 = ∅ := by decide
        have h23 : Finset.Ico 2 3 = {2} := by decide
        rw [h21, Finset.sum_empty, zero_add]
        simp only [Nat.cast_one, hh1, zero_add]
        rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ 3) (by omega : 3 ≤ N + 2),
          h23, Finset.sum_singleton]
        norm_num
      · have hm2 : 2 ≤ mStar := by omega
        rw [← Finset.sum_Ico_consecutive _ hm2 (by omega : mStar ≤ N + 2),
          ← Finset.sum_Ico_consecutive _ (by omega : mStar ≤ mStar + 2)
            (by omega : mStar + 2 ≤ N + 2)]
        have hI : Finset.Ico mStar (mStar + 2) = {mStar, mStar + 1} := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_pair (by omega)]
        push_cast; ring
    have hsplit_hi_sum : (∑ k ∈ Finset.Ico 2 (N + 1), h k) =
        (∑ k ∈ Finset.Ico 2 (mStar + 1), h k) + ∑ k ∈ Finset.Ico (mStar + 1) (N + 1), h k :=
      (Finset.sum_Ico_consecutive _ (by omega : 2 ≤ mStar + 1)
        (by omega : mStar + 1 ≤ N + 1)).symm
    have hsum_tail_le : ∑ k ∈ Finset.Ico 2 (N + 1), h k ≤ ∑ k ∈ Finset.Ico 2 (N + 2), h k := by
      linarith [hsum_all, hN1_nn]
    rw [hsum_full]
    refine ⟨?_, ?_⟩
    · have h2δ : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
      calc
        (∑ k ∈ Finset.Ico 2 (N + 1), h k) - 2 / δ
            ≤ (∑ k ∈ Finset.Ico 2 (N + 2), h k) - 2 / δ := by linarith
        _ = (∑ k ∈ Finset.Ico 2 mStar, h k) + h mStar + h (mStar + 1) +
              (∑ k ∈ Finset.Ico (mStar + 2) (N + 2), h k) - 2 / δ := by rw [hsplit_full_sum]
        _ ≤ (∑ i ∈ Finset.Ico 1 mStar, h i) + 0 +
              ∑ i ∈ Finset.Ico (mStar + 1) (N + 1), h (i + 1) := by
            rw [hsum_p1_lo, hsum_p3_lo]
            linarith only [hm_bound, hm1_bound, h2δ]
        _ ≤ ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x := by
            linarith only [hpiece1_lo, hpiece2_lo, hpiece3_lo, hsp1, hsp2]
    · calc
        ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x
            = (∫ x in ((1 : ℕ) : ℝ)..(mStar : ℝ), h x) +
                ((∫ x in (mStar : ℝ)..((mStar + 1 : ℕ) : ℝ), h x) +
                  ∫ x in ((mStar + 1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x) := by
              rw [← hsp1, ← hsp2]
        _ ≤ (∑ i ∈ Finset.Ico 1 mStar, h (i + 1)) +
              (1 / δ + ∑ i ∈ Finset.Ico (mStar + 1) (N + 1), h i) :=
              add_le_add hpiece1_hi (add_le_add hpiece2_hi hpiece3_hi)
        _ = (∑ k ∈ Finset.Ico 2 (N + 1), h k) + 1 / δ := by
            rw [hsum_p1_hi, hsplit_hi_sum]; ring
  have htend_int : Filter.Tendsto (fun N : ℕ ↦ ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), h x)
      Filter.atTop (nhds (∫ x in Set.Ioi (1 : ℝ), h x)) := by
    simpa only [Nat.cast_one, Function.comp_def] using
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
        hint_full (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_sum : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N - 1), h ((k + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (approxPrimorialLogSeries δ)) :=
    (summable_approxPrimorialLogSeries hδ).hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have h1 : approxPrimorialLogSeries δ - 2 / δ ≤ ∫ x in Set.Ioi (1 : ℝ), h x :=
    le_of_tendsto_of_tendsto (htend_sum.sub tendsto_const_nhds) htend_int
      (Filter.eventually_atTop.mpr ⟨mStar + 1, fun N hN ↦ (hcomp_bound N hN).1⟩)
  have h2 : ∫ x in Set.Ioi (1 : ℝ), h x ≤ approxPrimorialLogSeries δ + 1 / δ :=
    le_of_tendsto_of_tendsto htend_int (htend_sum.add tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨mStar + 1, fun N hN ↦ (hcomp_bound N hN).2⟩)
  have h2δ : (2 : ℝ) / δ = 1 / δ + 1 / δ := by ring
  have h1δ_nn : (0 : ℝ) ≤ 1 / δ := by positivity
  dsimp only [h] at h1 h2
  rw [abs_le]
  exact ⟨by linarith only [h2, h2δ, h1δ_nn], by linarith only [h1]⟩

/-- Series-to-integral asymptotic comparison for $\Phi(\delta)$:
$$\sum_{k \ge 2} (k \log k) e^{-\delta k \log k} \sim
  \int_1^{\infty} (x \log x) e^{-\delta x \log x}\,dx \qquad (\delta \to 0^+).$$ -/
theorem approxPrimorialLogSeries_isEquivalent_integral :
    approxPrimorialLogSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), x * Real.log x * Real.exp (-δ * x * Real.log x)) := by
  have hdiff_isBigO :
      (fun δ : ℝ ↦ approxPrimorialLogSeries δ -
          ∫ x in Set.Ioi (1 : ℝ), x * Real.log x * Real.exp (-δ * x * Real.log x))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), ← div_eq_mul_inv]
    exact abs_approxPrimorialLogSeries_sub_integral_le hδ
  have hinv_isLittleO :
      (fun δ : ℝ ↦ δ⁻¹) =o[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
      tendsto_mul_log_one_div_nhdsGT.eventually (gt_mem_nhds hc)]
      with δ ⟨hδ_pos, _⟩ hlog_pos hmul
    have hpos_rpow : 0 < δ ^ (-2 : ℝ) / Real.log (1 / δ) :=
      div_pos (Real.rpow_pos_of_pos hδ_pos _) hlog_pos
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos),
      Real.norm_eq_abs, abs_of_pos hpos_rpow,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ_pos.le,
      Real.rpow_natCast]
    have hmul_le : δ * Real.log (1 / δ) ≤ c := by
      have : Real.log (1 / δ) * δ < c := hmul
      linarith
    have hδne : δ ≠ 0 := hδ_pos.ne'
    have hLne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
    calc
      δ⁻¹ = (δ * Real.log (1 / δ)) * ((δ ^ 2)⁻¹ / Real.log (1 / δ)) := by field_simp
      _ ≤ c * ((δ ^ 2)⁻¹ / Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_right hmul_le (by positivity)
  exact (hdiff_isBigO.trans_isLittleO hinv_isLittleO).trans_isEquivalent
    integral_mul_log_exp_neg_mul_log_isEquivalent.symm

/-- Asymptotic formula for `approxPrimorialLogSeries` as $\delta \to 0^+$:
$$\sum_{k \ge 2} (k \log k) e^{-\delta k \log k} \sim \frac{\delta^{-2}}{\log(1/\delta)}
  \qquad (\delta \to 0^+).$$ -/
theorem approxPrimorialLogSeries_isEquivalent :
    approxPrimorialLogSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) :=
  approxPrimorialLogSeries_isEquivalent_integral.trans integral_mul_log_exp_neg_mul_log_isEquivalent

/-! ### 3. Estimating $\phi(\delta)$ and $\Phi(\delta)$ via $\log \ell_k \sim k \log k$ -/

private lemma tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun δ : ℝ ↦ c * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc_cont : Continuous (fun δ : ℝ ↦ c * δ) := continuous_const.mul continuous_id
    simpa using (hc_cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact Set.mem_Ioi.mpr (mul_pos hc hδ)

private lemma tendsto_scaled_inv_div_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun δ : ℝ ↦ ((c * δ)⁻¹ / Real.log (1 / (c * δ))) / (δ⁻¹ / Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c⁻¹) := by
  have hlog_ratio : Filter.Tendsto
      (fun δ : ℝ ↦ Real.log (1 / δ) / Real.log (1 / (c * δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hden : Filter.Tendsto (fun δ : ℝ ↦ 1 - Real.log c / Real.log (1 / δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_inv_log_one_div_nhdsGT).const_mul (Real.log c))
    rw [sub_zero] at hden
    have hinv := hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * c))),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop (max 1 (|Real.log c| + 1))]
      with δ ⟨hδ_pos, hδ_lt⟩ hlog_gt
    have hcδ : c * δ < 1 := by
      have hδ' : δ < 1 / (2 * c) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left hδ' hc
      have hcne : c ≠ 0 := hc.ne'
      rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp] at hmul
      linarith
    have hlog_ge1 : 1 < Real.log (1 / δ) := lt_of_le_of_lt (le_max_left _ _) hlog_gt
    have hlog_pos : 0 < Real.log (1 / δ) := by linarith
    have hlog_cδ_pos : 0 < Real.log (1 / (c * δ)) :=
      Real.log_pos (one_lt_one_div (mul_pos hc hδ_pos) hcδ)
    have hlog_eq : Real.log (1 / (c * δ)) = Real.log (1 / δ) - Real.log c := by
      rw [show 1 / (c * δ) = (1 / δ) / c by ring, Real.log_div (by positivity) hc.ne']
    rw [hlog_eq]
    have hL_ne : Real.log (1 / δ) ≠ 0 := hlog_pos.ne'
    have hLc_ne : Real.log (1 / δ) - Real.log c ≠ 0 := hlog_eq ▸ hlog_cδ_pos.ne'
    field_simp
  have hmul := hlog_ratio.const_mul c⁻¹
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hδne : δ ≠ 0 := hδ.ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp

private lemma tendsto_scaled_rpow_neg_two_div_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun δ : ℝ ↦ ((c * δ) ^ (-2 : ℝ) / Real.log (1 / (c * δ))) /
        (δ ^ (-2 : ℝ) / Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ (-2 : ℝ))) := by
  have hbase := tendsto_scaled_inv_div_log hc
  have hratio : Filter.Tendsto
      (fun δ : ℝ ↦ c⁻¹ * (((c * δ)⁻¹ / Real.log (1 / (c * δ))) / (δ⁻¹ / Real.log (1 / δ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c⁻¹ * c⁻¹)) :=
    hbase.const_mul c⁻¹
  rw [show c⁻¹ * c⁻¹ = c ^ (-2 : ℝ) by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]; ring]
    at hratio
  refine hratio.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * c)))]
    with δ ⟨hδ_pos, _⟩
  have hδne : δ ≠ 0 := hδ_pos.ne'
  have hcne : c ≠ 0 := hc.ne'
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (mul_pos hc hδ_pos).le,
    Real.rpow_neg hδ_pos.le, Real.rpow_natCast, Real.rpow_natCast]
  field_simp

/-- Conditional asymptotic for $\phi(\delta)$: assuming $\log \ell_k \sim k \log k$ as
$k \to \infty$, we have $\phi(\delta) \sim \delta^{-1}/\log(1/\delta)$ as $\delta \to 0^+$. -/
theorem primorialSeries_isEquivalent_of_log_isEquivalent
    (hℓ : (fun k : ℕ ↦ Real.log (firstPrimesProd k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ))) :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (ε / 4) (1 / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
    have hη_lt1 : η < 1 := lt_of_le_of_lt hη_le_quarter (by norm_num)
    have hη_le_eps : η ≤ ε / 4 := min_le_left _ _
    have hne_mul : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * Real.log (k : ℝ) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
    have hratio_ell := ((Asymptotics.isEquivalent_iff_tendsto_one hne_mul).mp hℓ).eventually
      (Metric.ball_mem_nhds 1 hη_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hratio_ell.and (Filter.eventually_ge_atTop 2))
    have hap_lo := approxPrimorialSeries_isEquivalent.comp_tendsto
      (tendsto_const_mul_nhdsGT (show 0 < 1 - η by linarith))
    have hap_hi := approxPrimorialSeries_isEquivalent.comp_tendsto
      (tendsto_const_mul_nhdsGT (show 0 < 1 + η by linarith))
    have hsc_lo := tendsto_scaled_inv_div_log (show 0 < 1 - η by linarith)
    have hsc_hi := tendsto_scaled_inv_div_log (show 0 < 1 + η by linarith)
    have hratio_lo : Filter.Tendsto
        (fun δ : ℝ ↦ approxPrimorialSeries ((1 - η) * δ) / (δ⁻¹ / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - η)⁻¹) := by
      have hne_sc : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ((1 - η) * δ)⁻¹ / Real.log (1 / ((1 - η) * δ)) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT
            (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * (1 - η))))]
          with δ ⟨hδ_pos, hδ_lt⟩
        have h1mη_pos : 0 < 1 - η := by linarith
        have h1 : (1 - η) * δ < 1 := by
          have hδ' : δ < 1 / (2 * (1 - η)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
          have hmul := mul_lt_mul_of_pos_left hδ' h1mη_pos
          have hne : 1 - η ≠ 0 := h1mη_pos.ne'
          rw [show (1 - η) * (1 / (2 * (1 - η))) = 1 / 2 by field_simp] at hmul
          linarith
        exact (div_pos (inv_pos.mpr (mul_pos h1mη_pos hδ_pos))
          (Real.log_pos (one_lt_one_div (mul_pos h1mη_pos hδ_pos) h1))).ne'
      have ht := ((Asymptotics.isEquivalent_iff_tendsto_one hne_sc).mp hap_lo).mul hsc_lo
      rw [one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [hne_sc] with δ hne
      simp only [Function.comp_def, Pi.div_apply]
      rw [div_mul_div_cancel₀ hne]
    have hratio_hi : Filter.Tendsto
        (fun δ : ℝ ↦ approxPrimorialSeries ((1 + η) * δ) / (δ⁻¹ / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + η)⁻¹) := by
      have hne_sc : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ((1 + η) * δ)⁻¹ / Real.log (1 / ((1 + η) * δ)) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT
            (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * (1 + η))))]
          with δ ⟨hδ_pos, hδ_lt⟩
        have h1pη_pos : 0 < 1 + η := by linarith
        have h1 : (1 + η) * δ < 1 := by
          have hδ' : δ < 1 / (2 * (1 + η)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
          have hmul := mul_lt_mul_of_pos_left hδ' h1pη_pos
          have hne : 1 + η ≠ 0 := h1pη_pos.ne'
          rw [show (1 + η) * (1 / (2 * (1 + η))) = 1 / 2 by field_simp] at hmul
          linarith
        exact (div_pos (inv_pos.mpr (mul_pos h1pη_pos hδ_pos))
          (Real.log_pos (one_lt_one_div (mul_pos h1pη_pos hδ_pos) h1))).ne'
      have ht := ((Asymptotics.isEquivalent_iff_tendsto_one hne_sc).mp hap_hi).mul hsc_hi
      rw [one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [hne_sc] with δ hne
      simp only [Function.comp_def, Pi.div_apply]
      rw [div_mul_div_cancel₀ hne]
    have hconst_err : Filter.Tendsto
        (fun δ : ℝ ↦ ((K₀ + 1 : ℕ) : ℝ) / (δ⁻¹ / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_inv_div_log_atTop).const_mul ((K₀ + 1 : ℕ) : ℝ)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
      hratio_lo.eventually (Metric.ball_mem_nhds (1 - η)⁻¹ hη_pos),
      hratio_hi.eventually (Metric.ball_mem_nhds (1 + η)⁻¹ hη_pos),
      hconst_err.eventually (gt_mem_nhds hη_pos)]
      with δ ⟨hδ_pos, _⟩ hlog_pos hlo_ball hhi_ball herr_lt
    have hsum_phi := (summable_primorialSeries hδ_pos).sum_add_tsum_nat_add (K₀ + 1)
    rw [← primorialSeries_def] at hsum_phi
    have hsum_ap_lo :=
      (summable_approxPrimorialSeries (show 0 < (1 - η) * δ by nlinarith)).sum_add_tsum_nat_add K₀
    rw [← approxPrimorialSeries_def] at hsum_ap_lo
    have hsum_ap_hi :=
      (summable_approxPrimorialSeries (show 0 < (1 + η) * δ by nlinarith)).sum_add_tsum_nat_add K₀
    rw [← approxPrimorialSeries_def] at hsum_ap_hi
    have hhead_phi_le :
        (∑ j ∈ Finset.range (K₀ + 1), (firstPrimesProd (j + 1) : ℝ) ^ (-δ)) ≤
          ((K₀ + 1 : ℕ) : ℝ) := by
      calc
        (∑ j ∈ Finset.range (K₀ + 1), (firstPrimesProd (j + 1) : ℝ) ^ (-δ))
            ≤ ∑ _ ∈ Finset.range (K₀ + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have h2 : (1 : ℝ) ≤ (firstPrimesProd (j + 1) : ℝ) := by
                exact_mod_cast le_trans (by decide : 1 ≤ 2)
                  (two_le_firstPrimesProd (Nat.succ_pos j))
              exact Real.rpow_le_one_of_one_le_of_nonpos h2 (neg_nonpos.mpr hδ_pos.le)
        _ = ((K₀ + 1 : ℕ) : ℝ) := by simp
    have hhead_ap_hi_le :
        (∑ j ∈ Finset.range K₀,
            Real.exp (-((1 + η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) ≤
          ((K₀ + 1 : ℕ) : ℝ) := by
      calc
        (∑ j ∈ Finset.range K₀,
            Real.exp (-((1 + η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)))
            ≤ ∑ _ ∈ Finset.range K₀, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr ?_
              have hj2 : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
              have hlog : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
              rw [neg_mul, neg_mul, neg_nonpos]
              exact mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) hlog
        _ = (K₀ : ℝ) := by simp
        _ ≤ ((K₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K₀
    have hhead_ap_lo_nn :
        0 ≤ ∑ j ∈ Finset.range K₀,
            Real.exp (-((1 - η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have htail_le :
        (∑' k : ℕ, (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) ^ (-δ)) ≤
          ∑' k : ℕ, Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_
      · have hk_ge : K₀ ≤ k + K₀ + 2 := by omega
        obtain ⟨hball, hk2⟩ := hK₀ (k + K₀ + 2) hk_ge
        rw [Real.dist_eq, Pi.div_apply, abs_lt] at hball
        have hpos_m : (0 : ℝ) < ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) := by
          have hm2 : (2 : ℝ) ≤ ((k + K₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
          exact mul_pos (by linarith) (Real.log_pos (by linarith))
        have hlog_ge : (1 - η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) ≤
            Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) := by
          have h1 : 1 - η < Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by linarith [hball.1]
          exact ((lt_div_iff₀ hpos_m).mp h1).le
        have hpos_prod : (0 : ℝ) < (firstPrimesProd (k + K₀ + 2) : ℝ) :=
          Nat.cast_pos.mpr (firstPrimesProd_pos _)
        have hidx : k + (K₀ + 1) + 1 = k + K₀ + 2 := by omega
        rw [hidx, Real.rpow_def_of_pos hpos_prod,
          show Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) * (-δ) =
            -(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ)) by ring, Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hδ_pos.le
        linarith
      · exact (summable_primorialSeries hδ_pos).comp_injective (add_left_injective (K₀ + 1))
      · exact (summable_approxPrimorialSeries (show 0 < (1 - η) * δ by nlinarith)).comp_injective
          (add_left_injective K₀)
    have htail_ge :
        (∑' k : ℕ, Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.log ((k + K₀ + 2 : ℕ) : ℝ))) ≤
          ∑' k : ℕ, (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) ^ (-δ) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_
      · have hk_ge : K₀ ≤ k + K₀ + 2 := by omega
        obtain ⟨hball, hk2⟩ := hK₀ (k + K₀ + 2) hk_ge
        rw [Real.dist_eq, Pi.div_apply, abs_lt] at hball
        have hpos_m : (0 : ℝ) < ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) := by
          have hm2 : (2 : ℝ) ≤ ((k + K₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
          exact mul_pos (by linarith) (Real.log_pos (by linarith))
        have hlog_le : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) ≤
            (1 + η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
          have h1 : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) < 1 + η := by
            linarith [hball.2]
          exact ((div_lt_iff₀ hpos_m).mp h1).le
        have hpos_prod : (0 : ℝ) < (firstPrimesProd (k + K₀ + 2) : ℝ) :=
          Nat.cast_pos.mpr (firstPrimesProd_pos _)
        have hidx : k + (K₀ + 1) + 1 = k + K₀ + 2 := by omega
        rw [hidx, Real.rpow_def_of_pos hpos_prod,
          show Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) * (-δ) =
            -(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ)) by ring, Real.exp_le_exp]
        have hmul := mul_le_mul_of_nonneg_left hlog_le hδ_pos.le
        linarith
      · exact (summable_approxPrimorialSeries (show 0 < (1 + η) * δ by nlinarith)).comp_injective
          (add_left_injective K₀)
      · exact (summable_primorialSeries hδ_pos).comp_injective (add_left_injective (K₀ + 1))
    have hhead_phi_nn :
        0 ≤ ∑ j ∈ Finset.range (K₀ + 1), (firstPrimesProd (j + 1) : ℝ) ^ (-δ) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hphi_le : primorialSeries δ ≤
        ((K₀ + 1 : ℕ) : ℝ) + approxPrimorialSeries ((1 - η) * δ) := by
      linarith only [hsum_phi, hsum_ap_lo, hhead_phi_le, hhead_ap_lo_nn, htail_le]
    have hphi_ge : approxPrimorialSeries ((1 + η) * δ) - ((K₀ + 1 : ℕ) : ℝ) ≤
        primorialSeries δ := by
      linarith only [hsum_phi, hsum_ap_hi, hhead_phi_nn, hhead_ap_hi_le, htail_ge]
    have hscale_pos : 0 < δ⁻¹ / Real.log (1 / δ) := div_pos (inv_pos.mpr hδ_pos) hlog_pos
    rw [Real.dist_eq, abs_lt] at hlo_ball hhi_ball
    have hlo_bound : approxPrimorialSeries ((1 - η) * δ) / (δ⁻¹ / Real.log (1 / δ)) ≤
        (1 - η)⁻¹ + η := by linarith only [hlo_ball.2]
    have hhi_bound : (1 + η)⁻¹ - η ≤
        approxPrimorialSeries ((1 + η) * δ) / (δ⁻¹ / Real.log (1 / δ)) := by
      linarith only [hhi_ball.1]
    have hinv_lo : (1 - η)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hη_lt1)]
      nlinarith only [hη_le_quarter, hη_pos]
    have hinv_hi : 1 - η ≤ (1 + η)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith only [hη_pos])]
      nlinarith only [hη_pos]
    have hdiv_le : primorialSeries δ / (δ⁻¹ / Real.log (1 / δ)) ≤
        ((K₀ + 1 : ℕ) : ℝ) / (δ⁻¹ / Real.log (1 / δ)) +
          approxPrimorialSeries ((1 - η) * δ) / (δ⁻¹ / Real.log (1 / δ)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hphi_le hscale_pos.le
    have hdiv_ge : approxPrimorialSeries ((1 + η) * δ) / (δ⁻¹ / Real.log (1 / δ)) -
        ((K₀ + 1 : ℕ) : ℝ) / (δ⁻¹ / Real.log (1 / δ)) ≤
        primorialSeries δ / (δ⁻¹ / Real.log (1 / δ)) := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hphi_ge hscale_pos.le
    have herr_le : ((K₀ + 1 : ℕ) : ℝ) / (δ⁻¹ / Real.log (1 / δ)) < η := herr_lt
    have h4η : 4 * η ≤ ε := by linarith only [hη_le_eps]
    rw [Real.dist_eq, Pi.div_apply, abs_lt]
    constructor <;> linarith only [hdiv_le, hdiv_ge, hlo_bound, hhi_bound, hinv_lo, hinv_hi,
      herr_le, h4η, hη_pos]
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ ⟨hδ_pos, _⟩ hlog_pos
    exact (div_pos (inv_pos.mpr hδ_pos) hlog_pos).ne'

/-- Conditional comparison for $\phi(\delta)$: assuming $\log \ell_k \sim k \log k$ as
$k \to \infty$, we have $\phi(\delta) \sim \sum_{k \ge 2} e^{-\delta k \log k}$ as
$\delta \to 0^+$. -/
theorem primorialSeries_isEquivalent_approx_of_log_isEquivalent
    (hℓ : (fun k : ℕ ↦ Real.log (firstPrimesProd k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ))) :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)] approxPrimorialSeries :=
  (primorialSeries_isEquivalent_of_log_isEquivalent hℓ).trans
    approxPrimorialSeries_isEquivalent.symm

/-- Asymptotic formula for the primorial Dirichlet series $\phi(\delta)$ via the Prime Number
Theorem:
$$\phi(\delta) = \sum_{k=1}^{\infty} \ell_k^{-\delta} \sim \frac{\delta^{-1}}{\log(1/\delta)}
  \qquad (\delta \to 0^+).$$ -/
theorem primorialSeries_isEquivalent :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ⁻¹ / Real.log (1 / δ)) :=
  primorialSeries_isEquivalent_of_log_isEquivalent log_firstPrimesProd_isEquivalent_mul_log

/-- Negative-exponent formulation $\phi(\delta) \sim \delta^{-1} / \log(1/\delta)$ as
$\delta \to 0^+$. -/
theorem primorialSeries_isEquivalent_rpow :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)] (fun δ : ℝ ↦ δ ^ (-1 : ℝ) / Real.log (1 / δ)) := by
  refine primorialSeries_isEquivalent.congr_right ?_
  filter_upwards with δ
  simp only [Real.rpow_neg_one]

/-- Asymptotic equivalence $\phi(\delta) \sim \sum_{k \ge 2} e^{-\delta k \log k}$ as
$\delta \to 0^+$, deduced via the Prime Number Theorem. -/
theorem primorialSeries_isEquivalent_approx :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)] approxPrimorialSeries :=
  primorialSeries_isEquivalent_approx_of_log_isEquivalent log_firstPrimesProd_isEquivalent_mul_log

/-- Asymptotic equivalence $\phi(\delta) \sim \int_1^{\infty} e^{-\delta x \log x}\,dx$ as
$\delta \to 0^+$, deduced via the Prime Number Theorem. -/
theorem primorialSeries_isEquivalent_integral :
    primorialSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), Real.exp (-δ * x * Real.log x)) :=
  primorialSeries_isEquivalent.trans integral_exp_neg_mul_log_isEquivalent.symm

/-- Conditional asymptotic for $\Phi(\delta)$: assuming $\log \ell_k \sim k \log k$ as
$k \to \infty$, we have $\Phi(\delta) \sim \delta^{-2} / \log(1/\delta)$ as $\delta \to 0^+$. -/
theorem primorialLogSeries_isEquivalent_of_log_isEquivalent
    (hℓ : (fun k : ℕ ↦ Real.log (firstPrimesProd k : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ))) :
    primorialLogSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (ε / 10) (1 / 8)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le_eigth : η ≤ 1 / 8 := min_le_right _ _
    have hη_lt1 : η < 1 := lt_of_le_of_lt hη_le_eigth (by norm_num)
    have hη_le_eps : η ≤ ε / 10 := min_le_left _ _
    have hne_mul : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * Real.log (k : ℝ) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
    have hratio_ell := ((Asymptotics.isEquivalent_iff_tendsto_one hne_mul).mp hℓ).eventually
      (Metric.ball_mem_nhds 1 hη_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hratio_ell.and (Filter.eventually_ge_atTop 2))
    have hap_lo := approxPrimorialLogSeries_isEquivalent.comp_tendsto
      (tendsto_const_mul_nhdsGT (show 0 < 1 - η by linarith))
    have hap_hi := approxPrimorialLogSeries_isEquivalent.comp_tendsto
      (tendsto_const_mul_nhdsGT (show 0 < 1 + η by linarith))
    have hsc_lo := tendsto_scaled_rpow_neg_two_div_log (show 0 < 1 - η by linarith)
    have hsc_hi := tendsto_scaled_rpow_neg_two_div_log (show 0 < 1 + η by linarith)
    have hratio_lo : Filter.Tendsto
        (fun δ : ℝ ↦ approxPrimorialLogSeries ((1 - η) * δ) /
          (δ ^ (-2 : ℝ) / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - η) ^ (-2 : ℝ))) := by
      have hne_sc : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ((1 - η) * δ) ^ (-2 : ℝ) / Real.log (1 / ((1 - η) * δ)) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT
            (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * (1 - η))))]
          with δ ⟨hδ_pos, hδ_lt⟩
        have h1mη_pos : 0 < 1 - η := by linarith
        have h1 : (1 - η) * δ < 1 := by
          have hδ' : δ < 1 / (2 * (1 - η)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
          have hmul := mul_lt_mul_of_pos_left hδ' h1mη_pos
          have hne : 1 - η ≠ 0 := h1mη_pos.ne'
          rw [show (1 - η) * (1 / (2 * (1 - η))) = 1 / 2 by field_simp] at hmul
          linarith
        exact (div_pos (Real.rpow_pos_of_pos (mul_pos h1mη_pos hδ_pos) _)
          (Real.log_pos (one_lt_one_div (mul_pos h1mη_pos hδ_pos) h1))).ne'
      have ht := ((Asymptotics.isEquivalent_iff_tendsto_one hne_sc).mp hap_lo).mul hsc_lo
      rw [one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [hne_sc] with δ hne
      simp only [Function.comp_def, Pi.div_apply]
      rw [div_mul_div_cancel₀ hne]
    have hratio_hi : Filter.Tendsto
        (fun δ : ℝ ↦ approxPrimorialLogSeries ((1 + η) * δ) /
          (δ ^ (-2 : ℝ) / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + η) ^ (-2 : ℝ))) := by
      have hne_sc : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ((1 + η) * δ) ^ (-2 : ℝ) / Real.log (1 / ((1 + η) * δ)) ≠ 0 := by
        filter_upwards [Ioo_mem_nhdsGT
            (by positivity : (0 : ℝ) < min (1 / 2) (1 / (2 * (1 + η))))]
          with δ ⟨hδ_pos, hδ_lt⟩
        have h1pη_pos : 0 < 1 + η := by linarith
        have h1 : (1 + η) * δ < 1 := by
          have hδ' : δ < 1 / (2 * (1 + η)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
          have hmul := mul_lt_mul_of_pos_left hδ' h1pη_pos
          have hne : 1 + η ≠ 0 := h1pη_pos.ne'
          rw [show (1 + η) * (1 / (2 * (1 + η))) = 1 / 2 by field_simp] at hmul
          linarith
        exact (div_pos (Real.rpow_pos_of_pos (mul_pos h1pη_pos hδ_pos) _)
          (Real.log_pos (one_lt_one_div (mul_pos h1pη_pos hδ_pos) h1))).ne'
      have ht := ((Asymptotics.isEquivalent_iff_tendsto_one hne_sc).mp hap_hi).mul hsc_hi
      rw [one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [hne_sc] with δ hne
      simp only [Function.comp_def, Pi.div_apply]
      rw [div_mul_div_cancel₀ hne]
    let C_err : ℝ := max (∑ j ∈ Finset.range (K₀ + 1), Real.log (firstPrimesProd (j + 1) : ℝ))
      ((1 - η) * ∑ j ∈ Finset.range K₀, ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))
    have hconst_err : Filter.Tendsto
        (fun δ : ℝ ↦ C_err / (δ ^ (-2 : ℝ) / Real.log (1 / δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_rpow_neg_two_div_log_atTop).const_mul C_err
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0,
      hratio_lo.eventually (Metric.ball_mem_nhds ((1 - η) ^ (-2 : ℝ)) hη_pos),
      hratio_hi.eventually (Metric.ball_mem_nhds ((1 + η) ^ (-2 : ℝ)) hη_pos),
      hconst_err.eventually (gt_mem_nhds hη_pos)]
      with δ ⟨hδ_pos, _⟩ hlog_pos hlo_ball hhi_ball herr_lt
    have hsum_phi := (summable_primorialLogSeries hδ_pos).sum_add_tsum_nat_add (K₀ + 1)
    rw [← primorialLogSeries_def] at hsum_phi
    have hsum_ap_lo := (summable_approxPrimorialLogSeries
      (show 0 < (1 - η) * δ by nlinarith)).sum_add_tsum_nat_add K₀
    rw [← approxPrimorialLogSeries_def] at hsum_ap_lo
    have hsum_ap_hi := (summable_approxPrimorialLogSeries
      (show 0 < (1 + η) * δ by nlinarith)).sum_add_tsum_nat_add K₀
    rw [← approxPrimorialLogSeries_def] at hsum_ap_hi
    have hhead_phi_le :
        (∑ j ∈ Finset.range (K₀ + 1),
            Real.log (firstPrimesProd (j + 1) : ℝ) * (firstPrimesProd (j + 1) : ℝ) ^ (-δ)) ≤
          C_err := by
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ (firstPrimesProd (j + 1) : ℝ) := by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_firstPrimesProd (Nat.succ_pos j))
      have hlog_nn : 0 ≤ Real.log (firstPrimesProd (j + 1) : ℝ) := Real.log_nonneg h2
      have hrpow_le : (firstPrimesProd (j + 1) : ℝ) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h2 (neg_nonpos.mpr hδ_pos.le)
      exact mul_le_of_le_one_right hlog_nn hrpow_le
    have hhead_ap_hi_le :
        (1 - η) * (∑ j ∈ Finset.range K₀, ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) *
            Real.exp (-((1 + η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) ≤
          C_err := by
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (sub_pos.mpr hη_lt1).le) (le_max_right _ _)
      have hj2 : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
      have hlog : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      have hexp_le :
          Real.exp (-((1 + η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
        exact mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) hlog
      exact mul_le_of_le_one_right (by positivity) hexp_le
    have hhead_ap_lo_nn :
        0 ≤ ∑ j ∈ Finset.range K₀, ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) *
            Real.exp (-((1 - η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hj2 : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
      have hlog : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      positivity
    have htail_le :
        (∑' k : ℕ, Real.log (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) *
            (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) ^ (-δ)) ≤
          (1 + η) * ∑' k : ℕ, ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
              Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_
      · have hk_ge : K₀ ≤ k + K₀ + 2 := by omega
        obtain ⟨hball, hk2⟩ := hK₀ (k + K₀ + 2) hk_ge
        rw [Real.dist_eq, Pi.div_apply, abs_lt] at hball
        have hpos_m : (0 : ℝ) < ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) := by
          have hm2 : (2 : ℝ) ≤ ((k + K₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
          exact mul_pos (by linarith) (Real.log_pos (by linarith))
        have hlog_ge : (1 - η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) ≤
            Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) := by
          have h1 : 1 - η < Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by linarith [hball.1]
          exact ((lt_div_iff₀ hpos_m).mp h1).le
        have hlog_le : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) ≤
            (1 + η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
          have h1 : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) < 1 + η := by
            linarith [hball.2]
          exact ((div_lt_iff₀ hpos_m).mp h1).le
        have hpos_prod : (0 : ℝ) < (firstPrimesProd (k + K₀ + 2) : ℝ) :=
          Nat.cast_pos.mpr (firstPrimesProd_pos _)
        have hidx : k + (K₀ + 1) + 1 = k + K₀ + 2 := by omega
        rw [hidx, Real.rpow_def_of_pos hpos_prod,
          show Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) * (-δ) =
            -(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ)) by ring]
        have hexp_le :
            Real.exp (-(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ))) ≤
              Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
          rw [Real.exp_le_exp]
          have hmul := mul_le_mul_of_nonneg_left hlog_ge hδ_pos.le
          linarith
        calc
          Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) *
              Real.exp (-(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ)))
              ≤ ((1 + η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ))) *
                  Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                    Real.log ((k + K₀ + 2 : ℕ) : ℝ)) :=
                mul_le_mul hlog_le hexp_le (Real.exp_pos _).le (by positivity)
          _ = (1 + η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
                Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                  Real.log ((k + K₀ + 2 : ℕ) : ℝ))) := by ring
      · exact (summable_primorialLogSeries hδ_pos).comp_injective (add_left_injective (K₀ + 1))
      · exact ((summable_approxPrimorialLogSeries
          (show 0 < (1 - η) * δ by nlinarith)).comp_injective (add_left_injective K₀)).mul_left
          (1 + η)
    have htail_ge :
        (1 - η) * (∑' k : ℕ, ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
              Real.log ((k + K₀ + 2 : ℕ) : ℝ))) ≤
          ∑' k : ℕ, Real.log (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) *
            (firstPrimesProd (k + (K₀ + 1) + 1) : ℝ) ^ (-δ) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_
      · have hk_ge : K₀ ≤ k + K₀ + 2 := by omega
        obtain ⟨hball, hk2⟩ := hK₀ (k + K₀ + 2) hk_ge
        rw [Real.dist_eq, Pi.div_apply, abs_lt] at hball
        have hpos_m : (0 : ℝ) < ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) := by
          have hm2 : (2 : ℝ) ≤ ((k + K₀ + 2 : ℕ) : ℝ) := by exact_mod_cast hk2
          exact mul_pos (by linarith) (Real.log_pos (by linarith))
        have hlog_ge : (1 - η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) ≤
            Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) := by
          have h1 : 1 - η < Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by linarith [hball.1]
          exact ((lt_div_iff₀ hpos_m).mp h1).le
        have hlog_le : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) ≤
            (1 + η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
          have h1 : Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) /
              (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ)) < 1 + η := by
            linarith [hball.2]
          exact ((div_lt_iff₀ hpos_m).mp h1).le
        have hpos_prod : (0 : ℝ) < (firstPrimesProd (k + K₀ + 2) : ℝ) :=
          Nat.cast_pos.mpr (firstPrimesProd_pos _)
        have hidx : k + (K₀ + 1) + 1 = k + K₀ + 2 := by omega
        rw [hidx, Real.rpow_def_of_pos hpos_prod,
          show Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) * (-δ) =
            -(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ)) by ring]
        have hexp_ge :
            Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                Real.log ((k + K₀ + 2 : ℕ) : ℝ)) ≤
              Real.exp (-(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ))) := by
          rw [Real.exp_le_exp]
          have hmul := mul_le_mul_of_nonneg_left hlog_le hδ_pos.le
          linarith
        calc
          (1 - η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
              Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                Real.log ((k + K₀ + 2 : ℕ) : ℝ)))
              = ((1 - η) * (((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ))) *
                  Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                    Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by ring
          _ ≤ Real.log (firstPrimesProd (k + K₀ + 2) : ℝ) *
                Real.exp (-(δ * Real.log (firstPrimesProd (k + K₀ + 2) : ℝ))) :=
                mul_le_mul hlog_ge hexp_ge (Real.exp_pos _).le (by positivity)
      · exact ((summable_approxPrimorialLogSeries
          (show 0 < (1 + η) * δ by nlinarith)).comp_injective (add_left_injective K₀)).mul_left
          (1 - η)
      · exact (summable_primorialLogSeries hδ_pos).comp_injective (add_left_injective (K₀ + 1))
    have hhead_phi_nn :
        0 ≤ ∑ j ∈ Finset.range (K₀ + 1),
          Real.log (firstPrimesProd (j + 1) : ℝ) * (firstPrimesProd (j + 1) : ℝ) ^ (-δ) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have h2 : (1 : ℝ) ≤ (firstPrimesProd (j + 1) : ℝ) := by
        exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_firstPrimesProd (Nat.succ_pos j))
      exact mul_nonneg (Real.log_nonneg h2) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hphi_le : primorialLogSeries δ ≤
        C_err + (1 + η) * approxPrimorialLogSeries ((1 - η) * δ) := by
      have hm := mul_le_mul_of_nonneg_left (show (∑' k : ℕ, ((k + K₀ + 2 : ℕ) : ℝ) *
          Real.log ((k + K₀ + 2 : ℕ) : ℝ) * Real.exp (-((1 - η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.log ((k + K₀ + 2 : ℕ) : ℝ))) ≤ approxPrimorialLogSeries ((1 - η) * δ) by
          linarith only [hsum_ap_lo, hhead_ap_lo_nn]) (by linarith only [hη_pos] : 0 ≤ 1 + η)
      linarith only [hsum_phi, hhead_phi_le, htail_le, hm]
    have hphi_ge : (1 - η) * approxPrimorialLogSeries ((1 + η) * δ) - C_err ≤
        primorialLogSeries δ := by
      have hm : (1 - η) * approxPrimorialLogSeries ((1 + η) * δ) - C_err ≤
          (1 - η) * ∑' k : ℕ, ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
            Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
              Real.log ((k + K₀ + 2 : ℕ) : ℝ)) := by
        have hmul : (1 - η) * approxPrimorialLogSeries ((1 + η) * δ) =
            (1 - η) * (∑ j ∈ Finset.range K₀, ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ) *
                Real.exp (-((1 + η) * δ) * ((j + 2 : ℕ) : ℝ) * Real.log ((j + 2 : ℕ) : ℝ))) +
              (1 - η) * (∑' k : ℕ, ((k + K₀ + 2 : ℕ) : ℝ) * Real.log ((k + K₀ + 2 : ℕ) : ℝ) *
                Real.exp (-((1 + η) * δ) * ((k + K₀ + 2 : ℕ) : ℝ) *
                  Real.log ((k + K₀ + 2 : ℕ) : ℝ))) := by
          rw [← hsum_ap_hi, mul_add]
        linarith only [hmul, hhead_ap_hi_le]
      linarith only [hsum_phi, hhead_phi_nn, htail_ge, hm]
    have hscale_pos : 0 < δ ^ (-2 : ℝ) / Real.log (1 / δ) :=
      div_pos (Real.rpow_pos_of_pos hδ_pos _) hlog_pos
    rw [Real.dist_eq, abs_lt] at hlo_ball hhi_ball
    have hlo_eq : (1 - η) ^ (-2 : ℝ) = ((1 - η) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast]
    have hhi_eq : (1 + η) ^ (-2 : ℝ) = ((1 + η) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast]
    have hinv_lo : ((1 - η) ^ 2)⁻¹ ≤ 1 + 4 * η := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos (sub_pos.mpr hη_lt1))]
      have hpoly : (1 + 4 * η) * (1 - η) ^ 2 = 1 + 2 * η - 7 * η ^ 2 + 4 * η ^ 3 := by ring
      have hη_sq : 7 * η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_le_eigth]
      have hη_cube : 0 ≤ 4 * η ^ 3 := by positivity
      linarith only [hpoly, hη_sq, hη_cube, hη_pos]
    have hinv_hi : 1 - 2 * η ≤ ((1 + η) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sq_pos_of_pos (by linarith only [hη_pos]))]
      have hpoly : (1 - 2 * η) * (1 + η) ^ 2 = 1 - 3 * η ^ 2 - 2 * η ^ 3 := by ring
      have hη_sq : 0 ≤ 3 * η ^ 2 := by positivity
      have hη_cube : 0 ≤ 2 * η ^ 3 := by positivity
      linarith only [hpoly, hη_sq, hη_cube]
    have hlo_bound : approxPrimorialLogSeries ((1 - η) * δ) / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) ≤
        1 + 5 * η := by linarith only [hlo_ball.2, hlo_eq, hinv_lo]
    have hhi_bound : 1 - 3 * η ≤
        approxPrimorialLogSeries ((1 + η) * δ) / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
      linarith only [hhi_ball.1, hhi_eq, hinv_hi]
    have hdiv_le : primorialLogSeries δ / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) ≤
        C_err / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) +
          (1 + η) * (approxPrimorialLogSeries ((1 - η) * δ) /
            (δ ^ (-2 : ℝ) / Real.log (1 / δ))) := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hphi_le hscale_pos.le
    have hdiv_ge :
        (1 - η) * (approxPrimorialLogSeries ((1 + η) * δ) / (δ ^ (-2 : ℝ) / Real.log (1 / δ))) -
          C_err / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) ≤
          primorialLogSeries δ / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) := by
      rw [← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right hphi_ge hscale_pos.le
    have hprod_upp : (1 + η) * (1 + 5 * η) ≤ 1 + 7 * η := by
      nlinarith only [hη_le_eigth, hη_pos]
    have hprod_low : 1 - 4 * η ≤ (1 - η) * (1 - 3 * η) := by nlinarith only [hη_pos]
    have hmul_upp :
        (1 + η) * (approxPrimorialLogSeries ((1 - η) * δ) / (δ ^ (-2 : ℝ) / Real.log (1 / δ))) ≤
          1 + 7 * η :=
      (mul_le_mul_of_nonneg_left hlo_bound (by linarith only [hη_pos])).trans hprod_upp
    have hmul_low :
        1 - 4 * η ≤
          (1 - η) * (approxPrimorialLogSeries ((1 + η) * δ) / (δ ^ (-2 : ℝ) / Real.log (1 / δ))) :=
      hprod_low.trans (mul_le_mul_of_nonneg_left hhi_bound (by linarith only [hη_lt1]))
    have herr_le : C_err / (δ ^ (-2 : ℝ) / Real.log (1 / δ)) < η := herr_lt
    have h10η : 10 * η ≤ ε := by linarith only [hη_le_eps]
    rw [Real.dist_eq, Pi.div_apply, abs_lt]
    constructor <;> linarith only [hdiv_le, hdiv_ge, hmul_upp, hmul_low, herr_le, h10η, hη_pos]
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2),
      tendsto_inv_log_one_div_nhdsGT.eventually_gt_atTop 0] with δ ⟨hδ_pos, _⟩ hlog_pos
    exact (div_pos (Real.rpow_pos_of_pos hδ_pos _) hlog_pos).ne'

/-- Asymptotic formula for the logarithmic primorial series $\Phi(\delta)$ via the Prime Number
Theorem:
$$\Phi(\delta) = \sum_{k=1}^{\infty} (\log \ell_k) \ell_k^{-\delta} \sim
  \frac{\delta^{-2}}{\log(1/\delta)} \qquad (\delta \to 0^+).$$ -/
theorem primorialLogSeries_isEquivalent_via_pnt :
    primorialLogSeries ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ δ ^ (-2 : ℝ) / Real.log (1 / δ)) :=
  primorialLogSeries_isEquivalent_of_log_isEquivalent log_firstPrimesProd_isEquivalent_mul_log

end Papers.arxiv_2207_09410
