module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Mikhail A. Karapetyants, "A
   fast continuous time approach with time scaling for nonsmooth convex optimization",
   arXiv:2203.00711, https://arxiv.org/abs/2203.00711. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00711.EnergyAndRates

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexample Witnesses for Compiled Statement Discrepancies

Concrete counterexamples on the proper, convex, lower semicontinuous quadratic potential
$\Phi(z) = z^2 / 2$ over $\mathbb{R}$ demonstrating the sharpness of the repaired hypotheses for
three compiled statements in `arXiv:2203.00711v1`:

1. **Global well-posedness under mere differentiability of $\lambda$** (Theorem 1, lines
   255–257): an everywhere differentiable schedule `errataLam` satisfying `1 ≤ errataLam t` has a
   unique global `(x, z)` ODE solution from `(1, 0)`, yet admits no strong
   $W^{2,1}_{\mathrm{loc}}([1, \infty); \mathbb{R})$ solution because `deriv errataLam` fails to
   be locally integrable near $t = 1$.
2. **Energy decay across the full range $c \in [0, \alpha - 1]$** (Theorem `\ref{Th_2}` item
   `\ref{i}`, line 322): for $\alpha = 4$, $\beta \equiv 0$, $b \equiv 1$, $\lambda \equiv 1$,
   $c = 0$, and $(x_0, u_0) = (1, 0)$, all standing hypotheses including `\eqref{tbbeta}`,
   `\eqref{As_1}`, and `\eqref{As_2}` hold, yet $E_0$ increases strictly near $t_0 = 1$.
3. **Weak convergence and objective minimization when $\beta \equiv 0$** (Theorem `\ref{CT}`,
   Remark `\ref{remark1}`, and Section 4 Setting 1, lines 592–668 and 798): for $\alpha = 4$,
   $\beta \equiv 0$, $b(t) = t^{-3}$, $\lambda \equiv 1$, and $(x_0, u_0) = (1, 0)$, every
   hypothesis holds, yet $x(t) > 1/2$ for all $t \ge 1$, so $x(t)$ neither converges weakly to
   $\arg\min \Phi = \{0\}$ nor minimizes $\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t)))$.

## Main declarations

- **Quadratic potential evaluations on `ℝ`**: `Papers.arxiv_2203_00711.halfSq`,
  `Papers.arxiv_2203_00711.halfSq_def`, `Papers.arxiv_2203_00711.isProperPotential_halfSq`,
  `Papers.arxiv_2203_00711.convex_epigraph_halfSq`, `Papers.arxiv_2203_00711.lsc_halfSq`,
  `Papers.arxiv_2203_00711.zero_mem_argminSet_halfSq`,
  `Papers.arxiv_2203_00711.argminSet_halfSq_eq_singleton`,
  `Papers.arxiv_2203_00711.optimalValue_halfSq`, `Papers.arxiv_2203_00711.moreauEnv_halfSq`,
  `Papers.arxiv_2203_00711.prox_halfSq`, `Papers.arxiv_2203_00711.gradMoreau_halfSq`.
- **Theorem 1 counterexample**: `Papers.arxiv_2203_00711.errataLam`,
`Papers.arxiv_2203_00711.errataLam_def`,
  `Papers.arxiv_2203_00711.errata1_theorem1_counterexample`.
- **Theorem 2(i) counterexample**: `Papers.arxiv_2203_00711.erratum2_theorem2_i_counterexample`.
- **Theorem 5 / Remark 1 / Section 4 Setting 1 counterexample**:
  `Papers.arxiv_2203_00711.erratum3_theorem5_remark1_counterexample`.

## Source correspondence

Anchored to `timescalingnonsmooth20220227.tex`
(`arXiv:2203.00711v1`):
- Section 1.4, Theorem 1 (lines 255–257): `errataLam`, `errata1_theorem1_counterexample`.
- Section 2, Theorem `\ref{Th_2}` item `\ref{i}` (line 322):
  `erratum2_theorem2_i_counterexample`.
- Section 3, Theorem `\ref{CT}` and Remark `\ref{remark1}` (lines 592–668) and Section 4,
  Setting 1 (line 798): `erratum3_theorem5_remark1_counterexample`.

## Formalization Notes

Documents concrete counterexamples on $\Phi(z) = z^2 / 2$ for the three statement discrepancies
above in `arXiv:2203.00711v1`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2203_00711

/-! ### 1. Shared Quadratic Potential Evaluations on `ℝ` -/

section QuadraticPotential

/-- Quadratic potential $\Phi(z) = z^2 / 2$ on $\mathbb{R}$ embedded into $\overline{\mathbb{R}}$.
-/
noncomputable def halfSq (z : ℝ) : EReal :=
  ((z ^ 2 / 2 : ℝ) : EReal)

/-- Definitional unfolding of `Papers.arxiv_2203_00711.halfSq`. -/
theorem halfSq_def (z : ℝ) : halfSq z = ((z ^ 2 / 2 : ℝ) : EReal) := rfl

private lemma halfSq_eq_half_norm_sq :
    halfSq = fun z : ℝ ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal) := by
  ext z
  rw [halfSq_def, Real.norm_eq_abs, sq_abs]

/-- `halfSq` is a proper potential on `ℝ`. -/
theorem isProperPotential_halfSq : VariationalAnalysis.IsProperPotential halfSq :=
  halfSq_eq_half_norm_sq ▸ (VariationalAnalysis.exists_nontrivial_moreauParameter_quadratic ℝ).1

/-- The real epigraph of `halfSq` is convex. -/
theorem convex_epigraph_halfSq : Convex ℝ {q : ℝ × ℝ | halfSq q.1 ≤ q.2} :=
  halfSq_eq_half_norm_sq ▸ (VariationalAnalysis.exists_nontrivial_moreauParameter_quadratic ℝ).2.1

/-- `halfSq` is lower semicontinuous on `ℝ`. -/
theorem lsc_halfSq : LowerSemicontinuous halfSq :=
  halfSq_eq_half_norm_sq ▸ (VariationalAnalysis.exists_nontrivial_moreauParameter_quadratic ℝ).2.2.1

/-- `0` is a global minimizer of `halfSq`. -/
theorem zero_mem_argminSet_halfSq : (0 : ℝ) ∈ argminSet halfSq :=
  mem_argminSet_iff.2 <|
    halfSq_eq_half_norm_sq ▸
      (VariationalAnalysis.exists_nontrivial_moreauParameter_quadratic ℝ).2.2.2.1

/-- The global minimizer set of `halfSq` is the singleton `{0}`. -/
theorem argminSet_halfSq_eq_singleton : argminSet halfSq = {0} := by
  ext z
  rw [mem_argminSet_iff, Set.mem_singleton_iff, isMinOn_univ_iff]
  constructor
  · intro hz
    have hle := hz 0
    rw [halfSq_def, halfSq_def, zero_pow two_ne_zero, zero_div,
      EReal.coe_le_coe_iff] at hle
    nlinarith [sq_nonneg z]
  · rintro rfl
    exact isMinOn_univ_iff.1 (mem_argminSet_iff.1 zero_mem_argminSet_halfSq)

/-- The optimal value of `halfSq` is `0`. -/
theorem optimalValue_halfSq : optimalValue halfSq = 0 := by
  rw [optimalValue_eq_toReal_of_mem_argminSet zero_mem_argminSet_halfSq, halfSq_def]
  simp

/-- Closed-form Moreau envelope of `halfSq`: for $r > 0$,
$\Phi_r(x) = \frac{x^2}{2(1 + r)}$. -/
theorem moreauEnv_halfSq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    moreauEnv halfSq r x = x ^ 2 / (2 * (1 + r)) := by
  rw [moreauEnv_def, halfSq_eq_half_norm_sq, TauCeti.moreauYosida_half_norm_sq,
    Real.coe_toNNReal _ hr.le, Real.norm_eq_abs, sq_abs, EReal.toReal_coe]

/-- Closed-form proximal operator of `halfSq`: for $r > 0$,
$\mathrm{prox}_{r\Phi}(x) = \frac{x}{1 + r}$. -/
theorem prox_halfSq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    prox halfSq r x = x / (1 + r) := by
  have heq : halfSq = fun z : ℝ ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z
    rw [halfSq_def, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [prox_def, heq, VariationalAnalysis.proximalOp_half_mul_norm_sq (Real.toNNReal_pos.2 hr) x,
    Real.coe_toNNReal _ hr.le, smul_eq_mul, inv_mul_eq_div]

/-- Closed-form Moreau envelope gradient of `halfSq`: for $r > 0$,
$\nabla \Phi_r(x) = \frac{x}{1 + r}$. -/
theorem gradMoreau_halfSq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    gradMoreau halfSq r x = x / (1 + r) := by
  rw [gradMoreau_eq_inv_smul_sub_prox isProperPotential_halfSq convex_epigraph_halfSq lsc_halfSq
    hr x, prox_halfSq hr x, smul_eq_mul]
  have hr_ne : r ≠ 0 := hr.ne'
  have hden : 1 + r ≠ 0 := by positivity
  field_simp [hr_ne, hden]
  ring

end QuadraticPotential

/-! ### 2. Witness 1: Differentiable Positive `lam` Without a Strong Solution -/

section Witness1

/-- Everywhere differentiable, uniformly positive schedule
$\lambda(t) = 2 + \frac{(t - 1)^2}{1 + (t - 1)^2} \sin\bigl(\frac{\pi}{2(t - 1)^2}\bigr)$ for
$t \neq 1$, with $\lambda(1) = 2$, whose derivative is not locally integrable near $t = 1$. -/
noncomputable def errataLam (t : ℝ) : ℝ :=
  if t = 1 then 2
  else 2 + ((t - 1) ^ 2 / (1 + (t - 1) ^ 2)) * Real.sin (Real.pi / (2 * (t - 1) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2203_00711.errataLam`. -/
theorem errataLam_def (t : ℝ) :
    errataLam t =
      if t = 1 then 2
      else 2 + ((t - 1) ^ 2 / (1 + (t - 1) ^ 2)) * Real.sin (Real.pi / (2 * (t - 1) ^ 2)) := rfl

private lemma errataLam_ge_one (t : ℝ) : 1 ≤ errataLam t := by
  rw [errataLam_def]
  split_ifs with h
  · norm_num
  · have hnum_nn : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
    have hden_pos : 0 < 1 + (t - 1) ^ 2 := by positivity
    have hfrac_le : (t - 1) ^ 2 / (1 + (t - 1) ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    have hfrac_nn : 0 ≤ (t - 1) ^ 2 / (1 + (t - 1) ^ 2) := div_nonneg hnum_nn hden_pos.le
    have hsin : -1 ≤ Real.sin (Real.pi / (2 * (t - 1) ^ 2)) := Real.neg_one_le_sin _
    have hprod : -1 ≤ ((t - 1) ^ 2 / (1 + (t - 1) ^ 2)) *
        Real.sin (Real.pi / (2 * (t - 1) ^ 2)) := by
      nlinarith
    linarith

private lemma errataLam_pos (t : ℝ) : 0 < errataLam t :=
  lt_of_lt_of_le zero_lt_one (errataLam_ge_one t)

private lemma differentiable_errataLam : Differentiable ℝ errataLam := by
  intro t
  by_cases ht : t = 1
  · subst ht
    have hlim : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹ • (errataLam s - errataLam 1)) (𝓝[≠] 1) (𝓝 0) := by
      have h_abs : Tendsto (fun s : ℝ ↦ |s - 1|) (𝓝[≠] 1) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ |s - 1|) := (continuous_id.sub continuous_const).abs
        simpa only [sub_self, abs_zero] using
          (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := ({(1 : ℝ)}ᶜ)))
      have hlam1 : errataLam 1 = 2 := by simp only [errataLam_def, ↓reduceIte]
      refine squeeze_zero_norm' ?_ h_abs
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
      rw [errataLam_def, ite_eq_right (fun h ↦ absurd h hs), hlam1, add_sub_cancel_left,
        smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, abs_mul]
      have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      have hsub_pos : 0 < |s - 1| := abs_pos.mpr hsub_ne
      have hden_ge : 1 ≤ 1 + (s - 1) ^ 2 := by linarith [sq_nonneg (s - 1)]
      have hfrac_le : |(s - 1) ^ 2 / (1 + (s - 1) ^ 2)| ≤ |s - 1| ^ 2 := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), sq_abs]
        exact div_le_self (sq_nonneg _) hden_ge
      calc
        |s - 1|⁻¹ * (|(s - 1) ^ 2 / (1 + (s - 1) ^ 2)| *
            |Real.sin (Real.pi / (2 * (s - 1) ^ 2))|)
            ≤ |s - 1|⁻¹ * (|s - 1| ^ 2 * 1) := by
              gcongr
              exact Real.abs_sin_le_one _
        _ = |s - 1| := by field_simp [hsub_pos.ne']
    exact (hasDerivAt_iff_tendsto_slope.mpr hlim).differentiableAt
  · let f : ℝ → ℝ := fun s ↦
      2 + ((s - 1) ^ 2 / (1 + (s - 1) ^ 2)) * Real.sin (Real.pi / (2 * (s - 1) ^ 2))
    have hsub_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    have hden1 : 1 + (t - 1) ^ 2 ≠ 0 := by positivity
    have hden2 : 2 * (t - 1) ^ 2 ≠ 0 := by positivity
    have hf_diff : DifferentiableAt ℝ f t := by
      have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ (s - 1) ^ 2) t :=
        ((differentiableAt_id.sub_const 1).pow 2)
      have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ 1 + (s - 1) ^ 2) t :=
        h1.const_add 1
      have h3 : DifferentiableAt ℝ (fun s : ℝ ↦ Real.pi / (2 * (s - 1) ^ 2)) t :=
        differentiableAt_const _ |>.div (h1.const_mul 2) hden2
      exact ((h1.div h2 hden1).mul h3.sin).const_add 2
    have hev : errataLam =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s (hs : s ≠ 1)
      rw [errataLam_def, ite_eq_right (fun h ↦ absurd h hs)]
    exact hf_diff.congr_of_eventuallyEq hev

private lemma errataLam_osc_u (k : ℕ) :
    let u : ℝ := 1 + 1 / Real.sqrt (4 * (k : ℝ) + 3)
    1 < u ∧ errataLam u = 2 - 1 / (4 * (k : ℝ) + 4) := by
  intro u
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have harg_pos : 0 < 4 * (k : ℝ) + 3 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * (k : ℝ) + 3) := Real.sqrt_pos.mpr harg_pos
  have hu_gt : 1 < u := by dsimp only [u]; linarith [div_pos zero_lt_one hsqrt_pos]
  have husub : (u - 1) ^ 2 = 1 / (4 * (k : ℝ) + 3) := by
    dsimp only [u]
    rw [add_sub_cancel_left, div_pow, one_pow, Real.sq_sqrt harg_pos.le]
  have hpi : Real.pi / (2 * (u - 1) ^ 2) =
      (3 * Real.pi / 2) + ((k : ℝ) * (2 * Real.pi)) := by
    rw [husub]
    field_simp [harg_pos.ne']
    ring
  have hsin : Real.sin (Real.pi / (2 * (u - 1) ^ 2)) = -1 := by
    rw [hpi, Real.sin_add_nat_mul_two_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hfrac : (u - 1) ^ 2 / (1 + (u - 1) ^ 2) = 1 / (4 * (k : ℝ) + 4) := by
    rw [husub]
    have h4 : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [harg_pos.ne', h4]
    ring
  refine ⟨hu_gt, ?_⟩
  rw [errataLam_def, ite_eq_right (fun h ↦ absurd h hu_gt.ne'), hfrac, hsin]
  ring

private lemma errataLam_osc_v (k : ℕ) :
    let v : ℝ := 1 + 1 / Real.sqrt (4 * (k : ℝ) + 1)
    1 < v ∧ errataLam v = 2 + 1 / (4 * (k : ℝ) + 2) := by
  intro v
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have harg_pos : 0 < 4 * (k : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * (k : ℝ) + 1) := Real.sqrt_pos.mpr harg_pos
  have hv_gt : 1 < v := by dsimp only [v]; linarith [div_pos zero_lt_one hsqrt_pos]
  have hvsub : (v - 1) ^ 2 = 1 / (4 * (k : ℝ) + 1) := by
    dsimp only [v]
    rw [add_sub_cancel_left, div_pow, one_pow, Real.sq_sqrt harg_pos.le]
  have hpi : Real.pi / (2 * (v - 1) ^ 2) =
      (Real.pi / 2) + ((k : ℝ) * (2 * Real.pi)) := by
    rw [hvsub]
    field_simp [harg_pos.ne']
    ring
  have hsin : Real.sin (Real.pi / (2 * (v - 1) ^ 2)) = 1 := by
    rw [hpi, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hfrac : (v - 1) ^ 2 / (1 + (v - 1) ^ 2) = 1 / (4 * (k : ℝ) + 2) := by
    rw [hvsub]
    have h2 : 4 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [harg_pos.ne', h2]
    ring
  refine ⟨hv_gt, ?_⟩
  rw [errataLam_def, ite_eq_right (fun h ↦ absurd h hv_gt.ne'), hfrac, hsin]
  ring

private lemma intervalIntegrable_deriv_errataLam_of_strongSol {x : ℝ → ℝ}
    (hx : IsStrongGlobalSolution halfSq 1 (fun _ ↦ 1) (fun _ ↦ 1) errataLam 1 1 0 x) :
    ∃ δ : ℝ, δ ∈ Set.Ioo 0 1 ∧ IntervalIntegrable (deriv errataLam) volume 1 (1 + δ) := by
  have hx1 : x 1 = 1 := hx.apply_init
  have hx_cont : ContinuousWithinAt x (Set.Ici 1) 1 := hx.continuousOn 1 le_rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp hx_cont (1 / 2) (by norm_num)
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hx_ge : ∀ t ∈ Set.Icc 1 (1 + δ), 1 / 2 ≤ x t := by
    intro t ht
    have hdist : dist t 1 < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have h1 : t - 1 ≤ δ := by linarith [ht.2]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    have hclose := hδ₀ ht.1 hdist
    rw [Real.dist_eq, hx1] at hclose
    linarith [(abs_lt.mp hclose).1]
  let v : ℝ → ℝ := derivWithin x (Set.Ici 1)
  let g : ℝ → ℝ := fun s ↦ gradMoreau halfSq (errataLam s) (x s)
  have hg_eq : g = fun s ↦ x s / (1 + errataLam s) := by
    ext s
    exact gradMoreau_halfSq (errataLam_pos s) (x s)
  have hlam_cont : ContinuousOn errataLam (Set.Icc 1 (1 + δ)) :=
    differentiable_errataLam.continuous.continuousOn
  have hx_cont_Icc : ContinuousOn x (Set.Icc 1 (1 + δ)) :=
    hx.continuousOn.mono Set.Icc_subset_Ici_self
  have hv_cont_Icc : ContinuousOn v (Set.Icc 1 (1 + δ)) :=
    hx.continuousOn_derivWithin.mono Set.Icc_subset_Ici_self
  have h1lam_ne : ∀ t ∈ Set.Icc 1 (1 + δ), 1 + errataLam t ≠ 0 := fun t _ ↦ by
    linarith [errataLam_ge_one t]
  have hx_ne : ∀ t ∈ Set.Icc 1 (1 + δ), x t ≠ 0 := fun t ht ↦ by linarith [hx_ge t ht]
  have hg_cont : ContinuousOn g (Set.Icc 1 (1 + δ)) := by
    rw [hg_eq]
    exact hx_cont_Icc.div (continuousOn_const.add hlam_cont) h1lam_ne
  have hdv_int : IntervalIntegrable (deriv v) volume 1 (1 + δ) :=
    hx.intervalIntegrable_deriv_derivWithin le_rfl (by linarith)
  have htv_int : IntervalIntegrable (fun t : ℝ ↦ (1 / t) * v t) volume 1 (1 + δ) := by
    have ht_cont : ContinuousOn (fun t : ℝ ↦ (1 / t) * v t) (Set.Icc 1 (1 + δ)) :=
      (continuousOn_const.div continuousOn_id fun t ht ↦ by
        change t ≠ 0; linarith [ht.1]).mul hv_cont_Icc
    exact (ht_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hg_int : IntervalIntegrable g volume 1 (1 + δ) :=
    (hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hdg_int : IntervalIntegrable (deriv g) volume 1 (1 + δ) := by
    have hrhs_int : IntervalIntegrable (fun t ↦ -(deriv v t + (1 / t) * v t + g t)) volume
        1 (1 + δ) :=
      ((hdv_int.add htv_int).add hg_int).neg
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc 1 (1 + δ)),
        -(deriv v t + (1 / t) * v t + g t) = deriv g t := by
      have hsub_ioc : Set.Ioc 1 (1 + δ) ⊆ Set.Ici (1 : ℝ) :=
        Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ici le_rfl)
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_ioc hx.ae_eq_zero
      refine hae_sub.mono fun t ht ↦ ?_
      simp only [smul_eq_mul] at ht
      dsimp only [v, g] at ht ⊢
      linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hrhs_int ⊢
    exact hrhs_int.congr_fun_ae hae
  have hcoeff1_int : IntervalIntegrable (fun t ↦ v t * (1 + errataLam t) / x t)
      volume 1 (1 + δ) := by
    have hc : ContinuousOn (fun t ↦ v t * (1 + errataLam t) / x t) (Set.Icc 1 (1 + δ)) :=
      (hv_cont_Icc.mul (continuousOn_const.add hlam_cont)).div hx_cont_Icc hx_ne
    exact (hc.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hcoeff2_cont : ContinuousOn (fun t ↦ (1 + errataLam t) ^ 2 / x t)
      (Set.uIcc 1 (1 + δ)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ((continuousOn_const.add hlam_cont).pow 2).div hx_cont_Icc hx_ne
  have hterm2_int : IntervalIntegrable (fun t ↦ ((1 + errataLam t) ^ 2 / x t) * deriv g t) volume
      1 (1 + δ) :=
    hdg_int.continuousOn_mul hcoeff2_cont
  have hdiff_int := hcoeff1_int.sub hterm2_int
  have hae_lam : ∀ᵐ t ∂volume.restrict (Set.Ioc 1 (1 + δ)),
      v t * (1 + errataLam t) / x t - ((1 + errataLam t) ^ 2 / x t) * deriv g t =
        deriv errataLam t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_Icc : t ∈ Set.Icc 1 (1 + δ) := Set.Ioc_subset_Icc_self ht
    have hdx : HasDerivAt x (v t) t := hx.hasDerivAt ht.1
    have hdl : HasDerivAt errataLam (deriv errataLam t) t := (differentiable_errataLam t).hasDerivAt
    have hden_ne : 1 + errataLam t ≠ 0 := h1lam_ne t ht_Icc
    have hx_t_ne : x t ≠ 0 := hx_ne t ht_Icc
    have hdg_t : HasDerivAt g
        ((v t * (1 + errataLam t) - x t * deriv errataLam t) / (1 + errataLam t) ^ 2) t := by
      rw [hg_eq]
      exact hdx.div (hdl.const_add 1) hden_ne
    rw [hdg_t.deriv]
    field_simp [hden_ne, hx_t_ne]
    ring
  refine ⟨δ, ⟨hδ_pos, hδ_lt_one⟩, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hdiff_int ⊢
  exact hdiff_int.congr_fun_ae hae_lam

private lemma errataLam_not_intervalIntegrable {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hlam_int : IntervalIntegrable (deriv errataLam) volume 1 (1 + δ)) : False := by
  let u : ℕ → ℝ := fun k ↦ 1 + 1 / Real.sqrt (4 * (k : ℝ) + 3)
  let v : ℕ → ℝ := fun k ↦ 1 + 1 / Real.sqrt (4 * (k : ℝ) + 1)
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / δ ^ 2)
  have hv_le : ∀ k : ℕ, K ≤ k → v k ≤ 1 + δ := by
    intro k hk
    have hk_r : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have h4k : 1 / δ ^ 2 ≤ 4 * (k : ℝ) + 1 := by linarith
    have hsq_le : (1 / Real.sqrt (4 * (k : ℝ) + 1)) ^ 2 ≤ δ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr <| by
        calc
          1 = δ ^ 2 * (1 / δ ^ 2) := by field_simp [hδ.1.ne']
          _ ≤ δ ^ 2 * (4 * (k : ℝ) + 1) := mul_le_mul_of_nonneg_left h4k (sq_nonneg δ)
    have hdiv_le : 1 / Real.sqrt (4 * (k : ℝ) + 1) ≤ δ := le_of_sq_le_sq hsq_le hδ.1.le
    dsimp only [v]; linarith
  have hchain : ∀ k : ℕ, 1 < v (k + 1) ∧ v (k + 1) ≤ u k ∧ u k ≤ v k := by
    intro k
    have h1 : (4 * (k : ℝ) + 1) < 4 * (k : ℝ) + 3 := by linarith
    have h2 : 4 * (k : ℝ) + 3 < 4 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hd1 : 1 / Real.sqrt (4 * (k : ℝ) + 3) ≤ 1 / Real.sqrt (4 * (k : ℝ) + 1) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_lt_sqrt (by positivity) h1).le
    have hd2 : 1 / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / Real.sqrt (4 * (k : ℝ) + 3) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_lt_sqrt (by positivity) h2).le
    exact ⟨(errataLam_osc_v (k + 1)).1, by dsimp only [v, u]; linarith,
      by dsimp only [u, v]; linarith⟩
  have hanti : Antitone v := antitone_nat_of_succ_le fun m ↦ (hchain m).2.1.trans (hchain m).2.2
  have hsub_icc : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → b ≤ 1 + δ →
      Set.uIcc a b ⊆ Set.uIcc 1 (1 + δ) := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith [hδ.1])]
    exact Set.Icc_subset_Icc ha hb
  have hnorm_int : IntervalIntegrable (fun t ↦ |deriv errataLam t|) volume 1 (1 + δ) :=
    hlam_int.norm
  have hstep : ∀ k : ℕ, K ≤ k →
      1 / (8 * ((k : ℝ) + 1)) ≤ ∫ t in v (k + 1)..v k, |deriv errataLam t| := by
    intro k hk
    obtain ⟨hvk1_gt, hvk1_le, huk_le⟩ := hchain k
    have hvk_le : v k ≤ 1 + δ := hv_le k hk
    have hsub_ukvk := hsub_icc (errataLam_osc_u k).1.le huk_le hvk_le
    have hsub_vk1uk := hsub_icc hvk1_gt.le hvk1_le (huk_le.trans hvk_le)
    have hftc : ∫ t in u k..v k, deriv errataLam t = errataLam (v k) - errataLam (u k) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (differentiable_errataLam t).hasDerivAt) (hlam_int.mono_set hsub_ukvk)
    have hosc_lb : 1 / (8 * ((k : ℝ) + 1)) ≤ |errataLam (v k) - errataLam (u k)| := by
      rw [(errataLam_osc_v k).2, (errataLam_osc_u k).2]
      have hpos1 : 0 < 4 * (k : ℝ) + 2 := by positivity
      have hpos2 : 0 < 4 * (k : ℝ) + 4 := by positivity
      have hdiff : (2 + 1 / (4 * (k : ℝ) + 2)) - (2 - 1 / (4 * (k : ℝ) + 4)) =
          1 / (4 * (k : ℝ) + 2) + 1 / (4 * (k : ℝ) + 4) := by ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      have hle2 : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / (4 * (k : ℝ) + 4) :=
        one_div_le_one_div_of_le hpos2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [div_nonneg zero_le_one hpos1.le]
    have hle_int_ukvk : |errataLam (v k) - errataLam (u k)| ≤
        ∫ t in u k..v k, |deriv errataLam t| := by
      rw [← hftc, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm huk_le
    have hnonneg_vk1uk : 0 ≤ ∫ t in v (k + 1)..u k, |deriv errataLam t| :=
      intervalIntegral.integral_nonneg hvk1_le fun _ _ ↦ abs_nonneg _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hnorm_int.mono_set hsub_vk1uk) (hnorm_int.mono_set hsub_ukvk)
    linarith
  have hsum_le : ∀ N : ℕ,
      (∑ k ∈ Finset.Ico K (K + N), (1 : ℝ) / (8 * ((k : ℝ) + 1))) ≤
        ∫ t in 1..(1 + δ), |deriv errataLam t| := by
    intro N
    have htele : (∑ k ∈ Finset.Ico K (K + N), ∫ t in v (k + 1)..v k, |deriv errataLam t|) =
        ∫ t in v (K + N)..v K, |deriv errataLam t| := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [show K + (n + 1) = (K + n) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih]
        have hsub1 := hsub_icc (errataLam_osc_v ((K + n) + 1)).1.le
          ((hchain (K + n)).2.1.trans (hchain (K + n)).2.2) (hv_le (K + n) (by omega))
        have hsub2 := hsub_icc (errataLam_osc_v (K + n)).1.le (hanti (by omega)) (hv_le K le_rfl)
        rw [add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hnorm_int.mono_set hsub1) (hnorm_int.mono_set hsub2)
    have hmono_sum : (∑ k ∈ Finset.Ico K (K + N), (1 : ℝ) / (8 * ((k : ℝ) + 1))) ≤
        ∑ k ∈ Finset.Ico K (K + N), ∫ t in v (k + 1)..v k, |deriv errataLam t| :=
      Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1
    have h_le_full : ∫ t in v (K + N)..v K, |deriv errataLam t| ≤
        ∫ t in 1..(1 + δ), |deriv errataLam t| := by
      have hvKN_le : v (K + N) ≤ v K := hanti (by omega)
      have hvKN_ge1 : 1 ≤ v (K + N) := (errataLam_osc_v _).1.le
      have hvK_le : v K ≤ 1 + δ := hv_le K le_rfl
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hnorm_int.mono_set (hsub_icc le_rfl hvKN_ge1 (hvKN_le.trans hvK_le)))
        (hnorm_int.mono_set (hsub_icc hvKN_ge1 hvKN_le hvK_le))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hnorm_int.mono_set (hsub_icc le_rfl (hvKN_ge1.trans hvKN_le) hvK_le))
        (hnorm_int.mono_set (hsub_icc (hvKN_ge1.trans hvKN_le) hvK_le le_rfl))
      have hnn1 : 0 ≤ ∫ t in 1..v (K + N), |deriv errataLam t| :=
        intervalIntegral.integral_nonneg hvKN_ge1 fun _ _ ↦ abs_nonneg _
      have hnn3 : 0 ≤ ∫ t in v K..(1 + δ), |deriv errataLam t| :=
        intervalIntegral.integral_nonneg hvK_le fun _ _ ↦ abs_nonneg _
      linarith
    exact hmono_sum.trans (htele ▸ h_le_full)
  let B : ℝ := (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) +
    8 * ∫ t in 1..(1 + δ), |deriv errataLam t|
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop B)
  have hle_M := hM (max M K) (le_max_left M K)
  set N : ℕ := max M K - K
  have hKN : K + N = max M K := Nat.add_sub_cancel' (le_max_right M K)
  have hsplit_sum : (∑ k ∈ Finset.range (K + N), (1 : ℝ) / ((k : ℝ) + 1)) =
      (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) +
        ∑ k ∈ Finset.Ico K (K + N), (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right K N)]
  have hscale_Ico : (∑ k ∈ Finset.Ico K (K + N), (1 : ℝ) / ((k : ℝ) + 1)) =
      8 * ∑ k ∈ Finset.Ico K (K + N), (1 : ℝ) / (8 * ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
  rw [← hKN, hsplit_sum, hscale_Ico] at hle_M
  exact lt_irrefl B (lt_of_lt_of_le hle_M (by dsimp only [B]; linarith [hsum_le N]))

/-- **Well-posedness counterexample for merely differentiable $\lambda$**:
for $\Phi(z) = z^2 / 2$ on $\mathbb{R}$, $t_0 = 1$, $\alpha = 1$, $\beta \equiv 1$,
$b \equiv 1$, and `lam = errataLam`, $\beta$ and $b$ are smooth and strictly positive,
`errataLam` is everywhere differentiable on $\mathbb{R}$ with `1 ≤ errataLam t`, and the `(x, z)`
first-order system admits a unique global ODE solution from `(1, 0)`, yet no strong
$W^{2,1}_{\mathrm{loc}}([1, \infty); \mathbb{R})$ solution exists. -/
theorem errata1_theorem1_counterexample :
    let t₀ : ℝ := 1
    let α : ℝ := 1
    let β : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun _ ↦ 1
    0 < t₀ ∧ 1 ≤ α ∧
      ContDiff ℝ ⊤ β ∧ (∀ t : ℝ, 0 < β t) ∧
      ContDiff ℝ ⊤ b ∧ (∀ t : ℝ, 0 < b t) ∧
      Differentiable ℝ errataLam ∧ (∀ t : ℝ, 1 ≤ errataLam t) ∧
      (∃ p : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIciOn t₀ (xzField halfSq α β b errataLam t₀)
          (xzInit halfSq β errataLam t₀ 1 0) p ∧
        ∀ q : ℝ → ℝ × ℝ,
          ODE.IsGlobalODESolutionIciOn t₀ (xzField halfSq α β b errataLam t₀)
            (xzInit halfSq β errataLam t₀ 1 0) q →
          Set.EqOn q p (Set.Ici t₀)) ∧
      ¬ ∃ x : ℝ → ℝ, IsStrongGlobalSolution halfSq α β b errataLam t₀ 1 0 x := by
  intro t₀ α β b
  have hβ_cont : ContinuousOn β (Set.Ici t₀) := continuousOn_const
  have hβ'_cont : ContinuousOn (derivWithin β (Set.Ici t₀)) (Set.Ici t₀) := by
    have h0 : ∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t = 0 := fun t ht ↦
      (hasDerivWithinAt_const t (Set.Ici t₀) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici t₀ t ht)
    exact continuousOn_const.congr h0
  have hxz := existsUnique_xz_ode isProperPotential_halfSq convex_epigraph_halfSq lsc_halfSq
    (α := α) zero_lt_one hβ_cont hβ'_cont (continuousOn_const : ContinuousOn b (Set.Ici t₀))
    differentiable_errataLam.continuous.continuousOn (fun t _ ↦ errataLam_pos t) 1 0
  refine ⟨zero_lt_one, le_rfl, contDiff_const, fun _ ↦ zero_lt_one, contDiff_const,
    fun _ ↦ zero_lt_one, differentiable_errataLam, errataLam_ge_one, hxz, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨δ, hδ, hlam_int⟩ := intervalIntegrable_deriv_errataLam_of_strongSol hx
  exact errataLam_not_intervalIntegrable hδ hlam_int

end Witness1

/-! ### 3. Shared First-Order System Helper for `β ≡ 0`, `α = 4`, `lam ≡ 1` on `ℝ` -/

section ScalarBetaZeroHelper

private lemma exists_xyZero_halfSq_sol {b : ℝ → ℝ} (hb_cont : ContinuousOn b (Set.Ici (1 : ℝ))) :
    ∃ x : ℝ → ℝ,
      IsStrongGlobalSolution halfSq 4 (fun _ ↦ 0) b (fun _ ↦ 1) 1 1 0 x ∧
      ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivWithinAt (derivWithin x (Set.Ici 1))
          (-(4 / t) * derivWithin x (Set.Ici 1) t - (1 / 2) * b t * x t) (Set.Ici 1) t := by
  obtain ⟨x, hx, -⟩ := existsUnique_strongSolution_of_beta_eq_zero isProperPotential_halfSq
    convex_epigraph_halfSq lsc_halfSq 4 zero_lt_one (fun _ _ ↦ rfl) hb_cont continuousOn_const
    (fun _ _ ↦ zero_lt_one) 1 0
  obtain ⟨y, hp⟩ := (isStrongGlobalSolution_iff_exists_xyZero isProperPotential_halfSq
    convex_epigraph_halfSq lsc_halfSq zero_lt_one (fun _ _ ↦ rfl) hb_cont continuousOn_const
    (fun _ _ ↦ zero_lt_one) 1 0 x).mp hx
  have hy_eq : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin x (Set.Ici 1) s = y s := by
    intro s hs
    have hdx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp.hasDerivWithinAt hs)
    rw [xyZeroField_def] at hdx
    exact hdx.derivWithin (uniqueDiffOn_Ici 1 s hs)
  refine ⟨x, hx, fun t ht ↦ ?_⟩
  have hdy : HasDerivWithinAt y
      (-((4 / t) • y t + b t • gradMoreau halfSq 1 (x t))) (Set.Ici 1) t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hp.hasDerivWithinAt ht)
    rwa [xyZeroField_def] at h
  rw [gradMoreau_halfSq zero_lt_one (x t)] at hdy
  refine (hdy.congr (fun s hs ↦ hy_eq s hs) (hy_eq t ht)).congr_deriv ?_
  rw [hy_eq t ht, smul_eq_mul, smul_eq_mul]
  ring

end ScalarBetaZeroHelper

/-! ### 4. Witness 2: Non-Antitone Energy `E₀` under `\eqref{tbbeta}`, `\eqref{As_1}`,
`\eqref{As_2}` -/

section Witness2

/-- **Energy-monotonicity counterexample at $c = 0 < \alpha - 1$**:
for $\Phi(z) = z^2 / 2$ on $\mathbb{R}$, $t_0 = 1$, $\alpha = 4$, $\beta \equiv 0$, $b \equiv 1$,
$\lambda \equiv 1$, $z = 0 \in \arg\min \Phi$, $c = 0 \in [0, \alpha - 1]$, and $(x_0, u_0) =
(1, 0)$, all positivity and differential growth assumptions on $w$, $\beta$, $b$, and $\lambda$
(with $\varepsilon = 1 \in (0, \alpha - 1)$) hold, yet the unique strong global solution satisfies
`derivWithin E₀ (Set.Ici 1) 1 = 1 / 2 > 0`, `E₀` is not antitone on `[1, ∞)`, and `0 < deriv E₀ t`
at some `t > 1`. -/
theorem erratum2_theorem2_i_counterexample :
    let t₀ : ℝ := 1
    let α : ℝ := 4
    let β : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ := 0
    let c : ℝ := 0
    0 < t₀ ∧ 1 < α ∧ c ∈ Set.Icc 0 (α - 1) ∧ z ∈ argminSet halfSq ∧
      ContDiff ℝ ⊤ β ∧ (∀ t ∈ Set.Ici t₀, 0 ≤ β t) ∧ MonotoneOn β (Set.Ici t₀) ∧
      ContDiff ℝ ⊤ b ∧ (∀ t ∈ Set.Ici t₀, 0 < b t) ∧
      ContDiff ℝ ⊤ lam ∧ (∀ t ∈ Set.Ici t₀, 0 < lam t) ∧ MonotoneOn lam (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t + β t / t < b t) ∧
      (∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) ∧
      (∀ t ∈ Set.Ici t₀, 0 ≤ (α - 3) * wFun β b t₀ t -
        t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) ∧
      ((1 : ℝ) ∈ Set.Ioo 0 (α - 1) ∧
        ∀ t ∈ Set.Ici t₀, (1 : ℝ) * b t ≤
          (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) ∧
      ∃ x : ℝ → ℝ,
        IsStrongGlobalSolution halfSq α β b lam t₀ 1 0 x ∧
        derivWithin (energy halfSq α β b lam t₀ z c x) (Set.Ici t₀) t₀ = 1 / 2 ∧
        ¬ AntitoneOn (energy halfSq α β b lam t₀ z c x) (Set.Ici t₀) ∧
        ∃ t ∈ Set.Ioi t₀, 0 < deriv (energy halfSq α β b lam t₀ z c x) t := by
  intro t₀ α β b lam z c
  have hβ_deriv : ∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Set.Ici t₀) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hw_eq : ∀ t ∈ Set.Ici t₀, wFun β b t₀ t = 1 := fun t ht ↦
    wFun_eq_of_beta_eq_zero ht fun _ _ ↦ rfl
  have hw_deriv : ∀ t ∈ Set.Ici t₀, derivWithin (wFun β b t₀) (Set.Ici t₀) t = 0 := fun t ht ↦ by
    have hd := (hasDerivWithinAt_const t (Set.Ici t₀) (1 : ℝ)).congr hw_eq (hw_eq t ht)
    exact hd.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  refine ⟨zero_lt_one, by norm_num, by norm_num, zero_mem_argminSet_halfSq,
    contDiff_const, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    contDiff_const, fun _ _ ↦ zero_lt_one,
    contDiff_const, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl,
    fun t ht ↦ by rw [hβ_deriv t ht]; norm_num,
    fun t ht ↦ by rw [hw_eq t ht]; norm_num,
    fun t ht ↦ by rw [hw_eq t ht, hw_deriv t ht]; norm_num,
    ⟨by norm_num, fun t ht ↦ by rw [hw_eq t ht, hw_deriv t ht]; norm_num⟩, ?_⟩
  obtain ⟨x, hx, hv_deriv⟩ := exists_xyZero_halfSq_sol (b := b) continuousOn_const
  let v : ℝ → ℝ := derivWithin x (Set.Ici t₀)
  let E : ℝ → ℝ := energy halfSq α β b lam t₀ z c x
  have hE_eq : ∀ t ∈ Set.Ici t₀, E t = (t ^ 2 / 4) * x t ^ 2 + (1 / 2 : ℝ) * (t * v t) ^ 2 := by
    intro t ht
    dsimp only [E, v]
    rw [energy_def, hw_eq t ht, moreauEnv_halfSq zero_lt_one (x t), optimalValue_halfSq]
    simp only [β, lam, z, c, t₀, α, mul_zero, add_zero, sub_zero,
      Real.norm_eq_abs, sq_abs, smul_eq_mul]
    ring
  have hE_deriv : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt E ((t / 2) * x t ^ 2 - 3 * t * v t ^ 2) (Set.Ici t₀) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have ht2_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) (Set.Ici t₀) t := by
      have h := ((hasDerivAt_pow 2 t).div_const 4).hasDerivWithinAt (s := Set.Ici t₀)
      refine h.congr_deriv ?_
      ring
    have hx_d : HasDerivWithinAt x (v t) (Set.Ici t₀) t := hx.hasDerivWithinAt ht
    have hx2_d : HasDerivWithinAt (fun s ↦ x s ^ 2) (2 * x t * v t) (Set.Ici t₀) t := by
      refine (hx_d.pow 2).congr_deriv ?_
      ring
    have h1_d := ht2_d.mul hx2_d
    have htv_d : HasDerivWithinAt (fun s ↦ s * v s) (-3 * v t - (t / 2) * x t) (Set.Ici t₀) t := by
      have hid := (hasDerivAt_id t).hasDerivWithinAt (s := Set.Ici t₀)
      have hv_t := hv_deriv t ht
      refine (hid.mul hv_t).congr_deriv ?_
      change 1 * v t + t * (-(4 / t) * v t - 1 / 2 * b t * x t) = -3 * v t - t / 2 * x t
      dsimp only [b]
      field_simp [ht_ne]
      ring
    have h2_d := ((htv_d.pow 2).const_mul (1 / 2 : ℝ))
    have hsum_d := (h1_d.add h2_d).congr hE_eq (hE_eq t ht)
    refine hsum_d.congr_deriv ?_
    ring
  have hE_deriv1 : HasDerivWithinAt E (1 / 2) (Set.Ici t₀) t₀ := by
    have h1 := hE_deriv t₀ le_rfl
    dsimp only [v, t₀] at h1 ⊢
    rw [hx.apply_init, hx.derivWithin_init] at h1
    simpa using h1
  have hdw1 : derivWithin E (Set.Ici t₀) t₀ = 1 / 2 :=
    hE_deriv1.derivWithin (uniqueDiffOn_Ici t₀ t₀ le_rfl)
  have hnot_anti : ¬ AntitoneOn E (Set.Ici t₀) := by
    intro hanti
    have hslope : Tendsto (fun t : ℝ ↦ (t - t₀)⁻¹ * (E t - E t₀)) (𝓝[>] t₀) (𝓝 (1 / 2)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hE_deriv1
      refine (h1.mono_left (nhdsWithin_mono t₀
        (fun t (ht : t ∈ Set.Ioi t₀) ↦ ⟨ht.le, ht.ne'⟩))).congr fun t ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    have hle0 : ∀ᶠ t in 𝓝[>] t₀, (t - t₀)⁻¹ * (E t - E t₀) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ < t)
      have hEt : E t ≤ E t₀ := hanti le_rfl ht.le ht.le
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (sub_nonneg.2 ht.le)) (sub_nonpos.2 hEt)
    have hbad : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto hslope hle0
    norm_num at hbad
  have hpos_interior : ∃ t ∈ Set.Ioi t₀, 0 < deriv E t := by
    let g : ℝ → ℝ := fun t ↦ (t / 2) * x t ^ 2 - 3 * t * v t ^ 2
    have hg_cont : ContinuousWithinAt g (Set.Ici t₀) t₀ :=
      (((continuousOn_id.div_const 2).mul (hx.continuousOn.pow 2)).sub
        ((continuousOn_const.mul continuousOn_id).mul
          (hx.continuousOn_derivWithin.pow 2))) t₀ le_rfl
    have hg1 : g t₀ = 1 / 2 := by
      dsimp only [g, v, t₀]
      rw [hx.apply_init, hx.derivWithin_init]
      norm_num
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hg_cont (1 / 4) (by norm_num)
    set t : ℝ := t₀ + min (δ / 2) 1
    have ht_gt : t₀ < t := by
      have hm : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) zero_lt_one
      dsimp only [t]
      linarith
    have ht_dist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
      dsimp only [t]
      linarith [min_le_left (δ / 2) 1]
    have hclose := hδ ht_gt.le ht_dist
    rw [Real.dist_eq, hg1] at hclose
    have hg_pos : 0 < g t := by linarith [(abs_lt.mp hclose).1]
    have hd_at : HasDerivAt E (g t) t := (hE_deriv t ht_gt.le).hasDerivAt (Ici_mem_nhds ht_gt)
    exact ⟨t, ht_gt, hd_at.deriv ▸ hg_pos⟩
  exact ⟨x, hx, hdw1, hnot_anti, hpos_interior⟩

end Witness2

/-! ### 5. Witness 3: Non-Minimizing Trajectory for `β ≡ 0`, `b(t) = t^{-3}`, `lam ≡ 1` -/

section Witness3

private lemma erratum3_sol_gt_half {x : ℝ → ℝ}
    (hx : IsStrongGlobalSolution halfSq 4 (fun _ ↦ 0) (fun t ↦ t ^ (-3 : ℝ)) (fun _ ↦ 1) 1 1 0 x)
    (hv_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivWithinAt (derivWithin x (Set.Ici 1))
        (-(4 / t) * derivWithin x (Set.Ici 1) t - (1 / 2) * t ^ (-3 : ℝ) * x t)
        (Set.Ici 1) t) :
    ∀ t ∈ Set.Ici (1 : ℝ), (1 / 2 : ℝ) < x t := by
  let v : ℝ → ℝ := derivWithin x (Set.Ici 1)
  intro T hT
  by_contra hle_half
  push Not at hle_half
  let S : Set ℝ := {t ∈ Set.Icc 1 T | x t ≤ 1 / 2}
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hle_half⟩
  have hS_bdd : BddBelow S := ⟨1, fun _ ht ↦ ht.1.1⟩
  have hx_Icc : ContinuousOn x (Set.Icc 1 T) := hx.continuousOn.mono Set.Icc_subset_Ici_self
  have hS_closed : IsClosed S := hx_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set T₁ : ℝ := sInf S
  have hT₁_mem : T₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have h1_le_T₁ : 1 ≤ T₁ := hT₁_mem.1.1
  have hT₁_le_T : T₁ ≤ T := hT₁_mem.1.2
  have hx_T₁_le : x T₁ ≤ 1 / 2 := hT₁_mem.2
  have h1_lt_T₁ : 1 < T₁ := lt_of_le_of_ne h1_le_T₁ fun h1 ↦ by
    rw [← h1, hx.apply_init] at hx_T₁_le; norm_num at hx_T₁_le
  have hx_ge_Ico : ∀ t ∈ Set.Ico 1 T₁, 1 / 2 < x t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hT₁_le_T⟩, hle⟩)
  have hx_ge_Icc : ∀ t ∈ Set.Icc 1 T₁, 1 / 2 ≤ x t := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hx_ge_Ico t ⟨ht.1, hlt⟩).le
    · have hmem_nhds : Set.Ici (1 : ℝ) ∈ 𝓝[<] T₁ :=
        mem_of_superset (Ioo_mem_nhdsLT h1_lt_T₁) fun _ hs ↦ hs.1.le
      have hlim : Tendsto x (𝓝[<] T₁) (𝓝 (x T₁)) :=
        (hx.continuousOn T₁ h1_le_T₁).tendsto.mono_left (nhdsWithin_le_iff.2 hmem_nhds)
      exact ge_of_tendsto hlim
        (mem_of_superset (Ioo_mem_nhdsLT h1_lt_T₁) fun s hs ↦ (hx_ge_Ico s ⟨hs.1.le, hs.2⟩).le)
  have ht4v_deriv : ∀ t ∈ Set.Icc 1 T₁,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ 4 * v s) (-(t / 2) * x t) (Set.Icc 1 T₁) t := by
    intro t ht
    have ht_p : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have ht_ne : t ≠ 0 := ht_p.ne'
    have ht4_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) (Set.Icc 1 T₁) t := by
      simpa using (hasDerivAt_pow 4 t).hasDerivWithinAt (s := Set.Icc 1 T₁)
    have hv_d := (hv_deriv t (Set.Icc_subset_Ici_self ht)).mono
      (Set.Icc_subset_Ici_self : Set.Icc (1 : ℝ) T₁ ⊆ Set.Ici 1)
    refine (ht4_d.mul hv_d).congr_deriv ?_
    have hb_eq : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by rw [Real.rpow_neg ht_p.le]; norm_cast
    change 4 * t ^ 3 * v t + t ^ 4 * (-(4 / t) * v t - 1 / 2 * t ^ (-3 : ℝ) * x t) =
      -(t / 2) * x t
    rw [hb_eq]; field_simp [ht_ne]; ring
  have ht4v_cont : ContinuousOn (fun s : ℝ ↦ s ^ 4 * v s) (Set.Icc 1 T₁) :=
    (continuousOn_pow 4).mul (hx.continuousOn_derivWithin.mono Set.Icc_subset_Ici_self)
  have ht4v_anti : AntitoneOn (fun s : ℝ ↦ s ^ 4 * v s) (Set.Icc 1 T₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 T₁) ht4v_cont
      (fun t ht ↦ (ht4v_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc 1 T₁ := interior_subset ht
    nlinarith [zero_le_one.trans ht_mem.1, hx_ge_Icc t ht_mem]
  have hv_nonpos : ∀ t ∈ Set.Icc 1 T₁, v t ≤ 0 := fun t ht ↦ by
    have hle := ht4v_anti ⟨le_rfl, h1_le_T₁⟩ ht ht.1
    have h0 : (1 : ℝ) ^ 4 * v 1 = 0 := by dsimp only [v]; rw [hx.derivWithin_init, mul_zero]
    dsimp only at hle; rw [h0] at hle
    exact nonpos_of_mul_nonpos_right hle (pow_pos (lt_of_lt_of_le zero_lt_one ht.1) 4)
  have hx_anti : AntitoneOn x (Set.Icc 1 T₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 T₁)
      (hx_Icc.mono (Set.Icc_subset_Icc_right hT₁_le_T))
      (fun t ht ↦ (hx.hasDerivWithinAt (Set.Icc_subset_Ici_self (interior_subset ht))).mono
        (interior_subset.trans Set.Icc_subset_Ici_self))
      fun t ht ↦ hv_nonpos t (interior_subset ht)
  have hx_le_one : ∀ t ∈ Set.Icc 1 T₁, x t ≤ 1 := fun t ht ↦ by
    have hle := hx_anti ⟨le_rfl, h1_le_T₁⟩ ht ht.1
    rwa [hx.apply_init] at hle
  let h : ℝ → ℝ := fun s ↦ s ^ 4 * v s + s ^ 2 / 4
  have hh_deriv : ∀ t ∈ Set.Icc 1 T₁,
      HasDerivWithinAt h ((t / 2) * (1 - x t)) (Set.Icc 1 T₁) t := fun t ht ↦ by
    have ht2_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) (Set.Icc 1 T₁) t :=
      (((hasDerivAt_pow 2 t).div_const 4).hasDerivWithinAt (s := Set.Icc 1 T₁)).congr_deriv
        (by ring)
    exact ((ht4v_deriv t ht).add ht2_d).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Set.Icc 1 T₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 T₁)
      (ht4v_cont.add ((continuousOn_pow 2).div_const 4))
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc 1 T₁ := interior_subset ht
    have ht_nn : 0 ≤ t := zero_le_one.trans ht_mem.1
    have h1x : 0 ≤ 1 - x t := sub_nonneg.mpr (hx_le_one t ht_mem)
    positivity
  have hv_lb : ∀ t ∈ Set.Icc 1 T₁, 0 ≤ v t + 1 / (4 * t ^ 2) := fun t ht ↦ by
    have ht_p : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hle := hh_mono ⟨le_rfl, h1_le_T₁⟩ ht ht.1
    have h1 : h 1 = 1 / 4 := by dsimp only [h, v]; rw [hx.derivWithin_init]; norm_num
    rw [h1] at hle
    have hpos_h : 0 ≤ h t := by linarith
    have hfac : h t = t ^ 4 * (v t + 1 / (4 * t ^ 2)) := by dsimp only [h]; field_simp [ht_p.ne']
    rw [hfac] at hpos_h
    exact nonneg_of_mul_nonneg_right hpos_h (pow_pos ht_p 4)
  let k : ℝ → ℝ := fun s ↦ x s - 1 / (4 * s)
  have hk_cont : ContinuousOn k (Set.Icc 1 T₁) :=
    (hx_Icc.mono (Set.Icc_subset_Icc_right hT₁_le_T)).sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ by change (4 : ℝ) * t ≠ 0; linarith [ht.1])
  have hk_deriv : ∀ t ∈ Set.Icc 1 T₁,
      HasDerivWithinAt k (v t + 1 / (4 * t ^ 2)) (Set.Icc 1 T₁) t := fun t ht ↦ by
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hraw : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s⁻¹) ((1 / 4 : ℝ) * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht_ne).const_mul (1 / 4 : ℝ)
    have hrec_d : HasDerivAt (fun s : ℝ ↦ 1 / (4 * s)) (-(1 / (4 * t ^ 2))) t :=
      (hraw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
    have hx_d := (hx.hasDerivWithinAt (Set.Icc_subset_Ici_self ht)).mono
      (Set.Icc_subset_Ici_self : Set.Icc (1 : ℝ) T₁ ⊆ Set.Ici 1)
    exact (hx_d.sub hrec_d.hasDerivWithinAt).congr_deriv (by ring)
  have hk_mono : MonotoneOn k (Set.Icc 1 T₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 T₁) hk_cont
      (fun t ht ↦ (hk_deriv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ hv_lb t (interior_subset ht)
  have hk_le := hk_mono ⟨le_rfl, h1_le_T₁⟩ ⟨h1_le_T₁, le_rfl⟩ h1_le_T₁
  have hk1 : k 1 = 3 / 4 := by dsimp only [k]; rw [hx.apply_init]; norm_num
  rw [hk1] at hk_le
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one h1_le_T₁
  have hinv_pos : 0 < 1 / (4 * T₁) := by positivity
  dsimp only [k] at hk_le; linarith

/-- **Trajectory-convergence and objective-minimization counterexample for $\beta \equiv 0$**:
for $\Phi(z) = z^2 / 2$ on $\mathbb{R}$, $t_0 = 1$, $\alpha = 4$, $\beta \equiv 0$,
$b(t) = t^{-3}$, $\lambda \equiv 1$, and $(x_0, u_0) = (1, 0)$ (corresponding to polynomial
exponents $n = -3 < \alpha - 3 = 1$ and $l = 0 \in [0, 1]$), all standing growth, monotonicity,
and integrability hypotheses hold, yet the unique strong global solution satisfies $x(t) > 1/2$
for all $t \ge 1$, neither converging weakly to $\arg\min \Phi = \{0\}$ nor minimizing
$\Phi(\mathrm{prox}_{\lambda(t)\Phi}(x(t)))$. -/
theorem erratum3_theorem5_remark1_counterexample :
    let t₀ : ℝ := 1
    let α : ℝ := 4
    let β : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ → ℝ := fun t ↦ t ^ (-3 : ℝ)
    let lam : ℝ → ℝ := fun _ ↦ 1
    let n : ℝ := -3
    let l : ℝ := 0
    0 < t₀ ∧ 1 < α ∧
      (∀ t ∈ Set.Ici t₀, 0 ≤ β t) ∧ MonotoneOn β (Set.Ici t₀) ∧ DifferentiableOn ℝ β (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, 0 < lam t) ∧ MonotoneOn lam (Set.Ici t₀) ∧
        DifferentiableOn ℝ lam (Set.Ici t₀) ∧
      ContinuousOn b (Set.Ici t₀) ∧ DifferentiableOn ℝ b (Set.Ici t₀) ∧
        (∀ t ∈ Set.Ici t₀, 0 < b t) ∧
      (∀ t ∈ Set.Ici t₀, 0 < wFun β b t₀ t) ∧
      ((1 : ℝ) ∈ Set.Ioo 0 (α - 1) ∧
        ∀ t ∈ Set.Ici t₀, (1 : ℝ) * b t ≤
          (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t) ∧
      Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0) ∧
      BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀) ∧
      BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
          (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
        (Set.Ioi t₀) ∧
      (∃ C > 0, ∀ t ∈ Set.Ici t₀, derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t) ∧
      n < α - 3 ∧ l ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ t ∈ Set.Ici t₀, b t = 1 * t ^ n) ∧ (∀ t ∈ Set.Ici t₀, lam t = 1 * t ^ l) ∧
      ∃ x : ℝ → ℝ,
        IsStrongGlobalSolution halfSq α β b lam t₀ 1 0 x ∧
        (∀ t ∈ Set.Ici t₀, (1 / 2 : ℝ) < x t) ∧
        (¬ ∃ z ∈ argminSet halfSq,
          Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop (𝓝 (toWeakSpace ℝ ℝ z))) ∧
        ¬ Tendsto (fun t ↦ (halfSq (prox halfSq 1 (x t))).toReal) atTop
          (𝓝 (optimalValue halfSq)) := by
  intro t₀ α β b lam n l
  have ht_pos : ∀ t ∈ Set.Ici t₀, 0 < t := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht
  have hb_diff : DifferentiableOn ℝ b (Set.Ici t₀) := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ht_pos t ht).ne')).differentiableAt.differentiableWithinAt
  have hb_cont : ContinuousOn b (Set.Ici t₀) := hb_diff.continuousOn
  have hb_deriv : ∀ t ∈ Set.Ici t₀,
      derivWithin b (Set.Ici t₀) t = -3 * t ^ (-4 : ℝ) := fun t ht ↦ by
    have hd : HasDerivWithinAt b ((-3 : ℝ) * t ^ (-3 - 1 : ℝ)) (Set.Ici t₀) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (ht_pos t ht).ne')).hasDerivWithinAt
    rw [show (-3 - 1 : ℝ) = -4 by norm_num] at hd
    exact hd.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hw_eq : ∀ t ∈ Set.Ici t₀, wFun β b t₀ t = b t := fun t ht ↦
    wFun_eq_of_beta_eq_zero ht fun _ _ ↦ rfl
  have hw_deriv : ∀ t ∈ Set.Ici t₀,
      derivWithin (wFun β b t₀) (Set.Ici t₀) t = -3 * t ^ (-4 : ℝ) := fun t ht ↦ by
    rw [derivWithin_congr hw_eq (hw_eq t ht), hb_deriv t ht]
  have has2 : ∀ t ∈ Set.Ici t₀,
      (1 : ℝ) * b t ≤ (α - 3) * wFun β b t₀ t - t * derivWithin (wFun β b t₀) (Set.Ici t₀) t := by
    intro t ht
    have ht_p := ht_pos t ht
    have hmul : t * (-3 * t ^ (-4 : ℝ)) = -3 * t ^ (-3 : ℝ) := by
      calc
        t * (-3 * t ^ (-4 : ℝ)) = -3 * (t ^ (1 : ℝ) * t ^ (-4 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = -3 * t ^ ((1 : ℝ) + -4) := by rw [← Real.rpow_add ht_p]
        _ = -3 * t ^ (-3 : ℝ) := by norm_num
    rw [hw_eq t ht, hw_deriv t ht, hmul]
    dsimp only [α, b]
    linarith [Real.rpow_pos_of_pos ht_p (-3 : ℝ)]
  have hβ_lim : Tendsto (fun t ↦ β t / (t * wFun β b t₀ t)) atTop (𝓝 0) := by
    have heq : (fun t ↦ β t / (t * wFun β b t₀ t)) = fun _ ↦ 0 := by ext t; simp [β]
    rw [heq]; exact tendsto_const_nhds
  have hβ_bdd : BddAbove ((fun t ↦ β t / (t * wFun β b t₀ t)) '' Set.Ici t₀) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; simp [β]⟩
  have hlam_bdd : BddAbove ((fun t ↦ lam t / t) '' Set.Ici t₀) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact div_le_one_of_le₀ ht (zero_le_one.trans ht)⟩
  have has4 : IntegrableOn (fun t ↦ max ((derivWithin lam (Set.Ici t₀) t) ^ 2 * t ^ 3 * (β t) ^ 2 /
        (lam t) ^ 4 - derivWithin lam (Set.Ici t₀) t * t ^ 2 * b t / (2 * (lam t) ^ 2)) 0)
      (Set.Ioi t₀) := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hd0 : derivWithin lam (Set.Ici t₀) t = 0 :=
      (hasDerivWithinAt_const t (Set.Ici t₀) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici t₀ t ht.le)
    simp [hd0, β]
  have has : ∃ C > 0, ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ s ^ 2 * b s) (Set.Ici t₀) t ≤ C * t * b t := by
    refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have ht_p := ht_pos t ht
    have ht_ne : t ≠ 0 := ht_p.ne'
    have hpow2_d : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) (Set.Ici t₀) t := by
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Set.Ici t₀)
    have hb_d : HasDerivWithinAt b (-3 * t ^ (-4 : ℝ)) (Set.Ici t₀) t := by
      have hd := (Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl ht_ne)).hasDerivWithinAt
        (s := Set.Ici t₀)
      rw [show (-3 - 1 : ℝ) = -4 by norm_num] at hd
      exact hd
    have hprod : HasDerivWithinAt (fun s ↦ s ^ 2 * b s)
        (2 * t * b t + t ^ 2 * (-3 * t ^ (-4 : ℝ))) (Set.Ici t₀) t :=
      hpow2_d.mul hb_d
    rw [hprod.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    have hb_eq : b t = (t ^ 3)⁻¹ := by dsimp only [b]; rw [Real.rpow_neg ht_p.le]; norm_cast
    have hb'_eq : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by rw [Real.rpow_neg ht_p.le]; norm_cast
    rw [hb_eq, hb'_eq]
    have hnonpos : 2 * t * (t ^ 3)⁻¹ + t ^ 2 * (-3 * (t ^ 4)⁻¹) ≤ 0 := by
      have hsimp : 2 * t * (t ^ 3)⁻¹ + t ^ 2 * (-3 * (t ^ 4)⁻¹) = -(t ^ 2)⁻¹ := by
        field_simp [ht_ne]; ring
      rw [hsimp]
      exact neg_nonpos.mpr (inv_nonneg.2 (sq_nonneg t))
    have hrhs_nn : 0 ≤ 1 * t * (t ^ 3)⁻¹ := by positivity
    linarith
  refine ⟨zero_lt_one, by norm_num, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    differentiableOn_const _, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl,
    differentiableOn_const _, hb_cont, hb_diff,
    fun t ht ↦ Real.rpow_pos_of_pos (ht_pos t ht) _,
    fun t ht ↦ by rw [hw_eq t ht]; exact Real.rpow_pos_of_pos (ht_pos t ht) _,
    ⟨by norm_num, has2⟩, hβ_lim, hβ_bdd, hlam_bdd, has4, has,
    by norm_num, ⟨le_rfl, by norm_num⟩, fun _ _ ↦ by dsimp only [b, n]; ring,
    fun t ht ↦ by dsimp only [lam, l]; rw [Real.rpow_zero, mul_one], ?_⟩
  obtain ⟨x, hx, hv_deriv⟩ := exists_xyZero_halfSq_sol (b := b) hb_cont
  have hx_gt_half : ∀ t ∈ Set.Ici t₀, (1 / 2 : ℝ) < x t := erratum3_sol_gt_half hx hv_deriv
  have hnot_weak : ¬ ∃ z ∈ argminSet halfSq,
      Tendsto (fun t ↦ toWeakSpace ℝ ℝ (x t)) atTop (𝓝 (toWeakSpace ℝ ℝ z)) := by
    rintro ⟨z, hz, hlim⟩
    rw [argminSet_halfSq_eq_singleton, Set.mem_singleton_iff] at hz
    subst hz
    have hreal : Tendsto x atTop (𝓝 0) := by
      simpa using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
        (ContinuousLinearMap.id ℝ ℝ)
    have hge : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto hreal ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ (hx_gt_half t ht).le)
    norm_num at hge
  have hnot_val : ¬ Tendsto (fun t ↦ (halfSq (prox halfSq 1 (x t))).toReal) atTop
      (𝓝 (optimalValue halfSq)) := by
    intro hlim
    rw [optimalValue_halfSq] at hlim
    have hge : (1 / 32 : ℝ) ≤ 0 := by
      refine ge_of_tendsto hlim ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      rw [prox_halfSq zero_lt_one (x t), halfSq_def, EReal.toReal_coe]
      have hx_t := hx_gt_half t ht
      have hxp : (1 / 4 : ℝ) < x t / (1 + 1) := by linarith
      nlinarith
    norm_num at hge
  exact ⟨x, hx, hx_gt_half, hnot_weak, hnot_val⟩

end Witness3

end Papers.arxiv_2203_00711

end
