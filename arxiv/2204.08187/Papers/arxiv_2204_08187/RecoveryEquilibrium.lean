module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Bai, Saurabh Amin, Xudong Wang, Li
   Jin, "Securing Signal-free Intersections against Strategic Jamming Attacks: A Macroscopic
   Approach", arXiv:2204.08187, https://arxiv.org/abs/2204.08187v2. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08187.Model

import Mathlib.Analysis.Convex.Deriv

/-!
# Pure-Strategy Nash Equilibrium and Cost Regimes for Recovery-Rate Selection

This module formalizes under standard Lean axioms the equilibrium analysis, constrained operator
best-response structure, idle-boundary convention invariance, comparative technological-cost
regimes, and rational benchmark evaluations when the system operator selects the jamming recovery
rate $\mu \in [0, \bar{\mu}]$ against an attacker choosing $\lambda \in [0, \bar{\lambda}]$:

- **Smooth operator objective and unconstrained stationary recovery rate**: stability threshold
  `minStableRecovery`, finite middle-branch objective `operatorRecoveryReal`, first derivative
  `operatorRecoveryDeriv`, strict concavity, boundary asymptotics at $\mu_{\min}^+$ and $+\infty$,
  and unique unconstrained stationary point `optimalRecovery` on $(\mu_{\min}, +\infty)$.
- **Constrained best-response dichotomy and three-regime equilibrium characterization**: interior
  best response $\widehat{\mu}$ when $\widehat{\mu} \le \bar{\mu}$, boundary best response
  $\bar{\mu}$ when $\bar{\mu} < \widehat{\mu}$, the disjoint regime predicates
  `IsUnderloadedRecoveryRegime`, `IsRedundantRecoveryRegime`, and `IsExhaustiveRecoveryRegime`,
  necessary and sufficient existence and uniqueness theorems for `IsRecoveryNashEquilibrium`, and
  equivalence with the zero-idle convention `IsRecoveryNashEquilibriumZeroIdle` at $(0, 0)$.
- **Comparative-cost regimes and rational benchmarks**: existence and nonexistence across small and
  large attack cost $c_1$ and recovery cost $c_2'$, together with exact rational verification of
  underloaded, redundant-recovery, and exhaustive-recovery regimes.

## Main declarations

- `Papers.arxiv_2204_08187.minStableRecovery`,
  `Papers.arxiv_2204_08187.operatorRecoveryReal`,
  `Papers.arxiv_2204_08187.operatorRecoveryDeriv`,
  `Papers.arxiv_2204_08187.optimalRecovery`.
- `Papers.arxiv_2204_08187.IsUnderloadedRecoveryRegime`,
  `Papers.arxiv_2204_08187.IsRedundantRecoveryRegime`,
  `Papers.arxiv_2204_08187.IsExhaustiveRecoveryRegime`.
- `Papers.arxiv_2204_08187.isRecoveryNashEquilibrium_iff`,
  `Papers.arxiv_2204_08187.exists_isRecoveryNashEquilibrium_iff`,
  `Papers.arxiv_2204_08187.existsUnique_isRecoveryNashEquilibrium`.
- `Papers.arxiv_2204_08187.meanQueueLengthZeroIdle`,
  `Papers.arxiv_2204_08187.IsRecoveryNashEquilibriumZeroIdle`,
  `Papers.arxiv_2204_08187.isRecoveryNashEquilibriumZeroIdle_iff`.
- `Papers.arxiv_2204_08187.exists_isRecoveryNashEquilibrium_of_small_attack_cost`,
  `Papers.arxiv_2204_08187.not_exists_isRecoveryNashEquilibrium_of_large_attack_cost`,
  `Papers.arxiv_2204_08187.exists_c₂'_bound_not_exists_isRecoveryNashEquilibrium`,
  `Papers.arxiv_2204_08187.exists_c₂'_isRecoveryNashEquilibrium`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.08187v2`):

- Section III-C, Theorem 2 (lines 315–350, 372–395): `minStableRecovery` through
  `isRecoveryNashEquilibriumZeroIdle_iff`.
- Section III-C, technological-cost regimes and Table I benchmarks (lines 252–269, 352–370):
  `exists_isRecoveryNashEquilibrium_of_small_attack_cost` through
  `isRecoveryNashEquilibrium_exhaustive_benchmark_iff`.

## Formalization Notes

- In `arXiv:2204.08187v2` Section III-C, line 342 describes $\widehat{\mu}$ as solving
  $\frac{\partial u_2(\bar{\lambda}, \mu)}{\partial \mu} = 0$ on $[0, \bar{\mu}]$, whereas the
  proof on line 385 defines $\widehat{\mu}$ as the unique stationary solution on the unconstrained
  stable ray $(\frac{\bar{\lambda}(r - f')}{f - r}, +\infty)$ so that the exhaustive-recovery
  condition $\bar{\mu} < \widehat{\mu}$ (line 337) is non-vacuous. When $\bar{\mu} < \widehat{\mu}$,
  $\frac{\partial u_2'(\bar{\lambda}, \mu)}{\partial \mu} > 0$ holds throughout
  $(\mu_{\min}, \bar{\mu}]$ (`deriv_operatorRecoveryReal_pos_of_lt_optimalRecovery` and
  `not_exists_deriv_operatorRecoveryReal_exhaustive_benchmark_Icc`), and `optimalRecovery` follows
  line 385.
-/

@[expose] public section

namespace Papers.arxiv_2204_08187

/-! ### Section III-C.1: Stability Threshold and Smooth Operator Objective -/

/-- Minimum recovery rate $\mu_{\min} = \frac{\lambda(r - f')}{f - r}$ required to stabilize the
fluid queue under attacking rate $\lambda$ when $f' < r < f$. -/
noncomputable def minStableRecovery (lam r f f' : ℝ) : ℝ := lam * (r - f') / (f - r)

/-- Definitional expansion of `minStableRecovery`. -/
theorem minStableRecovery_def (lam r f f' : ℝ) :
    minStableRecovery lam r f f' = lam * (r - f') / (f - r) := rfl

/-- Strict positivity of `minStableRecovery` when $\lambda > 0$ and $f' < r < f$. -/
theorem minStableRecovery_pos {lam r f f' : ℝ} (hlam : 0 < lam) (hf'r : f' < r) (hrf : r < f) :
    0 < minStableRecovery lam r f f' := by
  rw [minStableRecovery_def]; exact div_pos (mul_pos hlam (sub_pos.mpr hf'r)) (sub_pos.mpr hrf)

/-- Nonnegativity of `minStableRecovery` when $\lambda \ge 0$ and $f' \le r < f$. -/
theorem minStableRecovery_nonneg {lam r f f' : ℝ} (hlam : 0 ≤ lam) (hf'r : f' ≤ r) (hrf : r < f) :
    0 ≤ minStableRecovery lam r f f' := by
  rw [minStableRecovery_def]
  exact div_nonneg (mul_nonneg hlam (sub_nonneg.mpr hf'r)) (sub_pos.mpr hrf).le

/-- Equivalence between $\mu > \mathrm{minStableRecovery}(\lambda, r, f, f')$ and the ergodic
stability inequality $(\lambda + \mu) r < \mu f + \lambda f'$ when $r < f$. -/
theorem minStableRecovery_lt_iff {lam mu r f f' : ℝ} (hrf : r < f) :
    minStableRecovery lam r f f' < mu ↔ (lam + mu) * r < mu * f + lam * f' := by
  rw [minStableRecovery_def, div_lt_iff₀ (sub_pos.mpr hrf)]
  constructor <;> intro h <;> linarith

/-- The peak-attack stability bound $\bar{\lambda} < \frac{\bar{\mu}(r - f)}{-(r - f')}$ with
$\bar{\lambda} > 0$, $\bar{\mu} > 0$, $f' < f$, and $r \ne f'$ automatically forces $f' < r < f$. -/
theorem recoveryStability_imp_inflow_bounds {lamBar muBar r f f' : ℝ} (hlamBar : 0 < lamBar)
    (hmuBar : 0 < muBar) (hf'f : f' < f) (hrf' : r ≠ f')
    (hstab : lamBar < muBar * (r - f) / -(r - f')) : f' < r ∧ r < f := by
  have hpos : 0 < muBar * (r - f) / -(r - f') := hlamBar.trans hstab
  have hf'r : f' < r := by
    rcases lt_or_gt_of_ne hrf' with hlt | hgt
    · exfalso
      have hnum : muBar * (r - f) < 0 := mul_neg_of_pos_of_neg hmuBar (by linarith)
      exact not_lt_of_ge (div_neg_of_neg_of_pos hnum (by linarith)).le hpos
    · exact hgt
  have hnum_neg : muBar * (r - f) < 0 := by
    by_contra hge
    exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) (by linarith)) hpos
  exact ⟨hf'r, by nlinarith⟩

/-- Equivalence of $\bar{\lambda} < \frac{\bar{\mu}(r - f)}{-(r - f')}$ and
$\mathrm{minStableRecovery}(\bar{\lambda}, r, f, f') < \bar{\mu}$ when $f' < r < f$. -/
theorem lt_recoveryStability_iff_minStableRecovery_lt {lamBar muBar r f f' : ℝ} (hf'r : f' < r)
    (hrf : r < f) :
    lamBar < muBar * (r - f) / -(r - f') ↔ minStableRecovery lamBar r f f' < muBar := by
  have heq : muBar * (r - f) / -(r - f') = muBar * (f - r) / (r - f') := by
    field_simp [(sub_pos.mpr hf'r).ne']; ring
  rw [heq, lt_div_iff₀ (sub_pos.mpr hf'r), minStableRecovery_def, div_lt_iff₀ (sub_pos.mpr hrf)]

/-- Smooth real middle-branch system operator utility
$u_2'(\lambda, \mu) = -c_0 \bar{X}(\lambda, \mu, f) - c_2' \mu$. -/
noncomputable def operatorRecoveryReal (c₀ c₂' r f f' lam mu : ℝ) : ℝ :=
  -c₀ * meanQueueFormula r lam mu f f' - c₂' * mu

/-- Definitional expansion of `operatorRecoveryReal`. -/
theorem operatorRecoveryReal_def (c₀ c₂' r f f' lam mu : ℝ) :
    operatorRecoveryReal c₀ c₂' r f f' lam mu =
      -c₀ * meanQueueFormula r lam mu f f' - c₂' * mu := rfl

/-- On the stable domain $\mu > \mathrm{minStableRecovery}(\lambda, r, f, f')$ with $f' < r < f$
and $\lambda \ge 0$, `operatorRecoveryUtility` coincides with `operatorRecoveryReal`. -/
theorem operatorRecoveryUtility_eq_coe_operatorRecoveryReal {c₀ c₂' r f f' lam mu : ℝ}
    (hf'r : f' < r) (hrf : r < f) (hlam : 0 ≤ lam) (hmu : minStableRecovery lam r f f' < mu) :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu =
      (operatorRecoveryReal c₀ c₂' r f f' lam mu : EReal) := by
  have hmu_pos : 0 < mu := (minStableRecovery_nonneg hlam hf'r.le hrf).trans_lt hmu
  rw [operatorRecoveryUtility_of_stable hf'r hlam hmu_pos ((minStableRecovery_lt_iff hrf).mp hmu),
    operatorRecoveryReal_def]

/-- Below or at the stability threshold $\mu \le \mathrm{minStableRecovery}(\lambda, r, f, f')$
with $c_0 > 0$ and $f' < r < f$, `operatorRecoveryUtility` equals $\bot$. -/
theorem operatorRecoveryUtility_eq_bot_of_le_minStableRecovery {c₀ c₂' r f f' lam mu : ℝ}
    (hc₀ : 0 < c₀) (hf'r : f' < r) (hrf : r < f) (hmu : mu ≤ minStableRecovery lam r f f') :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu = ⊥ := by
  refine operatorRecoveryUtility_eq_bot_of_unstable hc₀ hf'r ?_
  rcases le_or_gt mu 0 with hle | _
  · exact Or.inl hle
  · exact Or.inr (Or.inr (not_lt.mp (mt (minStableRecovery_lt_iff hrf).mpr (not_lt.mpr hmu))))

/-! ### Section III-C.2: Derivatives, Concavity, Limits, and Unconstrained Stationary Rate -/

/-- Closed-form first derivative $\frac{\partial u_2'(\lambda, \mu)}{\partial \mu}$ of
`operatorRecoveryReal` with respect to recovery rate $\mu$. -/
noncomputable def operatorRecoveryDeriv (c₀ c₂' r f f' lam mu : ℝ) : ℝ :=
  let muMin := minStableRecovery lam r f f'
  let K := lam * (r - f') * (f - f') / (f - r)
  c₀ * (K * (2 * mu - muMin) / (mu ^ 2 * (mu - muMin) ^ 2)) - c₂'

/-- Definitional expansion of `operatorRecoveryDeriv`. -/
theorem operatorRecoveryDeriv_def (c₀ c₂' r f f' lam mu : ℝ) :
    operatorRecoveryDeriv c₀ c₂' r f f' lam mu =
      c₀ * ((lam * (r - f') * (f - f') / (f - r)) *
        (2 * mu - minStableRecovery lam r f f') /
        (mu ^ 2 * (mu - minStableRecovery lam r f f') ^ 2)) - c₂' := rfl

private theorem operatorRecoveryDeriv_eq_inv_sq_sub {c₀ c₂' r f f' lam mu : ℝ} (hmu : mu ≠ 0)
    (hsub : mu - minStableRecovery lam r f f' ≠ 0) :
    operatorRecoveryDeriv c₀ c₂' r f f' lam mu =
      c₀ * (f - f') * ((mu - minStableRecovery lam r f f') ^ 2)⁻¹ -
        c₀ * (f - f') * (mu ^ 2)⁻¹ - c₂' := by
  rw [operatorRecoveryDeriv_def]
  have hK : lam * (r - f') * (f - f') / (f - r) = minStableRecovery lam r f f' * (f - f') := by
    rw [minStableRecovery_def]; ring
  rw [hK]; generalize minStableRecovery lam r f f' = muMin at hsub ⊢
  field_simp [hmu, hsub]; ring

private theorem tendsto_sub_nhdsWithin_Ioi (a : ℝ) :
    Filter.Tendsto (fun x ↦ x - a) (nhdsWithin a (Set.Ioi a)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Filter.Tendsto (fun x ↦ x - a) (nhds a) (nhds (a - a)) :=
      continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx

/-- Exact derivative of `operatorRecoveryReal` with respect to $\mu$ away from $0$ and
`minStableRecovery`. -/
theorem hasDerivAt_operatorRecoveryReal {c₀ c₂' r f f' lam mu : ℝ} (hfr : f - r ≠ 0)
    (hmu : mu ≠ 0) (hmu_min : mu ≠ minStableRecovery lam r f f') :
    HasDerivAt (operatorRecoveryReal c₀ c₂' r f f' lam)
      (operatorRecoveryDeriv c₀ c₂' r f f' lam mu) mu := by
  rw [funext (operatorRecoveryReal_def c₀ c₂' r f f' lam)]
  have hd_q := hasDerivAt_meanQueueFormula_recovery (r := r) (lam := lam) (f := f) (f' := f')
    hfr hmu (by rwa [← minStableRecovery_def])
  refine ((hd_q.const_mul (-c₀)).sub ((hasDerivAt_id mu).const_mul c₂')).congr_deriv ?_
  rw [operatorRecoveryDeriv_def, minStableRecovery_def]; ring

/-- Pointwise `deriv` evaluation of `operatorRecoveryReal` away from $0$ and `minStableRecovery`. -/
theorem deriv_operatorRecoveryReal {c₀ c₂' r f f' lam mu : ℝ} (hfr : f - r ≠ 0) (hmu : mu ≠ 0)
    (hmu_min : mu ≠ minStableRecovery lam r f f') :
    deriv (operatorRecoveryReal c₀ c₂' r f f' lam) mu =
      operatorRecoveryDeriv c₀ c₂' r f f' lam mu :=
  (hasDerivAt_operatorRecoveryReal hfr hmu hmu_min).deriv

/-- Structural decomposition $\frac{\partial u_2'}{\partial \mu} = -c_0 \frac{\partial \bar{X}}
{\partial \mu} - c_2'$ away from $0$ and `minStableRecovery`. -/
theorem operatorRecoveryDeriv_eq_neg_mul_deriv_sub {c₀ c₂' r f f' lam mu : ℝ} (hfr : f - r ≠ 0)
    (hmu : mu ≠ 0) (hmu_min : mu ≠ minStableRecovery lam r f f') :
    operatorRecoveryDeriv c₀ c₂' r f f' lam mu =
      -c₀ * deriv (fun x ↦ meanQueueFormula r lam x f f') mu - c₂' := by
  have hd_q := hasDerivAt_meanQueueFormula_recovery (r := r) (lam := lam) (f := f) (f' := f')
    hfr hmu (by rwa [← minStableRecovery_def])
  rw [hd_q.deriv, operatorRecoveryDeriv_def, minStableRecovery_def]; ring

/-- Second derivative of `operatorRecoveryReal` (derivative of `operatorRecoveryDeriv`) away from
$0$ and `minStableRecovery`. -/
theorem hasDerivAt_operatorRecoveryDeriv {c₀ c₂' r f f' lam mu : ℝ} (hmu : mu ≠ 0)
    (hmu_min : mu ≠ minStableRecovery lam r f f') :
    let muMin := minStableRecovery lam r f f'
    let K := lam * (r - f') * (f - f') / (f - r)
    HasDerivAt (operatorRecoveryDeriv c₀ c₂' r f f' lam)
      (-c₀ * (2 * K * (mu ^ 2 + mu * (mu - muMin) + (mu - muMin) ^ 2) /
        (mu ^ 3 * (mu - muMin) ^ 3))) mu := by
  intro muMin K
  have hd2 := hasDerivAt_deriv_meanQueueFormula_recovery (r := r) (lam := lam) (f := f) (f' := f')
    hmu (by rwa [← minStableRecovery_def])
  have heq : operatorRecoveryDeriv c₀ c₂' r f f' lam = fun x ↦
      -c₀ * (-K * (2 * x - muMin) / (x ^ 2 * (x - muMin) ^ 2)) - c₂' := by
    ext x; rw [operatorRecoveryDeriv_def]; dsimp only [muMin, K]; ring
  rw [heq]
  refine ((hd2.const_mul (-c₀)).sub (hasDerivAt_const mu c₂')).congr_deriv ?_
  dsimp only [muMin, K]; rw [minStableRecovery_def]; ring

/-- Strict negativity of the second derivative of `operatorRecoveryReal` across the stable ray
$(\mathrm{minStableRecovery}(\lambda, r, f, f'), +\infty)$ when $c_0 > 0$, $\lambda > 0$, and
$f' < r < f$. -/
theorem deriv_operatorRecoveryDeriv_neg {c₀ c₂' r f f' lam mu : ℝ} (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hf'r : f' < r) (hrf : r < f) (hmu : minStableRecovery lam r f f' < mu) :
    deriv (operatorRecoveryDeriv c₀ c₂' r f f' lam) mu < 0 := by
  have hmu_pos : 0 < mu := (minStableRecovery_pos hlam hf'r hrf).trans hmu
  rw [(hasDerivAt_operatorRecoveryDeriv (c₀ := c₀) (c₂' := c₂') hmu_pos.ne' hmu.ne').deriv]
  have hpos := deriv2_meanQueueFormula_recovery_pos hlam hf'r hrf
    (by rwa [← minStableRecovery_def])
  dsimp only at hpos; rw [← minStableRecovery_def] at hpos
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc₀) hpos

/-- Strict concavity of `operatorRecoveryReal` on $(\mathrm{minStableRecovery}(\lambda, r, f, f'),
+\infty)$ when $c_0 > 0$, $\lambda > 0$, and $f' < r < f$. -/
theorem strictConcaveOn_operatorRecoveryReal {c₀ c₂' r f f' lam : ℝ} (hc₀ : 0 < c₀)
    (hlam : 0 < lam) (hf'r : f' < r) (hrf : r < f) :
    StrictConcaveOn ℝ (Set.Ioi (minStableRecovery lam r f f'))
      (operatorRecoveryReal c₀ c₂' r f f' lam) := by
  have hconv_q : StrictConvexOn ℝ (Set.Ioi (minStableRecovery lam r f f'))
      (fun mu ↦ meanQueueFormula r lam mu f f') := by
    rw [minStableRecovery_def]; exact strictConvexOn_meanQueueFormula_recovery hlam hf'r hrf
  refine ⟨convex_Ioi _, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hq := hconv_q.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, operatorRecoveryReal_def] at hq ⊢
  nlinarith

/-- Strict decrease of `operatorRecoveryDeriv` on $(\mathrm{minStableRecovery}(\lambda, r, f, f'),
+\infty)$ when $c_0 > 0$, $\lambda > 0$, and $f' < r < f$. -/
theorem strictAntiOn_operatorRecoveryDeriv {c₀ c₂' r f f' lam : ℝ} (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hf'r : f' < r) (hrf : r < f) :
    StrictAntiOn (operatorRecoveryDeriv c₀ c₂' r f f' lam)
      (Set.Ioi (minStableRecovery lam r f f')) := by
  have hmuMin_pos := minStableRecovery_pos hlam hf'r hrf
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hasDerivAt_operatorRecoveryDeriv (hmuMin_pos.trans hx).ne'
      (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
  · exact deriv_operatorRecoveryDeriv_neg hc₀ hlam hf'r hrf (interior_subset hx)

/-- Right-hand boundary blowup $\lim_{\mu \to \mu_{\min}^+} \frac{\partial u_2'}{\partial \mu} =
+\infty$ when $c_0 > 0$, $\lambda > 0$, and $f' < r < f$. -/
theorem tendsto_operatorRecoveryDeriv_nhdsWithin_minStableRecovery {c₀ c₂' r f f' lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : 0 < lam) (hf'r : f' < r) (hrf : r < f) :
    Filter.Tendsto (operatorRecoveryDeriv c₀ c₂' r f f' lam)
      (nhdsWithin (minStableRecovery lam r f f') (Set.Ioi (minStableRecovery lam r f f')))
      Filter.atTop := by
  let muMin := minStableRecovery lam r f f'
  have hmuMin : 0 < muMin := minStableRecovery_pos hlam hf'r hrf
  have hc₀ff' : 0 < c₀ * (f - f') := mul_pos hc₀ (by linarith)
  have hsub_zero := tendsto_sub_nhdsWithin_Ioi muMin
  have hsq_zero : Filter.Tendsto (fun mu ↦ (mu - muMin) ^ 2)
      (nhdsWithin muMin (Set.Ioi muMin)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hsub_zero.mono_right nhdsWithin_le_nhds).pow 2
    · filter_upwards [self_mem_nhdsWithin] with mu hmu using sq_pos_of_pos (sub_pos.mpr hmu)
  have hinv_top := tendsto_inv_nhdsGT_zero.comp hsq_zero
  have hterm1 : Filter.Tendsto (fun mu ↦ c₀ * (f - f') * ((mu - muMin) ^ 2)⁻¹ -
        (c₀ * (f - f') * (muMin ^ 2)⁻¹ + c₂'))
      (nhdsWithin muMin (Set.Ioi muMin)) Filter.atTop :=
    Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hc₀ff' hinv_top) tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' _ ?_ hterm1
  filter_upwards [self_mem_nhdsWithin] with mu hmu
  rw [operatorRecoveryDeriv_eq_inv_sq_sub (hmuMin.trans hmu).ne' (sub_pos.mpr hmu).ne']
  have hsq_le : (mu ^ 2)⁻¹ ≤ (muMin ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hmuMin) (pow_le_pow_left₀ hmuMin.le hmu.le 2)
  linarith [mul_le_mul_of_nonneg_left hsq_le hc₀ff'.le]

/-- Asymptotic limit $\lim_{\mu \to +\infty} \frac{\partial u_2'}{\partial \mu} = -c_2'$. -/
theorem tendsto_operatorRecoveryDeriv_atTop {c₀ c₂' r f f' lam : ℝ} :
    Filter.Tendsto (operatorRecoveryDeriv c₀ c₂' r f f' lam) Filter.atTop (nhds (-c₂')) := by
  let muMin := minStableRecovery lam r f f'
  have hsub_top : Filter.Tendsto (fun mu ↦ mu - muMin) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-muMin) Filter.tendsto_id
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hinv1 : Filter.Tendsto (fun mu ↦ ((mu - muMin) ^ 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (hpow.comp hsub_top)
  have hinv2 : Filter.Tendsto (fun mu ↦ (mu ^ 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hpow
  have hlim : Filter.Tendsto
      (fun mu ↦ c₀ * (f - f') * ((mu - muMin) ^ 2)⁻¹ - c₀ * (f - f') * (mu ^ 2)⁻¹ - c₂')
      Filter.atTop (nhds (-c₂')) := by
    simpa using ((hinv1.const_mul (c₀ * (f - f'))).sub
      (hinv2.const_mul (c₀ * (f - f')))).sub_const c₂'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 muMin)] with mu hmu
  have hmu0 : 0 < mu := (le_max_left 0 muMin).trans_lt hmu
  have hmum : muMin < mu := (le_max_right 0 muMin).trans_lt hmu
  exact (operatorRecoveryDeriv_eq_inv_sq_sub hmu0.ne' (sub_pos.mpr hmum).ne').symm

/-- Existence and uniqueness of the unconstrained stationary recovery rate
$\widehat{\mu} \in (\mathrm{minStableRecovery}(\bar{\lambda}, r, f, f'), +\infty)$ solving
$\frac{\partial u_2'(\bar{\lambda}, \mu)}{\partial \mu} = 0$. -/
theorem existsUnique_deriv_operatorRecoveryReal_eq_zero {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    ∃! mu, minStableRecovery lamBar r f f' < mu ∧
      deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar) mu = 0 := by
  let muMin := minStableRecovery lamBar r f f'
  have hmuMin_pos : 0 < muMin := minStableRecovery_pos hlamBar hf'r hrf
  have hfr : f - r ≠ 0 := (sub_pos.mpr hrf).ne'
  have hneBot : (nhdsWithin muMin (Set.Ioi muMin)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have htop := tendsto_operatorRecoveryDeriv_nhdsWithin_minStableRecovery (c₂' := c₂')
    hc₀ hlamBar hf'r hrf
  obtain ⟨a, ha_pos, ha_mem⟩ :=
    ((htop.eventually (Filter.eventually_gt_atTop 0)).and self_mem_nhdsWithin).exists
  have hbot := tendsto_operatorRecoveryDeriv_atTop (c₀ := c₀) (c₂' := c₂') (r := r) (f := f)
    (f' := f') (lam := lamBar)
  obtain ⟨b, hb_neg, hab⟩ := ((hbot.eventually (gt_mem_nhds (neg_lt_zero.mpr hc₂'))).and
    (Filter.eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (operatorRecoveryDeriv c₀ c₂' r f f' lamBar) (Set.Icc a b) :=
    fun x hx ↦ (hasDerivAt_operatorRecoveryDeriv (hmuMin_pos.trans (ha_mem.trans_le hx.1)).ne'
      (ha_mem.trans_le hx.1).ne').continuousAt.continuousWithinAt
  obtain ⟨mu, hmu_Icc, hmu_zero⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
  have hmu_gt : muMin < mu := ha_mem.trans_le hmu_Icc.1
  have hanti := strictAntiOn_operatorRecoveryDeriv (c₂' := c₂') hc₀ hlamBar hf'r hrf
  refine ⟨mu, ⟨hmu_gt, ?_⟩, fun y ⟨hy_gt, hy_der⟩ ↦ ?_⟩
  · rw [deriv_operatorRecoveryReal hfr (hmuMin_pos.trans hmu_gt).ne' hmu_gt.ne', hmu_zero]
  · rw [deriv_operatorRecoveryReal hfr (hmuMin_pos.trans hy_gt).ne' hy_gt.ne'] at hy_der
    exact hanti.injOn hy_gt hmu_gt (hy_der.trans hmu_zero.symm)

/-- Unconstrained stationary recovery rate $\widehat{\mu} \in (\mu_{\min}, +\infty)$ solving
$\frac{\partial u_2'(\bar{\lambda}, \mu)}{\partial \mu} = 0$ when $c_0 > 0$, $c_2' > 0$,
$\bar{\lambda} > 0$, and $f' < r < f$ (and $0$ outside that parameter domain). -/
noncomputable def optimalRecovery (c₀ c₂' lamBar r f f' : ℝ) : ℝ :=
  @dite ℝ (0 < c₀ ∧ 0 < c₂' ∧ 0 < lamBar ∧ f' < r ∧ r < f) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_deriv_operatorRecoveryReal_eq_zero
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose)
    (fun _ ↦ 0)

/-- Definitional expansion of `optimalRecovery`. -/
theorem optimalRecovery_def (c₀ c₂' lamBar r f f' : ℝ) :
    optimalRecovery c₀ c₂' lamBar r f f' =
      @dite ℝ (0 < c₀ ∧ 0 < c₂' ∧ 0 < lamBar ∧ f' < r ∧ r < f) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_deriv_operatorRecoveryReal_eq_zero
          h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose)
        (fun _ ↦ 0) := rfl

/-- Defining specification of `optimalRecovery`: it lies strictly above `minStableRecovery` and is
a stationary point of `operatorRecoveryReal`. -/
theorem optimalRecovery_spec {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂')
    (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    minStableRecovery lamBar r f f' < optimalRecovery c₀ c₂' lamBar r f f' ∧
      deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar)
        (optimalRecovery c₀ c₂' lamBar r f f') = 0 := by
  have hdom : 0 < c₀ ∧ 0 < c₂' ∧ 0 < lamBar ∧ f' < r ∧ r < f :=
    ⟨hc₀, hc₂', hlamBar, hf'r, hrf⟩
  rw [optimalRecovery_def, dite_eq_left_of_eq_true (eq_true hdom)]
  exact
    (existsUnique_deriv_operatorRecoveryReal_eq_zero hc₀ hc₂' hlamBar hf'r hrf).exists.choose_spec

/-- `optimalRecovery` strictly exceeds `minStableRecovery`. -/
theorem minStableRecovery_lt_optimalRecovery {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    minStableRecovery lamBar r f f' < optimalRecovery c₀ c₂' lamBar r f f' :=
  (optimalRecovery_spec hc₀ hc₂' hlamBar hf'r hrf).1

/-- Strict positivity of `optimalRecovery`. -/
theorem optimalRecovery_pos {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂')
    (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    0 < optimalRecovery c₀ c₂' lamBar r f f' :=
  (minStableRecovery_pos hlamBar hf'r hrf).trans
    (minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf)

/-- Vanishing of `deriv (operatorRecoveryReal ...)` at `optimalRecovery`. -/
theorem deriv_operatorRecoveryReal_optimalRecovery {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar)
      (optimalRecovery c₀ c₂' lamBar r f f') = 0 :=
  (optimalRecovery_spec hc₀ hc₂' hlamBar hf'r hrf).2

/-- Vanishing of `operatorRecoveryDeriv` at `optimalRecovery`. -/
theorem operatorRecoveryDeriv_optimalRecovery {c₀ c₂' lamBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    operatorRecoveryDeriv c₀ c₂' r f f' lamBar (optimalRecovery c₀ c₂' lamBar r f f') = 0 := by
  have hgt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
  have hpos := optimalRecovery_pos hc₀ hc₂' hlamBar hf'r hrf
  rw [← deriv_operatorRecoveryReal (sub_pos.mpr hrf).ne' hpos.ne' hgt.ne']
  exact deriv_operatorRecoveryReal_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf

/-- Uniqueness characterization: any $\mu > \mathrm{minStableRecovery}(\bar{\lambda}, r, f, f')$
with vanishing derivative equals `optimalRecovery`. -/
theorem eq_optimalRecovery_of_deriv_eq_zero {c₀ c₂' lamBar r f f' mu : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hmu : minStableRecovery lamBar r f f' < mu)
    (hder : deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar) mu = 0) :
    mu = optimalRecovery c₀ c₂' lamBar r f f' :=
  (existsUnique_deriv_operatorRecoveryReal_eq_zero hc₀ hc₂' hlamBar hf'r hrf).unique
    ⟨hmu, hder⟩ (optimalRecovery_spec hc₀ hc₂' hlamBar hf'r hrf)

/-- Order characterization $\widehat{\mu} \le \mu \iff \mathrm{operatorRecoveryDeriv}(\mu) \le 0$
for $\mu > \mathrm{minStableRecovery}(\bar{\lambda}, r, f, f')$. -/
theorem optimalRecovery_le_iff_operatorRecoveryDeriv_nonpos {c₀ c₂' lamBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hmu : minStableRecovery lamBar r f f' < mu) :
    optimalRecovery c₀ c₂' lamBar r f f' ≤ mu ↔
      operatorRecoveryDeriv c₀ c₂' r f f' lamBar mu ≤ 0 := by
  have hanti := strictAntiOn_operatorRecoveryDeriv (c₂' := c₂') hc₀ hlamBar hf'r hrf
  have hopt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
  rw [← operatorRecoveryDeriv_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf]
  exact (hanti.le_iff_ge hmu hopt).symm

/-- Order characterization $\mu < \widehat{\mu} \iff 0 < \mathrm{operatorRecoveryDeriv}(\mu)$
for $\mu > \mathrm{minStableRecovery}(\bar{\lambda}, r, f, f')$. -/
theorem lt_optimalRecovery_iff_operatorRecoveryDeriv_pos {c₀ c₂' lamBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hmu : minStableRecovery lamBar r f f' < mu) :
    mu < optimalRecovery c₀ c₂' lamBar r f f' ↔
      0 < operatorRecoveryDeriv c₀ c₂' r f f' lamBar mu := by
  rw [← not_le, optimalRecovery_le_iff_operatorRecoveryDeriv_nonpos hc₀ hc₂' hlamBar hf'r hrf hmu,
    not_le]

/-- Order characterization $\widehat{\mu} < \mu \iff \mathrm{operatorRecoveryDeriv}(\mu) < 0$
for $\mu > \mathrm{minStableRecovery}(\bar{\lambda}, r, f, f')$. -/
theorem optimalRecovery_lt_iff_operatorRecoveryDeriv_neg {c₀ c₂' lamBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hmu : minStableRecovery lamBar r f f' < mu) :
    optimalRecovery c₀ c₂' lamBar r f f' < mu ↔
      operatorRecoveryDeriv c₀ c₂' r f f' lamBar mu < 0 := by
  have hanti := strictAntiOn_operatorRecoveryDeriv (c₂' := c₂') hc₀ hlamBar hf'r hrf
  have hopt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
  rw [← operatorRecoveryDeriv_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf]
  exact (hanti.lt_iff_gt hmu hopt).symm

/-! ### Section III-C.3: Constrained Operator Best-Response Structure on $[0, \bar{\mu}]$ -/

/-- `operatorRecoveryReal` is strictly increasing on $(\mu_{\min}, \widehat{\mu}]$. -/
theorem strictMonoOn_operatorRecoveryReal_Ioc_optimalRecovery {c₀ c₂' lamBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    StrictMonoOn (operatorRecoveryReal c₀ c₂' r f f' lamBar)
      (Set.Ioc (minStableRecovery lamBar r f f') (optimalRecovery c₀ c₂' lamBar r f f')) := by
  have hmuMin_pos := minStableRecovery_pos hlamBar hf'r hrf
  have hfr : f - r ≠ 0 := (sub_pos.mpr hrf).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hasDerivAt_operatorRecoveryReal hfr (hmuMin_pos.trans hx.1).ne'
      hx.1.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    rw [deriv_operatorRecoveryReal hfr (hmuMin_pos.trans hx.1).ne' hx.1.ne']
    exact (lt_optimalRecovery_iff_operatorRecoveryDeriv_pos hc₀ hc₂' hlamBar hf'r hrf hx.1).mp hx.2

/-- `operatorRecoveryReal` is strictly decreasing on $[\widehat{\mu}, +\infty)$. -/
theorem strictAntiOn_operatorRecoveryReal_Ici_optimalRecovery {c₀ c₂' lamBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    StrictAntiOn (operatorRecoveryReal c₀ c₂' r f f' lamBar)
      (Set.Ici (optimalRecovery c₀ c₂' lamBar r f f')) := by
  have hmuMin_pos := minStableRecovery_pos hlamBar hf'r hrf
  have hopt_gt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
  have hfr : f - r ≠ 0 := (sub_pos.mpr hrf).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx_gt : minStableRecovery lamBar r f f' < x := hopt_gt.trans_le hx
    exact (hasDerivAt_operatorRecoveryReal hfr (hmuMin_pos.trans hx_gt).ne'
      hx_gt.ne').continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx
    have hx_gt : minStableRecovery lamBar r f f' < x := hopt_gt.trans hx
    rw [deriv_operatorRecoveryReal hfr (hmuMin_pos.trans hx_gt).ne' hx_gt.ne']
    exact (optimalRecovery_lt_iff_operatorRecoveryDeriv_neg hc₀ hc₂' hlamBar hf'r hrf hx_gt).mp hx

/-- `optimalRecovery` strictly dominates every distinct $\mu \in \mathbb{R}$ under
`operatorRecoveryUtility`. -/
theorem operatorRecoveryUtility_lt_at_optimalRecovery {c₀ c₂' lamBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hne : mu ≠ optimalRecovery c₀ c₂' lamBar r f f') :
    operatorRecoveryUtility c₀ c₂' r f f' lamBar mu <
      operatorRecoveryUtility c₀ c₂' r f f' lamBar (optimalRecovery c₀ c₂' lamBar r f f') := by
  have hopt_gt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
  rw [operatorRecoveryUtility_eq_coe_operatorRecoveryReal hf'r hrf hlamBar.le hopt_gt]
  rcases le_or_gt mu (minStableRecovery lamBar r f f') with hle | hgt
  · rw [operatorRecoveryUtility_eq_bot_of_le_minStableRecovery hc₀ hf'r hrf hle]
    exact EReal.bot_lt_coe _
  · rw [operatorRecoveryUtility_eq_coe_operatorRecoveryReal hf'r hrf hlamBar.le hgt]
    refine EReal.coe_lt_coe_iff.mpr ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt_opt
    · exact strictMonoOn_operatorRecoveryReal_Ioc_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
        ⟨hgt, hlt.le⟩ ⟨hopt_gt, le_rfl⟩ hlt
    · exact strictAntiOn_operatorRecoveryReal_Ici_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
        le_rfl hgt_opt.le hgt_opt

/-- `optimalRecovery` is a global maximizer of `operatorRecoveryUtility`. -/
theorem operatorRecoveryUtility_le_at_optimalRecovery {c₀ c₂' lamBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    operatorRecoveryUtility c₀ c₂' r f f' lamBar mu ≤
      operatorRecoveryUtility c₀ c₂' r f f' lamBar (optimalRecovery c₀ c₂' lamBar r f f') := by
  rcases eq_or_ne mu (optimalRecovery c₀ c₂' lamBar r f f') with rfl | hne
  · exact le_rfl
  · exact (operatorRecoveryUtility_lt_at_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf hne).le

/-- When $\widehat{\mu} \le \bar{\mu}$, `optimalRecovery` is the unique global maximizer of
`operatorRecoveryUtility` on $[0, \bar{\mu}]$. -/
theorem isMaxOn_operatorRecoveryUtility_Icc_iff_eq_optimalRecovery
    {c₀ c₂' lamBar muBar r f f' muStar : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hf'r : f' < r) (hrf : r < f) (hopt_le : optimalRecovery c₀ c₂' lamBar r f f' ≤ muBar) :
    (muStar ∈ Set.Icc 0 muBar ∧ ∀ mu ∈ Set.Icc 0 muBar,
      operatorRecoveryUtility c₀ c₂' r f f' lamBar mu ≤
        operatorRecoveryUtility c₀ c₂' r f f' lamBar muStar) ↔
      muStar = optimalRecovery c₀ c₂' lamBar r f f' := by
  have hopt_mem : optimalRecovery c₀ c₂' lamBar r f f' ∈ Set.Icc 0 muBar :=
    ⟨(optimalRecovery_pos hc₀ hc₂' hlamBar hf'r hrf).le, hopt_le⟩
  refine ⟨fun ⟨_, hop⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact not_le_of_gt (operatorRecoveryUtility_lt_at_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf hne)
      (hop _ hopt_mem)
  · subst h
    exact ⟨hopt_mem, fun mu _ ↦
      operatorRecoveryUtility_le_at_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf⟩

/-- When $\bar{\mu} < \widehat{\mu}$, `operatorRecoveryReal` is strictly increasing across
$(\mathrm{minStableRecovery}(\bar{\lambda}, r, f, f'), \bar{\mu}]$. -/
theorem strictMonoOn_operatorRecoveryReal_Ioc_of_lt_optimalRecovery
    {c₀ c₂' lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hf'r : f' < r) (hrf : r < f) (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f') :
    StrictMonoOn (operatorRecoveryReal c₀ c₂' r f f' lamBar)
      (Set.Ioc (minStableRecovery lamBar r f f') muBar) :=
  (strictMonoOn_operatorRecoveryReal_Ioc_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf).mono
    (Set.Ioc_subset_Ioc_right hlt.le)

/-- When $\bar{\mu} < \widehat{\mu}$, the derivative of `operatorRecoveryReal` is strictly positive
throughout $(\mathrm{minStableRecovery}(\bar{\lambda}, r, f, f'), \bar{\mu}]$. -/
theorem deriv_operatorRecoveryReal_pos_of_lt_optimalRecovery {c₀ c₂' lamBar muBar r f f' mu : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f')
    (hmu : mu ∈ Set.Ioc (minStableRecovery lamBar r f f') muBar) :
    0 < deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar) mu := by
  have hmu_pos : 0 < mu := (minStableRecovery_pos hlamBar hf'r hrf).trans hmu.1
  rw [deriv_operatorRecoveryReal (sub_pos.mpr hrf).ne' hmu_pos.ne' hmu.1.ne']
  exact (lt_optimalRecovery_iff_operatorRecoveryDeriv_pos hc₀ hc₂' hlamBar hf'r hrf hmu.1).mp
    (hmu.2.trans_lt hlt)

/-- When $\bar{\mu} < \widehat{\mu}$, no stable point in $[0, \bar{\mu}]$ satisfies
$\frac{\partial u_2'(\bar{\lambda}, \mu)}{\partial \mu} = 0$. -/
theorem not_exists_deriv_operatorRecoveryReal_eq_zero_Icc {c₀ c₂' lamBar muBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f') :
    ¬∃ mu ∈ Set.Icc 0 muBar, minStableRecovery lamBar r f f' < mu ∧
      deriv (operatorRecoveryReal c₀ c₂' r f f' lamBar) mu = 0 :=
  fun ⟨_, hmu_Icc, hmu_gt, hder⟩ ↦
    (deriv_operatorRecoveryReal_pos_of_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf hlt
      ⟨hmu_gt, hmu_Icc.2⟩).ne' hder

/-- When $\mu_{\min} < \bar{\mu} < \widehat{\mu}$, the upper bound $\bar{\mu}$ strictly dominates
every distinct $\mu \in [0, \bar{\mu}]$ under `operatorRecoveryUtility`. -/
theorem operatorRecoveryUtility_lt_at_muBar_of_lt_optimalRecovery
    {c₀ c₂' lamBar muBar r f f' mu : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hf'r : f' < r) (hrf : r < f) (hstab : minStableRecovery lamBar r f f' < muBar)
    (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f') (hmu_mem : mu ∈ Set.Icc 0 muBar)
    (hne : mu ≠ muBar) :
    operatorRecoveryUtility c₀ c₂' r f f' lamBar mu <
      operatorRecoveryUtility c₀ c₂' r f f' lamBar muBar := by
  rw [operatorRecoveryUtility_eq_coe_operatorRecoveryReal hf'r hrf hlamBar.le hstab]
  rcases le_or_gt mu (minStableRecovery lamBar r f f') with hle | hgt
  · rw [operatorRecoveryUtility_eq_bot_of_le_minStableRecovery hc₀ hf'r hrf hle]
    exact EReal.bot_lt_coe _
  · rw [operatorRecoveryUtility_eq_coe_operatorRecoveryReal hf'r hrf hlamBar.le hgt]
    exact EReal.coe_lt_coe_iff.mpr
      (strictMonoOn_operatorRecoveryReal_Ioc_of_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf hlt
        ⟨hgt, hmu_mem.2⟩ ⟨hstab, le_rfl⟩ (lt_of_le_of_ne hmu_mem.2 hne))

/-- When $\mu_{\min} < \bar{\mu} < \widehat{\mu}$, $\bar{\mu}$ is a global maximizer of
`operatorRecoveryUtility` on $[0, \bar{\mu}]$. -/
theorem operatorRecoveryUtility_le_at_muBar_of_lt_optimalRecovery
    {c₀ c₂' lamBar muBar r f f' mu : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hf'r : f' < r) (hrf : r < f) (hstab : minStableRecovery lamBar r f f' < muBar)
    (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f') (hmu_mem : mu ∈ Set.Icc 0 muBar) :
    operatorRecoveryUtility c₀ c₂' r f f' lamBar mu ≤
      operatorRecoveryUtility c₀ c₂' r f f' lamBar muBar := by
  rcases eq_or_ne mu muBar with rfl | hne
  · exact le_rfl
  · exact (operatorRecoveryUtility_lt_at_muBar_of_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
      hstab hlt hmu_mem hne).le

/-- When $\mu_{\min} < \bar{\mu} < \widehat{\mu}$, $\bar{\mu}$ is the unique global maximizer of
`operatorRecoveryUtility` on $[0, \bar{\mu}]$. -/
theorem isMaxOn_operatorRecoveryUtility_Icc_iff_eq_muBar
    {c₀ c₂' lamBar muBar r f f' muStar : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hf'r : f' < r) (hrf : r < f) (hstab : minStableRecovery lamBar r f f' < muBar)
    (hlt : muBar < optimalRecovery c₀ c₂' lamBar r f f') :
    (muStar ∈ Set.Icc 0 muBar ∧ ∀ mu ∈ Set.Icc 0 muBar,
      operatorRecoveryUtility c₀ c₂' r f f' lamBar mu ≤
        operatorRecoveryUtility c₀ c₂' r f f' lamBar muStar) ↔
      muStar = muBar := by
  have hmuBar_pos : 0 < muBar := (minStableRecovery_pos hlamBar hf'r hrf).trans hstab
  refine ⟨fun ⟨hmu_mem, hop⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact not_le_of_gt (operatorRecoveryUtility_lt_at_muBar_of_lt_optimalRecovery hc₀ hc₂' hlamBar
      hf'r hrf hstab hlt hmu_mem hne) (hop muBar ⟨hmuBar_pos.le, le_rfl⟩)
  · subst h
    exact ⟨⟨hmuBar_pos.le, le_rfl⟩, fun mu hmu ↦
      operatorRecoveryUtility_le_at_muBar_of_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf hstab
        hlt hmu⟩

/-! ### Section III-C.4: Three Equilibrium Regimes and Nash Equilibrium Characterization -/

/-- Underloaded recovery-game regime $0 \le r \le f'$, in which jamming attacks induce zero queue
accumulation and $(0, 0)$ is the unique Nash equilibrium. -/
def IsUnderloadedRecoveryRegime (r f' : ℝ) : Prop := 0 ≤ r ∧ r ≤ f'

/-- Definitional equality for `IsUnderloadedRecoveryRegime`. -/
theorem isUnderloadedRecoveryRegime_def (r f' : ℝ) :
    IsUnderloadedRecoveryRegime r f' = (0 ≤ r ∧ r ≤ f') := rfl

/-- Logical characterization of `IsUnderloadedRecoveryRegime`. -/
@[simp, grind =]
theorem isUnderloadedRecoveryRegime_iff {r f' : ℝ} :
    IsUnderloadedRecoveryRegime r f' ↔ 0 ≤ r ∧ r ≤ f' := Iff.rfl

/-- Redundant-recovery equilibrium regime: $f' < r < f$, maximal recovery stabilizes maximal
jamming, the unconstrained stationary rate satisfies $\widehat{\mu} \le \bar{\mu}$, and the unit
attacking cost $c_1$ does not exceed the critical queuing-gain ratio at $\widehat{\mu}$. -/
def IsRedundantRecoveryRegime (c₀ c₁ c₂' lamBar muBar r f f' : ℝ) : Prop :=
  f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
    optimalRecovery c₀ c₂' lamBar r f f' ≤ muBar ∧
    c₁ ≤ c₀ * (r - f') * (f' - f) /
      (optimalRecovery c₀ c₂' lamBar r f f' *
        (lamBar * (r - f') + optimalRecovery c₀ c₂' lamBar r f f' * (r - f)))

/-- Definitional equality for `IsRedundantRecoveryRegime`. -/
theorem isRedundantRecoveryRegime_def (c₀ c₁ c₂' lamBar muBar r f f' : ℝ) :
    IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' =
      (f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
        optimalRecovery c₀ c₂' lamBar r f f' ≤ muBar ∧
        c₁ ≤ c₀ * (r - f') * (f' - f) /
          (optimalRecovery c₀ c₂' lamBar r f f' *
            (lamBar * (r - f') + optimalRecovery c₀ c₂' lamBar r f f' * (r - f)))) := rfl

/-- Logical characterization of `IsRedundantRecoveryRegime`. -/
@[grind =]
theorem isRedundantRecoveryRegime_iff {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} :
    IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ↔
      f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
        optimalRecovery c₀ c₂' lamBar r f f' ≤ muBar ∧
        c₁ ≤ c₀ * (r - f') * (f' - f) /
          (optimalRecovery c₀ c₂' lamBar r f f' *
            (lamBar * (r - f') + optimalRecovery c₀ c₂' lamBar r f f' * (r - f))) := Iff.rfl

/-- Exhaustive-recovery equilibrium regime: $f' < r < f$, maximal recovery stabilizes maximal
jamming, the unconstrained stationary rate exceeds the ceiling ($\bar{\mu} < \widehat{\mu}$), and
$c_1$ does not exceed the critical queuing-gain ratio at $\bar{\mu}$. -/
def IsExhaustiveRecoveryRegime (c₀ c₁ c₂' lamBar muBar r f f' : ℝ) : Prop :=
  f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
    muBar < optimalRecovery c₀ c₂' lamBar r f f' ∧
    c₁ ≤ c₀ * (r - f') * (f' - f) / (muBar * (lamBar * (r - f') + muBar * (r - f)))

/-- Definitional equality for `IsExhaustiveRecoveryRegime`. -/
theorem isExhaustiveRecoveryRegime_def (c₀ c₁ c₂' lamBar muBar r f f' : ℝ) :
    IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' =
      (f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
        muBar < optimalRecovery c₀ c₂' lamBar r f f' ∧
        c₁ ≤ c₀ * (r - f') * (f' - f) / (muBar * (lamBar * (r - f') + muBar * (r - f)))) := rfl

/-- Logical characterization of `IsExhaustiveRecoveryRegime`. -/
@[grind =]
theorem isExhaustiveRecoveryRegime_iff {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} :
    IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ↔
      f' < r ∧ r < f ∧ lamBar < muBar * (r - f) / -(r - f') ∧
        muBar < optimalRecovery c₀ c₂' lamBar r f f' ∧
        c₁ ≤ c₀ * (r - f') * (f' - f) /
          (muBar * (lamBar * (r - f') + muBar * (r - f))) := Iff.rfl

/-- Disjointness of `IsUnderloadedRecoveryRegime` and `IsRedundantRecoveryRegime`. -/
theorem not_isUnderloadedRecoveryRegime_and_isRedundantRecoveryRegime
    {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} :
    ¬(IsUnderloadedRecoveryRegime r f' ∧
      IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f') :=
  fun ⟨h₁, h₂⟩ ↦ not_lt_of_ge h₁.2 h₂.1

/-- Disjointness of `IsUnderloadedRecoveryRegime` and `IsExhaustiveRecoveryRegime`. -/
theorem not_isUnderloadedRecoveryRegime_and_isExhaustiveRecoveryRegime
    {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} :
    ¬(IsUnderloadedRecoveryRegime r f' ∧
      IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f') :=
  fun ⟨h₁, h₂⟩ ↦ not_lt_of_ge h₁.2 h₂.1

/-- Disjointness of `IsRedundantRecoveryRegime` and `IsExhaustiveRecoveryRegime`. -/
theorem not_isRedundantRecoveryRegime_and_isExhaustiveRecoveryRegime
    {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} :
    ¬(IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ∧
      IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f') :=
  fun ⟨h₁, h₂⟩ ↦ not_lt_of_ge h₁.2.2.2.1 h₂.2.2.2.1

private theorem recovery_cost_bound_eq_div_lamBar {c₀ r f f' lamBar mu : ℝ}
    (hlamBar : lamBar ≠ 0) :
    c₀ * (r - f') * (f' - f) / (mu * (lamBar * (r - f') + mu * (r - f))) =
      c₀ * meanQueueFormula r lamBar mu f f' / lamBar := by
  rw [meanQueueFormula_def]
  rcases eq_or_ne mu 0 with rfl | hmu
  · simp
  · rcases eq_or_ne (lamBar * (r - f') + mu * (r - f)) 0 with hden | hden
    · simp [hden]
    · field_simp [hlamBar, hmu, hden]

private theorem attacker_best_response_lamBar_iff {c₀ c₁ lamBar mu r f f' : ℝ} (hc₀ : 0 < c₀)
    (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hstab : minStableRecovery lamBar r f f' < mu) :
    (∀ lam ∈ Set.Icc 0 lamBar, attackerRecoveryUtility c₀ c₁ r f f' lam mu ≤
        attackerRecoveryUtility c₀ c₁ r f f' lamBar mu) ↔
      c₁ ≤ c₀ * (r - f') * (f' - f) / (mu * (lamBar * (r - f') + mu * (r - f))) := by
  have hmu_pos : 0 < mu := (minStableRecovery_pos hlamBar hf'r hrf).trans hstab
  have hstab_bar : lamBar * (r - f') < mu * (f - r) := by
    linarith [(minStableRecovery_lt_iff hrf).mp hstab]
  have hstab_lam : ∀ lam ∈ Set.Icc 0 lamBar, (lam + mu) * r < mu * f + lam * f' := fun lam hlam ↦ by
    linarith [mul_le_mul_of_nonneg_right hlam.2 (sub_pos.mpr hf'r).le]
  rw [recovery_cost_bound_eq_div_lamBar hlamBar.ne', le_div_iff₀ hlamBar]
  constructor
  · intro hbr
    have h0 := hbr 0 ⟨le_rfl, hlamBar.le⟩
    rw [attackerRecoveryUtility_of_stable hf'r le_rfl hmu_pos (hstab_lam 0 ⟨le_rfl, hlamBar.le⟩),
      attackerRecoveryUtility_of_stable hf'r hlamBar.le hmu_pos
        (hstab_lam lamBar ⟨hlamBar.le, le_rfl⟩),
      meanQueueFormula_zero_lam, mul_zero, mul_zero, sub_zero, EReal.coe_le_coe_iff] at h0
    linarith
  · intro hc₁ lam hlam
    rw [attackerRecoveryUtility_of_stable hf'r hlam.1 hmu_pos (hstab_lam lam hlam),
      attackerRecoveryUtility_of_stable hf'r hlamBar.le hmu_pos
        (hstab_lam lamBar ⟨hlamBar.le, le_rfl⟩), EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · rw [meanQueueFormula_zero_lam, mul_zero, mul_zero, sub_zero]; linarith
    · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
      · exact le_rfl
      · have hsub := meanQueueFormula_lt_div_mul_of_mem_Ioo hmu_pos hf'r hrf hstab_bar
          ⟨hlam_pos, hlam_lt⟩
        have h1 := mul_lt_mul_of_pos_left hsub hc₀
        have h2 : c₁ * lam = (lam / lamBar) * (c₁ * lamBar) := by field_simp [hlamBar.ne']
        have h3 : (lam / lamBar) * (c₀ * meanQueueFormula r lamBar mu f f' - c₁ * lamBar) ≤
            1 * (c₀ * meanQueueFormula r lamBar mu f f' - c₁ * lamBar) :=
          mul_le_mul_of_nonneg_right ((div_le_one hlamBar).mpr hlam_lt.le) (by linarith)
        linarith

private theorem not_operator_best_response_zero_lam {c₀ c₂' muBar r f f' muStar : ℝ}
    (hc₂' : 0 < c₂') (hr0 : 0 ≤ r) (hrf : r < f) (hmu_pos : 0 < muStar)
    (hmu_le : muStar ≤ muBar)
    (hop : ∀ mu ∈ Set.Icc 0 muBar, operatorRecoveryUtility c₀ c₂' r f f' 0 mu ≤
      operatorRecoveryUtility c₀ c₂' r f f' 0 muStar) : False := by
  let mu₁ := muStar / 2
  have hmu₁_pos : 0 < mu₁ := half_pos hmu_pos
  have hop₁ := hop mu₁ ⟨hmu₁_pos.le, by dsimp only [mu₁]; linarith⟩
  rw [operatorRecoveryUtility_def, operatorRecoveryUtility_def,
    meanQueueLength_zero_lam hr0 hrf hmu₁_pos, meanQueueLength_zero_lam hr0 hrf hmu_pos,
    mul_zero, neg_zero, zero_sub, zero_sub, ← EReal.coe_neg, ← EReal.coe_neg,
    EReal.coe_le_coe_iff] at hop₁
  dsimp only [mu₁] at hop₁; nlinarith

/-- Complete piecewise characterization of pure-strategy Nash equilibria $(\lambda^*, \mu^*)$ in
the recovery-rate security game across all three disjoint parameter regimes. -/
theorem isRecoveryNashEquilibrium_iff {c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar)
    (hr0 : 0 ≤ r) :
    IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar ↔
      (IsUnderloadedRecoveryRegime r f' ∧ lamStar = 0 ∧ muStar = 0) ∨
      (IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ∧
        lamStar = lamBar ∧ muStar = optimalRecovery c₀ c₂' lamBar r f f') ∨
      (IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ∧
        lamStar = lamBar ∧ muStar = muBar) := by
  rw [isRecoveryNashEquilibrium_iff_unilateral]
  constructor
  · rintro ⟨hlam_mem, hmu_mem, hfin, hatt, hop⟩
    rcases le_or_gt r f' with hrf' | hf'r
    · refine Or.inl ⟨⟨hr0, hrf'⟩, ?_, ?_⟩
      · have h0 := hatt 0 ⟨le_rfl, hlamBar.le⟩
        rw [attackerRecoveryUtility_of_le hr0 hrf', attackerRecoveryUtility_of_le hr0 hrf',
          mul_zero, neg_zero, EReal.coe_le_coe_iff] at h0
        nlinarith [hlam_mem.1]
      · have h0 := hop 0 ⟨le_rfl, hmuBar.le⟩
        rw [operatorRecoveryUtility_of_le hr0 hrf', operatorRecoveryUtility_of_le hr0 hrf',
          mul_zero, neg_zero, EReal.coe_le_coe_iff] at h0
        nlinarith [hmu_mem.1]
    · rcases meanQueueLength_ne_top_iff.mp hfin with ⟨-, hle⟩ | ⟨-, hmu_pos, -, hstab_star⟩
      · exact absurd hle (not_le_of_gt hf'r)
      have hrf : r < f := by
        by_contra hge; have := not_lt.mp hge; nlinarith [hlam_mem.1]
      have hstab_bar_star : minStableRecovery lamBar r f f' < muStar := by
        rw [minStableRecovery_lt_iff hrf]
        by_contra hnot
        have htop_bar : attackerRecoveryUtility c₀ c₁ r f f' lamBar muStar = ⊤ := by
          rw [attackerRecoveryUtility_def,
            meanQueueLength_eq_top_of_unstable hf'r (Or.inr (Or.inr (not_lt.mp hnot))),
            EReal.coe_mul_top_of_pos hc₀, EReal.top_sub_coe]
        have hfin_att : attackerRecoveryUtility c₀ c₁ r f f' lamStar muStar ≠ ⊤ := by
          rw [attackerRecoveryUtility_of_stable hf'r hlam_mem.1 hmu_pos hstab_star]
          exact EReal.coe_ne_top _
        exact hfin_att (top_le_iff.mp (htop_bar ▸ hatt lamBar ⟨hlamBar.le, le_rfl⟩))
      have hstab_muBar : minStableRecovery lamBar r f f' < muBar :=
        hstab_bar_star.trans_le hmu_mem.2
      have h2a := (lt_recoveryStability_iff_minStableRecovery_lt hf'r hrf).mpr hstab_muBar
      have hlam_pos : 0 < lamStar := by
        rcases eq_or_lt_of_le hlam_mem.1 with rfl | hpos
        · exact False.elim (not_operator_best_response_zero_lam hc₂' hr0 hrf hmu_pos hmu_mem.2 hop)
        · exact hpos
      have hlam_eq : lamStar = lamBar := by
        rcases eq_or_lt_of_le hlam_mem.2 with heq | hlt
        · exact heq
        · exfalso
          have hstab_bar' := (minStableRecovery_lt_iff hrf).mp hstab_bar_star
          have hsub := meanQueueFormula_lt_div_mul_of_mem_Ioo hmu_pos hf'r hrf (by linarith)
            ⟨hlam_pos, hlt⟩
          have h1 := mul_lt_mul_of_pos_left hsub hc₀
          have h2 : c₁ * lamStar = (lamStar / lamBar) * (c₁ * lamBar) := by
            field_simp [hlamBar.ne']
          have hatt0 := hatt 0 ⟨le_rfl, hlamBar.le⟩
          have hattB := hatt lamBar ⟨hlamBar.le, le_rfl⟩
          rw [attackerRecoveryUtility_zero_lam hr0 hrf hmu_pos,
            attackerRecoveryUtility_of_stable hf'r hlam_mem.1 hmu_pos hstab_star,
            ← EReal.coe_zero, EReal.coe_le_coe_iff] at hatt0
          rw [attackerRecoveryUtility_of_stable hf'r hlamBar.le hmu_pos hstab_bar',
            attackerRecoveryUtility_of_stable hf'r hlam_mem.1 hmu_pos hstab_star,
            EReal.coe_le_coe_iff] at hattB
          rcases le_or_gt (c₀ * meanQueueFormula r lamBar muStar f f' - c₁ * lamBar) 0 with
            hle | hgt
          · linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hlam_pos hlamBar).le hle]
          · linarith [mul_lt_mul_of_pos_right ((div_lt_one hlamBar).mpr hlt) hgt]
      subst lamStar
      have hc₁_le := (attacker_best_response_lamBar_iff hc₀ hlamBar hf'r hrf hstab_bar_star).mp hatt
      rcases le_or_gt (optimalRecovery c₀ c₂' lamBar r f f') muBar with hopt_le | hopt_gt
      · have hmu_eq := (isMaxOn_operatorRecoveryUtility_Icc_iff_eq_optimalRecovery hc₀ hc₂'
          hlamBar hf'r hrf hopt_le).mp ⟨hmu_mem, hop⟩
        subst muStar
        exact Or.inr (Or.inl ⟨⟨hf'r, hrf, h2a, hopt_le, hc₁_le⟩, rfl, rfl⟩)
      · have hmu_eq : muStar = muBar := by
          by_contra hne
          exact not_le_of_gt (operatorRecoveryUtility_lt_at_muBar_of_lt_optimalRecovery hc₀ hc₂'
            hlamBar hf'r hrf hstab_muBar hopt_gt hmu_mem hne) (hop muBar ⟨hmuBar.le, le_rfl⟩)
        subst muStar
        exact Or.inr (Or.inr ⟨⟨hf'r, hrf, h2a, hopt_gt, hc₁_le⟩, rfl, rfl⟩)
  · rintro (⟨⟨_, hrf'⟩, rfl, rfl⟩ | ⟨⟨hf'r, hrf, _, hopt_le, hc₁_le⟩, rfl, rfl⟩ |
        ⟨⟨hf'r, hrf, h2a, hopt_gt, hc₁_le⟩, rfl, rfl⟩)
    · refine ⟨⟨le_rfl, hlamBar.le⟩, ⟨le_rfl, hmuBar.le⟩, ?_, ?_, ?_⟩
      · rw [meanQueueLength_of_le hr0 hrf']; exact EReal.zero_ne_top
      · intro lam hlam
        rw [attackerRecoveryUtility_of_le hr0 hrf', attackerRecoveryUtility_of_le hr0 hrf',
          mul_zero, neg_zero, EReal.coe_le_coe_iff]; nlinarith [hlam.1]
      · intro mu hmu
        rw [operatorRecoveryUtility_of_le hr0 hrf', operatorRecoveryUtility_of_le hr0 hrf',
          mul_zero, neg_zero, EReal.coe_le_coe_iff]; nlinarith [hmu.1]
    · have hopt_gt := minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf
      have hopt_pos := optimalRecovery_pos hc₀ hc₂' hlamBar hf'r hrf
      refine ⟨⟨hlamBar.le, le_rfl⟩, ⟨hopt_pos.le, hopt_le⟩, ?_,
        (attacker_best_response_lamBar_iff hc₀ hlamBar hf'r hrf hopt_gt).mpr hc₁_le,
        fun mu _ ↦ operatorRecoveryUtility_le_at_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf⟩
      rw [meanQueueLength_of_stable hf'r hlamBar.le hopt_pos
        ((minStableRecovery_lt_iff hrf).mp hopt_gt)]
      exact EReal.coe_ne_top _
    · have hstab_muBar := (lt_recoveryStability_iff_minStableRecovery_lt hf'r hrf).mp h2a
      refine ⟨⟨hlamBar.le, le_rfl⟩, ⟨hmuBar.le, le_rfl⟩, ?_,
        (attacker_best_response_lamBar_iff hc₀ hlamBar hf'r hrf hstab_muBar).mpr hc₁_le,
        fun mu hmu ↦ operatorRecoveryUtility_le_at_muBar_of_lt_optimalRecovery hc₀ hc₂' hlamBar
          hf'r hrf hstab_muBar hopt_gt hmu⟩
      rw [meanQueueLength_of_stable hf'r hlamBar.le hmuBar
        ((minStableRecovery_lt_iff hrf).mp hstab_muBar)]
      exact EReal.coe_ne_top _

/-- Necessary and sufficient three-regime characterization for the existence of a pure-strategy
Nash equilibrium in the recovery-rate security game. -/
theorem exists_isRecoveryNashEquilibrium_iff {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar) (hr0 : 0 ≤ r) :
    (∃ lamStar muStar, IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar) ↔
      IsUnderloadedRecoveryRegime r f' ∨
      IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ∨
      IsExhaustiveRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' := by
  constructor
  · rintro ⟨lamStar, muStar, hNE⟩
    rcases (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mp hNE with
      ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, 0, (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mpr
        (Or.inl ⟨h, rfl, rfl⟩)⟩
    · exact ⟨lamBar, optimalRecovery c₀ c₂' lamBar r f f',
        (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mpr
          (Or.inr (Or.inl ⟨h, rfl, rfl⟩))⟩
    · exact ⟨lamBar, muBar,
        (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mpr
          (Or.inr (Or.inr ⟨h, rfl, rfl⟩))⟩

/-- Uniqueness of the pure-strategy Nash equilibrium in the recovery-rate security game whenever an
equilibrium exists. -/
theorem existsUnique_isRecoveryNashEquilibrium {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar) (hr0 : 0 ≤ r)
    (hex : ∃ lamStar muStar,
      IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar) :
    ∃! p : ℝ × ℝ, IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' p.1 p.2 := by
  obtain ⟨lam₀, mu₀, h₀⟩ := hex
  refine ⟨(lam₀, mu₀), h₀, fun ⟨lam₁, mu₁⟩ h₁ ↦ ?_⟩
  have c0 := (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mp h₀
  have c1 := (isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0).mp h₁
  rcases c0 with ⟨hu0, hl0, hm0⟩ | ⟨hr0', hl0, hm0⟩ | ⟨he0, hl0, hm0⟩ <;>
    rcases c1 with ⟨hu1, hl1, hm1⟩ | ⟨hr1, hl1, hm1⟩ | ⟨he1, hl1, hm1⟩
  · exact Prod.ext (hl1.trans hl0.symm) (hm1.trans hm0.symm)
  · exact absurd ⟨hu0, hr1⟩ not_isUnderloadedRecoveryRegime_and_isRedundantRecoveryRegime
  · exact absurd ⟨hu0, he1⟩ not_isUnderloadedRecoveryRegime_and_isExhaustiveRecoveryRegime
  · exact absurd ⟨hu1, hr0'⟩ not_isUnderloadedRecoveryRegime_and_isRedundantRecoveryRegime
  · exact Prod.ext (hl1.trans hl0.symm) (hm1.trans hm0.symm)
  · exact absurd ⟨hr0', he1⟩ not_isRedundantRecoveryRegime_and_isExhaustiveRecoveryRegime
  · exact absurd ⟨hu1, he0⟩ not_isUnderloadedRecoveryRegime_and_isExhaustiveRecoveryRegime
  · exact absurd ⟨hr1, he0⟩ not_isRedundantRecoveryRegime_and_isExhaustiveRecoveryRegime
  · exact Prod.ext (hl1.trans hl0.symm) (hm1.trans hm0.symm)

/-! ### Section III-C.5: Idle-Boundary Convention Invariance at $(0, 0)$ -/

/-- Alternative boundary-convention queuing delay that assigns $0$ whenever $\lambda = 0$ and
$0 \le r < f$ (including at $(\lambda, \mu) = (0, 0)$), and agrees with `meanQueueLength`
otherwise. -/
noncomputable def meanQueueLengthZeroIdle (r lam mu f f' : ℝ) : EReal :=
  if lam = 0 ∧ 0 ≤ r ∧ r < f then 0 else meanQueueLength r lam mu f f'

/-- Definitional expansion of `meanQueueLengthZeroIdle`. -/
theorem meanQueueLengthZeroIdle_def (r lam mu f f' : ℝ) :
    meanQueueLengthZeroIdle r lam mu f f' =
      if lam = 0 ∧ 0 ≤ r ∧ r < f then 0 else meanQueueLength r lam mu f f' := rfl

/-- Attacker utility under the `meanQueueLengthZeroIdle` convention. -/
noncomputable def attackerRecoveryUtilityZeroIdle (c₀ c₁ r f f' lam mu : ℝ) : EReal :=
  (c₀ : EReal) * meanQueueLengthZeroIdle r lam mu f f' - ((c₁ * lam : ℝ) : EReal)

/-- Definitional expansion of `attackerRecoveryUtilityZeroIdle`. -/
theorem attackerRecoveryUtilityZeroIdle_def (c₀ c₁ r f f' lam mu : ℝ) :
    attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' lam mu =
      (c₀ : EReal) * meanQueueLengthZeroIdle r lam mu f f' - ((c₁ * lam : ℝ) : EReal) := rfl

/-- System operator utility under the `meanQueueLengthZeroIdle` convention. -/
noncomputable def operatorRecoveryUtilityZeroIdle (c₀ c₂' r f f' lam mu : ℝ) : EReal :=
  -((c₀ : EReal) * meanQueueLengthZeroIdle r lam mu f f') - ((c₂' * mu : ℝ) : EReal)

/-- Definitional expansion of `operatorRecoveryUtilityZeroIdle`. -/
theorem operatorRecoveryUtilityZeroIdle_def (c₀ c₂' r f f' lam mu : ℝ) :
    operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' lam mu =
      -((c₀ : EReal) * meanQueueLengthZeroIdle r lam mu f f') - ((c₂' * mu : ℝ) : EReal) := rfl

/-- Two-player payoff map on `Fin 2` under the `meanQueueLengthZeroIdle` convention. -/
noncomputable def recoveryGamePayoffZeroIdle (c₀ c₁ c₂' r f f' : ℝ) :
    Fin 2 → (Fin 2 → ℝ) → EReal :=
  fun i x ↦ if i = 0 then attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' (x 0) (x 1)
    else operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' (x 0) (x 1)

/-- Definitional expansion of `recoveryGamePayoffZeroIdle`. -/
theorem recoveryGamePayoffZeroIdle_def (c₀ c₁ c₂' r f f' : ℝ) :
    recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f' = fun i x ↦
      if i = 0 then attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' (x 0) (x 1)
      else operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' (x 0) (x 1) := rfl

/-- Player $0$ (attacker) payoff in `recoveryGamePayoffZeroIdle`. -/
@[simp, grind =]
theorem recoveryGamePayoffZeroIdle_zero (c₀ c₁ c₂' r f f' : ℝ) (x : Fin 2 → ℝ) :
    recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f' 0 x =
      attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' (x 0) (x 1) := rfl

/-- Player $1$ (system operator) payoff in `recoveryGamePayoffZeroIdle`. -/
@[simp, grind =]
theorem recoveryGamePayoffZeroIdle_one (c₀ c₁ c₂' r f f' : ℝ) (x : Fin 2 → ℝ) :
    recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f' 1 x =
      operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' (x 0) (x 1) := rfl

/-- Pure-strategy Nash equilibrium predicate under the `meanQueueLengthZeroIdle` convention. -/
def IsRecoveryNashEquilibriumZeroIdle
    (c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (recoveryStrategySet lamBar muBar)
    (recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f') ![lamStar, muStar] ∧
    meanQueueLengthZeroIdle r lamStar muStar f f' ≠ ⊤

/-- Definitional equality for `IsRecoveryNashEquilibriumZeroIdle`. -/
theorem isRecoveryNashEquilibriumZeroIdle_def
    (c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ) :
    IsRecoveryNashEquilibriumZeroIdle c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar =
      (GameTheory.IsNashEquilibriumOn (recoveryStrategySet lamBar muBar)
        (recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f') ![lamStar, muStar] ∧
        meanQueueLengthZeroIdle r lamStar muStar f f' ≠ ⊤) := rfl

private theorem meanQueueLengthZeroIdle_eq_of_lam_ne_zero {r lam mu f f' : ℝ} (hlam : lam ≠ 0) :
    meanQueueLengthZeroIdle r lam mu f f' = meanQueueLength r lam mu f f' := by
  rw [meanQueueLengthZeroIdle_def, ite_eq_right (fun h ↦ hlam h.1)]

private theorem meanQueueLengthZeroIdle_eq_of_mu_pos {r lam mu f f' : ℝ} (hmu : 0 < mu) :
    meanQueueLengthZeroIdle r lam mu f f' = meanQueueLength r lam mu f f' := by
  rw [meanQueueLengthZeroIdle_def]; split_ifs with h
  · rcases h with ⟨rfl, hr0, hrf⟩
    exact (meanQueueLength_zero_lam (f' := f') hr0 hrf hmu).symm
  · rfl

private theorem recoveryGamePayoffZeroIdle_eq_of_queue_eq {c₀ c₁ c₂' r f f' : ℝ}
    (heq : ∀ lam mu, meanQueueLengthZeroIdle r lam mu f f' = meanQueueLength r lam mu f f') :
    recoveryGamePayoffZeroIdle c₀ c₁ c₂' r f f' = recoveryGamePayoff c₀ c₁ c₂' r f f' := by
  ext i x; rw [recoveryGamePayoffZeroIdle_def, recoveryGamePayoff_def]; dsimp only
  split_ifs <;> simp [attackerRecoveryUtilityZeroIdle_def, attackerRecoveryUtility_def,
    operatorRecoveryUtilityZeroIdle_def, operatorRecoveryUtility_def, heq]

/-- Exact invariance of pure-strategy Nash equilibria under the zero-idle boundary convention at
$(0, 0)$: when $f' < r < f$, $(0, 0)$ still fails attacker unilateral optimality because deviating
to $\bar{\lambda} > 0$ yields $\top > 0$. -/
theorem isRecoveryNashEquilibriumZeroIdle_iff
    {c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂')
    (hlamBar : 0 < lamBar) (hr0 : 0 ≤ r) :
    IsRecoveryNashEquilibriumZeroIdle c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar ↔
      IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  rcases le_or_gt r f' with hrf' | hf'r
  · have heq : ∀ lam mu, meanQueueLengthZeroIdle r lam mu f f' = meanQueueLength r lam mu f f' :=
      fun lam mu ↦ by rw [meanQueueLengthZeroIdle_def, meanQueueLength_of_le hr0 hrf', ite_self]
    rw [isRecoveryNashEquilibriumZeroIdle_def, isRecoveryNashEquilibrium_def,
      recoveryGamePayoffZeroIdle_eq_of_queue_eq heq, heq]
  · rcases le_or_gt f r with hfr | hrf
    · have heq : ∀ lam mu, meanQueueLengthZeroIdle r lam mu f f' = meanQueueLength r lam mu f f' :=
        fun lam mu ↦ by
          rw [meanQueueLengthZeroIdle_def, ite_eq_right (fun h ↦ not_lt_of_ge hfr h.2.2)]
      rw [isRecoveryNashEquilibriumZeroIdle_def, isRecoveryNashEquilibrium_def,
        recoveryGamePayoffZeroIdle_eq_of_queue_eq heq, heq]
    · rcases eq_or_ne lamStar 0 with rfl | hlam_ne
      · constructor
        · rintro ⟨hNE, -⟩
          have hmu_mem : muStar ∈ Set.Icc 0 muBar := by simpa using hNE.mem 1
          rcases eq_or_lt_of_le hmu_mem.1 with rfl | hmu_pos
          · have hbr : attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' lamBar 0 ≤
                attackerRecoveryUtilityZeroIdle c₀ c₁ r f f' 0 0 := by
              simpa [Function.update] using hNE.le (i := 0) (y := lamBar) (by simp [hlamBar.le])
            rw [attackerRecoveryUtilityZeroIdle_def, attackerRecoveryUtilityZeroIdle_def,
              meanQueueLengthZeroIdle_eq_of_lam_ne_zero hlamBar.ne',
              meanQueueLength_eq_top_of_unstable hf'r (Or.inl le_rfl),
              EReal.coe_mul_top_of_pos hc₀, EReal.top_sub_coe, meanQueueLengthZeroIdle_def,
              ite_eq_left ⟨rfl, hr0, hrf⟩, mul_zero, mul_zero, EReal.coe_zero, sub_zero] at hbr
            exact False.elim (EReal.zero_ne_top (top_le_iff.mp hbr))
          · refine False.elim (not_operator_best_response_zero_lam (c₀ := c₀) (f' := f') hc₂' hr0
              hrf hmu_pos hmu_mem.2 fun mu hmu ↦ ?_)
            rcases eq_or_lt_of_le hmu.1 with rfl | hpos
            · rw [operatorRecoveryUtility_eq_bot_of_unstable hc₀ hf'r (Or.inl le_rfl)]
              exact bot_le
            · have hbr : operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' 0 mu ≤
                  operatorRecoveryUtilityZeroIdle c₀ c₂' r f f' 0 muStar := by
                simpa [Function.update] using hNE.le (i := 1) (y := mu) (by simpa using hmu)
              simpa [operatorRecoveryUtilityZeroIdle_def, operatorRecoveryUtility_def,
                meanQueueLengthZeroIdle_eq_of_mu_pos hpos,
                meanQueueLengthZeroIdle_eq_of_mu_pos hmu_pos] using hbr
        · intro hNE
          rw [isRecoveryNashEquilibrium_iff_unilateral] at hNE
          rcases hNE with ⟨-, hmu_mem, hfin, -, hop⟩
          rcases meanQueueLength_ne_top_iff.mp hfin with ⟨-, hle⟩ | ⟨-, hmu_pos, -, -⟩
          · exact False.elim (not_lt_of_ge hle hf'r)
          · exact False.elim
              (not_operator_best_response_zero_lam hc₂' hr0 hrf hmu_pos hmu_mem.2 hop)
      · have hq_star := meanQueueLengthZeroIdle_eq_of_lam_ne_zero (r := r) (mu := muStar)
          (f := f) (f' := f') hlam_ne
        have hmu_pos_of_fin : meanQueueLength r lamStar muStar f f' ≠ ⊤ → 0 < muStar :=
          fun hfin ↦ by
            rcases meanQueueLength_ne_top_iff.mp hfin with ⟨-, hle⟩ | ⟨-, hpos, -, -⟩
            · exact absurd hle (not_le_of_gt hf'r)
            · exact hpos
        rw [isRecoveryNashEquilibriumZeroIdle_def, isRecoveryNashEquilibrium_def, hq_star]
        simp only [GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two]
        constructor <;> rintro ⟨⟨hl, b0, b1⟩, hfin⟩ <;>
          refine ⟨⟨hl, fun y hy ↦ ?_, fun y hy ↦ ?_⟩, hfin⟩
        · simpa [Function.update, attackerRecoveryUtilityZeroIdle_def, attackerRecoveryUtility_def,
            meanQueueLengthZeroIdle_eq_of_mu_pos (hmu_pos_of_fin hfin)] using b0 y hy
        · simpa [Function.update, operatorRecoveryUtilityZeroIdle_def, operatorRecoveryUtility_def,
            meanQueueLengthZeroIdle_eq_of_lam_ne_zero hlam_ne] using b1 y hy
        · simpa [Function.update, attackerRecoveryUtilityZeroIdle_def, attackerRecoveryUtility_def,
            meanQueueLengthZeroIdle_eq_of_mu_pos (hmu_pos_of_fin hfin)] using b0 y hy
        · simpa [Function.update, operatorRecoveryUtilityZeroIdle_def, operatorRecoveryUtility_def,
            meanQueueLengthZeroIdle_eq_of_lam_ne_zero hlam_ne] using b1 y hy

/-! ### Section III-C.6: Comparative Technological-Cost Regimes and Rational Benchmarks -/

/-- When $f' < r < f$, maximal recovery stabilizes maximal jamming, $c_2' > 0$ is fixed, and the
attack cost $c_1 > 0$ is sufficiently small ($c_1 \le B(\min(\widehat{\mu}, \bar{\mu}))$), a
pure-strategy Nash equilibrium exists. -/
theorem exists_isRecoveryNashEquilibrium_of_small_attack_cost {c₀ c₁ c₂' lamBar muBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar)
    (hr0 : 0 ≤ r) (hf'r : f' < r) (hrf : r < f) (hstab : lamBar < muBar * (r - f) / -(r - f'))
    (hc₁_le : c₁ ≤ c₀ * (r - f') * (f' - f) /
      ((min (optimalRecovery c₀ c₂' lamBar r f f') muBar) *
        (lamBar * (r - f') + (min (optimalRecovery c₀ c₂' lamBar r f f') muBar) * (r - f)))) :
    ∃ lamStar muStar, IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  rw [exists_isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0]
  rcases le_or_gt (optimalRecovery c₀ c₂' lamBar r f f') muBar with hle | hgt
  · rw [min_eq_left hle] at hc₁_le; exact Or.inr (Or.inl ⟨hf'r, hrf, hstab, hle, hc₁_le⟩)
  · rw [min_eq_right hgt.le] at hc₁_le; exact Or.inr (Or.inr ⟨hf'r, hrf, hstab, hgt, hc₁_le⟩)

/-- Strict positivity of the small-attack-cost threshold $B(\min(\widehat{\mu}, \bar{\mu}))$. -/
theorem recoveryAttackCostThreshold_pos {c₀ c₂' lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f)
    (hstab : lamBar < muBar * (r - f) / -(r - f')) :
    0 < c₀ * (r - f') * (f' - f) /
      ((min (optimalRecovery c₀ c₂' lamBar r f f') muBar) *
        (lamBar * (r - f') + (min (optimalRecovery c₀ c₂' lamBar r f f') muBar) * (r - f))) := by
  have hstab_bar := (lt_recoveryStability_iff_minStableRecovery_lt hf'r hrf).mp hstab
  have hmin_gt := lt_min (minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf) hstab_bar
  have hmu_pos := (minStableRecovery_pos hlamBar hf'r hrf).trans hmin_gt
  rw [recovery_cost_bound_eq_div_lamBar hlamBar.ne']
  exact div_pos (mul_pos hc₀
    (meanQueueFormula_pos hlamBar hmu_pos hf'r ((minStableRecovery_lt_iff hrf).mp hmin_gt)))
    hlamBar

/-- When $f' < r < f$, $c_2' > 0$ is fixed, and the attack cost $c_1$ exceeds
$B(\min(\widehat{\mu}, \bar{\mu}))$, no pure-strategy Nash equilibrium exists. -/
theorem not_exists_isRecoveryNashEquilibrium_of_large_attack_cost
    {c₀ c₁ c₂' lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀) (hc₂' : 0 < c₂') (hlamBar : 0 < lamBar)
    (hmuBar : 0 < muBar) (hr0 : 0 ≤ r) (hf'r : f' < r) (hrf : r < f)
    (hstab : lamBar < muBar * (r - f) / -(r - f'))
    (hc₁_gt : c₀ * (r - f') * (f' - f) /
      ((min (optimalRecovery c₀ c₂' lamBar r f f') muBar) *
        (lamBar * (r - f') + (min (optimalRecovery c₀ c₂' lamBar r f f') muBar) * (r - f))) <
        c₁) :
    ¬∃ lamStar muStar, IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  have hc₁ := (recoveryAttackCostThreshold_pos hc₀ hc₂' hlamBar hf'r hrf hstab).trans hc₁_gt
  rw [exists_isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar hmuBar hr0]
  rintro (hu | hr_reg | he_reg)
  · exact not_lt_of_ge hu.2 hf'r
  · rw [min_eq_left hr_reg.2.2.2.1] at hc₁_gt; exact not_le_of_gt hc₁_gt hr_reg.2.2.2.2
  · rw [min_eq_right he_reg.2.2.2.1.le] at hc₁_gt; exact not_le_of_gt hc₁_gt he_reg.2.2.2.2

/-- When $f' < r < f$, maximal recovery stabilizes maximal jamming, and $c_1$ exceeds the ceiling
threshold $B(\bar{\mu})$, there exists $c_{2,\max}' > 0$ such that for all $0 < c_2' < c_{2,\max}'$,
$\bar{\mu} < \widehat{\mu}$ holds and no pure-strategy Nash equilibrium exists. -/
theorem exists_c₂'_bound_not_exists_isRecoveryNashEquilibrium {c₀ c₁ lamBar muBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar) (hr0 : 0 ≤ r) (hf'r : f' < r)
    (hrf : r < f) (hstab : lamBar < muBar * (r - f) / -(r - f'))
    (hc₁_gt : c₀ * (r - f') * (f' - f) / (muBar * (lamBar * (r - f') + muBar * (r - f))) < c₁) :
    ∃ c₂'Max > 0, ∀ c₂', 0 < c₂' → c₂' < c₂'Max →
      muBar < optimalRecovery c₀ c₂' lamBar r f f' ∧
      ¬∃ lamStar muStar,
        IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  have hstab_bar := (lt_recoveryStability_iff_minStableRecovery_lt hf'r hrf).mp hstab
  let muMin := minStableRecovery lamBar r f f'
  let K := lamBar * (r - f') * (f - f') / (f - r)
  let c₂'Max := c₀ * (K * (2 * muBar - muMin) / (muBar ^ 2 * (muBar - muMin) ^ 2))
  have hneg := deriv_meanQueueFormula_recovery_neg hlamBar hf'r hrf
    (by rwa [← minStableRecovery_def])
  dsimp only at hneg; rw [← minStableRecovery_def] at hneg
  have hpos_frac : 0 < K * (2 * muBar - muMin) / (muBar ^ 2 * (muBar - muMin) ^ 2) := by
    have hneg' : -(K * (2 * muBar - muMin) / (muBar ^ 2 * (muBar - muMin) ^ 2)) < 0 := by
      convert hneg using 1; dsimp only [K, muMin]; ring
    linarith
  have hc₁_pos : 0 < c₁ := by
    have hB_pos : 0 < c₀ * (r - f') * (f' - f) /
        (muBar * (lamBar * (r - f') + muBar * (r - f))) := by
      rw [recovery_cost_bound_eq_div_lamBar hlamBar.ne']
      exact div_pos (mul_pos hc₀
        (meanQueueFormula_pos hlamBar hmuBar hf'r ((minStableRecovery_lt_iff hrf).mp hstab_bar)))
        hlamBar
    exact hB_pos.trans hc₁_gt
  refine ⟨c₂'Max, mul_pos hc₀ hpos_frac, fun c₂' hc₂'_pos hc₂'_lt ↦ ?_⟩
  have hlt_opt : muBar < optimalRecovery c₀ c₂' lamBar r f f' := by
    rw [lt_optimalRecovery_iff_operatorRecoveryDeriv_pos hc₀ hc₂'_pos hlamBar hf'r hrf hstab_bar,
      operatorRecoveryDeriv_def]
    dsimp only [c₂'Max, K, muMin] at hc₂'_lt; linarith
  refine ⟨hlt_opt, ?_⟩
  rw [exists_isRecoveryNashEquilibrium_iff hc₀ hc₁_pos hc₂'_pos hlamBar hmuBar hr0]
  rintro (hu | hr_reg | he_reg)
  · exact not_lt_of_ge hu.2 hf'r
  · exact not_lt_of_ge hr_reg.2.2.2.1 hlt_opt
  · exact not_le_of_gt hc₁_gt he_reg.2.2.2.2

/-- As recovery cost $c_2' \to +\infty$, `optimalRecovery` converges to `minStableRecovery` from
above. -/
theorem tendsto_optimalRecovery_atTop_c₂' {c₀ lamBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hlamBar : 0 < lamBar) (hf'r : f' < r) (hrf : r < f) :
    Filter.Tendsto (fun c₂' ↦ optimalRecovery c₀ c₂' lamBar r f f') Filter.atTop
      (nhdsWithin (minStableRecovery lamBar r f f')
        (Set.Ioi (minStableRecovery lamBar r f f'))) := by
  let muMin := minStableRecovery lamBar r f f'
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, ?_⟩
  · let mu₁ := muMin + ε / 2
    have hmu₁ : muMin < mu₁ := by dsimp only [mu₁]; linarith
    let K := lamBar * (r - f') * (f - f') / (f - r)
    let M := max 1 (c₀ * (K * (2 * mu₁ - muMin) / (mu₁ ^ 2 * (mu₁ - muMin) ^ 2)) + 1)
    refine ⟨M, fun c₂' hc₂' ↦ ?_⟩
    have hc₂'_pos : 0 < c₂' := zero_lt_one.trans_le ((le_max_left _ _).trans hc₂')
    have hopt_gt := minStableRecovery_lt_optimalRecovery hc₀ hc₂'_pos hlamBar hf'r hrf
    have hopt_lt : optimalRecovery c₀ c₂' lamBar r f f' < mu₁ := by
      rw [optimalRecovery_lt_iff_operatorRecoveryDeriv_neg hc₀ hc₂'_pos hlamBar hf'r hrf hmu₁,
        operatorRecoveryDeriv_def]
      have hM := (le_max_right 1 _).trans hc₂'
      dsimp only [K, muMin] at hM; linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hopt_gt)]
    dsimp only [mu₁, muMin] at hopt_lt ⊢; linarith
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c₂' hc₂'
    exact minStableRecovery_lt_optimalRecovery hc₀ hc₂' hlamBar hf'r hrf

/-- When $f' < r < f$, maximal recovery stabilizes maximal jamming, and $c_1 > 0$ is fixed, there
exists $c_{2,\min}' > 0$ such that for all $c_2' \ge c_{2,\min}'$, the redundant-recovery regime
holds and a pure-strategy Nash equilibrium exists. -/
theorem exists_c₂'_isRecoveryNashEquilibrium {c₀ c₁ lamBar muBar r f f' : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hlamBar : 0 < lamBar) (hmuBar : 0 < muBar) (hr0 : 0 ≤ r) (hf'r : f' < r)
    (hrf : r < f) (hstab : lamBar < muBar * (r - f) / -(r - f')) :
    ∃ c₂'Min > 0, ∀ c₂' ≥ c₂'Min,
      IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' ∧
      ∃ lamStar muStar,
        IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  let muMin := minStableRecovery lamBar r f f'
  have hmuMin_pos : 0 < muMin := minStableRecovery_pos hlamBar hf'r hrf
  have hstab_bar := (lt_recoveryStability_iff_minStableRecovery_lt hf'r hrf).mp hstab
  have hfr : 0 < f - r := sub_pos.mpr hrf
  have hA_pos : 0 < c₀ * (f - f') / lamBar := div_pos (mul_pos hc₀ (by linarith)) hlamBar
  have hB_top : Filter.Tendsto
      (fun mu ↦ c₀ * (r - f') * (f' - f) / (mu * (lamBar * (r - f') + mu * (r - f))))
      (nhdsWithin muMin (Set.Ioi muMin)) Filter.atTop := by
    have hinv_top := tendsto_inv_nhdsGT_zero.comp (tendsto_sub_nhdsWithin_Ioi muMin)
    let A := c₀ * (f - f') / lamBar
    have hlin_top : Filter.Tendsto (fun mu ↦ A * (mu - muMin)⁻¹ - A * muMin⁻¹)
        (nhdsWithin muMin (Set.Ioi muMin)) Filter.atTop :=
      Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hA_pos hinv_top) tendsto_const_nhds
    refine Filter.tendsto_atTop_mono' _ ?_ hlin_top
    filter_upwards [self_mem_nhdsWithin] with mu hmu
    have hmu_pos : 0 < mu := hmuMin_pos.trans hmu
    have hsub_pos : 0 < mu - muMin := sub_pos.mpr hmu
    rw [recovery_cost_bound_eq_div_lamBar hlamBar.ne', meanQueueFormula_recovery_eq_div hfr.ne']
    have hK : lamBar * (r - f') * (f - f') / (f - r) = muMin * (f - f') := by
      dsimp only [muMin]; rw [minStableRecovery_def]; ring
    have hm : lamBar * (r - f') / (f - r) = muMin := rfl
    rw [hK, hm]
    have hident : c₀ * (muMin * (f - f') / (mu * (mu - muMin))) / lamBar =
        A * ((mu - muMin)⁻¹ - mu⁻¹) := by
      dsimp only [A]; field_simp [hlamBar.ne', hmu_pos.ne', hsub_pos.ne']; ring
    rw [hident]
    linarith [mul_le_mul_of_nonneg_left (inv_anti₀ hmuMin_pos hmu.le) hA_pos.le]
  have htend := tendsto_optimalRecovery_atTop_c₂' hc₀ hlamBar hf'r hrf
  have hev_le : ∀ᶠ c₂' in Filter.atTop, optimalRecovery c₀ c₂' lamBar r f f' ≤ muBar := by
    filter_upwards [(htend.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hstab_bar)] with
      c₂' hc₂' using hc₂'.le
  have hev_c₁ := (hB_top.comp htend).eventually (Filter.eventually_ge_atTop c₁)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hev_le.and hev_c₁)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left 1 M), fun c₂' hc₂' ↦ ?_⟩
  have hc₂'_pos : 0 < c₂' := zero_lt_one.trans_le ((le_max_left 1 M).trans hc₂')
  obtain ⟨hopt_le, hc₁_le⟩ := hM c₂' ((le_max_right 1 M).trans hc₂')
  have hred : IsRedundantRecoveryRegime c₀ c₁ c₂' lamBar muBar r f f' :=
    ⟨hf'r, hrf, hstab, hopt_le, hc₁_le⟩
  exact ⟨hred,
    (exists_isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂'_pos hlamBar hmuBar hr0).mpr
      (Or.inr (Or.inl hred))⟩

/-! ### Section III-C.7: Concrete Rational Benchmarks -/

/-- Underloaded rational benchmark ($r = \frac{1}{10} \le \frac{1}{5} = f'$). -/
theorem isUnderloadedRecoveryRegime_benchmark :
    IsUnderloadedRecoveryRegime (1 / 10) (1 / 5) := by
  rw [isUnderloadedRecoveryRegime_iff]; norm_num

/-- Unique pure-strategy Nash equilibrium $(0, 0)$ for the underloaded rational benchmark
($c_0 = 1$, $c_1 = 1$, $c_2' = 1$, $\bar{\lambda} = \frac{1}{10}$, $\bar{\mu} = \frac{2}{5}$,
$r = \frac{1}{10}$, $f = \frac{1}{2}$, $f' = \frac{1}{5}$). -/
theorem isRecoveryNashEquilibrium_underloaded_benchmark_iff {lamStar muStar : ℝ} :
    IsRecoveryNashEquilibrium 1 1 1 (1 / 10) (2 / 5) (1 / 10) (1 / 2) (1 / 5) lamStar muStar ↔
      lamStar = 0 ∧ muStar = 0 := by
  rw [isRecoveryNashEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  simp only [isUnderloadedRecoveryRegime_benchmark, true_and, isRedundantRecoveryRegime_iff,
    isExhaustiveRecoveryRegime_iff]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · norm_num at h
    · norm_num at h
  · exact Or.inl

/-- Exact unconstrained stationary recovery rate $\widehat{\mu} = \frac{1}{5}$ for the
redundant-recovery rational benchmark ($c_0 = 1$, $c_2' = \frac{35}{6}$,
$\bar{\lambda} = \frac{1}{10}$, $r = \frac{3}{10}$, $f = \frac{1}{2}$, $f' = \frac{1}{5}$). -/
theorem optimalRecovery_redundant_benchmark :
    optimalRecovery 1 (35 / 6) (1 / 10) (3 / 10) (1 / 2) (1 / 5) = 1 / 5 := by
  symm
  refine eq_optimalRecovery_of_deriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [minStableRecovery_def]; norm_num) ?_
  rw [deriv_operatorRecoveryReal (by norm_num) (by norm_num)
    (by rw [minStableRecovery_def]; norm_num), operatorRecoveryDeriv_def, minStableRecovery_def]
  norm_num

/-- Verification of `IsRedundantRecoveryRegime` on the redundant-recovery rational benchmark
($c_0 = 1$, $c_1 = 1$, $c_2' = \frac{35}{6}$, $\bar{\lambda} = \frac{1}{10}$,
$\bar{\mu} = \frac{2}{5}$, $r = \frac{3}{10}$, $f = \frac{1}{2}$, $f' = \frac{1}{5}$). -/
theorem isRedundantRecoveryRegime_benchmark :
    IsRedundantRecoveryRegime 1 1 (35 / 6) (1 / 10) (2 / 5) (3 / 10) (1 / 2) (1 / 5) := by
  rw [isRedundantRecoveryRegime_iff, optimalRecovery_redundant_benchmark]; norm_num

/-- Unique pure-strategy Nash equilibrium $(\frac{1}{10}, \frac{1}{5})$ for the redundant-recovery
rational benchmark. -/
theorem isRecoveryNashEquilibrium_redundant_benchmark_iff {lamStar muStar : ℝ} :
    IsRecoveryNashEquilibrium 1 1 (35 / 6) (1 / 10) (2 / 5) (3 / 10) (1 / 2) (1 / 5)
      lamStar muStar ↔ lamStar = 1 / 10 ∧ muStar = 1 / 5 := by
  rw [isRecoveryNashEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  constructor
  · rintro (⟨hu, -⟩ | ⟨-, h⟩ | ⟨he, -⟩)
    · rw [isUnderloadedRecoveryRegime_iff] at hu; norm_num at hu
    · rwa [optimalRecovery_redundant_benchmark] at h
    · exact absurd ⟨isRedundantRecoveryRegime_benchmark, he⟩
        not_isRedundantRecoveryRegime_and_isExhaustiveRecoveryRegime
  · intro h
    refine Or.inr (Or.inl ⟨isRedundantRecoveryRegime_benchmark, ?_⟩)
    rwa [optimalRecovery_redundant_benchmark]

/-- Exact unconstrained stationary recovery rate $\widehat{\mu} = \frac{1}{2} > \frac{2}{5} =
\bar{\mu}$ for the exhaustive-recovery rational benchmark ($c_0 = 1$, $c_2' = \frac{38}{135}$,
$\bar{\lambda} = \frac{1}{10}$, $r = \frac{3}{10}$, $f = \frac{1}{2}$, $f' = \frac{1}{5}$). -/
theorem optimalRecovery_exhaustive_benchmark :
    optimalRecovery 1 (38 / 135) (1 / 10) (3 / 10) (1 / 2) (1 / 5) = 1 / 2 := by
  symm
  refine eq_optimalRecovery_of_deriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [minStableRecovery_def]; norm_num) ?_
  rw [deriv_operatorRecoveryReal (by norm_num) (by norm_num)
    (by rw [minStableRecovery_def]; norm_num), operatorRecoveryDeriv_def, minStableRecovery_def]
  norm_num

/-- In the exhaustive-recovery rational benchmark, no point $\mu \in [0, \frac{2}{5}]$ in the
stable domain $\mu > \frac{1}{20}$ satisfies $\frac{\partial u_2'(\bar{\lambda}, \mu)}{\partial \mu}
= 0$, confirming that $\widehat{\mu}$ is defined on $(\mu_{\min}, +\infty)$ rather than
$[0, \bar{\mu}]$. -/
theorem not_exists_deriv_operatorRecoveryReal_exhaustive_benchmark_Icc :
    ¬∃ mu ∈ Set.Icc (0 : ℝ) (2 / 5), mu > 1 / 20 ∧
      deriv (operatorRecoveryReal 1 (38 / 135) (3 / 10) (1 / 2) (1 / 5) (1 / 10)) mu = 0 := by
  have hmin : minStableRecovery (1 / 10) (3 / 10) (1 / 2) (1 / 5) = 1 / 20 := by
    rw [minStableRecovery_def]; norm_num
  have hlt : (2 / 5 : ℝ) < optimalRecovery 1 (38 / 135) (1 / 10) (3 / 10) (1 / 2) (1 / 5) := by
    rw [optimalRecovery_exhaustive_benchmark]; norm_num
  simpa only [gt_iff_lt, hmin] using
    not_exists_deriv_operatorRecoveryReal_eq_zero_Icc (c₀ := 1) (c₂' := 38 / 135)
      (lamBar := 1 / 10) (muBar := 2 / 5) (r := 3 / 10) (f := 1 / 2) (f' := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt

/-- Verification of `IsExhaustiveRecoveryRegime` on the exhaustive-recovery rational benchmark
($c_0 = 1$, $c_1 = 1$, $c_2' = \frac{38}{135}$, $\bar{\lambda} = \frac{1}{10}$,
$\bar{\mu} = \frac{2}{5}$, $r = \frac{3}{10}$, $f = \frac{1}{2}$, $f' = \frac{1}{5}$). -/
theorem isExhaustiveRecoveryRegime_benchmark :
    IsExhaustiveRecoveryRegime 1 1 (38 / 135) (1 / 10) (2 / 5) (3 / 10) (1 / 2) (1 / 5) := by
  rw [isExhaustiveRecoveryRegime_iff, optimalRecovery_exhaustive_benchmark]; norm_num

/-- Unique pure-strategy Nash equilibrium $(\frac{1}{10}, \frac{2}{5})$ for the exhaustive-recovery
rational benchmark. -/
theorem isRecoveryNashEquilibrium_exhaustive_benchmark_iff {lamStar muStar : ℝ} :
    IsRecoveryNashEquilibrium 1 1 (38 / 135) (1 / 10) (2 / 5) (3 / 10) (1 / 2) (1 / 5)
      lamStar muStar ↔ lamStar = 1 / 10 ∧ muStar = 2 / 5 := by
  rw [isRecoveryNashEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  constructor
  · rintro (⟨hu, -⟩ | ⟨hr_reg, -⟩ | ⟨-, h⟩)
    · rw [isUnderloadedRecoveryRegime_iff] at hu; norm_num at hu
    · exact absurd ⟨hr_reg, isExhaustiveRecoveryRegime_benchmark⟩
        not_isRedundantRecoveryRegime_and_isExhaustiveRecoveryRegime
    · exact h
  · exact fun h ↦ Or.inr (Or.inr ⟨isExhaustiveRecoveryRegime_benchmark, h⟩)

end Papers.arxiv_2204_08187
