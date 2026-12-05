module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.Positivity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Exponential Population Bound and Positive Invariance of the Feasible Region

Formalizes the exponential population upper bound, asymptotic population bound, positive
invariance, and global attractivity of the biologically feasible region $\Upsilon$ from Section 3
(Lemma `\label{lem100}` Part 2 and Subsection `\label{sec103}`) of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`).

## Main declarations

- `Papers.«arxiv-2208.07717».totalPop_le_exp_bound`,
  `Papers.«arxiv-2208.07717».limsup_totalPop_le`: exponential upper bound
  $N(P(t)) \le N(P(0)) e^{-\mu t} + \frac{\Lambda}{\mu}(1 - e^{-\mu t})$ and asymptotic bound
  $\limsup_{t \to \infty} N(P(t)) \le \Lambda / \mu$ (Lemma `\label{lem100}`).
- `Papers.«arxiv-2208.07717».mem_feasibleRegion_of_isSIHURSolution`,
  `Papers.«arxiv-2208.07717».eventually_totalPop_lt_of_isSIHURSolution`,
  `Papers.«arxiv-2208.07717».tendsto_infDist_feasibleRegion_of_isSIHURSolution`: positive invariance
  and global attraction into $\Upsilon$ (Subsection `\label{sec103}`).

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`), Lemma `\label{lem100}`
  and Subsection `\label{sec103}`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 4. Population Upper Bound and Positive Invariance of `Υ` -/

section BoundednessAndInvariance

private lemma totalPop_le_exp_bound_of_pos {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) (hN0 : 0 < totalPop (P 0)) :
    ∀ t ≥ (0 : ℝ),
      totalPop (P t) ≤ totalPop (P 0) * Real.exp (-p.μ * t) +
        (p.Λ / p.μ) * (1 - Real.exp (-p.μ * t)) := by
  have horth := totalPop_pos_and_mem_nonnegOrthant_of_pos hp hsol hP0 hN0
  have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
  have htot_cont : ContinuousOn (fun t ↦ totalPop (P t)) (Ici 0) := by
    simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def]
    exact (((continuousOn_coord hP_cont 0).add (continuousOn_coord hP_cont 1)).add
      (continuousOn_coord hP_cont 2)).add (continuousOn_coord hP_cont 3) |>.add
      (continuousOn_coord hP_cont 4)
  intro T hT
  let y : ℝ → ℝ := fun t ↦ -totalPop (P t)
  have hy_cont : ContinuousOn y (Icc 0 T) := (htot_cont.mono Icc_subset_Ici_self).neg
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (deriv y t) t := fun t ht ↦
    ((hasDerivAt_totalPop (hsol t ht.1.le)).neg).deriv ▸ (hasDerivAt_totalPop (hsol t ht.1.le)).neg
  have hineq : ∀ t ∈ Ioo 0 T, -p.Λ ≤ deriv y t + p.μ * y t := fun t ht ↦ by
    have hd1 : HasDerivAt y (-(p.Λ - p.μ * totalPop (P t) - p.δ₁ * infected (P t) -
        p.δ₂ * hospitalized (P t) - p.δ₃ * icu (P t))) t :=
      (hasDerivAt_totalPop (hsol t ht.1.le)).neg
    have hle := deriv_totalPop_le hp (hsol t ht.1.le) (horth t ht.1.le).2
    rw [hd1.deriv, (hasDerivAt_totalPop (hsol t ht.1.le)).deriv] at *
    dsimp only [y]; linarith
  have hlb := const_linear_deriv_ge_bound hT hy_cont hy_deriv hineq T ⟨hT, le_rfl⟩
  rw [integral_exp_neg_mul_sub hp.hμ.ne'] at hlb
  dsimp only [y] at hlb
  have hdiv : -p.Λ * ((1 - Real.exp (-p.μ * T)) / p.μ) =
      -((p.Λ / p.μ) * (1 - Real.exp (-p.μ * T))) := by ring
  linarith

/-- **Exponential comparison upper bound** (Lemma `\label{lem100}` & `\label{sec103}`): under
`p.IsBiological`, every integer-order SIHUR solution `P` starting in `ODE.nonnegOrthant (Fin 5)`
satisfies `N(P(t)) ≤ N(P(0)) e^{-μ t} + (Λ / μ)(1 - e^{-μ t})` for all `t ≥ 0`. -/
theorem totalPop_le_exp_bound {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ≥ (0 : ℝ),
      totalPop (P t) ≤ totalPop (P 0) * Real.exp (-p.μ * t) +
        (p.Λ / p.μ) * (1 - Real.exp (-p.μ * t)) := by
  by_cases hN0 : 0 < totalPop (P 0)
  · exact totalPop_le_exp_bound_of_pos hp hsol hP0 hN0
  · have hN0_eq : totalPop (P 0) = 0 := le_antisymm (not_lt.mp hN0) (totalPop_nonneg hP0)
    have hpos_all := totalPop_pos_and_mem_nonnegOrthant hp hsol hP0
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp [hN0_eq]
    · let rhs : ℝ → ℝ := fun t₀ ↦
        totalPop (P t₀) * Real.exp (-p.μ * (T - t₀)) +
          (p.Λ / p.μ) * (1 - Real.exp (-p.μ * (T - t₀)))
      have hle_Ioo : ∀ t₀ ∈ Ioo 0 T, totalPop (P T) ≤ rhs t₀ := by
        intro t₀ ht₀
        let Q : ℝ → SIHURState := fun s ↦ P (t₀ + s)
        have hQ_sol : IsSIHURSolution p Q := fun s hs ↦ by
          have hds : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
            simpa using (hasDerivAt_id s).const_add t₀
          have hc := (hsol (t₀ + s) (by linarith [ht₀.1])).scomp s hds
          rw [one_smul] at hc
          exact hc
        have hQ0_orth : Q 0 ∈ ODE.nonnegOrthant (Fin 5) := by
          simpa [Q] using hpos_all.2 t₀ ht₀.1.le
        have hQ0_pos : 0 < totalPop (Q 0) := by simpa [Q] using hpos_all.1 t₀ ht₀.1
        have hbound := totalPop_le_exp_bound_of_pos hp hQ_sol hQ0_orth hQ0_pos
          (T - t₀) (sub_nonneg.mpr ht₀.2.le)
        simpa [Q, rhs, add_sub_cancel] using hbound
      have hP0_cont : ContinuousAt P 0 := (hsol 0 le_rfl).continuousAt
      have htot0_cont : ContinuousAt (fun t₀ ↦ totalPop (P t₀)) 0 := by
        simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
          recovered_def]
        exact ((((EuclideanSpace.proj (0 : Fin 5)).continuous.continuousAt.comp hP0_cont).add
          ((EuclideanSpace.proj (1 : Fin 5)).continuous.continuousAt.comp hP0_cont)).add
          ((EuclideanSpace.proj (2 : Fin 5)).continuous.continuousAt.comp hP0_cont)).add
          ((EuclideanSpace.proj (3 : Fin 5)).continuous.continuousAt.comp hP0_cont) |>.add
          ((EuclideanSpace.proj (4 : Fin 5)).continuous.continuousAt.comp hP0_cont)
      have hrhs_cont : ContinuousAt rhs 0 := by
        dsimp only [rhs]
        fun_prop
      have h0_cl : (0 : ℝ) ∈ closure (Ioo 0 T) := by
        rw [closure_Ioo hT_pos.ne]
        exact ⟨le_rfl, hT_pos.le⟩
      have hlim := ContinuousWithinAt.closure_le h0_cl continuousWithinAt_const
        hrhs_cont.continuousWithinAt hle_Ioo
      simpa [rhs, hN0_eq] using hlim

/-- **Asymptotic population bound** (Lemma `\label{lem100}`, Part 2):
$\limsup_{t \to \infty} N(P(t)) \le \Lambda / \mu$. -/
theorem limsup_totalPop_le {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    Filter.limsup (fun t ↦ totalPop (P t)) atTop ≤ p.Λ / p.μ := by
  have hub := totalPop_le_exp_bound hp hsol hP0
  have horth := (totalPop_pos_and_mem_nonnegOrthant hp hsol hP0).2
  have htend : Tendsto (fun t : ℝ ↦ totalPop (P 0) * Real.exp (-p.μ * t) +
      (p.Λ / p.μ) * (1 - Real.exp (-p.μ * t))) atTop (𝓝 (p.Λ / p.μ)) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-p.μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.hμ))
    simpa using (tendsto_const_nhds (x := totalPop (P 0)).mul hexp0).add
      (tendsto_const_nhds (x := p.Λ / p.μ).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ totalPop (P t)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨t, ht0, hta⟩ := ((eventually_ge_atTop (0 : ℝ)).and (Filter.eventually_map.mp ha)).exists
    exact (totalPop_nonneg (horth t ht0)).trans hta
  refine (Filter.limsup_le_limsup ?_ hcob htend.isBoundedUnder_le).trans htend.limsup_eq.le
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hub t ht

/-- **Positive invariance of the biologically feasible region `Υ`** (Subsection `\label{sec103}`):
under `p.IsBiological`, every integer-order SIHUR solution `P` with `P 0 ∈ feasibleRegion p`
remains in `feasibleRegion p` for all `t ≥ 0`. -/
theorem mem_feasibleRegion_of_isSIHURSolution {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ feasibleRegion p) :
    ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p := by
  have horth := (totalPop_pos_and_mem_nonnegOrthant hp hsol hP0.1).2
  have hub := totalPop_le_exp_bound hp hsol hP0.1
  intro t ht
  refine ⟨horth t ht, ?_⟩
  have hexp_pos : 0 < Real.exp (-p.μ * t) := Real.exp_pos _
  have h1 : totalPop (P 0) * Real.exp (-p.μ * t) ≤ (p.Λ / p.μ) * Real.exp (-p.μ * t) :=
    mul_le_mul_of_nonneg_right hP0.2 hexp_pos.le
  linarith [hub t ht]

/-- **Attraction into `Υ`** (Subsection `\label{sec103}`): for every `B > Λ / μ` and every
integer-order SIHUR solution `P` starting in `ODE.nonnegOrthant (Fin 5)`,
eventually `totalPop (P t) < B` as `t → ∞`. -/
theorem eventually_totalPop_lt_of_isSIHURSolution {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5))
    {B : ℝ} (hB : p.Λ / p.μ < B) :
    ∀ᶠ t in atTop, totalPop (P t) < B := by
  have hub := totalPop_le_exp_bound hp hsol hP0
  have htend : Tendsto (fun t : ℝ ↦ totalPop (P 0) * Real.exp (-p.μ * t) +
      (p.Λ / p.μ) * (1 - Real.exp (-p.μ * t))) atTop (𝓝 (p.Λ / p.μ)) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-p.μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.hμ))
    simpa using (tendsto_const_nhds (x := totalPop (P 0)).mul hexp0).add
      (tendsto_const_nhds (x := p.Λ / p.μ).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0))
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (Iio_mem_nhds hB)] with t ht hlt
  exact (hub t ht).trans_lt hlt

/-- **Global metric attraction of `Υ`** (Subsection `\label{sec103}`): under `p.IsBiological`,
for every integer-order SIHUR solution `P` starting in `ODE.nonnegOrthant (Fin 5)`, the distance
`Metric.infDist (P t) (feasibleRegion p)` tends to `0` as `t → ∞`. -/
theorem tendsto_infDist_feasibleRegion_of_isSIHURSolution {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    Tendsto (fun t ↦ Metric.infDist (P t) (feasibleRegion p)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have horth := (totalPop_pos_and_mem_nonnegOrthant hp hsol hP0).2
  have hev_lt := eventually_totalPop_lt_of_isSIHURSolution hp hsol hP0
    (show p.Λ / p.μ < p.Λ / p.μ + ε / 2 by linarith)
  obtain ⟨T₀, hT₀⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev_lt).exists_forall_of_atTop
  refine ⟨T₀, fun t ht ↦ ?_⟩
  obtain ⟨ht0, hN_lt⟩ := hT₀ t ht
  have hPt_nn : P t ∈ ODE.nonnegOrthant (Fin 5) := horth t ht0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  by_cases h_in : totalPop (P t) ≤ p.Λ / p.μ
  · have hPt_mem : P t ∈ feasibleRegion p := ⟨hPt_nn, h_in⟩
    rw [Metric.infDist_zero_of_mem hPt_mem]
    exact hε
  · have h_gt : p.Λ / p.μ < totalPop (P t) := not_le.mp h_in
    have hM_pos : 0 < p.Λ / p.μ := div_pos hp.hΛ hp.hμ
    have hN_pos : 0 < totalPop (P t) := hM_pos.trans h_gt
    let c : ℝ := (p.Λ / p.μ) / totalPop (P t)
    have hc_pos : 0 < c := div_pos hM_pos hN_pos
    have hc_lt : c < 1 := (div_lt_one hN_pos).mpr h_gt
    let Q : SIHURState := c • P t
    have hQ_nn : Q ∈ ODE.nonnegOrthant (Fin 5) := fun i ↦
      mul_nonneg hc_pos.le (hPt_nn i)
    have hQ_tot : totalPop Q = p.Λ / p.μ := by
      have hsmul : totalPop (c • P t) = c * totalPop (P t) := by
        simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
          recovered_def, PiLp.smul_apply, smul_eq_mul]
        ring
      change totalPop (c • P t) = p.Λ / p.μ
      rw [hsmul]
      exact div_mul_cancel₀ (p.Λ / p.μ) hN_pos.ne'
    have hQ_mem : Q ∈ feasibleRegion p := ⟨hQ_nn, hQ_tot.le⟩
    have hnorm_le : ‖P t‖ ≤ totalPop (P t) := by
      rw [← sq_le_sq₀ (norm_nonneg _) (totalPop_nonneg hPt_nn), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_five, totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
        recovered_def]
      have h0 := hPt_nn 0; have h1 := hPt_nn 1; have h2 := hPt_nn 2
      have h3 := hPt_nn 3; have h4 := hPt_nn 4
      nlinarith
    have hdist_Q : dist (P t) Q < ε := by
      rw [dist_eq_norm]
      have hsub : P t - Q = (1 - c) • P t := by
        dsimp only [Q]
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc_lt)]
      have hmul_le : (1 - c) * ‖P t‖ ≤ (1 - c) * totalPop (P t) :=
        mul_le_mul_of_nonneg_left hnorm_le (sub_pos.mpr hc_lt).le
      have hmul_eq : (1 - c) * totalPop (P t) = totalPop (P t) - p.Λ / p.μ := by
        dsimp only [c]
        rw [sub_mul, one_mul, div_mul_cancel₀ (p.Λ / p.μ) hN_pos.ne']
      linarith
    exact (Metric.infDist_le_dist_of_mem hQ_mem).trans_lt hdist_Q

end BoundednessAndInvariance

end Papers.arxiv_2208_07717
