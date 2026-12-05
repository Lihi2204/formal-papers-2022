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

public import Papers.arxiv_2208_07717.GlobalStability
public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous

import PaperLib.Analysis.FractionalCalculus.AlikhanovInequality
import PaperLib.Analysis.ODE.CaputoComparison
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Asymptotic Stability of `D₀` for the Caputo Fractional-Order SIHUR System (`0 < α < 1`)

Formalizes the Caputo fractional-order (`0 < α < 1`) global population bounds, positive invariance
of $\Upsilon$, and global attractivity of the disease-free equilibrium $D_0$ when $R_0 < 1$ for the
fractional SIHUR epidemic model of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`, Lemma `\label{lem100}`, Subsection `\label{sec103}`, and Theorem 2 in
Subsection `\label{sec110}`).

## Main declarations

- `Papers.«arxiv-2208.07717».fractional_totalPop_le_mittagLeffler_bound`: Mittag–Leffler upper
  bound $N(P(t)) \le N(P_0) E_\alpha(-\mu t^\alpha) + (\Lambda/\mu)(1 - E_\alpha(-\mu t^\alpha))$
  for Caputo trajectories of order $0 < \alpha < 1$ in $\mathbb{R}_+^5$.
- `Papers.«arxiv-2208.07717».fractional_mem_feasibleRegion_of_isCaputoSolutionOn`,
  `Papers.«arxiv-2208.07717».fractional_mem_feasibleRegion_of_isCaputoGlobalSol`: positive
  invariance of $\Upsilon$ for Caputo trajectories of order $0 < \alpha < 1$.
- `Papers.«arxiv-2208.07717».fractional_limsup_totalPop_le`: asymptotic bound
  $\limsup_{t \to \infty} N(P(t)) \le \Lambda / \mu$ for Caputo trajectories of order $0 < \alpha <
  1$.
- `Papers.«arxiv-2208.07717».fractional_tendsto_dfe_of_basicReproNumber_lt_one`,
  `Papers.«arxiv-2208.07717».fractional_tendsto_dfe_of_isCaputoGlobalSol_lt_one`: global
  attractivity $P(t) \to D_0$ as $t \to \infty$ whenever $R_0 < 1$ and $0 < \alpha < 1$ (Theorem 2).

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`):
  - Lemma `\label{lem100}` & Subsection `\label{sec103}`:
    `fractional_totalPop_le_mittagLeffler_bound`,
    `fractional_mem_feasibleRegion_of_isCaputoSolutionOn`, `fractional_limsup_totalPop_le`.
  - Subsection `\label{sec110}`, Theorem 2 (`0 < α < 1`):
    `fractional_tendsto_dfe_of_basicReproNumber_lt_one`,
    `fractional_tendsto_dfe_of_isCaputoGlobalSol_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Fractional Total-Population Bound and Positive Invariance of `Υ` -/

section FractionalInvariance

private noncomputable def totalPopCLM : SIHURState →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 5) + EuclideanSpace.proj (1 : Fin 5) +
    EuclideanSpace.proj (2 : Fin 5) + EuclideanSpace.proj (3 : Fin 5) +
    EuclideanSpace.proj (4 : Fin 5)

private lemma caputoDeriv_clm_eq {p : SIHURParams} {α : ℝ} {Ω : Set SIHURState}
    {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) Ω (sihurField p) P₀ P)
    (L : SIHURState →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (L ∘ P) t = L (sihurField p (P t)) := by
  have hcomp := (ODE.caputoDeriv_comp_continuousLinearMap L (hx.ac_on t ht.le ht.le)
    ⟨ht, le_rfl⟩ (hx.rlIntegrable_deriv t ht.le ht)).2
  rw [hcomp, hx.caputoDeriv_eq t ht.le ht]

private lemma clm_volterra_eq {p : SIHURParams} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set SIHURState} {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) Ω (sihurField p) P₀ P)
    (L : SIHURState →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    L (P t) = L P₀ + riemannLiouvilleIntegral α 0 (fun s ↦ L (sihurField p (P s))) t := by
  have hac : AbsolutelyContinuousOnInterval (L ∘ P) 0 t :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac_on t ht ht)
  have hinv := ODE.riemannLiouvilleIntegral_caputoDeriv_of_ac hα0 hα1 hac ⟨ht, le_rfl⟩
  have hcongr : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 (L ∘ P)) t =
      riemannLiouvilleIntegral α 0 (fun s ↦ L (sihurField p (P s))) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ caputoDeriv_clm_eq hx L hs.1
  rw [hcongr] at hinv
  have hsub : L (P t) - L P₀ =
      riemannLiouvilleIntegral α 0 (fun s ↦ L (sihurField p (P s))) t := by
    rw [← hx.init]
    exact hinv.symm
  exact eq_add_of_sub_eq' hsub

private lemma isCaputoSolutionOn_of_isCaputoGlobalSol {p : SIHURParams}
    {α : ℝ} {P : ℝ → SIHURState} (hsol : ODE.IsCaputoGlobalSol α (sihurField p) P)
    (hΩ : ∀ t ≥ (0 : ℝ), P t ∈ ODE.nonnegOrthant (Fin 5)) :
    ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) (P 0) P where
  init := rfl
  mapsTo := hΩ
  ac_on T _ hT := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact (LipschitzWith.const (P 0)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
        fun t ht ↦ by
          rw [uIcc_self] at ht
          rw [ht]
    · have hint : IntervalIntegrable (deriv P) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hsol.integrableOn_deriv hT_pos)
      have hftc : ∀ t ∈ Icc 0 T, P t = P 0 + ∫ s in (0 : ℝ)..t, deriv P s := by
        intro t ht
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hsol.continuousOn.mono Icc_subset_Ici_self)
          (fun s hs ↦ (hsol.differentiableAt hs.1).hasDerivAt)
          (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht)))
        exact eq_add_of_sub_eq' heq.symm
      exact (((LipschitzWith.const (P 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
          hint left_mem_uIcc)).congr
        fun t ht ↦ (hftc t (uIcc_of_le hT ▸ ht)).symm
  rlIntegrable_deriv t _ ht := hsol.riemannLiouvilleIntegrable ht
  caputoDeriv_eq t _ ht := hsol.caputoDeriv_eq ht

/-- **Fractional Mittag–Leffler population upper bound** (`0 < α < 1`): under `p.IsBiological`,
for any Caputo solution `P` of order `α` on `[0, ∞)` in `ODE.nonnegOrthant (Fin 5)` starting at
`P₀`,
`N(P(t)) ≤ N(P₀) E_α(-μ t^α) + (Λ / μ)(1 - E_α(-μ t^α))` for all `t ≥ 0`. -/
theorem fractional_totalPop_le_mittagLeffler_bound {p : SIHURParams} (hp : p.IsBiological)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) P₀ P) :
    ∀ t ≥ (0 : ℝ),
      totalPop (P t) ≤ totalPop P₀ * Real.mittagLefflerOne α (-p.μ * t ^ α) +
        (p.Λ / p.μ) * (1 - Real.mittagLefflerOne α (-p.μ * t ^ α)) := by
  intro t ht
  have hac : AbsolutelyContinuousOnInterval (totalPopCLM ∘ P) 0 t :=
    totalPopCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac_on t ht ht)
  have hcap : ∀ τ ∈ Ioo 0 t,
      caputoDeriv α 0 (totalPopCLM ∘ P) τ ≤ p.Λ - p.μ * (totalPopCLM ∘ P) τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    rw [caputoDeriv_clm_eq hx totalPopCLM hτ.1]
    change totalPop (sihurField p (P τ)) ≤ p.Λ - p.μ * totalPop (P τ)
    rw [totalPop_sihurField, infected_def, hospitalized_def, icu_def]
    have hnn := hx.mapsTo hτ0
    have h1 := mul_nonneg hp.hδ₁ (hnn 1)
    have h2 := mul_nonneg hp.hδ₂ (hnn 2)
    have h3 := mul_nonneg hp.hδ₃ (hnn 3)
    linarith
  have hbound := MeasureTheory.le_mittagLefflerOne_of_forall_caputoDeriv_le hα0 hα1 hp.hμ
    hac hcap ⟨ht, le_rfl⟩
  have h0 : (totalPopCLM ∘ P) 0 = totalPop P₀ := by
    simp [totalPopCLM, totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def, hx.init]
  have ht_eq : (totalPopCLM ∘ P) t = totalPop (P t) := rfl
  rw [h0, ht_eq, sub_zero] at hbound
  exact hbound

/-- **Positive invariance of the biologically feasible region `Υ` for Caputo trajectories**
(`0 < α < 1`): under `p.IsBiological`, every Caputo solution `P` of order `α` on `[0, ∞)` in
`ODE.nonnegOrthant (Fin 5)` with `P₀ ∈ feasibleRegion p` remains in `feasibleRegion p` for all
`t ≥ 0`. -/
theorem fractional_mem_feasibleRegion_of_isCaputoSolutionOn {p : SIHURParams} (hp : p.IsBiological)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) P₀ P)
    (hP₀ : P₀ ∈ feasibleRegion p) :
    ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p := by
  intro t ht
  refine ⟨hx.mapsTo ht, ?_⟩
  have hub := fractional_totalPop_le_mittagLeffler_bound hp hα0 hα1 hx t ht
  have hml_pos : 0 < Real.mittagLefflerOne α (-p.μ * t ^ α) :=
    ODE.mittagLefflerOne_neg_mul_rpow_pos ⟨hα0, hα1.le⟩ hp.hμ.le ht
  have hmul : totalPop P₀ * Real.mittagLefflerOne α (-p.μ * t ^ α) ≤
      (p.Λ / p.μ) * Real.mittagLefflerOne α (-p.μ * t ^ α) :=
    mul_le_mul_of_nonneg_right hP₀.2 hml_pos.le
  linarith

/-- **Positive invariance of `Υ` for `ODE.IsCaputoGlobalSol`** (`0 < α < 1`): under
`p.IsBiological`, every global Caputo solution `P` remaining in `ODE.nonnegOrthant (Fin 5)` with
`P 0 ∈ feasibleRegion p` stays in `feasibleRegion p` for all `t ≥ 0`. -/
theorem fractional_mem_feasibleRegion_of_isCaputoGlobalSol {p : SIHURParams} (hp : p.IsBiological)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {P : ℝ → SIHURState}
    (hsol : ODE.IsCaputoGlobalSol α (sihurField p) P)
    (hΩ : ∀ t ≥ (0 : ℝ), P t ∈ ODE.nonnegOrthant (Fin 5))
    (hP0 : P 0 ∈ feasibleRegion p) :
    ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p :=
  fractional_mem_feasibleRegion_of_isCaputoSolutionOn hp hα0 hα1
    (isCaputoSolutionOn_of_isCaputoGlobalSol hsol hΩ) hP0

/-- **Asymptotic fractional population bound** (`0 < α < 1`): under `p.IsBiological`, every Caputo
solution `P` of order `α` on `[0, ∞)` in `ODE.nonnegOrthant (Fin 5)` satisfies
`\limsup_{t \to \infty} N(P(t)) \le \Lambda / \mu`. -/
theorem fractional_limsup_totalPop_le {p : SIHURParams} (hp : p.IsBiological)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) P₀ P) :
    Filter.limsup (fun t ↦ totalPop (P t)) atTop ≤ p.Λ / p.μ := by
  have hub := fractional_totalPop_le_mittagLeffler_bound hp hα0 hα1 hx
  have hml0 : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-p.μ * t ^ α)) atTop (𝓝 0) :=
    ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1.le hp.hμ
  have htend : Tendsto (fun t : ℝ ↦ totalPop P₀ * Real.mittagLefflerOne α (-p.μ * t ^ α) +
      (p.Λ / p.μ) * (1 - Real.mittagLefflerOne α (-p.μ * t ^ α))) atTop (𝓝 (p.Λ / p.μ)) := by
    simpa using (tendsto_const_nhds (x := totalPop P₀).mul hml0).add
      (tendsto_const_nhds (x := p.Λ / p.μ).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hml0))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ totalPop (P t)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨t, ht0, hta⟩ := ((eventually_ge_atTop (0 : ℝ)).and (Filter.eventually_map.mp ha)).exists
    exact (totalPop_nonneg (hx.mapsTo ht0)).trans hta
  refine (Filter.limsup_le_limsup ?_ hcob htend.isBoundedUnder_le).trans htend.limsup_eq.le
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hub t ht

end FractionalInvariance

/-! ### 2. Fractional Convolution Decay and Global Attractivity of `D₀` (`R₀ < 1`, `0 < α < 1`) -/

section FractionalGlobalStability

private lemma integrableOn_mlKernel {α c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (ht : 0 ≤ t) :
    IntegrableOn (fun τ ↦ (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-c * (t - τ) ^ α))
      (Ioo 0 t) := by
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hint := MeasureTheory.integrableOn_mittagLeffler_mul_caputoDeriv_add hα0 hα1 hc.le
    hconst_ac ⟨ht, le_rfl⟩
  have heq : (fun τ ↦ (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-c * (t - τ) ^ α)) =
      fun τ ↦ ((t - τ) ^ (α - 1) * Real.mittagLeffler α α (-c * (t - τ) ^ α) *
        (MeasureTheory.caputoDeriv α 0 (fun _ : ℝ ↦ (1 : ℝ)) τ + c * (1 : ℝ))) / c := by
    ext τ
    rw [MeasureTheory.caputoDeriv_const α 0 (1 : ℝ) τ, zero_add, mul_one,
      mul_div_cancel_right₀ _ hc.ne']
  rw [heq]
  exact hint.div_const c

private lemma integrableOn_mlKernel_id {α c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)) (Ioo 0 t) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)
  have hkern : IntegrableOn (fun τ ↦ φ (t - τ)) (Ioo 0 t) :=
    integrableOn_mlKernel hα0 hα1 hc ht
  have hii : IntervalIntegrable (fun τ ↦ φ (t - τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hkern.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hii' : IntervalIntegrable φ volume 0 t := by
    simpa [sub_sub_cancel, sub_self, sub_zero] using (hii.comp_sub_left t).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hii').congr_set_ae Ioo_ae_eq_Ioc

private lemma integral_mlKernel_eq {α c r : ℝ} (hα0 : 0 < α) (hc : 0 < c) (hr : 0 ≤ r) :
    (∫ u in (0 : ℝ)..r, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)) =
      (1 - Real.mittagLefflerOne α (-c * r ^ α)) / c := by
  let φ : ℝ → ℝ := fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)
  have hml := ODE.one_add_mittagLefflerConvolution_const (w := -c) hα0 hr
  have hconv_eq : ODE.mittagLefflerConvolution α (-c) (fun _ ↦ -c) r =
      -c * ∫ u in (0 : ℝ)..r, φ u := by
    rw [ODE.mittagLefflerConvolution_apply]
    have hmul : (∫ s in Ioo 0 r, φ (r - s) * (-c)) = -c * ∫ s in Ioo 0 r, φ (r - s) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hsub : (∫ s in Ioo 0 r, φ (r - s)) = ∫ u in (0 : ℝ)..r, φ u := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_comp_sub_left φ r, sub_self, sub_zero]
    rw [hmul, hsub]
  have hmul_eq : (∫ u in (0 : ℝ)..r, φ u) * c = 1 - Real.mittagLefflerOne α (-c * r ^ α) := by
    linarith
  exact eq_div_of_mul_eq hc.ne' hmul_eq

private lemma tendsto_mittagLefflerConvolution_neg_atTop {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_tend : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ODE.mittagLefflerConvolution α (-c) g t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀', hT₀'⟩ := Metric.tendsto_atTop.mp hg_tend (c * ε / 2) (by positivity)
  let T₀ : ℝ := max 0 T₀'
  have hT₀0 : 0 ≤ T₀ := le_max_left 0 T₀'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bd : ∀ s ∈ Icc 0 T₀, |g s| ≤ M := fun s hs ↦
    (Real.norm_eq_abs (g s) ▸ hM₀ s hs).trans (le_max_left M₀ 1)
  have hml_sub : Tendsto (fun t : ℝ ↦ (M / c) * Real.mittagLefflerOne α (-c * (t - T₀) ^ α))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - T₀) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T₀) tendsto_id
    have hml0 := (ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1.le hc).comp hsub
    simpa using (tendsto_const_nhds (x := M / c)).mul hml0
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hml_sub (ε / 2) (half_pos hε)
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  have hT₀t : T₀ ≤ t := (le_max_left T₀ T₁).trans ht
  have hT₁t : T₁ ≤ t := (le_max_right T₀ T₁).trans ht
  have ht0 : 0 ≤ t := hT₀0.trans hT₀t
  rw [Real.dist_eq, sub_zero, ODE.mittagLefflerConvolution_apply]
  let φ : ℝ → ℝ := fun u ↦ u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)
  let F : ℝ → ℝ := fun s ↦ φ (t - s) * g s
  have hkern_int : IntegrableOn (fun s ↦ φ (t - s)) (Ioo 0 t) :=
    integrableOn_mlKernel hα0 hα1 hc ht0
  have hφ_nn : ∀ s ∈ Ioo 0 t, 0 ≤ φ (t - s) := fun s hs ↦
    ODE.mittagLeffler_kernel_nonneg (w := -c) hα0 hα1.le hs.2
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo 0 t)) := by
    have hφ_cont : ContinuousOn (fun s ↦ φ (t - s)) (Ioo 0 t) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (sub_pos.mpr hs.2).ne'
      · exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
            Or.inl (sub_pos.mpr hs.2).ne'))
    have hg_ioo : ContinuousOn g (Ioo 0 t) :=
      hg_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
    exact (hφ_cont.mul hg_ioo).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨Mt, hMt⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono Icc_subset_Ici_self)
  let Mt' : ℝ := max Mt 0
  have hF_int : IntegrableOn F (Ioo 0 t) := by
    refine (hkern_int.const_mul Mt').mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hgs : |g s| ≤ Mt' :=
      (Real.norm_eq_abs (g s) ▸ hMt s (Ioo_subset_Icc_self hs)).trans (le_max_left Mt 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn s hs), mul_comm]
    exact mul_le_mul_of_nonneg_right hgs (hφ_nn s hs)
  have hF_ii : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      (hF_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hsplit : (∫ s in Ioo 0 t, F s) = (∫ s in Ioo 0 T₀, F s) + (∫ s in Ioo T₀ t, F s) := by
    have h1 : IntervalIntegrable F volume 0 T₀ :=
      hF_ii.mono_set (by rw [uIcc_of_le hT₀0, uIcc_of_le ht0]; exact Icc_subset_Icc_right hT₀t)
    have h2 : IntervalIntegrable F volume T₀ t :=
      hF_ii.mono_set (by rw [uIcc_of_le hT₀t, uIcc_of_le ht0]; exact Icc_subset_Icc_left hT₀0)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le hT₀0,
      intervalIntegral.integral_of_le hT₀t, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      at hadj
    exact hadj.symm
  have hkern_ii : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      ((integrableOn_mlKernel_id hα0 hα1 hc ht0).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hkern_0T₀ : (∫ s in Ioo 0 T₀, φ (t - s)) =
      (Real.mittagLefflerOne α (-c * (t - T₀) ^ α) - Real.mittagLefflerOne α (-c * t ^ α)) / c := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT₀0,
      intervalIntegral.integral_comp_sub_left φ t, sub_zero]
    have h1 : IntervalIntegrable φ volume 0 (t - T₀) :=
      hkern_ii.mono_set (by
        rw [uIcc_of_le (sub_nonneg.mpr hT₀t), uIcc_of_le ht0]
        exact Icc_subset_Icc_right (sub_le_self t hT₀0))
    have h2 : IntervalIntegrable φ volume (t - T₀) t :=
      hkern_ii.mono_set (by
        rw [uIcc_of_le (sub_le_self t hT₀0), uIcc_of_le ht0]
        exact Icc_subset_Icc_left (sub_nonneg.mpr hT₀t))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [integral_mlKernel_eq hα0 hc (sub_nonneg.mpr hT₀t), integral_mlKernel_eq hα0 hc ht0] at hadj
    have hring : (1 - Real.mittagLefflerOne α (-c * t ^ α)) / c -
        (1 - Real.mittagLefflerOne α (-c * (t - T₀) ^ α)) / c =
        (Real.mittagLefflerOne α (-c * (t - T₀) ^ α) - Real.mittagLefflerOne α (-c * t ^ α)) /
          c := by ring
    linarith
  have hkern_0t : (∫ s in Ioo 0 t, φ (t - s)) = (1 - Real.mittagLefflerOne α (-c * t ^ α)) / c := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_comp_sub_left φ t, sub_self, sub_zero]
    exact integral_mlKernel_eq hα0 hc ht0
  have hF_0T₀ : IntegrableOn F (Ioo 0 T₀) := hF_int.mono_set (Ioo_subset_Ioo_right hT₀t)
  have hkern_0T₀_int : IntegrableOn (fun s ↦ φ (t - s)) (Ioo 0 T₀) :=
    hkern_int.mono_set (Ioo_subset_Ioo_right hT₀t)
  have hpiece1 : |∫ s in Ioo 0 T₀, F s| < ε / 2 := by
    have hnorm1 : |∫ s in Ioo 0 T₀, F s| ≤ ∫ s in Ioo 0 T₀, M * φ (t - s) := by
      calc |∫ s in Ioo 0 T₀, F s|
        _ = ‖∫ s in Ioo 0 T₀, F s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Ioo 0 T₀, ‖F s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioo 0 T₀, M * φ (t - s) := by
            refine integral_mono_ae hF_0T₀.norm (hkern_0T₀_int.const_mul M) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs_t : s ∈ Ioo 0 t := Ioo_subset_Ioo_right hT₀t hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn s hs_t), mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_bd s (Ioo_subset_Icc_self hs)) (hφ_nn s hs_t)
    rw [integral_const_mul, hkern_0T₀] at hnorm1
    have hml_t_pos : 0 < Real.mittagLefflerOne α (-c * t ^ α) :=
      ODE.mittagLefflerOne_neg_mul_rpow_pos ⟨hα0, hα1.le⟩ hc.le ht0
    have hml_sub_pos : 0 < Real.mittagLefflerOne α (-c * (t - T₀) ^ α) :=
      ODE.mittagLefflerOne_neg_mul_rpow_pos ⟨hα0, hα1.le⟩ hc.le (sub_nonneg.mpr hT₀t)
    have hdiv_le : (Real.mittagLefflerOne α (-c * (t - T₀) ^ α) -
          Real.mittagLefflerOne α (-c * t ^ α)) / c ≤
        Real.mittagLefflerOne α (-c * (t - T₀) ^ α) / c :=
      div_le_div_of_nonneg_right (by linarith) hc.le
    have hM_le : M * ((Real.mittagLefflerOne α (-c * (t - T₀) ^ α) -
          Real.mittagLefflerOne α (-c * t ^ α)) / c) ≤
        (M / c) * Real.mittagLefflerOne α (-c * (t - T₀) ^ α) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le hM_pos.le
      have hring : M * (Real.mittagLefflerOne α (-c * (t - T₀) ^ α) / c) =
          (M / c) * Real.mittagLefflerOne α (-c * (t - T₀) ^ α) := by ring
      linarith
    have hlt1 := hT₁ t hT₁t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg hM_pos.le hc.le)
      hml_sub_pos.le)] at hlt1
    linarith
  have hF_T₀t : IntegrableOn F (Ioo T₀ t) := hF_int.mono_set (Ioo_subset_Ioo_left hT₀0)
  have hkern_T₀t_int : IntegrableOn (fun s ↦ φ (t - s)) (Ioo T₀ t) :=
    hkern_int.mono_set (Ioo_subset_Ioo_left hT₀0)
  have hpiece2 : |∫ s in Ioo T₀ t, F s| ≤ ε / 2 := by
    have hnorm2 : |∫ s in Ioo T₀ t, F s| ≤
        (∫ s in Ioo T₀ t, φ (t - s)) * (c * ε / 2) := by
      calc |∫ s in Ioo T₀ t, F s|
        _ = ‖∫ s in Ioo T₀ t, F s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Ioo T₀ t, ‖F s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioo T₀ t, φ (t - s) * (c * ε / 2) := by
            refine integral_mono_ae hF_T₀t.norm (hkern_T₀t_int.mul_const (c * ε / 2)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs_t : s ∈ Ioo 0 t := Ioo_subset_Ioo_left hT₀0 hs
            have hsT₀' : T₀' ≤ s := (le_max_right 0 T₀').trans hs.1.le
            have hgs : |g s| < c * ε / 2 := by simpa [Real.dist_eq] using hT₀' s hsT₀'
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn s hs_t)]
            exact mul_le_mul_of_nonneg_left hgs.le (hφ_nn s hs_t)
        _ = (∫ s in Ioo T₀ t, φ (t - s)) * (c * ε / 2) := integral_mul_const _ _
    have hset_le : (∫ s in Ioo T₀ t, φ (t - s)) ≤ ∫ s in Ioo 0 t, φ (t - s) :=
      setIntegral_mono_set hkern_int (ae_restrict_of_forall_mem measurableSet_Ioo hφ_nn)
        (Filter.Eventually.of_forall fun _ hs ↦ ⟨hT₀0.trans_lt hs.1, hs.2⟩)
    rw [hkern_0t] at hset_le
    have hml_t_pos : 0 < Real.mittagLefflerOne α (-c * t ^ α) :=
      ODE.mittagLefflerOne_neg_mul_rpow_pos ⟨hα0, hα1.le⟩ hc.le ht0
    have hle_inv : (1 - Real.mittagLefflerOne α (-c * t ^ α)) / c ≤ 1 / c :=
      div_le_div_of_nonneg_right (by linarith) hc.le
    have hmul_c : (∫ s in Ioo T₀ t, φ (t - s)) * (c * ε / 2) ≤ (1 / c) * (c * ε / 2) :=
      mul_le_mul_of_nonneg_right (hset_le.trans hle_inv) (by positivity)
    have hring : (1 / c) * (c * ε / 2) = ε / 2 := by field_simp [hc.ne']
    linarith
  calc |∫ s in Ioo 0 t, F s|
    _ = |(∫ s in Ioo 0 T₀, F s) + (∫ s in Ioo T₀ t, F s)| := by rw [hsplit]
    _ ≤ |∫ s in Ioo 0 T₀, F s| + |∫ s in Ioo T₀ t, F s| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpiece1 hpiece2
    _ = ε := add_halves ε

private lemma fractional_infected_tendsto_zero {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) P₀ P) :
    Tendsto (fun t ↦ infected (P t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ hospitalized (P t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ icu (P t)) atTop (𝓝 0) := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  have hγ₁ := hp.hγ₁; have hγ₂ := hp.hγ₂; have hτ := hp.hτ
  let Δ : ℝ := 1 - basicReproNumber p
  have hΔ : 0 < Δ := sub_pos.mpr hR₀
  let den₃ : ℝ := 4 * (2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂ + 1)
  have hden₃ : 0 < den₃ := by positivity
  let ε₃ : ℝ := Δ / den₃
  have hε₃ : 0 < ε₃ := div_pos hΔ hden₃
  let ε₂ : ℝ := (2 * ε₃ * p.τ) / p.k₂ + Δ / (4 * (p.γ₁ + 1))
  have hε₂ : 0 < ε₂ := by positivity
  let a₁ : ℝ := Δ / 2
  have ha₁ : 0 < a₁ := half_pos hΔ
  let a₂ : ℝ := (Δ * p.k₂) / (4 * (p.γ₁ + 1))
  have ha₂ : 0 < a₂ := by positivity
  let a₃ : ℝ := ε₃ * p.k₃
  have ha₃ : 0 < a₃ := mul_pos hε₃ hk₃
  have hI_coeff : (basicReproNumber p - 1) + ε₂ * p.γ₁ + ε₃ * p.γ₂ ≤ -a₁ := by
    have h1 : ε₃ * (2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂) ≤ Δ / 4 := by
      have hle : 2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂ ≤ 2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂ + 1 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle hε₃.le
      have heq : ε₃ * (2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂ + 1) = Δ / 4 := by
        dsimp only [ε₃, den₃]
        field_simp [hden₃.ne']
      linarith
    have h2 : (Δ / 4) * (p.γ₁ / (p.γ₁ + 1)) ≤ Δ / 4 := by
      have hdiv : p.γ₁ / (p.γ₁ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Δ / 4)
      linarith
    have heq : ε₂ * p.γ₁ + ε₃ * p.γ₂ =
        ε₃ * (2 * (p.τ * p.γ₁ / p.k₂) + p.γ₂) + (Δ / 4) * (p.γ₁ / (p.γ₁ + 1)) := by
      dsimp only [ε₂]
      field_simp [hk₂.ne', (by positivity : p.γ₁ + 1 ≠ 0)]
      ring
    dsimp only [a₁, Δ]
    linarith
  have hH_coeff : -ε₂ * p.k₂ + ε₃ * p.τ ≤ -a₂ := by
    have heq : -ε₂ * p.k₂ + ε₃ * p.τ = -ε₃ * p.τ - a₂ := by
      dsimp only [ε₂, a₂]
      field_simp [hk₂.ne', (by positivity : p.γ₁ + 1 ≠ 0)]
      ring
    have hnn : 0 ≤ ε₃ * p.τ := mul_nonneg hε₃.le hτ
    linarith
  let v₁ : ℝ := lyapunovWeight₁ p
  let v₂ : ℝ := lyapunovWeight₂ p + ε₂
  let v₃ : ℝ := lyapunovWeight₃ p + ε₃
  have hv₁ : 0 < v₁ := lyapunovWeight₁_pos hp
  have hv₂ : 0 < v₂ := add_pos_of_nonneg_of_pos (lyapunovWeight₂_nonneg hp) hε₂
  have hv₃ : 0 < v₃ := add_pos_of_nonneg_of_pos (lyapunovWeight₃_nonneg hp) hε₃
  let c : ℝ := min (a₁ / v₁) (min (a₂ / v₂) (a₃ / v₃))
  have hc : 0 < c := lt_min (div_pos ha₁ hv₁) (lt_min (div_pos ha₂ hv₂) (div_pos ha₃ hv₃))
  have hcv₁ : c * v₁ ≤ a₁ := by
    have h : c * v₁ ≤ (a₁ / v₁) * v₁ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hv₁.le
    rwa [div_mul_cancel₀ _ hv₁.ne'] at h
  have hcv₂ : c * v₂ ≤ a₂ := by
    have h : c * v₂ ≤ (a₂ / v₂) * v₂ :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hv₂.le
    rwa [div_mul_cancel₀ _ hv₂.ne'] at h
  have hcv₃ : c * v₃ ≤ a₃ := by
    have h : c * v₃ ≤ (a₃ / v₃) * v₃ :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hv₃.le
    rwa [div_mul_cancel₀ _ hv₃.ne'] at h
  let V : SIHURState →L[ℝ] ℝ :=
    v₁ • EuclideanSpace.proj (1 : Fin 5) + v₂ • EuclideanSpace.proj (2 : Fin 5) +
      v₃ • EuclideanSpace.proj (3 : Fin 5)
  have hV_drift : ∀ X ∈ ODE.nonnegOrthant (Fin 5), V (sihurField p X) ≤ -c * V X := by
    intro X hX
    have hI : 0 ≤ infected X := hX 1
    have hH : 0 ≤ hospitalized X := hX 2
    have hU : 0 ≤ icu X := hX 3
    have hL := lyapunovDrift_le hp hX
    have hV_eq : V X = v₁ * infected X + v₂ * hospitalized X + v₃ * icu X := rfl
    have hVF_eq : V (sihurField p X) = lyapunovFunc p (sihurField p X) +
        ε₂ * (p.γ₁ * infected X - p.k₂ * hospitalized X) +
        ε₃ * (p.γ₂ * infected X + p.τ * hospitalized X - p.k₃ * icu X) := by
      change v₁ * infected (sihurField p X) + v₂ * hospitalized (sihurField p X) +
        v₃ * icu (sihurField p X) = _
      dsimp only [v₁, v₂, v₃]
      rw [lyapunovFunc_def, hospitalized_sihurField, icu_sihurField]
      ring
    have h1 : ((basicReproNumber p - 1) + ε₂ * p.γ₁ + ε₃ * p.γ₂) * infected X ≤
        (-c * v₁) * infected X :=
      mul_le_mul_of_nonneg_right (by linarith) hI
    have h2 : (-ε₂ * p.k₂ + ε₃ * p.τ) * hospitalized X ≤ (-c * v₂) * hospitalized X :=
      mul_le_mul_of_nonneg_right (by linarith) hH
    have h3 : (-ε₃ * p.k₃) * icu X ≤ (-c * v₃) * icu X :=
      mul_le_mul_of_nonneg_right (by linarith) hU
    rw [hVF_eq, hV_eq]
    linarith
  have hV_bound : ∀ t ≥ (0 : ℝ), V (P t) ≤ V P₀ * Real.mittagLefflerOne α (-c * t ^ α) := by
    intro t ht
    have hac : AbsolutelyContinuousOnInterval (V ∘ P) 0 t :=
      V.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac_on t ht ht)
    have hcap : ∀ τ ∈ Ioo 0 t, caputoDeriv α 0 (V ∘ P) τ ≤ 0 - c * (V ∘ P) τ := by
      intro τ hτ
      rw [caputoDeriv_clm_eq hx V hτ.1]
      have hle := hV_drift (P τ) (hx.mapsTo hτ.1.le)
      change V (sihurField p (P τ)) ≤ 0 - c * V (P τ)
      linarith
    have hbd := MeasureTheory.le_mittagLefflerOne_of_forall_caputoDeriv_le hα0 hα1 hc hac hcap
      ⟨ht, le_rfl⟩
    have h0 : (V ∘ P) 0 = V P₀ := by simp [hx.init]
    have ht_eq : (V ∘ P) t = V (P t) := rfl
    rw [h0, ht_eq, sub_zero, zero_div, zero_mul, add_zero] at hbd
    exact hbd
  have hml0 : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α)) atTop (𝓝 0) :=
    ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1.le hc
  have hV_tend : Tendsto (fun t ↦ V (P t)) atTop (𝓝 0) := by
    have hup : Tendsto (fun t : ℝ ↦ V P₀ * Real.mittagLefflerOne α (-c * t ^ α)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := V P₀).mul hml0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hnn := hx.mapsTo ht
      have hV_eq : V (P t) = v₁ * infected (P t) + v₂ * hospitalized (P t) + v₃ * icu (P t) := rfl
      rw [hV_eq]
      exact add_nonneg (add_nonneg (mul_nonneg hv₁.le (hnn 1)) (mul_nonneg hv₂.le (hnn 2)))
        (mul_nonneg hv₃.le (hnn 3))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hV_bound t ht
  have hcomp_tend {f : SIHURState → ℝ} {w : ℝ} (hw : 0 < w)
      (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ f (P t)) (hf_le : ∀ t ≥ (0 : ℝ), w * f (P t) ≤ V (P t)) :
      Tendsto (fun t ↦ f (P t)) atTop (𝓝 0) := by
    have hup : Tendsto (fun t ↦ V (P t) / w) atTop (𝓝 0) := by
      simpa using hV_tend.div_const w
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hf_nn t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (le_div_iff₀ hw).mpr (by linarith [hf_le t ht])
  refine ⟨hcomp_tend hv₁ (fun t ht ↦ (hx.mapsTo ht) 1) (fun t ht ↦ ?_),
      hcomp_tend hv₂ (fun t ht ↦ (hx.mapsTo ht) 2) (fun t ht ↦ ?_),
      hcomp_tend hv₃ (fun t ht ↦ (hx.mapsTo ht) 3) (fun t ht ↦ ?_)⟩
  · have hnn := hx.mapsTo ht
    have hV_eq : V (P t) = v₁ * (P t 1) + v₂ * (P t 2) + v₃ * (P t 3) := rfl
    rw [infected_def]
    linarith [mul_nonneg hv₂.le (hnn 2), mul_nonneg hv₃.le (hnn 3)]
  · have hnn := hx.mapsTo ht
    have hV_eq : V (P t) = v₁ * (P t 1) + v₂ * (P t 2) + v₃ * (P t 3) := rfl
    rw [hospitalized_def]
    linarith [mul_nonneg hv₁.le (hnn 1), mul_nonneg hv₃.le (hnn 3)]
  · have hnn := hx.mapsTo ht
    have hV_eq : V (P t) = v₁ * (P t 1) + v₂ * (P t 2) + v₃ * (P t 3) := rfl
    rw [icu_def]
    linarith [mul_nonneg hv₁.le (hnn 1), mul_nonneg hv₂.le (hnn 2)]

/-- **Global attractivity of `D₀` for the Caputo fractional-order SIHUR system (`0 < α < 1`,
`R₀ < 1`)** (`arXiv:2208.07717v1`, Theorem 2, Subsection `\label{sec110}`): under `p.IsBiological`
and `basicReproNumber p < 1`, every Caputo solution `P` of order `α` on `[0, ∞)` in
`ODE.nonnegOrthant (Fin 5)` (and in particular every trajectory in `feasibleRegion p`) converges to
`dfe p` as `t → ∞`. -/
theorem fractional_tendsto_dfe_of_basicReproNumber_lt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P₀ : SIHURState} {P : ℝ → SIHURState}
    (hx : ODE.IsCaputoSolutionOn α 0 (Ici 0) (ODE.nonnegOrthant (Fin 5)) (sihurField p) P₀ P) :
    Tendsto P atTop (𝓝 (dfe p)) := by
  have hP_cont : ContinuousOn P (Ici 0) := hx.continuousOn Subset.rfl
  have hcoord_cont (i : Fin 5) : ContinuousOn (fun t ↦ P t i) (Ici 0) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hP_cont
  obtain ⟨hI_tend, hH_tend, hU_tend⟩ :=
    fractional_infected_tendsto_zero hp hR₀ hα0 hα1 hx
  have hml0 : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-p.μ * t ^ α)) atTop (𝓝 0) :=
    ODE.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1.le hp.hμ
  have hR_tend : Tendsto (fun t ↦ recovered (P t)) atTop (𝓝 0) := by
    let recoveredCLM : SIHURState →L[ℝ] ℝ := EuclideanSpace.proj (4 : Fin 5)
    let gR : ℝ → ℝ := fun s ↦
      p.θ₁ * infected (P s) + p.θ₂ * hospitalized (P s) + p.θ₃ * icu (P s)
    have hgR_cont : ContinuousOn gR (Ici 0) :=
      ((continuousOn_const.mul (hcoord_cont 1)).add (continuousOn_const.mul (hcoord_cont 2))).add
        (continuousOn_const.mul (hcoord_cont 3))
    have hgR_tend : Tendsto gR atTop (𝓝 0) := by
      simpa [gR] using ((tendsto_const_nhds.mul hI_tend).add
        (tendsto_const_nhds.mul hH_tend)).add (tendsto_const_nhds.mul hU_tend)
    have hR_eq : ∀ t ≥ (0 : ℝ), recovered (P t) =
        recovered P₀ * Real.mittagLefflerOne α (-p.μ * t ^ α) +
          ODE.mittagLefflerConvolution α (-p.μ) gR t := by
      intro t ht
      have hvol : ∀ s ∈ Ico 0 (t + 1), recovered (P s) = recovered P₀ +
          riemannLiouvilleIntegral α 0 (fun r ↦ (-p.μ) * recovered (P r) + gR r) s := by
        intro s hs
        have hclm := clm_volterra_eq hα0 hα1 hx recoveredCLM hs.1
        have hcongr : riemannLiouvilleIntegral α 0 (fun r ↦ recoveredCLM (sihurField p (P r))) s =
            riemannLiouvilleIntegral α 0 (fun r ↦ (-p.μ) * recovered (P r) + gR r) s := by
          refine riemannLiouvilleIntegral_congr fun r _ ↦ ?_
          change recovered (sihurField p (P r)) = (-p.μ) * recovered (P r) + gR r
          rw [recovered_sihurField]
          dsimp only [gR]; ring
        exact hclm.trans (congrArg (recovered P₀ + ·) hcongr)
      exact ODE.eq_mittagLeffler_add_convolution_of_volterra hα0
        ((hcoord_cont 4).mono Ico_subset_Ici_self) (hgR_cont.mono Ico_subset_Ici_self)
        hvol ⟨ht, lt_add_one t⟩
    have hconv_tend := tendsto_mittagLefflerConvolution_neg_atTop hα0 hα1 hp.hμ hgR_cont hgR_tend
    have hsum_tend : Tendsto (fun t ↦ recovered P₀ * Real.mittagLefflerOne α (-p.μ * t ^ α) +
        ODE.mittagLefflerConvolution α (-p.μ) gR t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := recovered P₀).mul hml0).add hconv_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hR_eq t ht).symm
  have hN_tend : Tendsto (fun t ↦ totalPop (P t)) atTop (𝓝 (p.Λ / p.μ)) := by
    let vN : ℝ → ℝ := fun s ↦ totalPop (P s) - p.Λ / p.μ
    let gN : ℝ → ℝ := fun s ↦
      -(p.δ₁ * infected (P s) + p.δ₂ * hospitalized (P s) + p.δ₃ * icu (P s))
    have hvN_cont : ContinuousOn vN (Ici 0) := by
      have htot : ContinuousOn (fun s ↦ totalPop (P s)) (Ici 0) := by
        simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
          recovered_def]
        exact ((((hcoord_cont 0).add (hcoord_cont 1)).add (hcoord_cont 2)).add
          (hcoord_cont 3)).add (hcoord_cont 4)
      exact htot.sub continuousOn_const
    have hgN_cont : ContinuousOn gN (Ici 0) :=
      (((continuousOn_const.mul (hcoord_cont 1)).add (continuousOn_const.mul (hcoord_cont 2))).add
        (continuousOn_const.mul (hcoord_cont 3))).neg
    have hgN_tend : Tendsto gN atTop (𝓝 0) := by
      simpa [gN] using (((tendsto_const_nhds.mul hI_tend).add
        (tendsto_const_nhds.mul hH_tend)).add (tendsto_const_nhds.mul hU_tend)).neg
    have hvN_eq : ∀ t ≥ (0 : ℝ), vN t =
        (totalPop P₀ - p.Λ / p.μ) * Real.mittagLefflerOne α (-p.μ * t ^ α) +
          ODE.mittagLefflerConvolution α (-p.μ) gN t := by
      intro t ht
      have hvol : ∀ s ∈ Ico 0 (t + 1), vN s = (totalPop P₀ - p.Λ / p.μ) +
          riemannLiouvilleIntegral α 0 (fun r ↦ (-p.μ) * vN r + gN r) s := by
        intro s hs
        have hclm := clm_volterra_eq hα0 hα1 hx totalPopCLM hs.1
        have hcongr : riemannLiouvilleIntegral α 0 (fun r ↦ totalPopCLM (sihurField p (P r))) s =
            riemannLiouvilleIntegral α 0 (fun r ↦ (-p.μ) * vN r + gN r) s := by
          refine riemannLiouvilleIntegral_congr fun r _ ↦ ?_
          change totalPop (sihurField p (P r)) = (-p.μ) * vN r + gN r
          rw [totalPop_sihurField]
          dsimp only [vN, gN]
          field_simp [hp.hμ.ne']
          ring
        have h0 : totalPopCLM P₀ = totalPop P₀ := rfl
        have hs_eq : totalPopCLM (P s) = totalPop (P s) := rfl
        rw [h0, hs_eq, hcongr] at hclm
        dsimp only [vN]
        linarith
      exact ODE.eq_mittagLeffler_add_convolution_of_volterra hα0
        (hvN_cont.mono Ico_subset_Ici_self) (hgN_cont.mono Ico_subset_Ici_self)
        hvol ⟨ht, lt_add_one t⟩
    have hconv_tend := tendsto_mittagLefflerConvolution_neg_atTop hα0 hα1 hp.hμ hgN_cont hgN_tend
    have hvN_tend : Tendsto vN atTop (𝓝 0) := by
      have hsum_tend : Tendsto (fun t ↦
          (totalPop P₀ - p.Λ / p.μ) * Real.mittagLefflerOne α (-p.μ * t ^ α) +
            ODE.mittagLefflerConvolution α (-p.μ) gN t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := totalPop P₀ - p.Λ / p.μ).mul hml0).add hconv_tend
      refine hsum_tend.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hvN_eq t ht).symm
    have hadd_tend : Tendsto (fun t ↦ vN t + p.Λ / p.μ) atTop (𝓝 (p.Λ / p.μ)) := by
      simpa using hvN_tend.add (tendsto_const_nhds (x := p.Λ / p.μ))
    refine hadd_tend.congr fun t ↦ ?_
    dsimp only [vN]; ring
  have hS_tend : Tendsto (fun t ↦ susceptible (P t)) atTop (𝓝 (p.Λ / p.μ)) := by
    have hsub_tend : Tendsto (fun t ↦ totalPop (P t) - infected (P t) - hospitalized (P t) -
        icu (P t) - recovered (P t)) atTop (𝓝 (p.Λ / p.μ)) := by
      simpa using (((hN_tend.sub hI_tend).sub hH_tend).sub hU_tend).sub hR_tend
    refine hsub_tend.congr fun t ↦ ?_
    rw [totalPop_def]; ring
  let e : (Fin 5 → ℝ) ≃L[ℝ] SIHURState :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
  have hpi : Tendsto (fun t (i : Fin 5) ↦ P t i) atTop (𝓝 fun i : Fin 5 ↦ dfe p i) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact hS_tend
    · exact hI_tend
    · exact hH_tend
    · exact hU_tend
    · exact hR_tend
  exact e.continuous.continuousAt.tendsto.comp hpi

/-- **Global attractivity of `D₀` for `ODE.IsCaputoGlobalSol` (`0 < α < 1`, `R₀ < 1`)**:
every global Caputo solution `P` of order `α` to `sihurField p` remaining in
`ODE.nonnegOrthant (Fin 5)` (and in particular every solution in `feasibleRegion p`) converges to
`dfe p` as `t → ∞`. -/
theorem fractional_tendsto_dfe_of_isCaputoGlobalSol_lt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P : ℝ → SIHURState} (hsol : ODE.IsCaputoGlobalSol α (sihurField p) P)
    (hΩ : ∀ t ≥ (0 : ℝ), P t ∈ ODE.nonnegOrthant (Fin 5)) :
    Tendsto P atTop (𝓝 (dfe p)) :=
  fractional_tendsto_dfe_of_basicReproNumber_lt_one hp hR₀ hα0 hα1
    (isCaputoSolutionOn_of_isCaputoGlobalSol hsol hΩ)

end FractionalGlobalStability

end Papers.arxiv_2208_07717
