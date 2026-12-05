module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Papers.arxiv_2209_12784.AsymptoticOutage
public import Papers.arxiv_2209_12784.FadingDistribution
public import Papers.arxiv_2209_12784.FadingSpace
public import Papers.arxiv_2209_12784.OutageSeries
public import Papers.arxiv_2209_12784.SystemModel
public import Papers.arxiv_2209_12784.TimeCorrelation
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Diversity Order Analysis, Fully Correlated Fading Collapse, and Benchmark Witnesses

This module formalizes the diversity order definition and analysis (Section III-C.2, Eqs. (22)–(23))
together with the concrete Section IV benchmark system witnesses and canonical probability-space
non-vacuity instantiations from: Zheng Shi, Shaodan Ma, and Kam-Weng Tam, *"Outage Analysis on
Type I HARQ over Time-Correlated Rayleigh Fading Channels"*, `arXiv:2209.12784v1`.

1. **Diversity Order Definition and Full Diversity (Section III-C.2, Eqs. (22)–(23))**:
   $$d = -\lim_{P_T \to \infty} \frac{\ln \mathcal{P}_{\mathrm{out}}(K)}{\ln P_T},$$
   proving $d = K$ whenever $0 \le \rho < 1$, both for `outageProb` and directly for
   `P_meas.real {ω | ∀ k, I_k(ω) < R}` on any probability space carrying
   `(h₀, w) ~ i.i.d. CN(0, 1)`.
2. **Fully Correlated Fading Collapse ($\rho = 1$, Section III-C.2, line 209)**:
   when $\rho = 1$, $h_k = \sigma_k h_0$ and $\gamma_k = P_k \sigma_k^2 \|h_0\|^2$, so for any
   $K \ge 1$ the genuine mutual-information outage probability equals
   `fullyCorrelatedOutageProb p σ P_T R` $= 1 - \exp(-\inf_k (2^R - 1) / (p_k P_T \sigma_k^2))$
   and the diversity order collapses to $d = 1$.
3. **Section IV Concrete Benchmarks and Non-Vacuity**:
   explicit verification on the benchmark system ($K = 4$, $R = 2$, $\rho = 1/2$, $\delta = 1$,
   $\sigma_k = 1$, $N = 5$), including a 10 dB decade scaling identity ($10^{-4}$), Fig. 1 round
   reduction, truncation error bound, `canonicalFadingMeasure 4` diversity witnesses, and joint
   standing-hypothesis non-vacuity.

## Main declarations

* `Papers.«arxiv-2209.12784».HasDiversityOrder`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_of_tendsto_div_rpow`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_of_isLittleO`: diversity order definition (Eq. (22))
  and asymptotic extraction criteria.
* `Papers.«arxiv-2209.12784».hasDiversityOrder_asympOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_outageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent`: full diversity order
  $d = K$ for $0 \le \rho < 1$ (Eq. (23)).
* `Papers.«arxiv-2209.12784».fadingChannelCoeff_one_left`,
  `Papers.«arxiv-2209.12784».receivedSnr_fadingChannelCoeff_one_left`,
  `Papers.«arxiv-2209.12784».fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_one_eq_fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_one`: exact $\rho = 1$
  outage probability and diversity collapse $d = 1$ for $K \ge 1$.
* `Papers.«arxiv-2209.12784».hasDiversityOrder_outageProb_benchmark_four`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_benchmark_four`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_one_benchmark_four`,
  `Papers.«arxiv-2209.12784».canonicalFading_nonvacuous_witness`: Section IV benchmark witnesses
  and joint non-vacuity on `canonicalFadingMeasure 4`.

## Source correspondence

* Section III-C.2, Eq. (22) (`\label{eqn:diver_order_def}`) ↔
  `Papers.«arxiv-2209.12784».HasDiversityOrder`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_def`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_of_tendsto_div_rpow`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_of_isLittleO`
* Section III-C.2, Eq. (23) (`\label{eqn:diversity_order_def_der}`) ↔
  `Papers.«arxiv-2209.12784».hasDiversityOrder_asympOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_outageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent`
* Section III-C.2, line 209 ($\rho = 1$ collapse) ↔
  `Papers.«arxiv-2209.12784».fadingChannelCoeff_one_left`,
  `Papers.«arxiv-2209.12784».receivedSnr_fadingChannelCoeff_one_left`,
  `Papers.«arxiv-2209.12784».fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_one_eq_fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_one`
* Section IV (`\label{sec:num}`, Figs. 1–3) ↔
  `Papers.«arxiv-2209.12784».snrThreshold_two`,
  `Papers.«arxiv-2209.12784».timeCorrFactor_half_one_four_bounds`,
  `Papers.«arxiv-2209.12784».asympOutageProb_zero_lt_half_four`,
  `Papers.«arxiv-2209.12784».asympOutageProb_benchmark_four_decade_ratio`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_outageProb_benchmark_four`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_benchmark_four`,
  `Papers.«arxiv-2209.12784».tendsto_outageProb_div_asympOutageProb_benchmark_four`,
  `Papers.«arxiv-2209.12784».outageTruncationError_benchmark_four_five_le`,
  `Papers.«arxiv-2209.12784».outageProb_benchmark_four_le_three`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_fullyCorrelatedOutageProb_benchmark_four`,
  `Papers.«arxiv-2209.12784».hasDiversityOrder_measureReal_outageEvent_one_benchmark_four`,
  `Papers.«arxiv-2209.12784».canonicalFading_nonvacuous_witness`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Diversity Order of Type I HARQ (`0 ≤ ρ < 1`, Section III-C.2, Eqs. (22)–(23)) -/

/-- A family of outage probabilities $f(P_T)$ indexed by the transmit power scale $P_T$ has
diversity order $d$ if (Section III-C.2, Eq. (22), `\label{eqn:diver_order_def}`)
$$\lim_{P_T \to \infty} -\frac{\ln f(P_T)}{\ln P_T} = d.$$ -/
def HasDiversityOrder (f : ℝ → ℝ) (d : ℝ) : Prop :=
  Tendsto (fun P_T : ℝ ↦ -Real.log (f P_T) / Real.log P_T) atTop (𝓝 d)

/-- Definitional expansion of `HasDiversityOrder`. -/
theorem hasDiversityOrder_def (f : ℝ → ℝ) (d : ℝ) :
    HasDiversityOrder f d ↔
      Tendsto (fun P_T : ℝ ↦ -Real.log (f P_T) / Real.log P_T) atTop (𝓝 d) := by
  rfl

/-- If $f(P_T) / (c P_T^{-d}) \to 1$ as $P_T \to \infty$ for some constant $c > 0$, then $f$ has
diversity order $d$:
$$-\frac{\ln f(P_T)}{\ln P_T}
  = d - \frac{\ln(c \cdot f(P_T) / (c P_T^{-d}))}{\ln P_T} \to d.$$ -/
theorem hasDiversityOrder_of_tendsto_div_rpow {f : ℝ → ℝ} {c d : ℝ}
    (hc : 0 < c) (hf : Tendsto (fun P_T : ℝ ↦ f P_T / (c * P_T ^ (-d))) atTop (𝓝 1)) :
    HasDiversityOrder f d := by
  rw [hasDiversityOrder_def]
  let g : ℝ → ℝ := fun P_T ↦ f P_T / (c * P_T ^ (-d))
  have hgc : Tendsto (fun P_T : ℝ ↦ g P_T * c) atTop (𝓝 c) := by simpa using hf.mul_const c
  have hlog_gc : Tendsto (fun P_T : ℝ ↦ Real.log (g P_T * c)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hgc
  have hdiv_zero : Tendsto (fun P_T : ℝ ↦ Real.log (g P_T * c) / Real.log P_T) atTop (𝓝 0) :=
    hlog_gc.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun P_T : ℝ ↦ d - Real.log (g P_T * c) / Real.log P_T) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.sub hdiv_zero
  have hg_pos : ∀ᶠ P_T in atTop, 0 < g P_T := hf.eventually (lt_mem_nhds zero_lt_one)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hg_pos] with P_T hPT1 hgP
  have hPT0 : 0 < P_T := zero_lt_one.trans hPT1
  have hrpow_pos : 0 < P_T ^ (-d) := Real.rpow_pos_of_pos hPT0 _
  have hlog_pos : 0 < Real.log P_T := Real.log_pos hPT1
  have hf_eq : f P_T = (g P_T * c) * P_T ^ (-d) := by
    dsimp [g]
    have hc_ne : c ≠ 0 := hc.ne'
    have hr_ne : P_T ^ (-d) ≠ 0 := hrpow_pos.ne'
    field_simp [hc_ne, hr_ne]
  rw [hf_eq, Real.log_mul (mul_pos hgP hc).ne' hrpow_pos.ne', Real.log_rpow hPT0]
  field_simp [hlog_pos.ne']
  ring

/-- If $f(P_T) - c P_T^{-d} = o(P_T^{-d})$ as $P_T \to \infty$ with $c > 0$, then $f$ has
diversity order $d$. -/
theorem hasDiversityOrder_of_isLittleO {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hf : Asymptotics.IsLittleO atTop
      (fun P_T : ℝ ↦ f P_T - c * P_T ^ (-d))
      (fun P_T : ℝ ↦ P_T ^ (-d))) :
    HasDiversityOrder f d := by
  refine hasDiversityOrder_of_tendsto_div_rpow hc ?_
  have h0 := (hf.tendsto_div_nhds_zero.div_const c).add_const 1
  rw [zero_div, zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  have hrpow_ne : P_T ^ (-d) ≠ 0 := (Real.rpow_pos_of_pos hPT _).ne'
  rw [div_div, sub_div, mul_comm c (P_T ^ (-d)),
    div_self (mul_ne_zero hrpow_ne hc.ne'), sub_add_cancel]

/-- The decoupled high-SNR asymptotic outage probability
`fun P_T ↦ asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R` achieves full diversity order
$d = K$. -/
theorem hasDiversityOrder_asympOutageProb {ρ δ : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) :
    HasDiversityOrder (fun P_T ↦ asympOutageProb ρ δ (fun k ↦ p k * P_T) σ R) (K : ℝ) := by
  refine hasDiversityOrder_of_tendsto_div_rpow (asympOutageProb_pos hp hσ hρ0 hρ1 hδ hR) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [asympOutageProb_mul_scale_eq_const_mul_rpow ρ δ p σ hPT R,
    div_self (mul_ne_zero (asympOutageProb_pos hp hσ hρ0 hρ1 hδ hR).ne'
      (Real.rpow_pos_of_pos hPT _).ne')]

/-- For any number of maximum HARQ rounds $K$, time correlation $\rho \in [0, 1)$, feedback
delay $\delta > 0$, positive power allocation $p_k > 0$, nonzero $\sigma_k$, and positive
transmission rate $R > 0$, the exact Type I HARQ outage probability `outageProb` achieves full
diversity order $d = K$ (Section III-C.2, Eq. (23), `\label{eqn:diversity_order_def_der}`):
$$-\lim_{P_T \to \infty} \frac{\ln \mathcal{P}_{\mathrm{out}}(K)}{\ln P_T} = K.$$ -/
theorem hasDiversityOrder_outageProb {ρ δ : ℝ} {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R) :
    HasDiversityOrder (fun P_T ↦ outageProb ρ δ (fun k ↦ p k * P_T) σ R) (K : ℝ) := by
  refine hasDiversityOrder_of_tendsto_div_rpow (asympOutageProb_pos hp hσ hρ0 hρ1 hδ hR) ?_
  refine (tendsto_outageProb_div_asympOutageProb_atTop hp hσ hρ0 hρ1 hδ hR).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [asympOutageProb_mul_scale_eq_const_mul_rpow ρ δ p σ hPT R]

/-- **Eq. (23) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, the Type I HARQ mutual-information outage probability
`P(∀ k, log₂(1 + γ_k) < R)` under `P_k = p_k P_T` achieves full diversity order `K` whenever
`0 ≤ ρ < 1`. -/
theorem hasDiversityOrder_measureReal_outageEvent
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {p σ : Fin K → ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas) :
    HasDiversityOrder
      (fun P_T ↦ P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo
          (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R})
      (K : ℝ) := by
  rw [hasDiversityOrder_def]
  refine (hasDiversityOrder_outageProb hp hσ hρ0 hρ1 hδ hR).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ
    (fun k ↦ p k * P_T) σ (fun k ↦ mul_pos (hp k) hPT) hσ hh₀ hw hind R]

/-! ### 2. Fully Correlated Fading Collapse (`ρ = 1`, Section III-C.2, line 209) -/

/-- Under fully correlated fading ($\rho = 1$), the channel coefficient in every HARQ round $k$
is determined by the single reference complex Gaussian variable $h_0$:
$h_k = \sigma_k h_0$. -/
@[simp]
theorem fadingChannelCoeff_one_left (δ : ℝ) (σ : Fin K → ℝ) (h₀ : ℂ) (w : Fin K → ℂ)
    (k : Fin K) : fadingChannelCoeff 1 δ σ h₀ w k = (σ k : ℂ) * h₀ := by
  rw [fadingChannelCoeff_def]; simp

/-- Under fully correlated fading ($\rho = 1$), the received SNR in round $k$ equals
$\gamma_k = P_k \sigma_k^2 \|h_0\|^2$. -/
theorem receivedSnr_fadingChannelCoeff_one_left (δ : ℝ) (P σ : Fin K → ℝ) (h₀ : ℂ)
    (w : Fin K → ℂ) (k : Fin K) :
    receivedSnr P (fadingChannelCoeff 1 δ σ h₀ w) k = P k * (σ k) ^ 2 * ‖h₀‖ ^ 2 := by
  rw [receivedSnr_def, fadingChannelCoeff_one_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The $K$-round Type I HARQ outage probability under fully correlated Rayleigh fading
($\rho = 1$, where $h_k = \sigma_k h_0$ with $\|h_0\|^2 \sim \mathrm{Exp}(1)$ and
$P_k = p_k P_T$): for $K \ge 1$,
$$\mathbb{P}\left(\forall k,\ P_k \sigma_k^2 \|h_0\|^2 < 2^R - 1\right)
  = 1 - \exp\left(-\inf_{1 \le k \le K} \frac{2^R - 1}{p_k P_T \sigma_k^2}\right),$$
and $1$ when $K = 0$ (vacuous outage event). -/
def fullyCorrelatedOutageProb (p σ : Fin K → ℝ) (P_T R : ℝ) : ℝ :=
  if 0 < K then
    1 - Real.exp (-(⨅ k : Fin K, ((2 : ℝ) ^ R - 1) / (p k * P_T * (σ k) ^ 2)))
  else 1

/-- Definitional expansion of `fullyCorrelatedOutageProb`. -/
theorem fullyCorrelatedOutageProb_def (p σ : Fin K → ℝ) (P_T R : ℝ) :
    fullyCorrelatedOutageProb p σ P_T R =
      if 0 < K then
        1 - Real.exp (-(⨅ k : Fin K, ((2 : ℝ) ^ R - 1) / (p k * P_T * (σ k) ^ 2)))
      else 1 := by
  rfl

/-- Explicit closed form of `fullyCorrelatedOutageProb` for $K \ge 1$. -/
theorem fullyCorrelatedOutageProb_of_pos (hK : 0 < K) (p σ : Fin K → ℝ) (P_T R : ℝ) :
    fullyCorrelatedOutageProb p σ P_T R =
      1 - Real.exp (-(⨅ k : Fin K, ((2 : ℝ) ^ R - 1) / (p k * P_T * (σ k) ^ 2))) := by
  simp [fullyCorrelatedOutageProb_def, hK]

/-- For $K = 0$ transmissions, the fully correlated outage probability is $1$. -/
@[simp]
theorem fullyCorrelatedOutageProb_zero (p σ : Fin 0 → ℝ) (P_T R : ℝ) :
    fullyCorrelatedOutageProb p σ P_T R = 1 := by
  simp [fullyCorrelatedOutageProb_def]

/-- **Genuine probability-space evaluation at $\rho = 1$**: on any probability space carrying
`h₀ ~ CN(0, 1)`, the exact mutual-information outage probability
`P(∀ k, log₂(1 + γ_k) < R)` under fully correlated fading (`ρ = 1`) and `P_k = p_k P_T` equals
`fullyCorrelatedOutageProb p σ P_T R` for all `K : ℕ`, `P_T > 0`, and `R ≥ 0`. -/
theorem measureReal_outageEvent_one_eq_fullyCorrelatedOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {p σ : Fin K → ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0)
    (δ : ℝ) {P_T : ℝ} (hPT : 0 < P_T) {R : ℝ} (hR : 0 ≤ R)
    {h₀ : Ω → ℂ} (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas) (w : Ω → Fin K → ℂ) :
    P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo
          (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff 1 δ σ (h₀ ω) (w ω)) k) < R} =
      fullyCorrelatedOutageProb p σ P_T R := by
  have _ : IsProbabilityMeasure P_meas :=
    hh₀.isProbabilityMeasure_iff.mpr isProbabilityMeasure_stdComplexGaussianMeasure
  by_cases hK : 0 < K
  · have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    have hP_nonneg : ∀ k : Fin K, 0 ≤ p k * P_T := fun k ↦ (mul_pos (hp k) hPT).le
    have hγ : ∀ ω (k : Fin K), 0 ≤
        receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff 1 δ σ (h₀ ω) (w ω)) k :=
      fun ω k ↦ receivedSnr_nonneg _ k (hP_nonneg k)
    rw [outageEvent_eq_snrThreshold_event _ R hγ]
    let f : Fin K → ℝ := fun k ↦ snrThreshold R / (p k * P_T * (σ k) ^ 2)
    let m : ℝ := ⨅ k : Fin K, f k
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := f)
    have hle : ∀ k : Fin K, m ≤ f k := fun k ↦ ciInf_le (Finite.bddBelow_range f) k
    have hev :
        {ω | ∀ k : Fin K,
            receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff 1 δ σ (h₀ ω) (w ω)) k <
              snrThreshold R} =
          {ω | ‖h₀ ω‖ ^ 2 < m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, receivedSnr_fadingChannelCoeff_one_left]
      constructor
      · intro h
        have hk : p k₀ * P_T * (σ k₀) ^ 2 * ‖h₀ ω‖ ^ 2 < snrThreshold R := h k₀
        have hpos : 0 < p k₀ * P_T * (σ k₀) ^ 2 :=
          mul_pos (mul_pos (hp k₀) hPT) (sq_pos_of_ne_zero (hσ k₀))
        change ‖h₀ ω‖ ^ 2 < ⨅ k : Fin K, f k
        rw [← hk₀]
        exact (lt_div_iff₀' hpos).mpr hk
      · intro h k
        have hpos : 0 < p k * P_T * (σ k) ^ 2 :=
          mul_pos (mul_pos (hp k) hPT) (sq_pos_of_ne_zero (hσ k))
        exact (lt_div_iff₀' hpos).mp (h.trans_le (hle k))
    have hX : HasLaw (fun ω ↦ ‖h₀ ω‖ ^ 2) (expMeasure 1) P_meas := by
      have hmeas : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
      exact (HasLaw.mk hmeas.aemeasurable map_norm_sq_stdComplexGaussianMeasure).comp hh₀
    have hm0 : 0 ≤ m := le_ciInf fun k ↦
      div_nonneg (snrThreshold_nonneg hR)
        (mul_pos (mul_pos (hp k) hPT) (sq_pos_of_ne_zero (hσ k))).le
    have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hIic_eq : (expMeasure 1).real (Set.Iic m) = (expMeasure 1).real (Set.Iio m) := by
      have hsub : Set.Iic m ⊆ Set.Iio m ∪ {m} := fun x hx ↦ hx.lt_or_eq
      have hsing : (expMeasure 1).real {m} = 0 := by
        rw [measureReal_def, measure_singleton m, ENNReal.toReal_zero]
      have hle2 : (expMeasure 1).real (Set.Iic m) ≤ (expMeasure 1).real (Set.Iio m) :=
        (measureReal_mono hsub).trans
          ((measureReal_union_le _ _).trans_eq (by rw [hsing, add_zero]))
      exact le_antisymm hle2 (measureReal_mono Iio_subset_Iic_self)
    rw [hev, hX.measureReal_eq (p := fun x ↦ x < m) measurableSet_Iio]
    change (expMeasure 1).real (Set.Iio m) = _
    rw [← hIic_eq, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos m, ite_eq_left hm0, one_mul,
      fullyCorrelatedOutageProb_of_pos hK]
    simp only [m, f, snrThreshold_def]
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    subst hK0
    have hev :
        {ω | ∀ k : Fin 0,
            roundMutualInfo
              (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff 1 δ σ (h₀ ω) (w ω)) k) < R} =
          Set.univ := by
      ext ω; simp
    rw [hev, probReal_univ, fullyCorrelatedOutageProb_zero]

/-- Under fully correlated fading channels ($\rho = 1$), no time diversity is achieved from
retransmissions: for any $K \ge 1$, the diversity order of `fullyCorrelatedOutageProb` reduces
to $1$ (Section III-C.2, line 209). -/
theorem hasDiversityOrder_fullyCorrelatedOutageProb (hK : 0 < K) {p σ : Fin K → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) {R : ℝ} (hR : 0 < R) :
    HasDiversityOrder (fun P_T ↦ fullyCorrelatedOutageProb p σ P_T R) 1 := by
  have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let c : Fin K → ℝ := fun k ↦ ((2 : ℝ) ^ R - 1) / (p k * (σ k) ^ 2)
  have hc_pos : ∀ k : Fin K, 0 < c k := fun k ↦ by
    have h2R : 0 < (2 : ℝ) ^ R - 1 := by rw [← snrThreshold_def]; exact snrThreshold_pos hR
    exact div_pos h2R (mul_pos (hp k) (sq_pos_of_ne_zero (hσ k)))
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := c)
  have hc_min_pos : 0 < c k₀ := hc_pos k₀
  have hc_le : ∀ k : Fin K, c k₀ ≤ c k := fun k ↦ by
    rw [hk₀]; exact ciInf_le (Finite.bddBelow_range c) k
  have hinf_eq : ∀ {P_T : ℝ}, 0 < P_T →
      (⨅ k : Fin K, ((2 : ℝ) ^ R - 1) / (p k * P_T * (σ k) ^ 2)) = c k₀ / P_T := by
    intro P_T hPT
    have hfun :
        (fun k : Fin K ↦ ((2 : ℝ) ^ R - 1) / (p k * P_T * (σ k) ^ 2)) =
          fun k : Fin K ↦ c k / P_T := by
      ext k; dsimp [c]; rw [div_div]; ring_nf
    rw [hfun]
    exact le_antisymm (ciInf_le (Finite.bddBelow_range (fun k : Fin K ↦ c k / P_T)) k₀)
      (le_ciInf fun k ↦ div_le_div_of_nonneg_right (hc_le k) hPT.le)
  refine hasDiversityOrder_of_tendsto_div_rpow hc_min_pos ?_
  have hlow_lim : Tendsto (fun P_T : ℝ ↦ 1 / (1 + c k₀ / P_T)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun P_T : ℝ ↦ c k₀ / P_T) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun P_T : ℝ ↦ 1 + c k₀ / P_T) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add h0
    simpa only [inv_one, one_div] using h1.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    let x : ℝ := c k₀ / P_T
    have hx_pos : 0 < x := div_pos hc_min_pos hPT
    have hx_eq : c k₀ * P_T ^ (-(1 : ℝ)) = x := by
      dsimp [x]; rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [fullyCorrelatedOutageProb_of_pos hK, hinf_eq hPT, hx_eq]
    have h1x_pos : 0 < 1 + x := by linarith
    have hexp_le : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos x) h1x_pos]
      simpa [add_comm] using Real.add_one_le_exp x
    have hid : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [h1x_pos.ne']; ring
    rw [le_div_iff₀ hx_pos, one_div_mul_eq_div]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
    let x : ℝ := c k₀ / P_T
    have hx_pos : 0 < x := div_pos hc_min_pos hPT
    have hx_eq : c k₀ * P_T ^ (-(1 : ℝ)) = x := by
      dsimp [x]; rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [fullyCorrelatedOutageProb_of_pos hK, hinf_eq hPT, hx_eq, div_le_one hx_pos]
    linarith [Real.add_one_le_exp (-x)]

/-- **Diversity collapse at $\rho = 1$ (probability-space form)**: on any probability space
carrying `h₀ ~ CN(0, 1)` with `K ≥ 1`, `∀ k, 0 < p k`, `∀ k, σ k ≠ 0`, and `R > 0`, the genuine
Type I HARQ mutual-information outage probability under fully correlated fading (`ρ = 1`) has
diversity order `1`. -/
theorem hasDiversityOrder_measureReal_outageEvent_one
    {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω} (hK : 0 < K)
    {p σ : Fin K → ℝ} (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (δ : ℝ) {R : ℝ} (hR : 0 < R)
    {h₀ : Ω → ℂ} (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas) (w : Ω → Fin K → ℂ) :
    HasDiversityOrder
      (fun P_T ↦ P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo
          (receivedSnr (fun k ↦ p k * P_T) (fadingChannelCoeff 1 δ σ (h₀ ω) (w ω)) k) < R})
      1 := by
  rw [hasDiversityOrder_def]
  refine (hasDiversityOrder_fullyCorrelatedOutageProb hK hp hσ hR).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_T hPT
  rw [measureReal_outageEvent_one_eq_fullyCorrelatedOutageProb hp hσ δ hPT hR.le hh₀ w]

/-! ### 3. Section IV Benchmark System Witnesses and Canonical Non-Vacuity -/

/-- For the benchmark transmission rate $R = 2\ \mathrm{bps/Hz}$, the SNR outage threshold is
$2^2 - 1 = 3$. -/
@[simp]
theorem snrThreshold_two : snrThreshold 2 = 3 := by
  rw [snrThreshold_def]; norm_num

/-- On the $K = 4$, $\rho = 1/2$, $\delta = 1$ benchmark configuration (Fig. 2), the time
correlation factor satisfies $0 < \ell(1/2, 4) < 1$. -/
theorem timeCorrFactor_half_one_four_bounds :
    0 < timeCorrFactor (1 / 2) 1 4 ∧ timeCorrFactor (1 / 2) 1 4 < 1 := by
  refine ⟨timeCorrFactor_pos (ρ := 1 / 2) (δ := 1) (by norm_num) (by norm_num) zero_lt_one 4, ?_⟩
  calc timeCorrFactor (1 / 2) 1 4
      < timeCorrFactor 0 1 4 :=
        strictAntiOn_timeCorrFactor zero_lt_one (by decide : 2 ≤ 4)
          ⟨le_rfl, zero_lt_one⟩ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩
          (by norm_num : (0 : ℝ) < 1 / 2)
    _ = 1 := timeCorrFactor_zero_left zero_lt_one 4

/-- On the $K = 4$, $R = 2$, $\sigma_k = 1$, $\delta = 1$ benchmark system with uniform transmit
power $P_T > 0$, time correlation $\rho = 1/2$ strictly increases the asymptotic outage probability
compared to uncorrelated fading $\rho = 0$. -/
theorem asympOutageProb_zero_lt_half_four {P_T : ℝ} (hPT : 0 < P_T) :
    asympOutageProb 0 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 <
      asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 :=
  asympOutageProb_zero_lt (by decide : 2 ≤ 4) (fun _ ↦ hPT) (fun _ ↦ one_ne_zero)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num)

/-- Section IV, Fig. 1 (`\label{sec:num}`, line 224) decade scaling on the $K = 4$ benchmark:
a 10 dB increase in transmit power ($P_T \mapsto 10 P_T$) multiplies the high-SNR asymptotic
outage probability by $10^{-4}$. -/
theorem asympOutageProb_benchmark_four_decade_ratio {P_T : ℝ} (hPT : 0 < P_T) :
    asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ 10 * P_T) (fun _ ↦ 1) 2 /
        asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 =
      (10 : ℝ) ^ (-(4 : ℝ)) := by
  have h1 := asympOutageProb_mul_scale_eq_const_mul_rpow (K := 4)
    (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) (P_T := 10) (by norm_num) 2
  have hpos : 0 < asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 :=
    asympOutageProb_pos (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
      zero_lt_one (by norm_num)
  have hfun : (fun _ : Fin 4 ↦ P_T * 10) = (fun _ : Fin 4 ↦ 10 * P_T) := by
    ext _; ring
  rw [hfun] at h1
  rw [h1]
  norm_num
  rw [mul_div_cancel_left₀ _ hpos.ne']

/-- Concrete witness that `outageProb` on the $K = 4$, $R = 2$, $\rho = 1/2$, $\delta = 1$,
$\sigma_k = 1$ benchmark system achieves diversity order $d = 4$. -/
theorem hasDiversityOrder_outageProb_benchmark_four :
    HasDiversityOrder
      (fun P_T ↦ outageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2) 4 := by
  have h := hasDiversityOrder_outageProb (K := 4) (ρ := 1 / 2) (δ := 1)
    (p := fun _ : Fin 4 ↦ (1 : ℝ)) (σ := fun _ : Fin 4 ↦ (1 : ℝ)) (R := 2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num)
  simpa only [one_mul, Nat.cast_ofNat] using h

/-- Unconditional canonical probability-space witness on `canonicalFadingMeasure 4`: the exact
mutual-information outage probability of the $K = 4$, $R = 2$, $\rho = 1/2$, $\delta = 1$,
$\sigma_k = 1$ benchmark system achieves diversity order $d = 4$. -/
theorem hasDiversityOrder_measureReal_outageEvent_benchmark_four :
    HasDiversityOrder
      (fun P_T ↦ (canonicalFadingMeasure 4).real {ω | ∀ k : Fin 4,
        roundMutualInfo (receivedSnr (fun _ : Fin 4 ↦ P_T)
          (fadingChannelCoeff (1 / 2) 1 (fun _ ↦ 1) ω.1 ω.2) k) < 2})
      4 := by
  have h := hasDiversityOrder_measureReal_outageEvent (K := 4)
    (P_meas := canonicalFadingMeasure 4) (ρ := 1 / 2) (δ := 1)
    (p := fun _ : Fin 4 ↦ (1 : ℝ)) (σ := fun _ : Fin 4 ↦ (1 : ℝ)) (R := 2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) (hasLaw_fst_canonicalFadingMeasure 4)
    (hasLaw_eval_snd_canonicalFadingMeasure 4) (iIndepFun_canonicalFadingMeasure 4)
  simpa only [one_mul, Nat.cast_ofNat] using h

/-- Concrete witness that `outageProb` and `asympOutageProb` are asymptotically equivalent as
$P_T \to \infty$ on the $K = 4$, $R = 2$, $\rho = 1/2$, $\delta = 1$, $\sigma_k = 1$ benchmark
system. -/
theorem tendsto_outageProb_div_asympOutageProb_benchmark_four :
    Tendsto
      (fun P_T ↦
        outageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 /
          asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2)
      atTop (𝓝 1) := by
  have h := tendsto_outageProb_div_asympOutageProb_atTop (K := 4) (ρ := 1 / 2) (δ := 1)
    (p := fun _ : Fin 4 ↦ (1 : ℝ)) (σ := fun _ : Fin 4 ↦ (1 : ℝ)) (R := 2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num)
  simpa only [one_mul] using h

/-- Concrete truncation error witness (Section IV, Fig. 3) on the $K = 4$, $R = 2$, $\rho = 1/2$,
$\delta = 1$, $\sigma_k = 1$ benchmark system at truncation order $N = 5$ for any $P_T > 0$:
$$0 \le \mathrm{outageTruncationError}(1/2, 1, P_T, 1, 2, 5)
  \le \left(\frac{\mathrm{corrRatioSum}(1/2, 1, 4)}
      {1 + \mathrm{corrRatioSum}(1/2, 1, 4)}\right)^6.$$ -/
theorem outageTruncationError_benchmark_four_five_le {P_T : ℝ} (hPT : 0 < P_T) :
    0 ≤ outageTruncationError (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 5 ∧
      outageTruncationError (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 5 ≤
        (corrRatioSum (1 / 2) 1 4 / (1 + corrRatioSum (1 / 2) 1 4)) ^ 6 :=
  ⟨outageTruncationError_nonneg (fun _ ↦ hPT) (fun _ ↦ one_ne_zero)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) 5,
    outageTruncationError_le_pow (fun _ ↦ hPT) (fun _ ↦ one_ne_zero)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) 5⟩

/-- Concrete benchmark instantiation of Fig. 1 (`outageProb_succ_le`): for uniform $P_T > 0$,
$\rho = 1/2$, $\delta = 1$, $\sigma_k = 1$, and $R = 2$, $4$ HARQ rounds achieve no larger
outage probability than $3$ HARQ rounds. -/
theorem outageProb_benchmark_four_le_three {P_T : ℝ} (hPT : 0 < P_T) :
    outageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 ≤
      outageProb (1 / 2) 1 (fun _ : Fin 3 ↦ P_T) (fun _ ↦ 1) 2 :=
  outageProb_succ_le (by norm_num) (by norm_num) zero_lt_one
    (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) 2

/-- Concrete witness that under fully correlated fading ($\rho = 1$), the $K = 4$, $R = 2$,
$\sigma_k = 1$ benchmark system has diversity order $d = 1$ rather than $4$. -/
theorem hasDiversityOrder_fullyCorrelatedOutageProb_benchmark_four :
    HasDiversityOrder
      (fun P_T ↦ fullyCorrelatedOutageProb (fun _ : Fin 4 ↦ 1) (fun _ ↦ 1) P_T 2) 1 :=
  hasDiversityOrder_fullyCorrelatedOutageProb (by decide : 0 < 4)
    (fun _ ↦ zero_lt_one) (fun _ ↦ one_ne_zero) (by norm_num)

/-- Unconditional canonical probability-space witness on `canonicalFadingMeasure 4`: under fully
correlated fading ($\rho = 1$), the $K = 4$, $R = 2$, $\sigma_k = 1$ mutual-information outage
probability has diversity order $d = 1$. -/
theorem hasDiversityOrder_measureReal_outageEvent_one_benchmark_four :
    HasDiversityOrder
      (fun P_T ↦ (canonicalFadingMeasure 4).real {ω | ∀ k : Fin 4,
        roundMutualInfo (receivedSnr (fun _ : Fin 4 ↦ P_T)
          (fadingChannelCoeff 1 1 (fun _ ↦ 1) ω.1 ω.2) k) < 2})
      1 := by
  have h := hasDiversityOrder_measureReal_outageEvent_one (K := 4) (by decide : 0 < 4)
    (P_meas := canonicalFadingMeasure 4) (p := fun _ : Fin 4 ↦ (1 : ℝ))
    (σ := fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ one_ne_zero)
    (δ := 1) (R := 2) (by norm_num) (hasLaw_fst_canonicalFadingMeasure 4) (fun ω ↦ ω.2)
  simpa only [one_mul] using h

/-- **Standing-hypothesis joint non-vacuity witness**: on the canonical probability space
`(ℂ × (Fin 4 → ℂ), canonicalFadingMeasure 4)` with the Section IV benchmark parameters
`K = 4, R = 2, ρ = 1/2, δ = 1, σ_k = 1` and any `P_T > 0`, all standing model and outage
hypotheses hold jointly and non-degenerately: `canonicalFadingMeasure 4` is a probability
measure carrying jointly independent `h₀, w₁, ..., w_4 ~ CN(0, 1)`, `E[‖h_k‖^2] = 1`, and
`0 < P(∀ k, I_k < 2) ≤ 1` with `0 < asympOutageProb`. -/
theorem canonicalFading_nonvacuous_witness {P_T : ℝ} (hPT : 0 < P_T) :
    IsProbabilityMeasure (canonicalFadingMeasure 4) ∧
      HasLaw (Prod.fst : ℂ × (Fin 4 → ℂ) → ℂ) stdComplexGaussianMeasure
        (canonicalFadingMeasure 4) ∧
      (∀ k : Fin 4, HasLaw (fun ω : ℂ × (Fin 4 → ℂ) ↦ ω.2 k) stdComplexGaussianMeasure
        (canonicalFadingMeasure 4)) ∧
      iIndepFun (fun (i : Option (Fin 4)) (ω : ℂ × (Fin 4 → ℂ)) ↦ i.elim ω.1 ω.2)
        (canonicalFadingMeasure 4) ∧
      (∀ k : Fin 4,
        (∫ ω : ℂ × (Fin 4 → ℂ),
          ‖fadingChannelCoeff (1 / 2) 1 (fun _ ↦ 1) ω.1 ω.2 k‖ ^ 2
            ∂canonicalFadingMeasure 4) = 1) ∧
      (0 < (canonicalFadingMeasure 4).real {ω | ∀ k : Fin 4,
        roundMutualInfo (receivedSnr (fun _ : Fin 4 ↦ P_T)
          (fadingChannelCoeff (1 / 2) 1 (fun _ ↦ 1) ω.1 ω.2) k) < 2} ∧
        (canonicalFadingMeasure 4).real {ω | ∀ k : Fin 4,
          roundMutualInfo (receivedSnr (fun _ : Fin 4 ↦ P_T)
            (fadingChannelCoeff (1 / 2) 1 (fun _ ↦ 1) ω.1 ω.2) k) < 2} ≤ 1) ∧
      0 < asympOutageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 := by
  let μ := canonicalFadingMeasure 4
  have hh₀ := hasLaw_fst_canonicalFadingMeasure 4
  have hw := hasLaw_eval_snd_canonicalFadingMeasure 4
  have hind := iIndepFun_canonicalFadingMeasure 4
  have hev :
      μ.real {ω | ∀ k : Fin 4,
          roundMutualInfo (receivedSnr (fun _ : Fin 4 ↦ P_T)
            (fadingChannelCoeff (1 / 2) 1 (fun _ ↦ 1) ω.1 ω.2) k) < 2} =
        outageProb (1 / 2) 1 (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) 2 :=
    measureReal_outageEvent_fadingChannelCoeff_eq_outageProb (by norm_num) (by norm_num) zero_lt_one
      (fun _ : Fin 4 ↦ P_T) (fun _ ↦ 1) (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) hh₀ hw hind 2
  refine ⟨inferInstance, hh₀, hw, hind, fun k ↦ ?_, ?_, ?_⟩
  · simpa using integral_norm_sq_fadingChannelCoeff_of_hasLaw (by norm_num) (by norm_num)
      zero_lt_one (fun _ ↦ (1 : ℝ)) hh₀ hw hind k
  · rw [hev]
    exact ⟨outageProb_pos (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
        zero_lt_one (by norm_num),
      outageProb_le_one (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
        zero_lt_one (by norm_num)⟩
  · exact asympOutageProb_pos (fun _ ↦ hPT) (fun _ ↦ one_ne_zero) (by norm_num) (by norm_num)
      zero_lt_one (by norm_num)

end Papers.arxiv_2209_12784

end
