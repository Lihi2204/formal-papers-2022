module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.NegativeDependence
public import Papers.arxiv_2201_03463.PerturbationBounds
public import Papers.arxiv_2201_03463.StrongStationaryTime

/-!
# Two-Sided Mixing Estimates, Spectral Gap, Mixing Window, and Stronger Metrics

Formalizes Section 1.2 (`\label{th:main}`, `\label{co:gap}`, `\label{co:width}`, `\label{co:UB}`,
`\label{co:LB}`, `\label{co:metrics}`) and Section 3.3 (`\label{sec:coro}`) of Justin Salez,
*Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463`,
`draft.tex`, lines 183–351 and 658–756):

1. **Main two-sided mixing theorem (`\label{th:main}`) and ergodic convergence**:
   - `tvDistVec_exclTransition_extremal_ge` and `exclMaxTvDist_ge`:
     $\|P_t(x_\star, \cdot) - \pi\|_{\mathrm{TV}} \ge \frac{\|z(t)\|^2}{4 + \|z(t)\|^2}$.
   - `l2DivVec_exclTransition_le_prod`, `l2DivVec_exclTransition_le_mul`,
     `l2DivVec_exclTransition_le`, and `exclMaxL2Div_le`:
     $\max_x \|P_t(x, \cdot)/\pi - 1\|_{L^2_\pi} \le \sqrt{\exp(\|z(t)\|^2 / \rho_\star) - 1}$.
   - `tendsto_exclMaxL2Div_atTop`, `tendsto_exclMaxTvDist_atTop`, and `tendsto_exclSemigroup_atTop`:
     $P_t(x, y) \to \pi(y)$ as $t \to \infty$ on connected networks with nonempty boundary.
2. **Exact spectral gap (`\label{co:gap}`)**:
   - `exclLinearObs` ($f_v(x) = \langle v, x - \rho \rangle$),
     `exclGenerator_mulVec_exclLinearObs`, `exclGenerator_mulVec_exclLinearObs_perronVec`, and
     `ctmcSpectralGap_exclGenerator` / `ctmcSpectralGap_exclGenerator_of_isConnected`:
     $\gamma(L) = \lambda$.
3. **Mixing window and general mixing-time bounds (`\label{co:width}`, `\label{co:UB}`,
   `\label{co:LB}`)**:
   - `exclMixTime_sub_le` and `exists_exclMixTime_sub_le`:
     $t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
     \frac{3 / (\varepsilon \rho_\star)}{\lambda}$.
   - `exclUpperConst`, `exclL2MixTime_le`, `exclMixTime_le`, and `exists_exclMixTime_and_l2_le`:
     $t_{\mathrm{mix}}(\varepsilon), t_{\mathrm{mix}}^{L^2}(\varepsilon) \le
     \frac{\log |V| + c(\varepsilon, \rho)}{2 \lambda}$.
   - `le_exclMixTime` and `exists_le_exclMixTime`:
     $\frac{\log \langle \psi, \mathbf{1} \rangle^2 - \log(4 / (1 - \varepsilon))}{2 \lambda} \le
     t_{\mathrm{mix}}(\varepsilon)$.
4. **Stronger discrepancy comparisons and half-time bounds (`\label{co:metrics}`)**:
   - `two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv`, `exclMaxKlDiv_le_exclMaxL2Div_sq`,
     `exclMaxTvDist_le_exclMaxSepDist`, and `exclMaxSepDist_le_exclMaxLinfDiv`.
   - `sepDistVec_exclTransition_extremal_ge` and `exclMaxSepDist_ge`:
     $\mathrm{sep}(P_t(x_\star, \cdot), \pi) \ge \frac{\|z(t/2)\|^2}{1 + \|z(t/2)\|^2}$.
   - `abs_exclTransition_div_sub_one_le`, `exclMaxLinfDiv_le`, and `exclMaxSepDist_le`:
     $\max_{x, y} |P_t(x, y)/\pi(y) - 1| \le \exp(\|z(t/2)\|^2 / \rho_\star) - 1$.

## Main declarations

- `tvDistVec_exclTransition_extremal_ge`, `exclMaxTvDist_ge`, `l2DivVec_exclTransition_le_prod`,
  `l2DivVec_exclTransition_le_mul`, `l2DivVec_exclTransition_le`, `exclMaxL2Div_le`,
  `tendsto_exclMaxL2Div_atTop`, `tendsto_exclMaxTvDist_atTop`, `tendsto_exclSemigroup_atTop`.
- `exclLinearObs`, `exclGenerator_mulVec_exclLinearObs`,
  `exclGenerator_mulVec_exclLinearObs_perronVec`, `ctmcSpectralGap_exclGenerator`,
  `ctmcSpectralGap_exclGenerator_of_isConnected`.
- `exclMixTime_sub_le`, `exists_exclMixTime_sub_le`, `exclUpperConst`, `exclL2MixTime_le`,
  `exclMixTime_le`, `exists_exclMixTime_and_l2_le`, `le_exclMixTime`, `exists_le_exclMixTime`.
- `two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv`, `exclMaxKlDiv_le_exclMaxL2Div_sq`,
  `exclMaxTvDist_le_exclMaxSepDist`, `exclMaxSepDist_le_exclMaxLinfDiv`,
  `sepDistVec_exclTransition_extremal_ge`, `exclMaxSepDist_ge`,
  `abs_exclTransition_div_sub_one_le`, `exclMaxLinfDiv_le`, `exclMaxSepDist_le`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 1.1 (`line 186`): `tendsto_exclMaxL2Div_atTop`, `tendsto_exclMaxTvDist_atTop`,
    `tendsto_exclSemigroup_atTop`.
  - Sections 1.2 & 3.3 (`lines 256–265, 661–668`, Theorem 1 `\label{th:main}`):
    `tvDistVec_exclTransition_extremal_ge`, `exclMaxTvDist_ge`, `l2DivVec_exclTransition_le_prod`,
    `l2DivVec_exclTransition_le_mul`, `l2DivVec_exclTransition_le`, `exclMaxL2Div_le`.
  - Sections 1.2 & 3.3 (`lines 275–276, 669–686`, Corollary 2 `\label{co:gap}`):
    `exclLinearObs`, `exclGenerator_mulVec_exclLinearObs`,
    `exclGenerator_mulVec_exclLinearObs_perronVec`, `ctmcSpectralGap_exclGenerator`,
    `ctmcSpectralGap_exclGenerator_of_isConnected`.
  - Sections 1.2 & 3.3 (`lines 281–285, 687–705`, Corollary 3 `\label{co:width}`):
    `exclMixTime_sub_le`, `exists_exclMixTime_sub_le`.
  - Sections 1.2 & 3.3 (`lines 306–320, 713–738`, Corollaries 5–6 `\label{co:UB}`, `\label{co:LB}`):
    `exclUpperConst`, `exclL2MixTime_le`, `exclMixTime_le`, `exists_exclMixTime_and_l2_le`,
    `le_exclMixTime`, `exists_le_exclMixTime`.
  - Sections 1.2 & 3.3 (`lines 333–350, 741–756`, Corollary 8 `\label{co:metrics}`):
    `two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv`, `exclMaxKlDiv_le_exclMaxL2Div_sq`,
    `sepDistVec_exclTransition_extremal_ge`, `exclMaxSepDist_ge`,
    `abs_exclTransition_div_sub_one_le`, `exclMaxLinfDiv_le`, `exclMaxSepDist_le`.
-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 1. Main two-sided mixing estimate (`\label{th:main}`) and ergodic convergence -/

section MainTheorem

/-- **Total-variation lower bound from the extremal state `x_\star`**: for all `0 ≤ ρ ≤ 1` and
`0 ≤ t`,
`G.survivalNormSq t / (4 + G.survivalNormSq t) ≤
  tvDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ)`. -/
theorem tvDistVec_exclTransition_extremal_ge (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    G.survivalNormSq t / (4 + G.survivalNormSq t) ≤
      tvDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ) := by
  have hmean : meanNoiseVec (extremalNoiseLaw G ρ h0 h1 t) = G.survivalVec t := by
    rw [meanNoiseVec_extremalNoiseLaw, meanNoiseVec_noiseLaw_eq_survivalVec G h0 h1 _ ht]
  have hND : IsNegDep (zMarginal (extremalNoiseLaw G ρ h0 h1 t)) := by
    rw [zMarginal_extremalNoiseLaw]
    exact isNegDep_zMarginal_noiseLaw G h0 h1 (extremalState V ρ) ht
  have hlb := div_le_tvDistVec_perturbedDist h0 h1 (isProbDist_extremalNoiseLaw G h0 h1 ht)
    hND.isNegCorr (fun p hp ↦ extremalNoiseLaw_eq_zero_of_ne G h0 h1 t hp)
  rwa [← exclTransition_extremal_eq_perturbedDist G h0 h1 ht, hmean, ← G.survivalNormSq_def] at hlb

/-- **Worst-case total-variation lower bound**: for all `0 ≤ ρ ≤ 1` and `0 ≤ t`,
`G.survivalNormSq t / (4 + G.survivalNormSq t) ≤ exclMaxTvDist G ρ t`. -/
theorem exclMaxTvDist_ge (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    G.survivalNormSq t / (4 + G.survivalNormSq t) ≤ exclMaxTvDist G ρ t := by
  rw [exclMaxTvDist_eq_sup']
  exact (tvDistVec_exclTransition_extremal_ge G h0 h1 ht).trans
    (Finset.le_sup'
      (fun x : V → Bool ↦ tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
      (Finset.mem_univ (extremalState V ρ)))

/-- **Product-form $L^2(\pi)$ upper bound**: for all `0 < ρ < 1`, `0 ≤ t`, and `x : V → Bool`,
`l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
  √((∏ i : V, (1 + (1 - rhoStar ρ) / rhoStar ρ * G.survivalVec t i ^ 2)) - 1)`. -/
theorem l2DivVec_exclTransition_le_prod (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) (x : V → Bool) :
    l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
      √((∏ i : V, (1 + (1 - rhoStar ρ) / rhoStar ρ * G.survivalVec t i ^ 2)) - 1) := by
  rw [exclTransition_eq_perturbedDist G h0.le h1.le ht x]
  have hub := l2DivVec_perturbedDist_le h0 h1 (isProbDist_noiseLaw G h0.le h1.le x ht)
    (isNegDep_zMarginal_noiseLaw G h0.le h1.le x ht)
  rwa [meanNoiseVec_noiseLaw_eq_survivalVec G h0.le h1.le x ht] at hub

/-- **Sharpened exponential $L^2(\pi)$ upper bound** with `(1 - rhoStar ρ) / rhoStar ρ` prefactor
for `0 < ρ < 1`, `0 ≤ t`, and `x : V → Bool`. -/
theorem l2DivVec_exclTransition_le_mul (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) (x : V → Bool) :
    l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
      √(Real.exp ((1 - rhoStar ρ) / rhoStar ρ * G.survivalNormSq t) - 1) := by
  rw [exclTransition_eq_perturbedDist G h0.le h1.le ht x]
  have hub := l2DivVec_perturbedDist_le_sqrt_exp_mul h0 h1 (isProbDist_noiseLaw G h0.le h1.le x ht)
    (isNegDep_zMarginal_noiseLaw G h0.le h1.le x ht)
  rwa [meanNoiseVec_noiseLaw_eq_survivalVec G h0.le h1.le x ht, ← G.survivalNormSq_def] at hub

/-- **Exponential $L^2(\pi)$ upper bound**: for all `0 < ρ < 1`, `0 ≤ t`, and `x : V → Bool`,
`l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
  √(Real.exp (G.survivalNormSq t / rhoStar ρ) - 1)`. -/
theorem l2DivVec_exclTransition_le (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {t : ℝ} (ht : 0 ≤ t) (x : V → Bool) :
    l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
      √(Real.exp (G.survivalNormSq t / rhoStar ρ) - 1) := by
  rw [exclTransition_eq_perturbedDist G h0.le h1.le ht x]
  have hub := l2DivVec_perturbedDist_le_sqrt_exp_div h0 h1 (isProbDist_noiseLaw G h0.le h1.le x ht)
    (isNegDep_zMarginal_noiseLaw G h0.le h1.le x ht)
  rwa [meanNoiseVec_noiseLaw_eq_survivalVec G h0.le h1.le x ht, ← G.survivalNormSq_def] at hub

/-- **Uniform worst-case $L^2(\pi)$ upper bound**: for all `0 < ρ < 1` and `0 ≤ t`,
`exclMaxL2Div G ρ t ≤ √(Real.exp (G.survivalNormSq t / rhoStar ρ) - 1)`. -/
theorem exclMaxL2Div_le (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    exclMaxL2Div G ρ t ≤ √(Real.exp (G.survivalNormSq t / rhoStar ρ) - 1) := by
  rw [exclMaxL2Div_def]
  exact Finset.sup'_le _ _ fun x _ ↦ l2DivVec_exclTransition_le G h0 h1 ht x

/-- Pointwise worst-case total-variation comparison `exclMaxTvDist G ρ t ≤ (1/2) exclMaxL2Div G ρ t`
for `0 < ρ < 1` and `0 ≤ t`. -/
theorem exclMaxTvDist_le_half_exclMaxL2Div (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    exclMaxTvDist G ρ t ≤ (1 / 2 : ℝ) * exclMaxL2Div G ρ t := by
  rw [exclMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  refine (tvDistVec_le_half_l2DivVec (isProbDist_exclTransition G h0.le h1.le ht x)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [exclMaxL2Div_def]
  exact Finset.le_sup'
    (fun y : V → Bool ↦ l2DivVec (exclTransition G ρ t y) (bernoulliProdDist V ρ))
    (Finset.mem_univ x)

/-- Nonnegativity `0 ≤ exclMaxL2Div G ρ t`. -/
theorem exclMaxL2Div_nonneg (G : ReservoirNetwork V) (ρ t : ℝ) : 0 ≤ exclMaxL2Div G ρ t := by
  rw [exclMaxL2Div_def]
  exact (l2DivVec_nonneg _ _).trans (Finset.le_sup'
    (fun x : V → Bool ↦ l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
    (Finset.mem_univ (fun _ ↦ false)))

omit [DecidableEq V] in
/-- On a connected network with nonempty boundary, `G.survivalNormSq t → 0` as `t → ∞`. -/
theorem tendsto_survivalNormSq_atTop {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) :
    Tendsto G.survivalNormSq atTop (𝓝 0) := by
  have hlam : 0 < G.spectralParam := G.spectralParam_pos hconn hbdy
  have hexp : Tendsto (fun t : ℝ ↦ (Fintype.card V : ℝ) * Real.exp (-2 * G.spectralParam * t))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -2 * G.spectralParam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (Fintype.card V : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall G.survivalNormSq_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact G.survivalNormSq_le_card_mul_exp ht

/-- **Ergodic convergence in $L^2(\pi)$**: on a connected network with nonempty boundary and
`0 < ρ < 1`, `exclMaxL2Div G ρ t → 0` as `t → ∞`. -/
theorem tendsto_exclMaxL2Div_atTop {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (fun t : ℝ ↦ exclMaxL2Div G ρ t) atTop (𝓝 0) := by
  have hsurv := tendsto_survivalNormSq_atTop hconn hbdy
  have hub : Tendsto (fun t : ℝ ↦ √(Real.exp (G.survivalNormSq t / rhoStar ρ) - 1))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ G.survivalNormSq t / rhoStar ρ) atTop (𝓝 0) := by
      simpa only [zero_div] using hsurv.div_const (rhoStar ρ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (G.survivalNormSq t / rhoStar ρ) - 1)
        atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.tendsto 0).comp hdiv |>.sub_const 1
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall (exclMaxL2Div_nonneg G ρ)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact exclMaxL2Div_le G h0 h1 ht

/-- **Ergodic convergence in total variation**: on a connected network with nonempty boundary and
`0 < ρ < 1`, `exclMaxTvDist G ρ t → 0` as `t → ∞`. -/
theorem tendsto_exclMaxTvDist_atTop {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (fun t : ℝ ↦ exclMaxTvDist G ρ t) atTop (𝓝 0) := by
  have hl2 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * exclMaxL2Div G ρ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exclMaxL2Div_atTop hconn hbdy h0 h1).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl2
    (Eventually.of_forall fun t ↦ Matrix.ctmcMaxTvDist_nonneg _ _ t) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact exclMaxTvDist_le_half_exclMaxL2Div G h0 h1 ht

/-- **Pointwise mixing of the exclusion semigroup**: on a connected network with nonempty boundary
and `0 < ρ < 1`, `exclSemigroup G ρ t x y → bernoulliProdDist V ρ y` as `t → ∞` for all `x, y`. -/
theorem tendsto_exclSemigroup_atTop {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (x y : V → Bool) :
    Tendsto (fun t : ℝ ↦ exclSemigroup G ρ t x y) atTop (𝓝 (bernoulliProdDist V ρ y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2tv : Tendsto (fun t : ℝ ↦ 2 * exclMaxTvDist G ρ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exclMaxTvDist_atTop hconn hbdy h0 h1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2tv
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  have hpt : |exclSemigroup G ρ t x y - bernoulliProdDist V ρ y| ≤
      2 * tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) := by
    rw [tvDistVec_apply, ← exclTransition_def]
    have hle := Finset.single_le_sum
      (f := fun z : V → Bool ↦ |exclTransition G ρ t x z - bernoulliProdDist V ρ z|)
      (fun z _ ↦ abs_nonneg _) (Finset.mem_univ y)
    linarith
  have hsup : tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤ exclMaxTvDist G ρ t := by
    rw [exclMaxTvDist_eq_sup']
    exact Finset.le_sup'
      (fun z : V → Bool ↦ tvDistVec (exclTransition G ρ t z) (bernoulliProdDist V ρ))
      (Finset.mem_univ x)
  linarith

end MainTheorem

/-! ### 2. Exact spectral gap (`\label{co:gap}`) -/

section SpectralGap

/-- Centered linear observable `f_v(x) = ∑ i, v_i (x_i - ρ)` associated to a vertex vector
`v : V → ℝ`. -/
def exclLinearObs (v : V → ℝ) (ρ : ℝ) (x : V → Bool) : ℝ :=
  ∑ i : V, v i * (coordReal i x - ρ)

omit [DecidableEq V] in
/-- Definitional expansion of `exclLinearObs`. -/
theorem exclLinearObs_def (v : V → ℝ) (ρ : ℝ) :
    exclLinearObs v ρ = fun x ↦ ∑ i : V, v i * (coordReal i x - ρ) := rfl

omit [DecidableEq V] in
/-- Evaluation formula for `exclLinearObs`. -/
@[simp, grind =]
theorem exclLinearObs_apply (v : V → ℝ) (ρ : ℝ) (x : V → Bool) :
    exclLinearObs v ρ x = ∑ i : V, v i * (coordReal i x - ρ) := rfl

/-- Mean-zero property `ctmcExpect (bernoulliProdDist V ρ) (exclLinearObs v ρ) = 0` for `0 ≤ ρ ≤ 1`.
-/
theorem ctmcExpect_bernoulliProdDist_exclLinearObs (v : V → ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ctmcExpect (bernoulliProdDist V ρ) (exclLinearObs v ρ) = 0 := by
  have hπ := isProbDist_bernoulliProdDist (V := V) h0 h1
  rw [ctmcExpect_def]
  simp_rw [exclLinearObs_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpt (x : V → Bool) :
      bernoulliProdDist V ρ x * (v i * (coordReal i x - ρ)) =
        v i * (bernoulliProdDist V ρ x * coordReal i x) -
          (v i * ρ) * bernoulliProdDist V ρ x := by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ctmcExpect_def,
    ctmcExpect_bernoulliProdDist_coordReal, hπ.sum_eq_one]
  ring

/-- Exact variance `ctmcVar (bernoulliProdDist V ρ) (exclLinearObs v ρ) = ρ * (1 - ρ) * (v ⬝ᵥ v)`
for `0 ≤ ρ ≤ 1`. -/
theorem ctmcVar_bernoulliProdDist_exclLinearObs (v : V → ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ctmcVar (bernoulliProdDist V ρ) (exclLinearObs v ρ) = ρ * (1 - ρ) * (v ⬝ᵥ v) := by
  rw [ctmcVar_def, ctmcExpect_bernoulliProdDist_exclLinearObs v h0 h1]
  simp_rw [sub_zero, exclLinearObs_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : V, ∑ x : V → Bool, ∑ j : V,
          bernoulliProdDist V ρ x * (v i * (coordReal i x - ρ) * (v j * (coordReal j x - ρ)))) =
        ∑ i : V, ∑ j : V, v i * v j *
          ∑ x : V → Bool, bernoulliProdDist V ρ x * ((coordReal i x - ρ) * (coordReal j x - ρ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hswap, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag :
      v i * v i * (∑ x : V → Bool,
        bernoulliProdDist V ρ x * ((coordReal i x - ρ) * (coordReal i x - ρ))) =
        ρ * (1 - ρ) * (v i * v i) := by
    have hv := ctmcVar_bernoulliProdDist_coordReal (V := V) ρ i
    rw [ctmcVar_def, ctmcExpect_bernoulliProdDist_coordReal] at hv
    simp_rw [sq] at hv
    rw [hv]; ring
  have hoff :
      ∑ j ∈ Finset.univ.erase i, v i * v j *
        (∑ x : V → Bool, bernoulliProdDist V ρ x * ((coordReal i x - ρ) * (coordReal j x - ρ))) =
        0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hcov := coordCov_bernoulliProdDist_eq_zero (V := V) ρ hne
    rw [coordCov_def, ctmcExpect_bernoulliProdDist_coordReal,
      ctmcExpect_bernoulliProdDist_coordReal, ctmcExpect_def] at hcov
    have hπ := isProbDist_bernoulliProdDist (V := V) h0 h1
    have hpt (x : V → Bool) :
        bernoulliProdDist V ρ x * ((coordReal i x - ρ) * (coordReal j x - ρ)) =
          bernoulliProdDist V ρ x * (coordReal i x * coordReal j x) -
            ρ * (bernoulliProdDist V ρ x * coordReal i x) -
            ρ * (bernoulliProdDist V ρ x * coordReal j x) +
            ρ ^ 2 * bernoulliProdDist V ρ x := by ring
    have hsum0 :
        ∑ x : V → Bool, bernoulliProdDist V ρ x * ((coordReal i x - ρ) * (coordReal j x - ρ)) =
          0 := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← ctmcExpect_def, ctmcExpect_bernoulliProdDist_coordReal, hπ.sum_eq_one]
      rw [ctmcExpect_def]
      linarith
    rw [hsum0, mul_zero]
  rw [hdiag, hoff, add_zero]

/-- Action of `exclGenerator G ρ` on any linear observable `exclLinearObs v ρ`:
`exclGenerator G ρ *ᵥ exclLinearObs v ρ = exclLinearObs (G.laplaceMatrix *ᵥ v) ρ`. -/
theorem exclGenerator_mulVec_exclLinearObs (G : ReservoirNetwork V) (v : V → ℝ) (ρ : ℝ) :
    exclGenerator G ρ *ᵥ exclLinearObs v ρ = exclLinearObs (G.laplaceMatrix *ᵥ v) ρ := by
  ext x
  have hlin : exclLinearObs v ρ =
      (∑ i : V, v i • coordReal i) - fun _ ↦ ∑ i : V, v i * ρ := by
    ext y
    simp only [exclLinearObs_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, mul_sub]
  have hconst_zero (c : ℝ) : (exclGenerator G ρ *ᵥ fun _ : V → Bool ↦ c) x = 0 := by
    rw [exclGenerator_mulVec_apply, exclOp_def]
    have h2 : ∀ a : V, G.κ a * (ρ * c + (1 - ρ) * c - c) = 0 := fun _ ↦ by ring
    simp [h2]
  rw [hlin, Matrix.mulVec_sub, Pi.sub_apply, hconst_zero, sub_zero]
  have hsum_mv :
      (exclGenerator G ρ *ᵥ ∑ i : V, v i • coordReal i) x =
        ∑ i : V, v i * (exclGenerator G ρ *ᵥ coordReal i) x := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsum_mv]
  simp_rw [exclGenerator_mulVec_coordReal G ρ _ x]
  change v ⬝ᵥ (G.laplaceMatrix *ᵥ fun k ↦ coordReal k x - ρ) =
    (G.laplaceMatrix *ᵥ v) ⬝ᵥ fun k ↦ coordReal k x - ρ
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_laplaceMatrix.eq]

/-- Eigenfunction identity for the Perron linear observable on a connected network:
`exclGenerator G ρ *ᵥ exclLinearObs G.perronVec ρ =
  (-G.spectralParam) • exclLinearObs G.perronVec ρ`. -/
theorem exclGenerator_mulVec_exclLinearObs_perronVec {G : ReservoirNetwork V}
    (hconn : G.IsConnected) (ρ : ℝ) :
    exclGenerator G ρ *ᵥ exclLinearObs G.perronVec ρ =
      (-G.spectralParam) • exclLinearObs G.perronVec ρ := by
  rw [exclGenerator_mulVec_exclLinearObs, G.laplaceMatrix_mulVec_perronVec hconn]
  ext x
  simp only [exclLinearObs_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype V] [DecidableEq V] in
private lemma nontrivial_bool_fun_of_nonempty [Nonempty V] : Nontrivial (V → Bool) :=
  ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h (Classical.arbitrary V))⟩⟩

/-- **Exact spectral gap of the exclusion process with reservoirs**: for any reservoir network `G`
on a nonempty finite vertex set `V` and any `0 < ρ < 1`,
`(exclGenerator G ρ).ctmcSpectralGap (bernoulliProdDist V ρ) = G.spectralParam`. -/
theorem ctmcSpectralGap_exclGenerator [Nonempty V] (G : ReservoirNetwork V) {ρ : ℝ}
    (h0 : 0 < ρ) (h1 : ρ < 1) :
    (exclGenerator G ρ).ctmcSpectralGap (bernoulliProdDist V ρ) = G.spectralParam := by
  have : Nontrivial (V → Bool) := nontrivial_bool_fun_of_nonempty
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  apply le_antisymm
  · obtain ⟨u, hu_norm, hu_eig⟩ := G.isSymm_neg_laplaceMatrix.exists_unit_eigenvector_minEigenvalue
    rw [← G.spectralParam_def] at hu_eig
    have hu_lap : G.laplaceMatrix *ᵥ u = (-G.spectralParam) • u := by
      rwa [Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hu_eig
    let g := exclLinearObs u ρ
    have hg_eig : exclGenerator G ρ *ᵥ g = (-G.spectralParam) • g := by
      dsimp only [g]
      rw [exclGenerator_mulVec_exclLinearObs, hu_lap]
      ext x
      simp only [exclLinearObs_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hg_mean : ctmcExpect (bernoulliProdDist V ρ) g = 0 :=
      ctmcExpect_bernoulliProdDist_exclLinearObs u h0.le h1.le
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hv := ctmcVar_bernoulliProdDist_exclLinearObs u h0.le h1.le
      change ctmcVar (bernoulliProdDist V ρ) g = ρ * (1 - ρ) * (u ⬝ᵥ u) at hv
      rw [hg0, ctmcVar_zero, hu_norm, mul_one] at hv
      have hpos : 0 < ρ * (1 - ρ) := mul_pos h0 (sub_pos.mpr h1)
      linarith
    exact (Matrix.ctmcSpectralGap_le_of_mulVec_eq_neg_smul hrev hπ_pos hg_eig hg_mean hg_ne).1
  · rcases G.spectralParam_nonneg.eq_or_lt with hlam0 | hlam_pos
    · rw [← hlam0]; exact Matrix.ctmcSpectralGap_nonneg hrev
    · have hrs_pos : 0 < rhoStar ρ := rhoStar_pos h0 h1
      set T₀ : ℝ := max 0 (Real.log ((Fintype.card V : ℝ) / rhoStar ρ) / (2 * G.spectralParam))
      refine Matrix.le_ctmcSpectralGap_of_l2DivVec_le_mul_exp hrev hπ_pos
        (C := √(4 * (Fintype.card V : ℝ) / rhoStar ρ)) (t₀ := T₀) ?_
      intro t ht x
      have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hratio_pos : 0 < (Fintype.card V : ℝ) / rhoStar ρ := div_pos hcard_pos hrs_pos
      have hlog_le : Real.log ((Fintype.card V : ℝ) / rhoStar ρ) ≤ 2 * G.spectralParam * t := by
        have ht_ge : Real.log ((Fintype.card V : ℝ) / rhoStar ρ) / (2 * G.spectralParam) ≤ t :=
          (le_max_right 0 _).trans ht
        have h2lam : 0 < 2 * G.spectralParam := by positivity
        rwa [div_le_iff₀ h2lam, mul_comm] at ht_ge
      set u : ℝ := G.survivalNormSq t / rhoStar ρ
      have hu0 : 0 ≤ u := div_nonneg (G.survivalNormSq_nonneg t) hrs_pos.le
      have hu_le_exp : u ≤ ((Fintype.card V : ℝ) / rhoStar ρ) *
          Real.exp (-2 * G.spectralParam * t) := by
        dsimp only [u]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (G.survivalNormSq_le_card_mul_exp ht0) hrs_pos.le
      have hu_le_one : u ≤ 1 := by
        refine hu_le_exp.trans ?_
        rw [← Real.exp_log hratio_pos, ← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hexp_sub_le : Real.exp u - 1 ≤ 4 * u := by
        rcases hu0.eq_or_lt with hu_eq | hu_pos
        · rw [← hu_eq]; simp
        · have h1_sub : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          by_cases hu_half : u ≤ 1 / 2
          · have hpos_den : 0 < 1 - u := by linarith
            have hexp_le : Real.exp u ≤ 1 / (1 - u) := by
              rw [le_div_iff₀ hpos_den]
              calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
                    mul_le_mul_of_nonneg_left h1_sub (Real.exp_nonneg u)
                _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hfrac : 1 / (1 - u) - 1 ≤ 2 * u := by
              rw [div_sub_one hpos_den.ne', div_le_iff₀ hpos_den]
              nlinarith
            linarith
          · push Not at hu_half
            have hexp1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu_le_one
            have he_lt_3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            linarith
      calc l2DivVec (NormedSpace.exp (t • exclGenerator G ρ) x) (bernoulliProdDist V ρ)
          ≤ √(Real.exp u - 1) := l2DivVec_exclTransition_le G h0 h1 ht0 x
        _ ≤ √(4 * u) := Real.sqrt_le_sqrt hexp_sub_le
        _ ≤ √(4 * (((Fintype.card V : ℝ) / rhoStar ρ) * Real.exp (-2 * G.spectralParam * t))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu_le_exp (by norm_num))
        _ = √(4 * (Fintype.card V : ℝ) / rhoStar ρ) * Real.exp (-G.spectralParam * t) := by
            rw [show 4 * (((Fintype.card V : ℝ) / rhoStar ρ) *
                Real.exp (-2 * G.spectralParam * t)) =
                (4 * (Fintype.card V : ℝ) / rhoStar ρ) *
                  (Real.exp (-G.spectralParam * t)) ^ 2 by
                rw [← Real.exp_nat_mul]; ring_nf,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_nonneg _)]

/-- Connected-network corollary for the spectral gap of the exclusion process with reservoirs. -/
theorem ctmcSpectralGap_exclGenerator_of_isConnected {G : ReservoirNetwork V}
    (hconn : G.IsConnected) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (exclGenerator G ρ).ctmcSpectralGap (bernoulliProdDist V ρ) = G.spectralParam := by
  have : Nonempty V := hconn.nonempty
  exact ctmcSpectralGap_exclGenerator G h0 h1

end SpectralGap

/-! ### 3. Mixing window and general mixing-time bounds (`\label{co:width}`, `\label{co:UB}`,
`\label{co:LB}`) -/

section MixingBounds

private lemma exists_exclMaxTvDist_le {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ exclMaxTvDist G ρ t ≤ ε := by
  have hlim := tendsto_exclMaxTvDist_atTop hconn hbdy h0 h1
  obtain ⟨t, ht0, htε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (Iic_mem_nhds hε))).exists
  exact ⟨t, ht0, htε⟩

private lemma exists_exclMaxL2Div_le {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ exclMaxL2Div G ρ t ≤ ε := by
  have hlim := tendsto_exclMaxL2Div_atTop hconn hbdy h0 h1
  obtain ⟨t, ht0, htε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (Iic_mem_nhds hε))).exists
  exact ⟨t, ht0, htε⟩

/-- **Universal mixing-window upper bound**: on any connected network with nonempty boundary,
`0 < ρ < 1`, and `0 < ε < 1`,
`exclMixTime G ρ ε - exclMixTime G ρ (1 - ε) ≤ (3 / (ε * rhoStar ρ)) / G.spectralParam`. -/
theorem exclMixTime_sub_le {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    exclMixTime G ρ ε - exclMixTime G ρ (1 - ε) ≤
      (3 / (ε * rhoStar ρ)) / G.spectralParam := by
  have : Nonempty V := hconn.nonempty
  have hlam : 0 < G.spectralParam := G.spectralParam_pos hconn hbdy
  have hrs : 0 < rhoStar ρ := rhoStar_pos h0 h1
  rw [exclMixTime_eq_contProfileMixingTime, exclMixTime_eq_contProfileMixingTime]
  by_cases hhalf : 1 / 2 ≤ ε
  · have hanti : contProfileMixingTime (exclMaxTvDist G ρ) ε ≤
        contProfileMixingTime (exclMaxTvDist G ρ) (1 - ε) :=
      contProfileMixingTime_antitone_eps (by linarith)
        (exists_exclMaxTvDist_le hconn hbdy h0 h1 (by linarith))
    have hrhs : 0 ≤ (3 / (ε * rhoStar ρ)) / G.spectralParam := by positivity
    linarith
  · push Not at hhalf
    set t := contProfileMixingTime (exclMaxTvDist G ρ) (1 - ε)
    have ht0 : 0 ≤ t := contProfileMixingTime_nonneg _ _
    have hd_cont : ContinuousOn (exclMaxTvDist G ρ) (Set.Ici 0) :=
      (Matrix.continuous_ctmcMaxTvDist (exclGenerator G ρ) (bernoulliProdDist V ρ)).continuousOn
    have htv_t : exclMaxTvDist G ρ t ≤ 1 - ε :=
      apply_contProfileMixingTime_le hd_cont
        (exists_exclMaxTvDist_le hconn hbdy h0 h1 (by linarith))
    have hlb_t : G.survivalNormSq t / (4 + G.survivalNormSq t) ≤ 1 - ε :=
      (exclMaxTvDist_ge G h0.le h1.le ht0).trans htv_t
    have hsurv_le : G.survivalNormSq t ≤ 4 / ε := by
      have hden : 0 < 4 + G.survivalNormSq t := by linarith [G.survivalNormSq_nonneg t]
      rw [div_le_iff₀ hden] at hlb_t
      rw [le_div_iff₀ hε0]
      nlinarith
    have hl2_t : ∀ x : V → Bool,
        l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤
          Real.exp (2 / (ε * rhoStar ρ)) := by
      intro x
      refine (l2DivVec_exclTransition_le G h0 h1 ht0 x).trans ?_
      have hexp_arg : G.survivalNormSq t / rhoStar ρ ≤ 4 / (ε * rhoStar ρ) := by
        calc G.survivalNormSq t / rhoStar ρ ≤ (4 / ε) / rhoStar ρ :=
              div_le_div_of_nonneg_right hsurv_le hrs.le
          _ = 4 / (ε * rhoStar ρ) := div_div 4 ε (rhoStar ρ)
      have hsq : Real.exp (G.survivalNormSq t / rhoStar ρ) - 1 ≤
          (Real.exp (2 / (ε * rhoStar ρ))) ^ 2 := by
        have h1 : Real.exp (G.survivalNormSq t / rhoStar ρ) - 1 ≤
            Real.exp (4 / (ε * rhoStar ρ)) :=
          (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr hexp_arg)
        refine h1.trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
    set s : ℝ := (3 / (ε * rhoStar ρ)) / G.spectralParam
    have hs0 : 0 ≤ s := by positivity
    have hgap := ctmcSpectralGap_exclGenerator G h0 h1
    have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
    have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
    have hls : G.spectralParam * s = 3 / (ε * rhoStar ρ) := mul_div_cancel₀ _ hlam.ne'
    have htv_ts : exclMaxTvDist G ρ (t + s) ≤ ε := by
      rw [exclMaxTvDist_eq_sup']
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      have hprob := isProbDist_exclTransition G h0.le h1.le (add_nonneg ht0 hs0) x
      have hcs := tvDistVec_le_half_l2DivVec hprob (isProbDist_bernoulliProdDist h0.le h1.le)
        hπ_pos
      have hl2_ts : l2DivVec (exclTransition G ρ (t + s) x) (bernoulliProdDist V ρ) ≤
          Real.exp (-1 / (ε * rhoStar ρ)) := by
        have hcontr := Matrix.l2DivVec_exp_add_smul_le hrev hπ_pos t hs0 x
        rw [hgap] at hcontr
        calc l2DivVec (exclTransition G ρ (t + s) x) (bernoulliProdDist V ρ)
            ≤ Real.exp (-G.spectralParam * s) *
                l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) := hcontr
          _ ≤ Real.exp (-G.spectralParam * s) * Real.exp (2 / (ε * rhoStar ρ)) :=
              mul_le_mul_of_nonneg_left (hl2_t x) (Real.exp_nonneg _)
          _ = Real.exp (-1 / (ε * rhoStar ρ)) := by
              rw [← Real.exp_add]; congr 1; linear_combination -hls
      have hexp_le_ε : Real.exp (-1 / (ε * rhoStar ρ)) ≤ ε := by
        have hprod_pos : 0 < ε * rhoStar ρ := mul_pos hε0 hrs
        have h1_lt : 1 / (ε * rhoStar ρ) + 1 ≤ Real.exp (1 / (ε * rhoStar ρ)) :=
          Real.add_one_le_exp _
        have hrho_le : rhoStar ρ ≤ 1 := (rhoStar_le_half ρ).trans (by norm_num)
        have hinv_ge : 1 / ε ≤ Real.exp (1 / (ε * rhoStar ρ)) := by
          have hle1 : 1 / ε ≤ 1 / (ε * rhoStar ρ) :=
            one_div_le_one_div_of_le hprod_pos (by nlinarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinv_ge (Real.exp_nonneg (-1 / (ε * rhoStar ρ)))
        rw [← Real.exp_add, show -1 / (ε * rhoStar ρ) + 1 / (ε * rhoStar ρ) = 0 by ring,
          Real.exp_zero] at hmul
        have hmul2 := mul_le_mul_of_nonneg_right hmul hε0.le
        rwa [mul_assoc, one_div_mul_cancel hε0.ne', mul_one, one_mul] at hmul2
      linarith [l2DivVec_nonneg (exclTransition G ρ (t + s) x) (bernoulliProdDist V ρ)]
    have hle_ts : contProfileMixingTime (exclMaxTvDist G ρ) ε ≤ t + s :=
      contProfileMixingTime_le_of_le (add_nonneg ht0 hs0) htv_ts
    linarith

/-- Existential form of the universal mixing-window bound with constant `c = c(ε, ρ) > 0`
independent of `V` and `G`. -/
theorem exists_exclMixTime_sub_le {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V),
      G.IsConnected → G.HasNonemptyBoundary →
        exclMixTime G ρ ε - exclMixTime G ρ (1 - ε) ≤ c / G.spectralParam :=
  ⟨3 / (ε * rhoStar ρ), div_pos (by norm_num) (mul_pos hε0 (rhoStar_pos h0 h1)),
    fun _ hconn hbdy ↦ exclMixTime_sub_le hconn hbdy h0 h1 hε0 hε1⟩

/-- Explicit nonnegative additive constant `c(ε, ρ)` in the general mixing-time upper bound:
`max 0 (-Real.log (rhoStar ρ * Real.log (1 + ε ^ 2)))`. -/
def exclUpperConst (ε ρ : ℝ) : ℝ :=
  max 0 (-Real.log (rhoStar ρ * Real.log (1 + ε ^ 2)))

/-- Definitional expansion of `exclUpperConst`. -/
theorem exclUpperConst_def (ε ρ : ℝ) :
    exclUpperConst ε ρ = max 0 (-Real.log (rhoStar ρ * Real.log (1 + ε ^ 2))) := rfl

/-- Nonnegativity `0 ≤ exclUpperConst ε ρ`. -/
theorem exclUpperConst_nonneg (ε ρ : ℝ) : 0 ≤ exclUpperConst ε ρ := le_max_left 0 _

/-- **General $L^2(\pi)$ mixing-time upper bound**: on any connected network with nonempty boundary,
`0 < ρ < 1`, and `0 < ε`,
`exclL2MixTime G ρ ε ≤ (Real.log (Fintype.card V) + exclUpperConst ε ρ) / (2 * G.spectralParam)`. -/
theorem exclL2MixTime_le {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    exclL2MixTime G ρ ε ≤
      (Real.log (Fintype.card V : ℝ) + exclUpperConst ε ρ) / (2 * G.spectralParam) := by
  have : Nonempty V := hconn.nonempty
  have hlam : 0 < G.spectralParam := G.spectralParam_pos hconn hbdy
  have hrs : 0 < rhoStar ρ := rhoStar_pos h0 h1
  have hcard_ge_1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := zero_lt_one.trans_le hcard_ge_1
  set c := exclUpperConst ε ρ
  have hc0 : 0 ≤ c := exclUpperConst_nonneg ε ρ
  set t := (Real.log (Fintype.card V : ℝ) + c) / (2 * G.spectralParam)
  have ht0 : 0 ≤ t := div_nonneg (add_nonneg (Real.log_nonneg hcard_ge_1) hc0) (by positivity)
  have h2lamt : -2 * G.spectralParam * t = -(Real.log (Fintype.card V : ℝ) + c) := by
    dsimp only [t]
    field_simp [hlam.ne']
  have hsurv_le : G.survivalNormSq t ≤ Real.exp (-c) := by
    refine (G.survivalNormSq_le_card_mul_exp ht0).trans_eq ?_
    rw [h2lamt, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hcard_pos,
      mul_inv_cancel_left₀ hcard_pos.ne']
  have hlog1_pos : 0 < Real.log (1 + ε ^ 2) := Real.log_pos (by nlinarith)
  have hexp_neg_c : Real.exp (-c) ≤ rhoStar ρ * Real.log (1 + ε ^ 2) := by
    have hge : -Real.log (rhoStar ρ * Real.log (1 + ε ^ 2)) ≤ c := le_max_right 0 _
    have hle : -c ≤ Real.log (rhoStar ρ * Real.log (1 + ε ^ 2)) := by linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (mul_pos hrs hlog1_pos))
  have hl2_le : exclMaxL2Div G ρ t ≤ ε := by
    refine (exclMaxL2Div_le G h0 h1 ht0).trans ?_
    have hdiv : G.survivalNormSq t / rhoStar ρ ≤ Real.log (1 + ε ^ 2) := by
      rw [div_le_iff₀ hrs, mul_comm]
      exact hsurv_le.trans hexp_neg_c
    have hexp_le : Real.exp (G.survivalNormSq t / rhoStar ρ) - 1 ≤ ε ^ 2 := by
      have h1 := (Real.exp_le_exp.mpr hdiv).trans_eq (Real.exp_log (by positivity))
      linarith
    exact (Real.sqrt_le_sqrt hexp_le).trans_eq (Real.sqrt_sq hε.le)
  rw [exclL2MixTime_def]
  exact contProfileMixingTime_le_of_le ht0 hl2_le

/-- **General total-variation mixing-time upper bound**: on any connected network with nonempty
boundary, `0 < ρ < 1`, and `0 < ε`,
`exclMixTime G ρ ε ≤ (Real.log (Fintype.card V) + exclUpperConst ε ρ) / (2 * G.spectralParam)`. -/
theorem exclMixTime_le {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    exclMixTime G ρ ε ≤
      (Real.log (Fintype.card V : ℝ) + exclUpperConst ε ρ) / (2 * G.spectralParam) := by
  have hle_l2 : exclMixTime G ρ ε ≤ exclL2MixTime G ρ ε := by
    rw [exclMixTime_eq_contProfileMixingTime, exclL2MixTime_def]
    refine csInf_le_csInf ⟨0, fun _ ht ↦ ht.1⟩ (exists_exclMaxL2Div_le hconn hbdy h0 h1 hε) ?_
    rintro t ⟨ht0, ht_l2⟩
    refine ⟨ht0, ?_⟩
    have hhalf := exclMaxTvDist_le_half_exclMaxL2Div G h0 h1 ht0
    have hl2_nn := exclMaxL2Div_nonneg G ρ t
    linarith
  exact hle_l2.trans (exclL2MixTime_le hconn hbdy h0 h1 hε)

/-- Existential form of the general total-variation and $L^2(\pi)$ mixing-time upper bounds with
constant `c = c(ε, ρ) ≥ 0` independent of `V` and `G`. -/
theorem exists_exclMixTime_and_l2_le {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V),
      G.IsConnected → G.HasNonemptyBoundary →
        exclMixTime G ρ ε ≤ (Real.log (Fintype.card V : ℝ) + c) / (2 * G.spectralParam) ∧
          exclL2MixTime G ρ ε ≤ (Real.log (Fintype.card V : ℝ) + c) / (2 * G.spectralParam) :=
  ⟨exclUpperConst ε ρ, exclUpperConst_nonneg ε ρ, fun _ hconn hbdy ↦
    ⟨exclMixTime_le hconn hbdy h0 h1 hε, exclL2MixTime_le hconn hbdy h0 h1 hε⟩⟩

private lemma exists_exclMaxTvDist_le_of_mem_Icc {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 ≤ s ∧ exclMaxTvDist G ρ s ≤ ε := by
  have : Nonempty V := hconn.nonempty
  have hlam : 0 < G.spectralParam := G.spectralParam_pos hconn hbdy
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set s := max 0 (Real.log ((Fintype.card V : ℝ) ^ 2 / ε ^ 2) / (2 * G.spectralParam))
  have hs0 : 0 ≤ s := le_max_left 0 _
  refine ⟨s, hs0, ?_⟩
  rw [exclMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  rw [exclTransition_eq_perturbedDist G h0 h1 hs0 x]
  have htv1 := tvDistVec_perturbedDist_le_sum_meanNoiseVec h0 h1 (isProbDist_noiseLaw G h0 h1 x hs0)
  rw [meanNoiseVec_noiseLaw_eq_survivalVec G h0 h1 x hs0] at htv1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ)) (G.survivalVec s)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hnorm_le : ∑ i : V, G.survivalVec s i ^ 2 ≤
      (Fintype.card V : ℝ) * Real.exp (-2 * G.spectralParam * s) := by
    simpa [G.survivalNormSq_def, dotProduct, sq] using G.survivalNormSq_le_card_mul_exp hs0
  have hsum_sq : (∑ i : V, G.survivalVec s i) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * G.spectralParam * s) := by
    nlinarith [hcard_pos]
  have h2lams : Real.log ((Fintype.card V : ℝ) ^ 2 / ε ^ 2) ≤ 2 * G.spectralParam * s := by
    have hs_ge : Real.log ((Fintype.card V : ℝ) ^ 2 / ε ^ 2) / (2 * G.spectralParam) ≤ s :=
      le_max_right 0 _
    rwa [div_le_iff₀ (by positivity : 0 < 2 * G.spectralParam), mul_comm] at hs_ge
  have hexp_le : (Fintype.card V : ℝ) ^ 2 * Real.exp (-2 * G.spectralParam * s) ≤ ε ^ 2 := by
    have hpos_q : 0 < (Fintype.card V : ℝ) ^ 2 / ε ^ 2 := by positivity
    have h1 : Real.exp (-2 * G.spectralParam * s) ≤
        Real.exp (-Real.log ((Fintype.card V : ℝ) ^ 2 / ε ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hpos_q, inv_div] at h1
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq
      (mul_div_cancel₀ _ (pow_ne_zero 2 hcard_pos.ne'))
  have hsum_nn : 0 ≤ ∑ i : V, G.survivalVec s i :=
    Finset.sum_nonneg fun i _ ↦ G.survivalVec_nonneg hs0 i
  have hsum_le : ∑ i : V, G.survivalVec s i ≤ ε :=
    le_of_sq_le_sq (hsum_sq.trans hexp_le) hε.le
  exact htv1.trans hsum_le

/-- **General Perron mixing-time lower bound**: on any connected network with nonempty boundary,
`0 ≤ ρ ≤ 1`, and `0 < ε < 1`,
`(Real.log ((G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2) - Real.log (4 / (1 - ε))) / (2 * G.spectralParam) ≤
  exclMixTime G ρ ε`. -/
theorem le_exclMixTime {G : ReservoirNetwork V} (hconn : G.IsConnected)
    (hbdy : G.HasNonemptyBoundary) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Real.log ((G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2) - Real.log (4 / (1 - ε))) /
        (2 * G.spectralParam) ≤
      exclMixTime G ρ ε := by
  have hlam : 0 < G.spectralParam := G.spectralParam_pos hconn hbdy
  have hpsi_sq_pos : 0 < (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 :=
    zero_lt_one.trans_le (G.one_le_sq_perronVec_dotProduct_one hconn)
  rw [exclMixTime_eq_contProfileMixingTime]
  set t := contProfileMixingTime (exclMaxTvDist G ρ) ε
  have ht0 : 0 ≤ t := contProfileMixingTime_nonneg _ _
  have hd_cont : ContinuousOn (exclMaxTvDist G ρ) (Set.Ici 0) :=
    (Matrix.continuous_ctmcMaxTvDist (exclGenerator G ρ) (bernoulliProdDist V ρ)).continuousOn
  have htv_t : exclMaxTvDist G ρ t ≤ ε :=
    apply_contProfileMixingTime_le hd_cont
      (exists_exclMaxTvDist_le_of_mem_Icc hconn hbdy h0 h1 hε0)
  have hlb_t : G.survivalNormSq t / (4 + G.survivalNormSq t) ≤ ε :=
    (exclMaxTvDist_ge G h0 h1 ht0).trans htv_t
  have hsurv_le : G.survivalNormSq t ≤ 4 / (1 - ε) := by
    have hden : 0 < 4 + G.survivalNormSq t := by linarith [G.survivalNormSq_nonneg t]
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    rw [div_le_iff₀ hden] at hlb_t
    rw [le_div_iff₀ h1ε]
    nlinarith
  have hperron_le :
      (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 * Real.exp (-2 * G.spectralParam * t) ≤ 4 / (1 - ε) :=
    (G.perron_mul_exp_le_survivalNormSq hconn t).trans hsurv_le
  have hexp_ge :
      (G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2 / (4 / (1 - ε)) ≤ Real.exp (2 * G.spectralParam * t) := by
    have h4_pos : 0 < 4 / (1 - ε) := div_pos (by norm_num) (sub_pos.mpr hε1)
    rw [div_le_iff₀ h4_pos]
    have hmul := mul_le_mul_of_nonneg_right hperron_le (Real.exp_nonneg (2 * G.spectralParam * t))
    rw [mul_assoc, ← Real.exp_add,
      show -2 * G.spectralParam * t + 2 * G.spectralParam * t = 0 by ring,
      Real.exp_zero, mul_one, mul_comm] at hmul
    exact hmul
  have h4_pos : 0 < 4 / (1 - ε) := div_pos (by norm_num) (sub_pos.mpr hε1)
  have hlog_le := Real.log_le_log (div_pos hpsi_sq_pos h4_pos) hexp_ge
  rw [Real.log_div hpsi_sq_pos.ne' h4_pos.ne', Real.log_exp] at hlog_le
  rw [div_le_iff₀ (by positivity : 0 < 2 * G.spectralParam), mul_comm]
  exact hlog_le

/-- Existential form of the general Perron mixing-time lower bound with constant `c = c(ε)`
independent of `V`, `G`, and `ρ`. -/
theorem exists_le_exclMixTime {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V) {ρ : ℝ},
      G.IsConnected → G.HasNonemptyBoundary → 0 ≤ ρ → ρ ≤ 1 →
        (Real.log ((G.perronVec ⬝ᵥ (1 : V → ℝ)) ^ 2) - c) / (2 * G.spectralParam) ≤
          exclMixTime G ρ ε :=
  ⟨Real.log (4 / (1 - ε)), fun _ _ hconn hbdy h0 h1 ↦ le_exclMixTime hconn hbdy h0 h1 hε0 hε1⟩

end MixingBounds

/-! ### 4. Stronger discrepancy comparisons and half-time bounds (`\label{co:metrics}`) -/

section StrongerMetrics

/-- Worst-case Pinsker inequality `2 * exclMaxTvDist G ρ t ^ 2 ≤ exclMaxKlDiv G ρ t` for
`0 < ρ < 1` and `0 ≤ t`. -/
theorem two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    2 * exclMaxTvDist G ρ t ^ 2 ≤ exclMaxKlDiv G ρ t := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
  rw [exclMaxTvDist_eq_sup', hx₀, exclMaxKlDiv_def]
  exact (two_mul_tvDistVec_sq_le_klDivVec (isProbDist_exclTransition G h0.le h1.le ht x₀)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)).trans
    (Finset.le_sup' (fun x : V → Bool ↦ klDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
      (Finset.mem_univ x₀))

/-- Worst-case relative-entropy vs. squared $L^2(\pi)$ bound
`exclMaxKlDiv G ρ t ≤ exclMaxL2Div G ρ t ^ 2` for `0 < ρ < 1` and `0 ≤ t`. -/
theorem exclMaxKlDiv_le_exclMaxL2Div_sq (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    exclMaxKlDiv G ρ t ≤ exclMaxL2Div G ρ t ^ 2 := by
  rw [exclMaxKlDiv_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  refine (klDivVec_le_l2DivVec_sq (isProbDist_exclTransition G h0.le h1.le ht x)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)).trans ?_
  have hle : l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ) ≤ exclMaxL2Div G ρ t := by
    rw [exclMaxL2Div_def]
    exact Finset.le_sup'
      (fun y : V → Bool ↦ l2DivVec (exclTransition G ρ t y) (bernoulliProdDist V ρ))
      (Finset.mem_univ x)
  exact pow_le_pow_left₀ (l2DivVec_nonneg _ _) hle 2

/-- Worst-case total-variation vs. separation-distance bound
`exclMaxTvDist G ρ t ≤ exclMaxSepDist G ρ t` for `0 < ρ < 1` and `0 ≤ t`. -/
theorem exclMaxTvDist_le_exclMaxSepDist (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    exclMaxTvDist G ρ t ≤ exclMaxSepDist G ρ t := by
  rw [exclMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  refine (tvDistVec_le_sepDistVec (isProbDist_exclTransition G h0.le h1.le ht x)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)).trans ?_
  rw [exclMaxSepDist_def]
  exact Finset.le_sup'
    (fun y : V → Bool ↦ sepDistVec (exclTransition G ρ t y) (bernoulliProdDist V ρ))
    (Finset.mem_univ x)

/-- Worst-case separation-distance vs. supremum-norm bound
`exclMaxSepDist G ρ t ≤ exclMaxLinfDiv G ρ t`. -/
theorem exclMaxSepDist_le_exclMaxLinfDiv (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxSepDist G ρ t ≤ exclMaxLinfDiv G ρ t := by
  rw [exclMaxSepDist_def]
  refine Finset.sup'_le _ _ fun x _ ↦ (sepDistVec_le_linfDivVec _ _).trans ?_
  rw [exclMaxLinfDiv_def]
  exact Finset.le_sup'
    (fun y : V → Bool ↦ linfDivVec (exclTransition G ρ t y) (bernoulliProdDist V ρ))
    (Finset.mem_univ x)

private lemma cantelli_nonneg_sum_le {η : (V → Bool) → ℝ} (hη : IsProbDist η)
    (S : (V → Bool) → ℝ) (hS : ∀ z, 0 ≤ S z) :
    ctmcExpect η S ^ 2 / (ctmcVar η S + ctmcExpect η S ^ 2) ≤
      ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < S z), η z := by
  set m := ctmcExpect η S
  have hm_nn : 0 ≤ m := ctmcExpect_nonneg hη.nonneg hS
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · rw [← hm0, sq, zero_mul, zero_div]
    exact Finset.sum_nonneg fun z _ ↦ hη.nonneg z
  · set A : Finset (V → Bool) := Finset.univ.filter (fun z ↦ 0 < S z)
    have hm_eq : m = ∑ z ∈ A, √(η z) * (√(η z) * S z) := by
      dsimp only [m]
      rw [ctmcExpect_def]
      have hsub : ∑ z : V → Bool, η z * S z = ∑ z ∈ A, η z * S z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ A) fun z _ hz ↦ ?_
        have hle : S z ≤ 0 := le_of_not_gt fun hpos ↦ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          hpos⟩)
        rw [le_antisymm hle (hS z), mul_zero]
      rw [hsub]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hη.nonneg z)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun z ↦ √(η z)) (fun z ↦ √(η z) * S z)
    rw [← hm_eq] at hcs
    have hrhs1 : ∑ z ∈ A, √(η z) ^ 2 = ∑ z ∈ A, η z :=
      Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hη.nonneg z)
    have hrhs2 : ∑ z ∈ A, (√(η z) * S z) ^ 2 ≤ ctmcVar η S + m ^ 2 := by
      have hfull : ∑ z : V → Bool, η z * S z ^ 2 = ctmcVar η S + m ^ 2 := by
        have hv := ctmcVar_eq_l2Inner_sub_sq hη S
        rw [l2Inner_def] at hv
        have hsq_eq : ∑ x : V → Bool, η x * (S x * S x) = ∑ x : V → Bool, η x * S x ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [sq]
        linarith
      rw [← hfull]
      refine (Finset.sum_congr rfl fun z _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hη.nonneg z)]).trans_le ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun z _ _ ↦
        mul_nonneg (hη.nonneg z) (sq_nonneg _)
    rw [hrhs1] at hcs
    have hden_pos : 0 < ctmcVar η S + m ^ 2 :=
      add_pos_of_nonneg_of_pos (ctmcVar_nonneg hη.nonneg S) (sq_pos_of_pos hm_pos)
    rw [div_le_iff₀ hden_pos]
    exact hcs.trans (mul_le_mul_of_nonneg_left hrhs2 (Finset.sum_nonneg fun z _ ↦ hη.nonneg z))

private lemma ctmcVar_sum_coordReal_le_expect {η : (V → Bool) → ℝ} (hη : IsProbDist η)
    (hNC : IsNegCorr η) :
    ctmcVar η (fun z : V → Bool ↦ ∑ i : V, coordReal i z) ≤
      ctmcExpect η (fun z : V → Bool ↦ ∑ i : V, coordReal i z) := by
  let m : V → ℝ := fun i ↦ ctmcExpect η (coordReal i)
  have hexp : ctmcExpect η (fun z : V → Bool ↦ ∑ i : V, coordReal i z) = ∑ i : V, m i := by
    rw [ctmcExpect_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
  rw [ctmcVar_def, hexp]
  have hdiff (z : V → Bool) :
      ((∑ i : V, coordReal i z) - ∑ i : V, m i) ^ 2 =
        ∑ i : V, ∑ j : V, (coordReal i z - m i) * (coordReal j z - m j) := by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter :
      (∑ i : V, ∑ z : V → Bool, ∑ j : V, η z * ((coordReal i z - m i) * (coordReal j z - m j))) =
        ∑ i : V, ∑ j : V, coordCov η i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt (z : V → Bool) :
        η z * ((coordReal i z - m i) * (coordReal j z - m j)) =
          η z * (coordReal i z * coordReal j z) - m j * (η z * coordReal i z) -
            m i * (η z * coordReal j z) + (m i * m j) * η z := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hη.sum_eq_one, ← ctmcExpect_def]
    rw [coordCov_def]
    change ctmcExpect η _ - m j * m i - m i * m j + m i * m j * 1 = ctmcExpect η _ - m i * m j
    ring
  rw [houter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ coordCov η i j) (Finset.mem_univ i)]
  have hdiag : coordCov η i i ≤ m i := by
    rw [coordCov_def]
    have hsq : (fun z : V → Bool ↦ coordReal i z * coordReal i z) = coordReal i := by
      ext z; rw [← sq, coordReal_sq]
    rw [hsq]
    have hm_nn : 0 ≤ m i := ctmcExpect_nonneg hη.nonneg (coordReal_nonneg i)
    nlinarith [sq_nonneg (m i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, coordCov η i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hNC (Finset.ne_of_mem_erase hj).symm
  linarith

/-- **Separation-distance lower bound from the extremal state `x_\star`**: for all `0 < ρ < 1` and
`0 ≤ t`,
`G.survivalNormSq (t / 2) / (1 + G.survivalNormSq (t / 2)) ≤
  sepDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ)`. -/
theorem sepDistVec_exclTransition_extremal_ge (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    G.survivalNormSq (t / 2) / (1 + G.survivalNormSq (t / 2)) ≤
      sepDistVec (exclTransition G ρ t (extremalState V ρ)) (bernoulliProdDist V ρ) := by
  rw [sepDistVec_exclTransition_extremal_eq G h0 h1 ht]
  set η := zMarginal (extremalNoiseLaw G ρ h0.le h1.le t)
  have hη_prob : IsProbDist η := isProbDist_zMarginal (isProbDist_extremalNoiseLaw G h0.le h1.le ht)
  have hη_ND : IsNegDep η := by
    dsimp only [η]
    rw [zMarginal_extremalNoiseLaw]
    exact isNegDep_zMarginal_noiseLaw G h0.le h1.le (extremalState V ρ) ht
  let S : (V → Bool) → ℝ := fun z ↦ ∑ i : V, coordReal i z
  have hS_nn : ∀ z, 0 ≤ S z := fun z ↦ Finset.sum_nonneg fun i _ ↦ coordReal_nonneg i z
  have hcant := cantelli_nonneg_sum_le hη_prob S hS_nn
  have hvar_le : ctmcVar η S ≤ ctmcExpect η S := ctmcVar_sum_coordReal_le_expect hη_prob
    hη_ND.isNegCorr
  have hexp_eq : ctmcExpect η S = G.survivalNormSq (t / 2) := by
    have hsum_m : ctmcExpect η S = ∑ i : V, meanBoolVec η i := by
      rw [ctmcExpect_def]; simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (meanBoolVec_def η i).symm
    have hmean_eq : ∀ i : V, meanBoolVec η i = G.survivalVec t i := fun i ↦ by
      dsimp only [η]
      rw [← meanNoiseVec_eq_meanBoolVec_zMarginal, meanNoiseVec_extremalNoiseLaw,
        meanNoiseVec_noiseLaw_eq_survivalVec G h0.le h1.le _ ht]
    rw [hsum_m, Finset.sum_congr rfl fun i _ ↦ hmean_eq i, ← G.survivalVec_dotProduct_one t]
    simp [dotProduct]
  refine le_trans ?_ hcant
  rw [hexp_eq]
  set u := G.survivalNormSq (t / 2)
  have hu_nn : 0 ≤ u := G.survivalNormSq_nonneg (t / 2)
  rcases hu_nn.eq_or_lt with hu0 | hu_pos
  · rw [← hu0, zero_div, sq, zero_mul, zero_div]
  · have hden_pos : 0 < ctmcVar η S + u ^ 2 :=
      add_pos_of_nonneg_of_pos (ctmcVar_nonneg hη_prob.nonneg S) (sq_pos_of_pos hu_pos)
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hv_u : ctmcVar η S ≤ u := hexp_eq ▸ hvar_le
    nlinarith

/-- **Worst-case separation-distance lower bound**: for all `0 < ρ < 1` and `0 ≤ t`,
`G.survivalNormSq (t / 2) / (1 + G.survivalNormSq (t / 2)) ≤ exclMaxSepDist G ρ t`. -/
theorem exclMaxSepDist_ge (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    G.survivalNormSq (t / 2) / (1 + G.survivalNormSq (t / 2)) ≤ exclMaxSepDist G ρ t := by
  rw [exclMaxSepDist_def]
  exact (sepDistVec_exclTransition_extremal_ge G h0 h1 ht).trans
    (Finset.le_sup'
      (fun x : V → Bool ↦ sepDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))
      (Finset.mem_univ (extremalState V ρ)))

/-- **Pointwise supremum-norm upper bound**: for all `0 < ρ < 1`, `0 ≤ t`, and `x, y : V → Bool`,
`|exclTransition G ρ t x y / bernoulliProdDist V ρ y - 1| ≤
  Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1`. -/
theorem abs_exclTransition_div_sub_one_le (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) (x y : V → Bool) :
    |exclTransition G ρ t x y / bernoulliProdDist V ρ y - 1| ≤
      Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1 := by
  have hrev := isReversibleGenerator_exclGenerator G h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  have ht2 : 2 * (t / 2) = t := by ring
  have hcs := Matrix.abs_exp_two_mul_smul_div_sub_one_le hrev hπ_pos (t / 2) x y
  rw [ht2] at hcs
  have hlx := l2DivVec_exclTransition_le G h0 h1 (div_nonneg ht zero_le_two) x
  have hly := l2DivVec_exclTransition_le G h0 h1 (div_nonneg ht zero_le_two) y
  have hnn : 0 ≤ Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg (G.survivalNormSq_nonneg _)
      (rhoStar_pos h0 h1).le))
  exact hcs.trans ((mul_le_mul hlx hly (l2DivVec_nonneg _ _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hnn))

/-- **Worst-case supremum-norm upper bound**: for all `0 < ρ < 1` and `0 ≤ t`,
`exclMaxLinfDiv G ρ t ≤ Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1`. -/
theorem exclMaxLinfDiv_le (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    exclMaxLinfDiv G ρ t ≤ Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1 := by
  rw [exclMaxLinfDiv_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  exact (linfDivVec_le_iff _ _ _).mpr fun y ↦ abs_exclTransition_div_sub_one_le G h0 h1 ht x y

/-- **Worst-case separation-distance upper bound**: for all `0 < ρ < 1` and `0 ≤ t`,
`exclMaxSepDist G ρ t ≤ Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1`. -/
theorem exclMaxSepDist_le (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ}
    (ht : 0 ≤ t) :
    exclMaxSepDist G ρ t ≤ Real.exp (G.survivalNormSq (t / 2) / rhoStar ρ) - 1 :=
  (exclMaxSepDist_le_exclMaxLinfDiv G ρ t).trans (exclMaxLinfDiv_le G h0 h1 ht)

end StrongerMetrics

end

end Papers.arxiv_2201_03463
