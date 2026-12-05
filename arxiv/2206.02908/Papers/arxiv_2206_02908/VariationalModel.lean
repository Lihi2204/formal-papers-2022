module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02908.OptimalPhotonCount
public import Papers.arxiv_2206_02908.SimplexRegularizer

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Polyenergetic CT Variational Functional, Existence of Minimizers, and $L^\infty$ Regularity

This module formalizes in Lean with standard Lean axioms the polyenergetic CT variational
functional $F(y, \boldsymbol{w})$, direct-method existence of minimizers, sharp $L^\infty$
regularity under bounded source intensity and bounded-above data, and a 2D circular CT
counterexample showing that $y \in L^\infty$ regularity fails for general $f \in L^2(\Sigma)$,
from Sections 2.2 and 2.3 of Georgios Papanikos and Benedikt Wirth, *"A non-convex variational
model for joint polyenergetic CT reconstruction, sensor denoising and material decomposition"*
(`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.variationalEnergy` (with `_def`, `_ne_bot`, `_ge_lower_bound`,
  `_ge_paper_lower_bound`, `_pureMaterial_zero_lt_top`, `_lt_top_iff`, and
  `_optimalPhotonCount_le`): full continuum energy
  $F(y, \boldsymbol{w}) = G(y, \boldsymbol{w}) + R^{\alpha,\beta}(\boldsymbol{w})$, properness,
  sharp and coarse coercivity bounds, finiteness characterization, and optimal $y$-reduction.
* `Papers.arxiv_2206_02908.exists_minimizer_variationalEnergy`: existence of a finite-energy
  global minimizer $(y^\star, \boldsymbol{w}^\star) \in L^1([E_{\min}, E_{\max}] \times \Sigma)
  \times (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$ with simplex-admissible $\boldsymbol{w}^\star$
  and $y^\star = y_{\boldsymbol{w}^\star}$.
* `Papers.arxiv_2206_02908.exists_minimizer_variationalEnergy_memLp_top`: $L^\infty$
  regularity of $y^\star$ whenever $I_0$ and $f$ are essentially bounded above.
* `Papers.arxiv_2206_02908.exists_L2_data_no_Linf_minimizer`: concrete 2D circular CT witness
  with $f \in L^2(\Sigma)$ for which global minimizers exist yet none has $y \in L^\infty$.

## Source correspondence

* Section 2.2 ("Bayesian motivation of the variational reconstruction"): `variationalEnergy`,
  `variationalEnergy_def`, `variationalEnergy_ne_bot`, `variationalEnergy_lt_top_iff`.
* Section 2.3 ("Well-posedness analysis"), Theorem 2.6 ("Existence of minimizers"):
  `variationalEnergy_pureMaterial_zero_lt_top`, `variationalEnergy_ge_lower_bound`,
  `variationalEnergy_ge_paper_lower_bound`, `variationalEnergy_optimalPhotonCount_le`,
  `exists_minimizer_variationalEnergy`, `exists_minimizer_variationalEnergy_memLp_top`, and
  `exists_L2_data_no_Linf_minimizer`.

## Formalization Notes

* Theorem 2.6 in `arXiv:2206.02908v1` states that for every $f \in L^2(\Sigma)$ there exists a
  minimizer $(y, \boldsymbol{w}) \in L^\infty((E_{\min}, E_{\max}) \times \Sigma) \times
  (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$ of $F$ with finite energy. The direct-method proof
  yields a finite-energy global minimizer $(y^\star, \boldsymbol{w}^\star) \in
  L^1([E_{\min}, E_{\max}] \times \Sigma) \times (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$ with
  $Y_{\boldsymbol{w}^\star} \in L^2(\Sigma)$ (`exists_minimizer_variationalEnergy`), and
  $y^\star \in L^\infty([E_{\min}, E_{\max}] \times \Sigma)$ holds when $I_0$ and $f$ are
  essentially bounded above (`exists_minimizer_variationalEnergy_memLp_top`). Without an upper
  bound on $f$, however, $L^\infty$ regularity of $y$ fails in general: on the 2D unit disk with
  circular source trajectory of radius $2$, $[E_{\min}, E_{\max}] = [0, 1]$, $I_0 \equiv 1$,
  $g_1 \equiv 1$, $g_2 \equiv 2$, and $\sigma = 1$, `exists_L2_data_no_Linf_minimizer` constructs
  $f \in L^2(\Sigma)$ for which global minimizers exist and none lies in $L^\infty$.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02908

/-! ### 1. Full Continuum Variational Functional -/

section VariationalEnergy

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Full continuum polyenergetic CT variational energy
$F(y, \boldsymbol{w}) = \frac{1}{2\sigma^2} \int_\Sigma (f - \int_{E_{\min}}^{E_{\max}}
y\,\mathrm{d}E)^2\,\mathrm{d}\mathcal{H}^n + \int_{[E_{\min}, E_{\max}] \times \Sigma}
d_{\mathrm{KL}}(y, \mathscr{I}(\boldsymbol{w}))\,\mathrm{d}\mathcal{L}^1\,\mathrm{d}\mathcal{H}^n
+ R^{\alpha,\beta}(\boldsymbol{w})$ valued in $[-\infty, \infty]$. -/
def variationalEnergy (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) (σ α β : ℝ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 1 Nmat) : EReal :=
  (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w : EReal) + regAlphaBeta α β w

/-- Definitional unfolding of `variationalEnergy`. -/
theorem variationalEnergy_def (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) (σ α β : ℝ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 1 Nmat) :
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w =
      (dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w : EReal) + regAlphaBeta α β w := by rfl

/-- Whenever $\alpha \ge 0$, `variationalEnergy` never takes the value `⊥`. -/
theorem variationalEnergy_ne_bot (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) (w : MaterialDistributionLp Ω 1 Nmat) :
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w ≠ ⊥ := by
  rw [variationalEnergy_def]
  exact EReal.add_eq_bot_iff.not.mpr
    (not_or.mpr ⟨EReal.coe_ennreal_ne_bot _, regAlphaBeta_ne_bot hα β w⟩)

/-- Sharp global lower bound on `variationalEnergy`: for $N_{\mathrm{mat}} \ge 1$, $\alpha > 0$,
and $\beta \ge 0$,
$F(y, \boldsymbol{w}) \ge -\frac{\beta}{2}(1 - N_{\mathrm{mat}}^{-1}) \mathcal{L}^n(\Omega)$. -/
theorem variationalEnergy_ge_lower_bound [NeZero Nmat] (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) (σ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 1 Nmat) :
    ((-(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ : ℝ) : EReal) ≤
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w := by
  rw [variationalEnergy_def]
  simpa only [zero_add] using
    add_le_add (EReal.coe_ennreal_nonneg _) (regAlphaBeta_ge_lower_bound hΩb hα hβ w)

/-- Coarse global lower bound on `variationalEnergy`: for $\alpha > 0$ and $\beta \ge 0$,
$F(y, \boldsymbol{w}) \ge -\beta \mathcal{L}^n(\Omega) N_{\mathrm{mat}}(N_{\mathrm{mat}} - 1)$. -/
theorem variationalEnergy_ge_paper_lower_bound (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (g : Fin Nmat → ℝ → ℝ) (σ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w : MaterialDistributionLp Ω 1 Nmat) :
    ((-(β * (domainMeasure Ω).real Set.univ * (Nmat : ℝ) * ((Nmat : ℝ) - 1)) : ℝ) : EReal) ≤
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w := by
  rw [variationalEnergy_def, regAlphaBeta_def]
  by_cases hw : IsSimplexAdmissible w
  · have h2 : -(β * (domainMeasure Ω).real Set.univ * (Nmat : ℝ) * ((Nmat : ℝ) - 1)) ≤
        β * regR2 w := by
      linarith [mul_le_mul_of_nonneg_left (regR2_ge_paper_lower_bound hΩb hw) hβ]
    have hreg := add_le_add (EReal.mul_nonneg (EReal.coe_nonneg.mpr hα.le) (regR1_nonneg w))
      (EReal.coe_le_coe_iff.mpr h2)
    rw [zero_add] at hreg
    simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) hreg
  · have htop : regR1 w = ⊤ :=
      by_contra fun hne ↦ hw ((regR1_lt_top_iff w).mp (Ne.lt_top hne)).1
    rw [htop, EReal.coe_mul_top_of_pos hα, EReal.top_add_coe,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- Properness witness: at zero photon count $y = 0$ and any pure material field
$\boldsymbol{e}_j$, `variationalEnergy` is finite. -/
theorem variationalEnergy_pureMaterial_zero_lt_top (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (hI₀_meas : Measurable I₀) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax)) (g : Fin Nmat → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (σ α β : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ)) (j : Fin Nmat) :
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f 0 (pureMaterialLp hΩb 1 j) < ⊤ := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  let y0 : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) := 0
  let wj : MaterialDistributionLp Ω 1 Nmat := pureMaterialLp hΩb 1 j
  rw [variationalEnergy_def]
  have hE0_ae : energyIntegralLp Emin Emax y0 =ᵐ[rayMeasure Ω ξ] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (MeasureTheory.QuasiMeasurePreserving.ae
      Measure.measurePreserving_swap.quasiMeasurePreserving
      (Lp.coeFn_zero ℝ 1 (energyRayMeasure Ω ξ Emin Emax)))] with r hr
    rw [energyIntegralLp_def, integral_congr_ae (hr.mono fun _ h ↦ by simpa [y0] using h),
      integral_zero]; rfl
  have hl2_lt :
      ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y0 r) ^ 2) ∂rayMeasure Ω ξ < ⊤ := by
    have hf2 : Integrable (fun r ↦ (f r) ^ 2) (rayMeasure Ω ξ) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_sq
    refine (lintegral_mono_ae (hE0_ae.mono fun r hr ↦ ?_)).trans_lt hf2.2
    rw [hr, Pi.zero_apply, sub_zero, Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hkl_lt :
      ∫⁻ Er, klDivReal (y0 Er) (expectedIntensityRaw hΩb hdisj I₀ g wj Er)
        ∂energyRayMeasure Ω ξ Emin Emax < ⊤ := by
    have hI_int := memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax
      I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
      (isSimplexAdmissible_pureMaterial hΩb 1 j).isNonnegMaterial)
    refine (lintegral_mono_ae ?_).trans_lt hI_int.2
    filter_upwards [Lp.coeFn_zero ℝ 1 (energyRayMeasure Ω ξ Emin Emax),
      expectedIntensityRaw_nonneg_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g wj] with Er h0 hnn
    rw [h0, Pi.zero_apply, klDivReal_zero_left hnn, Real.eNorm_eq_ofReal hnn]
  have hdata_lt : dataFidelity hΩb hdisj Emin Emax I₀ g σ f y0 wj < ⊤ := by
    rw [dataFidelity_def]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hl2_lt, hkl_lt⟩
  exact EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr hdata_lt.ne)
    (by rw [regAlphaBeta_pureMaterialLp]; exact EReal.coe_ne_top _)

/-- Finiteness characterization of `variationalEnergy`: for $\alpha > 0$,
$F(y, \boldsymbol{w}) < \infty$ iff the data fidelity is finite, $\boldsymbol{w}$ is
simplex-admissible, and every material component belongs to $\mathrm{BV}(\Omega)$. -/
theorem variationalEnergy_lt_top_iff (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) (w : MaterialDistributionLp Ω 1 Nmat) :
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w < ⊤ ↔
      dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w < ⊤ ∧
        IsSimplexAdmissible w ∧ ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (w i) := by
  rw [variationalEnergy_def, ← regAlphaBeta_lt_top_iff hα β w]
  refine ⟨fun hlt ↦ ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩, fun ⟨hd, hr⟩ ↦
    EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr hd.ne) hr.ne⟩
  · rw [top_le_iff.mp (not_lt.mp h), EReal.coe_ennreal_top,
      EReal.top_add_of_ne_bot (regAlphaBeta_ne_bot hα.le β w)] at hlt
    exact lt_irrefl _ hlt
  · rw [top_le_iff.mp (not_lt.mp h), EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hlt
    exact lt_irrefl _ hlt

/-- Optimal photon-count reduction: for every nonnegative material field $\boldsymbol{w}$,
replacing $y$ by the closed-form minimizer $y_{\boldsymbol{w}}$ does not increase
`variationalEnergy`. -/
theorem variationalEnergy_optimalPhotonCount_le (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (hI₀_meas : Measurable I₀) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax)) (g : Fin Nmat → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (α β : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {w : MaterialDistributionLp Ω 1 Nmat} (hw : IsNonnegMaterial w) :
    variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f
        (optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg hσ f w) w ≤
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w := by
  rw [variationalEnergy_def, variationalEnergy_def]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    ((optimalPhotonCount_identities_and_minimality hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hw).2.2.2.2 y).1) le_rfl

end VariationalEnergy

/-! ### 2. Direct-Method Existence of Minimizers and Sharp $L^\infty$ Regularity -/

private lemma coe_ennreal_liminf_le {u : ℕ → ℝ≥0∞} :
    ((liminf u atTop : ℝ≥0∞) : EReal) ≤ liminf (fun j ↦ (u j : EReal)) atTop := by
  rw [le_liminf_iff]
  intro c hc
  induction c with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe_ennreal _
  | top => exact (not_top_lt hc).elim
  | coe r =>
    by_cases hr : r < 0
    · exact Eventually.of_forall fun j ↦
        (EReal.coe_lt_coe_iff.mpr hr).trans_le (EReal.coe_ennreal_nonneg (u j))
    · push Not at hr
      have hlt : ENNReal.ofReal r < liminf u atTop := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff]; simpa [max_eq_left hr] using hc
      filter_upwards [eventually_lt_of_lt_liminf hlt] with j hj
      simpa [max_eq_left hr] using EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hj

private lemma ennreal_mul_liminf_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) {u : ℕ → ℝ≥0∞} :
    c * liminf u atTop ≤ liminf (fun j ↦ c * u j) atTop := by
  rw [le_liminf_iff]
  intro a ha
  have hlt : a / c < liminf u atTop := by
    rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc_top), mul_comm]; exact ha
  filter_upwards [eventually_lt_of_lt_liminf hlt] with j hj
  rwa [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc_top), mul_comm] at hj

private lemma lowerSemicontinuousAt_le_liminf_of_tendsto {α γ : Type*} [TopologicalSpace α]
    [CompleteLinearOrder γ] {f : α → γ} {u : ℕ → α} {x : α}
    (hf : LowerSemicontinuousAt f x) (hu : Tendsto u atTop (𝓝 x)) :
    f x ≤ liminf (fun j ↦ f (u j)) atTop := by
  rw [le_liminf_iff]; exact fun y hy ↦ hu.eventually (hf y hy)

section ExistenceOfMinimizers

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Existence of global minimizers for the continuum polyenergetic CT variational functional:
for every $f \in L^2(\Sigma)$, nonnegative integrable $I_0$, nonnegative essentially bounded
attenuation coefficients $g_i$, and parameters $\sigma > 0$, $\alpha > 0$, $\beta \ge 0$, there
exists a finite-energy global minimizer $(y^\star, \boldsymbol{w}^\star) \in
L^1([E_{\min}, E_{\max}] \times \Sigma) \times (\mathrm{BV}(\Omega))^{N_{\mathrm{mat}}}$ with
simplex-admissible $\boldsymbol{w}^\star$ and $y^\star = y_{\boldsymbol{w}^\star}$. -/
theorem exists_minimizer_variationalEnergy [NeZero Nmat]
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ α β : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) :
    ∃ (yStar : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
      (wStar : MaterialDistributionLp Ω 1 Nmat),
      IsSimplexAdmissible wStar ∧
      (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wStar i)) ∧
      yStar = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hσ f wStar ∧
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yStar wStar < ⊤ ∧
      ∀ (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
        (w : MaterialDistributionLp Ω 1 Nmat),
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yStar wStar ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) Emin Emax
  let F := variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f
  let df := dataFidelity hΩb hdisj Emin Emax I₀ g σ f (q := 1)
  let Iop := expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg (q := 1)
  let Fop := polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg (q := 1) 1
  let Iraw := expectedIntensityRaw hΩb hdisj I₀ g (q := 1)
  let Fraw := polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (q := 1)
  let Yraw := optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := 1)
  let yraw := optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f (q := 1)
  let yOpt := optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg hσ f (q := 1)
  have hI_coe {w} (hw : IsNonnegMaterial w) : Iop w =ᵐ[energyRayMeasure Ω ξ Emin Emax] Iraw w :=
    coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hw
  have hF_coe {w} (hw : IsNonnegMaterial w) : Fop w =ᵐ[rayMeasure Ω ξ] Fraw w :=
    coeFn_polyCTForward_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg 1 hw
  have hEint_coe {w} (hw : IsNonnegMaterial w) :
      energyIntegralLp Emin Emax (yOpt w) =ᵐ[rayMeasure Ω ξ] Yraw w :=
    (optimalPhotonCount_identities_and_minimality hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg hσ f hw).2.1.trans
      (coeFn_optimalTotalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
        hI₀_int g hg_meas hg_nonneg hσ f hw)
  have hy_coe {w} (hw : IsNonnegMaterial w) : yOpt w =ᵐ[energyRayMeasure Ω ξ Emin Emax] yraw w :=
    coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f hw
  -- Finite infimum and minimizing sequence with optimal photon counts.
  let m : EReal := ⨅ p : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) ×
      MaterialDistributionLp Ω 1 Nmat, F p.1 p.2
  let L : ℝ := -(β / 2) * (1 - (Nmat : ℝ)⁻¹) * (domainMeasure Ω).real Set.univ
  have hm_ne_bot : m ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot L) <| le_iInf fun p ↦
    variationalEnergy_ge_lower_bound hΩb hdisj Emin Emax I₀ g σ hα hβ f p.1 p.2
  have hm_lt_top : m < ⊤ :=
    (iInf_le (fun p : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) × MaterialDistributionLp Ω 1 Nmat ↦
      F p.1 p.2) (0, pureMaterialLp hΩb 1 ⟨0, NeZero.pos Nmat⟩)).trans_lt
      (variationalEnergy_pureMaterial_zero_lt_top hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
        hI₀_int g hg_meas hg_nonneg σ α β f ⟨0, NeZero.pos Nmat⟩)
  let mR : ℝ := m.toReal
  have hm_eq_coe : m = (mR : EReal) := (EReal.coe_toReal hm_lt_top.ne hm_ne_bot).symm
  have hex_seq : ∀ k : ℕ, ∃ p : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) ×
      MaterialDistributionLp Ω 1 Nmat, F p.1 p.2 < ((mR + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
    intro k; refine iInf_lt_iff.mp ?_; change m < _
    rw [hm_eq_coe, EReal.coe_lt_coe_iff]
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose pk hpk_lt using hex_seq
  let wk : ℕ → MaterialDistributionLp Ω 1 Nmat := fun k ↦ (pk k).2
  have hwk_fin (k : ℕ) :=
    (variationalEnergy_lt_top_iff hΩb hdisj Emin Emax I₀ g σ hα β f (pk k).1 (wk k)).mp
      ((hpk_lt k).trans (EReal.coe_lt_top _))
  have hwk_adm (k : ℕ) : IsSimplexAdmissible (wk k) := (hwk_fin k).2.1
  have hwk_bv (k : ℕ) : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wk k i) := (hwk_fin k).2.2
  let yk : ℕ → Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) := fun k ↦ yOpt (wk k)
  have hyk_le (k : ℕ) : F (yk k) (wk k) ≤ ((mR + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
    (variationalEnergy_optimalPhotonCount_le hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ α β f (pk k).1 (hwk_adm k).isNonnegMaterial).trans (hpk_lt k).le
  -- Uniform total-variation bound and BV compactness.
  let M : ℝ≥0 := Real.toNNReal ((mR + 1 - L) / α)
  have htv_le : ∀ k (i : Fin Nmat), TauCeti.totalVariationOn volume Ω (wk k i) ≤ M := by
    intro k i
    have hr1_lt : regR1 (wk k) < ⊤ := (regR1_lt_top_iff (wk k)).mpr ⟨hwk_adm k, hwk_bv k⟩
    let r1R : ℝ := (regR1 (wk k)).toReal
    have hr1_eq : regR1 (wk k) = (r1R : EReal) :=
      (EReal.coe_toReal hr1_lt.ne (regR1_ne_bot (wk k))).symm
    have hL_le_r2 : L ≤ β * regR2 (wk k) := by
      dsimp only [L]
      linarith [mul_le_mul_of_nonneg_left
        (regR2_bounds_of_isSimplexAdmissible hΩb (hwk_adm k)).1 hβ]
    have hstep : ((α * r1R + L : ℝ) : EReal) ≤ ((mR + 1 : ℝ) : EReal) := by
      have hreg : ((α * r1R + L : ℝ) : EReal) ≤ F (yk k) (wk k) := by
        dsimp only [F]; rw [variationalEnergy_def, regAlphaBeta_def]
        simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _)
          (by rw [hr1_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith)
      refine hreg.trans ((hyk_le k).trans (EReal.coe_le_coe_iff.mpr ?_))
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)]
    have hr1_real_le : r1R ≤ (mR + 1 - L) / α := by
      rw [le_div_iff₀ hα]; linarith [EReal.coe_le_coe_iff.mp hstep]
    have hsingle : (TauCeti.totalVariationOn volume Ω (wk k i)).toReal ≤ r1R := by
      dsimp only [r1R]; rw [toReal_regR1_eq hr1_lt.ne]
      exact Finset.single_le_sum
        (f := fun j : Fin Nmat ↦ (TauCeti.totalVariationOn volume Ω (wk k j)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
    rw [← ENNReal.ofReal_toReal (hwk_bv k i).totalVariationOn_lt_top.ne,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hsingle.trans hr1_real_le).trans (Real.le_coe_toNNReal _))
  obtain ⟨wStar, φ, hwStar_box, hwStar_tv, hφ_mono, hφ_tend⟩ :=
    exists_subseq_tendsto_L1_of_boxAdmissible_totalVariationOn_le hΩb
      (fun k ↦ (hwk_adm k).isBoxAdmissible) htv_le
  have hwStar_adm : IsSimplexAdmissible wStar :=
    isSimplexAdmissible_of_tendsto_L1 hφ_tend fun j ↦ hwk_adm (φ j)
  have hwStar_bv : ∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wStar i) := fun i ↦
    TauCeti.memBV_iff.mpr
      ⟨L1.integrable_coeFn (wStar i), (hwStar_tv i).trans_lt ENNReal.coe_lt_top⟩
  -- $L^1$ continuity of $\mathscr{I}$ and $\mathscr{F}$, then a.e.-convergent subsequence.
  have hg_upper : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C := fun i ↦
    let ⟨C, hC⟩ := hg_bdd i; ⟨C, hC.mono fun _ hE ↦ (le_abs_self _).trans hE⟩
  have hwithin : Tendsto (fun j ↦ wk (φ j)) atTop
      (𝓝[{w : MaterialDistributionLp Ω 1 Nmat | IsBoxAdmissible w}] wStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
      (Eventually.of_forall fun j ↦ (hwk_adm (φ j)).isBoxAdmissible)
  have hI_tend : Tendsto (fun j ↦ Iop (wk (φ j))) atTop (𝓝 (Iop wStar)) :=
    (continuousOn_expectedIntensity_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hg_upper wStar hwStar_box).tendsto.comp hwithin
  have hF_tend : Tendsto (fun j ↦ Fop (wk (φ j))) atTop (𝓝 (Fop wStar)) :=
    (continuousOn_polyCTForward_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hg_upper wStar hwStar_box).tendsto.comp hwithin
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hI_tend).exists_seq_tendsto_ae
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hF_tend.comp hψ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ρ : ℕ → ℕ := φ ∘ ψ₁ ∘ ψ₂
  have hρ_mono : StrictMono ρ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
  have hρ_tend : Tendsto (fun j ↦ wk (ρ j)) atTop (𝓝 wStar) :=
    hφ_tend.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
  have hIraw_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      Tendsto (fun j ↦ Iraw (wk (ρ j)) Er) atTop (𝓝 (Iraw wStar Er)) := by
    filter_upwards [hψ₁_ae, ae_all_iff.mpr fun j ↦ hI_coe (hwk_adm (ρ j)).isNonnegMaterial,
      hI_coe hwStar_adm.isNonnegMaterial] with Er h1 h2 h3
    rw [← h3]; exact (h1.comp hψ₂_mono.tendsto_atTop).congr fun j ↦ h2 j
  have hFraw_ae : ∀ᵐ r ∂rayMeasure Ω ξ,
      Tendsto (fun j ↦ Fraw (wk (ρ j)) r) atTop (𝓝 (Fraw wStar r)) := by
    filter_upwards [hψ₂_ae, ae_all_iff.mpr fun j ↦ hF_coe (hwk_adm (ρ j)).isNonnegMaterial,
      hF_coe hwStar_adm.isNonnegMaterial] with r h1 h2 h3
    rw [← h3]; exact h1.congr fun j ↦ h2 j
  -- Pointwise a.e. convergence of $Y$ and $y$ along the subsequence.
  let yStar : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) := yOpt wStar
  have hYraw_ae : ∀ᵐ r ∂rayMeasure Ω ξ,
      Tendsto (fun j ↦ Yraw (wk (ρ j)) r) atTop (𝓝 (Yraw wStar r)) := by
    filter_upwards [hFraw_ae] with r hr
    have harg_gt : -Real.exp (-1) < (1 / σ ^ 2) * Fraw wStar r * Real.exp (f r / σ ^ 2) :=
      (neg_lt_zero.mpr (Real.exp_pos _)).trans_le <| mul_nonneg
        (mul_nonneg (one_div_nonneg.mpr (sq_nonneg σ))
          (polyCTForwardRaw_nonneg hΩb hdisj Emin Emax I₀ hI₀_nonneg g wStar r))
        (Real.exp_pos _).le
    have harg_tend : Tendsto (fun j ↦ (1 / σ ^ 2) * Fraw (wk (ρ j)) r * Real.exp (f r / σ ^ 2))
        atTop (𝓝 ((1 / σ ^ 2) * Fraw wStar r * Real.exp (f r / σ ^ 2))) :=
      (tendsto_const_nhds.mul hr).mul tendsto_const_nhds
    simpa only [Yraw, optimalTotalPhotonCountRaw_def, Function.comp_def] using
      tendsto_const_nhds.mul ((Real.continuousAt_lambertW harg_gt).tendsto.comp harg_tend)
  have hEint_ae : ∀ᵐ r ∂rayMeasure Ω ξ, Tendsto (fun j ↦ energyIntegralLp Emin Emax (yk (ρ j)) r)
      atTop (𝓝 (energyIntegralLp Emin Emax yStar r)) := by
    filter_upwards [hYraw_ae, ae_all_iff.mpr fun j ↦ hEint_coe (hwk_adm (ρ j)).isNonnegMaterial,
      hEint_coe hwStar_adm.isNonnegMaterial] with r hr hs hl
    rw [hl]; exact hr.congr fun j ↦ (hs j).symm
  have hy_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      Tendsto (fun j ↦ yk (ρ j) Er) atTop (𝓝 (yStar Er)) := by
    have hYraw_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
        Tendsto (fun j ↦ Yraw (wk (ρ j)) Er.2) atTop (𝓝 (Yraw wStar Er.2)) :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hYraw_ae
    filter_upwards [hIraw_ae, hYraw_snd,
      ae_all_iff.mpr fun j ↦ hy_coe (hwk_adm (ρ j)).isNonnegMaterial,
      hy_coe hwStar_adm.isNonnegMaterial] with Er hI hY hs hl
    rw [hl]
    have hraw : Tendsto (fun j ↦ yraw (wk (ρ j)) Er) atTop (𝓝 (yraw wStar Er)) := by
      simp_rw [yraw, optimalPhotonCountRaw_def]
      exact hI.mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub hY).div_const (σ ^ 2)))
    exact hraw.congr fun j ↦ (hs j).symm
  -- Fatou's lemma for $L^2$ and KL terms, plus $L^1$-lsc of `regAlphaBeta`.
  let cσ : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * σ ^ 2))
  let l2 (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) : ℝ≥0∞ :=
    ∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y r) ^ 2) ∂rayMeasure Ω ξ
  let kl (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) (w : MaterialDistributionLp Ω 1 Nmat) :
      ℝ≥0∞ := ∫⁻ Er, klDivReal (y Er) (Iraw w Er) ∂energyRayMeasure Ω ξ Emin Emax
  have hl2_lsc : cσ * l2 yStar ≤ liminf (fun j ↦ cσ * l2 (yk (ρ j))) atTop := by
    have hfatou : l2 yStar ≤ liminf (fun j ↦ l2 (yk (ρ j))) atTop :=
      (lintegral_mono_ae (hEint_ae.mono fun r hr ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub hr).pow 2)).liminf_eq.symm.le)).trans <|
        lintegral_liminf_le' fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
          ((((Lp.aestronglyMeasurable f).sub
            (aestronglyMeasurable_energyIntegralLp Emin Emax (yk (ρ j)))).pow 2).aemeasurable)
    have hcσ0 : cσ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (mul_pos two_pos (sq_pos_of_pos hσ)))).ne'
    exact (mul_le_mul_right hfatou cσ).trans (ennreal_mul_liminf_le hcσ0 ENNReal.ofReal_ne_top)
  have hkl_lsc : kl yStar wStar ≤ liminf (fun j ↦ kl (yk (ρ j)) (wk (ρ j))) atTop :=
    (lintegral_mono_ae (by
      filter_upwards [hy_ae, hIraw_ae] with Er hy hI
      exact lowerSemicontinuousAt_le_liminf_of_tendsto
        (lowerSemicontinuous_klDivReal.lowerSemicontinuousAt (yStar Er, Iraw wStar Er))
        (hy.prodMk_nhds hI))).trans <|
      lintegral_liminf_le' fun j ↦ measurable_klDivReal.comp_aemeasurable
        ((Lp.aestronglyMeasurable (yk (ρ j))).aemeasurable.prodMk
          (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g hg_meas
            (wk (ρ j))).aemeasurable)
  have hdata_lsc :
      (df yStar wStar : EReal) ≤ liminf (fun j ↦ (df (yk (ρ j)) (wk (ρ j)) : EReal)) atTop := by
    have hsplit y w :
        (df y w : EReal) = ((cσ * l2 y : ℝ≥0∞) : EReal) + ((kl y w : ℝ≥0∞) : EReal) := by
      dsimp only [df, cσ, l2, kl, Iraw]; rw [dataFidelity_def, EReal.coe_ennreal_add]
    rw [hsplit yStar wStar]; simp_rw [hsplit]
    exact (add_le_add
      ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr hl2_lsc).trans coe_ennreal_liminf_le)
      ((EReal.coe_ennreal_le_coe_ennreal_iff.mpr hkl_lsc).trans coe_ennreal_liminf_le)).trans
      EReal.le_liminf_add
  have hliminf_le_m : liminf (fun j ↦ F (yk (ρ j)) (wk (ρ j))) atTop ≤ m := by
    have htend_rhs : Tendsto (fun j ↦ ((mR + 1 / ((ρ j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 m) := by
      rw [hm_eq_coe]; refine EReal.tendsto_coe.mpr ?_
      simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hρ_mono.tendsto_atTop)
    exact (liminf_le_liminf (Eventually.of_forall fun j ↦ hyk_le (ρ j))).trans
      htend_rhs.liminf_eq.le
  have hF_star_le_m : F yStar wStar ≤ m :=
    calc
      F yStar wStar = (df yStar wStar : EReal) + regAlphaBeta α β wStar :=
          variationalEnergy_def ..
      _ ≤ liminf (fun j ↦ (df (yk (ρ j)) (wk (ρ j)) : EReal)) atTop +
          liminf (fun j ↦ regAlphaBeta α β (wk (ρ j))) atTop :=
          add_le_add hdata_lsc (regAlphaBeta_le_liminf_of_tendsto_L1 hΩb hα hρ_tend)
      _ ≤ liminf (fun j ↦ F (yk (ρ j)) (wk (ρ j))) atTop := EReal.le_liminf_add
      _ ≤ m := hliminf_le_m
  refine ⟨yStar, wStar, hwStar_adm, hwStar_bv, rfl, hF_star_le_m.trans_lt hm_lt_top, fun y w ↦ ?_⟩
  exact hF_star_le_m.trans (iInf_le (fun p : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) ×
      MaterialDistributionLp Ω 1 Nmat ↦ F p.1 p.2) (y, w))

/-- Sharp $L^\infty$ regularity of the minimizing photon count: under the hypotheses of
`exists_minimizer_variationalEnergy` together with essential upper bounds on $I_0$ and $f$,
there exists a finite-energy global minimizer $(y^\star, \boldsymbol{w}^\star)$ with
$y^\star \in L^\infty([E_{\min}, E_{\max}] \times \Sigma)$. -/
theorem exists_minimizer_variationalEnergy_memLp_top [NeZero Nmat]
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (hI₀_bdd : ∃ M_I : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, I₀ E ≤ M_I)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    {σ α β : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hβ : 0 ≤ β)
    (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ M_f : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, f r ≤ M_f) :
    ∃ (yStar : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
      (wStar : MaterialDistributionLp Ω 1 Nmat),
      IsSimplexAdmissible wStar ∧
      (∀ i : Fin Nmat, TauCeti.MemBV volume Ω (wStar i)) ∧
      yStar = optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hσ f wStar ∧
      MemLp (yStar : ℝ × RaySpace n → ℝ) ⊤ (energyRayMeasure Ω ξ Emin Emax) ∧
      variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yStar wStar < ⊤ ∧
      ∀ (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
        (w : MaterialDistributionLp Ω 1 Nmat),
        variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f yStar wStar ≤
          variationalEnergy hΩb hdisj Emin Emax I₀ g σ α β f y w := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨yStar, wStar, hwStar_adm, hwStar_bv, hyStar_eq, hfin, hmin⟩ :=
    exists_minimizer_variationalEnergy hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hg_bdd hσ hα hβ f
  obtain ⟨M_I, hM_I⟩ := hI₀_bdd
  obtain ⟨M_f, hM_f⟩ := hf_bdd
  refine ⟨yStar, wStar, hwStar_adm, hwStar_bv, hyStar_eq, ?_, hfin, hmin⟩
  refine memLp_top_of_bound (Lp.aestronglyMeasurable yStar)
    (max M_I 0 * Real.exp (M_f / σ ^ 2)) ?_
  have hI_fst : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, I₀ Er.1 ≤ M_I :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hM_I
  have hf_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, f Er.2 ≤ M_f :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hM_f
  have hy_coe : (yStar : ℝ × RaySpace n → ℝ) =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      optimalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wStar := by
    rw [hyStar_eq]
    exact coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hσ f hwStar_adm.isNonnegMaterial
  filter_upwards [hy_coe, hI_fst, hf_snd,
    expectedIntensityRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g hg_nonneg
      hwStar_adm.isNonnegMaterial] with Er hy hMI hMf ⟨hI_nn, hI_le⟩
  have hY_nn : 0 ≤ optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f wStar Er.2 :=
    (optimalTotalPhotonCountRaw_fixedPoint_and_bounds hΩb hdisj Emin Emax I₀ hI₀_nonneg g hσ f
      wStar Er.2).1
  rw [hy, optimalPhotonCountRaw_def,
    Real.norm_of_nonneg (mul_nonneg hI_nn (Real.exp_pos _).le)]
  exact mul_le_mul ((hI_le.trans hMI).trans (le_max_left M_I 0))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ)))
    (Real.exp_pos _).le (le_max_right M_I 0)

end ExistenceOfMinimizers

/-! ### 3. 2D Circular CT Counterexample to Unconditional $L^\infty$ Regularity -/

private lemma nullSingletonClass_rayMeasure_2D
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (ξ : Set (EuclideanSpace ℝ (Fin 2))) :
    NullSingletonClass (rayMeasure Ω ξ) := by
  refine ⟨fun r ↦ ?_⟩
  have hμ2 : (μHE[2] : Measure (RaySpace 2)) {r} = 0 := by
    rcases Measure.euclideanHausdorffMeasure_zero_or_top (show 0 < 2 by norm_num)
        ({r} : Set (RaySpace 2)) with h0 | htop
    · exact h0
    · exfalso
      rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton] at htop
      exact ENNReal.one_ne_top htop
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans hμ2.le) bot_le

private lemma exists_disjoint_sets_measure_eq_pow_eight {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [NullSingletonClass μ] (hμ_top : μ Set.univ < ⊤) :
    ∃ B : ℕ → Set X, (∀ k, MeasurableSet (B k)) ∧ Pairwise (Disjoint on B) ∧
      ∀ k, μ (B k) = μ Set.univ / (8 : ℝ≥0∞) ^ (k + 1) := by
  let c : ℝ≥0∞ := μ Set.univ
  have hstep_ineq (k : ℕ) :
      c / (2 : ℝ≥0∞) ^ (k + 1) + c / (8 : ℝ≥0∞) ^ (k + 1) ≤ c / (2 : ℝ≥0∞) ^ k := by
    refine (add_le_add le_rfl (ENNReal.div_le_div_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≤ 8) (k + 1)) c)).trans_eq ?_
    rw [← two_mul, pow_succ', div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      show (2 : ℝ≥0∞) * (c * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹)) =
        (2 * (2 : ℝ≥0∞)⁻¹) * (c * ((2 : ℝ≥0∞) ^ k)⁻¹) by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  let State (k : ℕ) := { S : Set X // MeasurableSet S ∧ c / (2 : ℝ≥0∞) ^ k ≤ μ S }
  have hnext : ∀ (k : ℕ) (st : State k),
      ∃ B : Set X, B ⊆ st.1 ∧ MeasurableSet B ∧ μ B = c / (8 : ℝ≥0∞) ^ (k + 1) ∧
        MeasurableSet (st.1 \ B) ∧ c / (2 : ℝ≥0∞) ^ (k + 1) ≤ μ (st.1 \ B) := by
    intro k ⟨S, hSm, hSge⟩
    have hS_ne_top : μ S ≠ ⊤ := ne_top_of_le_ne_top hμ_top.ne (measure_mono (Set.subset_univ S))
    obtain ⟨B, hBS, hBm, hBμ⟩ := Measure.exists_subset_measure_eq_of_nullSingleton μ hSm hS_ne_top
      (((le_add_self.trans (add_le_add_right le_rfl _)).trans (hstep_ineq k)).trans hSge)
    refine ⟨B, hBS, hBm, hBμ, hSm.diff hBm,
      (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hS_ne_top (measure_mono hBS))).mp ?_⟩
    rw [← measure_union disjoint_sdiff_self_left hBm, Set.sdiff_union_of_subset hBS, hBμ]
    exact (hstep_ineq k).trans hSge
  let recSeq : ∀ k : ℕ, State k := Nat.rec ⟨Set.univ, MeasurableSet.univ, by simp [c]⟩
    fun k prev ↦ ⟨prev.1 \ (hnext k prev).choose,
      (hnext k prev).choose_spec.2.2.2.1, (hnext k prev).choose_spec.2.2.2.2⟩
  let B : ℕ → Set X := fun k ↦ (hnext k (recSeq k)).choose
  have hS_anti : Antitone (fun k ↦ (recSeq k).1) :=
    antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  refine ⟨B, fun k ↦ (hnext k (recSeq k)).choose_spec.2.1, fun i j hij ↦ ?_,
    fun k ↦ (hnext k (recSeq k)).choose_spec.2.2.1⟩
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  exact Set.disjoint_left.mpr fun _ hxi hxj ↦
    ((hnext j (recSeq j)).choose_spec.1.trans (hS_anti (Nat.succ_le_of_lt hlt)) hxj).2 hxi

private lemma lambertW_mul_exp_lower {a t c : ℝ} (ha : Real.exp (-c) ≤ a) :
    (t - c) / 2 ≤ Real.lambertW (a * Real.exp t) := by
  have hx_ge : -Real.exp (-1) ≤ a * Real.exp t :=
    (neg_nonpos.mpr (Real.exp_pos _).le).trans
      (mul_nonneg ((Real.exp_pos (-c)).trans_le ha).le (Real.exp_pos t).le)
  set u : ℝ := Real.lambertW (a * Real.exp t)
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_le : Real.exp (t - c) ≤ Real.exp (2 * u) :=
    calc
      Real.exp (t - c) = Real.exp (-c) * Real.exp t := by rw [← Real.exp_add, neg_add_eq_sub]
      _ ≤ a * Real.exp t := mul_le_mul_of_nonneg_right ha (Real.exp_pos t).le
      _ = u * Real.exp u := (Real.lambertW_mul_exp hx_ge).symm
      _ ≤ Real.exp u * Real.exp u := mul_le_mul_of_nonneg_right hu_le_exp (Real.exp_pos u).le
      _ = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
  linarith [Real.exp_le_exp.mp hexp_le]

/-- Counterexample showing that $y \in L^\infty([E_{\min}, E_{\max}] \times \Sigma)$ regularity
of minimizers fails for general $f \in L^2(\Sigma)$ without an upper bound on $f$: on the 2D unit
disk with circular source curve of radius $2$, $[E_{\min}, E_{\max}] = [0, 1]$, two materials with
attenuation coefficients $g_1 \equiv 1$ and $g_2 \equiv 2$, $I_0 \equiv 1$, $\sigma = 1$, and any
$\alpha > 0$, $\beta \ge 0$, there exists $f \in L^2(\Sigma)$ for which global minimizers of
`variationalEnergy` exist yet no global minimizer $(y, \boldsymbol{w})$ belongs to
$L^\infty([0, 1] \times \Sigma)$. -/
theorem exists_L2_data_no_Linf_minimizer {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    let ξ : Set (EuclideanSpace ℝ (Fin 2)) := circularSourceCurve2D 2
    have _ : IsSmoothSourceCurve ξ := isSmoothSourceCurve_circularSourceCurve2D (by norm_num)
    have _ : Fact (2 ≤ 2) := ⟨le_rfl⟩
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
    let hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      disjoint_circularSourceCurve2D_ball zero_lt_one (by norm_num)
    let I₀ : ℝ → ℝ := fun _ ↦ 1
    let g : Fin 2 → ℝ → ℝ := fun i _ ↦ if i.val = 0 then (1 : ℝ) else 2
    ∃ f : Lp ℝ 2 (rayMeasure Ω ξ),
      (∃ (y : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1)) (w : MaterialDistributionLp Ω 1 2),
        variationalEnergy hΩb hdisj 0 1 I₀ g 1 α β f y w < ⊤ ∧
        ∀ (y' : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1)) (w' : MaterialDistributionLp Ω 1 2),
          variationalEnergy hΩb hdisj 0 1 I₀ g 1 α β f y w ≤
            variationalEnergy hΩb hdisj 0 1 I₀ g 1 α β f y' w') ∧
      ∀ (y : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1)) (w : MaterialDistributionLp Ω 1 2),
        (∀ (y' : Lp ℝ 1 (energyRayMeasure Ω ξ 0 1)) (w' : MaterialDistributionLp Ω 1 2),
          variationalEnergy hΩb hdisj 0 1 I₀ g 1 α β f y w ≤
            variationalEnergy hΩb hdisj 0 1 I₀ g 1 α β f y' w') →
        ¬ MemLp (y : ℝ × RaySpace 2 → ℝ) ⊤ (energyRayMeasure Ω ξ 0 1) := by
  intro Ω ξ hξ h22 hΩb hdisj I₀ g
  have := isFiniteMeasure_rayMeasure Ω ξ
  have := isFiniteMeasure_energyRayMeasure (Ω := Ω) (ξ := ξ) 0 1
  have := nullSingletonClass_rayMeasure_2D Ω ξ
  have hE_vol : energyMeasure 0 1 Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hc_pos : 0 < rayMeasure Ω ξ Set.univ :=
    rayMeasure_univ_pos ⟨0, Metric.mem_ball_self zero_lt_one⟩ hdisj
  have hc_lt_top : rayMeasure Ω ξ Set.univ < ⊤ := rayMeasure_univ_lt_top Ω ξ
  obtain ⟨B, hB_meas, hB_disj, hB_μ⟩ :=
    exists_disjoint_sets_measure_eq_pow_eight (rayMeasure Ω ξ) hc_lt_top
  let fRaw : RaySpace 2 → ℝ := fun r ↦ ∑' k : ℕ, (2 : ℝ) ^ k * (B k).indicator (fun _ ↦ (1 : ℝ)) r
  have hfRaw_on (k : ℕ) {r : RaySpace 2} (hr : r ∈ B k) : fRaw r = (2 : ℝ) ^ k := by
    dsimp only [fRaw]; rw [tsum_eq_single k]
    · simp [Set.indicator_of_mem hr]
    · intro j hjk; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hB_disj hjk.symm) hr)]
  have hfRaw_out {r : RaySpace 2} (hr : ∀ k, r ∉ B k) : fRaw r = 0 := by
    dsimp only [fRaw]; simp [Set.indicator_of_notMem (hr _)]
  have hfRaw_meas : Measurable fRaw := by
    refine measurable_of_tendsto_metrizable
      (f := fun N r ↦ ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (B k).indicator (fun _ ↦ (1 : ℝ)) r)
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.indicator (hB_meas k)))
      (tendsto_pi_nhds.mpr fun r ↦ HasSum.tendsto_sum_nat ?_)
    by_cases hex : ∃ k, r ∈ B k
    · obtain ⟨k, hk⟩ := hex; rw [hfRaw_on k hk]
      simpa [Set.indicator_of_mem hk] using
        hasSum_single (f := fun j : ℕ ↦ (2 : ℝ) ^ j * (B j).indicator (fun _ ↦ (1 : ℝ)) r) k
          fun j hjk ↦ by
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hB_disj hjk.symm) hk)]
    · push Not at hex; rw [hfRaw_out hex]; simp [Set.indicator_of_notMem (hex _)]
  have hfRaw_memLp2 : MemLp fRaw 2 (rayMeasure Ω ξ) := by
    refine (memLp_two_iff_integrable_sq hfRaw_meas.aestronglyMeasurable).mpr
      ⟨(hfRaw_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    change ∫⁻ r, ‖fRaw r ^ 2‖ₑ ∂rayMeasure Ω ξ < ⊤
    have hpow_eq : (fun r ↦ ‖fRaw r ^ 2‖ₑ) =
        fun r ↦ ∑' k : ℕ, (B k).indicator (fun _ ↦ ((4 : ℝ≥0∞) ^ k)) r := by
      funext r
      by_cases hex : ∃ k, r ∈ B k
      · obtain ⟨k, hk⟩ := hex
        rw [hfRaw_on k hk, ← pow_mul, mul_comm k 2, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num,
          Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, tsum_eq_single k]
        · simp [Set.indicator_of_mem hk]
        · intro j hjk; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hB_disj hjk.symm) hk)]
      · push Not at hex; rw [hfRaw_out hex]; simp [Set.indicator_of_notMem (hex _)]
    rw [hpow_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hB_meas k)).aemeasurable]
    have hterm (k : ℕ) : ∫⁻ r, (B k).indicator (fun _ ↦ ((4 : ℝ≥0∞) ^ k)) r ∂rayMeasure Ω ξ =
        (rayMeasure Ω ξ Set.univ / 8) * (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [lintegral_indicator (hB_meas k), setLIntegral_const, hB_μ k,
        show (8 : ℝ≥0∞) ^ (k + 1) = (4 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k * 8 by
          rw [pow_succ, show (8 : ℝ≥0∞) = 4 * 2 by norm_num, mul_pow],
        div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
        show (4 : ℝ≥0∞) ^ k * (rayMeasure Ω ξ Set.univ * (((4 : ℝ≥0∞) ^ k)⁻¹ *
            ((2 : ℝ≥0∞) ^ k)⁻¹ * (8 : ℝ≥0∞)⁻¹)) =
          (rayMeasure Ω ξ Set.univ * (8 : ℝ≥0∞)⁻¹) *
            ((4 : ℝ≥0∞) ^ k * ((4 : ℝ≥0∞) ^ k)⁻¹) * ((2 : ℝ≥0∞) ^ k)⁻¹ by ring,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),
        mul_one, div_eq_mul_inv, ENNReal.inv_pow]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top hc_lt_top.ne (by norm_num))
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by norm_num))))
  let f : Lp ℝ 2 (rayMeasure Ω ξ) := hfRaw_memLp2.toLp fRaw
  have hg_meas : ∀ i : Fin 2, Measurable (g i) := fun _ ↦ measurable_const
  have hg_nonneg : ∀ i : Fin 2, ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ g i E := fun i ↦
    Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num
  have hg_bdd : ∀ i : Fin 2, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure 0 1, |g i E| ≤ C := fun i ↦
    ⟨2, Eventually.of_forall fun _ ↦ by dsimp only [g]; split_ifs <;> norm_num⟩
  have hI₀_nonneg : ∀ᵐ E ∂energyMeasure 0 1, 0 ≤ I₀ E := Eventually.of_forall fun _ ↦ zero_le_one
  have hI₀_int : Integrable I₀ (energyMeasure 0 1) := integrable_const 1
  obtain ⟨y0, w0, _, _, _, hfin0, hmin0⟩ :=
    exists_minimizer_variationalEnergy hΩb hdisj 0 1 I₀ measurable_const hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg hg_bdd zero_lt_one hα hβ f
  refine ⟨f, ⟨y0, w0, hfin0, hmin0⟩, fun y w hmin hy_top ↦ ?_⟩
  let df := dataFidelity hΩb hdisj 0 1 I₀ g 1 f (q := 1)
  have hfin := (hmin 0 (pureMaterialLp hΩb 1 0)).trans_lt
    (variationalEnergy_pureMaterial_zero_lt_top hΩb hdisj 0 1 I₀ measurable_const hI₀_nonneg
      hI₀_int g hg_meas hg_nonneg 1 α β f 0)
  obtain ⟨hdata_lt, hw_adm, hw_bv⟩ :=
    (variationalEnergy_lt_top_iff hΩb hdisj 0 1 I₀ g 1 hα β f y w).mp hfin
  let yOpt := optimalPhotonCount hΩb hdisj 0 1 I₀ measurable_const hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg zero_lt_one f w
  have hopt_spec := optimalPhotonCount_identities_and_minimality hΩb hdisj 0 1 I₀ measurable_const
    hI₀_nonneg hI₀_int g hg_meas hg_nonneg zero_lt_one f hw_adm.isNonnegMaterial
  have hy_eq : y = yOpt := by
    have hreg_lt := (regAlphaBeta_lt_top_iff hα β w).mpr ⟨hw_adm, hw_bv⟩
    have hdata_opt_lt : df yOpt w < ⊤ := hopt_spec.2.2.2.1
    have hle := hmin yOpt w
    rw [variationalEnergy_def, variationalEnergy_def,
      ← EReal.coe_toReal hreg_lt.ne (regAlphaBeta_ne_bot hα.le β w),
      ← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hdata_lt.ne)
        (EReal.coe_ennreal_ne_bot _),
      ← EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hdata_opt_lt.ne)
        (EReal.coe_ennreal_ne_bot _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact (hopt_spec.2.2.2.2 y).2.mp (le_antisymm
      ((ENNReal.toReal_le_toReal hdata_lt.ne hdata_opt_lt.ne).mp
        (by simpa only [EReal.toReal_coe_ennreal] using le_of_add_le_add_right hle))
      (hopt_spec.2.2.2.2 y).1)
  have hD_le_two : ∀ i : Fin 2, ∀ᵐ r ∂rayMeasure Ω ξ, divXRay hΩb hdisj 1 (w i) r ≤ 2 := by
    intro i
    let wTop := boxAdmissibleToLp hΩb ⊤ hw_adm.isBoxAdmissible
    have hD_eq : divXRay hΩb hdisj 1 (w i) =ᵐ[rayMeasure Ω ξ] divXRay hΩb hdisj ⊤ (wTop i) :=
      (coeFn_divXRay hΩb hdisj 1 (w i)).trans <|
        (divXRayRaw_congr_ae (coeFn_boxAdmissibleToLp hΩb ⊤ hw_adm.isBoxAdmissible i).symm).trans
          (coeFn_divXRay hΩb hdisj ⊤ (wTop i)).symm
    have hnorm_le : ‖wTop i‖ ≤ 1 := by
      have := isFiniteMeasure_domainMeasure hΩb
      simpa using Lp.norm_le_of_ae_bound (f := wTop i) zero_le_one <|
        ((isBoxAdmissible_def _).mp
          (isBoxAdmissible_boxAdmissibleToLp hΩb ⊤ hw_adm.isBoxAdmissible) i).mono
          fun _ ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1
    have hdiam_le : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 := by
      change Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ 2
      simpa using
        Metric.diam_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := (1 : ℝ)) zero_le_one
    filter_upwards [hD_eq, ae_abs_divXRay_top_le_diam_mul_norm hΩb hdisj (wTop i)] with r hr hbd
    rw [hr]
    exact (le_abs_self _).trans <| hbd.trans <|
      (mul_le_mul hdiam_le hnorm_le (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)
  have hy_lower_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1, (f Er.2 - 6) / 2 ≤ y Er := by
    have hD_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1,
        divXRay hΩb hdisj 1 (w 0) Er.2 ≤ 2 ∧ divXRay hΩb hdisj 1 (w 1) Er.2 ≤ 2 :=
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((hD_le_two 0).and (hD_le_two 1))
    have hy_coe : (y : ℝ × RaySpace 2 → ℝ) =ᵐ[energyRayMeasure Ω ξ 0 1]
        optimalPhotonCountRaw hΩb hdisj 0 1 I₀ g 1 f w :=
      hy_eq ▸ coeFn_optimalPhotonCount_of_nonneg hΩb hdisj 0 1 I₀ measurable_const hI₀_nonneg
        hI₀_int g hg_meas hg_nonneg zero_lt_one f hw_adm.isNonnegMaterial
    filter_upwards [hy_coe, hD_snd] with Er hyc ⟨hD0, hD1⟩
    set s : ℝ := divXRay hΩb hdisj 1 (w 0) Er.2 + 2 * divXRay hΩb hdisj 1 (w 1) Er.2
    have hI_eq : ∀ E : ℝ, expectedIntensityRaw hΩb hdisj I₀ g w (E, Er.2) = Real.exp (-s) :=
      fun E ↦ by rw [expectedIntensityRaw_def, Fin.sum_univ_two]; simp [I₀, g, s]
    have hF_eq : polyCTForwardRaw hΩb hdisj 0 1 I₀ g w Er.2 = Real.exp (-s) := by
      rw [polyCTForwardRaw_def]; simp_rw [hI_eq]
      rw [integral_const, smul_eq_mul, Measure.real, hE_vol, ENNReal.toReal_one, one_mul]
    rw [hyc, optimalPhotonCountRaw_eq_mul_div hΩb hdisj 0 1 I₀ hI₀_nonneg g zero_lt_one f w Er
      (by rw [hF_eq]; exact (Real.exp_pos _).ne'),
      optimalTotalPhotonCountRaw_def, hI_eq Er.1, hF_eq]
    simp only [one_pow, div_one, one_mul]
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
    exact lambertW_mul_exp_lower (Real.exp_le_exp.mpr (by linarith))
  let M : ℝ := (eLpNorm (y : ℝ × RaySpace 2 → ℝ) ⊤ (energyRayMeasure Ω ξ 0 1)).toReal
  have hy_bdd_ae : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1, ‖y Er‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := (y : ℝ × RaySpace 2 → ℝ))
      (μ := energyRayMeasure Ω ξ 0 1)] with Er hEr
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable y)] at hEr
    simpa only [M, toReal_eNorm] using ENNReal.toReal_mono hy_top.eLpNorm_lt_top.ne hEr
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max M 0 + 6)
  have h2k_gt : M < ((2 : ℝ) ^ k - 6) / 2 := by
    have hlt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith [le_max_left M 0]
  have hf_snd : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1, f Er.2 = fRaw Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (MemLp.coeFn_toLp hfRaw_memLp2)
  let S : Set (ℝ × RaySpace 2) := Set.Icc (0 : ℝ) 1 ×ˢ B k
  have hS_pos : 0 < energyRayMeasure Ω ξ 0 1 S := by
    rw [Measure.prod_prod, show energyMeasure 0 1 (Set.Icc 0 1) = 1 by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num,
      one_mul, hB_μ k]
    exact ENNReal.div_pos hc_pos.ne' (ENNReal.pow_ne_top (by norm_num))
  have hS_zero : energyRayMeasure Ω ξ 0 1 S = 0 := by
    have hbad : ∀ᵐ Er ∂energyRayMeasure Ω ξ 0 1, Er ∉ S := by
      filter_upwards [hy_bdd_ae, hy_lower_ae, hf_snd] with Er hbd hlo hfeq hmem
      rw [hfeq, hfRaw_on k hmem.2] at hlo
      linarith [(le_abs_self (y Er)).trans (by simpa [Real.norm_eq_abs] using hbd)]
    simpa using ae_iff.mp hbad
  exact hS_pos.ne' hS_zero

end Papers.arxiv_2206_02908
