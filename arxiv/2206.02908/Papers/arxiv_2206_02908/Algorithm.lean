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

public import Papers.arxiv_2206_02908.VariationalModel
public import Papers.arxiv_2206_02908.WeightedROF
public import Papers.arxiv_2206_02908.PhotonCountStability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Damped Alternating Minimization Algorithm and Uniform Positivity Bounds

This module formalizes in Lean with standard Lean axioms the uniform positivity and upper bounds
on optimal photon counts and backprojected weights (Lemma 3.5) and the damped alternating
minimization algorithm with expectation-maximization-type material updates (Algorithm 1,
`\eqref{eqn:ocSimplified}`, and the rearranged optimality identity) from Sections 3.1 and 3.6 of
Georgios Papanikos and Benedikt Wirth, *"A non-convex variational model for joint polyenergetic CT
reconstruction, sensor denoising and material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.optimalPhotonCount_pos_ae`,
  `Papers.arxiv_2206_02908.exists_pos_lower_bound_optimalPhotonCount`,
  `Papers.arxiv_2206_02908.divXRayDual_pos_lower_bound`,
  `Papers.arxiv_2206_02908.exists_pos_lower_bound_backprojWeightedY`,
  `Papers.arxiv_2206_02908.exists_upper_bound_backprojWeightedY`: Lemma 3.5 positivity and
  uniform lower/upper bounds on $y_{\boldsymbol{w}}$ and $\mathscr{D}^*(\int y_{\boldsymbol{w}}
  g_i\,\mathrm{d}E)$.
* `Papers.arxiv_2206_02908.backprojWeightedI`, `Papers.arxiv_2206_02908.backprojWeightedY`,
  `Papers.arxiv_2206_02908.emStepWeight`, `Papers.arxiv_2206_02908.emStepTarget`,
  `Papers.arxiv_2206_02908.emStepW`, `Papers.arxiv_2206_02908.emStepSubgrad`,
  `Papers.arxiv_2206_02908.isSubgradientR1L2_emStepW`,
  `Papers.arxiv_2206_02908.coeFn_emStepSubgrad_rearranged`,
  `Papers.arxiv_2206_02908.coeFn_emStepSubgrad_simplified`,
  `Papers.arxiv_2206_02908.dampedEMWSeq`, `Papers.arxiv_2206_02908.dampedEMYSeq`,
  `Papers.arxiv_2206_02908.dampedEMIterates`: Algorithm 1 forward-backward / EM update step,
  simplified optimality condition `\eqref{eqn:ocSimplified}`, rearranged subgradient formula,
  and recursive iterate sequences with simplex and $\mathrm{BV}$ invariance.

## Source correspondence

* Section 3.1 (Algorithm 1, , `\eqref{eqn:stepY}`, `\eqref{eqn:stepWEM}`,
  `\eqref{eqn:oc}`, `\eqref{eqn:stepW}`): `backprojWeightedI`, `backprojWeightedY`, `emStepWeight`,
  `emStepTarget`, `emStepW`, `emStepSubgrad`, `isSubgradientR1L2_emStepW`, `dampedEMWSeq`,
  `dampedEMYSeq`, `dampedEMIterates`.
* Section 3.6, Lemma 3.5: `optimalPhotonCount_pos_ae`,
  `exists_pos_lower_bound_optimalPhotonCount`, `divXRayDual_pos_lower_bound`,
  `exists_pos_lower_bound_backprojWeightedY`, `exists_upper_bound_backprojWeightedY`.
* Section 3.6, `\eqref{eqn:ocSimplified}` and Step 2 rearranged identity:
  `coeFn_emStepSubgrad_simplified`, `coeFn_emStepSubgrad_rearranged`.

## Formalization Notes

* None in this module (Algorithm 1 uses the exact $\sigma^2$-scaled optimal photon count
  `optimalPhotonCount` from Lemma 2.5 rather than the unscaled `\eqref{eqn:stepY}`, whose
  $\sigma \ne 1$ discrepancy is documented in `OptimalPhotonCount.lean`).
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter Function
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02908

/-! ### Private Helpers -/

private lemma exists_uniform_bound_nonneg_alg {Nmat : ℕ} {μ : Measure ℝ} {g : Fin Nmat → ℝ → ℝ}
    (hg_bdd : ∀ i : Fin Nmat, ∃ C : ℝ, ∀ᵐ E ∂μ, g i E ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Fin Nmat, ∀ᵐ E ∂μ, g i E ≤ M :=
  ⟨∑ i : Fin Nmat, max (hg_bdd i).choose 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun i ↦ (hg_bdd i).choose_spec.mono fun _ hE ↦ hE.trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ max (hg_bdd j).choose 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)))⟩

private lemma exp_sub_lambertW_ge {a A t t₀ : ℝ} (ha0 : 0 ≤ a) (haA : a ≤ A) (ht : t₀ ≤ t) :
    Real.exp (t₀ - Real.lambertW (A * Real.exp t₀)) ≤
      Real.exp (t - Real.lambertW (a * Real.exp t)) := by
  have hA0 : 0 ≤ A := ha0.trans haA
  have hneg : ∀ x : ℝ, 0 ≤ x → -Real.exp (-1) ≤ x :=
    fun x hx ↦ (neg_nonpos.mpr (Real.exp_pos _).le).trans hx
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [zero_mul, Real.lambertW_zero, sub_zero]
    exact Real.exp_le_exp.mpr <| by
      linarith [Real.lambertW_nonneg (mul_nonneg hA0 (Real.exp_pos t₀).le)]
  · have h_eq : ∀ s : ℝ,
        Real.exp (s - Real.lambertW (a * Real.exp s)) =
          Real.lambertW (a * Real.exp s) / a := fun s ↦ by
      have hz0 : 0 ≤ a * Real.exp s := mul_nonneg ha_pos.le (Real.exp_pos s).le
      have hmul := Real.lambertW_mul_exp (hneg _ hz0)
      rw [eq_div_iff ha_pos.ne', sub_eq_add_neg, Real.exp_add]
      calc Real.exp s * Real.exp (-Real.lambertW (a * Real.exp s)) * a
          = (a * Real.exp s) * Real.exp (-Real.lambertW (a * Real.exp s)) := by ring
        _ = (Real.lambertW (a * Real.exp s) * Real.exp (Real.lambertW (a * Real.exp s))) *
              Real.exp (-Real.lambertW (a * Real.exp s)) := by rw [hmul]
        _ = Real.lambertW (a * Real.exp s) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h1 : Real.exp (t₀ - Real.lambertW (a * Real.exp t₀)) ≤
        Real.exp (t - Real.lambertW (a * Real.exp t)) := by
      rw [h_eq t₀, h_eq t]
      refine div_le_div_of_nonneg_right ?_ ha_pos.le
      exact Real.lambertW_monoOn (hneg _ (mul_nonneg ha_pos.le (Real.exp_pos t₀).le))
        (hneg _ (mul_nonneg ha_pos.le (Real.exp_pos t).le))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) ha_pos.le)
    have h2 : Real.exp (t₀ - Real.lambertW (A * Real.exp t₀)) ≤
        Real.exp (t₀ - Real.lambertW (a * Real.exp t₀)) := by
      refine Real.exp_le_exp.mpr (sub_le_sub_left ?_ t₀)
      exact Real.lambertW_monoOn (hneg _ (mul_nonneg ha_pos.le (Real.exp_pos t₀).le))
        (hneg _ (mul_nonneg hA0 (Real.exp_pos t₀).le))
        (mul_le_mul_of_nonneg_right haA (Real.exp_pos t₀).le)
    exact h2.trans h1

private lemma ae_divXRay_le_diam_of_isBoxAdmissible {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      0 ≤ divXRay hΩb hdisj q (w i) r ∧
        divXRay hΩb hdisj q (w i) r ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hwi : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z ∧ w i z ≤ 1 := (isBoxAdmissible_def w).mp hw i
  have hmem : MemLp (w i : EuclideanSpace ℝ (Fin n) → ℝ) ⊤ (domainMeasure Ω) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (w i)) 1 (hwi.mono fun _ hz ↦ by
      rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  let uTop : Lp ℝ ⊤ (domainMeasure Ω) := hmem.toLp (w i)
  have huTop_ae : (uTop : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] w i :=
    MemLp.coeFn_toLp hmem
  have huTop_norm : ‖uTop‖ ≤ 1 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [eLpNorm_congr_ae huTop_ae, eLpNorm_exponent_top (Lp.aestronglyMeasurable (w i))]
    exact eLpNormEssSup_le_of_ae_bound (hwi.mono fun _ hz ↦ by
      rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  have hD_ae : divXRay hΩb hdisj q (w i) =ᵐ[rayMeasure Ω ξ] divXRay hΩb hdisj ⊤ uTop :=
    (coeFn_divXRay hΩb hdisj q (w i)).trans
      ((divXRayRaw_congr_ae huTop_ae.symm).trans (coeFn_divXRay hΩb hdisj ⊤ uTop).symm)
  filter_upwards [divXRay_nonneg hΩb hdisj (w i) (hwi.mono fun _ h ↦ h.1), hD_ae,
    ae_abs_divXRay_top_le_diam_mul_norm hΩb hdisj uTop] with _ hnn hEq hbd
  refine ⟨hnn, ?_⟩
  rw [hEq]
  calc divXRay hΩb hdisj ⊤ uTop _ ≤ |divXRay hΩb hdisj ⊤ uTop _| := le_abs_self _
    _ ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖uTop‖ := hbd
    _ ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * 1 :=
        mul_le_mul_of_nonneg_left huTop_norm Metric.diam_nonneg
    _ = Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := mul_one _

private lemma ae_abs_le_lpTop_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, |r x| ≤ ‖r‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (r : α → ℝ)) (μ := μ)] with x hx
  have htop : eLpNormEssSup (r : α → ℝ) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]; exact Lp.eLpNorm_ne_top r
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable r)]
  simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop hx

private lemma exists_upper_bound_norm_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ D : ℝ, 0 < D ∧
      ∀ x ∈ ξ, ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖z - x‖ ≤ D := by
  have hU : Bornology.IsBounded (ξ ∪ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (IsSmoothSourceCurve.isCompact (ξ := ξ)).isBounded.union hΩb
  refine ⟨Metric.diam (ξ ∪ (Ω : Set (EuclideanSpace ℝ (Fin n)))) + 1,
    by linarith [Metric.diam_nonneg (s := ξ ∪ (Ω : Set (EuclideanSpace ℝ (Fin n))))],
    fun x hx z hz ↦ ?_⟩
  have hle : dist z x ≤ Metric.diam (ξ ∪ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.dist_le_diam_of_mem hU (Set.mem_union_right _ hz) (Set.mem_union_left _ hx)
  rw [dist_eq_norm] at hle
  linarith

private lemma divXRayDual_mono_ae {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {h₁ h₂ : Lp ℝ p (rayMeasure Ω ξ)}
    (hle : ∀ᵐ r ∂rayMeasure Ω ξ, h₁ r ≤ h₂ r) :
    ∀ᵐ z ∂domainMeasure Ω,
      divXRayDual hΩb hdisj p h₁ z ≤ divXRayDual hΩb hdisj p h₂ z := by
  have hsub_nn : ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ (h₂ - h₁) r := by
    filter_upwards [Lp.coeFn_sub h₂ h₁, hle] with _ hsub hle'
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle'
  filter_upwards [divXRayDual_nonneg hΩb hdisj (h₂ - h₁) hsub_nn,
    Lp.coeFn_sub (divXRayDual hΩb hdisj p h₂) (divXRayDual hΩb hdisj p h₁)] with z hnn hsub
  rw [map_sub] at hnn
  rw [hsub, Pi.sub_apply] at hnn
  linarith

private lemma integrable_g_of_bdd {Emin Emax : ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g E)
    {C : ℝ} (hg_bdd : ∀ᵐ E ∂energyMeasure Emin Emax, g E ≤ C) :
    Integrable g (energyMeasure Emin Emax) := by
  have := isFiniteMeasure_energyMeasure Emin Emax
  exact (integrable_const (max C 0)).mono' hg_meas.aestronglyMeasurable <| by
    filter_upwards [hg_nonneg, hg_bdd] with _ h0 hC
    rw [Real.norm_of_nonneg h0]; exact hC.trans (le_max_left _ _)

/-! ### 1. Positivity and Uniform Lower Bounds (Lemma 3.5) -/

section Positivity

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- **Lemma 3.5 (Part 1, )**: if $I_0 > 0$ a.e. on $[E_{\min}, E_{\max}]$
and $g_i$ are measurable and essentially bounded above, then for every box-admissible material
field $\boldsymbol{w}$, the optimal photon count $y_{\boldsymbol{w}}$ is strictly positive a.e. on
$[E_{\min}, E_{\max}] \times \Sigma$. -/
theorem optimalPhotonCount_pos_ae (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_pos : ∀ᵐ E ∂energyMeasure Emin Emax, 0 < I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsBoxAdmissible w) :
    ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      0 < optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas (hI₀_pos.mono fun _ h ↦ h.le)
        hI₀_int g hg_meas hg_nonneg hσ f w Er := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_pos.mono fun _ h ↦ h.le
  have haeI₀ : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 < I₀ Er.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hI₀_pos
  filter_upwards [coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
    hI₀_int g hg_meas hg_nonneg hσ f hw.isNonnegMaterial, haeI₀] with Er hcoe hI
  rw [hcoe, optimalPhotonCountRaw_def, expectedIntensityRaw_def]
  exact mul_pos (mul_pos hI (Real.exp_pos _)) (Real.exp_pos _)

/-- **Lemma 3.5 (Part 2, )**: if $I_0 \ge c_I > 0$ a.e. on
$[E_{\min}, E_{\max}]$, $g_i$ are essentially bounded above, and the measurement $f$ is essentially
bounded below by $m_f$, then there exists a strictly positive constant $\underline{y} > 0$
independent of $\boldsymbol{w}$ such that $y_{\boldsymbol{w}} \ge \underline{y}$ a.e. for every
box-admissible material field $\boldsymbol{w}$. -/
theorem exists_pos_lower_bound_optimalPhotonCount (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    {mf : ℝ} (hf_lb : ∀ᵐ r ∂rayMeasure Ω ξ, mf ≤ f r) :
    ∃ y_lo : ℝ, 0 < y_lo ∧ ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat),
      IsBoxAdmissible w →
      ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
        y_lo ≤ optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas
          (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int g hg_meas hg_nonneg hσ f w Er := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  obtain ⟨Mg, hMg0, hMg⟩ := exists_uniform_bound_nonneg_alg hg_bdd
  let sMax : ℝ := (Nmat : ℝ) * Mg * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let Fmax : ℝ := ∫ E, I₀ E ∂energyMeasure Emin Emax
  let A : ℝ := Fmax / σ ^ 2
  let t₀ : ℝ := mf / σ ^ 2
  let y_lo : ℝ := cI * Real.exp (-sMax) * Real.exp (t₀ - Real.lambertW (A * Real.exp t₀))
  refine ⟨y_lo, by positivity, fun {q} _ w hw ↦ ?_⟩
  have hE_ae : ∀ᵐ E ∂energyMeasure Emin Emax,
      cI ≤ I₀ E ∧ ∀ i : Fin Nmat, 0 ≤ g i E ∧ g i E ≤ Mg := by
    filter_upwards [hI₀_lb, ae_all_iff.mpr hg_nonneg, ae_all_iff.mpr hMg] with _ hI hgn hgb
    exact ⟨hI, fun i ↦ ⟨hgn i, hgb i⟩⟩
  have haeE : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      cI ≤ I₀ Er.1 ∧ ∀ i : Fin Nmat, 0 ≤ g i Er.1 ∧ g i Er.1 ≤ Mg :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hE_ae
  have hr_ae : ∀ᵐ r ∂rayMeasure Ω ξ,
      mf ≤ f r ∧
      (0 ≤ polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r ∧
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r ≤ Fmax) ∧
      ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w i) r ∧
        divXRay hΩb hdisj q (w i) r ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [hf_lb, polyCTForwardRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
      hI₀_int g hg_meas hg_nonneg hw.isNonnegMaterial,
      ae_all_iff.mpr fun i ↦ ae_divXRay_le_diam_of_isBoxAdmissible hΩb hdisj hw i]
      with _ hfl hFb hDb
    exact ⟨hfl, hFb, hDb⟩
  have haer : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      mf ≤ f Er.2 ∧
      (0 ≤ polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 ∧
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 ≤ Fmax) ∧
      ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w i) Er.2 ∧
        divXRay hΩb hdisj q (w i) Er.2 ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hr_ae
  filter_upwards [coeFn_optimalPhotonCount_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn
    hI₀_int g hg_meas hg_nonneg hσ f hw.isNonnegMaterial, haeE, haer] with Er hcoe hE hr
  rw [hcoe, optimalPhotonCountRaw_def, expectedIntensityRaw_def]
  have hsum_le : ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2 ≤ sMax := by
    calc ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2
        ≤ ∑ _i : Fin Nmat, Mg * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hE.2 i).2 (hr.2.2 i).2 (hr.2.2 i).1 hMg0
      _ = sMax := by simp [sMax, mul_assoc]
  have hI_ge : cI * Real.exp (-sMax) ≤
      I₀ Er.1 * Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2) :=
    mul_le_mul hE.1 (Real.exp_le_exp.mpr (neg_le_neg hsum_le)) (Real.exp_pos _).le
      (hcI.le.trans hE.1)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hexp_eq :
      (f Er.2 - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2) / σ ^ 2 =
        f Er.2 / σ ^ 2 -
          Real.lambertW ((polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w Er.2 / σ ^ 2) *
            Real.exp (f Er.2 / σ ^ 2)) := by
    rw [optimalTotalPhotonCountRaw_def]; field_simp [hσ2.ne']
  have hexp_ge : Real.exp (t₀ - Real.lambertW (A * Real.exp t₀)) ≤
      Real.exp ((f Er.2 - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w Er.2) /
        σ ^ 2) := by
    rw [hexp_eq]
    exact exp_sub_lambertW_ge (div_nonneg hr.2.1.1 hσ2.le)
      (div_le_div_of_nonneg_right hr.2.1.2 hσ2.le) (div_le_div_of_nonneg_right hr.1 hσ2.le)
  have hI_nn : 0 ≤ I₀ Er.1 * Real.exp
      (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2) :=
    mul_nonneg (hcI.le.trans hE.1) (Real.exp_pos _).le
  exact mul_le_mul hI_ge hexp_ge (Real.exp_pos _).le hI_nn

/-- Uniform positive lower bound on the dual backprojection operator $\mathscr{D}^*$: there exists
a geometric constant $c_{\mathscr{D}} > 0$ depending only on $(\Omega, \xi)$ such that for every
$p \in [1, \infty]$, $c \ge 0$, and $h \in L^p(\Sigma)$ with $h \ge c$ a.e. on $\Sigma$,
$\mathscr{D}^* h \ge c \cdot c_{\mathscr{D}}$ a.e. on $\Omega$. -/
theorem divXRayDual_pos_lower_bound :
    ∃ cD : ℝ, 0 < cD ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : Lp ℝ p (rayMeasure Ω ξ)) {c : ℝ},
      0 ≤ c → (∀ᵐ r ∂rayMeasure Ω ξ, c ≤ h r) →
      ∀ᵐ z ∂domainMeasure Ω, c * cD ≤ divXRayDual hΩb hdisj p h z := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  obtain ⟨D, hD, hDle⟩ := exists_upper_bound_norm_sub (ξ := ξ) hΩb
  have hξ_pos : 0 < ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))) ξ).toReal :=
    ENNReal.toReal_pos (IsSmoothSourceCurve.measure_pos (ξ := ξ)).ne'
      (IsSmoothSourceCurve.measure_lt_top (ξ := ξ)).ne
  have hpow_pos : 0 < D ^ (1 - (n : ℤ)) := zpow_pos hD _
  refine ⟨D ^ (1 - (n : ℤ)) * ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))) ξ).toReal,
    mul_pos hpow_pos hξ_pos, fun {p} _ h c hc hh ↦ ?_⟩
  let constC : Lp ℝ p (rayMeasure Ω ξ) :=
    ((memLp_top_const c).mono_exponent le_top).toLp (fun _ ↦ c)
  have hconst_ae : (constC : RaySpace n → ℝ) =ᵐ[rayMeasure Ω ξ] fun _ ↦ c :=
    MemLp.coeFn_toLp _
  have hmono := divXRayDual_mono_ae hΩb hdisj (p := p) (h₁ := constC) (h₂ := h) <| by
    filter_upwards [hconst_ae, hh] with _ h1 h2; rw [h1]; exact h2
  filter_upwards [hmono, coeFn_divXRayDual hΩb hdisj p constC,
    divXRayDualRaw_congr_ae hdisj hconst_ae,
    self_mem_ae_restrict Ω.isOpen.measurableSet] with z hzm hzcoe hzraw hzΩ
  refine le_trans ?_ hzm
  rw [hzcoe, hzraw, divXRayDualRaw_def]
  have hmeas_int : MeasurableSet ξ := IsSmoothSourceCurve.measurableSet
  have hfin_ξ : IsFiniteMeasure ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact IsSmoothSourceCurve.measure_lt_top (ξ := ξ)⟩
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ c * D ^ (1 - (n : ℤ)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) :=
    integrable_const _
  have hn : 2 ≤ n := Fact.out
  have hexp_eq : (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ c * ‖z - x‖ ^ (1 - (n : ℤ)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) := by
    obtain ⟨d, hd, hdle⟩ := exists_pos_lower_bound_norm_sub (Ω := Ω) (ξ := ξ) hdisj
    have hmeas_n : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        c * ‖z - x‖ ^ (1 - (n : ℤ))) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ c * ‖z - x‖ ^ (1 - (n : ℤ))) =
          fun x ↦ c * (‖z - x‖ ^ (n - 1))⁻¹ := by
        funext x; rw [hexp_eq, zpow_neg, zpow_natCast]
      rw [hfun]
      exact measurable_const.mul
        (((continuous_const.sub continuous_id).norm.pow (n - 1)).measurable.inv)
    refine (integrable_const (c * d ^ (1 - (n : ℤ)))).mono' hmeas_n.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict hmeas_int] with x hxξ
    have hzx : d ≤ ‖z - x‖ := hdle x hxξ z (subset_closure hzΩ)
    have hpow : ‖z - x‖ ^ (1 - (n : ℤ)) ≤ d ^ (1 - (n : ℤ)) := by
      rw [hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hzx _)
    rw [Real.norm_of_nonneg (mul_nonneg hc (zpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left hpow hc
  have hle_int : ∫ _x in ξ, c * D ^ (1 - (n : ℤ)) ∂μHE[1] ≤
      ∫ x in ξ, c * ‖z - x‖ ^ (1 - (n : ℤ)) ∂μHE[1] := by
    refine integral_mono_ae hint_const hint_rhs ?_
    filter_upwards [self_mem_ae_restrict hmeas_int] with x hxξ
    have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
    have hpow : D ^ (1 - (n : ℤ)) ≤ ‖z - x‖ ^ (1 - (n : ℤ)) := by
      rw [hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hzx_pos _) (pow_le_pow_left₀ hzx_pos.le (hDle x hxξ z hzΩ) _)
    exact mul_le_mul_of_nonneg_left hpow hc
  calc c * (D ^ (1 - (n : ℤ)) * ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))) ξ).toReal)
      = ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ).real Set.univ *
          (c * D ^ (1 - (n : ℤ))) := by
        rw [Measure.real, Measure.restrict_apply_univ]; ring
    _ = ∫ _x in ξ, c * D ^ (1 - (n : ℤ)) ∂μHE[1] := by
        rw [integral_const, smul_eq_mul]
    _ ≤ ∫ x in ξ, c * ‖z - x‖ ^ (1 - (n : ℤ)) ∂μHE[1] := hle_int

/-- Uniform positive lower bound on the backprojected weighted optimal photon count
$\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}} g_i\,\mathrm{d}E)$ over all
box-admissible material fields $\boldsymbol{w}$ and all material indices $i$, when $I_0$ is bounded
away from zero, $g_i$ have positive integrals and essential upper bounds, and $f$ is essentially
bounded. -/
theorem exists_pos_lower_bound_backprojWeightedY (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (hI₀_meas : Measurable I₀) (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) :
    ∃ cbp : ℝ, 0 < cbp ∧ ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat),
      IsBoxAdmissible w → ∀ i : Fin Nmat,
      ∀ᵐ z ∂domainMeasure Ω,
        cbp ≤ divXRayDual hΩb hdisj ⊤
          (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas
            (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
            ⊤ w i) z := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hI₀_nn : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E := hI₀_lb.mono fun _ h ↦ hcI.le.trans h
  obtain ⟨Mf, hMf⟩ := hf_bdd
  obtain ⟨Mg, hMg0, hMg⟩ := exists_uniform_bound_nonneg_alg hg_bdd
  obtain ⟨cD, hcD_pos, hcD⟩ := divXRayDual_pos_lower_bound hΩb hdisj
  let sMax : ℝ := (Nmat : ℝ) * Mg * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let Fmax : ℝ := ∫ E, I₀ E ∂energyMeasure Emin Emax
  let A : ℝ := Fmax / σ ^ 2
  let t₀ : ℝ := (-Mf) / σ ^ 2
  let y_lo : ℝ := cI * Real.exp (-sMax) * Real.exp (t₀ - Real.lambertW (A * Real.exp t₀))
  have hy_lo_pos : 0 < y_lo := by positivity
  rcases Nat.eq_zero_or_pos Nmat with rfl | hNpos
  · exact ⟨1, zero_lt_one, fun _ _ i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin Nmat)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    let cG : ℝ := Finset.inf' Finset.univ hne (fun i ↦ ∫ E, g i E ∂energyMeasure Emin Emax)
    have hcG_pos : 0 < cG := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hg_int_pos i
    have hcG_le : ∀ i : Fin Nmat, cG ≤ ∫ E, g i E ∂energyMeasure Emin Emax :=
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨(y_lo * cG) * cD, mul_pos (mul_pos hy_lo_pos hcG_pos) hcD_pos, fun {q} _ w hw i ↦ ?_⟩
    obtain ⟨Ci, hCi⟩ := hg_bdd i
    have hgi_int : Integrable (g i) (energyMeasure Emin Emax) :=
      integrable_g_of_bdd (hg_meas i) (hg_nonneg i) hCi
    have h_ae_ray : ∀ᵐ r ∂rayMeasure Ω ξ,
        y_lo * cG ≤ weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nn
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f ⟨Mf, hMf⟩ ⊤ w i r := by
      filter_upwards [coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g
        hI₀_meas hI₀_nn hI₀_int hg_meas hg_nonneg hg_bdd hσ f ⟨Mf, hMf⟩ ⊤ hw.isNonnegMaterial i,
        polyCTForwardRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nn hI₀_int g hg_meas
          hg_nonneg hw.isNonnegMaterial,
        ae_all_iff.mpr fun j ↦ ae_divXRay_le_diam_of_isBoxAdmissible hΩb hdisj hw j, hMf]
        with r hcoe hFb hDb hfr
      rw [hcoe, weightedOptimalPhotonCountRaw_eq_mul_exp, weightedExpectedIntensityRaw_def]
      have hInt_I : Integrable (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E)
          (energyMeasure Emin Emax) := by
        have hmeas_E :
            Measurable (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E) := by
          rw [show (fun E ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E) =
            fun E ↦ I₀ E * Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r) *
              g i E from funext fun _ ↦ by rw [expectedIntensityRaw_def]]
          exact (hI₀_meas.mul (Real.continuous_exp.measurable.comp
            ((Finset.measurable_sum Finset.univ fun j _ ↦
              (hg_meas j).mul measurable_const).neg))).mul (hg_meas i)
        refine (hI₀_int.mul_const (max Ci 0)).mono' hmeas_E.aestronglyMeasurable ?_
        filter_upwards [hI₀_nn, ae_all_iff.mpr hg_nonneg, hCi] with E hI0 hgn hCE
        rw [expectedIntensityRaw_def]
        have hsum0 : 0 ≤ ∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hgn j) (hDb j).1
        have hnn : 0 ≤ I₀ E * Real.exp (-∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r) *
            g i E := mul_nonneg (mul_nonneg hI0 (Real.exp_pos _).le) (hgn i)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum0)) hI0).trans_eq (mul_one _))
          (hCE.trans (le_max_left _ _)) (hgn i) hI0
      have hI_ge : cI * Real.exp (-sMax) * cG ≤
          ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∂energyMeasure Emin Emax := by
        calc cI * Real.exp (-sMax) * cG
            ≤ cI * Real.exp (-sMax) * ∫ E, g i E ∂energyMeasure Emin Emax :=
              mul_le_mul_of_nonneg_left (hcG_le i) (by positivity)
          _ = ∫ E, cI * Real.exp (-sMax) * g i E ∂energyMeasure Emin Emax :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E
                ∂energyMeasure Emin Emax := by
              refine integral_mono_ae (hgi_int.const_mul _) hInt_I ?_
              filter_upwards [hI₀_lb, ae_all_iff.mpr hMg, hg_nonneg i] with E hI hMgE hgi0
              rw [expectedIntensityRaw_def]
              have hsum_le : ∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r ≤ sMax := by
                calc ∑ j : Fin Nmat, g j E * divXRay hΩb hdisj q (w j) r
                    ≤ ∑ _j : Fin Nmat, Mg * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
                      Finset.sum_le_sum fun j _ ↦
                        mul_le_mul (hMgE j) (hDb j).2 (hDb j).1 hMg0
                  _ = sMax := by simp [sMax, mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hI (Real.exp_le_exp.mpr (neg_le_neg hsum_le)) (Real.exp_pos _).le
                  (hcI.le.trans hI)) hgi0
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      have hexp_eq :
          (f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) / σ ^ 2 =
            f r / σ ^ 2 -
              Real.lambertW ((polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r / σ ^ 2) *
                Real.exp (f r / σ ^ 2)) := by
        rw [optimalTotalPhotonCountRaw_def]; field_simp [hσ2.ne']
      have hexp_ge : Real.exp (t₀ - Real.lambertW (A * Real.exp t₀)) ≤
          Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) /
            σ ^ 2) := by
        rw [hexp_eq]
        exact exp_sub_lambertW_ge (div_nonneg hFb.1 hσ2.le)
          (div_le_div_of_nonneg_right hFb.2 hσ2.le)
          (div_le_div_of_nonneg_right (abs_le.mp hfr).1 hσ2.le)
      have hInt_nn : 0 ≤ ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E
          ∂energyMeasure Emin Emax := le_trans (by positivity) hI_ge
      calc y_lo * cG
          = (cI * Real.exp (-sMax) * cG) * Real.exp (t₀ - Real.lambertW (A * Real.exp t₀)) := by
            dsimp [y_lo]; ring
        _ ≤ (∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) * g i E ∂energyMeasure Emin Emax) *
              Real.exp ((f r - optimalTotalPhotonCountRaw hΩb hdisj Emin Emax I₀ g σ f w r) /
                σ ^ 2) := mul_le_mul hI_ge hexp_ge (Real.exp_pos _).le hInt_nn
    exact hcD _ (mul_nonneg hy_lo_pos.le hcG_pos.le) h_ae_ray

/-- Uniform $L^\infty(\Omega)$ upper bound on the backprojected weighted optimal photon count
$\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}} g_i\,\mathrm{d}E)$ over all
nonnegative material fields $\boldsymbol{w}$ and all material indices $i$, when $I_0$ is
integrable, $g_i$ are essentially bounded above, and $f$ is essentially bounded. -/
theorem exists_upper_bound_backprojWeightedY (Emin Emax : ℝ) (I₀ : ℝ → ℝ)
    (hI₀_meas : Measurable I₀) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
    {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) :
    ∃ Cbp : ℝ, 0 ≤ Cbp ∧ ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat),
      IsNonnegMaterial w → ∀ i : Fin Nmat,
      ∀ᵐ z ∂domainMeasure Ω,
        0 ≤ divXRayDual hΩb hdisj ⊤
          (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
            hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ w i) z ∧
        divXRayDual hΩb hdisj ⊤
          (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
            hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ w i) z ≤ Cbp := by
  obtain ⟨Mg, hMg0, hMg⟩ := exists_uniform_bound_nonneg_alg hg_bdd
  obtain ⟨Mf, hMf⟩ := hf_bdd
  let Mray : ℝ := (∫ E, I₀ E ∂energyMeasure Emin Emax) * Mg * Real.exp (Mf / σ ^ 2)
  have hMray0 : 0 ≤ Mray :=
    mul_nonneg (mul_nonneg (integral_nonneg_of_ae hI₀_nonneg) hMg0) (Real.exp_pos _).le
  refine ⟨‖divXRayDual hΩb hdisj ⊤‖ * Mray, mul_nonneg (norm_nonneg _) hMray0,
    fun {q} _ w hw i ↦ ?_⟩
  let hLp := weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
    hg_meas hg_nonneg hg_bdd hσ f ⟨Mf, hMf⟩ ⊤ w i
  have hbd_ray : ∀ᵐ r ∂rayMeasure Ω ξ, 0 ≤ hLp r ∧ hLp r ≤ Mray := by
    filter_upwards [coeFn_weightedOptimalPhotonCountLp_of_nonneg hΩb hdisj Emin Emax I₀ g
      hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f ⟨Mf, hMf⟩ ⊤ hw i,
      weightedOptimalPhotonCountRaw_bounds_ae hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg
        hI₀_int hg_meas hg_nonneg (hMg i) hσ hMf hw] with r hcoe hbd
    rw [hcoe]; exact hbd
  have hnorm_le : ‖hLp‖ ≤ Mray := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hMray0 ?_
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable hLp)]
    exact eLpNormEssSup_le_of_ae_bound (hbd_ray.mono fun _ hr ↦ by
      rw [Real.norm_of_nonneg hr.1]; exact hr.2)
  filter_upwards [divXRayDual_nonneg hΩb hdisj hLp (hbd_ray.mono fun _ h ↦ h.1),
    ae_abs_le_lpTop_norm (divXRayDual hΩb hdisj ⊤ hLp)] with z hnn habs
  refine ⟨hnn, (le_abs_self _).trans <| habs.trans <|
    (ContinuousLinearMap.le_opNorm _ hLp).trans <|
      mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)⟩

end Positivity

/-! ### 2. Algorithm 1: Damped Alternating Minimization with EM-Type Update -/

private lemma memLp_clampBox_comp {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ≥0∞} (u : Lp ℝ q (domainMeasure Ω)) :
    MemLp (fun z ↦ min 1 (max 0 (u z))) 2 (domainMeasure Ω) := by
  have := isFiniteMeasure_domainMeasure hΩb
  have haesm : AEStronglyMeasurable (fun z ↦ min (1 : ℝ) (max 0 (u z))) (domainMeasure Ω) :=
    aestronglyMeasurable_const.inf (aestronglyMeasurable_const.sup (Lp.aestronglyMeasurable u))
  refine (memLp_top_of_bound haesm 1 (Eventually.of_forall fun z ↦ ?_)).mono_exponent le_top
  rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
  exact min_le_left _ _

private def clampBox {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : MaterialDistributionLp Ω 2 Nmat) : MaterialDistributionLp Ω 2 Nmat :=
  fun i ↦ (memLp_clampBox_comp hΩb (w i)).toLp (fun z ↦ min 1 (max 0 (w i z)))

private lemma coeFn_clampBox {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    (clampBox hΩb w i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun z ↦ min 1 (max 0 (w i z)) :=
  MemLp.coeFn_toLp (memLp_clampBox_comp hΩb (w i))

private lemma isBoxAdmissible_clampBox {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (w : MaterialDistributionLp Ω 2 Nmat) :
    IsBoxAdmissible (clampBox hΩb w) := by
  rw [isBoxAdmissible_def]
  intro i
  filter_upwards [coeFn_clampBox hΩb w i] with z hz
  rw [hz]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma clampBox_eq_self_of_isBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w) :
    clampBox hΩb w = w := by
  funext i; ext1
  filter_upwards [coeFn_clampBox hΩb w i, (isBoxAdmissible_def w).mp hw i] with z hcoe hbox
  rw [hcoe, max_eq_right hbox.1, min_eq_right hbox.2]

section BackprojWeight

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
  (hI₀_meas : Measurable I₀)
  (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
  (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
  (hg_meas : ∀ i, Measurable (g i))
  (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
  (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)

/-- Backprojected energy-weighted expected intensity
$\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w}) g_i\,\mathrm{d}E)
\in L^\infty(\Omega)$. -/
def backprojWeightedI {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (i : Fin Nmat) : Lp ℝ ⊤ (domainMeasure Ω) :=
  divXRayDual hΩb hdisj ⊤
    (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
      hg_meas hg_nonneg hg_bdd ⊤ w i)

/-- Definitional unfolding of `backprojWeightedI`. -/
theorem backprojWeightedI_def {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat)
    (i : Fin Nmat) :
    backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
        hg_bdd w i =
      divXRayDual hΩb hdisj ⊤
        (weightedExpectedIntensityLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
          hg_meas hg_nonneg hg_bdd ⊤ w i) := by rfl

/-- Backprojected energy-weighted optimal photon count
$\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} y_{\boldsymbol{w}} g_i\,\mathrm{d}E)
\in L^\infty(\Omega)$. -/
def backprojWeightedY {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    Lp ℝ ⊤ (domainMeasure Ω) :=
  divXRayDual hΩb hdisj ⊤
    (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
      hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ w i)

/-- Definitional unfolding of `backprojWeightedY`. -/
theorem backprojWeightedY_def {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) (i : Fin Nmat) :
    backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
        hg_bdd hσ f hf_bdd w i =
      divXRayDual hΩb hdisj ⊤
        (weightedOptimalPhotonCountLp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int
          hg_meas hg_nonneg hg_bdd hσ f hf_bdd ⊤ w i) := by rfl

private lemma aestronglyMeasurable_div_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x / g x) μ :=
  (hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable

private lemma memLp_emStepWeightRaw {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α ε ω : ℝ} (hα : 0 < α) (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    MemLp (fun z ↦
      backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
        hg_bdd hσ f hf_bdd (clampBox hΩb w) i z /
        (ω * α * (clampBox hΩb w i z + ε))) ⊤ (domainMeasure Ω) := by
  let wc := clampBox hΩb w
  let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
    hg_nonneg hg_bdd hσ f hf_bdd wc i
  have haesm : AEStronglyMeasurable
      (fun z ↦ B z / (ω * α * (wc i z + ε))) (domainMeasure Ω) :=
    aestronglyMeasurable_div_real (Lp.aestronglyMeasurable B)
      (((Lp.aestronglyMeasurable (wc i)).add aestronglyMeasurable_const).const_mul (ω * α))
  refine memLp_top_of_bound haesm (‖B‖ / (ω * α * ε)) ?_
  filter_upwards [ae_abs_le_lpTop_norm B,
    (isBoxAdmissible_def wc).mp (isBoxAdmissible_clampBox hΩb w) i] with z hBz hbox
  have hden_ge : ω * α * ε ≤ ω * α * (wc i z + ε) :=
    mul_le_mul_of_nonneg_left (by linarith [hbox.1]) (mul_pos hω hα).le
  have hden_pos : 0 < ω * α * (wc i z + ε) := lt_of_lt_of_le (by positivity) hden_ge
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc |B z| / (ω * α * (wc i z + ε))
      ≤ ‖B‖ / (ω * α * (wc i z + ε)) := div_le_div_of_nonneg_right hBz hden_pos.le
    _ ≤ ‖B‖ / (ω * α * ε) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_ge

/-- Weighted ROF step weight
$r_i^k = \frac{\mathscr{D}^*(\int_{E_{\min}}^{E_{\max}} y^k g_i\,\mathrm{d}E)}
  {\omega \alpha (w_i + \varepsilon)} \in L^\infty(\Omega)$ from `\eqref{eqn:stepW}`
(clamping $\boldsymbol{w}$ to $[0, 1]^{N_{\mathrm{mat}}}$ outside box-admissible fields). -/
def emStepWeight {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α ε ω : ℝ} (hα : 0 < α) (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) : Lp ℝ ⊤ (domainMeasure Ω) :=
  (memLp_emStepWeightRaw hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
    hg_bdd hσ f hf_bdd hα hε hω w i).toLp _

/-- Almost-everywhere formula for `emStepWeight` on box-admissible material fields. -/
theorem coeFn_emStepWeight_of_isBoxAdmissible {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α ε ω : ℝ} (hα : 0 < α) (hε : 0 < ε) (hω : 0 < ω)
    {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    (emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
      hg_bdd hσ f hf_bdd hα hε hω w i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun z ↦ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
        hg_nonneg hg_bdd hσ f hf_bdd w i z / (ω * α * (w i z + ε)) := by
  rw [emStepWeight]
  have hcl := clampBox_eq_self_of_isBoxAdmissible hΩb hw
  filter_upwards [MemLp.coeFn_toLp (memLp_emStepWeightRaw hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w i)] with z hcoe
  rw [hcoe, hcl]

private lemma ae_ge_emStepWeight_clamp {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α ε ω cbp : ℝ} (hα : 0 < α) (hε : 0 < ε) (hω : 0 < ω) (hcbp : 0 < cbp)
    (w : MaterialDistributionLp Ω 2 Nmat)
    (hB_lb : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
      cbp ≤ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
        hg_nonneg hg_bdd hσ f hf_bdd (clampBox hΩb w) i z) (i : Fin Nmat) :
    ∀ᵐ z ∂domainMeasure Ω,
      cbp / (ω * α * (1 + ε)) ≤
        emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd hα hε hω w i z := by
  let wc := clampBox hΩb w
  filter_upwards [MemLp.coeFn_toLp (memLp_emStepWeightRaw hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_nonneg hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w i),
    (isBoxAdmissible_def wc).mp (isBoxAdmissible_clampBox hΩb w) i, hB_lb i] with z hcoe hbox hBlb
  rw [emStepWeight, hcoe]
  have hden_pos : 0 < ω * α * (wc i z + ε) := mul_pos (mul_pos hω hα) (by linarith [hbox.1])
  have hden_le : ω * α * (wc i z + ε) ≤ ω * α * (1 + ε) :=
    mul_le_mul_of_nonneg_left (by linarith [hbox.2]) (mul_pos hω hα).le
  calc cbp / (ω * α * (1 + ε))
      ≤ cbp / (ω * α * (wc i z + ε)) := div_le_div_of_nonneg_left hcbp.le hden_pos hden_le
    _ ≤ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
          hg_nonneg hg_bdd hσ f hf_bdd wc i z / (ω * α * (wc i z + ε)) :=
        div_le_div_of_nonneg_right hBlb hden_pos.le

/-- Uniform positive lower bound on `emStepWeight` for box-admissible $\boldsymbol{w}$. -/
theorem ae_ge_emStepWeight {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α ε ω cbp : ℝ} (hα : 0 < α) (hε : 0 < ε) (hω : 0 < ω) (hcbp : 0 < cbp)
    {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w)
    (hB_lb : ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω,
      cbp ≤ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas
        hg_nonneg hg_bdd hσ f hf_bdd w i z) (i : Fin Nmat) :
    ∀ᵐ z ∂domainMeasure Ω,
      cbp / (ω * α * (1 + ε)) ≤
        emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
          hg_bdd hσ f hf_bdd hα hε hω w i z :=
  ae_ge_emStepWeight_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_nonneg hI₀_int hg_meas hg_nonneg
    hg_bdd hσ f hf_bdd hα hε hω hcbp w
    (by simpa only [clampBox_eq_self_of_isBoxAdmissible hΩb hw] using hB_lb) i

end BackprojWeight

section AlgorithmStep

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
  (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
  (hI₀_meas : Measurable I₀)
  (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
  (hg_meas : ∀ i, Measurable (g i))
  (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
  (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C)
  {cI : ℝ} (hcI : 0 < cI) (hI₀_lb : ∀ᵐ E ∂energyMeasure Emin Emax, cI ≤ I₀ E)
  (hg_int_pos : ∀ i, 0 < ∫ E, g i E ∂energyMeasure Emin Emax)

include hg_int_pos

private lemma exists_cbp_clamp {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf) :
    ∃ cbp : ℝ, 0 < cbp ∧ ∀ (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat),
      ∀ᵐ z ∂domainMeasure Ω,
        cbp ≤ backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
          (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
          (clampBox hΩb w) i z := by
  obtain ⟨cbp, hcbp, hle⟩ := exists_pos_lower_bound_backprojWeightedY hΩb hdisj Emin Emax I₀
    hI₀_meas hI₀_int hcI hI₀_lb g hg_meas hg_nonneg hg_bdd hg_int_pos hσ f hf_bdd
  exact ⟨cbp, hcbp, fun w i ↦ hle (clampBox hΩb w) (isBoxAdmissible_clampBox hΩb w) i⟩

private lemma memLp_emStepTargetRaw {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (β ε ω : ℝ) (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    MemLp (fun z ↦
      let wc := clampBox hΩb w
      let A := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd wc i
      let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd wc i
      (1 - ω) * wc i z + ω *
        ((wc i z + ε) * (A z / B z) - ε +
          β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z)) 2 (domainMeasure Ω) := by
  have := isFiniteMeasure_domainMeasure hΩb
  obtain ⟨cbp, hcbp, hB_lb⟩ := exists_cbp_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
    hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd
  let wc := clampBox hΩb w
  let A := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas
    (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd wc i
  let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
    (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd wc i
  have hwc_m := Lp.aestronglyMeasurable (wc i)
  have hA_m := Lp.aestronglyMeasurable A
  have hB_m := Lp.aestronglyMeasurable B
  have haesm : AEStronglyMeasurable (fun z ↦
      (1 - ω) * wc i z + ω *
        ((wc i z + ε) * (A z / B z) - ε +
          β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z)) (domainMeasure Ω) :=
    (hwc_m.const_mul (1 - ω)).add
      (((((hwc_m.add aestronglyMeasurable_const).mul
          (aestronglyMeasurable_div_real hA_m hB_m)).sub
        aestronglyMeasurable_const).add
        (aestronglyMeasurable_div_real
          (((hwc_m.add aestronglyMeasurable_const).const_mul β).mul
            (hwc_m.sub aestronglyMeasurable_const)) hB_m)).const_mul ω)
  let M : ℝ := |1 - ω| + |ω| * ((1 + |ε|) * (‖A‖ / cbp) + |ε| +
    |β| * (1 + |ε|) * (1 + |(Nmat : ℝ)⁻¹|) / cbp)
  refine (memLp_top_of_bound haesm M ?_).mono_exponent le_top
  filter_upwards [(isBoxAdmissible_def wc).mp (isBoxAdmissible_clampBox hΩb w) i,
    ae_abs_le_lpTop_norm A, hB_lb w i] with z hbox hAz hBz
  have hBpos : 0 < B z := lt_of_lt_of_le hcbp hBz
  have hwc_abs : |wc i z| ≤ 1 := by rw [abs_of_nonneg hbox.1]; exact hbox.2
  have hadd_abs : |wc i z + ε| ≤ 1 + |ε| := (abs_add_le _ _).trans (by linarith)
  have hsub_abs : |wc i z - (Nmat : ℝ)⁻¹| ≤ 1 + |(Nmat : ℝ)⁻¹| :=
    (abs_sub _ _).trans (by linarith)
  have hAB : |A z / B z| ≤ ‖A‖ / cbp := by
    rw [abs_div, abs_of_pos hBpos]
    exact (div_le_div_of_nonneg_right hAz hBpos.le).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hcbp hBz)
  have hterm1 : |(wc i z + ε) * (A z / B z)| ≤ (1 + |ε|) * (‖A‖ / cbp) := by
    rw [abs_mul]; exact mul_le_mul hadd_abs hAB (abs_nonneg _) (by positivity)
  have hterm2 : |β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z| ≤
      |β| * (1 + |ε|) * (1 + |(Nmat : ℝ)⁻¹|) / cbp := by
    rw [abs_div, abs_of_pos hBpos, abs_mul, abs_mul]
    have hnum : |β| * |wc i z + ε| * |wc i z - (Nmat : ℝ)⁻¹| ≤
        |β| * (1 + |ε|) * (1 + |(Nmat : ℝ)⁻¹|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hadd_abs (abs_nonneg _)) hsub_abs (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (by positivity))
    exact (div_le_div_of_nonneg_right hnum hBpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hcbp hBz)
  have hinner : |(wc i z + ε) * (A z / B z) - ε +
      β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z| ≤
      (1 + |ε|) * (‖A‖ / cbp) + |ε| + |β| * (1 + |ε|) * (1 + |(Nmat : ℝ)⁻¹|) / cbp := by
    linarith [abs_add_le ((wc i z + ε) * (A z / B z) - ε)
      (β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z),
      abs_sub ((wc i z + ε) * (A z / B z)) ε]
  rw [Real.norm_eq_abs]
  calc |(1 - ω) * wc i z + ω *
          ((wc i z + ε) * (A z / B z) - ε + β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z)|
      ≤ |(1 - ω) * wc i z| + |ω *
          ((wc i z + ε) * (A z / B z) - ε + β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z)| :=
          abs_add_le _ _
    _ = |1 - ω| * |wc i z| + |ω| *
          |(wc i z + ε) * (A z / B z) - ε + β * (wc i z + ε) * (wc i z - (Nmat : ℝ)⁻¹) / B z| :=
          by rw [abs_mul, abs_mul]
    _ ≤ |1 - ω| * 1 + |ω| *
          ((1 + |ε|) * (‖A‖ / cbp) + |ε| + |β| * (1 + |ε|) * (1 + |(Nmat : ℝ)⁻¹|) / cbp) :=
          add_le_add (mul_le_mul_of_nonneg_left hwc_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hinner (abs_nonneg _))
    _ = M := by simp [M]

/-- Weighted ROF step target $v_i^k \in L^2(\Omega)$ from `\eqref{eqn:stepWEM}` and
`\eqref{eqn:stepW}` (clamping $\boldsymbol{w}$ to $[0, 1]^{N_{\mathrm{mat}}}$ outside
box-admissible fields). -/
def emStepTarget {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (β ε ω : ℝ) (w : MaterialDistributionLp Ω 2 Nmat) : MaterialDistributionLp Ω 2 Nmat :=
  fun i ↦ (memLp_emStepTargetRaw hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
    hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd β ε ω w i).toLp _

/-- Almost-everywhere formula for `emStepTarget` on box-admissible material fields, matching
`\eqref{eqn:stepWEM}` and `\eqref{eqn:stepW}`. -/
theorem coeFn_emStepTarget_of_isBoxAdmissible {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    (β ε ω : ℝ) {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd β ε ω w i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun z ↦
        let A := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas
          (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd w i z
        let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
          (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd w i z
        (1 - ω) * w i z + ω *
          (((w i z + ε) * (A / B) - ε) +
            β * (w i z + ε) * (w i z - (Nmat : ℝ)⁻¹) / B) := by
  rw [emStepTarget]
  have hcl := clampBox_eq_self_of_isBoxAdmissible hΩb hw
  filter_upwards [MemLp.coeFn_toLp (memLp_emStepTargetRaw hΩb hdisj Emin Emax I₀ g hI₀_meas
    hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd β ε ω w i)] with z hcoe
  rw [hcoe]; dsimp only; rw [hcl]

/-- **Algorithm 1 material update** (`\eqref{eqn:stepW}`): given $\boldsymbol{w}^{k-1} \in
(L^2(\Omega))^{N_{\mathrm{mat}}}$ and damping $\omega > 0$, returns the unique minimizer
$\boldsymbol{w}^k$ of the weighted ROF subproblem on the probability simplex. -/
def emStepW [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) : MaterialDistributionLp Ω 2 Nmat :=
  let hcbp := exists_cbp_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd
  weightedROFMinimizer hΩb
    (r := emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
      hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w)
    (rmin := hcbp.choose / (ω * α * (1 + ε)))
    (div_pos hcbp.choose_spec.1 (mul_pos (mul_pos hω hα) (by linarith)))
    (fun i ↦ ae_ge_emStepWeight_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
      hα hε hω hcbp.choose_spec.1 w (hcbp.choose_spec.2 w) i)
    (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd β ε ω w)

/-- Optimality of `emStepW` for the weighted ROF subproblem `\eqref{eqn:stepW}`. -/
theorem emStepW_isMinimizer [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w u : MaterialDistributionLp Ω 2 Nmat) :
    weightedROFObj hΩb
        (emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w)
        (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
          hg_int_pos hσ f hf_bdd β ε ω w)
        (emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
          hg_int_pos hσ f hf_bdd hα β hε hω w) ≤
      weightedROFObj hΩb
        (emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
          hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w)
        (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
          hg_int_pos hσ f hf_bdd β ε ω w) u :=
  weightedROFMinimizer_le ..

/-- `emStepW` always outputs a simplex-admissible material field. -/
theorem emStepW_isSimplexAdmissible [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) :
    IsSimplexAdmissible (emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w) :=
  weightedROFMinimizer_isSimplexAdmissible ..

/-- Every component of `emStepW` belongs to $\mathrm{BV}(\Omega)$. -/
theorem emStepW_memBV [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) (i : Fin Nmat) :
    TauCeti.MemBV volume Ω (emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg
      hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w i) :=
  weightedROFMinimizer_memBV (i := i) ..

/-- `regR1L2` is always finite at `emStepW`. -/
theorem regR1L2_emStepW_lt_top [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) :
    regR1L2 hΩb (emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
      hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w) < ⊤ :=
  (regR1L2_lt_top_iff hΩb _).mpr
    ⟨emStepW_isSimplexAdmissible .., fun i ↦ emStepW_memBV (i := i) ..⟩

/-- Canonical $L^2$-subgradient $\boldsymbol{p}^k \in \partial R_1(\boldsymbol{w}^k)$ associated
with the Algorithm 1 material update `emStepW`. -/
def emStepSubgrad [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) : MaterialDistributionLp Ω 2 Nmat :=
  let hcbp := exists_cbp_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd
  weightedROFSubgrad hΩb
    (r := emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
      hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w)
    (rmin := hcbp.choose / (ω * α * (1 + ε)))
    (div_pos hcbp.choose_spec.1 (mul_pos (mul_pos hω hα) (by linarith)))
    (fun i ↦ ae_ge_emStepWeight_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
      hα hε hω hcbp.choose_spec.1 w (hcbp.choose_spec.2 w) i)
    (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd β ε ω w)

/-- `emStepSubgrad` belongs to the $L^2$-subdifferential $\partial R_1$ at `emStepW`. -/
theorem isSubgradientR1L2_emStepW [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    (w : MaterialDistributionLp Ω 2 Nmat) :
    IsSubgradientR1L2 hΩb
      (emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ f hf_bdd hα β hε hω w)
      (emStepSubgrad hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ f hf_bdd hα β hε hω w) :=
  isSubgradientR1L2_weightedROFMinimizer ..

/-- Rearranged optimality condition (Step 2 of Theorem 3.8): for box-admissible $\boldsymbol{w}$,
$$p_i = -\frac{\mathscr{D}^*(\int y_{\boldsymbol{w}} g_i)(w'_i - w_i)}
    {\alpha \omega (w_i + \varepsilon)}
  + \frac{1}{\alpha}\bigl(\mathscr{D}^*(\int \mathscr{I}(\boldsymbol{w}) g_i)
  - \mathscr{D}^*(\int y_{\boldsymbol{w}} g_i)\bigr)
  + \frac{\beta}{\alpha}(w_i - N_{\mathrm{mat}}^{-1})$$
almost everywhere on $\Omega$. -/
theorem coeFn_emStepSubgrad_rearranged [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    ∀ᵐ z ∂domainMeasure Ω,
      let w' := emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
        hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w
      let p := emStepSubgrad hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
        hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w
      let A := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd w i z
      let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd w i z
      p i z = -(B * (w' i z - w i z) / (α * ω * (w i z + ε))) +
        (1 / α) * (A - B) + (β / α) * (w i z - (Nmat : ℝ)⁻¹) := by
  have hcbp := exists_cbp_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd
    hcI hI₀_lb hg_int_pos hσ f hf_bdd
  have hcl := clampBox_eq_self_of_isBoxAdmissible hΩb hw
  have hB_pos : ∀ᵐ z ∂domainMeasure Ω,
      0 < backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd w i z :=
    (hcbp.choose_spec.2 w i).mono fun _ hz ↦ by
      rw [hcl] at hz; exact lt_of_lt_of_le hcbp.choose_spec.1 hz
  have hsubg := coeFn_weightedROFSubgrad hΩb
    (r := emStepWeight hΩb hdisj Emin Emax I₀ g hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
      hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd hα hε hω w)
    (rmin := hcbp.choose / (ω * α * (1 + ε)))
    (div_pos hcbp.choose_spec.1 (mul_pos (mul_pos hω hα) (by linarith)))
    (fun j ↦ ae_ge_emStepWeight_clamp hΩb hdisj Emin Emax I₀ g hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
      hα hε hω hcbp.choose_spec.1 w (hcbp.choose_spec.2 w) j)
    (emStepTarget hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd β ε ω w) i
  filter_upwards [hsubg,
    coeFn_emStepWeight_of_isBoxAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd
      hα hε hω hw i,
    coeFn_emStepTarget_of_isBoxAdmissible hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd β ε ω hw i,
    (isBoxAdmissible_def w).mp hw i, hB_pos] with z hp hr hv hbox hBz
  dsimp only [emStepSubgrad, emStepW] at hp ⊢
  rw [hp, hr, hv]
  dsimp only
  have hwe : w i z + ε ≠ 0 := by linarith [hbox.1]
  have hBne : backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd w i z ≠
      0 := hBz.ne'
  field_simp [hα.ne', hω.ne', hwe, hBne]
  ring

/-- **Simplified optimality condition `\eqref{eqn:ocSimplified}`**: for box-admissible
$\boldsymbol{w}$,
$$\frac{\mathscr{D}^*(\int y_{\boldsymbol{w}} g_i)(w'_i - w_i)}{\omega (w_i + \varepsilon)}
  - \bigl(\mathscr{D}^*(\int \mathscr{I}(\boldsymbol{w}) g_i)
  - \mathscr{D}^*(\int y_{\boldsymbol{w}} g_i)\bigr)
  + \alpha p_i - \beta (w_i - N_{\mathrm{mat}}^{-1}) = 0$$
almost everywhere on $\Omega$. -/
theorem coeFn_emStepSubgrad_simplified [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε ω : ℝ} (hε : 0 < ε) (hω : 0 < ω)
    {w : MaterialDistributionLp Ω 2 Nmat} (hw : IsBoxAdmissible w) (i : Fin Nmat) :
    ∀ᵐ z ∂domainMeasure Ω,
      let w' := emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
        hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w
      let p := emStepSubgrad hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI
        hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω w
      let A := backprojWeightedI hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd w i z
      let B := backprojWeightedY hΩb hdisj Emin Emax I₀ g hI₀_meas
        (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int hg_meas hg_nonneg hg_bdd hσ f hf_bdd w i z
      B * (w' i z - w i z) / (ω * (w i z + ε)) - (A - B) + α * p i z -
        β * (w i z - (Nmat : ℝ)⁻¹) = 0 := by
  filter_upwards [coeFn_emStepSubgrad_rearranged hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int
    hg_meas hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε hω hw i,
    (isBoxAdmissible_def w).mp hw i] with z hre hbox
  dsimp only at hre ⊢
  rw [hre]
  have hwe : w i z + ε ≠ 0 := by linarith [hbox.1]
  field_simp [hα.ne', hω.ne', hwe]
  ring

/-- Recursive material iterate sequence $\boldsymbol{w}^k$ produced by Algorithm 1. -/
def dampedEMWSeq [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (w₀ : MaterialDistributionLp Ω 2 Nmat) : ℕ → MaterialDistributionLp Ω 2 Nmat
  | 0 => w₀
  | k + 1 => emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε (hω (k + 1))
      (dampedEMWSeq hσ f hf_bdd hα β hε ω hω w₀ k)

/-- Recursive photon-count iterate sequence $y^k$ produced by Algorithm 1: $y^0 = y_0$ and
$y^{k+1} = y_{\boldsymbol{w}^k}$. -/
def dampedEMYSeq [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w₀ : MaterialDistributionLp Ω 2 Nmat) : ℕ → Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)
  | 0 => y₀
  | k + 1 => optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas
      (hI₀_lb.mono fun _ h ↦ hcI.le.trans h) hI₀_int g hg_meas hg_nonneg hσ f
      (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k)

/-- Paired iterate sequence $(y^k, \boldsymbol{w}^k)$ produced by Algorithm 1. -/
def dampedEMIterates [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w₀ : MaterialDistributionLp Ω 2 Nmat) (k : ℕ) :
    Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) × MaterialDistributionLp Ω 2 Nmat :=
  (dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
    hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ k,
   dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
    hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k)

/-- Definitional unfolding of `dampedEMIterates`. -/
theorem dampedEMIterates_def [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w₀ : MaterialDistributionLp Ω 2 Nmat) (k : ℕ) :
    dampedEMIterates hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ k =
    (dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ k,
     dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k) := by rfl

/-- Step-zero identity for `dampedEMWSeq`. -/
@[simp]
theorem dampedEMWSeq_zero [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (w₀ : MaterialDistributionLp Ω 2 Nmat) :
    dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ 0 = w₀ := by rfl

/-- Step-successor identity for `dampedEMWSeq`. -/
@[simp]
theorem dampedEMWSeq_succ [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (w₀ : MaterialDistributionLp Ω 2 Nmat) (k : ℕ) :
    dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ (k + 1) =
    emStepW hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε (hω (k + 1))
      (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k) := by rfl

/-- Step-zero identity for `dampedEMYSeq`. -/
@[simp]
theorem dampedEMYSeq_zero [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w₀ : MaterialDistributionLp Ω 2 Nmat) :
    dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ 0 = y₀ := by rfl

/-- Step-successor identity for `dampedEMYSeq`. -/
@[simp]
theorem dampedEMYSeq_succ [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    (y₀ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    (w₀ : MaterialDistributionLp Ω 2 Nmat) (k : ℕ) :
    dampedEMYSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
      hg_int_pos hσ f hf_bdd hα β hε ω hω y₀ w₀ (k + 1) =
    optimalPhotonCount hΩb hdisj Emin Emax I₀ hI₀_meas (hI₀_lb.mono fun _ h ↦ hcI.le.trans h)
      hI₀_int g hg_meas hg_nonneg hσ f
      (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas hg_nonneg hg_bdd hcI hI₀_lb
        hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k) := by rfl

/-- Every iterate `dampedEMWSeq ... k` is simplex-admissible once `w₀` is simplex-admissible. -/
theorem dampedEMWSeq_isSimplexAdmissible [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    {w₀ : MaterialDistributionLp Ω 2 Nmat} (hw₀ : IsSimplexAdmissible w₀) :
    ∀ k : ℕ, IsSimplexAdmissible (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k)
  | 0 => hw₀
  | _ + 1 => emStepW_isSimplexAdmissible ..

/-- Every iterate `dampedEMWSeq ... k` has finite `regR1L2` once `regR1L2 hΩb w₀ < ⊤`. -/
theorem regR1L2_dampedEMWSeq_lt_top [NeZero Nmat] {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (rayMeasure Ω ξ)) (hf_bdd : ∃ Mf : ℝ, ∀ᵐ r ∂rayMeasure Ω ξ, |f r| ≤ Mf)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ω : ℕ → ℝ) (hω : ∀ k, 0 < ω k)
    {w₀ : MaterialDistributionLp Ω 2 Nmat} (hw₀ : regR1L2 hΩb w₀ < ⊤) :
    ∀ k : ℕ, regR1L2 hΩb (dampedEMWSeq hΩb hdisj Emin Emax I₀ g hI₀_meas hI₀_int hg_meas
      hg_nonneg hg_bdd hcI hI₀_lb hg_int_pos hσ f hf_bdd hα β hε ω hω w₀ k) < ⊤
  | 0 => hw₀
  | _ + 1 => regR1L2_emStepW_lt_top ..

end AlgorithmStep

end Papers.arxiv_2206_02908
