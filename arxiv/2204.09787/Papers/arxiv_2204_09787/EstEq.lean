module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Operators

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Three-Step Observation Measures and Estimating Equations

This module formalizes the three-step observation density properties (`obsTripleMix`,
`obsTripleMeasure`), the deterministic-policy estimating equation (`lemma_esteq_det`), the
general and true-parameter estimating equations (`lemma_esteq_g`, `lemma_esteq`), and the
adjoint fixed-point / $L^1$ bound lemma (`lemma_vop`) from Cai, Yang, and Wang
(`arXiv:2204.09787v1`).

## Main declarations

* `Papers.arxiv_2204_09787.EpisodicPOMDP.obsTripleMeasure`: three-step interventional
  observation probability measure on $\mathcal{O}^3$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_esteq_g`,
  `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_esteq`: Lemmas `esteq-lemma-g` and
  `esteq-lemma` establishing $\mathbb{E}_{X \sim \rho^{\theta, \overline{\pi}}_{h, a, a'}}[
  (\mathbb{F}^\theta_{h, a'} f - f)(X)] = 0$.
* `Papers.arxiv_2204_09787.EpisodicPOMDP.lemma_vop`: Lemma `vop-lemma` showing
  $\|\mathbb{V}^\theta_{h, a'} \rho^{\theta, \overline{\pi}}_{h, a, a'} -
  \rho^{\theta, \overline{\pi}}_{h, a, a'}\|_1 = 0$ and $\|\mathbb{V}^\theta_{h, a'}\|_{1 \to 1}
  \le \gamma$.

## Source correspondence

* `body.tex` §3.2 (, Lemma `\ref{esteq-lemma}`).
* `appendix.tex` §C.3 (Lemma `\ref{esteq-lemma-g}` and proof) and §E.2–E.3 (Lemma
  `\ref{vop-lemma}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Finset Set
open scoped ENNReal

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

section EstEq

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}

/-! ### Three-Step Observation Measures and Basic Properties -/

private lemma convexHull_range_subset_span {X ι : Type*} (φ : ι → X → ℝ) :
    convexHull ℝ (Set.range φ) ⊆ (Submodule.span ℝ (Set.range φ) : Set (X → ℝ)) :=
  convexHull_min (fun _ hx ↦ Submodule.subset_span hx) (Submodule.span ℝ (Set.range φ)).convex

lemma obsTripleMix_mem_span (A1 : M.HasLinearApprox ds do_)
    {θ : Θ} {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    M.obsTripleMix θ πbar h a a' ∈ Submodule.span ℝ (Set.range A1.φ) := by
  have hmem := A1.obsTriple_mem_hull
  rw [M.obsTripleDensitySet_def] at hmem
  exact convexHull_range_subset_span A1.φ (hmem ⟨h, θ, a, a', πbar, h2, hle, rfl⟩)

lemma measurable_obsTripleMix (A1 : M.HasLinearApprox ds do_)
    {θ : Θ} {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    Measurable (M.obsTripleMix θ πbar h a a') := by
  refine Submodule.span_induction ?_ measurable_zero (fun _ _ _ _ hx hy ↦ hx.add hy)
    (fun c _ _ hx ↦ hx.const_mul c) (M.obsTripleMix_mem_span A1 h2 hle a a' πbar)
  rintro _ ⟨i, rfl⟩
  exact A1.measurable_φ i

lemma integrable_obsTripleMix (A1 : M.HasLinearApprox ds do_)
    {θ : Θ} {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    Integrable (M.obsTripleMix θ πbar h a a') M.muO3 := by
  refine Submodule.span_induction ?_ (integrable_zero _ ℝ M.muO3)
    (fun _ _ _ _ hx hy ↦ hx.add hy) (fun c _ _ hx ↦ hx.smul c)
    (M.obsTripleMix_mem_span A1 h2 hle a a' πbar)
  rintro _ ⟨i, rfl⟩
  rw [M.muO3_def]
  exact integrable_of_integral_eq_one (A1.φ_integral i)

private lemma stateMarginalDet_nonneg (θ : Θ) (π : DetPolicy O A) :
    ∀ (n : ℕ) (s : S), 0 ≤ M.stateMarginalDet θ π n s
  | 0, s => by rw [M.stateMarginalDet_zero]; exact M.init_nonneg s
  | 1, s => by rw [M.stateMarginalDet_one]; exact M.init_nonneg s
  | h + 2, s' => by
    rw [M.stateMarginalDet_succ_succ]
    refine integral_nonneg fun τs ↦ mul_nonneg ?_ (M.trans_nonneg θ (h + 1) s' _ _)
    rw [M.trajJointDensity_def]
    exact M.trajJointDensityDo_nonneg θ π (fun _ ↦ none) τs

private lemma obsTripleDet_nonneg (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A)
    (x : O × O × O) : 0 ≤ M.obsTripleDet θ π h a a' x := by
  rw [M.obsTripleDet_apply]
  refine integral_nonneg fun s₀ ↦ mul_nonneg
    (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀) (M.emit_nonneg θ (h - 1) x.1 s₀))
    (integral_nonneg fun s₁ ↦ mul_nonneg
      (mul_nonneg (M.trans_nonneg θ (h - 1) s₁ s₀ a) (M.emit_nonneg θ h x.2.1 s₁))
      (integral_nonneg fun s₂ ↦
        mul_nonneg (M.trans_nonneg θ h s₂ s₁ a') (M.emit_nonneg θ (h + 1) x.2.2 s₂)))

lemma obsTripleMix_nonneg (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (a a' : A)
    (x : O × O × O) : 0 ≤ M.obsTripleMix θ πbar h a a' x := by
  rw [M.obsTripleMix_apply]
  exact tsum_nonneg fun π ↦ mul_nonneg ENNReal.toReal_nonneg (M.obsTripleDet_nonneg θ π h a a' x)

/-- Three-step observation probability measure
$\mathbb{P}_{\theta, \overline{\pi}}(\mathbf{o}_{h-1:h+1} = \cdot \mid \mathrm{do}(\mathbf{a}_{h-1}
= a, \mathbf{a}_h = a'))$ on $\mathcal{O}^3$. -/
def obsTripleMeasure (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (a a' : A) :
    Measure (O × O × O) :=
  M.muO3.withDensity (fun x ↦ ENNReal.ofReal (M.obsTripleMix θ πbar h a a' x))

lemma obsTripleMeasure_def (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (a a' : A) :
    M.obsTripleMeasure θ πbar h a a' =
      M.muO3.withDensity (fun x ↦ ENNReal.ofReal (M.obsTripleMix θ πbar h a a' x)) := by rfl

/-- Total integral of `obsTripleMix` equals `1` (provided `2 ≤ h ≤ M.H` and Assumption 1). -/
lemma integral_obsTripleMix (A1 : M.HasLinearApprox ds do_)
    {θ : Θ} {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    ∫ x, M.obsTripleMix θ πbar h a a' x ∂M.muO3 = 1 := by
  have hmem := A1.obsTriple_mem_hull
  rw [M.obsTripleDensitySet_def] at hmem
  refine convexHull_min (s := Set.range A1.φ)
    (t := {g : O × O × O → ℝ | Integrable g M.muO3 ∧ ∫ x, g x ∂M.muO3 = 1}) ?_ ?_
    (hmem ⟨h, θ, a, a', πbar, h2, hle, rfl⟩) |>.2
  · rintro _ ⟨i, rfl⟩
    have hφ : ∫ x, A1.φ i x ∂M.muO3 = 1 := by rw [M.muO3_def]; exact A1.φ_integral i
    exact ⟨integrable_of_integral_eq_one hφ, hφ⟩
  · intro g₁ ⟨hg1_int, hg1_eq⟩ g₂ ⟨hg2_int, hg2_eq⟩ a₁ b₁ _ _ hab
    refine ⟨(hg1_int.smul a₁).add (hg2_int.smul b₁), ?_⟩
    have heq : (fun x ↦ (a₁ • g₁ + b₁ • g₂) x) = fun x ↦ a₁ * g₁ x + b₁ * g₂ x := rfl
    rw [heq, integral_add (hg1_int.const_mul a₁) (hg2_int.const_mul b₁),
      integral_const_mul, integral_const_mul, hg1_eq, hg2_eq, mul_one, mul_one, hab]

lemma isProbabilityMeasure_obsTripleMeasure (A1 : M.HasLinearApprox ds do_)
    {θ : Θ} {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    IsProbabilityMeasure (M.obsTripleMeasure θ πbar h a a') :=
  ⟨by
    rw [obsTripleMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (M.integrable_obsTripleMix A1 h2 hle a a' πbar)
        (ae_of_all _ (M.obsTripleMix_nonneg θ πbar h a a')),
      M.integral_obsTripleMix A1 h2 hle a a' πbar, ENNReal.ofReal_one]⟩

private lemma measurable_stateMarginalKernel [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (m : ℕ) :
    Measurable (fun q : S × Traj S O (m + 1) ↦ M.trajJointDensity θ π q.2 *
      M.transDensity θ (m + 1) q.1 q.2.lastState (π.act (m + 1) q.2.toObsHist)) := by
  classical
  let _ := Fintype.ofFinite A
  have hp_eq : M.trajJointDensity θ π (h := m + 1) = M.trajJointDensityDo θ π (fun _ ↦ none) :=
    funext (M.trajJointDensity_def θ π)
  have hm_p : Measurable (M.trajJointDensity θ π (h := m + 1)) := by
    rw [hp_eq]; exact M.measurable_trajJointDensityDo θ π _ _
  have hact : Measurable (fun q : S × Traj S O (m + 1) ↦ π.act (m + 1) q.2.toObsHist) :=
    (π.measurable_act (m + 1)).comp ((measurable_traj_toObsHist (m + 1)).comp measurable_snd)
  have htrans : Measurable (fun q : S × Traj S O (m + 1) ↦
      M.transDensity θ (m + 1) q.1 q.2.lastState (π.act (m + 1) q.2.toObsHist)) := by
    rw [show (fun q : S × Traj S O (m + 1) ↦
        M.transDensity θ (m + 1) q.1 q.2.lastState (π.act (m + 1) q.2.toObsHist)) =
        fun q ↦ ∑ a : A, if π.act (m + 1) q.2.toObsHist = a then
          M.transDensity θ (m + 1) q.1 q.2.lastState a else 0 by ext q; simp]
    refine Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
      (hact (measurableSet_singleton a))
      ((M.measurable_trans θ (m + 1) a).comp
        (measurable_fst.prodMk ((measurable_traj_lastState m).comp measurable_snd)))
      measurable_const
  exact (hm_p.comp measurable_snd).mul htrans

lemma measurable_stateMarginalDet [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) :
    ∀ n : ℕ, Measurable (M.stateMarginalDet θ π n)
  | 0 => by
    rw [show M.stateMarginalDet θ π 0 = M.initDensity from funext (M.stateMarginalDet_zero θ π)]
    exact M.measurable_init
  | 1 => by
    rw [show M.stateMarginalDet θ π 1 = M.initDensity from funext (M.stateMarginalDet_one θ π)]
    exact M.measurable_init
  | m + 2 => by
    have heq : M.stateMarginalDet θ π (m + 2) = fun s' ↦
        ∫ τs : Traj S O (m + 1), M.trajJointDensity θ π τs * M.transDensity θ (m + 1) s'
          τs.lastState (π.act (m + 1) τs.toObsHist) ∂(trajRefMeasure M.μS M.μO (m + 1)) :=
      funext (M.stateMarginalDet_succ_succ θ π m)
    rw [heq]
    exact (M.measurable_stateMarginalKernel θ π m).stronglyMeasurable
      |>.integral_prod_right'.measurable

/-! ### Tonelli Normalization and Integrability Helpers -/

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {g : α → ℝ} (hm : Measurable g)
    (hfin : ∫⁻ x, ENNReal.ofReal |g x| ∂μ < ∞) : Integrable g μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using hfin

private lemma lintegral_const_mul_of_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} (hc : 0 ≤ c) {g : α → ℝ} (hm : Measurable g)
    (h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 1) :
    ∫⁻ x, ENNReal.ofReal (c * g x) ∂μ = ENNReal.ofReal c := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ hm.ennreal_ofReal, h1, mul_one]

private lemma lintegral_emit_eq_one (θ : Θ) (h : ℕ) (s : S) :
    ∫⁻ o : O, ENNReal.ofReal (M.emitDensity θ h o s) ∂M.μO = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one (M.emit_integral θ h s))
    (ae_of_all _ fun o ↦ M.emit_nonneg θ h o s), M.emit_integral, ENNReal.ofReal_one]

private lemma lintegral_trans_eq_one (θ : Θ) (h : ℕ) (s : S) (a : A) :
    ∫⁻ s' : S, ENNReal.ofReal (M.transDensity θ h s' s a) ∂M.μS = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one (M.trans_integral θ h s a))
    (ae_of_all _ fun s' ↦ M.trans_nonneg θ h s' s a), M.trans_integral, ENNReal.ofReal_one]

private lemma ofReal_mul_integral_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {c : ℝ} (hc : 0 ≤ c) {g : α → ℝ} (hm : Measurable g)
    (hg : ∀ x, 0 ≤ g x) (hfin : ∫⁻ x, ENNReal.ofReal (c * g x) ∂μ < ∞) :
    ENNReal.ofReal (c * ∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (c * g x) ∂μ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hc_ne0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc_pos
    simp_rw [ENNReal.ofReal_mul hc] at hfin ⊢
    rw [lintegral_const_mul _ hm.ennreal_ofReal] at hfin ⊢
    have hg_lt : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ := by
      rcases ENNReal.mul_lt_top_iff.mp hfin with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · exact absurd h0 hc_ne0
      · simp [h0]
    have hint_g := integrable_of_lintegral_ofReal_lt_top μ hm
      (by simpa only [abs_of_nonneg (hg _)] using hg_lt)
    rw [ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg)]

private lemma ofReal_integral_mul_integral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α → ℝ} {g : α → β → ℝ} (hf_m : Measurable f) (hf_nn : ∀ a, 0 ≤ f a)
    (hg_m : Measurable (Function.uncurry g)) (hg_nn : ∀ a b, 0 ≤ g a b)
    (hfin : ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν ∂μ < ∞) :
    ENNReal.ofReal (∫ a, f a * ∫ b, g a b ∂ν ∂μ) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν ∂μ := by
  have hm_fg : Measurable (fun p : α × β ↦ ENNReal.ofReal (f p.1 * g p.1 p.2)) :=
    ((hf_m.comp measurable_fst).mul hg_m).ennreal_ofReal
  have hae_lt : ∀ᵐ a ∂μ, ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν < ∞ :=
    ae_lt_top hm_fg.lintegral_prod_right' hfin.ne
  have hae_eq : (fun a ↦ ENNReal.ofReal (f a * ∫ b, g a b ∂ν)) =ᵐ[μ]
      fun a ↦ ∫⁻ b, ENNReal.ofReal (f a * g a b) ∂ν := by
    filter_upwards [hae_lt] with a ha
    exact ofReal_mul_integral_eq_lintegral (hf_nn a)
      (hg_m.comp (measurable_const.prodMk measurable_id)) (hg_nn a) ha
  have hm_out : Measurable (fun a ↦ f a * ∫ b, g a b ∂ν) :=
    hf_m.mul hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hnn_out : ∀ a, 0 ≤ f a * ∫ b, g a b ∂ν :=
    fun a ↦ mul_nonneg (hf_nn a) (integral_nonneg (hg_nn a))
  have hint_out := integrable_of_lintegral_ofReal_lt_top μ hm_out (by
    simpa only [abs_of_nonneg (hnn_out _), lintegral_congr_ae hae_eq] using hfin)
  rw [ofReal_integral_eq_lintegral_ofReal hint_out (ae_of_all _ hnn_out),
    lintegral_congr_ae hae_eq]

private lemma measurable_trans_mul_emit (θ : Θ) (h₁ h₂ : ℕ) (a : A) :
    Measurable (fun p : S × O ↦
      ∫ s', M.transDensity θ h₁ s' p.1 a * M.emitDensity θ h₂ p.2 s' ∂M.μS) :=
  (((M.measurable_trans θ h₁ a).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
    ((M.measurable_emit θ h₂).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma lintegral_stateMarginalDet [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) :
    ∀ n : ℕ, ∫⁻ s : S, ENNReal.ofReal (M.stateMarginalDet θ π n s) ∂M.μS = 1
  | 0 => by
    simp_rw [M.stateMarginalDet_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one M.init_integral)
      (ae_of_all _ M.init_nonneg), M.init_integral, ENNReal.ofReal_one]
  | 1 => by
    simp_rw [M.stateMarginalDet_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one M.init_integral)
      (ae_of_all _ M.init_nonneg), M.init_integral, ENNReal.ofReal_one]
  | m + 2 => by
    let ν := trajRefMeasure M.μS M.μO (m + 1)
    let p : Traj S O (m + 1) → ℝ := M.trajJointDensity θ π
    have hp_eq : p = M.trajJointDensityDo θ π (fun _ ↦ none) :=
      funext (M.trajJointDensity_def θ π)
    have hp_nn : ∀ τs, 0 ≤ p τs := fun τs ↦ by
      rw [hp_eq]; exact M.trajJointDensityDo_nonneg θ π _ τs
    have hp_lint : ∫⁻ τs, ENNReal.ofReal (p τs) ∂ν = 1 := by
      rw [hp_eq]; exact M.lintegral_trajJointDensityDo θ π _ _
    have hm_ker := M.measurable_stateMarginalKernel θ π m
    have hton_1 : ∫⁻ s' : S, ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
        M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν ∂M.μS = 1 := by
      rw [← MeasureTheory.lintegral_prod _ hm_ker.ennreal_ofReal.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hm_ker.ennreal_ofReal.aemeasurable]
      have hτ : ∀ τs : Traj S O (m + 1), ∫⁻ s' : S, ENNReal.ofReal (p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂M.μS =
          ENNReal.ofReal (p τs) := fun τs ↦
        lintegral_const_mul_of_one (hp_nn τs)
          ((M.measurable_trans θ (m + 1) _).comp (measurable_id.prodMk measurable_const))
          (M.lintegral_trans_eq_one θ (m + 1) τs.lastState (π.act (m + 1) τs.toObsHist))
      exact (lintegral_congr hτ).trans hp_lint
    have hae_lt : ∀ᵐ s' ∂M.μS, ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
        M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν < ∞ :=
      ae_lt_top hm_ker.ennreal_ofReal.lintegral_prod_right' (hton_1.symm ▸ ENNReal.one_ne_top)
    have hae_eq : (fun s' ↦ ENNReal.ofReal (M.stateMarginalDet θ π (m + 2) s')) =ᵐ[M.μS]
        fun s' ↦ ∫⁻ τs : Traj S O (m + 1), ENNReal.ofReal (p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) ∂ν := by
      filter_upwards [hae_lt] with s' hs'
      rw [M.stateMarginalDet_succ_succ]
      have hnn : ∀ τs, 0 ≤ p τs * M.transDensity θ (m + 1) s' τs.lastState
          (π.act (m + 1) τs.toObsHist) :=
        fun τs ↦ mul_nonneg (hp_nn τs) (M.trans_nonneg θ (m + 1) s' _ _)
      have hm_s : Measurable (fun τs : Traj S O (m + 1) ↦ p τs *
          M.transDensity θ (m + 1) s' τs.lastState (π.act (m + 1) τs.toObsHist)) :=
        hm_ker.comp (measurable_const.prodMk measurable_id)
      have hint_s := integrable_of_lintegral_ofReal_lt_top ν hm_s
        (by simpa only [abs_of_nonneg (hnn _)] using hs')
      exact ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ hnn)
    rw [lintegral_congr_ae hae_eq, hton_1]

private lemma lintegral_abs_Z_mul_le (A2 : M.HasInvertibleEmission A1)
    (θ : Θ) (h : ℕ) (o : O) (c : ℝ) :
    ∫⁻ s : S, ENNReal.ofReal (|A2.Z θ h s o| * c) ∂M.μS ≤ ENNReal.ofReal (A2.γ * c) := by
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hm_Za : Measurable (fun s ↦ ENNReal.ofReal |A2.Z θ h s o|) :=
    (continuous_abs.measurable.comp
      ((A2.measurable_Z θ h).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  rw [lintegral_mul_const _ hm_Za, ENNReal.ofReal_mul A2.γ_pos.le]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [← ofReal_integral_eq_lintegral_ofReal (A2.integrable_Z_left θ h o).abs
    (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (A2.l1_Z_le θ h o)

private lemma lintegral_twoStepObsDensity_right (θ : Θ) (h : ℕ) (a : A) (s : S) (o₁ : O) :
    ∫⁻ o₂ : O, ENNReal.ofReal (M.twoStepObsDensity θ h a s o₁ o₂) ∂M.μO =
      ENNReal.ofReal (M.emitDensity θ h o₁ s) := by
  let g : O → ℝ := fun o₂ ↦
    ∫ s', M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s' ∂M.μS
  have hm_ker : Measurable (fun q : O × S ↦
      M.transDensity θ h q.2 s a * M.emitDensity θ (h + 1) q.1 q.2) :=
    ((M.measurable_trans θ h a).comp (measurable_snd.prodMk measurable_const)).mul
      ((M.measurable_emit θ (h + 1)).comp (measurable_fst.prodMk measurable_snd))
  have hton : ∫⁻ o₂ : O, ∫⁻ s' : S, ENNReal.ofReal
      (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS ∂M.μO = 1 := by
    rw [← MeasureTheory.lintegral_prod _ hm_ker.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_ker.ennreal_ofReal.aemeasurable]
    have hs' : ∀ s' : S, ∫⁻ o₂ : O, ENNReal.ofReal
        (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μO =
        ENNReal.ofReal (M.transDensity θ h s' s a) := fun s' ↦
      lintegral_const_mul_of_one (M.trans_nonneg θ h s' s a)
        ((M.measurable_emit θ (h + 1)).comp (measurable_id.prodMk measurable_const))
        (M.lintegral_emit_eq_one θ (h + 1) s')
    simp_rw [hs']
    exact M.lintegral_trans_eq_one θ h s a
  have hae_lt : ∀ᵐ o₂ ∂M.μO, ∫⁻ s' : S, ENNReal.ofReal
      (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS < ∞ :=
    ae_lt_top hm_ker.ennreal_ofReal.lintegral_prod_right' (hton.symm ▸ ENNReal.one_ne_top)
  have hae_eq : (fun o₂ ↦ ENNReal.ofReal (g o₂)) =ᵐ[M.μO] fun o₂ ↦ ∫⁻ s' : S,
      ENNReal.ofReal (M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') ∂M.μS := by
    filter_upwards [hae_lt] with o₂ ho₂
    have hnn : ∀ s', 0 ≤ M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s' :=
      fun s' ↦ mul_nonneg (M.trans_nonneg θ h s' s a) (M.emit_nonneg θ (h + 1) o₂ s')
    have hm_o2 : Measurable (fun s' ↦
        M.transDensity θ h s' s a * M.emitDensity θ (h + 1) o₂ s') :=
      hm_ker.comp (measurable_const.prodMk measurable_id)
    have hint := integrable_of_lintegral_ofReal_lt_top M.μS hm_o2
      (by simpa only [abs_of_nonneg (hnn _)] using ho₂)
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  have hg1 : ∫⁻ o₂ : O, ENNReal.ofReal (g o₂) ∂M.μO = 1 := by
    rw [lintegral_congr_ae hae_eq, hton]
  simp_rw [twoStepObsDensity_apply]
  exact lintegral_const_mul_of_one (M.emit_nonneg θ h o₁ s)
    hm_ker.stronglyMeasurable.integral_prod_right'.measurable hg1

/-! ### Integrability of `obsTripleDet` and Two-Step Marginalization -/

private noncomputable def detKernel (M : EpisodicPOMDP S O A Θ)
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) (x : O × O × O) (s : S × S) : ℝ :=
  (M.stateMarginalDet θ π (h - 1) s.1 * M.emitDensity θ (h - 1) x.1 s.1) *
    (M.transDensity θ (h - 1) s.2 s.1 a * M.twoStepObsDensity θ h a' s.2 x.2.1 x.2.2)

private lemma measurable_detKernel [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    Measurable (fun q : (O × O × O) × (S × S) ↦ M.detKernel θ π h a a' q.1 q.2) :=
  (((M.measurable_stateMarginalDet θ π (h - 1)).comp (measurable_fst.comp measurable_snd)).mul
    ((M.measurable_emit θ (h - 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
    (((M.measurable_trans θ (h - 1) a).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))).mul
      ((M.measurable_twoStepObsDensity θ h a').comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))

private lemma lintegral_detKernel [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    ∫⁻ q : (O × O × O) × (S × S), ENNReal.ofReal (M.detKernel θ π h a a' q.1 q.2)
      ∂(M.muO3.prod (M.μS.prod M.μS)) = 1 := by
  let m₀ := M.stateMarginalDet θ π (h - 1)
  let E₀ := M.emitDensity θ (h - 1)
  let T₀ := M.transDensity θ (h - 1)
  let d₂ := M.twoStepObsDensity θ h a'
  have hm_K := M.measurable_detKernel θ π h a a'
  rw [MeasureTheory.lintegral_prod_symm _ hm_K.ennreal_ofReal.aemeasurable]
  have hs : ∀ s : S × S, ∫⁻ x : O × O × O, ENNReal.ofReal (M.detKernel θ π h a a' x s)
      ∂M.muO3 = ENNReal.ofReal (m₀ s.1 * T₀ s.2 s.1 a) := fun s ↦ by
    have hm_x : Measurable (fun x : O × O × O ↦ ENNReal.ofReal (M.detKernel θ π h a a' x s)) :=
      (hm_K.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [muO3_def, MeasureTheory.lintegral_prod _ hm_x.aemeasurable]
    have ho1 : ∀ o₁ : O, ∫⁻ p : O × O, ENNReal.ofReal (M.detKernel θ π h a a' (o₁, p) s)
        ∂(M.μO.prod M.μO) = ENNReal.ofReal (m₀ s.1 * E₀ o₁ s.1 * T₀ s.2 s.1 a) := fun o₁ ↦ by
      rw [show (fun p : O × O ↦ ENNReal.ofReal (M.detKernel θ π h a a' (o₁, p) s)) = fun p ↦
          ENNReal.ofReal ((m₀ s.1 * E₀ o₁ s.1 * T₀ s.2 s.1 a) * d₂ s.2 p.1 p.2)
          from funext fun p ↦ by dsimp [detKernel]; congr 1; ring]
      exact lintegral_const_mul_of_one (mul_nonneg (mul_nonneg
        (M.stateMarginalDet_nonneg θ π (h - 1) s.1) (M.emit_nonneg θ (h - 1) o₁ s.1))
        (M.trans_nonneg θ (h - 1) s.2 s.1 a))
        ((M.measurable_twoStepObsDensity θ h a').comp (measurable_const.prodMk measurable_id))
        (M.lintegral_twoStepObsDensity θ h a' s.2)
    simp_rw [ho1]
    rw [show (fun o₁ ↦ ENNReal.ofReal (m₀ s.1 * E₀ o₁ s.1 * T₀ s.2 s.1 a)) =
        fun o₁ ↦ ENNReal.ofReal ((m₀ s.1 * T₀ s.2 s.1 a) * E₀ o₁ s.1)
        from funext fun _ ↦ by congr 1; ring]
    exact lintegral_const_mul_of_one (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s.1)
      (M.trans_nonneg θ (h - 1) s.2 s.1 a))
      ((M.measurable_emit θ (h - 1)).comp (measurable_id.prodMk measurable_const))
      (M.lintegral_emit_eq_one θ (h - 1) s.1)
  simp_rw [hs]
  have hm_s : Measurable (fun s : S × S ↦ ENNReal.ofReal (m₀ s.1 * T₀ s.2 s.1 a)) :=
    ((M.measurable_stateMarginalDet θ π (h - 1)).comp measurable_fst |>.mul
      ((M.measurable_trans θ (h - 1) a).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm_s.aemeasurable]
  have hs0 : ∀ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal (m₀ s₀ * T₀ s₁ s₀ a) ∂M.μS =
      ENNReal.ofReal (m₀ s₀) := fun s₀ ↦
    lintegral_const_mul_of_one (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
      ((M.measurable_trans θ (h - 1) a).comp (measurable_id.prodMk measurable_const))
      (M.lintegral_trans_eq_one θ (h - 1) s₀ a)
  simp_rw [hs0]
  exact M.lintegral_stateMarginalDet θ π (h - 1)

private lemma obsTripleDet_lintegral_eq_ae [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    ∀ᵐ x ∂M.muO3, ENNReal.ofReal (M.obsTripleDet θ π h a a' x) =
      ∫⁻ s : S × S, ENNReal.ofReal (M.detKernel θ π h a a' x s) ∂(M.μS.prod M.μS) := by
  have hm_K := M.measurable_detKernel θ π h a a'
  have hae_x : ∀ᵐ x ∂M.muO3, ∫⁻ s : S × S,
      ENNReal.ofReal (M.detKernel θ π h a a' x s) ∂(M.μS.prod M.μS) < ∞ := by
    refine ae_lt_top hm_K.ennreal_ofReal.lintegral_prod_right' ?_
    rw [← MeasureTheory.lintegral_prod _ hm_K.ennreal_ofReal.aemeasurable,
      M.lintegral_detKernel θ π h a a']
    exact ENNReal.one_ne_top
  filter_upwards [hae_x] with x hx
  let w₀ : S → ℝ := fun s₀ ↦ M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) x.1 s₀
  let w₁ : S → S → ℝ := fun s₀ s₁ ↦
    M.transDensity θ (h - 1) s₁ s₀ a * M.twoStepObsDensity θ h a' s₁ x.2.1 x.2.2
  have hm_w₀ : Measurable w₀ := (M.measurable_stateMarginalDet θ π (h - 1)).mul
    ((M.measurable_emit θ (h - 1)).comp (measurable_const.prodMk measurable_id))
  have hm_w₁ : Measurable (Function.uncurry w₁) :=
    ((M.measurable_trans θ (h - 1) a).comp (measurable_snd.prodMk measurable_fst)).mul
      ((M.measurable_twoStepObsDensity θ h a').comp (measurable_snd.prodMk measurable_const))
  have hm_xK : Measurable (fun s : S × S ↦ ENNReal.ofReal (M.detKernel θ π h a a' x s)) :=
    (hm_K.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [MeasureTheory.lintegral_prod _ hm_xK.aemeasurable] at hx ⊢
  have heq_det : M.obsTripleDet θ π h a a' x = ∫ s₀, w₀ s₀ * ∫ s₁, w₁ s₀ s₁ ∂M.μS ∂M.μS := by
    rw [M.obsTripleDet_apply]
    congr 1; ext s₀; congr 2; ext s₁; dsimp [w₁]; rw [twoStepObsDensity_apply]; ring
  rw [heq_det]
  exact ofReal_integral_mul_integral_eq hm_w₀
    (fun s₀ ↦ mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
      (M.emit_nonneg θ (h - 1) x.1 s₀))
    hm_w₁ (fun s₀ s₁ ↦ mul_nonneg (M.trans_nonneg θ (h - 1) s₁ s₀ a)
      (M.twoStepObsDensity_nonneg θ h a' s₁ x.2.1 x.2.2)) hx

lemma integrable_obsTripleDet [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    Integrable (M.obsTripleDet θ π h a a') M.muO3 ∧
      ∫ x, M.obsTripleDet θ π h a a' x ∂M.muO3 = 1 := by
  have hm_det : Measurable (M.obsTripleDet θ π h a a') := by
    have hm_s1 : Measurable (fun q : ((O × O × O) × S) × S ↦
        M.transDensity θ (h - 1) q.2 q.1.2 a *
          M.twoStepObsDensity θ h a' q.2 q.1.1.2.1 q.1.1.2.2) :=
      ((M.measurable_trans θ (h - 1) a).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        ((M.measurable_twoStepObsDensity θ h a').comp
          (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))))
    have hm_s0 : Measurable (fun q : (O × O × O) × S ↦
        M.stateMarginalDet θ π (h - 1) q.2 * M.emitDensity θ (h - 1) q.1.1 q.2 *
          ∫ s₁, M.transDensity θ (h - 1) s₁ q.2 a *
            M.twoStepObsDensity θ h a' s₁ q.1.2.1 q.1.2.2 ∂M.μS) :=
      (((M.measurable_stateMarginalDet θ π (h - 1)).comp measurable_snd).mul
        ((M.measurable_emit θ (h - 1)).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        hm_s1.stronglyMeasurable.integral_prod_right'.measurable
    have heq : M.obsTripleDet θ π h a a' = fun x ↦
        ∫ s₀, M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) x.1 s₀ *
          ∫ s₁, M.transDensity θ (h - 1) s₁ s₀ a *
            M.twoStepObsDensity θ h a' s₁ x.2.1 x.2.2 ∂M.μS ∂M.μS := by
      ext x; rw [M.obsTripleDet_apply]
      congr 1; ext s₀; congr 2; ext s₁; rw [twoStepObsDensity_apply]; ring
    rw [heq]
    exact hm_s0.stronglyMeasurable.integral_prod_right'.measurable
  have hton_all : ∫⁻ x : O × O × O, ENNReal.ofReal (M.obsTripleDet θ π h a a' x) ∂M.muO3 = 1 := by
    rw [lintegral_congr_ae (M.obsTripleDet_lintegral_eq_ae θ π h a a'),
      ← MeasureTheory.lintegral_prod _
        (M.measurable_detKernel θ π h a a').ennreal_ofReal.aemeasurable,
      M.lintegral_detKernel θ π h a a']
  have hint_det := integrable_of_lintegral_ofReal_lt_top M.muO3 hm_det (by
    simpa only [abs_of_nonneg (M.obsTripleDet_nonneg θ π h a a' _), hton_all]
      using ENNReal.one_lt_top)
  refine ⟨hint_det, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_det
    (ae_of_all _ (M.obsTripleDet_nonneg θ π h a a'))
  rwa [hton_all, ENNReal.ofReal_eq_one] at hof

/-! ### Deterministic-Policy Estimating Equation (`Lemma \ref{esteq-lemma-g}`) -/

private def detObsMarg2 (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) (o₁ o_h : O) : ℝ :=
  ∫ s₀ : S, M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) o₁ s₀ *
    ∫ s₁ : S, M.transDensity θ (h - 1) s₁ s₀ a * M.emitDensity θ h o_h s₁ ∂M.μS ∂M.μS

private lemma measurable_detObsMarg2 [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) :
    Measurable (fun p : O × O ↦ M.detObsMarg2 θ π h a p.1 p.2) :=
  ((((M.measurable_stateMarginalDet θ π (h - 1)).comp measurable_snd).mul
    ((M.measurable_emit θ (h - 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
    ((M.measurable_trans_mul_emit θ (h - 1) h a).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma detObsMarg2_nonneg (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) (o₁ o_h : O) :
    0 ≤ M.detObsMarg2 θ π h a o₁ o_h :=
  integral_nonneg fun s₀ ↦ mul_nonneg
    (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀) (M.emit_nonneg θ (h - 1) o₁ s₀))
    (integral_nonneg fun s₁ ↦ mul_nonneg (M.trans_nonneg θ (h - 1) s₁ s₀ a)
      (M.emit_nonneg θ h o_h s₁))

private lemma lintegral_detObsMarg2_ae [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a : A) :
    (∫⁻ p : O × O, ENNReal.ofReal (M.detObsMarg2 θ π h a p.1 p.2) ∂(M.μO.prod M.μO) = 1) ∧
    (∀ᵐ p ∂(M.μO.prod M.μO), ENNReal.ofReal (M.detObsMarg2 θ π h a p.1 p.2) =
      ∫⁻ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal (M.stateMarginalDet θ π (h - 1) s₀ *
        M.emitDensity θ (h - 1) p.1 s₀ *
        (M.transDensity θ (h - 1) s₁ s₀ a * M.emitDensity θ h p.2 s₁)) ∂M.μS ∂M.μS) := by
  have hm_sm := M.measurable_stateMarginalDet θ π (h - 1)
  let w₀ : O → S → ℝ := fun o₁ s₀ ↦
    M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) o₁ s₀
  let w₁ : O → S → S → ℝ := fun o_h s₀ s₁ ↦
    M.transDensity θ (h - 1) s₁ s₀ a * M.emitDensity θ h o_h s₁
  have hw₀_nn : ∀ o₁ s₀, 0 ≤ w₀ o₁ s₀ := fun o₁ s₀ ↦
    mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀) (M.emit_nonneg θ (h - 1) o₁ s₀)
  have hw₁_nn : ∀ o_h s₀ s₁, 0 ≤ w₁ o_h s₀ s₁ := fun o_h s₀ s₁ ↦
    mul_nonneg (M.trans_nonneg θ (h - 1) s₁ s₀ a) (M.emit_nonneg θ h o_h s₁)
  have hm_ker : Measurable (fun q : (O × O) × (S × S) ↦ w₀ q.1.1 q.2.1 * w₁ q.1.2 q.2.1 q.2.2) :=
    ((hm_sm.comp (measurable_fst.comp measurable_snd)).mul
      ((M.measurable_emit θ (h - 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
      (((M.measurable_trans θ (h - 1) a).comp
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))).mul
        ((M.measurable_emit θ h).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have hton_m : ∫⁻ p : O × O, ∫⁻ ss : S × S,
      ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2) ∂(M.μS.prod M.μS) ∂(M.μO.prod M.μO) = 1 := by
    rw [← MeasureTheory.lintegral_prod _ hm_ker.ennreal_ofReal.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_ker.ennreal_ofReal.aemeasurable]
    have hss : ∀ ss : S × S, ∫⁻ p : O × O, ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2)
        ∂(M.μO.prod M.μO) =
        ENNReal.ofReal (M.stateMarginalDet θ π (h - 1) ss.1 *
          M.transDensity θ (h - 1) ss.2 ss.1 a) := fun ss ↦ by
      have hm_p : Measurable (fun p : O × O ↦
          ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2)) :=
        (hm_ker.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      rw [MeasureTheory.lintegral_prod _ hm_p.aemeasurable]
      have ho1 : ∀ o₁ : O, ∫⁻ o₂ : O, ENNReal.ofReal (w₀ o₁ ss.1 * w₁ o₂ ss.1 ss.2) ∂M.μO =
          ENNReal.ofReal (w₀ o₁ ss.1 * M.transDensity θ (h - 1) ss.2 ss.1 a) := fun o₁ ↦ by
        rw [show (fun o₂ ↦ ENNReal.ofReal (w₀ o₁ ss.1 * w₁ o₂ ss.1 ss.2)) =
            fun o₂ ↦ ENNReal.ofReal ((w₀ o₁ ss.1 * M.transDensity θ (h - 1) ss.2 ss.1 a) *
              M.emitDensity θ h o₂ ss.2) from funext fun _ ↦ by dsimp [w₁]; congr 1; ring]
        exact lintegral_const_mul_of_one (mul_nonneg (hw₀_nn o₁ ss.1)
          (M.trans_nonneg θ (h - 1) ss.2 ss.1 a))
          ((M.measurable_emit θ h).comp (measurable_id.prodMk measurable_const))
          (M.lintegral_emit_eq_one θ h ss.2)
      simp_rw [ho1]
      rw [show (fun o₁ ↦ ENNReal.ofReal (w₀ o₁ ss.1 * M.transDensity θ (h - 1) ss.2 ss.1 a)) =
          fun o₁ ↦ ENNReal.ofReal ((M.stateMarginalDet θ π (h - 1) ss.1 *
            M.transDensity θ (h - 1) ss.2 ss.1 a) * M.emitDensity θ (h - 1) o₁ ss.1)
          from funext fun _ ↦ by dsimp [w₀]; congr 1; ring]
      exact lintegral_const_mul_of_one (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) ss.1)
        (M.trans_nonneg θ (h - 1) ss.2 ss.1 a))
        ((M.measurable_emit θ (h - 1)).comp (measurable_id.prodMk measurable_const))
        (M.lintegral_emit_eq_one θ (h - 1) ss.1)
    simp_rw [hss]
    have hm_ss : Measurable (fun ss : S × S ↦ ENNReal.ofReal
        (M.stateMarginalDet θ π (h - 1) ss.1 * M.transDensity θ (h - 1) ss.2 ss.1 a)) :=
      ((hm_sm.comp measurable_fst).mul ((M.measurable_trans θ (h - 1) a).comp
        (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
    rw [MeasureTheory.lintegral_prod _ hm_ss.aemeasurable]
    have hs0_m : ∀ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal
        (M.stateMarginalDet θ π (h - 1) s₀ * M.transDensity θ (h - 1) s₁ s₀ a) ∂M.μS =
        ENNReal.ofReal (M.stateMarginalDet θ π (h - 1) s₀) := fun s₀ ↦
      lintegral_const_mul_of_one (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
        ((M.measurable_trans θ (h - 1) a).comp (measurable_id.prodMk measurable_const))
        (M.lintegral_trans_eq_one θ (h - 1) s₀ a)
    simp_rw [hs0_m]
    exact M.lintegral_stateMarginalDet θ π (h - 1)
  have hp_lt : ∀ᵐ p ∂(M.μO.prod M.μO), ∫⁻ ss : S × S,
      ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2) ∂(M.μS.prod M.μS) < ∞ :=
    ae_lt_top hm_ker.ennreal_ofReal.lintegral_prod_right' (hton_m.symm ▸ ENNReal.one_ne_top)
  have hae_eq : ∀ᵐ p ∂(M.μO.prod M.μO), ENNReal.ofReal (M.detObsMarg2 θ π h a p.1 p.2) =
      ∫⁻ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal (w₀ p.1 s₀ * w₁ p.2 s₀ s₁) ∂M.μS ∂M.μS := by
    filter_upwards [hp_lt] with p hp
    have hm_pp : Measurable (fun ss : S × S ↦ ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2)) :=
      (hm_ker.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hp' : ∫⁻ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal (w₀ p.1 s₀ * w₁ p.2 s₀ s₁) ∂M.μS ∂M.μS < ∞ := by
      rwa [← MeasureTheory.lintegral_prod _ hm_pp.aemeasurable]
    have hm_w0 : Measurable (w₀ p.1) :=
      hm_sm.mul ((M.measurable_emit θ (h - 1)).comp (measurable_const.prodMk measurable_id))
    have hm_w1 : Measurable (Function.uncurry (w₁ p.2)) :=
      ((M.measurable_trans θ (h - 1) a).comp (measurable_snd.prodMk measurable_fst)).mul
        ((M.measurable_emit θ h).comp (measurable_const.prodMk measurable_snd))
    rw [detObsMarg2]
    exact ofReal_integral_mul_integral_eq hm_w0 (hw₀_nn p.1) hm_w1 (hw₁_nn p.2) hp'
  refine ⟨?_, hae_eq⟩
  rw [lintegral_congr_ae hae_eq]
  calc ∫⁻ p : O × O, ∫⁻ s₀ : S, ∫⁻ s₁ : S,
          ENNReal.ofReal (w₀ p.1 s₀ * w₁ p.2 s₀ s₁) ∂M.μS ∂M.μS ∂(M.μO.prod M.μO)
      = ∫⁻ p : O × O, ∫⁻ ss : S × S,
          ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2) ∂(M.μS.prod M.μS) ∂(M.μO.prod M.μO) :=
        lintegral_congr fun p ↦ (MeasureTheory.lintegral_prod
          (fun ss : S × S ↦ ENNReal.ofReal (w₀ p.1 ss.1 * w₁ p.2 ss.1 ss.2))
          ((hm_ker.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable)).symm
    _ = 1 := hton_m

private lemma obsTripleDet_marginal_ae [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    ∀ᵐ p ∂(M.μO.prod M.μO),
      ∫ o_next : O, M.obsTripleDet θ π h a a' (p.1, p.2, o_next) ∂M.μO =
        M.detObsMarg2 θ π h a p.1 p.2 := by
  let m₀ := M.stateMarginalDet θ π (h - 1)
  let E₀ := M.emitDensity θ (h - 1)
  let T₀ := M.transDensity θ (h - 1)
  let E₁ := M.emitDensity θ h
  let d₂ := M.twoStepObsDensity θ h a'
  have hint_det := (M.integrable_obsTripleDet θ π h a a').1
  have hmp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (O × O) × O ≃ᵐ O × O × O) ((M.μO.prod M.μO).prod M.μO) M.muO3 := by
    rw [muO3_def]; exact MeasureTheory.measurePreserving_prodAssoc M.μO M.μO M.μO
  have hint_assoc : Integrable (fun q : (O × O) × O ↦ M.obsTripleDet θ π h a a' (q.1.1, q.1.2, q.2))
      ((M.μO.prod M.μO).prod M.μO) :=
    (hmp_assoc.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hint_det
  have hae_det_assoc : ∀ᵐ q : (O × O) × O ∂((M.μO.prod M.μO).prod M.μO),
      ENNReal.ofReal (M.obsTripleDet θ π h a a' (q.1.1, q.1.2, q.2)) =
        ∫⁻ s : S × S, ENNReal.ofReal (M.detKernel θ π h a a' (q.1.1, q.1.2, q.2) s)
          ∂(M.μS.prod M.μS) :=
    hmp_assoc.quasiMeasurePreserving.ae (M.obsTripleDet_lintegral_eq_ae θ π h a a')
  have hm_K := M.measurable_detKernel θ π h a a'
  filter_upwards [hint_assoc.prod_right_ae, Measure.ae_ae_of_ae_prod hae_det_assoc,
    (M.lintegral_detObsMarg2_ae θ π h a).2] with p hp_int hp_ae hp_marg
  have hof : ENNReal.ofReal (∫ o_next : O, M.obsTripleDet θ π h a a' (p.1, p.2, o_next) ∂M.μO) =
      ENNReal.ofReal (M.detObsMarg2 θ π h a p.1 p.2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hp_int
        (ae_of_all _ fun o₃ ↦ M.obsTripleDet_nonneg θ π h a a' (p.1, p.2, o₃)),
      lintegral_congr_ae hp_ae]
    have hm_pK : Measurable (fun r : O × (S × S) ↦
        ENNReal.ofReal (M.detKernel θ π h a a' (p.1, p.2, r.1) r.2)) :=
      (hm_K.comp (((measurable_const.prodMk (measurable_const.prodMk measurable_fst))).prodMk
        measurable_snd)).ennreal_ofReal
    rw [← MeasureTheory.lintegral_prod _ hm_pK.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hm_pK.aemeasurable]
    have hm_s : Measurable (fun s : S × S ↦
        ∫⁻ o₃ : O, ENNReal.ofReal (M.detKernel θ π h a a' (p.1, p.2, o₃) s) ∂M.μO) :=
      (hm_K.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk
        measurable_fst)).ennreal_ofReal.lintegral_prod_right'
    rw [MeasureTheory.lintegral_prod _ hm_s.aemeasurable]
    have hs_eval : ∀ s₀ s₁ : S, ∫⁻ o₃ : O,
        ENNReal.ofReal (M.detKernel θ π h a a' (p.1, p.2, o₃) (s₀, s₁)) ∂M.μO =
        ENNReal.ofReal (m₀ s₀ * E₀ p.1 s₀ * (T₀ s₁ s₀ a * E₁ p.2 s₁)) := fun s₀ s₁ ↦ by
      have hnn : 0 ≤ m₀ s₀ * E₀ p.1 s₀ * T₀ s₁ s₀ a := mul_nonneg (mul_nonneg
        (M.stateMarginalDet_nonneg θ π (h - 1) s₀) (M.emit_nonneg θ (h - 1) p.1 s₀))
        (M.trans_nonneg θ (h - 1) s₁ s₀ a)
      rw [show (fun o₃ ↦ ENNReal.ofReal (M.detKernel θ π h a a' (p.1, p.2, o₃) (s₀, s₁))) =
          fun o₃ ↦ ENNReal.ofReal (m₀ s₀ * E₀ p.1 s₀ * T₀ s₁ s₀ a) * ENNReal.ofReal (d₂ s₁ p.2 o₃)
          from funext fun o₃ ↦ by dsimp [detKernel]; rw [← ENNReal.ofReal_mul hnn]; congr 1; ring]
      have hm_d2 : Measurable (fun o₃ ↦ ENNReal.ofReal (d₂ s₁ p.2 o₃)) :=
        ((M.measurable_twoStepObsDensity θ h a').comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
      rw [lintegral_const_mul _ hm_d2, M.lintegral_twoStepObsDensity_right θ h a' s₁ p.2,
        ← ENNReal.ofReal_mul hnn]
      congr 1; ring
    simp_rw [hs_eval]; exact hp_marg.symm
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun o₃ ↦ M.obsTripleDet_nonneg θ π h a a' (p.1, p.2, o₃))
    (M.detObsMarg2_nonneg θ π h a p.1 p.2)).mp hof

private lemma bridge_marg2_ae [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a : A) :
    ∀ᵐ q ∂(M.μO.prod M.μS),
      ∫ o_h : O, A2.Z θ h q.2 o_h * M.detObsMarg2 θ π h a q.1 o_h ∂M.μO =
        ∫ s₀ : S, M.stateMarginalDet θ π (h - 1) s₀ * M.emitDensity θ (h - 1) q.1 s₀ *
          M.transDensity θ (h - 1) q.2 s₀ a ∂M.μS := by
  let m₀ := M.stateMarginalDet θ π (h - 1)
  let E₀ := M.emitDensity θ (h - 1)
  let T₀ := M.transDensity θ (h - 1)
  let E₁ := M.emitDensity θ h
  let K₅ : (O × S) × (S × (O × S)) → ℝ := fun r ↦
    A2.Z θ h r.1.2 r.2.2.1 *
      (m₀ r.2.1 * E₀ r.1.1 r.2.1 * (T₀ r.2.2.2 r.2.1 a * E₁ r.2.2.1 r.2.2.2))
  have hm_sm := M.measurable_stateMarginalDet θ π (h - 1)
  have hm_Z := A2.measurable_Z θ h
  have hm_K₅ : Measurable K₅ :=
    (hm_Z.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
      (((hm_sm.comp (measurable_fst.comp measurable_snd)).mul
        ((M.measurable_emit θ (h - 1)).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
        (((M.measurable_trans θ (h - 1) a).comp
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_fst.comp measurable_snd))).mul
          ((M.measurable_emit θ h).comp
            ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  let μB : Measure ((O × S) × (S × (O × S))) :=
    (M.μO.prod M.μS).prod (M.μS.prod (M.μO.prod M.μS))
  have hint_B : Integrable K₅ μB := by
    have hm_abs : Measurable (fun r ↦ ENNReal.ofReal |K₅ r|) :=
      (continuous_abs.measurable.comp hm_K₅).ennreal_ofReal
    have hlt : ∫⁻ r, ENNReal.ofReal |K₅ r| ∂μB ≤ ENNReal.ofReal A2.γ := by
      dsimp [μB]
      rw [MeasureTheory.lintegral_prod_symm _ hm_abs.aemeasurable]
      have h_in : ∀ r : S × (O × S), ∫⁻ q : O × S, ENNReal.ofReal |K₅ (q, r)| ∂(M.μO.prod M.μS) ≤
          ENNReal.ofReal (A2.γ * (m₀ r.1 * (T₀ r.2.2 r.1 a * E₁ r.2.1 r.2.2))) := fun r ↦ by
        have hm_qr : Measurable (fun q : O × S ↦ ENNReal.ofReal |K₅ (q, r)|) :=
          hm_abs.comp (measurable_id.prodMk measurable_const)
        rw [MeasureTheory.lintegral_prod_symm _ hm_qr.aemeasurable]
        have h_o1 : ∀ sT : S, ∫⁻ o₁ : O, ENNReal.ofReal |K₅ ((o₁, sT), r)| ∂M.μO =
            ENNReal.ofReal (|A2.Z θ h sT r.2.1| * (m₀ r.1 *
              (T₀ r.2.2 r.1 a * E₁ r.2.1 r.2.2))) := fun sT ↦ by
          rw [show (fun o₁ ↦ ENNReal.ofReal |K₅ ((o₁, sT), r)|) = fun o₁ ↦ ENNReal.ofReal
              ((|A2.Z θ h sT r.2.1| * (m₀ r.1 * (T₀ r.2.2 r.1 a * E₁ r.2.1 r.2.2))) *
                E₀ o₁ r.1) from funext fun o₁ ↦ by
            dsimp [K₅]
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) r.1),
              abs_of_nonneg (M.emit_nonneg θ (h - 1) o₁ r.1),
              abs_of_nonneg (M.trans_nonneg θ (h - 1) r.2.2 r.1 a),
              abs_of_nonneg (M.emit_nonneg θ h r.2.1 r.2.2)]
            congr 1; ring]
          exact lintegral_const_mul_of_one (mul_nonneg (abs_nonneg _) (mul_nonneg
            (M.stateMarginalDet_nonneg θ π (h - 1) r.1) (mul_nonneg
            (M.trans_nonneg θ (h - 1) r.2.2 r.1 a) (M.emit_nonneg θ h r.2.1 r.2.2))))
            ((M.measurable_emit θ (h - 1)).comp (measurable_id.prodMk measurable_const))
            (M.lintegral_emit_eq_one θ (h - 1) r.1)
        simp_rw [h_o1]
        exact M.lintegral_abs_Z_mul_le A2 θ h r.2.1
          (m₀ r.1 * (T₀ r.2.2 r.1 a * E₁ r.2.1 r.2.2))
      refine (lintegral_mono h_in).trans_eq ?_
      have hm_r : Measurable (fun r : S × (O × S) ↦
          ENNReal.ofReal (A2.γ * (m₀ r.1 * (T₀ r.2.2 r.1 a * E₁ r.2.1 r.2.2)))) :=
        (measurable_const.mul ((hm_sm.comp measurable_fst).mul
          (((M.measurable_trans θ (h - 1) a).comp
              ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).mul
            ((M.measurable_emit θ h).comp
              ((measurable_fst.comp measurable_snd).prodMk
                (measurable_snd.comp measurable_snd)))))).ennreal_ofReal
      rw [MeasureTheory.lintegral_prod _ hm_r.aemeasurable]
      have hs0 : ∀ s₀ : S, ∫⁻ os : O × S,
          ENNReal.ofReal (A2.γ * (m₀ s₀ * (T₀ os.2 s₀ a * E₁ os.1 os.2))) ∂(M.μO.prod M.μS) =
          ENNReal.ofReal (A2.γ * m₀ s₀) := fun s₀ ↦ by
        have hm_os : Measurable (fun os : O × S ↦
            ENNReal.ofReal (A2.γ * (m₀ s₀ * (T₀ os.2 s₀ a * E₁ os.1 os.2)))) :=
          hm_r.comp (measurable_const.prodMk measurable_id)
        rw [MeasureTheory.lintegral_prod_symm _ hm_os.aemeasurable]
        have hs1 : ∀ s₁ : S, ∫⁻ o_h : O,
            ENNReal.ofReal (A2.γ * (m₀ s₀ * (T₀ s₁ s₀ a * E₁ o_h s₁))) ∂M.μO =
            ENNReal.ofReal (A2.γ * m₀ s₀ * T₀ s₁ s₀ a) := fun s₁ ↦ by
          rw [show (fun o_h ↦ ENNReal.ofReal (A2.γ * (m₀ s₀ * (T₀ s₁ s₀ a * E₁ o_h s₁)))) =
              fun o_h ↦ ENNReal.ofReal ((A2.γ * m₀ s₀ * T₀ s₁ s₀ a) * E₁ o_h s₁)
              from funext fun _ ↦ by congr 1; ring]
          exact lintegral_const_mul_of_one (mul_nonneg (mul_nonneg A2.γ_pos.le
            (M.stateMarginalDet_nonneg θ π (h - 1) s₀)) (M.trans_nonneg θ (h - 1) s₁ s₀ a))
            ((M.measurable_emit θ h).comp (measurable_id.prodMk measurable_const))
            (M.lintegral_emit_eq_one θ h s₁)
        simp_rw [hs1]
        exact lintegral_const_mul_of_one (mul_nonneg A2.γ_pos.le
          (M.stateMarginalDet_nonneg θ π (h - 1) s₀))
          ((M.measurable_trans θ (h - 1) a).comp (measurable_id.prodMk measurable_const))
          (M.lintegral_trans_eq_one θ (h - 1) s₀ a)
      simp_rw [hs0]
      exact lintegral_const_mul_of_one A2.γ_pos.le hm_sm (M.lintegral_stateMarginalDet θ π (h - 1))
    exact integrable_of_lintegral_ofReal_lt_top μB hm_K₅ (lt_of_le_of_lt hlt ENNReal.ofReal_lt_top)
  let e_in : (O × (S × S)) ≃ᵐ (S × (O × S)) :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl S))).trans
        MeasurableEquiv.prodAssoc
  have hmp_in : MeasurePreserving e_in
      (M.μO.prod (M.μS.prod M.μS)) (M.μS.prod (M.μO.prod M.μS)) :=
    ((MeasureTheory.measurePreserving_prodAssoc M.μS M.μO M.μS).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id M.μS))).comp
      (MeasureTheory.measurePreserving_prodAssoc M.μO M.μS M.μS).symm
  have he_app : ∀ o_h s₀ s₁, e_in (o_h, (s₀, s₁)) = (s₀, (o_h, s₁)) := fun _ _ _ ↦ rfl
  filter_upwards [hint_B.prod_right_ae] with q hq_B
  have hq_A : Integrable (fun r : O × (S × S) ↦ K₅ (q, e_in r)) (M.μO.prod (M.μS.prod M.μS)) :=
    (hmp_in.integrable_comp_emb e_in.measurableEmbedding).mpr hq_B
  have h_LHS : ∫ r : O × (S × S), K₅ (q, e_in r) ∂(M.μO.prod (M.μS.prod M.μS)) =
      ∫ o_h : O, A2.Z θ h q.2 o_h * M.detObsMarg2 θ π h a q.1 o_h ∂M.μO := by
    rw [integral_prod _ hq_A]
    refine integral_congr_ae ?_
    filter_upwards [hq_A.prod_right_ae] with o_h ho_h
    rw [integral_prod _ ho_h]
    have hK_eq : (fun s₀ : S ↦ ∫ s₁ : S, K₅ (q, e_in (o_h, (s₀, s₁))) ∂M.μS) =
        fun s₀ ↦ A2.Z θ h q.2 o_h * (m₀ s₀ * E₀ q.1 s₀ * ∫ s₁, T₀ s₁ s₀ a * E₁ o_h s₁ ∂M.μS) := by
      ext s₀; simp_rw [he_app]; dsimp [K₅]
      rw [← integral_const_mul, ← integral_const_mul]
    rw [hK_eq, integral_const_mul, detObsMarg2]
  have h_RHS : ∫ r' : S × (O × S), K₅ (q, r') ∂(M.μS.prod (M.μO.prod M.μS)) =
      ∫ s₀ : S, m₀ s₀ * E₀ q.1 s₀ * T₀ q.2 s₀ a ∂M.μS := by
    rw [integral_prod _ hq_B]
    refine integral_congr_ae ?_
    filter_upwards [hq_B.prod_right_ae] with s₀ hs₀
    rw [integral_prod _ hs₀]
    have hK_eq : (fun o_h : O ↦ ∫ s₁ : S, K₅ (q, (s₀, (o_h, s₁))) ∂M.μS) =
        fun o_h ↦ m₀ s₀ * E₀ q.1 s₀ *
          (A2.Z θ h q.2 o_h * M.emissionFun θ h (fun s₁ ↦ T₀ s₁ s₀ a) o_h) := by
      ext o_h; dsimp [K₅]; rw [emissionFun_apply, ← integral_const_mul, ← integral_const_mul]
      congr 1; ext s₁; ring
    rw [hK_eq, integral_const_mul, A2.left_inv_on_span θ h (by omega) hle _
      (M.transDensity_mem_span A1 (by omega) (by omega) θ s₀ a) q.2]
  rw [← h_LHS, ← h_RHS, hmp_in.integral_comp' (fun r' ↦ K₅ (q, r'))]

private lemma measurable_fOp (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) : Measurable (M.fOp A2 θ h a f) := by
  have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
      f (q.1.1.1, q.1.2, q.2) * M.bridgeKernelB A2 θ h a q.1.1.2.1 q.1.2 q.2) :=
    (hf_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      ((M.measurable_bridgeKernelB A2 θ h a).comp ((measurable_fst.comp (measurable_snd.comp
        (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [show M.fOp A2 θ h a f = _ from funext (M.fOp_apply A2 θ h a f)]
  exact h1.stronglyMeasurable.integral_prod_right'.measurable
    |>.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_vOp (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {ρ : O × O × O → ℝ} (hρ_meas : Measurable ρ) : Measurable (M.vOp A2 θ h a ρ) := by
  have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
      M.bridgeKernelB A2 θ h a q.1.2 q.1.1.2.1 q.1.1.2.2 * ρ (q.1.1.1, q.1.2, q.2)) :=
    ((M.measurable_bridgeKernelB A2 θ h a).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
      (hρ_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [show M.vOp A2 θ h a ρ = _ from funext (M.vOp_apply A2 θ h a ρ)]
  exact h1.stronglyMeasurable.integral_prod_right'.measurable
    |>.stronglyMeasurable.integral_prod_right'.measurable

/-- General deterministic-policy estimating equation (`esteq-lemma-g` for $\pi \in \Pi$):
$\mathbb{E}_{X \sim \rho^{\theta, \pi}_{h, a, a'}}[(\mathbb{F}^\theta_{h, a'} f - f)(X)] = 0$. -/
theorem lemma_esteq_det [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (π : DetPolicy O A)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    ∫ x, M.fOp A2 θ h a' f x * M.obsTripleDet θ π h a a' x ∂M.muO3 =
      ∫ x, f x * M.obsTripleDet θ π h a a' x ∂M.muO3 := by
  by_cases hO : IsEmpty O
  · have : IsEmpty (O × O × O) := inferInstance
    simp [integral_of_isEmpty]
  · obtain ⟨o₀⟩ := not_isEmpty_iff.mp hO
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf_bdd (o₀, o₀, o₀))
    let m₀ := M.stateMarginalDet θ π (h - 1)
    let E₀ := M.emitDensity θ (h - 1)
    let T₀ := M.transDensity θ (h - 1)
    let d₂ := M.twoStepObsDensity θ h a'
    let m₂ := M.detObsMarg2 θ π h a
    have hm_B := M.measurable_bridgeKernelB A2 θ h a'
    have hm_Z := A2.measurable_Z θ h
    have hm_2s := M.measurable_twoStepObsDensity θ h a'
    have hm_m2 := M.measurable_detObsMarg2 θ π h a
    have hm_sm := M.measurable_stateMarginalDet θ π (h - 1)
    have hmeas_fOp := M.measurable_fOp A2 θ h a' hf_meas
    have h_step3 : ∫ x, M.fOp A2 θ h a' f x * M.obsTripleDet θ π h a a' x ∂M.muO3 =
        ∫ p : O × O, (∫ p' : O × O, f (p.1, p'.1, p'.2) *
          M.bridgeKernelB A2 θ h a' p.2 p'.1 p'.2 ∂(M.μO.prod M.μO)) *
          m₂ p.1 p.2 ∂(M.μO.prod M.μO) := by
      have hint_det := (M.integrable_obsTripleDet θ π h a a').1
      have hint_lhs : Integrable (fun x ↦
          M.fOp A2 θ h a' f x * M.obsTripleDet θ π h a a' x) M.muO3 := by
        refine (hint_det.norm.const_mul (A2.γ * B)).mono'
          (hmeas_fOp.aestronglyMeasurable.mul hint_det.1) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (M.fOp_abs_le A2 θ h a' hf_meas hf_bdd x) (abs_nonneg _)
      have hmp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
          (O × O) × O ≃ᵐ O × O × O) ((M.μO.prod M.μO).prod M.μO) M.muO3 := by
        rw [muO3_def]; exact MeasureTheory.measurePreserving_prodAssoc M.μO M.μO M.μO
      have hint_p : Integrable (fun q : (O × O) × O ↦
          M.fOp A2 θ h a' f (MeasurableEquiv.prodAssoc q) *
            M.obsTripleDet θ π h a a' (MeasurableEquiv.prodAssoc q))
          ((M.μO.prod M.μO).prod M.μO) :=
        (hmp_assoc.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hint_lhs
      rw [← hmp_assoc.integral_comp' (fun x ↦ M.fOp A2 θ h a' f x * M.obsTripleDet θ π h a a' x),
        integral_prod _ hint_p]
      refine integral_congr_ae ?_
      filter_upwards [M.obsTripleDet_marginal_ae θ π h a a'] with p hp_marg
      have hconst : (fun o_next : O ↦
          M.fOp A2 θ h a' f (MeasurableEquiv.prodAssoc (p, o_next)) *
            M.obsTripleDet θ π h a a' (MeasurableEquiv.prodAssoc (p, o_next))) =
          fun o_next ↦ (∫ p' : O × O, f (p.1, p'.1, p'.2) *
            M.bridgeKernelB A2 θ h a' p.2 p'.1 p'.2 ∂(M.μO.prod M.μO)) *
            M.obsTripleDet θ π h a a' (p.1, p.2, o_next) := by
        ext o_next
        have hfp : Integrable (fun p' : O × O ↦
            f (p.1, p'.1, p'.2) * M.bridgeKernelB A2 θ h a' p.2 p'.1 p'.2) (M.μO.prod M.μO) := by
          refine ((M.integrable_bridgeKernelB A2 θ h a' p.2).norm.const_mul B).mono' ?_
            (ae_of_all _ fun p' ↦ ?_)
          · exact ((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
              (hm_B.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hf_bdd _) (abs_nonneg _)
        change M.fOp A2 θ h a' f (p.1, p.2, o_next) * M.obsTripleDet θ π h a a' (p.1, p.2, o_next)
          = _
        rw [fOp_apply, ← integral_prod _ hfp]
      rw [hconst, integral_const_mul, hp_marg]
    let H₁ : (O × O) × (S × (O × O)) → ℝ := fun q ↦
      f (q.1.1, q.2.2.1, q.2.2.2) * d₂ q.2.1 q.2.2.1 q.2.2.2 * A2.Z θ h q.2.1 q.1.2 *
        m₂ q.1.1 q.1.2
    have hm_H₁ : Measurable H₁ :=
      ((((hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).mul
        (hm_2s.comp measurable_snd)).mul
        (hm_Z.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))).mul
        (hm_m2.comp measurable_fst))
    let μH₁ : Measure ((O × O) × (S × (O × O))) :=
      (M.μO.prod M.μO).prod (M.μS.prod (M.μO.prod M.μO))
    have hint_H₁ : Integrable H₁ μH₁ := by
      have hm_abs : Measurable (fun q ↦ ENNReal.ofReal |H₁ q|) :=
        (continuous_abs.measurable.comp hm_H₁).ennreal_ofReal
      have hlt : ∫⁻ q, ENNReal.ofReal |H₁ q| ∂μH₁ ≤ ENNReal.ofReal (B * A2.γ) := by
        dsimp [μH₁]
        rw [MeasureTheory.lintegral_prod _ hm_abs.aemeasurable]
        calc ∫⁻ p : O × O, ∫⁻ r : S × (O × O), ENNReal.ofReal |H₁ (p, r)|
                ∂(M.μS.prod (M.μO.prod M.μO)) ∂(M.μO.prod M.μO)
            = ∫⁻ p : O × O, ∫⁻ sT : S, ∫⁻ p' : O × O, ENNReal.ofReal |H₁ (p, (sT, p'))|
                ∂(M.μO.prod M.μO) ∂M.μS ∂(M.μO.prod M.μO) :=
              lintegral_congr fun p ↦ MeasureTheory.lintegral_prod
                (fun r : S × (O × O) ↦ ENNReal.ofReal |H₁ (p, r)|)
                (hm_abs.comp (measurable_const.prodMk measurable_id)).aemeasurable
          _ ≤ ∫⁻ p : O × O, ∫⁻ sT : S, ENNReal.ofReal (|A2.Z θ h sT p.2| * (B * m₂ p.1 p.2))
                ∂M.μS ∂(M.μO.prod M.μO) := by
              refine lintegral_mono fun p ↦ lintegral_mono fun sT ↦ ?_
              have hle_p' : ∀ p' : O × O, ENNReal.ofReal |H₁ (p, (sT, p'))| ≤
                  ENNReal.ofReal ((|A2.Z θ h sT p.2| * (B * m₂ p.1 p.2)) * d₂ sT p'.1 p'.2) :=
                fun p' ↦ ENNReal.ofReal_le_ofReal (by
                  dsimp [H₁]
                  rw [abs_mul, abs_mul, abs_mul,
                    abs_of_nonneg (M.twoStepObsDensity_nonneg θ h a' sT p'.1 p'.2),
                    abs_of_nonneg (M.detObsMarg2_nonneg θ π h a p.1 p.2)]
                  calc |f (p.1, p'.1, p'.2)| * d₂ sT p'.1 p'.2 * |A2.Z θ h sT p.2| * m₂ p.1 p.2
                      ≤ B * d₂ sT p'.1 p'.2 * |A2.Z θ h sT p.2| * m₂ p.1 p.2 :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (hf_bdd _)
                            (M.twoStepObsDensity_nonneg θ h a' sT p'.1 p'.2))
                          (abs_nonneg _)) (M.detObsMarg2_nonneg θ π h a p.1 p.2)
                    _ = _ := by ring)
              exact (lintegral_mono hle_p').trans_eq (lintegral_const_mul_of_one
                (mul_nonneg (abs_nonneg _) (mul_nonneg hB (M.detObsMarg2_nonneg θ π h a p.1 p.2)))
                ((M.measurable_twoStepObsDensity θ h a').comp
                  (measurable_const.prodMk measurable_id))
                (M.lintegral_twoStepObsDensity θ h a' sT))
          _ ≤ ∫⁻ p : O × O, ENNReal.ofReal (A2.γ * (B * m₂ p.1 p.2)) ∂(M.μO.prod M.μO) :=
              lintegral_mono fun p ↦ M.lintegral_abs_Z_mul_le A2 θ h p.2 (B * m₂ p.1 p.2)
          _ = ENNReal.ofReal (B * A2.γ) := by
              rw [show (fun p : O × O ↦ ENNReal.ofReal (A2.γ * (B * m₂ p.1 p.2))) =
                  fun p ↦ ENNReal.ofReal ((B * A2.γ) * m₂ p.1 p.2)
                  from funext fun _ ↦ by congr 1; ring]
              exact lintegral_const_mul_of_one (mul_nonneg hB A2.γ_pos.le) hm_m2
                (M.lintegral_detObsMarg2_ae θ π h a).1
      exact integrable_of_lintegral_ofReal_lt_top μH₁ hm_H₁
        (lt_of_le_of_lt hlt ENNReal.ofReal_lt_top)
    have h_H₁_lhs : ∫ q, H₁ q ∂μH₁ =
        ∫ x, M.fOp A2 θ h a' f x * M.obsTripleDet θ π h a a' x ∂M.muO3 := by
      rw [integral_prod _ hint_H₁, h_step3]
      refine integral_congr_ae ?_
      filter_upwards [hint_H₁.prod_right_ae] with p hp
      rw [integral_prod _ hp, integral_integral_swap
        (f := fun sT (p' : O × O) ↦ H₁ (p, (sT, p'))) hp, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun p' ↦ ?_)
      have heq_s : (fun sT ↦ H₁ (p, (sT, p'))) = fun sT ↦
          (f (p.1, p'.1, p'.2) * m₂ p.1 p.2) * (d₂ sT p'.1 p'.2 * A2.Z θ h sT p.2) := by
        ext sT; dsimp [H₁]; ring
      dsimp only
      rw [heq_s, integral_const_mul, ← bridgeKernelB_apply]; ring
    let eH₁ : (((O × S) × (O × O)) × O) ≃ᵐ ((O × O) × (S × (O × O))) :=
      (((MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc (MeasurableEquiv.refl O)).trans
        MeasurableEquiv.prodAssoc).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl O) MeasurableEquiv.prodComm)).trans
        MeasurableEquiv.prodAssoc.symm
    let μH₁' : Measure (((O × S) × (O × O)) × O) :=
      ((M.μO.prod M.μS).prod (M.μO.prod M.μO)).prod M.μO
    have hmp_H₁ : MeasurePreserving eH₁ μH₁' μH₁ :=
      ((MeasureTheory.measurePreserving_prodAssoc M.μO M.μO (M.μS.prod (M.μO.prod M.μO))).symm.comp
        (((MeasurePreserving.id M.μO).prod Measure.measurePreserving_swap).comp
          ((MeasureTheory.measurePreserving_prodAssoc M.μO (M.μS.prod (M.μO.prod M.μO)) M.μO).comp
            ((MeasureTheory.measurePreserving_prodAssoc M.μO M.μS (M.μO.prod M.μO)).prod
              (MeasurePreserving.id M.μO)))))
    have heH₁_app : ∀ o₁ sT p' o_h, eH₁ (((o₁, sT), p'), o_h) = ((o₁, o_h), (sT, p')) :=
      fun _ _ _ _ ↦ rfl
    have hint_H₁' : Integrable (fun q ↦ H₁ (eH₁ q)) μH₁' :=
      (hmp_H₁.integrable_comp_emb eH₁.measurableEmbedding).mpr hint_H₁
    have h_ae_H₁ : (fun q : (O × S) × (O × O) ↦ ∫ o_h : O, H₁ (eH₁ (q, o_h)) ∂M.μO) =
        fun q ↦ f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2 *
          (∫ o_h : O, A2.Z θ h q.1.2 o_h * m₂ q.1.1 o_h ∂M.μO) := by
      ext q
      have heq_o : (fun o_h : O ↦ H₁ (eH₁ (q, o_h))) = fun o_h ↦
          (f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2) *
            (A2.Z θ h q.1.2 o_h * m₂ q.1.1 o_h) := by
        ext o_h; rw [heH₁_app]; dsimp [H₁]; ring
      rw [heq_o, integral_const_mul]
    have hint_outer : Integrable (fun q : (O × S) × (O × O) ↦
        f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2 *
          (∫ o_h : O, A2.Z θ h q.1.2 o_h * m₂ q.1.1 o_h ∂M.μO))
        ((M.μO.prod M.μS).prod (M.μO.prod M.μO)) :=
      h_ae_H₁ ▸ hint_H₁'.integral_prod_left
    have h_step5 : ∫ q, H₁ q ∂μH₁ = ∫ q : O × S, ∫ p' : O × O,
        f (q.1, p'.1, p'.2) * d₂ q.2 p'.1 p'.2 *
          (∫ s₀ : S, m₀ s₀ * E₀ q.1 s₀ * T₀ q.2 s₀ a ∂M.μS)
          ∂(M.μO.prod M.μO) ∂(M.μO.prod M.μS) := by
      rw [← hmp_H₁.integral_comp' H₁, integral_prod _ hint_H₁', h_ae_H₁,
        integral_prod _ hint_outer]
      refine integral_congr_ae ?_
      filter_upwards [M.bridge_marg2_ae A2 θ π h2 hle a] with q hq
      simp_rw [show m₂ = M.detObsMarg2 θ π h a from rfl, hq]; rfl
    let Kend : S × (S × (O × (O × O))) → ℝ := fun z ↦
      f (z.2.2.1, z.2.2.2.1, z.2.2.2.2) * d₂ z.2.1 z.2.2.2.1 z.2.2.2.2 *
        (m₀ z.1 * E₀ z.2.2.1 z.1 * T₀ z.2.1 z.1 a)
    have hm_Kend : Measurable Kend :=
      ((hf_meas.comp measurable_snd.snd).mul
        (hm_2s.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).mul
        (((hm_sm.comp measurable_fst).mul
          ((M.measurable_emit θ (h - 1)).comp
            ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
              measurable_fst))).mul
          ((M.measurable_trans θ (h - 1) a).comp
            ((measurable_fst.comp measurable_snd).prodMk measurable_fst)))
    let μKend : Measure (S × (S × (O × (O × O)))) :=
      M.μS.prod (M.μS.prod (M.μO.prod (M.μO.prod M.μO)))
    have hint_Kend : Integrable Kend μKend := by
      have hm_abs : Measurable (fun z ↦ ENNReal.ofReal |Kend z|) :=
        (continuous_abs.measurable.comp hm_Kend).ennreal_ofReal
      have hlt : ∫⁻ z, ENNReal.ofReal |Kend z| ∂μKend ≤ ENNReal.ofReal B := by
        dsimp [μKend]
        rw [MeasureTheory.lintegral_prod _ hm_abs.aemeasurable]
        calc ∫⁻ s₀ : S, ∫⁻ r : S × (O × (O × O)), ENNReal.ofReal |Kend (s₀, r)|
                ∂(M.μS.prod (M.μO.prod (M.μO.prod M.μO))) ∂M.μS
            = ∫⁻ s₀ : S, ∫⁻ s₁ : S, ∫⁻ o₁ : O, ∫⁻ p' : O × O,
                ENNReal.ofReal |Kend (s₀, (s₁, (o₁, p')))|
                ∂(M.μO.prod M.μO) ∂M.μO ∂M.μS ∂M.μS := by
              refine lintegral_congr fun s₀ ↦ ?_
              have hm_r : Measurable (fun r : S × (O × (O × O)) ↦
                  ENNReal.ofReal |Kend (s₀, r)|) :=
                hm_abs.comp (measurable_const.prodMk measurable_id)
              rw [MeasureTheory.lintegral_prod _ hm_r.aemeasurable]
              refine lintegral_congr fun s₁ ↦ MeasureTheory.lintegral_prod
                (fun o : O × (O × O) ↦ ENNReal.ofReal |Kend (s₀, (s₁, o))|)
                (hm_r.comp (measurable_const.prodMk measurable_id)).aemeasurable
          _ ≤ ∫⁻ s₀ : S, ∫⁻ s₁ : S, ∫⁻ o₁ : O,
                ENNReal.ofReal (B * (m₀ s₀ * E₀ o₁ s₀ * T₀ s₁ s₀ a)) ∂M.μO ∂M.μS ∂M.μS := by
              refine lintegral_mono fun s₀ ↦ lintegral_mono fun s₁ ↦ lintegral_mono fun o₁ ↦ ?_
              have hle_p' : ∀ p' : O × O, ENNReal.ofReal |Kend (s₀, (s₁, (o₁, p')))| ≤
                  ENNReal.ofReal ((B * (m₀ s₀ * E₀ o₁ s₀ * T₀ s₁ s₀ a)) * d₂ s₁ p'.1 p'.2) :=
                fun p' ↦ ENNReal.ofReal_le_ofReal (by
                  dsimp [Kend]
                  rw [abs_mul, abs_mul,
                    abs_of_nonneg (M.twoStepObsDensity_nonneg θ h a' s₁ p'.1 p'.2),
                    abs_of_nonneg (mul_nonneg (mul_nonneg
                      (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
                      (M.emit_nonneg θ (h - 1) o₁ s₀)) (M.trans_nonneg θ (h - 1) s₁ s₀ a))]
                  calc |f (o₁, p'.1, p'.2)| * d₂ s₁ p'.1 p'.2 * (m₀ s₀ * E₀ o₁ s₀ * T₀ s₁ s₀ a)
                      ≤ B * d₂ s₁ p'.1 p'.2 * (m₀ s₀ * E₀ o₁ s₀ * T₀ s₁ s₀ a) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf_bdd _)
                          (M.twoStepObsDensity_nonneg θ h a' s₁ p'.1 p'.2))
                          (mul_nonneg (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
                            (M.emit_nonneg θ (h - 1) o₁ s₀)) (M.trans_nonneg θ (h - 1) s₁ s₀ a))
                    _ = _ := by ring)
              exact (lintegral_mono hle_p').trans_eq (lintegral_const_mul_of_one
                (mul_nonneg hB (mul_nonneg (mul_nonneg (M.stateMarginalDet_nonneg θ π (h - 1) s₀)
                  (M.emit_nonneg θ (h - 1) o₁ s₀)) (M.trans_nonneg θ (h - 1) s₁ s₀ a)))
                ((M.measurable_twoStepObsDensity θ h a').comp
                  (measurable_const.prodMk measurable_id))
                (M.lintegral_twoStepObsDensity θ h a' s₁))
          _ = ∫⁻ s₀ : S, ∫⁻ s₁ : S, ENNReal.ofReal (B * m₀ s₀ * T₀ s₁ s₀ a) ∂M.μS ∂M.μS := by
              refine lintegral_congr fun s₀ ↦ lintegral_congr fun s₁ ↦ ?_
              rw [show (fun o₁ ↦ ENNReal.ofReal (B * (m₀ s₀ * E₀ o₁ s₀ * T₀ s₁ s₀ a))) =
                  fun o₁ ↦ ENNReal.ofReal ((B * m₀ s₀ * T₀ s₁ s₀ a) * E₀ o₁ s₀)
                  from funext fun _ ↦ by congr 1; ring]
              exact lintegral_const_mul_of_one (mul_nonneg (mul_nonneg hB
                (M.stateMarginalDet_nonneg θ π (h - 1) s₀)) (M.trans_nonneg θ (h - 1) s₁ s₀ a))
                ((M.measurable_emit θ (h - 1)).comp (measurable_id.prodMk measurable_const))
                (M.lintegral_emit_eq_one θ (h - 1) s₀)
          _ = ∫⁻ s₀ : S, ENNReal.ofReal (B * m₀ s₀) ∂M.μS :=
              lintegral_congr fun s₀ ↦ lintegral_const_mul_of_one
                (mul_nonneg hB (M.stateMarginalDet_nonneg θ π (h - 1) s₀))
                ((M.measurable_trans θ (h - 1) a).comp (measurable_id.prodMk measurable_const))
                (M.lintegral_trans_eq_one θ (h - 1) s₀ a)
          _ = ENNReal.ofReal B :=
              lintegral_const_mul_of_one hB hm_sm (M.lintegral_stateMarginalDet θ π (h - 1))
      exact integrable_of_lintegral_ofReal_lt_top μKend hm_Kend
        (lt_of_le_of_lt hlt ENNReal.ofReal_lt_top)
    let eKL : (((O × S) × (O × O)) × S) ≃ᵐ (S × (S × (O × (O × O)))) :=
      ((MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))
        (MeasurableEquiv.refl S)).trans
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc (MeasurableEquiv.refl S))).trans
        MeasurableEquiv.prodComm
    let μKL : Measure (((O × S) × (O × O)) × S) :=
      ((M.μO.prod M.μS).prod (M.μO.prod M.μO)).prod M.μS
    have hmp_KL : MeasurePreserving eKL μKL μKend :=
      Measure.measurePreserving_swap.comp
        (((MeasureTheory.measurePreserving_prodAssoc M.μS M.μO (M.μO.prod M.μO)).prod
          (MeasurePreserving.id M.μS)).comp
          ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).prod
            (MeasurePreserving.id M.μS)))
    have heKL_app : ∀ o₁ s₁ p' s₀, eKL (((o₁, s₁), p'), s₀) = (s₀, (s₁, (o₁, p'))) :=
      fun _ _ _ _ ↦ rfl
    have hint_KL : Integrable (fun q ↦ Kend (eKL q)) μKL :=
      (hmp_KL.integrable_comp_emb eKL.measurableEmbedding).mpr hint_Kend
    have h_ae_KL : (fun q : (O × S) × (O × O) ↦ ∫ s₀ : S, Kend (eKL (q, s₀)) ∂M.μS) =
        fun q ↦ f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2 *
          (∫ s₀ : S, m₀ s₀ * E₀ q.1.1 s₀ * T₀ q.1.2 s₀ a ∂M.μS) := by
      ext q
      have heq_s₀ : (fun s₀ : S ↦ Kend (eKL (q, s₀))) = fun s₀ ↦
          (f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2) *
            (m₀ s₀ * E₀ q.1.1 s₀ * T₀ q.1.2 s₀ a) := by
        ext s₀; rw [heKL_app]
      rw [heq_s₀, integral_const_mul]
    have hint_outer_KL : Integrable (fun q : (O × S) × (O × O) ↦
        f (q.1.1, q.2.1, q.2.2) * d₂ q.1.2 q.2.1 q.2.2 *
          (∫ s₀ : S, m₀ s₀ * E₀ q.1.1 s₀ * T₀ q.1.2 s₀ a ∂M.μS))
        ((M.μO.prod M.μS).prod (M.μO.prod M.μO)) :=
      h_ae_KL ▸ hint_KL.integral_prod_left
    have h_Kend_lhs : ∫ q, Kend (eKL q) ∂μKL = ∫ q, H₁ q ∂μH₁ := by
      rw [h_step5, integral_prod _ hint_KL, h_ae_KL, integral_prod _ hint_outer_KL]
    let eKR : ((O × (O × O)) × (S × S)) ≃ᵐ (S × (S × (O × (O × O)))) :=
      MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
    have hmp_KR : MeasurePreserving eKR (M.muO3.prod (M.μS.prod M.μS)) μKend := by
      rw [muO3_def]
      exact (MeasureTheory.measurePreserving_prodAssoc M.μS M.μS
        (M.μO.prod (M.μO.prod M.μO))).comp Measure.measurePreserving_swap
    have heKR_app : ∀ x s₀ s₁, eKR (x, (s₀, s₁)) = (s₀, (s₁, x)) := fun _ _ _ ↦ rfl
    have hint_KR : Integrable (fun q ↦ Kend (eKR q)) (M.muO3.prod (M.μS.prod M.μS)) :=
      (hmp_KR.integrable_comp_emb eKR.measurableEmbedding).mpr hint_Kend
    have h_Kend_rhs : ∫ q, Kend (eKR q) ∂(M.muO3.prod (M.μS.prod M.μS)) =
        ∫ x, f x * M.obsTripleDet θ π h a a' x ∂M.muO3 := by
      rw [integral_prod _ hint_KR]
      refine integral_congr_ae ?_
      filter_upwards [hint_KR.prod_right_ae] with x hx
      rw [integral_prod _ hx]
      have heq_s0 : (fun s₀ : S ↦ ∫ s₁ : S, Kend (eKR (x, (s₀, s₁))) ∂M.μS) =
          fun s₀ ↦ f x * (m₀ s₀ * E₀ x.1 s₀ *
            ∫ s₁ : S, T₀ s₁ s₀ a * M.emitDensity θ h x.2.1 s₁ *
              ∫ s₂ : S, M.transDensity θ h s₂ s₁ a' *
                M.emitDensity θ (h + 1) x.2.2 s₂ ∂M.μS ∂M.μS) := by
        ext s₀; simp_rw [heKR_app]; dsimp [Kend]
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; ext s₁; dsimp [d₂]; rw [twoStepObsDensity_apply]; ring
      rw [heq_s0, integral_const_mul, ← obsTripleDet_apply]
    rw [← h_H₁_lhs, ← h_Kend_lhs, hmp_KL.integral_comp' Kend,
      ← hmp_KR.integral_comp' Kend, h_Kend_rhs]

/-! ### Mixing-Policy and True-Parameter Estimating Equations (`Lemma \ref{esteq-lemma}`) -/

/-- General estimating equation (`Lemma \ref{esteq-lemma-g}`): for any
$(h, \theta, a, a', \overline{\pi}) \in \{2, \ldots, H\} \times \Theta \times \mathcal{A}^2
\times \overline{\Pi}$ and bounded measurable $f$,
$\mathbb{E}_{X \sim \rho^{\theta, \overline{\pi}}_{h, a, a'}}[(\mathbb{F}^\theta_{h, a'} f
- f)(X)] = 0$. -/
theorem lemma_esteq_g [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    ∫ x, (M.fOp A2 θ h a' f x - f x) * M.obsTripleMix θ πbar h a a' x ∂M.muO3 = 0 := by
  by_cases hO : IsEmpty O
  · have : IsEmpty (O × O × O) := inferInstance
    simp [integral_of_isEmpty]
  · obtain ⟨o₀⟩ := not_isEmpty_iff.mp hO
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf_bdd (o₀, o₀, o₀))
    have hc : Countable πbar.support := πbar.support_countable.to_subtype
    have hmeas_fOp := M.measurable_fOp A2 θ h a' hf_meas
    let g : O × O × O → ℝ := fun x ↦ M.fOp A2 θ h a' f x - f x
    have hg_meas : Measurable g := hmeas_fOp.sub hf_meas
    have hg_bdd : ∀ x, |g x| ≤ (A2.γ + 1) * B := fun x ↦ by
      dsimp [g]
      calc |M.fOp A2 θ h a' f x - f x|
          ≤ |M.fOp A2 θ h a' f x| + |f x| := abs_sub _ _
        _ ≤ A2.γ * B + B := add_le_add (M.fOp_abs_le A2 θ h a' hf_meas hf_bdd x) (hf_bdd x)
        _ = (A2.γ + 1) * B := by ring
    let F : πbar.support → O × O × O → ℝ := fun π x ↦
      g x * ((πbar π.1).toReal * M.obsTripleDet θ π.1 h a a' x)
    have hF_aesm : ∀ π : πbar.support, AEStronglyMeasurable (F π) M.muO3 := fun π ↦
      hg_meas.aestronglyMeasurable.mul
        ((M.integrable_obsTripleDet θ π.1 h a a').1.aestronglyMeasurable.const_mul _)
    have hF_tsum : (fun x ↦ g x * M.obsTripleMix θ πbar h a a' x) =
        fun x ↦ ∑' π : πbar.support, F π x := by
      ext x; rw [M.obsTripleMix_apply]
      have hsup : Function.support (fun π : DetPolicy O A ↦
          (πbar π).toReal * M.obsTripleDet θ π h a a' x) ⊆ πbar.support := by
        intro π hπ; by_contra hnot
        have h0 : πbar π = 0 := by simpa [PMF.mem_support_iff] using hnot
        simp [h0] at hπ
      rw [← tsum_subtype_eq_of_support_subset hsup, tsum_mul_left]
    have hF_bound : ∑' π : πbar.support, ∫⁻ x, ‖F π x‖ₑ ∂M.muO3 ≠ ∞ := by
      have hterm : ∀ π : πbar.support, ∫⁻ x, ‖F π x‖ₑ ∂M.muO3 ≤
          ENNReal.ofReal ((A2.γ + 1) * B) * πbar π.1 := fun π ↦ by
        have hdet := M.integrable_obsTripleDet θ π.1 h a a'
        have hle_pt : ∀ x, ‖F π x‖ₑ ≤ ENNReal.ofReal ((A2.γ + 1) * B) *
            (πbar π.1 * ENNReal.ofReal (M.obsTripleDet θ π.1 h a a' x)) := fun x ↦ by
          dsimp [F]
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul,
            abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg (M.obsTripleDet_nonneg θ π.1 h a a' x)]
          have h1 : |g x| * ((πbar π.1).toReal * M.obsTripleDet θ π.1 h a a' x) ≤
              ((A2.γ + 1) * B) * ((πbar π.1).toReal * M.obsTripleDet θ π.1 h a a' x) :=
            mul_le_mul_of_nonneg_right (hg_bdd x)
              (mul_nonneg ENNReal.toReal_nonneg (M.obsTripleDet_nonneg θ π.1 h a a' x))
          refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (add_nonneg A2.γ_pos.le zero_le_one) hB),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top πbar π.1)]
        refine (lintegral_mono hle_pt).trans ?_
        have hdet_lint : ∫⁻ x, ENNReal.ofReal (M.obsTripleDet θ π.1 h a a' x) ∂M.muO3 = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hdet.1
              (ae_of_all _ (M.obsTripleDet_nonneg θ π.1 h a a')),
            hdet.2, ENNReal.ofReal_one]
        have hm_det : AEMeasurable (fun x ↦ ENNReal.ofReal (M.obsTripleDet θ π.1 h a a' x))
            M.muO3 := hdet.1.aemeasurable.ennreal_ofReal
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (PMF.apply_ne_top πbar π.1), hdet_lint, mul_one]
      have hsum_le : ∑' π : πbar.support, ∫⁻ x, ‖F π x‖ₑ ∂M.muO3 ≤
          ENNReal.ofReal ((A2.γ + 1) * B) * 1 := by
        refine (tsum_le_tsum hterm).trans ?_
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have h1 : ∑' π : πbar.support, πbar π.1 = ∑' π : DetPolicy O A, πbar π :=
          tsum_subtype_eq_of_support_subset (fun _ h ↦ h)
        rw [h1, πbar.tsum_coe]
      exact ne_top_of_le_ne_top (by simp) hsum_le
    rw [show (fun x ↦ (M.fOp A2 θ h a' f x - f x) * M.obsTripleMix θ πbar h a a' x) =
        fun x ↦ ∑' π : πbar.support, F π x from hF_tsum,
      MeasureTheory.integral_tsum hF_aesm hF_bound]
    have hzero : ∀ π : πbar.support, ∫ x, F π x ∂M.muO3 = 0 := fun π ↦ by
      have hdet := (M.integrable_obsTripleDet θ π.1 h a a').1
      have h1 : Integrable (fun x ↦ M.fOp A2 θ h a' f x * M.obsTripleDet θ π.1 h a a' x) M.muO3 :=
        (hdet.norm.const_mul (A2.γ * B)).mono'
          (hmeas_fOp.aestronglyMeasurable.mul hdet.1) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (M.fOp_abs_le A2 θ h a' hf_meas hf_bdd x) (abs_nonneg _))
      have h2_int : Integrable (fun x ↦ f x * M.obsTripleDet θ π.1 h a a' x) M.muO3 :=
        (hdet.norm.const_mul B).mono' (hf_meas.aestronglyMeasurable.mul hdet.1)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _))
      have heq : F π = fun x ↦ (πbar π.1).toReal *
          (M.fOp A2 θ h a' f x * M.obsTripleDet θ π.1 h a a' x -
            f x * M.obsTripleDet θ π.1 h a a' x) := by
        ext x; dsimp [F, g]; ring
      rw [heq, integral_const_mul, integral_sub h1 h2_int,
        M.lemma_esteq_det A2 θ π.1 h2 hle a a' hf_meas hf_bdd, sub_self, mul_zero]
    simp [hzero]

/-- Estimating equation expressed as an expectation under `obsTripleMeasure`. -/
theorem lemma_esteq_g_measure [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    ∫ x, (M.fOp A2 θ h a' f x - f x) ∂(M.obsTripleMeasure θ πbar h a a') = 0 := by
  rw [obsTripleMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (M.measurable_obsTripleMix A1 h2 hle a a' πbar).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x ↦ (ENNReal.ofReal (M.obsTripleMix θ πbar h a a' x)).toReal •
      (M.fOp A2 θ h a' f x - f x)) =
      fun x ↦ (M.fOp A2 θ h a' f x - f x) * M.obsTripleMix θ πbar h a a' x := by
    ext x
    rw [ENNReal.toReal_ofReal (M.obsTripleMix_nonneg θ πbar h a a' x), smul_eq_mul, mul_comm]
  rw [heq]
  exact M.lemma_esteq_g A2 θ h2 hle a a' πbar hf_meas hf_bdd

/-- True-parameter estimating equation and sup-norm bound (`Lemma \ref{esteq-lemma}`). -/
theorem lemma_esteq [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    ∫ x, (M.fOp A2 M.thetaStar h a' f x - f x) *
        M.obsTripleMix M.thetaStar πbar h a a' x ∂M.muO3 = 0 ∧
      ∫ x, (M.fOp A2 M.thetaStar h a' f x - f x)
        ∂(M.obsTripleMeasure M.thetaStar πbar h a a') = 0 ∧
      ∀ x, |M.fOp A2 M.thetaStar h a' f x| ≤ A2.γ * B :=
  ⟨M.lemma_esteq_g A2 M.thetaStar h2 hle a a' πbar hf_meas hf_bdd,
   M.lemma_esteq_g_measure A2 M.thetaStar h2 hle a a' πbar hf_meas hf_bdd,
   M.fOp_abs_le A2 M.thetaStar h a' hf_meas hf_bdd⟩

/-! ### Adjoint Fixed-Point and $L^1$ Bound (`Lemma \ref{vop-lemma}`) -/

/-- The observation-triple density $\rho^{\theta, \overline{\pi}}_{h, a, a'}$ is an
$L^1(\mu_{\mathcal{O}}^3)$ fixed point of $\mathbb{V}^\theta_{h, a'}$ (`vop-lemma`). -/
theorem vOp_obsTripleMix_l1_eq_zero [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    ∫ x, |M.vOp A2 θ h a' (M.obsTripleMix θ πbar h a a') x -
      M.obsTripleMix θ πbar h a a' x| ∂M.muO3 = 0 := by
  let ρ : O × O × O → ℝ := M.obsTripleMix θ πbar h a a'
  have hρ_meas : Measurable ρ := M.measurable_obsTripleMix A1 h2 hle a a' πbar
  have hρ_int : Integrable ρ M.muO3 := M.integrable_obsTripleMix A1 h2 hle a a' πbar
  have hv_int := (M.vOp_l1_norm_le A2 θ h a' hρ_meas hρ_int).1
  have hv_meas := M.measurable_vOp A2 θ h a' hρ_meas
  let diff : O × O × O → ℝ := fun x ↦ M.vOp A2 θ h a' ρ x - ρ x
  let f : O × O × O → ℝ := fun x ↦ if 0 ≤ diff x then (1 : ℝ) else -1
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const (hv_meas.sub hρ_meas))
      measurable_const measurable_const
  have hf_bdd : ∀ y, |f y| ≤ 1 := fun y ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_diff : ∀ x, |diff x| = f x * diff x := fun x ↦ by
    dsimp [f]; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h0), neg_one_mul]
  have hf_v : Integrable (fun x ↦ f x * M.vOp A2 θ h a' ρ x) M.muO3 :=
    (hv_int.norm.const_mul 1).mono' (hf_meas.aestronglyMeasurable.mul hv_int.1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd x))
  have hf_ρ : Integrable (fun x ↦ f x * ρ x) M.muO3 :=
    (hρ_int.norm.const_mul 1).mono' (hf_meas.aestronglyMeasurable.mul hρ_int.1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd x))
  have hfOp_ρ : Integrable (fun x ↦ M.fOp A2 θ h a' f x * ρ x) M.muO3 :=
    (hρ_int.norm.const_mul (A2.γ * 1)).mono'
      ((M.measurable_fOp A2 θ h a' hf_meas).aestronglyMeasurable.mul hρ_int.1)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (M.fOp_abs_le A2 θ h a' hf_meas hf_bdd x) (abs_nonneg _))
  calc ∫ x, |diff x| ∂M.muO3
      = ∫ x, (f x * M.vOp A2 θ h a' ρ x - f x * ρ x) ∂M.muO3 :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hf_diff x]; dsimp [diff]; ring)
    _ = ∫ x, f x * M.vOp A2 θ h a' ρ x ∂M.muO3 - ∫ x, f x * ρ x ∂M.muO3 := integral_sub hf_v hf_ρ
    _ = ∫ x, M.fOp A2 θ h a' f x * ρ x ∂M.muO3 - ∫ x, f x * ρ x ∂M.muO3 := by
        rw [M.integral_mul_vOp_eq_fOp A2 θ h a' hf_meas hf_bdd hρ_meas hρ_int]
    _ = ∫ x, (M.fOp A2 θ h a' f x - f x) * ρ x ∂M.muO3 := by
        rw [← integral_sub hfOp_ρ hf_ρ]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = 0 := M.lemma_esteq_g A2 θ h2 hle a a' πbar hf_meas hf_bdd

/-- Almost-everywhere fixed-point identity
$\mathbb{V}^\theta_{h, a'} \rho^{\theta, \overline{\pi}}_{h, a, a'} =_{\mu_{\mathcal{O}}^3
\text{-a.e.}} \rho^{\theta, \overline{\pi}}_{h, a, a'}$. -/
theorem vOp_obsTripleMix_ae [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    M.vOp A2 θ h a' (M.obsTripleMix θ πbar h a a') =ᵐ[M.muO3]
      M.obsTripleMix θ πbar h a a' := by
  have hρ_meas : Measurable (M.obsTripleMix θ πbar h a a') :=
    M.measurable_obsTripleMix A1 h2 hle a a' πbar
  have hρ_int : Integrable (M.obsTripleMix θ πbar h a a') M.muO3 :=
    M.integrable_obsTripleMix A1 h2 hle a a' πbar
  have hv_int := (M.vOp_l1_norm_le A2 θ h a' hρ_meas hρ_int).1
  have hint_abs : Integrable (fun x ↦ |M.vOp A2 θ h a' (M.obsTripleMix θ πbar h a a') x -
      M.obsTripleMix θ πbar h a a' x|) M.muO3 := (hv_int.sub hρ_int).abs
  have hae : (fun x ↦ |M.vOp A2 θ h a' (M.obsTripleMix θ πbar h a a') x -
      M.obsTripleMix θ πbar h a a' x|) =ᵐ[M.muO3] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hint_abs).mp
      (M.vOp_obsTripleMix_l1_eq_zero A2 θ h2 hle a a' πbar)
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Combined statement of `Lemma \ref{vop-lemma}`: fixed-point $L^1$ zero error and
$1 \to 1$ operator bound for $\mathbb{V}^\theta_{h, a'}$. -/
theorem lemma_vop [Finite A] [MeasurableSingletonClass A]
    (A2 : M.HasInvertibleEmission A1) (θ : Θ)
    {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H) (a a' : A) (πbar : MixingPolicy O A) :
    ∫ x, |M.vOp A2 θ h a' (M.obsTripleMix θ πbar h a a') x -
      M.obsTripleMix θ πbar h a a' x| ∂M.muO3 = 0 ∧
      ∀ {ρ : O × O × O → ℝ}, Measurable ρ → Integrable ρ M.muO3 →
        Integrable (M.vOp A2 θ h a' ρ) M.muO3 ∧
          ∫ x, |M.vOp A2 θ h a' ρ x| ∂M.muO3 ≤ A2.γ * ∫ x, |ρ x| ∂M.muO3 :=
  ⟨M.vOp_obsTripleMix_l1_eq_zero A2 θ h2 hle a a' πbar,
   fun hρ_meas hρ_int ↦ M.vOp_l1_norm_le A2 θ h a' hρ_meas hρ_int⟩

end EstEq

end EpisodicPOMDP

end Papers.arxiv_2204_09787
