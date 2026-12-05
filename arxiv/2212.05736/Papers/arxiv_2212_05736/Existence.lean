module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.PicardTrajectories
public import Papers.arxiv_2212_05736.Stackelberg
public import Papers.arxiv_2212_05736.Stability

import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Existence of Motions and Unconditional Stackelberg Equilibria

This module formalizes the existence proof of Theorem 4.1 in Section 5 and derives the
unconditional existence of Stackelberg solutions
(Theorem 7.2) of Yurii Averboukh, *"Stability analysis of mean field
type control system with major agent"* (`arXiv:2212.05736v1`,
`averboukh-stability_DI_ab.tex`):

1. **Existence of motions (`exists_isMotion`, Theorem 4.1)**:
   Extracts a convergent subsequence of the Euler-delay approximations
   $(\hat{\chi}^{N_k}, \hat{y}^{N_k})$ in $\mathcal{P}^p(C([0, T]; \mathbb{R}^d)) \times
   C([0, T]; \mathbb{R}^{d'})$, sets $m(t) = e_t \sharp \chi$, passes to the limit in the
   major-agent integral equation to obtain $y = \mathscr{T}^0[g, m, y_0, \zeta]$, and proves
   $W_p(\mathscr{T}_0[f, m, y, \cdot, \cdot, \zeta] \sharp \alpha, \hat{\chi}^{N_k}) \to 0$ via
   tail-moment control and Gronwall's inequality.
2. **Canonical solution map and unconditional Stackelberg equilibrium (`motionPair`,
   `exists_stackelbergSolution_of_SLLL0`, Theorem 7.2)**:
   Combines `exists_isMotion`, `isMotion_unique`, `tendsto_motion_of_tendsto_data` (Theorem 4.3),
   and `exists_stackelbergSolution`.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Section 4 / Section 5 (`\label{th:existence}`, Theorem 4.1 Existence): `exists_isMotion`.
* Section 4 / Section 7 (`\label{th:Stackelberg}`, Theorem 7.2 unconditional):
  `exists_stackelbergSolution_of_SLLL0`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2212_05736

section MotionExistence

variable {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

private def evalCurveWass (hp0 : p ≠ 0) (hp : p ≠ ∞) (t : TimeInterval T)
    (χ : TauCeti.WassersteinSpace p (CurveSpace T d)) : WassSpace p d :=
  TauCeti.WassersteinSpace.mk ((χ : ProbabilityMeasure (CurveSpace T d)).map (evalAt t)) (by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp (0 : StateSpace d),
      ProbabilityMeasure.toMeasure_map (f := evalAt t),
      lintegral_map (by fun_prop) (continuous_evalAt t).measurable]
    have hfin := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp
      (0 : CurveSpace T d) _).mp (TauCeti.WassersteinSpace.hasFiniteMoment χ)
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun x ↦ ?_)
    refine ENNReal.rpow_le_rpow ?_ hq_pos.le
    rw [edist_zero_left, edist_zero_left, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
      coe_nnNorm, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm x t))

omit [Fact (1 ≤ p)] in
@[simp]
private lemma coe_evalCurveWass (hp0 : p ≠ 0) (hp : p ≠ ∞) (t : TimeInterval T)
    (χ : TauCeti.WassersteinSpace p (CurveSpace T d)) :
    (evalCurveWass hp0 hp t χ : ProbabilityMeasure (StateSpace d)) =
      (χ : ProbabilityMeasure (CurveSpace T d)).map (evalAt t) :=
  TauCeti.WassersteinSpace.coe_mk _ _

private lemma dist_evalCurveWass_le (hp0 : p ≠ 0) (hp : p ≠ ∞) (t : TimeInterval T)
    (χ₁ χ₂ : TauCeti.WassersteinSpace p (CurveSpace T d)) :
    dist (evalCurveWass hp0 hp t χ₁) (evalCurveWass hp0 hp t χ₂) ≤ dist χ₁ χ₂ := by
  let μ₁ : Measure (CurveSpace T d) :=
    ((χ₁ : ProbabilityMeasure (CurveSpace T d)) : Measure _)
  let μ₂ : Measure (CurveSpace T d) :=
    ((χ₂ : ProbabilityMeasure (CurveSpace T d)) : Measure _)
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    hp0 hp μ₁ μ₂ ⟨μ₁.prod μ₂, ⟨by simp [Measure.fst], by simp [Measure.snd]⟩⟩
  have hfin_χ : wassersteinEDist p μ₁ μ₂ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (TauCeti.WassersteinSpace.hasFiniteMoment χ₁)).mp
      (TauCeti.WassersteinSpace.hasFiniteMoment χ₂)
  have hmeas_ed : AEStronglyMeasurable
      (fun q : CurveSpace T d × CurveSpace T d ↦ edist (q.1 t) (q.2 t)) π :=
    (continuous_edist.comp (((continuous_evalAt t).comp continuous_fst).prodMk
      ((continuous_evalAt t).comp continuous_snd))).aestronglyMeasurable
  have hfin_π : eLpNorm (fun q : CurveSpace T d × CurveSpace T d ↦ edist (q.1 t) (q.2 t)) p π ≠ ∞ :=
    ne_top_of_le_ne_top (hπ_opt ▸ hfin_χ) (eLpNorm_mono_eNorm hmeas_ed fun q ↦ by
      rw [eNorm_eq_self, eNorm_eq_self, edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist t))
  have h1 := dist_map_le_eLpNorm_coupling hπ (continuous_evalAt t).measurable
    (continuous_evalAt t).measurable
    (by rw [coe_evalCurveWass hp0 hp, ProbabilityMeasure.toMeasure_map (f := evalAt t)])
    (by rw [coe_evalCurveWass hp0 hp, ProbabilityMeasure.toMeasure_map (f := evalAt t)]) hfin_π
  refine h1.trans ?_
  rw [TauCeti.WassersteinSpace.dist_def]
  refine ENNReal.toReal_mono hfin_χ ?_
  rw [← hπ_opt]
  exact eLpNorm_mono_eNorm hmeas_ed fun q ↦ by
    rw [eNorm_eq_self, eNorm_eq_self, edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist t)

private lemma eulerApproxMeasure_eq_evalCurveWass (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (t : TimeInterval T) :
    eulerApproxMeasure hT hN f g y₀ α ζ t =
      evalCurveWass hp0 hp t (eulerApproxWass hA hf hg hp0 hp hT hN y₀ α ζ) := by
  refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [eulerApproxMeasure_eq_map_evalAt, coe_evalCurveWass hp0 hp,
    ProbabilityMeasure.toMeasure_map (f := evalAt t), coe_eulerApproxWass,
    eulerApproxLaw_toMeasure]

/-- Passing to the limit along a convergent Euler-delay subsequence yields `IsMajorTraj`. -/
private lemma isMajorTraj_of_tendsto_eulerApprox (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 0 < N k)
    (hN_tendsto : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (𝓝 0))
    {χ : TauCeti.WassersteinSpace p (CurveSpace T d)}
    {m : C(TimeInterval T, WassSpace p d)}
    (hm_def : ∀ t : TimeInterval T, m t = evalCurveWass hp0 hp t χ)
    {y : CurveSpace T d'}
    (hχ_lim : Tendsto (fun k ↦
      eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) atTop (𝓝 χ))
    (hy_lim : Tendsto (fun k ↦
      eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) atTop (𝓝 y)) :
    IsMajorTraj g m y₀ ζ y := by
  let My : ℝ := (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
  let Ly : ℝ≥0 := ⟨A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)),
    by have := momentNorm_nonneg p m₀; positivity⟩
  let Lm : ℝ := 2 * A * (1 + A * T * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
    (2 * A * Real.exp (A * T)) * momentNorm p m₀
  have hLm_nn : 0 ≤ Lm := by have := momentNorm_nonneg p m₀; positivity
  have hm_dist_le : ∀ (k : ℕ) (t : TimeInterval T),
      dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t) (m t) ≤
        dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ := by
    intro k t
    rw [hm_def t, eulerApproxMeasure_eq_evalCurveWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ t]
    exact dist_evalCurveWass_le hp0 hp t _ χ
  have hy_bnd : ∀ (k : ℕ) (t : TimeInterval T),
      ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t‖ ≤ My := by
    intro k t
    have hb := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT (hN_pos k) y₀ α ζ t
    have hm_nn := momentNorm_nonneg p (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t)
    have hmon : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤ My :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    linarith
  have hm_bnd : ∀ (k : ℕ) (t : TimeInterval T),
      momentNorm p (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t) ≤ My := by
    intro k t
    have hb := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT (hN_pos k) y₀ α ζ t
    have hy_nn := norm_nonneg (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t)
    have hmon : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤ My :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    linarith
  have hy_ball : ∀ t : TimeInterval T, ‖y t‖ ≤ My := fun t ↦
    le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp
      ((continuous_evalAt t).continuousAt.tendsto.comp hy_lim)) fun k ↦ hy_bnd k t
  have hm_ball : ∀ t : TimeInterval T, momentNorm p (m t) ≤ My := by
    intro t
    have hm_c : Continuous fun w : WassSpace p d ↦ momentNorm p w := by
      simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist continuous_id
    have hm_t_lim : Tendsto (fun k ↦ eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t)
        atTop (𝓝 (m t)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ hm_dist_le k t) (tendsto_iff_dist_tendsto_zero.mp hχ_lim))
    exact le_of_tendsto' (hm_c.continuousAt.tendsto.comp hm_t_lim) fun k ↦ hm_bnd k t
  obtain ⟨B', hB', hLip_g⟩ := hg.2 My
  intro t
  have hmeas_t : MeasurableSet {q : TimeInterval T × V | q.1.1 ≤ t.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  let G : TimeInterval T × V → StateSpace d' := fun q ↦ g.g q.1 (y q.1) (m q.1) q.2
  have hG_c : Continuous G :=
    g.continuous_g.comp (continuous_fst.prodMk ((y.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk continuous_snd)))
  let rhs_k : ℕ → StateSpace d' := fun k ↦
    y₀ + ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1},
      g.g q.1 (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ (delayTime hT (hN_pos k) q.1.1))
        (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ (delayTime hT (hN_pos k) q.1.1)) q.2
        ∂ζ.measure
  have heq_k : ∀ k, eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t = rhs_k k := fun k ↦
    eulerApproxMajor_eq_add_integral hA hf hT (hN_pos k) g y₀ α ζ t
  have hlim1 : Tendsto (fun k ↦ rhs_k k) atTop (𝓝 (y t)) := by
    have h1 : Tendsto (fun k ↦ eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t) atTop (𝓝 (y t)) :=
      (continuous_evalAt t).continuousAt.tendsto.comp hy_lim
    simpa only [heq_k] using h1
  let ζM : Measure (TimeInterval T × V) := ζ.measure
  let Cζ : ℝ := (ζM Set.univ).toReal
  have hCζ : 0 ≤ Cζ := ENNReal.toReal_nonneg
  have hlim2 : Tendsto (fun k ↦ rhs_k k) atTop
      (𝓝 (y₀ + ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, G q ∂ζM)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    let err : ℕ → ℝ := fun k ↦
      (B' * ((Ly : ℝ) * (T / (N k : ℝ)) +
        dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y +
        Lm * (T / (N k : ℝ)) +
        dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ)) * Cζ
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h0 : (B' * ((Ly : ℝ) * 0 + 0 + Lm * 0 + 0)) * Cζ = 0 := by ring
      rw [← h0]
      exact (((((hN_tendsto.const_mul (Ly : ℝ)).add
        (tendsto_iff_dist_tendsto_zero.mp hy_lim)).add
        (hN_tendsto.const_mul Lm)).add
        (tendsto_iff_dist_tendsto_zero.mp hχ_lim)).const_mul B').mul_const Cζ
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) herr_lim
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    let Gk : TimeInterval T × V → StateSpace d' := fun q ↦
      g.g q.1 (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ (delayTime hT (hN_pos k) q.1.1))
        (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ (delayTime hT (hN_pos k) q.1.1)) q.2
    have hGk_c : Continuous Gk :=
      continuous_g_delay hT (hN_pos k) g (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ)
        (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ)
    rw [← integral_sub (integrable_of_continuous_relaxedControl ζ hGk_c).integrableOn
      (integrable_of_continuous_relaxedControl ζ hG_c).integrableOn]
    calc ‖∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, (Gk q - G q) ∂ζM‖
        ≤ ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, ‖Gk q - G q‖ ∂ζM :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in {q : TimeInterval T × V | q.1.1 ≤ t.1},
            B' * ((Ly : ℝ) * (T / (N k : ℝ)) +
              dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y +
              Lm * (T / (N k : ℝ)) +
              dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ) ∂ζM := by
          refine setIntegral_mono_on
            (integrable_of_continuous_relaxedControl ζ (hGk_c.sub hG_c).norm).integrableOn
            (integrable_const _) hmeas_t fun q _ ↦ ?_
          let dq := delayTime hT (hN_pos k) q.1.1
          have hg1 := hLip_g q.1
            (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ dq) (y q.1)
            (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ dq) (m q.1) q.2
            (hy_bnd k dq) (hy_ball q.1) (hm_bnd k dq) (hm_ball q.1)
          have hdd : dist dq q.1 ≤ T / (N k : ℝ) := dist_delayTime_self_le hT (hN_pos k) q.1
          have hlip_y := lipschitzWith_eulerApproxMajor hA hf hg hp hT (hN_pos k) y₀ α ζ
          have hlip_m := lipschitzWith_eulerApproxMeasure hA hf hg hp hT (hN_pos k) y₀ α ζ
          have hy_diff : ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ dq - y q.1‖ ≤
              (Ly : ℝ) * (T / (N k : ℝ)) +
                dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y := by
            calc ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ dq - y q.1‖
                ≤ ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ dq -
                      eulerApproxMajor hT (hN_pos k) f g y₀ α ζ q.1‖ +
                    ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ q.1 - y q.1‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (Ly : ℝ) * dist dq q.1 +
                    dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ q.1) (y q.1) := by
                  rw [dist_eq_norm]
                  exact add_le_add (hlip_y.dist_le_mul dq q.1) le_rfl
              _ ≤ (Ly : ℝ) * (T / (N k : ℝ)) +
                    dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y :=
                  add_le_add (mul_le_mul_of_nonneg_left hdd Ly.2)
                    (ContinuousMap.dist_apply_le_dist q.1)
          have hm_diff : dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ dq) (m q.1) ≤
              Lm * (T / (N k : ℝ)) +
                dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ := by
            calc dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ dq) (m q.1)
                ≤ dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ dq)
                    (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ q.1) +
                  dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ q.1) (m q.1) :=
                  dist_triangle _ _ _
              _ ≤ Lm * dist dq q.1 +
                    dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ :=
                  add_le_add (hlip_m.dist_le_mul dq q.1) (hm_dist_le k q.1)
              _ ≤ Lm * (T / (N k : ℝ)) +
                    dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ := by gcongr
          exact hg1.trans (mul_le_mul_of_nonneg_left (by linarith) hB')
      _ = (B' * ((Ly : ℝ) * (T / (N k : ℝ)) +
            dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y +
            Lm * (T / (N k : ℝ)) +
            dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ)) *
          (ζM {q : TimeInterval T × V | q.1.1 ≤ t.1}).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ err k := by
          dsimp only [err, Cζ]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top ζM _) (measure_mono (subset_univ _)))
            (by positivity)
  rw [← RelaxedControl.measure_def]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Uniform curve supremum bound between `minorTrajOp hf hT m y ζ z` and `eulerApproxCurve` on
initial states `‖z.1‖ ≤ C`. -/
private lemma dist_minorTrajOp_eulerApproxCurve_le (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    {c_bnd : ℝ} (hm_ball : ∀ t : TimeInterval T, momentNorm p (m t) ≤ c_bnd)
    (hy_ball : ∀ t : TimeInterval T, ‖y t‖ ≤ c_bnd)
    (hm_bnd : ∀ t : TimeInterval T,
      momentNorm p (eulerApproxMeasure hT hN f g y₀ α ζ t) ≤ c_bnd)
    (hy_bnd : ∀ t : TimeInterval T, ‖eulerApproxMajor hT hN f g y₀ α ζ t‖ ≤ c_bnd)
    {BI BII : ℝ} (hBI : 0 ≤ BI) (hBII : 0 ≤ BII)
    (hLip_fI : ∀ t x₁ x₂ m₁ m₂ y₁ y₂ u,
      momentNorm p m₁ ≤ c_bnd → momentNorm p m₂ ≤ c_bnd → ‖y₁‖ ≤ c_bnd → ‖y₂‖ ≤ c_bnd →
      ‖f.fI t x₁ m₁ y₁ u - f.fI t x₂ m₂ y₂ u‖ ≤ BI * (‖x₁ - x₂‖ + dist m₁ m₂ + ‖y₁ - y₂‖))
    (hLip_fII : ∀ t x₁ x₂ m₁ m₂ y₁ y₂ v,
      momentNorm p m₁ ≤ c_bnd → momentNorm p m₂ ≤ c_bnd → ‖y₁‖ ≤ c_bnd → ‖y₂‖ ≤ c_bnd →
      ‖f.fII t x₁ m₁ y₁ v - f.fII t x₂ m₂ y₂ v‖ ≤ BII * (‖x₁ - x₂‖ + dist m₁ m₂ + ‖y₁ - y₂‖))
    {C : ℝ} (hC : 0 ≤ C) {z : StateSpace d × RelaxedControl T U} (hz : ‖z.1‖ ≤ C)
    {eps_m : ℝ} (heps_m : ∀ t : TimeInterval T,
      dist (eulerApproxMeasure hT hN f g y₀ α ζ t) (m t) ≤ eps_m) :
    dist (minorTrajOp hf hT m y ζ z) (eulerApproxCurve hT hN f g y₀ α ζ z) ≤
      T * (BI + BII) *
        ((2 * A * (1 + (C + A * T) * Real.exp (A * T) +
            2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
          A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
          (2 * A * (1 + A * T * Real.exp (A * T) +
              2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
            (2 * A * Real.exp (A * T)) * momentNorm p m₀)) * (T / (N : ℝ)) +
          dist (eulerApproxMajor hT hN f g y₀ α ζ) y + eps_m) *
        Real.exp ((BI + BII) * T) := by
  let T₀ := minorTrajOp hf hT m y ζ
  let Φk := eulerApproxCurve hT hN f g y₀ α ζ
  let Lf : ℝ := BI + BII
  have hLf : 0 ≤ Lf := add_nonneg hBI hBII
  let LxC : ℝ := 2 * A * (1 + (C + A * T) * Real.exp (A * T) +
    2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))
  let Ly : ℝ := A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))
  let Lm : ℝ := 2 * A * (1 + A * T * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
    (2 * A * Real.exp (A * T)) * momentNorm p m₀
  have hLxC : 0 ≤ LxC := by have := momentNorm_nonneg p m₀; positivity
  have hLy : 0 ≤ Ly := by have := momentNorm_nonneg p m₀; positivity
  have hLm : 0 ≤ Lm := by have := momentNorm_nonneg p m₀; positivity
  let η_err : ℝ := (LxC + Ly + Lm) * (T / (N : ℝ)) +
    dist (eulerApproxMajor hT hN f g y₀ α ζ) y + eps_m
  have hη_nn : 0 ≤ η_err := by
    have : 0 ≤ eps_m := dist_nonneg.trans (heps_m ⟨0, ⟨le_rfl, hT.le⟩⟩)
    positivity
  let δk : ℝ := T * Lf * η_err
  have hδk_nn : 0 ≤ δk := by positivity
  let M_rhs : ℝ := δk * Real.exp (Lf * T)
  have hMrhs_nn : 0 ≤ M_rhs := mul_nonneg hδk_nn (Real.exp_nonneg _)
  change dist (T₀ z) (Φk z) ≤ M_rhs
  rw [ContinuousMap.dist_le hMrhs_nn]
  intro t
  change ‖T₀ z t - Φk z t‖ ≤ M_rhs
  let u : ℝ → ℝ := fun s ↦ ‖T₀ z (clampTime hT.le s) - Φk z (clampTime hT.le s)‖
  have hu_c : Continuous u :=
    (continuous_norm.comp ((T₀ z).continuous.sub (Φk z).continuous)).comp
      (continuous_clampTime hT.le)
  have hlip_x := lipschitzWith_eulerApproxMinor_of_norm_le hA hC hf hg hp hT hN y₀ α ζ hz z.2
  have hlip_y := lipschitzWith_eulerApproxMajor hA hf hg hp hT hN y₀ α ζ
  have hlip_m := lipschitzWith_eulerApproxMeasure hA hf hg hp hT hN y₀ α ζ
  have hgron_z : ∀ s ∈ Set.Icc (0 : ℝ) T, u s ≤ δk + Lf * ∫ τ in (0 : ℝ)..s, u τ := by
    intro s hs
    let r : TimeInterval T := ⟨s, hs⟩
    dsimp only [u]
    rw [clampTime_of_mem hT.le hs]
    have hT0_r := isMinorTraj_minorTrajOp hf hT m y ζ z r
    have hΦ_r : Φk (z.1, z.2) r = z.1 +
        (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1},
          f.fI q.1 (Φk (z.1, z.2) (delayTime hT hN q.1.1))
            (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
            (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
        (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1},
          f.fII q.1 (Φk (z.1, z.2) (delayTime hT hN q.1.1))
            (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
            (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2 ∂ζ.measure) := by
      dsimp only [Φk]
      rw [eulerApproxCurve_apply]
      simpa only [eulerApproxCurve_apply] using
        eulerApproxMinor_eq_add_integral hA hf hT hN g y₀ α ζ r z.1 z.2
    rw [hT0_r, hΦ_r, ← RelaxedControl.measure_def, ← RelaxedControl.measure_def]
    let ΦI_a : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1 (T₀ z q.1) (m q.1) (y q.1) q.2
    let ΦI_b : TimeInterval T × U → StateSpace d := fun q ↦
      f.fI q.1 (Φk z (delayTime hT hN q.1.1))
        (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
        (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2
    let ΦII_a : TimeInterval T × V → StateSpace d :=
      fun q ↦ f.fII q.1 (T₀ z q.1) (m q.1) (y q.1) q.2
    let ΦII_b : TimeInterval T × V → StateSpace d := fun q ↦
      f.fII q.1 (Φk z (delayTime hT hN q.1.1))
        (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
        (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2
    have hΦIa_c : Continuous ΦI_a :=
      f.continuous_fI.comp (continuous_fst.prodMk (((T₀ z).continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hΦIb_c : Continuous ΦI_b :=
      continuous_fI_delay hT hN f (Φk z)
        (eulerApproxMeasure hT hN f g y₀ α ζ) (eulerApproxMajor hT hN f g y₀ α ζ)
    have hΦIIa_c : Continuous ΦII_a :=
      f.continuous_fII.comp (continuous_fst.prodMk (((T₀ z).continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hΦIIb_c : Continuous ΦII_b :=
      continuous_fII_delay hT hN f (Φk z)
        (eulerApproxMeasure hT hN f g y₀ α ζ) (eulerApproxMajor hT hN f g y₀ α ζ)
    have hmeas_U : MeasurableSet {q : TimeInterval T × U | q.1.1 ≤ r.1} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
    have hmeas_V : MeasurableSet {q : TimeInterval T × V | q.1.1 ≤ r.1} :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
    have harg_bnd : ∀ q₁ : TimeInterval T,
        ‖T₀ z q₁ - Φk z (delayTime hT hN q₁.1)‖ +
          dist (m q₁) (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q₁.1)) +
          ‖y q₁ - eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q₁.1)‖ ≤
        ‖T₀ z q₁ - Φk z q₁‖ + η_err := by
      intro q₁
      let dq := delayTime hT hN q₁.1
      have hdd : dist dq q₁ ≤ T / (N : ℝ) := dist_delayTime_self_le hT hN q₁
      have hx_part : ‖T₀ z q₁ - Φk z dq‖ ≤ ‖T₀ z q₁ - Φk z q₁‖ + LxC * (T / (N : ℝ)) := by
        calc ‖T₀ z q₁ - Φk z dq‖
            ≤ ‖T₀ z q₁ - Φk z q₁‖ + ‖Φk z q₁ - Φk z dq‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖T₀ z q₁ - Φk z q₁‖ + LxC * dist q₁ dq :=
              add_le_add le_rfl (hlip_x.dist_le_mul q₁ dq)
          _ ≤ ‖T₀ z q₁ - Φk z q₁‖ + LxC * (T / (N : ℝ)) := by rw [dist_comm]; gcongr
      have hm_part : dist (m q₁) (eulerApproxMeasure hT hN f g y₀ α ζ dq) ≤
          Lm * (T / (N : ℝ)) + eps_m := by
        rw [dist_comm]
        calc dist (eulerApproxMeasure hT hN f g y₀ α ζ dq) (m q₁)
            ≤ dist (eulerApproxMeasure hT hN f g y₀ α ζ dq)
                (eulerApproxMeasure hT hN f g y₀ α ζ q₁) +
              dist (eulerApproxMeasure hT hN f g y₀ α ζ q₁) (m q₁) := dist_triangle _ _ _
          _ ≤ Lm * dist dq q₁ + eps_m := add_le_add (hlip_m.dist_le_mul dq q₁) (heps_m q₁)
          _ ≤ Lm * (T / (N : ℝ)) + eps_m := by gcongr
      have hy_part : ‖y q₁ - eulerApproxMajor hT hN f g y₀ α ζ dq‖ ≤
          Ly * (T / (N : ℝ)) + dist (eulerApproxMajor hT hN f g y₀ α ζ) y := by
        rw [norm_sub_rev]
        calc ‖eulerApproxMajor hT hN f g y₀ α ζ dq - y q₁‖
            ≤ ‖eulerApproxMajor hT hN f g y₀ α ζ dq - eulerApproxMajor hT hN f g y₀ α ζ q₁‖ +
                ‖eulerApproxMajor hT hN f g y₀ α ζ q₁ - y q₁‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ Ly * dist dq q₁ + dist (eulerApproxMajor hT hN f g y₀ α ζ q₁) (y q₁) := by
              rw [dist_eq_norm]
              exact add_le_add (hlip_y.dist_le_mul dq q₁) le_rfl
          _ ≤ Ly * (T / (N : ℝ)) + dist (eulerApproxMajor hT hN f g y₀ α ζ) y :=
              add_le_add (mul_le_mul_of_nonneg_left hdd hLy)
                (ContinuousMap.dist_apply_le_dist q₁)
      dsimp only [η_err]; linarith
    have hint_c : Continuous fun q₁ : TimeInterval T ↦ ‖T₀ z q₁ - Φk z q₁‖ + η_err :=
      (continuous_norm.comp ((T₀ z).continuous.sub (Φk z).continuous)).add continuous_const
    have hI_le : ‖(∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_a q ∂z.2.measure) -
          (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_b q ∂z.2.measure)‖ ≤
        BI * ((∫ τ in (0 : ℝ)..s, ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖) +
          η_err * s) := by
      rw [← integral_sub (integrable_of_continuous_relaxedControl z.2 hΦIa_c).integrableOn
        (integrable_of_continuous_relaxedControl z.2 hΦIb_c).integrableOn]
      calc ‖∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, (ΦI_a q - ΦI_b q) ∂z.2.measure‖
          ≤ ∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ‖ΦI_a q - ΦI_b q‖ ∂z.2.measure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1},
              BI * (‖T₀ z q.1 - Φk z q.1‖ + η_err) ∂z.2.measure := by
            refine setIntegral_mono_on
              (integrable_of_continuous_relaxedControl z.2 (hΦIa_c.sub hΦIb_c).norm).integrableOn
              (integrable_of_continuous_relaxedControl z.2
                (continuous_const.mul (hint_c.comp continuous_fst))).integrableOn
              hmeas_U fun q _ ↦ ?_
            let dq := delayTime hT hN q.1.1
            have h1 := hLip_fI q.1 (T₀ z q.1) (Φk z dq) (m q.1)
              (eulerApproxMeasure hT hN f g y₀ α ζ dq) (y q.1)
              (eulerApproxMajor hT hN f g y₀ α ζ dq) q.2
              (hm_ball q.1) (hm_bnd dq) (hy_ball q.1) (hy_bnd dq)
            exact h1.trans (mul_le_mul_of_nonneg_left (harg_bnd q.1) hBI)
        _ = BI * ∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1},
              (‖T₀ z q.1 - Φk z q.1‖ + η_err) ∂z.2.measure := integral_const_mul _ _
        _ = BI * ∫ τ in (0 : ℝ)..s,
              (‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖ + η_err) := by
            rw [RelaxedControl.measure_def, setIntegral_relaxedControl_fst hT.le z.2 r hint_c]
        _ = BI * ((∫ τ in (0 : ℝ)..s, ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖) +
              η_err * s) := by
            rw [intervalIntegral.integral_add (hu_c.intervalIntegrable 0 s)
                intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm s η_err]
    have hII_le : ‖(∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_a q ∂ζ.measure) -
          (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_b q ∂ζ.measure)‖ ≤
        BII * ((∫ τ in (0 : ℝ)..s, ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖) +
          η_err * s) := by
      rw [← integral_sub (integrable_of_continuous_relaxedControl ζ hΦIIa_c).integrableOn
        (integrable_of_continuous_relaxedControl ζ hΦIIb_c).integrableOn]
      calc ‖∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, (ΦII_a q - ΦII_b q) ∂ζ.measure‖
          ≤ ∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ‖ΦII_a q - ΦII_b q‖ ∂ζ.measure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1},
              BII * (‖T₀ z q.1 - Φk z q.1‖ + η_err) ∂ζ.measure := by
            refine setIntegral_mono_on
              (integrable_of_continuous_relaxedControl ζ (hΦIIa_c.sub hΦIIb_c).norm).integrableOn
              (integrable_of_continuous_relaxedControl ζ
                (continuous_const.mul (hint_c.comp continuous_fst))).integrableOn
              hmeas_V fun q _ ↦ ?_
            let dq := delayTime hT hN q.1.1
            have h1 := hLip_fII q.1 (T₀ z q.1) (Φk z dq) (m q.1)
              (eulerApproxMeasure hT hN f g y₀ α ζ dq) (y q.1)
              (eulerApproxMajor hT hN f g y₀ α ζ dq) q.2
              (hm_ball q.1) (hm_bnd dq) (hy_ball q.1) (hy_bnd dq)
            exact h1.trans (mul_le_mul_of_nonneg_left (harg_bnd q.1) hBII)
        _ = BII * ∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1},
              (‖T₀ z q.1 - Φk z q.1‖ + η_err) ∂ζ.measure := integral_const_mul _ _
        _ = BII * ∫ τ in (0 : ℝ)..s,
              (‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖ + η_err) := by
            rw [RelaxedControl.measure_def, setIntegral_relaxedControl_fst hT.le ζ r hint_c]
        _ = BII * ((∫ τ in (0 : ℝ)..s, ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖) +
              η_err * s) := by
            rw [intervalIntegral.integral_add (hu_c.intervalIntegrable 0 s)
                intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm s η_err]
    have heq_sub : (z.1 + (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_a q ∂z.2.measure) +
          (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_a q ∂ζ.measure)) -
        (z.1 + (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_b q ∂z.2.measure) +
          (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_b q ∂ζ.measure)) =
        ((∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_a q ∂z.2.measure) -
          (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_b q ∂z.2.measure)) +
        ((∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_a q ∂ζ.measure) -
          (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_b q ∂ζ.measure)) := by abel
    rw [heq_sub]
    calc ‖((∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_a q ∂z.2.measure) -
            (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_b q ∂z.2.measure)) +
          ((∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_a q ∂ζ.measure) -
            (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_b q ∂ζ.measure))‖
        ≤ ‖(∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_a q ∂z.2.measure) -
              (∫ q in {q : TimeInterval T × U | q.1.1 ≤ r.1}, ΦI_b q ∂z.2.measure)‖ +
            ‖(∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_a q ∂ζ.measure) -
              (∫ q in {q : TimeInterval T × V | q.1.1 ≤ r.1}, ΦII_b q ∂ζ.measure)‖ :=
          norm_add_le _ _
      _ ≤ Lf * ((∫ τ in (0 : ℝ)..s,
            ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖) + η_err * s) := by
          dsimp only [Lf]; linarith [hI_le, hII_le]
      _ ≤ δk + Lf * ∫ τ in (0 : ℝ)..s,
            ‖T₀ z (clampTime hT.le τ) - Φk z (clampTime hT.le τ)‖ := by
          have hle_T : η_err * s ≤ η_err * T := mul_le_mul_of_nonneg_left hs.2 hη_nn
          dsimp only [δk]; nlinarith
  have h1 := TauCeti.le_mul_exp_of_le_add_mul_integral hu_c.continuousOn hLf hgron_z t.1 t.2
  dsimp only [u] at h1
  rw [clampTime_of_mem hT.le t.2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [t.2.2])) hδk_nn)

/-- Identification of the limit curve law $\chi$ with
$(minorTrajOp\ hf\ hT\ m\ y\ \zeta) \sharp \alpha$ via $W_p$ convergence of $\hat{\chi}^{N_k}$. -/
private lemma measure_eq_map_minorTrajOp_of_tendsto_eulerApprox (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 0 < N k)
    (hN_tendsto : Tendsto (fun k ↦ T / (N k : ℝ)) atTop (𝓝 0))
    {χ : TauCeti.WassersteinSpace p (CurveSpace T d)}
    {m : C(TimeInterval T, WassSpace p d)}
    (hm_def : ∀ t : TimeInterval T, m t = evalCurveWass hp0 hp t χ)
    {y : CurveSpace T d'}
    (hχ_lim : Tendsto (fun k ↦
      eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) atTop (𝓝 χ))
    (hy_lim : Tendsto (fun k ↦
      eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) atTop (𝓝 y)) :
    ((χ : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d)) =
      (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
        Measure (StateSpace d × RelaxedControl T U)).map (minorTrajOp hf hT m y ζ)) := by
  let My : ℝ := (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
  have hm_dist_le : ∀ (k : ℕ) (t : TimeInterval T),
      dist (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t) (m t) ≤
        dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ := by
    intro k t
    rw [hm_def t, eulerApproxMeasure_eq_evalCurveWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ t]
    exact dist_evalCurveWass_le hp0 hp t _ χ
  have hy_bnd : ∀ (k : ℕ) (t : TimeInterval T),
      ‖eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t‖ ≤ My := by
    intro k t
    have hb := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT (hN_pos k) y₀ α ζ t
    have hm_nn := momentNorm_nonneg p (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t)
    have hmon : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤ My :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    linarith
  have hm_bnd : ∀ (k : ℕ) (t : TimeInterval T),
      momentNorm p (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t) ≤ My := by
    intro k t
    have hb := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT (hN_pos k) y₀ α ζ t
    have hy_nn := norm_nonneg (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ t)
    have hmon : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤ My :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    linarith
  have hy_ball : ∀ t : TimeInterval T, ‖y t‖ ≤ My := fun t ↦
    le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp
      ((continuous_evalAt t).continuousAt.tendsto.comp hy_lim)) fun k ↦ hy_bnd k t
  have hm_ball : ∀ t : TimeInterval T, momentNorm p (m t) ≤ My := by
    intro t
    have hm_c : Continuous fun w : WassSpace p d ↦ momentNorm p w := by
      simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist continuous_id
    have hm_t_lim : Tendsto (fun k ↦ eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ t)
        atTop (𝓝 (m t)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ hm_dist_le k t) (tendsto_iff_dist_tendsto_zero.mp hχ_lim))
    exact le_of_tendsto' (hm_c.continuousAt.tendsto.comp hm_t_lim) fun k ↦ hm_bnd k t
  let T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d := minorTrajOp hf hT m y ζ
  have hT₀_cont : Continuous T₀ := continuous_minorTrajOp hf hT m y ζ
  have hT₀_meas : Measurable T₀ := hT₀_cont.measurable
  have hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U,
      IsMinorTraj f m y q.1 q.2 ζ (T₀ q) := isMinorTraj_minorTrajOp hf hT m y ζ
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
  have hfst_α : αM.map Prod.fst =
      ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) :=
    congrArg ProbabilityMeasure.toMeasure α.fst_eq
  have hMy : 0 ≤ My := by have := momentNorm_nonneg p m₀; positivity
  have hT₀_lin : ∀ z : StateSpace d × RelaxedControl T U,
      ‖T₀ z‖ ≤
        (A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T)) +
        Real.exp (A * T) * ‖z.1‖ := by
    intro z
    have hnn : 0 ≤ (A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T)) +
        Real.exp (A * T) * ‖z.1‖ := by positivity
    rw [ContinuousMap.norm_le _ hnn]
    intro t
    have hgr := norm_isMinorTraj_le hT hA hMy hf hm_ball hy_ball (hT₀_traj z) t
    have hring : (‖z.1‖ + A * (1 + 2 * My) * T) * Real.exp (A * T) =
        (A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T)) +
        Real.exp (A * T) * ‖z.1‖ := by ring
    linarith
  let χ_sharpP : ProbabilityMeasure (CurveSpace T d) :=
    (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).map T₀
  have hχ_sharp_meas : (χ_sharpP : Measure (CurveSpace T d)) = αM.map T₀ :=
    ProbabilityMeasure.toMeasure_map
      (ν := (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U))) (f := T₀)
  have hfin_sharp : TauCeti.HasFiniteMoment p (χ_sharpP : Measure (CurveSpace T d)) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp (0 : CurveSpace T d),
      hχ_sharp_meas, lintegral_map (by fun_prop) hT₀_meas]
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    let K₀' : ℝ := A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T)
    let K₁' : ℝ := Real.exp (A * T)
    have hK₀' : 0 ≤ K₀' := by positivity
    have hK₁' : 0 ≤ K₁' := Real.exp_nonneg _
    have hm₀_fin : ∫⁻ x : StateSpace d, edist (0 : StateSpace d) x ^ p.toReal ∂
        ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp (0 : StateSpace d) _).mp
        (TauCeti.WassersteinSpace.hasFiniteMoment m₀)
    have hpt : ∀ z : StateSpace d × RelaxedControl T U,
        edist (0 : CurveSpace T d) (T₀ z) ^ p.toReal ≤
          (2 : ℝ≥0∞) ^ p.toReal *
            (ENNReal.ofReal K₀' ^ p.toReal +
              ENNReal.ofReal K₁' ^ p.toReal * edist (0 : StateSpace d) z.1 ^ p.toReal) := by
      intro z
      have h1 : edist (0 : CurveSpace T d) (T₀ z) ≤
          2 * max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * edist (0 : StateSpace d) z.1) := by
        rw [edist_zero_left, edist_zero_left, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
          coe_nnNorm, coe_nnNorm]
        refine (ENNReal.ofReal_le_ofReal (hT₀_lin z)).trans ?_
        rw [ENNReal.ofReal_add hK₀' (mul_nonneg hK₁' (norm_nonneg _)), ENNReal.ofReal_mul hK₁']
        calc ENNReal.ofReal K₀' + ENNReal.ofReal K₁' * ENNReal.ofReal ‖z.1‖
            ≤ max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * ENNReal.ofReal ‖z.1‖) +
                max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * ENNReal.ofReal ‖z.1‖) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * ENNReal.ofReal ‖z.1‖) :=
              (two_mul _).symm
      calc edist (0 : CurveSpace T d) (T₀ z) ^ p.toReal
          ≤ (2 * max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * edist (0 : StateSpace d) z.1)) ^
              p.toReal := ENNReal.rpow_le_rpow h1 hq_pos.le
        _ = (2 : ℝ≥0∞) ^ p.toReal *
              max (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * edist (0 : StateSpace d) z.1) ^
                p.toReal := ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ ≤ (2 : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal K₀' ^ p.toReal +
                (ENNReal.ofReal K₁' * edist (0 : StateSpace d) z.1) ^ p.toReal) := by
            gcongr
            rcases le_total (ENNReal.ofReal K₀') (ENNReal.ofReal K₁' * edist (0 : StateSpace d) z.1)
              with hle | hle
            · rw [max_eq_right hle]; exact le_add_of_nonneg_left bot_le
            · rw [max_eq_left hle]; exact le_add_of_nonneg_right bot_le
        _ = (2 : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal K₀' ^ p.toReal +
                ENNReal.ofReal K₁' ^ p.toReal * edist (0 : StateSpace d) z.1 ^ p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
    have hmap_eq : (∫⁻ z : StateSpace d × RelaxedControl T U,
          edist (0 : StateSpace d) z.1 ^ p.toReal ∂αM) =
        ∫⁻ x : StateSpace d, edist (0 : StateSpace d) x ^ p.toReal ∂(αM.map Prod.fst) :=
      (lintegral_map (by fun_prop : Measurable fun x : StateSpace d ↦
        edist (0 : StateSpace d) x ^ p.toReal) measurable_fst).symm
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop),
      hmap_eq, hfst_α]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
          hm₀_fin⟩)
  let χ_sharp : TauCeti.WassersteinSpace p (CurveSpace T d) :=
    TauCeti.WassersteinSpace.mk χ_sharpP hfin_sharp
  suffices h_dist_lim : Tendsto (fun k ↦
      dist χ_sharp (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ)) atTop (𝓝 0) by
    have h_eq_w : χ_sharp = χ := tendsto_nhds_unique
      (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using h_dist_lim)) hχ_lim
    have h1 := congrArg (fun w : TauCeti.WassersteinSpace p (CurveSpace T d) ↦
      ((w : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d))) h_eq_w
    dsimp only [χ_sharp] at h1
    rw [TauCeti.WassersteinSpace.coe_mk] at h1
    exact h1.symm.trans hχ_sharp_meas
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : 1 ≤ p := Fact.out
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let K₀_all : ℝ := max (A * T * Real.exp (A * T) +
      (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))
    (A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T))
  let K₁_all : ℝ := Real.exp (A * T)
  have hK₀_all : 0 ≤ K₀_all := by have := momentNorm_nonneg p m₀; positivity
  have hK₁_all : 1 ≤ K₁_all := Real.one_le_exp (by positivity)
  let C_tail : ℝ := 4 * K₁_all
  have hC_tail_pos : 0 < C_tail := by dsimp only [C_tail]; linarith
  let ε_e : ℝ≥0∞ := ENNReal.ofReal (ε / (2 * C_tail)) ^ p.toReal
  have hε_e_pos : 0 < ε_e :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  obtain ⟨R₀, hR₀⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le
    (tendsto_const_nhds : Tendsto (fun _ : Unit ↦ m₀) ⊤ (𝓝 m₀)) (0 : StateSpace d) hε_e_pos
  rw [Filter.eventually_top] at hR₀
  have hR₀' := hR₀ ()
  let C : ℝ := max (max (R₀ : ℝ) 1) (2 * K₀_all / K₁_all)
  have hC_ge1 : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_geR : (R₀ : ℝ) ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_geK : 2 * K₀_all ≤ K₁_all * C :=
    (div_le_iff₀' (by linarith)).mp (le_max_right _ _)
  let S_C : Set (StateSpace d × RelaxedControl T U) := {z | ‖z.1‖ ≤ C}
  have hS_C : MeasurableSet S_C :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
  have htail_eLp : eLpNorm (S_Cᶜ.indicator fun z : StateSpace d × RelaxedControl T U ↦
      ENNReal.ofReal (2 * K₀_all + 2 * K₁_all * ‖z.1‖)) p αM ≤ ENNReal.ofReal (ε / 2) := by
    have hsub_R₀ : S_Cᶜ ⊆ {z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d)
        z.1} := by
      intro z hz
      simp only [S_C, mem_compl_iff, mem_ofPred_eq, not_le, ← NNReal.coe_le_coe,
        nndist_zero_left, coe_nnNorm] at hz ⊢
      linarith
    have hpt_tail : ∀ z, (S_Cᶜ.indicator fun z : StateSpace d × RelaxedControl T U ↦
        ENNReal.ofReal (2 * K₀_all + 2 * K₁_all * ‖z.1‖)) z ≤
        ({z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
          fun z ↦ ENNReal.ofReal C_tail * edist (0 : StateSpace d) z.1) z := by
      intro z
      by_cases hz : z ∈ S_Cᶜ
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub_R₀ hz),
          edist_zero_left, ENNReal.coe_nnreal_eq, coe_nnNorm,
          ← ENNReal.ofReal_mul hC_tail_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [S_C, mem_compl_iff, mem_ofPred_eq, not_le] at hz
        have h1 : 2 * K₀_all ≤ 2 * K₁_all * ‖z.1‖ := by nlinarith
        dsimp only [C_tail]; linarith
      · rw [Set.indicator_of_notMem hz]; exact bot_le
    have hmeas_R₀ : MeasurableSet {z : StateSpace d × RelaxedControl T U |
        R₀ ≤ nndist (0 : StateSpace d) z.1} :=
      isClosed_le continuous_const
        ((continuous_const.nndist continuous_id).comp continuous_fst) |>.measurableSet
    have hmeas_lhs_tail : AEStronglyMeasurable
        (S_Cᶜ.indicator fun z : StateSpace d × RelaxedControl T U ↦
          ENNReal.ofReal (2 * K₀_all + 2 * K₁_all * ‖z.1‖)) αM :=
      ((ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul
        (continuous_norm.measurable.comp measurable_fst)))).indicator hS_C.compl)
        |>.aestronglyMeasurable
    have hmeas_rhs_tail : AEStronglyMeasurable
        ({z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
          fun z ↦ ENNReal.ofReal C_tail * edist (0 : StateSpace d) z.1) αM :=
      ((measurable_const.mul ((continuous_edist.comp (continuous_const.prodMk
        continuous_fst)).measurable)).indicator hmeas_R₀).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm hmeas_lhs_tail fun z ↦
      (hpt_tail z).trans_eq (eNorm_eq_self _).symm).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas_rhs_tail]
    have h1 : (∫⁻ z, ‖({z : StateSpace d × RelaxedControl T U |
            R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
          fun z ↦ ENNReal.ofReal C_tail * edist (0 : StateSpace d) z.1) z‖ₑ ^ p.toReal ∂αM) ≤
        ENNReal.ofReal C_tail ^ p.toReal * ε_e := by
      have hrw : (fun z : StateSpace d × RelaxedControl T U ↦
          ‖({z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
            fun z ↦ ENNReal.ofReal C_tail * edist (0 : StateSpace d) z.1) z‖ₑ ^ p.toReal) =
          ({z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
            fun z ↦
              ENNReal.ofReal C_tail ^ p.toReal * edist (0 : StateSpace d) z.1 ^ p.toReal) := by
        ext z
        by_cases hz : z ∈
            {z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1}
        · simp only [Set.indicator_of_mem hz, eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _
            hq_pos.le]
        · simp only [Set.indicator_of_notMem hz, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      rw [hrw, lintegral_indicator hmeas_R₀, lintegral_const_mul _ (by fun_prop)]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hB₀_eq : {z : StateSpace d × RelaxedControl T U | R₀ ≤ nndist (0 : StateSpace d) z.1} =
          Prod.fst ⁻¹' {x₀ : StateSpace d | R₀ ≤ nndist 0 x₀} := rfl
      have hmeas_x₀ : MeasurableSet {x₀ : StateSpace d | R₀ ≤ nndist 0 x₀} :=
        isClosed_le continuous_const (continuous_const.nndist continuous_id) |>.measurableSet
      rw [hB₀_eq, ← @setLIntegral_map (StateSpace d × RelaxedControl T U) (StateSpace d) _ _
        αM (fun x₀ : StateSpace d ↦ edist (0 : StateSpace d) x₀ ^ p.toReal) Prod.fst
        {x₀ : StateSpace d | R₀ ≤ nndist 0 x₀} hmeas_x₀ (by fun_prop) measurable_fst, hfst_α]
      exact hR₀'
    calc (∫⁻ z, ‖({z : StateSpace d × RelaxedControl T U |
            R₀ ≤ nndist (0 : StateSpace d) z.1}.indicator
          fun z ↦ ENNReal.ofReal C_tail * edist (0 : StateSpace d) z.1) z‖ₑ ^ p.toReal ∂αM) ^
          (1 / p.toReal)
        ≤ (ENNReal.ofReal C_tail ^ p.toReal * ε_e) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = ENNReal.ofReal C_tail * ENNReal.ofReal (ε / (2 * C_tail)) := by
          dsimp only [ε_e]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne',
            ENNReal.rpow_one, ENNReal.rpow_one]
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hC_tail_pos.le]
          congr 1; field_simp
  obtain ⟨BI, BII, hBI, hBII, hLip_fI, hLip_fII⟩ := hf.2 My
  let Lf : ℝ := BI + BII
  have hLf : 0 ≤ Lf := add_nonneg hBI hBII
  let coeff_sum : ℝ :=
    2 * A * (1 + (C + A * T) * Real.exp (A * T) +
        2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
      A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
      (2 * A * (1 + A * T * Real.exp (A * T) +
          2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
        (2 * A * Real.exp (A * T)) * momentNorm p m₀)
  have hcoeff_nn : 0 ≤ coeff_sum := by have := momentNorm_nonneg p m₀; positivity
  let M_rhs : ℕ → ℝ := fun k ↦
    T * Lf * (coeff_sum * (T / (N k : ℝ)) +
      dist (eulerApproxMajor hT (hN_pos k) f g y₀ α ζ) y +
      dist (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) χ) * Real.exp (Lf * T)
  have hM_rhs_lim : Tendsto M_rhs atTop (𝓝 0) := by
    have h0 : T * Lf * (coeff_sum * 0 + 0 + 0) * Real.exp (Lf * T) = 0 := by ring
    rw [← h0]
    exact (((((hN_tendsto.const_mul coeff_sum).add
      (tendsto_iff_dist_tendsto_zero.mp hy_lim)).add
      (tendsto_iff_dist_tendsto_zero.mp hχ_lim)).const_mul (T * Lf)).mul_const
      (Real.exp (Lf * T)))
  obtain ⟨K₀_idx, hK₀_idx⟩ := Metric.tendsto_atTop.mp hM_rhs_lim (ε / 2) (half_pos hε)
  refine ⟨K₀_idx, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hMrhs_lt : M_rhs k < ε / 2 := by
    have h1 := hK₀_idx k hk
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  let Φk : StateSpace d × RelaxedControl T U → CurveSpace T d :=
    eulerApproxCurve hT (hN_pos k) f g y₀ α ζ
  have hΦk_meas : Measurable Φk := measurable_eulerApproxCurve hT (hN_pos k) f g y₀ α ζ
  have hcore_bnd : ∀ z ∈ S_C, dist (T₀ z) (Φk z) ≤ M_rhs k := fun z hz ↦
    dist_minorTrajOp_eulerApproxCurve_le hA hf hg hp hT (hN_pos k) y₀ α ζ
      hm_ball hy_ball (hm_bnd k) (hy_bnd k) hBI hBII hLip_fI hLip_fII
      (by linarith) hz (hm_dist_le k)
  let π_diag : Measure ((StateSpace d × RelaxedControl T U) ×
      (StateSpace d × RelaxedControl T U)) :=
    αM.map fun z ↦ (z, z)
  have hdiag_meas : Measurable fun z : StateSpace d × RelaxedControl T U ↦ (z, z) :=
    measurable_id.prodMk measurable_id
  have hπ_coup : TauCeti.IsCoupling π_diag αM αM :=
    ⟨by
      dsimp only [π_diag]
      rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
      exact Measure.map_id,
     by
      dsimp only [π_diag]
      rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
      exact Measure.map_id⟩
  have hed_le : wassersteinEDist p (αM.map T₀) (αM.map Φk) ≤
      eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ edist (T₀ z) (Φk z)) p αM := by
    have h1 := TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist (p := p)
      hπ_coup measurable_edist hT₀_meas.aemeasurable hΦk_meas.aemeasurable
    dsimp only [π_diag] at h1
    rw [eLpNorm_map_measure (by fun_prop) hdiag_meas.aemeasurable] at h1
    exact h1
  have hsplit_eLp : eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ edist (T₀ z) (Φk z)) p αM ≤
      ENNReal.ofReal (M_rhs k) + ENNReal.ofReal (ε / 2) := by
    have hpt_split : ∀ z : StateSpace d × RelaxedControl T U,
        edist (T₀ z) (Φk z) ≤
          (S_C.indicator (fun _ ↦ ENNReal.ofReal (M_rhs k))) z +
          (S_Cᶜ.indicator (fun z ↦ ENNReal.ofReal (2 * K₀_all + 2 * K₁_all * ‖z.1‖))) z := by
      intro z
      by_cases hz : z ∈ S_C
      · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (by simpa using hz),
          add_zero, edist_dist]
        exact ENNReal.ofReal_le_ofReal (hcore_bnd z hz)
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hb1 := hT₀_lin z
        have hb2 := norm_eulerApproxCurve_le_linear hA hf hg hp hT (hN_pos k) y₀ α ζ z
        have hK01 : A * T * Real.exp (A * T) +
            (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) ≤ K₀_all :=
          le_max_left _ _
        have hK02 : A * T * Real.exp (A * T) + A * T * (2 * My) * Real.exp (A * T) ≤ K₀_all :=
          le_max_right _ _
        calc dist (T₀ z) (Φk z)
            ≤ ‖T₀ z‖ + ‖Φk z‖ := dist_le_norm_add_norm _ _
          _ ≤ 2 * K₀_all + 2 * K₁_all * ‖z.1‖ := by dsimp only [K₁_all]; linarith
    have hmeas_ed_z : AEStronglyMeasurable
        (fun z : StateSpace d × RelaxedControl T U ↦ edist (T₀ z) (Φk z)) αM :=
      (measurable_edist.comp (hT₀_meas.prodMk hΦk_meas)).aestronglyMeasurable
    have hmeas_core_ind : AEStronglyMeasurable
        (S_C.indicator fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal (M_rhs k)) αM :=
      (measurable_const.indicator hS_C).aestronglyMeasurable
    have h1 : eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ edist (T₀ z) (Φk z)) p αM ≤
        eLpNorm ((S_C.indicator (fun _ ↦ ENNReal.ofReal (M_rhs k))) +
          (S_Cᶜ.indicator (fun z ↦ ENNReal.ofReal (2 * K₀_all + 2 * K₁_all * ‖z.1‖)))) p αM :=
      eLpNorm_mono_eNorm hmeas_ed_z fun z ↦ (hpt_split z).trans_eq (eNorm_eq_self _).symm
    have hcore_eLp : eLpNorm (S_C.indicator (fun _ : StateSpace d × RelaxedControl T U ↦
        ENNReal.ofReal (M_rhs k))) p αM ≤ ENNReal.ofReal (M_rhs k) := by
      refine (eLpNorm_mono_eNorm
        (g := fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal (M_rhs k))
        hmeas_core_ind fun z ↦ ?_).trans ?_
      · exact (Set.indicator_le_self (s := S_C)
          (fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal (M_rhs k)) z).trans_eq
          (eNorm_eq_self (ENNReal.ofReal (M_rhs k))).symm
      · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero αM), measure_univ,
          ENNReal.one_rpow, mul_one, eNorm_eq_self]
    exact h1.trans ((eLpNorm_add_le hp1).trans (add_le_add hcore_eLp htail_eLp))
  have hdist_chi : dist χ_sharp (eulerApproxWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ) ≤
      M_rhs k + ε / 2 := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.coe_mk, coe_eulerApproxWass,
      hχ_sharp_meas, eulerApproxLaw_toMeasure]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩) (hed_le.trans hsplit_eLp)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (half_pos hε).le] at h1
    exact h1
  linarith

private lemma exists_subseq_eulerApprox_tendsto (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    ∃ (χ : TauCeti.WassersteinSpace p (CurveSpace T d)) (y : CurveSpace T d')
      (φ : ℕ → ℕ),
      Tendsto (fun k ↦ T / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        eulerApproxWass hA hf hg hp0 hp hT (Nat.succ_pos (φ k)) y₀ α ζ) atTop (𝓝 χ) ∧
      Tendsto (fun k ↦
        eulerApproxMajor hT (Nat.succ_pos (φ k)) f g y₀ α ζ) atTop (𝓝 y) := by
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  let My : ℝ := (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
  obtain ⟨Ly, hLy⟩ : ∃ Ly : ℝ≥0,
      ∀ n : ℕ, LipschitzWith Ly (eulerApproxMajor hT (Nat.succ_pos n) f g y₀ α ζ) :=
    ⟨_, fun n ↦ lipschitzWith_eulerApproxMajor hA hf hg hp hT (Nat.succ_pos n) y₀ α ζ⟩
  have hcomp_prod :=
    (isCompact_closure_eulerApproxWass hA hf hg hp0 hp hT y₀ α ζ).prod
      (isCompact_boundedLipschitzCurves (T := T) (d := d') (M := My) Ly)
  have hmem : ∀ n : ℕ,
      (eulerApproxWass hA hf hg hp0 hp hT (Nat.succ_pos n) y₀ α ζ,
        eulerApproxMajor hT (Nat.succ_pos n) f g y₀ α ζ) ∈
      (closure (Set.range fun n : ℕ ↦
        eulerApproxWass hA hf hg hp0 hp hT (Nat.succ_pos n) y₀ α ζ)) ×ˢ
        {y : CurveSpace T d' | (∀ t : TimeInterval T, ‖y t‖ ≤ My) ∧ LipschitzWith Ly y} := by
    intro n
    refine ⟨subset_closure ⟨n, rfl⟩, fun t ↦ ?_, hLy n⟩
    have hb := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT (Nat.succ_pos n) y₀ α ζ t
    have hm_nn := momentNorm_nonneg p (eulerApproxMeasure hT (Nat.succ_pos n) f g y₀ α ζ t)
    have hmon : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤ My :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    linarith
  obtain ⟨⟨χ, y⟩, -, φ, hφ_mono, hφ_lim⟩ := hcomp_prod.tendsto_subseq hmem
  have hχ_lim : Tendsto (fun k ↦
      eulerApproxWass hA hf hg hp0 hp hT (Nat.succ_pos (φ k)) y₀ α ζ) atTop (𝓝 χ) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hy_lim : Tendsto (fun k ↦
      eulerApproxMajor hT (Nat.succ_pos (φ k)) f g y₀ α ζ) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  refine ⟨χ, y, φ, ?_, hχ_lim, hy_lim⟩
  have h1 : Tendsto (fun k ↦ ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul T

/-- **Theorem 4.1 (Existence)**: For $A \ge 0$, $f \in \mathrm{SLLL}_0[A]$,
$g \in \mathrm{SLLL}^0[A]$, $1 \le p < \infty$, $T > 0$, $m_0 \in \mathcal{P}^p(\mathbb{R}^d)$,
$y_0 \in \mathbb{R}^{d'}$, $\alpha \in \mathcal{A}[m_0]$, and $\zeta \in \mathcal{V}$, there
exists a motion $(m(\cdot), y(\cdot))$ generated by $(f, g, m_0, y_0, \alpha, \zeta)$. -/
theorem exists_isMotion (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    ∃ (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d'),
      IsMotion f g m₀ y₀ α ζ m y := by
  obtain ⟨χ, y, φ, hN_tendsto, hχ_lim, hy_lim⟩ :=
    exists_subseq_eulerApprox_tendsto hA hf hg hp0 hp hT y₀ α ζ
  let hN_pos : ∀ k, 0 < φ k + 1 := fun k ↦ Nat.succ_pos (φ k)
  have hm_unif : TendstoUniformly
      (fun k ↦ (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ :
        TimeInterval T → WassSpace p d))
      (fun t ↦ evalCurveWass hp0 hp t χ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [tendsto_iff_dist_tendsto_zero.mp hχ_lim (Metric.ball_mem_nhds 0 hε)] with k hk t
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg] at hk
    rw [dist_comm, eulerApproxMeasure_eq_evalCurveWass hA hf hg hp0 hp hT (hN_pos k) y₀ α ζ t]
    exact (dist_evalCurveWass_le hp0 hp t _ χ).trans_lt hk
  have hm_cont : Continuous fun t : TimeInterval T ↦ evalCurveWass hp0 hp t χ :=
    hm_unif.continuous (Filter.Eventually.of_forall
      fun k ↦ (eulerApproxMeasure hT (hN_pos k) f g y₀ α ζ).continuous).frequently
  obtain ⟨m, hm_def⟩ : ∃ m : C(TimeInterval T, WassSpace p d),
      ∀ t : TimeInterval T, m t = evalCurveWass hp0 hp t χ :=
    ⟨⟨fun t ↦ evalCurveWass hp0 hp t χ, hm_cont⟩, fun _ ↦ rfl⟩
  have hmaj : IsMajorTraj g m y₀ ζ y :=
    isMajorTraj_of_tendsto_eulerApprox hA hf hg hp0 hp hT y₀ α ζ hN_pos hN_tendsto
      hm_def hχ_lim hy_lim
  have hmin_map : ((χ : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d)) =
      (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
        Measure (StateSpace d × RelaxedControl T U)).map (minorTrajOp hf hT m y ζ)) :=
    measure_eq_map_minorTrajOp_of_tendsto_eulerApprox hA hf hg hp0 hp hT y₀ α ζ hN_pos hN_tendsto
      hm_def hχ_lim hy_lim
  have hm_eval : ∀ t : TimeInterval T,
      ((m t : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
        ((χ : ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d)).map (evalAt t) := by
    intro t
    rw [hm_def t, coe_evalCurveWass hp0 hp, ProbabilityMeasure.toMeasure_map (f := evalAt t)]
  exact ⟨m, y, χ, hmaj, hm_eval,
    minorTrajOp hf hT m y ζ, (continuous_minorTrajOp hf hT m y ζ).measurable,
    isMinorTraj_minorTrajOp hf hT m y ζ, hmin_map⟩

/-- Canonical solution operator $(\alpha, \zeta) \mapsto (m(\cdot), y(\cdot))$ returning the unique
motion guaranteed by Theorem 4.1 (`exists_isMotion` and `isMotion_unique`). -/
def motionPair (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    (m₀ : WassSpace p d) (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    C(TimeInterval T, WassSpace p d) × CurveSpace T d' :=
  let hm := exists_isMotion hA hf hg hp0 hp hT y₀ α ζ
  ⟨Classical.choose hm, Classical.choose (Classical.choose_spec hm)⟩

theorem isMotion_motionPair (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    (m₀ : WassSpace p d) (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    IsMotion f g m₀ y₀ α ζ
      (motionPair hA hf hg hp0 hp hT m₀ y₀ α ζ).1
      (motionPair hA hf hg hp0 hp hT m₀ y₀ α ζ).2 := by
  let hm := exists_isMotion hA hf hg hp0 hp hT y₀ α ζ
  exact Classical.choose_spec (Classical.choose_spec hm)

private lemma pseudoMetrizableSpace_subtype {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] (P : X → Prop) :
    TopologicalSpace.PseudoMetrizableSpace {x : X // P x} := by
  let uX : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have huX : (𝓤 X).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  let uSub : UniformSpace {x : X // P x} := UniformSpace.comap Subtype.val uX
  have hcg : (@uniformity {x : X // P x} uSub).IsCountablyGenerated :=
    @Filter.comap.isCountablyGenerated _ _ (𝓤 X) huX (Prod.map Subtype.val Subtype.val)
  exact ⟨⟨uSub, rfl, hcg⟩⟩

/-- Unconditional **Theorem 7.2**: Under $\mathrm{SLLL}_0[A]$ and
$\mathrm{SLLL}^0[A]$ dynamics with continuous terminal payoffs $\sigma_F, \sigma_L$, there exists
a Stackelberg solution $(\zeta^*, \alpha^*)$ for the canonical motion operator `motionPair`. -/
theorem exists_stackelbergSolution_of_SLLL0 [Nonempty U] [Nonempty V]
    (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} {y₀ : StateSpace d'}
    {σF σL : WassSpace p d → StateSpace d' → ℝ}
    (hσF : Continuous (Function.uncurry σF))
    (hσL : Continuous (Function.uncurry σL)) :
    ∃ (ζStar : RelaxedControl T V) (αStar : MinorControlDist T p d U m₀),
      IsStackelbergSolution hT σF σL (motionPair hA hf hg hp0 hp hT m₀ y₀) ζStar αStar := by
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  let tEnd : TimeInterval T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  let X := motionPair hA hf hg hp0 hp hT m₀ y₀
  have hpm_U : TopologicalSpace.PseudoMetrizableSpace (RelaxedControl T U) :=
    pseudoMetrizableSpace_subtype _
  have hpm_V : TopologicalSpace.PseudoMetrizableSpace (RelaxedControl T V) :=
    pseudoMetrizableSpace_subtype _
  have hpm_α : TopologicalSpace.PseudoMetrizableSpace (MinorControlDist T p d U m₀) :=
    pseudoMetrizableSpace_subtype _
  have hX_cont : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 tEnd, (X q.1 q.2).2 tEnd) := by
    rw [continuous_iff_seqContinuous]
    intro qs q hqs
    have hα_lim : Tendsto (fun k ↦
        ((qs k).1 : ProbabilityMeasure (StateSpace d × RelaxedControl T U)))
        atTop (𝓝 (q.1 : ProbabilityMeasure (StateSpace d × RelaxedControl T U))) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hqs)
    have hζ_lim : Tendsto (fun k ↦ ((qs k).2 : FiniteMeasure (TimeInterval T × V)))
        atTop (𝓝 (q.2 : FiniteMeasure (TimeInterval T × V))) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hqs)
    let c : ℝ := growthBound ‖y₀‖ (momentNorm p m₀) A T + 1
    have hc : growthBound ‖y₀‖ (momentNorm p m₀) A T < c := by dsimp only [c]; linarith
    have hdist_f : edistMinor c f f = 0 := by
      change (⨆ (t : TimeInterval T) (x : StateSpace d)
        (m : WassSpace p d) (_ : m ∈ wassersteinBall p c)
        (y : StateSpace d') (_ : y ∈ stateBall d' c)
        (u : U) (v : V),
        ‖f.eval t x m y u v - f.eval t x m y u v‖ₑ) = 0
      simp
    have hdist_g : edistMajor c g g = 0 := by
      change (⨆ (t : TimeInterval T) (y : StateSpace d') (_ : y ∈ stateBall d' c)
        (m : WassSpace p d) (_ : m ∈ wassersteinBall p c) (v : V),
        ‖g.g t y m v - g.g t y m v‖ₑ) = 0
      simp
    have hstab := tendsto_motion_of_tendsto_data hp0 hp hT hA hf hg
      (fun _ ↦ hf) (fun _ ↦ hg)
      (isMotion_motionPair hA hf hg hp0 hp hT m₀ y₀ q.1 q.2)
      (fun k ↦ isMotion_motionPair hA hf hg hp0 hp hT m₀ y₀ (qs k).1 (qs k).2)
      hc
      (by simp [hdist_f]) (by simp [hdist_g])
      tendsto_const_nhds tendsto_const_nhds hα_lim hζ_lim
    have hpt_lim : Tendsto (fun k ↦
        dist ((X (qs k).1 (qs k).2).1 tEnd) ((X q.1 q.2).1 tEnd) +
        ‖(X (qs k).1 (qs k).2).2 tEnd - (X q.1 q.2).2 tEnd‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ add_nonneg dist_nonneg (norm_nonneg _)) (fun k ↦ ?_) hstab
      have hcont_k : Continuous fun t : TimeInterval T ↦
          dist ((X (qs k).1 (qs k).2).1 t) ((X q.1 q.2).1 t) +
          ‖(X (qs k).1 (qs k).2).2 t - (X q.1 q.2).2 t‖ :=
        ((X (qs k).1 (qs k).2).1.continuous.dist (X q.1 q.2).1.continuous).add
          (continuous_norm.comp ((X (qs k).1 (qs k).2).2.continuous.sub (X q.1 q.2).2.continuous))
      exact le_ciSup_of_le (isCompact_range hcont_k).bddAbove tEnd le_rfl
    have hm_lim : Tendsto (fun k ↦ (X (qs k).1 (qs k).2).1 tEnd)
        atTop (𝓝 ((X q.1 q.2).1 tEnd)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ le_add_of_nonneg_right (norm_nonneg _)) hpt_lim
    have hy_lim : Tendsto (fun k ↦ (X (qs k).1 (qs k).2).2 tEnd)
        atTop (𝓝 ((X q.1 q.2).2 tEnd)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_eq_norm]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ le_add_of_nonneg_left dist_nonneg) hpt_lim
    exact hm_lim.prodMk_nhds hy_lim
  exact exists_stackelbergSolution hT hσF hσL hX_cont

end MotionExistence

end Papers.arxiv_2212_05736
