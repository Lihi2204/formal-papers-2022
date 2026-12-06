module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736v1,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.EulerApprox

/-!
# Uniform A Priori Bounds and Lipschitz Estimates for Euler Approximations

Formalizes Lemmas 5.1–5.5 of Section 5 of Yurii Averboukh,
*"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`,
`averboukh-stability_DI_ab.tex`).

## Formalization Notes

* In `arXiv:2212.05736v1`, Lemma 5.1 (Equation `(10)`, `averboukh-stability_DI_ab.tex:212-216`)
  writes $(t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}$ and Lemma 5.2
  (`averboukh-stability_DI_ab.tex:238-241`) writes
  $(\|x_0\| + t) e^{At} + (t + \|y_0\| + 2\varsigma_p(m_0)) e^{2At}$, omitting the $2A$ and
  $A$ factors in the linear prefactors and using exponent $2At$ instead of $3At$ (refuted by
  `counterexample_lemma51_first_step` and `counterexample_lemma52_first_step` in
  `ErrataCounterexamples.lean`). `norm_eulerApproxMajor_add_momentNorm_le` and
  `norm_eulerApproxMinor_le` prove the sharp repaired bounds with prefactors $2At + \|y_0\| +
  \varsigma_p(m_0)$ and $\|x_0\| + At$ and exponent $3At$.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

private lemma one_add_mul_exp_le_exp {c a t : ℝ} :
    (1 + c * (t - a)) * Real.exp (c * a) ≤ Real.exp (c * t) := by
  calc (1 + c * (t - a)) * Real.exp (c * a)
      ≤ Real.exp (c * (t - a)) * Real.exp (c * a) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c * (t - a))])
          (Real.exp_nonneg _)
    _ = Real.exp (c * t) := by rw [← Real.exp_add]; congr 1; ring

private lemma linear_mul_exp_mono {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hxy : x ≤ y) (hx : 0 ≤ x) :
    (a * x + b) * Real.exp (c * x) ≤ (a * y + b) * Real.exp (c * y) :=
  mul_le_mul (by gcongr) (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg ha (hx.trans hxy)) hb)

private lemma eLpNorm_ofReal_const_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) {R : Ω → ℝ} (hR : ∀ ω, 0 ≤ R ω) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (c * R ω)) p μ ≤
      ENNReal.ofReal c * eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ := by
  have h1 : eLpNorm (fun ω ↦ ENNReal.ofReal (c * R ω)) p μ = eLpNorm (fun ω ↦ c * R ω) p μ :=
    eLpNorm_ofReal (fun ω ↦ c * R ω) (ae_of_all _ fun ω ↦ mul_nonneg hc (hR ω))
  have h2 : eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ = eLpNorm R p μ :=
    eLpNorm_ofReal R (ae_of_all _ hR)
  rw [h1, h2]
  simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hc] using
    eLpNorm_const_smul_le (c := c) (f := R)

private lemma eLpNorm_fst_eq_momentNorm {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    {U : Type*} [MeasurableSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) =
      ENNReal.ofReal (momentNorm p m₀) := by
  let αM : Measure (StateSpace d × RelaxedControl T U) := α
  have hfst : αM.map Prod.fst = ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) :=
    congrArg ProbabilityMeasure.toMeasure α.fst_eq
  rw [show (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) =
      fun z ↦ ‖z.1‖ₑ by ext z; rw [ofReal_norm],
    show eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ‖z.1‖ₑ) p αM =
      eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p (αM.map Prod.fst) by
      rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]; rfl,
    hfst, eLpNorm_norm_eq_ofReal_momentNorm m₀]

private lemma eLpNorm_fst_ofReal_ne_top {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    {U : Type*} [MeasurableSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) ≠ ∞ := by
  rw [eLpNorm_fst_eq_momentNorm]; exact ENNReal.ofReal_ne_top

private lemma eLpNorm_fst_ofReal_toReal {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    {U : Type*} [MeasurableSpace U]
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    (eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)).toReal =
      momentNorm p m₀ := by
  rw [eLpNorm_fst_eq_momentNorm, ENNReal.toReal_ofReal (momentNorm_nonneg p m₀)]

section AprioriEstimates

variable {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}

private lemma continuous_momentNorm_comp {X : Type*} [TopologicalSpace X]
    {m : X → WassSpace p d} (hm : Continuous m) : Continuous fun x : X ↦ momentNorm p (m x) := by
  simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist hm

private lemma norm_step_x_le_integral (hf : IsSLLL0 A f)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) (ζ : RelaxedControl T V)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (st : EulerStepState T p d d' U m₀ α)
    (z : StateSpace d × RelaxedControl T U) {a t : TimeInterval T} (hat : a.1 ≤ t.1) :
    ‖st.x z a +
        (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U),
          f.fI q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
        (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V),
          f.fII q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure)‖ ≤
      ‖st.x z a‖ + ∫ s in (0 : ℝ)..(t.1 - a.1),
        A * (1 + ‖st.x z (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖ +
          momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 + s)).1)) +
          ‖st.y (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖) := by
  have : Nonempty U := nonempty_of_relaxedControl hT z.2
  have : Nonempty V := nonempty_of_relaxedControl hT ζ
  have hdel_c := (lipschitzWith_delayTime hT hN).continuous
  let ΦI : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1 (st.x z (delayTime hT hN q.1.1))
    (st.m (delayTime hT hN q.1.1)) (st.y (delayTime hT hN q.1.1)) q.2
  let ΦII : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1 (st.x z (delayTime hT hN
      q.1.1))
    (st.m (delayTime hT hN q.1.1)) (st.y (delayTime hT hN q.1.1)) q.2
  have hΦI_c : Continuous ΦI := continuous_fI_delay hT hN f (st.x z) st.m st.y
  have hΦII_c : Continuous ΦII := continuous_fII_delay hT hN f (st.x z) st.m st.y
  let MI : TimeInterval T → ℝ := fun r ↦ ⨆ u : U, ‖ΦI (r, u)‖
  let MII : TimeInterval T → ℝ := fun r ↦ ⨆ v : V, ‖ΦII (r, v)‖
  have hMI_c : Continuous MI := continuous_ciSup_compact (continuous_norm.comp hΦI_c)
  have hMII_c : Continuous MII := continuous_ciSup_compact (continuous_norm.comp hΦII_c)
  have hI_le := norm_stepIntegral_le hT.le z.2 hΦI_c hMI_c (fun q ↦ le_ciSup
    (isCompact_range ((continuous_norm.comp hΦI_c).comp (continuous_const.prodMk
        continuous_id))).bddAbove q.2) hat
  have hII_le := norm_stepIntegral_le hT.le ζ hΦII_c hMII_c (fun q ↦ le_ciSup
    (isCompact_range ((continuous_norm.comp hΦII_c).comp (continuous_const.prodMk
        continuous_id))).bddAbove q.2) hat
  have hsum : ∀ r : TimeInterval T, MI r + MII r ≤ A * (1 + ‖st.x z (delayTime hT hN r.1)‖ +
      momentNorm p (st.m (delayTime hT hN r.1)) + ‖st.y (delayTime hT hN r.1)‖) := by
    intro r
    obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_norm.comp hΦI_c).comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨v₀, -, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_norm.comp hΦII_c).comp (continuous_const.prodMk continuous_id)).continuousOn
    exact (add_le_add (ciSup_le fun u ↦ isMaxOn_iff.mp hu₀ u (Set.mem_univ u))
      (ciSup_le fun v ↦ isMaxOn_iff.mp hv₀ v (Set.mem_univ v))).trans
      (hf.1 r (st.x z (delayTime hT hN r.1)) (st.m (delayTime hT hN r.1))
        (st.y (delayTime hT hN r.1)) u₀ v₀)
  let G : TimeInterval T → ℝ := fun r ↦ A * (1 + ‖st.x z (delayTime hT hN r.1)‖ +
    momentNorm p (st.m (delayTime hT hN r.1)) + ‖st.y (delayTime hT hN r.1)‖)
  have hG_c : Continuous G := continuous_const.mul
    (((continuous_const.add (continuous_norm.comp ((st.x z).continuous.comp (hdel_c.comp
        continuous_subtype_val)))).add
      (continuous_momentNorm_comp (st.m.continuous.comp (hdel_c.comp
          continuous_subtype_val)))).add
      (continuous_norm.comp (st.y.continuous.comp (hdel_c.comp continuous_subtype_val))))
  have hshift : (∫ τ in a.1..t.1, G (clampTime hT.le τ)) =
      ∫ s in (0 : ℝ)..(t.1 - a.1), G (clampTime hT.le (a.1 + s)) := by
    simpa [add_zero, add_sub_cancel] using
      (intervalIntegral.integral_comp_add_left (fun τ ↦ G (clampTime hT.le τ)) a.1 (a := 0) (b :=
          t.1 - a.1)).symm
  have hadd := intervalIntegral.integral_add (a := a.1) (b := t.1) (μ := volume)
    (f := fun τ ↦ MI (clampTime hT.le τ)) (g := fun τ ↦ MII (clampTime hT.le τ))
    ((hMI_c.comp (continuous_clampTime hT.le)).intervalIntegrable a.1 t.1)
    ((hMII_c.comp (continuous_clampTime hT.le)).intervalIntegrable a.1 t.1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hat
    (((hMI_c.add hMII_c).comp (continuous_clampTime hT.le)).intervalIntegrable a.1 t.1)
    ((hG_c.comp (continuous_clampTime hT.le)).intervalIntegrable a.1 t.1) fun τ _ ↦ hsum
        (clampTime hT.le τ)
  calc ‖st.x z a + (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure) +
        (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure)‖
      ≤ ‖st.x z a‖ + ‖∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure‖ +
          ‖∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖st.x z a‖ + (∫ τ in a.1..t.1, MI (clampTime hT.le τ)) +
        (∫ τ in a.1..t.1, MII (clampTime hT.le τ)) := by linarith [hI_le, hII_le]
    _ = ‖st.x z a‖ + ∫ τ in a.1..t.1, (MI (clampTime hT.le τ) + MII (clampTime hT.le τ)) := by
        rw [add_assoc ‖st.x z a‖, ← hadd]
    _ ≤ ‖st.x z a‖ + ∫ s in (0 : ℝ)..(t.1 - a.1), G (clampTime hT.le (a.1 + s)) := by
        rw [← hshift]; exact add_le_add le_rfl hmono

private lemma eLpNorm_eulerStep_x {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (st : EulerStepState T p d d' U m₀ α) (r : TimeInterval T) :
    eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ‖st.x z r‖ₑ) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) =
      ENNReal.ofReal (momentNorm p (st.m r)) := by
  have h1 := eLpNorm_norm_eq_ofReal_momentNorm (st.m r)
  rw [st.m_map r, eLpNorm_map_measure (g := fun x : StateSpace d ↦ ‖x‖ₑ)
    (f := fun z ↦ st.x z r) continuous_eNorm.measurable.aestronglyMeasurable
    ((ContinuousMap.measurable_eval r).comp st.x_meas).aemeasurable] at h1
  exact h1

/-- **Lemma 5.1**: Uniform-in-$N$ joint exponential growth bound for
the Euler-delay major trajectory $\hat{y}^N$ and marginal flow $\hat{m}^N$ (with the sharp
prefactor $2At + \|y_0\| + \varsigma_p(m_0)$ and exponent $3At$). -/
theorem norm_eulerApproxMajor_add_momentNorm_le (hA : 0 ≤ A)
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (t : TimeInterval T) :
    ‖eulerApproxMajor hT hN f g y₀ α ζ t‖ +
      momentNorm p (eulerApproxMeasure hT hN f g y₀ α ζ t) ≤
      (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  let B₀ : ℝ := ‖y₀‖ + momentNorm p m₀
  have hB₀ : 0 ≤ B₀ := add_nonneg (norm_nonneg y₀) (momentNorm_nonneg p m₀)
  let φ : ℝ → ℝ := fun τ ↦ (2 * A * τ + B₀) * Real.exp (3 * A * τ)
  suffices h : ∀ k ≤ N, ∀ t : TimeInterval T, t.1 ≤ stepTime (T := T) N k →
      ‖(eulerStep hT hN f g y₀ α ζ k).y t‖ +
        momentNorm p ((eulerStep hT hN f g y₀ α ζ k).m t) ≤ φ t.1 by
    rw [eulerApproxMajor_def, eulerApproxMeasure_def, add_assoc (2 * A * t.1) ‖y₀‖]
    exact h N le_rfl t (t.2.2.trans_eq (stepTime_self hN).symm)
  intro k hkN; induction k with
  | zero =>
    intro t ht; have ht0 : t.1 = 0 := le_antisymm (ht.trans_eq (stepTime_zero N)) t.2.1
    simp only [eulerStep_zero_y, eulerStep_zero_m, φ, B₀, ht0, mul_zero, zero_add,
      Real.exp_zero, mul_one]
    exact le_rfl
  | succ k ih =>
    intro t ht; rcases le_or_gt t.1 (stepTime (T := T) N k) with hle | hgt
    · obtain ⟨hy_ag, _, hm_ag⟩ := eulerStep_agree_succ (V := V) hA hf hT hN
        (Nat.le_of_succ_le hkN) g y₀ α ζ hle
      rw [hy_ag, hm_ag]; exact ih (Nat.le_of_succ_le hkN) t hle
    · let st := eulerStep hT hN f g y₀ α ζ k; let st' := eulerStep hT hN f g y₀ α ζ (k + 1)
      let a := gridPt hT N k
      have ha_val : a.1 = stepTime (T := T) N k := gridPt_val_of_le hT hN (Nat.le_of_succ_le hkN)
      have hat : a.1 ≤ t.1 := ha_val.symm ▸ hgt.le
      let δ : ℝ := t.1 - a.1; have hδ : 0 ≤ δ := sub_nonneg.mpr hat
      have hφ_a : ‖st.y a‖ + momentNorm p (st.m a) ≤ φ a.1 := ih (Nat.le_of_succ_le hkN) a
          ha_val.le
      have hφ_nn : 0 ≤ φ a.1 := by dsimp only [φ]; have := a.2.1; positivity
      have hdel_ih : ∀ r : TimeInterval T, r.1 ≤ t.1 →
          ‖st.y (delayTime hT hN r.1)‖ + momentNorm p (st.m (delayTime hT hN r.1)) ≤ φ a.1 := by
        intro r hr; have hd_le := delayTime_val_le_stepTime hT hN (hr.trans ht)
        exact (ih (Nat.le_of_succ_le hkN) (delayTime hT hN r.1) hd_le).trans
          (linear_mul_exp_mono (by positivity) hB₀ (by positivity) (hd_le.trans_eq ha_val.symm)
            (delayTime hT hN r.1).2.1)
      obtain ⟨hy_eq, hx_eq⟩ := eulerStepNext_spec (V := V) hA hf hT hN g α ζ k st
      have hy_bnd : ‖st'.y t‖ ≤ ‖st.y a‖ + δ * (A * (1 + φ a.1)) := by
        have hdel_c := (lipschitzWith_delayTime hT hN).continuous
        let Mg : TimeInterval T → ℝ := fun r ↦
          A * (1 + momentNorm p (st.m (delayTime hT hN r.1)) + ‖st.y (delayTime hT hN r.1)‖)
        have hMg_c : Continuous Mg := continuous_const.mul
          ((continuous_const.add (continuous_momentNorm_comp
              (st.m.continuous.comp (hdel_c.comp continuous_subtype_val)))).add
            (continuous_norm.comp (st.y.continuous.comp (hdel_c.comp continuous_subtype_val))))
        dsimp only [st']; rw [eulerStep_succ_def, hy_eq]; dsimp only [ContinuousMap.coe_mk]
        rw [min_eq_right (show gridPt hT N k ≤ t from hat)]
        have hint_le := norm_stepIntegral_le hT.le ζ (continuous_g_delay hT hN g st.y st.m) hMg_c
          (fun q ↦ by
            have := hg.1 q.1 (st.y (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1)) q.2
            dsimp only [Mg]; linarith) hat
        have hmono_g : (∫ τ in a.1..t.1, Mg (clampTime hT.le τ)) ≤ δ * (A * (1 + φ a.1)) := by
          have hint_m : (∫ τ in a.1..t.1, Mg (clampTime hT.le τ)) ≤ ∫ _ in a.1..t.1, A * (1 + φ
              a.1) :=
            intervalIntegral.integral_mono_on hat
              ((hMg_c.comp (continuous_clampTime hT.le)).intervalIntegrable (μ := volume) _ _)
              (intervalIntegrable_const (c := A * (1 + φ a.1))) fun τ hτ ↦ by
                have hcl : (clampTime hT.le τ).1 ≤ t.1 := by
                  rw [clampTime_of_mem hT.le ⟨a.2.1.trans hτ.1, hτ.2.trans t.2.2⟩]; exact hτ.2
                have hdi := hdel_ih (clampTime hT.le τ) hcl
                dsimp only [Function.comp_def, Mg]; exact mul_le_mul_of_nonneg_left (by linarith)
                    hA
          rw [intervalIntegral.integral_const, smul_eq_mul] at hint_m; exact hint_m
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hint_le.trans hmono_g))
      have hm_bnd : momentNorm p (st'.m t) ≤ momentNorm p (st.m a) + δ * (A * (1 + 2 * φ a.1)) :=
          by
        let αM : Measure (StateSpace d × RelaxedControl T U) :=
          ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
        let G : (StateSpace d × RelaxedControl T U) → ℝ → ℝ := fun z s ↦ A *
          (1 + ‖st.x z (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖ +
            momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 + s)).1)) +
            ‖st.y (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖)
        have hdel_s_c : Continuous fun s : ℝ ↦ delayTime hT hN (clampTime hT.le (a.1 + s)).1 :=
          (lipschitzWith_delayTime hT hN).continuous.comp (continuous_subtype_val.comp
            ((continuous_clampTime hT.le).comp (continuous_const.add continuous_id)))
        have hG_meas : Measurable (Function.uncurry G) := by
          have hx_m : Measurable fun q : (StateSpace d × RelaxedControl T U) × ℝ ↦
              st.x q.1 (delayTime hT hN (clampTime hT.le (a.1 + q.2)).1) :=
            (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable.comp
              ((st.x_meas.comp measurable_fst).prodMk (hdel_s_c.measurable.comp measurable_snd))
          have hm_m : Measurable fun q : (StateSpace d × RelaxedControl T U) × ℝ ↦
              momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 + q.2)).1)) :=
            (continuous_momentNorm_comp (st.m.continuous.comp hdel_s_c)).measurable.comp
                measurable_snd
          have hy_m : Measurable fun q : (StateSpace d × RelaxedControl T U) × ℝ ↦
              ‖st.y (delayTime hT hN (clampTime hT.le (a.1 + q.2)).1)‖ :=
            (continuous_norm.comp (st.y.continuous.comp hdel_s_c)).measurable.comp measurable_snd
          exact ((((continuous_norm.measurable.comp hx_m).const_add 1).add hm_m).add
              hy_m).const_mul A
        have hG_cont : ∀ z, Continuous (G z) := fun z ↦ continuous_const.mul
          (((continuous_const.add (continuous_norm.comp ((st.x z).continuous.comp hdel_s_c))).add
            (continuous_momentNorm_comp (st.m.continuous.comp hdel_s_c))).add
            (continuous_norm.comp (st.y.continuous.comp hdel_s_c)))
        have hG_nn : ∀ z s, 0 ≤ G z s := fun z s ↦ by
          dsimp only [G]
          have := norm_nonneg (st.x z (delayTime hT hN (clampTime hT.le (a.1 + s)).1))
          have := momentNorm_nonneg p (st.m (delayTime hT hN (clampTime hT.le (a.1 + s)).1))
          have := norm_nonneg (st.y (delayTime hT hN (clampTime hT.le (a.1 + s)).1)); positivity
        have hpt : ∀ z, ‖st'.x z t‖ₑ ≤ ‖st.x z a‖ₑ + ‖∫ s in (0 : ℝ)..δ, G z s‖ₑ := by
          intro z; have h1 : ‖st'.x z t‖ ≤ ‖st.x z a‖ + ∫ s in (0 : ℝ)..δ, G z s := by
            dsimp only [st']; rw [eulerStep_succ_def, hx_eq z,
              min_eq_right (show gridPt hT N k ≤ t from hat)]
            exact norm_step_x_le_integral hf hT hN ζ α st z hat
          rw [← ofReal_norm, ← ofReal_norm,
            Real.eNorm_eq_ofReal (intervalIntegral.integral_nonneg hδ fun s _ ↦ hG_nn z s)]
          exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_add (norm_nonneg (st.x z
              a))
            (intervalIntegral.integral_nonneg hδ fun s _ ↦ hG_nn z s))
        have hslice : ∀ s ∈ Set.Ioc 0 δ,
            eLpNorm (fun z ↦ ‖G z s‖ₑ) p αM ≤ ENNReal.ofReal (A * (1 + 2 * φ a.1)) := by
          intro s hs; have hcl : (clampTime hT.le (a.1 + s)).1 ≤ t.1 := by
            have hr := congrArg Subtype.val (clampTime_of_mem hT.le (τ := a.1 + s)
              ⟨by linarith [a.2.1, hs.1], by linarith [hs.2, t.2.2]⟩); linarith [hs.2]
          have hdi := hdel_ih (clampTime hT.le (a.1 + s)) hcl
          let c := A * (1 + φ a.1); have hc : 0 ≤ c := by positivity
          let Xnorm : StateSpace d × RelaxedControl T U → ℝ := fun z ↦
            ‖st.x z (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖
          have h1 : eLpNorm (fun z ↦ ‖G z s‖ₑ) p αM ≤
              eLpNorm ((fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal c) +
                (fun z ↦ ENNReal.ofReal (A * Xnorm z))) p αM := by
            refine eLpNorm_mono_eNorm (continuous_eNorm.measurable.comp
              (hG_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable fun z ↦
                  ?_
            dsimp only [Pi.add_apply]; rw [eNorm_eq_self, eNorm_eq_self, Real.eNorm_eq_ofReal
                (hG_nn z s)]
            exact (ENNReal.ofReal_le_ofReal (show G z s ≤ c + A * Xnorm z by
              dsimp only [G, c, Xnorm]; nlinarith)).trans_eq
              (ENNReal.ofReal_add hc (mul_nonneg hA (norm_nonneg _)))
          have hconst : eLpNorm (fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal c) p
              αM =
              ENNReal.ofReal c := by
            rw [eLpNorm_const (ENNReal.ofReal c) hp0 (IsProbabilityMeasure.ne_zero αM),
              measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
          have hsmul : eLpNorm (fun z ↦ ENNReal.ofReal (A * Xnorm z)) p αM ≤
              ENNReal.ofReal A * ENNReal.ofReal (φ a.1) := by
            have heq2 : eLpNorm (fun z ↦ ENNReal.ofReal (Xnorm z)) p αM =
                ENNReal.ofReal (momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 +
                    s)).1))) := by
              rw [← eLpNorm_eulerStep_x α st]
              exact eLpNorm_congr_ae (ae_of_all _ fun z ↦ by dsimp only [Xnorm]; rw [ofReal_norm])
            have hmy : momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 + s)).1)) ≤ φ
                a.1 := by
              have := norm_nonneg (st.y (delayTime hT hN (clampTime hT.le (a.1 + s)).1)); linarith
            exact (eLpNorm_ofReal_const_mul_le (μ := αM) (p := p) hA (fun _ ↦ norm_nonneg
                _)).trans
              (by rw [heq2]; gcongr)
          calc eLpNorm (fun z ↦ ‖G z s‖ₑ) p αM
              ≤ ENNReal.ofReal c + ENNReal.ofReal A * ENNReal.ofReal (φ a.1) :=
                h1.trans ((eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add (le_of_eq hconst)
                    hsmul))
            _ = ENNReal.ofReal (A * (1 + 2 * φ a.1)) := by
                rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add hc (mul_nonneg hA hφ_nn)]
                congr 1; dsimp only [c]; ring
        have hLp_all : ENNReal.ofReal (momentNorm p (st'.m t)) ≤
            ENNReal.ofReal (momentNorm p (st.m a) + δ * (A * (1 + 2 * φ a.1))) := by
          rw [← eLpNorm_eulerStep_x α st' t,
            ENNReal.ofReal_add (momentNorm_nonneg p (st.m a)) (by positivity)]
          have h1 : eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ‖st'.x z t‖ₑ) p αM ≤
              eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦
                ‖st.x z a‖ₑ + ‖∫ s in (0 : ℝ)..δ, G z s‖ₑ) p αM :=
            eLpNorm_mono_eNorm (p := p) (μ := αM) (continuous_eNorm.measurable.comp
              ((ContinuousMap.measurable_eval t).comp st'.x_meas)).aestronglyMeasurable
              fun z ↦ (hpt z).trans_eq (eNorm_eq_self _).symm
          have h2 := @eLpNorm_add_le (StateSpace d × RelaxedControl T U) ℝ≥0∞ _ _ _ p αM
            (fun z ↦ ‖st.x z a‖ₑ) (fun z ↦ ‖∫ s in (0 : ℝ)..δ, G z s‖ₑ) _ Fact.out
          rw [eLpNorm_eulerStep_x α st a] at h2
          exact h1.trans (h2.trans (add_le_add le_rfl
            ((eLpNorm_intervalIntegral_le hp0 hp hp1 hδ hG_meas hG_nn hG_cont).trans
              ((setLIntegral_mono' measurableSet_Ioc hslice).trans_eq
                (by simp [Real.volume_Ioc, mul_comm, ← ENNReal.ofReal_mul hδ])))))
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (momentNorm_nonneg p (st.m a)) (by
            positivity))).mp
          hLp_all
      have hexp1 : 1 ≤ Real.exp (3 * A * a.1) := Real.one_le_exp (by have := a.2.1; positivity)
      have hta : a.1 + δ = t.1 := by dsimp only [δ]; ring
      calc ‖st'.y t‖ + momentNorm p (st'.m t)
          ≤ (‖st.y a‖ + momentNorm p (st.m a)) + 2 * A * δ + 3 * A * δ * φ a.1 := by linarith
              [hy_bnd, hm_bnd]
        _ ≤ φ a.1 + 2 * A * δ * Real.exp (3 * A * a.1) + 3 * A * δ * φ a.1 := by
            nlinarith [hφ_a, show 0 ≤ 2 * A * δ by positivity]
        _ ≤ (2 * A * t.1 + B₀) * ((1 + 3 * A * δ) * Real.exp (3 * A * a.1)) := by
            have h1' : (2 * A * (a.1 + δ) + B₀) * Real.exp (3 * A * a.1) +
                  3 * A * δ * ((2 * A * a.1 + B₀) * Real.exp (3 * A * a.1)) ≤
                (2 * A * t.1 + B₀) * ((1 + 3 * A * δ) * Real.exp (3 * A * a.1)) := by
              rw [hta]; have : 0 ≤ 3 * A * δ := by positivity
              calc _ ≤ (2 * A * t.1 + B₀) * Real.exp (3 * A * a.1) +
                    3 * A * δ * ((2 * A * t.1 + B₀) * Real.exp (3 * A * a.1)) := by gcongr
                _ = _ := by ring
            dsimp only [φ] at h1' ⊢; linarith
        _ ≤ φ t.1 := mul_le_mul_of_nonneg_left
            (by simpa [δ] using one_add_mul_exp_le_exp (c := 3 * A) (a := a.1) (t := t.1))
            (by have := t.2.1; positivity)

/-- **Lemma 5.2**: Uniform-in-$N$ exponential growth bound for the
Euler-delay minor-agent trajectory $\hat{x}^N(t, x_0, \xi)$. -/
theorem norm_eulerApproxMinor_le (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (t : TimeInterval T)
    (x₀ : StateSpace d) (ξ : RelaxedControl T U) :
    ‖eulerApproxMinor hT hN f g y₀ α ζ t x₀ ξ‖ ≤
      (‖x₀‖ + A * t.1) * Real.exp (A * t.1) +
        (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) := by
  let B₀ : ℝ := ‖y₀‖ + momentNorm p m₀
  have hB₀ : 0 ≤ B₀ := add_nonneg (norm_nonneg y₀) (momentNorm_nonneg p m₀)
  let φ : ℝ → ℝ := fun τ ↦ (2 * A * τ + B₀) * Real.exp (3 * A * τ)
  let ψ : ℝ → ℝ := fun τ ↦ (‖x₀‖ + A * τ) * Real.exp (A * τ) + φ τ
  suffices hmain : ∀ k ≤ N, ∀ t : TimeInterval T, t.1 ≤ stepTime (T := T) N k →
      ‖(eulerStep hT hN f g y₀ α ζ k).x (x₀, ξ) t‖ ≤ ψ t.1 by
    rw [eulerApproxMinor_def, add_assoc (2 * A * t.1) ‖y₀‖]
    exact hmain N le_rfl t (t.2.2.trans_eq (stepTime_self hN).symm)
  intro k hkN; induction k with
  | zero =>
    intro t ht; have ht0 : t.1 = 0 := le_antisymm (ht.trans_eq (stepTime_zero N)) t.2.1
    simp only [eulerStep_zero_x, ψ, φ, B₀, ht0, mul_zero, add_zero, zero_add, Real.exp_zero,
      mul_one]
    exact le_add_of_nonneg_right (add_nonneg (norm_nonneg y₀) (momentNorm_nonneg p m₀))
  | succ k ih =>
    intro t ht; rcases le_or_gt t.1 (stepTime (T := T) N k) with hle | hgt
    · rw [(eulerStep_agree_succ hA hf hT hN (Nat.le_of_succ_le hkN) g y₀ α ζ hle).2.1 (x₀, ξ)]
      exact ih (Nat.le_of_succ_le hkN) t hle
    · let st := eulerStep hT hN f g y₀ α ζ k; let a := gridPt hT N k
      have ha_val : a.1 = stepTime (T := T) N k := gridPt_val_of_le hT hN (Nat.le_of_succ_le hkN)
      have hat : a.1 ≤ t.1 := ha_val.symm ▸ hgt.le
      let δ : ℝ := t.1 - a.1; have hδ : 0 ≤ δ := sub_nonneg.mpr hat
      obtain ⟨_, hx_eq⟩ := eulerStepNext_spec hA hf hT hN g α ζ k st
      have hdel_s : Continuous fun s : ℝ ↦ delayTime hT hN (clampTime hT.le (a.1 + s)).1 :=
        (lipschitzWith_delayTime hT hN).continuous.comp (continuous_subtype_val.comp
          ((continuous_clampTime hT.le).comp (continuous_const.add continuous_id)))
      let G : ℝ → ℝ := fun s ↦ A *
        (1 + ‖st.x (x₀, ξ) (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖ +
          momentNorm p (st.m (delayTime hT hN (clampTime hT.le (a.1 + s)).1)) +
          ‖st.y (delayTime hT hN (clampTime hT.le (a.1 + s)).1)‖)
      have hG_c : Continuous G := continuous_const.mul
        (((continuous_const.add (continuous_norm.comp ((st.x (x₀, ξ)).continuous.comp
            hdel_s))).add
          (continuous_momentNorm_comp (st.m.continuous.comp hdel_s))).add
          (continuous_norm.comp (st.y.continuous.comp hdel_s)))
      have h1 : ‖(eulerStepNext hT hN f g α ζ k st).x (x₀, ξ) t‖ ≤
          ‖st.x (x₀, ξ) a‖ + ∫ s in (0 : ℝ)..δ, G s := by
        rw [hx_eq (x₀, ξ), min_eq_right (show gridPt hT N k ≤ t from hat)]
        exact norm_step_x_le_integral hf hT hN ζ α st (x₀, ξ) hat
      have hint_bnd : (∫ s in (0 : ℝ)..δ, G s) ≤ δ * (A * (1 + ψ a.1 + φ a.1)) := by
        have hint_m : (∫ s in (0 : ℝ)..δ, G s) ≤ ∫ _ in (0 : ℝ)..δ, A * (1 + ψ a.1 + φ a.1) :=
          intervalIntegral.integral_mono_on hδ (hG_c.intervalIntegrable (μ := volume) 0 δ)
            (intervalIntegrable_const (c := A * (1 + ψ a.1 + φ a.1))) fun s hs ↦ by
              let r := clampTime hT.le (a.1 + s)
              have hr_val : r.1 = a.1 + s := congrArg Subtype.val
                (clampTime_of_mem hT.le ⟨by linarith [a.2.1, hs.1], by linarith [hs.2, t.2.2]⟩)
              have hd_le : (delayTime hT hN r.1).1 ≤ stepTime (T := T) N k :=
                delayTime_val_le_stepTime hT hN (by linarith [hr_val, hs.2, ht])
              have hd_a : (delayTime hT hN r.1).1 ≤ a.1 := hd_le.trans_eq ha_val.symm
              have hd0 := (delayTime hT hN r.1).2.1
              have hm1 := linear_mul_exp_mono hA (norm_nonneg x₀) hA hd_a hd0; rw [add_comm (A *
                  _)] at hm1
              have hm2 := linear_mul_exp_mono (a := 2 * A) (b := B₀) (c := 3 * A)
                (by positivity) hB₀ (by positivity) hd_a hd0
              have h_ih := ih (Nat.le_of_succ_le hkN) (delayTime hT hN r.1) hd_le
              obtain ⟨hy_ag, _, hm_ag⟩ := eulerStep_agree_of_le hA hf hT hN
                (Nat.le_of_succ_le hkN) le_rfl g y₀ α ζ hd_le
              have h_maj := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT hN y₀ α ζ
                (delayTime hT hN r.1)
              rw [eulerApproxMajor_def, eulerApproxMeasure_def] at h_maj
              rw [hy_ag, hm_ag, add_assoc (2 * A * _) ‖y₀‖] at h_maj
              dsimp only [G, r, ψ, φ, B₀] at h_ih h_maj hm1 hm2 ⊢
              exact mul_le_mul_of_nonneg_left (by linarith) hA
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_m; exact hint_m
      have hψ_a : ‖st.x (x₀, ξ) a‖ ≤ ψ a.1 := ih (Nat.le_of_succ_le hkN) a ha_val.le
      have hexp1 : 1 ≤ Real.exp (A * a.1) := Real.one_le_exp (by have := a.2.1; positivity)
      have hexpA : (1 + A * δ) * Real.exp (A * a.1) ≤ Real.exp (A * t.1) := by
        simpa [δ] using one_add_mul_exp_le_exp (c := A) (a := a.1) (t := t.1)
      have hexp3 : (1 + 3 * A * δ) * Real.exp (3 * A * a.1) ≤ Real.exp (3 * A * t.1) := by
        simpa [δ] using one_add_mul_exp_le_exp (c := 3 * A) (a := a.1) (t := t.1)
      have hφ_nn : 0 ≤ φ a.1 := by dsimp only [φ]; have := a.2.1; positivity
      have ht0 := t.2.1; have hta : a.1 + δ = t.1 := by dsimp only [δ]; ring
      rw [eulerStep_succ_def]
      have h1' : A * δ ≤ A * δ * Real.exp (A * a.1) := by nlinarith [show 0 ≤ A * δ by positivity]
      have h2' : A * δ * ((‖x₀‖ + A * a.1) * Real.exp (A * a.1)) ≤
          A * δ * ((‖x₀‖ + A * t.1) * Real.exp (A * a.1)) := by gcongr
      calc ‖(eulerStepNext hT hN f g α ζ k st).x (x₀, ξ) t‖
          ≤ ψ a.1 + δ * (A * (1 + ψ a.1 + φ a.1)) := by linarith [h1, hint_bnd, hψ_a]
        _ ≤ ((‖x₀‖ + A * a.1) * Real.exp (A * a.1) + A * δ * Real.exp (A * a.1) +
              A * δ * ((‖x₀‖ + A * t.1) * Real.exp (A * a.1))) + (1 + 3 * A * δ) * φ a.1 := by
            dsimp only [ψ]; nlinarith [show 0 ≤ A * δ * φ a.1 by positivity]
        _ = (‖x₀‖ + A * t.1) * ((1 + A * δ) * Real.exp (A * a.1)) +
              (2 * A * a.1 + B₀) * ((1 + 3 * A * δ) * Real.exp (3 * A * a.1)) := by
            rw [← hta]; dsimp only [φ]; ring
        _ ≤ ψ t.1 := by
            dsimp only [ψ, φ]
            exact add_le_add (mul_le_mul_of_nonneg_left hexpA (by positivity))
              (mul_le_mul (by nlinarith [hat, hA]) hexp3 (by positivity) (by positivity))

/-- **Corollary 5.3**: Uniform-in-$N$ Lipschitz continuity of the
Euler-delay major-agent trajectory $\hat{y}^N$. -/
theorem lipschitzWith_eulerApproxMajor (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    LipschitzWith
      ⟨A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)),
        by have := momentNorm_nonneg p m₀; positivity⟩
      (eulerApproxMajor hT hN f g y₀ α ζ) := by
  let Ly : ℝ := A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))
  have hLy : 0 ≤ Ly := by have := momentNorm_nonneg p m₀; positivity
  let yN := eulerApproxMajor hT hN f g y₀ α ζ; let mN := eulerApproxMeasure hT hN f g y₀ α ζ
  refine LipschitzWith.of_dist_le_mul fun t₂ t₁ ↦ ?_
  change ‖yN t₂ - yN t₁‖ ≤ Ly * |t₂.1 - t₁.1|
  rw [eulerApproxMajor_eq_add_integral hA hf hT hN g y₀ α ζ t₂,
    eulerApproxMajor_eq_add_integral hA hf hT hN g y₀ α ζ t₁, add_sub_add_left_eq_sub]
  simpa only [RelaxedControl.measure_def] using
    norm_setIntegral_relaxedControl_sub_le hT.le ζ (continuous_g_delay hT hN g yN mN) hLy (fun q ↦
      (hg.1 q.1 (yN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) q.2).trans (by
        have h2 := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT hN y₀ α ζ (delayTime hT
            hN q.1.1)
        have h3 := linear_mul_exp_mono (a := 2 * A) (b := ‖y₀‖ + momentNorm p m₀) (c := 3 * A)
          (by positivity) (by have := momentNorm_nonneg p m₀; positivity) (by positivity)
          (delayTime hT hN q.1.1).2.2 (delayTime hT hN q.1.1).2.1
        have hly : Ly = A * (1 + (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) :=
            rfl
        nlinarith)) t₁ t₂

private lemma norm_eulerApproxMinor_sub_le (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (x₀ : StateSpace d)
    (ξ : RelaxedControl T U) (t₁ t₂ : TimeInterval T) :
    ‖eulerApproxMinor hT hN f g y₀ α ζ t₂ x₀ ξ - eulerApproxMinor hT hN f g y₀ α ζ t₁ x₀ ξ‖ ≤
      (2 * A * (1 + (‖x₀‖ + A * T) * Real.exp (A * T) +
        2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))) * |t₂.1 - t₁.1| := by
  obtain ⟨u₀⟩ := nonempty_of_relaxedControl hT ξ; obtain ⟨v₀⟩ := nonempty_of_relaxedControl hT ζ
  let Lx : ℝ := A * (1 + (‖x₀‖ + A * T) * Real.exp (A * T) +
    2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))
  have hLx : 0 ≤ Lx := by have := momentNorm_nonneg p m₀; positivity
  let xN : CurveSpace T d := eulerApproxCurve hT hN f g y₀ α ζ (x₀, ξ)
  let yN := eulerApproxMajor hT hN f g y₀ α ζ; let mN := eulerApproxMeasure hT hN f g y₀ α ζ
  let φI : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1
    (xN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) (yN (delayTime hT hN q.1.1)) q.2
  let φII : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1
    (xN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) (yN (delayTime hT hN q.1.1)) q.2
  have hsum_bnd : ∀ (u : U) (v : V) (r : TimeInterval T), ‖φI (r, u)‖ + ‖φII (r, v)‖ ≤ Lx := by
    intro u v r; let d_r := delayTime hT hN r.1
    have h1 := hf.1 r (xN d_r) (mN d_r) (yN d_r) u v
    have h2 := norm_eulerApproxMinor_le hA hf hg hp hT hN y₀ α ζ d_r x₀ ξ
    rw [← eulerApproxCurve_apply] at h2
    have h3 := norm_eulerApproxMajor_add_momentNorm_le hA hf hg hp hT hN y₀ α ζ d_r
    rw [add_assoc (2 * A * _) ‖y₀‖] at h3
    have h4 := linear_mul_exp_mono hA (norm_nonneg x₀) hA d_r.2.2 d_r.2.1
    rw [add_comm (A * _), add_comm (A * T)] at h4
    have h5 := linear_mul_exp_mono (a := 2 * A) (b := ‖y₀‖ + momentNorm p m₀) (c := 3 * A)
      (by positivity) (by have := momentNorm_nonneg p m₀; positivity) (by positivity)
      d_r.2.2 d_r.2.1
    have hlx : Lx = A * (1 + (‖x₀‖ + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) := rfl
    nlinarith
  have hI_d := norm_setIntegral_relaxedControl_sub_le hT.le ξ (continuous_fI_delay hT hN f xN mN
      yN) hLx
    (fun q ↦ (le_add_of_nonneg_right (norm_nonneg (φII (q.1, v₀)))).trans (hsum_bnd q.2 v₀ q.1))
        t₁ t₂
  have hII_d := norm_setIntegral_relaxedControl_sub_le hT.le ζ (continuous_fII_delay hT hN f xN mN
      yN) hLx
    (fun q ↦ (le_add_of_nonneg_left (norm_nonneg (φI (q.1, u₀)))).trans (hsum_bnd u₀ q.2 q.1)) t₁
        t₂
  rw [eulerApproxMinor_eq_add_integral hA hf hT hN g y₀ α ζ t₂ x₀ ξ,
    eulerApproxMinor_eq_add_integral hA hf hT hN g y₀ α ζ t₁ x₀ ξ,
    (show ∀ (u v w p q : StateSpace d), (u + v + w) - (u + p + q) = (v - p) + (w - q) from
      fun _ _ _ _ _ ↦ by abel)]
  refine (norm_add_le _ _).trans ?_
  simp_rw [← eulerApproxCurve_apply, RelaxedControl.measure_def]
  linarith [hI_d, hII_d, show 2 * (Lx * |t₂.1 - t₁.1|) = (2 * A * (1 + (‖x₀‖ + A * T) * Real.exp
      (A * T) +
    2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))) * |t₂.1 - t₁.1| by
    dsimp only [Lx]; ring]

/-- **Corollary 5.4**: Uniform-in-$N$ Lipschitz continuity of the
Euler-delay marginal flow $\hat{m}^N$ in `WassSpace p d`. -/
theorem lipschitzWith_eulerApproxMeasure (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    LipschitzWith
      ⟨2 * A * (1 + A * T * Real.exp (A * T) +
          2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
        (2 * A * Real.exp (A * T)) * momentNorm p m₀,
        by have := momentNorm_nonneg p m₀; positivity⟩
      (eulerApproxMeasure hT hN f g y₀ α ζ) := by
  let Lm : ℝ≥0 := ⟨2 * A * (1 + A * T * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
    (2 * A * Real.exp (A * T)) * momentNorm p m₀, by have := momentNorm_nonneg p m₀; positivity⟩
  refine LipschitzWith.of_dist_le_mul (K := Lm) fun t₂ t₁ ↦ ?_
  let c₀ : ℝ := (2 * A * (1 + A * T * Real.exp (A * T) +
    2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T))) * |t₂.1 - t₁.1|
  let c₁ : ℝ := (2 * A * Real.exp (A * T)) * |t₂.1 - t₁.1|
  have hm_map : ∀ t : TimeInterval T,
      ((eulerApproxMeasure hT hN f g y₀ α ζ t : ProbabilityMeasure (StateSpace d)) :
        Measure (StateSpace d)) =
      (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _).map
        ((fun f ↦ f t) ∘ eulerApproxCurve hT hN f g y₀ α ζ)) := by
    intro t
    rw [eulerApproxMeasure_def]
    simp_rw [Function.comp_def, eulerApproxCurve_def]
    exact (eulerStep hT hN f g y₀ α ζ N).m_map t
  have h1 := dist_pushforward_le_of_lip (c₀ := c₀) (c₁ := c₁)
    ((ContinuousMap.measurable_eval t₂).comp (measurable_eulerApproxCurve hT hN f g y₀ α ζ))
    ((ContinuousMap.measurable_eval t₁).comp (measurable_eulerApproxCurve hT hN f g y₀ α ζ))
    (hm_map t₂) (hm_map t₁)
    (mul_nonneg (by have := momentNorm_nonneg p m₀; positivity) (abs_nonneg _))
    (mul_nonneg (by positivity) (abs_nonneg _)) (fun _ ↦ norm_nonneg _)
    (fun ⟨x₀, ξ⟩ ↦ by
      dsimp only [Function.comp_def]
      simp_rw [eulerApproxCurve_apply]
      exact (norm_eulerApproxMinor_sub_le hA hf hg hp hT hN y₀ α ζ x₀ ξ t₁ t₂).trans_eq
        (by dsimp only [c₀, c₁]; ring))
    (eLpNorm_fst_ofReal_ne_top α)
  rw [eLpNorm_fst_ofReal_toReal α] at h1; rw [Subtype.dist_eq, Real.dist_eq]
  refine h1.trans_eq ?_
  rw [show (Lm : ℝ) = 2 * A * (1 + A * T * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
    (2 * A * Real.exp (A * T)) * momentNorm p m₀ from rfl]
  dsimp only [c₀, c₁]; ring

/-- **Lemma 5.5**: Uniform-in-$(N, x_0, \xi)$ Lipschitz
continuity of $\hat{x}^N(\cdot, x_0, \xi)$ when $\|x_0\| \le C$. -/
theorem lipschitzWith_eulerApproxMinor_of_norm_le {C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g) (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) {x₀ : StateSpace d} (hx₀ : ‖x₀‖ ≤ C) (ξ : RelaxedControl T U) :
    LipschitzWith
      ⟨2 * A * (1 + (C + A * T) * Real.exp (A * T) +
          2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)),
        by have := momentNorm_nonneg p m₀; positivity⟩
      (eulerApproxCurve hT hN f g y₀ α ζ (x₀, ξ)) := by
  let Lx : ℝ≥0 := ⟨2 * A * (1 + (C + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)),
    by have := momentNorm_nonneg p m₀; positivity⟩
  refine LipschitzWith.of_dist_le_mul (K := Lx) fun t₂ t₁ ↦ ?_
  rw [dist_eq_norm, eulerApproxCurve_apply, eulerApproxCurve_apply, Subtype.dist_eq, Real.dist_eq]
  refine (norm_eulerApproxMinor_sub_le hA hf hg hp hT hN y₀ α ζ x₀ ξ t₁ t₂).trans ?_
  have hm0 := momentNorm_nonneg p m₀
  have h1 : 1 + (‖x₀‖ + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) ≤
      1 + (C + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) := by gcongr
  rw [show (Lx : ℝ) = 2 * A * (1 + (C + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) from rfl]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
    (abs_nonneg _)).trans_eq (by ring)

end AprioriEstimates

end Papers.arxiv_2212_05736
