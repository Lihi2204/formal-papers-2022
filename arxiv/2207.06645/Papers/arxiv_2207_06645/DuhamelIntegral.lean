module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v3, https://arxiv.org/abs/2207.06645v3, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.DuhamelCalculus

/-!
# Continuity of Nonlinearity Derivatives and Duhamel Integral Calculus in $H_{\mathcal{L}}^1(G)$

This module completes the Duhamel calculus for Section 5 (`\label{sec6}`) and Theorem 1.4
(`\label{thm22}`) of `arXiv:2207.06645`:

1. `continuousOn_powerNonlinearityDeriv`: continuity of $t \mapsto DF(u(t))(\partial_t u(t)) \in
   L^2(G)$ on $[0, T]$ for every $u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$.
2. `duhamelIntegral`, `norm_duhamelIntegral_le`, `continuousOn_duhamelIntegral`: the smoothing
   Duhamel integral $I[F](t) = \int_0^t E_1(t - s) F(s)\,ds \in H_{\mathcal{L}}^1(G)$ and its
   uniform $H_{\mathcal{L}}^1(G)$ bound (`\eqref{1}`).
3. `hasDerivWithinAt_duhamelIntegral`: the integration-by-parts derivative identity (`\eqref{f}`)
   $$\partial_t \int_0^t E_1(t - s) F(s)\,ds = E_1(t) F(0) + \int_0^t E_1(t - s) F'(s)\,ds$$
   in $H_{\mathcal{L}}^1(G)$ for $F \in C^1([0, T], L^2(G))$.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold

namespace Papers.arxiv_2207_06645

section DuhamelCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

private lemma continuous_powerComplexDeriv_left {p : ℝ} (hp1 : 1 < p) (w : ℂ) :
    Continuous fun z : ℂ ↦ powerComplexDeriv p z w := by
  have hp_pos : 0 < p := by linarith
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hw : w = 0
    · subst hw
      refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      simp [powerComplexDeriv_def, hε]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h_tend : Tendsto (fun z : ℂ ↦ p * ‖z‖ ^ (p - 1) * ‖w‖) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
          have h1' := ((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto 0).comp
            (tendsto_norm_zero (E := ℂ))
          rwa [Real.zero_rpow (sub_pos.mpr hp1).ne'] at h1'
        have h0'' : p * (0 : ℝ) * ‖w‖ = 0 := by ring
        rw [← h0'']
        exact (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhds_nhds.mp h_tend) ε hε
      refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
      have h0_val : powerComplexDeriv p 0 w = 0 := by simp [powerComplexDeriv_def]
      rw [h0_val, dist_zero_right]
      calc ‖powerComplexDeriv p z w‖
          ≤ p * ‖z‖ ^ (p - 1) * ‖w‖ := norm_powerComplexDeriv_le hp_pos.le z w
        _ < ε := by
            have := hδ hz
            rwa [Real.dist_eq, sub_zero,
              abs_of_nonneg (by positivity)] at this
  · have h_open : {z : ℂ | z ≠ 0} ∈ 𝓝 z₀ := isOpen_ne.mem_nhds hz₀
    have h_eq : (fun z : ℂ ↦ powerComplexDeriv p z w) =ᶠ[𝓝 z₀]
        fun z : ℂ ↦ ((p * (z.re ^ 2 + z.im ^ 2) ^ ((p - 2) / 2) *
          (z.re * w.re + z.im * w.im) : ℝ) : ℂ) := by
      filter_upwards [h_open] with z _
      rw [powerComplexDeriv_def]
      congr 2
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
      push_cast; ring_nf
    refine ContinuousAt.congr ?_ h_eq.symm
    have h_nz : z₀.re ^ 2 + z₀.im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact (sq_pos_of_pos (norm_pos_iff.mpr hz₀)).ne'
    have h_base : Continuous fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 :=
      (Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)
    have h_rpow : ContinuousAt (fun z : ℂ ↦ (z.re ^ 2 + z.im ^ 2) ^ ((p - 2) / 2)) z₀ :=
      ContinuousAt.rpow_const h_base.continuousAt (Or.inl h_nz)
    have h_lin : Continuous fun z : ℂ ↦ z.re * w.re + z.im * w.im :=
      (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)
    exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul h_rpow).mul h_lin.continuousAt)

private lemma tendsto_powerNonlinearityDeriv_left {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f : ℕ → SpectralSobolevH hbi models 1) (f₀ w₀ : SpectralSobolevH hbi models 1)
    (hf_bound : ∀ k : ℕ, ‖f k - f₀‖ ≤ (1 / 2 : ℝ) ^ k) :
    Tendsto (fun k ↦
      powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀ -
        powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have h2p_ge : 2 ≤ 2 * p := by linarith
  have h2p_top : 2 * p ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    calc 2 * p ≤ 2 * ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by ring
  obtain ⟨CGN, hCGN_pos, hGN⟩ := gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top
  obtain ⟨hθ0, hθ1⟩ := gagliardoExponent_mem_Icc hn h2p_ge h2p_top
  have h_gn_bound : ∀ g : SpectralSobolevH hbi models 1,
      ∫ x, ‖(g.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G ≤ (CGN * ‖g‖) ^ (2 * p) := by
    intro g
    obtain ⟨hmem, h_lq⟩ := hGN g
    have h2p_pos : 0 < 2 * p := by positivity
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 h2p_pos).ne'
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal h2p_pos.le] at h_lq
    have h_l2_le : ‖g.val‖ ≤ ‖g‖ := by
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
    have h1 : (∫ x, ‖(g.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ ((2 * p)⁻¹) ≤
        CGN * ‖g‖ := by
      calc (∫ x, ‖(g.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ ((2 * p)⁻¹)
          ≤ CGN * ‖g‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖g.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := h_lq
        _ ≤ CGN * ‖g‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
              ‖g‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := by gcongr
        _ = CGN * ‖g‖ := by
            rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg g) hθ0 (by linarith),
              add_sub_cancel, Real.rpow_one]
    have h2 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      h1 h2p_pos.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ h2p_pos.ne', Real.rpow_one] at h2
    exact h2
  let g_m : ℕ → G → ℝ≥0∞ := fun m x ↦
    ENNReal.ofReal (‖((f m - f₀).val : G → ℂ) x‖ ^ (2 * p))
  have hg_meas : ∀ m, AEMeasurable (g_m m) (TauCeti.haarProb G) := fun m ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hGN (f m - f₀)).1.aemeasurable.norm.pow_const _)
  have h_lint_sum : ∫⁻ x, ∑' m, g_m m x ∂TauCeti.haarProb G < ⊤ := by
    rw [lintegral_tsum hg_meas]
    have h_term_le : ∀ m : ℕ,
        ∫⁻ x, g_m m x ∂TauCeti.haarProb G ≤
          ENNReal.ofReal ((CGN ^ (2 * p)) * (((1 / 2 : ℝ) ^ (2 * p)) ^ m)) := by
      intro m
      have hint_m := (hGN (f m - f₀)).1.integrable_norm_rpow
        (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity)] at hint_m
      rw [← ofReal_integral_eq_lintegral_ofReal hint_m
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ x, ‖((f m - f₀).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G
          ≤ (CGN * ‖f m - f₀‖) ^ (2 * p) := h_gn_bound (f m - f₀)
        _ ≤ (CGN * (1 / 2 : ℝ) ^ m) ^ (2 * p) := by gcongr; exact hf_bound m
        _ = CGN ^ (2 * p) * ((1 / 2 : ℝ) ^ (m : ℝ)) ^ (2 * p) := by
            rw [Real.mul_rpow hCGN_pos.le (by positivity), Real.rpow_natCast]
        _ = CGN ^ (2 * p) * (((1 / 2 : ℝ) ^ (2 * p)) ^ m) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), mul_comm (m : ℝ) (2 * p)]
    have h_geom : Summable fun m : ℕ ↦ (CGN ^ (2 * p)) * (((1 / 2 : ℝ) ^ (2 * p)) ^ m) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one (by positivity) (by norm_num) (by positivity))).mul_left _
    have h_enn_sum : ∑' m : ℕ, ENNReal.ofReal ((CGN ^ (2 * p)) * (((1 / 2 : ℝ) ^ (2 * p)) ^ m)) <
        ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) h_geom]
      exact ENNReal.ofReal_lt_top
    exact (tsum_le_tsum h_term_le).trans_lt h_enn_sum
  have hae_fin : ∀ᵐ x ∂TauCeti.haarProb G, ∑' m, g_m m x < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hg_meas) h_lint_sum.ne
  let S_real : G → ℝ := fun x ↦ (∑' m, g_m m x).toReal
  have hS_int : Integrable S_real (TauCeti.haarProb G) :=
    integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hg_meas) h_lint_sum.ne
  let dom : G → ℝ := fun x ↦
    (2 * p) ^ 2 * 2 ^ (2 * p + 1) *
      (‖(w₀.val : G → ℂ) x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x)
  have hdom_int : Integrable dom (TauCeti.haarProb G) := by
    have hw_int := (hGN w₀).1.integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    have hf_int := (hGN f₀).1.integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * p)] at hw_int hf_int
    exact ((hw_int.add hf_int).add hS_int).const_mul _
  let d : ℕ → Lp ℂ 2 (TauCeti.haarProb G) := fun k ↦
    powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀ -
      powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀
  let F_seq : ℕ → G → ℝ := fun k x ↦ ‖(d k : G → ℂ) x‖ ^ (2 : ℝ)
  have h_meas : ∀ k : ℕ, AEStronglyMeasurable (F_seq k) (TauCeti.haarProb G) := fun k ↦
    (Real.continuous_rpow_const zero_le_two).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (d k)).norm
  have h_sq_lim : Tendsto (fun k : ℕ ↦ ∫ x, F_seq k x ∂TauCeti.haarProb G)
      atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ x, (0 : ℝ) ∂TauCeti.haarProb G := by simp
    rw [h0_eq]
    refine tendsto_integral_filter_of_dominated_convergence dom
      (Filter.Eventually.of_forall h_meas)
      (Filter.Eventually.of_forall fun k ↦ ?_) hdom_int ?_
    · filter_upwards [hae_fin,
        Lp.coeFn_sub (powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀)
          (powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀),
        powerNonlinearityDeriv_coeFn h hn hp1 hp_top (f k) w₀,
        powerNonlinearityDeriv_coeFn h hn hp1 hp_top f₀ w₀,
        Lp.coeFn_sub (f k).val f₀.val] with x hx_fin h1 h2 h3 h4
      dsimp only [F_seq]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), h1, Pi.sub_apply, h2, h3,
        Real.rpow_two]
      have hdiff_k : ‖(f k).val x - f₀.val x‖ ^ (2 * p) ≤ S_real x := by
        have hv : ((f k - f₀).val : G → ℂ) x = (f k).val x - f₀.val x := by
          have : (f k - f₀).val = (f k).val - f₀.val := rfl
          rw [this, h4, Pi.sub_apply]
        dsimp only [S_real]
        have hle_enn : g_m k x ≤ ∑' m, g_m m x := le_tsum (fun m ↦ g_m m x) k
        have hle_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hx_fin.ne).mpr hle_enn
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), hv] at hle_real
        exact hle_real
      have hfk_norm : ‖(f k).val x‖ ≤ ‖(f k).val x - f₀.val x‖ + ‖f₀.val x‖ := by
        simpa using norm_add_le ((f k).val x - f₀.val x) (f₀.val x)
      have hfk_2p : ‖(f k).val x‖ ^ (2 * p) ≤
          2 ^ (2 * p) * (‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) := by
        have ha : 0 ≤ ‖(f k).val x - f₀.val x‖ := norm_nonneg _
        have hb : 0 ≤ ‖(f₀.val : G → ℂ) x‖ := norm_nonneg _
        have h1' : ‖(f k).val x‖ ^ (2 * p) ≤
            (‖(f k).val x - f₀.val x‖ + ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) :=
          Real.rpow_le_rpow (norm_nonneg _) hfk_norm (by positivity)
        have hab_max : ‖(f k).val x - f₀.val x‖ + ‖(f₀.val : G → ℂ) x‖ ≤
            2 * max ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖ := by
          linarith [le_max_left ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖,
            le_max_right ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖]
        have hmax_pow : (max ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) ≤
            ‖(f k).val x - f₀.val x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) := by
          rcases le_total ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖ with hle | hle
          · rw [max_eq_right hle]
            exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
          · rw [max_eq_left hle]
            exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
        have h2' : (‖(f k).val x - f₀.val x‖ + ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) ≤
            2 ^ (2 * p) *
              (‖(f k).val x - f₀.val x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p)) := by
          calc (‖(f k).val x - f₀.val x‖ + ‖(f₀.val : G → ℂ) x‖) ^ (2 * p)
              ≤ (2 * max ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) :=
                Real.rpow_le_rpow (add_nonneg ha hb) hab_max (by positivity)
            _ = 2 ^ (2 * p) * (max ‖(f k).val x - f₀.val x‖ ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) :=
                Real.mul_rpow zero_le_two (le_max_of_le_left ha)
            _ ≤ 2 ^ (2 * p) *
                  (‖(f k).val x - f₀.val x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p)) := by
                gcongr
        calc ‖(f k).val x‖ ^ (2 * p)
            ≤ (‖(f k).val x - f₀.val x‖ + ‖(f₀.val : G → ℂ) x‖) ^ (2 * p) := h1'
          _ ≤ 2 ^ (2 * p) *
                (‖(f k).val x - f₀.val x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p)) := h2'
          _ ≤ 2 ^ (2 * p) * (S_real x + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p)) :=
              mul_le_mul_of_nonneg_left (by linarith [hdiff_k]) (by positivity)
          _ = 2 ^ (2 * p) * (‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) := by ring
      have h_deriv_sum : ‖powerComplexDeriv p ((f k).val x) (w₀.val x) -
          powerComplexDeriv p (f₀.val x) (w₀.val x)‖ ≤
          p * ‖w₀.val x‖ * (‖(f k).val x‖ ^ (p - 1) + ‖f₀.val x‖ ^ (p - 1)) := by
        calc ‖powerComplexDeriv p ((f k).val x) (w₀.val x) -
              powerComplexDeriv p (f₀.val x) (w₀.val x)‖
            ≤ ‖powerComplexDeriv p ((f k).val x) (w₀.val x)‖ +
                ‖powerComplexDeriv p (f₀.val x) (w₀.val x)‖ := norm_sub_le _ _
          _ ≤ p * ‖(f k).val x‖ ^ (p - 1) * ‖w₀.val x‖ +
                p * ‖f₀.val x‖ ^ (p - 1) * ‖w₀.val x‖ :=
              add_le_add (norm_powerComplexDeriv_le hp_pos.le _ _)
                (norm_powerComplexDeriv_le hp_pos.le _ _)
          _ = p * ‖w₀.val x‖ * (‖(f k).val x‖ ^ (p - 1) + ‖f₀.val x‖ ^ (p - 1)) := by ring
      have h_young : ∀ z : ℂ,
          ‖w₀.val x‖ ^ (2 : ℕ) * ‖z‖ ^ (2 * (p - 1)) ≤
            ‖w₀.val x‖ ^ (2 * p) + ‖z‖ ^ (2 * p) := by
        intro z
        rcases le_total ‖w₀.val x‖ ‖z‖ with hwz | hzw
        · have h1'' : ‖w₀.val x‖ ^ 2 * ‖z‖ ^ (2 * (p - 1)) ≤
              ‖z‖ ^ 2 * ‖z‖ ^ (2 * (p - 1)) := by gcongr
          have h2'' : ‖z‖ ^ 2 * ‖z‖ ^ (2 * (p - 1)) = ‖z‖ ^ (2 * p) := by
            conv_lhs => lhs; rw [← Real.rpow_natCast ‖z‖ 2]
            rw [← Real.rpow_add_of_nonneg (norm_nonneg z) (by positivity) (by linarith)]
            congr 1; push_cast; ring
          linarith [Real.rpow_nonneg (norm_nonneg (w₀.val x)) (2 * p)]
        · have h1'' : ‖w₀.val x‖ ^ 2 * ‖z‖ ^ (2 * (p - 1)) ≤
              ‖w₀.val x‖ ^ 2 * ‖w₀.val x‖ ^ (2 * (p - 1)) := by gcongr
          have h2'' : ‖w₀.val x‖ ^ 2 * ‖w₀.val x‖ ^ (2 * (p - 1)) = ‖w₀.val x‖ ^ (2 * p) := by
            conv_lhs => lhs; rw [← Real.rpow_natCast ‖w₀.val x‖ 2]
            rw [← Real.rpow_add_of_nonneg (norm_nonneg (w₀.val x)) (by positivity) (by linarith)]
            congr 1; push_cast; ring
          linarith [Real.rpow_nonneg (norm_nonneg z) (2 * p)]
      have ha2 : (‖(f k).val x‖ ^ (p - 1)) ^ 2 = ‖(f k).val x‖ ^ (2 * (p - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast
        rw [mul_comm (p - 1) 2]
      have hb2 : (‖f₀.val x‖ ^ (p - 1)) ^ 2 = ‖f₀.val x‖ ^ (2 * (p - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; push_cast
        rw [mul_comm (p - 1) 2]
      have hsq_ab : (‖(f k).val x‖ ^ (p - 1) + ‖f₀.val x‖ ^ (p - 1)) ^ 2 ≤
          2 * (‖(f k).val x‖ ^ (2 * (p - 1)) + ‖f₀.val x‖ ^ (2 * (p - 1))) := by
        nlinarith [sq_nonneg (‖(f k).val x‖ ^ (p - 1) - ‖f₀.val x‖ ^ (p - 1)), ha2, hb2]
      have h_step1 := pow_le_pow_left₀ (norm_nonneg _) h_deriv_sum 2
      have h2p_ge1 : (1 : ℝ) ≤ 2 ^ (2 * p) := Real.one_le_rpow one_le_two (by positivity)
      have h2p1_eq : (2 : ℝ) ^ (2 * p + 1) = 2 * 2 ^ (2 * p) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring
      dsimp only [dom]
      calc ‖powerComplexDeriv p ((f k).val x) (w₀.val x) -
            powerComplexDeriv p (f₀.val x) (w₀.val x)‖ ^ 2
          ≤ (p * ‖w₀.val x‖ * (‖(f k).val x‖ ^ (p - 1) + ‖f₀.val x‖ ^ (p - 1))) ^ 2 := h_step1
        _ = p ^ 2 * ‖w₀.val x‖ ^ 2 *
              (‖(f k).val x‖ ^ (p - 1) + ‖f₀.val x‖ ^ (p - 1)) ^ 2 := by ring
        _ ≤ p ^ 2 * ‖w₀.val x‖ ^ 2 *
              (2 * (‖(f k).val x‖ ^ (2 * (p - 1)) + ‖f₀.val x‖ ^ (2 * (p - 1)))) :=
            mul_le_mul_of_nonneg_left hsq_ab (by positivity)
        _ = 2 * p ^ 2 * (‖w₀.val x‖ ^ 2 * ‖(f k).val x‖ ^ (2 * (p - 1)) +
              ‖w₀.val x‖ ^ 2 * ‖f₀.val x‖ ^ (2 * (p - 1))) := by ring
        _ ≤ 2 * p ^ 2 * ((‖w₀.val x‖ ^ 2 * ‖(f k).val x‖ ^ (2 * (p - 1))) +
              (‖w₀.val x‖ ^ 2 * ‖f₀.val x‖ ^ (2 * (p - 1)))) := le_rfl
        _ ≤ 2 * p ^ 2 * ((‖w₀.val x‖ ^ (2 * p) + ‖(f k).val x‖ ^ (2 * p)) +
              (‖w₀.val x‖ ^ (2 * p) + ‖f₀.val x‖ ^ (2 * p))) := by
            gcongr
            · exact h_young ((f k).val x)
            · exact h_young (f₀.val x)
        _ ≤ 2 * p ^ 2 * (2 * ‖w₀.val x‖ ^ (2 * p) + ‖f₀.val x‖ ^ (2 * p) +
              2 ^ (2 * p) * (‖f₀.val x‖ ^ (2 * p) + S_real x)) := by
            have := hfk_2p
            have hw_nn : 0 ≤ ‖w₀.val x‖ ^ (2 * p) := Real.rpow_nonneg (norm_nonneg _) _
            have hf_nn : 0 ≤ ‖f₀.val x‖ ^ (2 * p) := Real.rpow_nonneg (norm_nonneg _) _
            nlinarith [sq_nonneg p]
        _ ≤ (2 * p) ^ 2 * 2 ^ (2 * p + 1) *
              (‖(w₀.val : G → ℂ) x‖ ^ (2 * p) + ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) := by
            rw [h2p1_eq]
            have hw_nn : 0 ≤ ‖(w₀.val : G → ℂ) x‖ ^ (2 * p) := Real.rpow_nonneg (norm_nonneg _) _
            have hf_nn : 0 ≤ ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) := Real.rpow_nonneg (norm_nonneg _) _
            have hS_nn : 0 ≤ S_real x := ENNReal.toReal_nonneg
            have hsum_nn : 0 ≤ ‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x := by linarith
            have h_inner_le : 2 * ‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) +
                2 ^ (2 * p) * (‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) ≤
                (2 * 2 ^ (2 * p)) * (‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                  ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) := by
              nlinarith
            calc 2 * p ^ 2 * (2 * ‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                  ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) +
                  2 ^ (2 * p) * (‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x))
                ≤ (4 * p ^ 2) * ((2 * 2 ^ (2 * p)) * (‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                    ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x)) :=
                  mul_le_mul (by nlinarith [sq_nonneg p]) h_inner_le
                    (by positivity) (by positivity)
              _ = (2 * p) ^ 2 * (2 * 2 ^ (2 * p)) * (‖(w₀.val : G → ℂ) x‖ ^ (2 * p) +
                    ‖(f₀.val : G → ℂ) x‖ ^ (2 * p) + S_real x) := by ring
    · filter_upwards [hae_fin,
        ae_all_iff.mpr fun k ↦
          Lp.coeFn_sub (powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀)
            (powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀),
        ae_all_iff.mpr fun k ↦ powerNonlinearityDeriv_coeFn h hn hp1 hp_top (f k) w₀,
        powerNonlinearityDeriv_coeFn h hn hp1 hp_top f₀ w₀,
        ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (f k).val f₀.val] with x hx_fin h1 h2 h3 h4
      dsimp only [F_seq]
      have hsum_real : Summable fun m : ℕ ↦ ‖((f m - f₀).val : G → ℂ) x‖ ^ (2 * p) := by
        have h_iff := ENNReal.tsum_coe_ne_top_iff_summable (f := fun m : ℕ ↦
          Real.toNNReal (‖((f m - f₀).val : G → ℂ) x‖ ^ (2 * p)))
        have h_eq_enn : (fun m : ℕ ↦
            ENNReal.ofNNReal (Real.toNNReal (‖((f m - f₀).val : G → ℂ) x‖ ^ (2 * p)))) =
            fun m : ℕ ↦ g_m m x := rfl
        rw [h_eq_enn] at h_iff
        have h_nnreal := h_iff.mp hx_fin.ne
        refine (NNReal.summable_coe.mpr h_nnreal).congr fun m ↦ ?_
        exact Real.coe_toNNReal _ (Real.rpow_nonneg (norm_nonneg _) _)
      have h_pow_lim : Tendsto (fun k : ℕ ↦ ‖((f k - f₀).val : G → ℂ) x‖ ^ (2 * p))
          atTop (𝓝 0) := hsum_real.tendsto_atTop_zero
      have h_norm_lim : Tendsto (fun k : ℕ ↦ ‖((f k - f₀).val : G → ℂ) x‖) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ (‖((f k - f₀).val : G → ℂ) x‖ ^ (2 * p)) ^ ((2 * p)⁻¹))
            atTop (𝓝 ((0 : ℝ) ^ ((2 * p)⁻¹))) :=
          ((Real.continuous_rpow_const (by positivity)).tendsto 0).comp h_pow_lim
        rw [Real.zero_rpow (by positivity)] at hinv
        refine hinv.congr fun k ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ (by positivity), Real.rpow_one]
      have h_pt_lim : Tendsto (fun k : ℕ ↦ (f k).val x) atTop (𝓝 (f₀.val x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine h_norm_lim.congr fun k ↦ ?_
        have hv : ((f k - f₀).val : G → ℂ) x = (f k).val x - f₀.val x := by
          have : (f k - f₀).val = (f k).val - f₀.val := rfl
          rw [this, h4 k, Pi.sub_apply]
        rw [hv]
      have h_comp := ((continuous_powerComplexDeriv_left hp1 (w₀.val x)).tendsto
        (f₀.val x)).comp h_pt_lim
      have h0' : (0 : ℝ) =
          ‖powerComplexDeriv p (f₀.val x) (w₀.val x) -
            powerComplexDeriv p (f₀.val x) (w₀.val x)‖ ^ (2 : ℝ) := by simp
      rw [h0']
      refine ((Real.continuous_rpow_const zero_le_two).continuousAt.tendsto.comp
        continuous_norm.continuousAt).comp ?_
      refine (h_comp.sub tendsto_const_nhds).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [h1 k, Pi.sub_apply, h2 k, h3]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_norm_sq : ∀ k : ℕ,
      ‖powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀ -
        powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀‖ ^ 2 =
      ∫ x, F_seq k x ∂TauCeti.haarProb G := by
    intro k
    change ‖d k‖ ^ 2 = ∫ x, F_seq k x ∂TauCeti.haarProb G
    rw [Lp.norm_def,
      (Lp.memLp (d k)).eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    norm_num
    simp only [F_seq, Real.rpow_two]
  have h_sqrt : Tendsto (fun k : ℕ ↦
      Real.sqrt (∫ x, F_seq k x ∂TauCeti.haarProb G)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h_sq_lim
  refine h_sqrt.congr fun k ↦ ?_
  rw [sub_zero, ← h_norm_sq k, Real.sqrt_sq (norm_nonneg _)]

/-- Continuity of $t \mapsto DF(u(t))(\partial_t u(t)) \in L^2(G)$ on $[0, T]$ for
$u \in X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$. -/
theorem continuousOn_powerNonlinearityDeriv {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {T : ℝ} (u : EvolutionC1Space hbi models T) :
    ContinuousOn
      (fun t ↦ powerNonlinearityDeriv h hn hp1 hp_top (u.val t) (u.deriv t))
      (Set.Icc 0 T) := by
  obtain ⟨CDF, hCDF_pos, hDF_bound⟩ := exists_norm_powerNonlinearityDeriv_le hbi h hn hp1 hp_top
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro s s₀ hs
  let t : ℕ → ℝ := fun k ↦ (s k).1
  let t₀ : ℝ := s₀.1
  have ht_mem : ∀ k, t k ∈ Set.Icc 0 T := fun k ↦ (s k).2
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := s₀.2
  have ht_lim : Tendsto t atTop (𝓝 t₀) := (continuous_subtype_val.tendsto s₀).comp hs
  refine tendsto_of_subseq_tendsto fun ψ hψ_mono ↦ ?_
  let t' : ℕ → ℝ := t ∘ ψ
  have ht'_mem : ∀ k, t' k ∈ Set.Icc 0 T := fun k ↦ ht_mem (ψ k)
  have ht'_lim : Tendsto t' atTop (𝓝 t₀) := ht_lim.comp hψ_mono
  have hu_t'_val : Tendsto (fun k ↦ u.val (t' k)) atTop (𝓝 (u.val t₀)) :=
    (u.continuous_val.continuousWithinAt ht₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht'_lim, Filter.Eventually.of_forall ht'_mem⟩)
  have hu_t'_deriv : Tendsto (fun k ↦ u.deriv (t' k)) atTop (𝓝 (u.deriv t₀)) :=
    (u.continuous_deriv.continuousWithinAt ht₀_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht'_lim, Filter.Eventually.of_forall ht'_mem⟩)
  have hex : ∀ k M : ℕ, ∃ n ≥ M, ‖u.val (t' n) - u.val t₀‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k M
    have h_norm0 : Tendsto (fun n ↦ ‖u.val (t' n) - u.val t₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_t'_val
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp h_norm0) ((1 / 2 : ℝ) ^ k) (by positivity))
    refine ⟨max N M, le_max_right N M, ?_⟩
    have hlt := hN (max N M) (le_max_left N M)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le
  classical
  let φ : ℕ → ℕ := Nat.rec (Nat.find (hex 0 0)) fun k prev ↦ Nat.find (hex (k + 1) (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Nat.find_spec (hex (k + 1) (φ k + 1))).1
  have hφ_bound : ∀ k : ℕ, ‖u.val (t' (φ k)) - u.val t₀‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    cases k with
    | zero => exact (Nat.find_spec (hex 0 0)).2
    | succ k => exact (Nat.find_spec (hex (k + 1) (φ k + 1))).2
  refine ⟨φ, ?_⟩
  dsimp only [Function.comp_apply]
  let f : ℕ → SpectralSobolevH hbi models 1 := fun k ↦ u.val (t' (φ k))
  let f₀ : SpectralSobolevH hbi models 1 := u.val t₀
  let w : ℕ → SpectralSobolevH hbi models 1 := fun k ↦ u.deriv (t' (φ k))
  let w₀ : SpectralSobolevH hbi models 1 := u.deriv t₀
  have h_term1 : Tendsto (fun k ↦ powerNonlinearityDeriv h hn hp1 hp_top (f k) (w k - w₀))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa using hDF_bound (f k) (w k - w₀)) ?_
    have hf_lim : Tendsto f atTop (𝓝 f₀) := hu_t'_val.comp hφ_mono.tendsto_atTop
    have hw_lim : Tendsto (fun k ↦ ‖w k - w₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hu_t'_deriv.comp hφ_mono.tendsto_atTop)
    have h0 : CDF * ‖f₀‖ ^ (p - 1) * 0 = 0 := by ring
    rw [← h0]
    exact (tendsto_const_nhds.mul
      (((Real.continuous_rpow_const (sub_nonneg.mpr hp1.le)).tendsto _).comp hf_lim.norm)).mul
      hw_lim
  have h_term2 := tendsto_powerNonlinearityDeriv_left h hn hp1 hp_top f f₀ w₀ hφ_bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sum := h_term1.add h_term2
  rw [add_zero] at h_sum
  have h_sum_norm : Tendsto (fun k ↦
      ‖powerNonlinearityDeriv h hn hp1 hp_top (f k) (w k - w₀) +
        (powerNonlinearityDeriv h hn hp1 hp_top (f k) w₀ -
          powerNonlinearityDeriv h hn hp1 hp_top f₀ w₀)‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_iff_norm_sub_tendsto_zero.mp h_sum
  refine h_sum_norm.congr fun k ↦ ?_
  dsimp only [Set.domRestrict_apply, Function.comp_apply, f, f₀, w, w₀, t', t, t₀]
  congr 1
  rw [← powerNonlinearityDeriv_sub_right h hn hp1 hp_top (u.val (s (ψ (φ k))).1)
    (u.deriv (s (ψ (φ k))).1) (u.deriv s₀.1)]
  abel

/-! ### 2. Duhamel Integral Calculus in $H_{\mathcal{L}}^1(G)$ -/

private lemma continuousOn_wavePropOneSobolev_comp (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {α : Type*} [TopologicalSpace α] {S : Set α}
    {τ : α → ℝ} (hτ : ContinuousOn τ S)
    {F : α → Lp ℂ 2 (TauCeti.haarProb G)} (hF : ContinuousOn F S) :
    ContinuousOn
      (fun a ↦ wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right (τ a) 0) (F a)) S := by
  intro a₀ ha₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousAt_iff.mp
    ((continuous_wavePropOneSobolev_apply hbi h (F a₀)).continuousAt (x := τ a₀)))
    (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ a in 𝓝[S] a₀, dist (τ a) (τ a₀) < δ₁ :=
    Metric.tendsto_nhds.mp (hτ a₀ ha₀) δ₁ hδ₁_pos
  have h2 : ∀ᶠ a in 𝓝[S] a₀, dist (F a) (F a₀) < ε / (2 * CE) :=
    Metric.tendsto_nhds.mp (hF a₀ ha₀) (ε / (2 * CE)) (by positivity)
  filter_upwards [h1, h2] with a ha1 ha2
  rw [dist_eq_norm]
  have hsplit : wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a) -
      wavePropOneSobolev hbi h (max (τ a₀) 0) (le_max_right _ 0) (F a₀) =
      wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a - F a₀) +
      (wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a₀) -
       wavePropOneSobolev hbi h (max (τ a₀) 0) (le_max_right _ 0) (F a₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hb1 : ‖wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a - F a₀)‖ < ε / 2 := by
    calc ‖wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a - F a₀)‖
        ≤ ‖wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0)‖ * ‖F a - F a₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ CE * ‖F a - F a₀‖ :=
          mul_le_mul_of_nonneg_right (norm_wavePropOneSobolev_le hbi h _ _) (norm_nonneg _)
      _ < CE * (ε / (2 * CE)) :=
          mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact ha2) hCE_pos
      _ = ε / 2 := by field_simp [hCE_pos.ne']
  have hb2 : ‖wavePropOneSobolev hbi h (max (τ a) 0) (le_max_right _ 0) (F a₀) -
      wavePropOneSobolev hbi h (max (τ a₀) 0) (le_max_right _ 0) (F a₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hδ₁ ha1
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Duhamel integral operator
$$I[F](t) = \int_0^t E_1(t - s) F(s)\,ds \in H_{\mathcal{L}}^1(G)$$
for a curve $F : \mathbb{R} \to L^2(G)$ (`\eqref{f2}`). -/
noncomputable def duhamelIntegral (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)) (t : ℝ) :
    SpectralSobolevH hbi models 1 :=
  ∫ s in (0 : ℝ)..t, wavePropOneSobolev hbi h (max (t - s) 0) (le_max_right _ 0) (F s)

theorem duhamelIntegral_def (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)) (t : ℝ) :
    duhamelIntegral hbi h F t =
      ∫ s in (0 : ℝ)..t,
        wavePropOneSobolev hbi h (max (t - s) 0) (le_max_right _ 0) (F s) := rfl

@[simp]
lemma duhamelIntegral_zero (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)) :
    duhamelIntegral hbi h F 0 = 0 :=
  intervalIntegral.integral_same

/-- $H_{\mathcal{L}}^1(G)$ norm bound for the Duhamel integral (`\eqref{1}`). -/
theorem norm_duhamelIntegral_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} {F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)}
    (hF : ContinuousOn F (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖duhamelIntegral hbi h F t‖ ≤
      (exists_wavePropOne_memSpectralSobolev hbi h).choose * ∫ s in (0 : ℝ)..t, ‖F s‖ := by
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  calc ‖duhamelIntegral hbi h F t‖
      ≤ ∫ s in (0 : ℝ)..t, CE * ‖F s‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Filter.Eventually.of_forall fun s _ ↦ by
            calc ‖wavePropOneSobolev hbi h (max (t - s) 0) (le_max_right _ 0) (F s)‖
                ≤ ‖wavePropOneSobolev hbi h (max (t - s) 0) (le_max_right _ 0)‖ * ‖F s‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ CE * ‖F s‖ :=
                  mul_le_mul_of_nonneg_right (norm_wavePropOneSobolev_le hbi h _ _) (norm_nonneg _))
          (((hF.norm.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
            ht.1).const_mul CE)
    _ = CE * ∫ s in (0 : ℝ)..t, ‖F s‖ := intervalIntegral.integral_const_mul _ _

/-- Continuity of $t \mapsto \int_0^t E_1(t - s) F(s)\,ds \in H_{\mathcal{L}}^1(G)$ on $[0, T]$
whenever $F \in C^0([0, T], L^2(G))$. -/
theorem continuousOn_duhamelIntegral (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → Lp ℂ 2 (TauCeti.haarProb G)}
    (hF : ContinuousOn F (Set.Icc 0 T)) :
    ContinuousOn (duhamelIntegral hbi h F) (Set.Icc 0 T) := by
  let CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose
  have hCE_pos : 0 < CE := (exists_wavePropOne_memSpectralSobolev hbi h).choose_spec.1
  have h_joint : ContinuousOn (fun p : ℝ × ℝ ↦
      wavePropOneSobolev hbi h (max (p.1 - p.2) 0) (le_max_right _ 0) (F p.2))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    continuousOn_wavePropOneSobolev_comp hbi h
      (continuous_fst.sub continuous_snd).continuousOn
      (hF.comp continuousOn_snd fun _ hp ↦ hp.2)
  have h_int_s : ∀ τ ∈ Set.Icc 0 T,
      IntervalIntegrable
        (fun s ↦ wavePropOneSobolev hbi h (max (τ - s) 0) (le_max_right _ 0) (F s))
        volume 0 T := fun τ _ ↦
    (continuousOn_wavePropOneSobolev_comp hbi h
      (continuousOn_const.sub continuousOn_id) hF).intervalIntegrable_of_Icc hT
  have h_unif : UniformContinuousOn (fun p : ℝ × ℝ ↦
      wavePropOneSobolev hbi h (max (p.1 - p.2) 0) (le_max_right _ 0) (F p.2))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h_joint
  obtain ⟨M_F, hM_pos, hM_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc 0 T, ‖F s‖ ≤ M := by
    by_cases hne : (Set.Icc 0 T).Nonempty
    · obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hF.norm
      refine ⟨‖F s₀‖ + 1, by positivity, fun s hs ↦ ?_⟩
      have hmax : ‖F s‖ ≤ ‖F s₀‖ := hs₀ hs
      linarith
    · exact ⟨1, zero_lt_one, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hε2 : 0 < ε / (2 * (T + 1)) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp h_unif (ε / (2 * (T + 1))) hε2
  refine ⟨min δ₁ (ε / (2 * CE * M_F)), lt_min hδ₁_pos (by positivity), fun t ht hdist ↦ ?_⟩
  rw [lt_min_iff] at hdist
  have h_sub_eq : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      dist b a = dist t t₀ →
      ‖duhamelIntegral hbi h F b - duhamelIntegral hbi h F a‖ < ε := by
    intro a b ha hb hab hba_dist
    have h_uicc_0a : Set.uIcc 0 a ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right ha.2
    have h_uicc_ab : Set.uIcc a b ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc ha.1 hb.2
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      ((h_int_s b hb).mono_set h_uicc_0a)
      ((h_int_s b hb).mono_set h_uicc_ab)
    have hsplit : duhamelIntegral hbi h F b - duhamelIntegral hbi h F a =
        (∫ s in a..b, wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0) (F s)) +
        (∫ s in (0 : ℝ)..a,
          (wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0) (F s) -
           wavePropOneSobolev hbi h (max (a - s) 0) (le_max_right _ 0) (F s))) := by
      dsimp only [duhamelIntegral]
      rw [← h_adj, add_sub_right_comm,
        intervalIntegral.integral_sub
          ((h_int_s b hb).mono_set h_uicc_0a)
          ((h_int_s a ha).mono_set h_uicc_0a),
        add_comm]
    rw [hsplit]
    have h_tail : ‖∫ s in a..b, wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0) (F s)‖ ≤
        (CE * M_F) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le hab] at hs
      have hs_mem : s ∈ Set.Icc 0 T := ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
      calc ‖wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0) (F s)‖
          ≤ ‖wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0)‖ * ‖F s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ CE * M_F := mul_le_mul (norm_wavePropOneSobolev_le hbi h _ _) (hM_le s hs_mem)
            (norm_nonneg _) hCE_pos.le
    have h_bulk : ‖∫ s in (0 : ℝ)..a,
        (wavePropOneSobolev hbi h (max (b - s) 0) (le_max_right _ 0) (F s) -
         wavePropOneSobolev hbi h (max (a - s) 0) (le_max_right _ 0) (F s))‖ ≤
        (ε / (2 * (T + 1))) * |a - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le ha.1] at hs
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ha.2⟩
      rw [← dist_eq_norm]
      refine (hδ₁ (b, s) ⟨hb, hs_mem⟩ (a, s) ⟨ha, hs_mem⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hba_dist]
      exact hdist.1
    have h_tail_lt : (CE * M_F) * |b - a| < ε / 2 := by
      have hba_lt : |b - a| < ε / (2 * CE * M_F) := by
        rw [← Real.dist_eq, hba_dist]
        exact hdist.2
      calc (CE * M_F) * |b - a| < (CE * M_F) * (ε / (2 * CE * M_F)) :=
            mul_lt_mul_of_pos_left hba_lt (by positivity)
        _ = ε / 2 := by field_simp [hCE_pos.ne', hM_pos.ne']
    have h_bulk_lt : (ε / (2 * (T + 1))) * |a - 0| < ε / 2 := by
      rw [sub_zero, abs_of_nonneg ha.1, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [ha.1, ha.2]
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [dist_eq_norm]
  rcases le_total t t₀ with hle | hle
  · rw [norm_sub_rev]
    exact h_sub_eq t t₀ ht ht₀ hle (dist_comm t₀ t)
  · exact h_sub_eq t₀ t ht₀ ht hle rfl

private lemma exists_c1_extension_on_Icc {T : ℝ} (hT : 0 < T) {α α' : ℝ → ℝ}
    (hα'_cont : ContinuousOn α' (Set.Icc 0 T))
    (hα_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt α (α' s) (Set.Icc 0 T) s) :
    ∃ β β' : ℝ → ℝ,
      Continuous β' ∧
      (∀ s : ℝ, HasDerivAt β (β' s) s) ∧
      (∀ s ∈ Set.Icc 0 T, β s = α s ∧ β' s = α' s) := by
  let β : ℝ → ℝ := fun s ↦
    if s ≤ 0 then α 0 + s * α' 0
    else if s ≤ T then α s
    else α T + (s - T) * α' T
  let β' : ℝ → ℝ := fun s ↦ α' (Set.projIcc 0 T hT.le s)
  have hβ'_le0 : ∀ {s : ℝ}, s ≤ 0 → β' s = α' 0 := fun hs ↦ by
    dsimp only [β']
    rw [Set.projIcc_of_le_left hT.le hs]
  have hβ'_mem : ∀ {s : ℝ}, s ∈ Set.Icc 0 T → β' s = α' s := fun hs ↦ by
    dsimp only [β']
    rw [Set.projIcc_of_mem hT.le hs]
  have hβ'_geT : ∀ {s : ℝ}, T ≤ s → β' s = α' T := fun hs ↦ by
    dsimp only [β']
    rw [Set.projIcc_of_right_le hT.le hs]
  refine ⟨β, β', ?_, ?_, ?_⟩
  · exact hα'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT.le s).2
  · intro s
    rcases lt_trichotomy s 0 with hs0 | hst0 | hs0
    · have hev : β =ᶠ[𝓝 s] fun y ↦ α 0 + y * α' 0 := by
        filter_upwards [Iio_mem_nhds hs0] with y (hy : y < 0)
        exact ite_eq_left_iff.mpr fun hny ↦ absurd hy.le hny
      have hd : HasDerivAt (fun y ↦ α 0 + y * α' 0) (α' 0) s := by
        simpa using ((hasDerivAt_id s).mul_const (α' 0)).const_add (α 0)
      rw [hβ'_le0 hs0.le]
      exact hd.congr_of_eventuallyEq hev
    · subst hst0
      rw [hβ'_le0 le_rfl]
      have h_left : HasDerivWithinAt β (α' 0) (Set.Iic 0) 0 := by
        have hd : HasDerivWithinAt (fun y ↦ α 0 + y * α' 0) (α' 0) (Set.Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (α' 0)).const_add (α 0)).hasDerivWithinAt
        exact hd.congr (fun y (hy : y ≤ 0) ↦ ite_eq_left_iff.mpr fun hny ↦ absurd hy hny)
          (ite_eq_left_iff.mpr fun h0 ↦ absurd le_rfl h0)
      have h_right : HasDerivWithinAt β (α' 0) (Set.Ici 0) 0 := by
        have h_icc : HasDerivWithinAt β (α' 0) (Set.Icc 0 T) 0 := by
          refine (hα_deriv 0 ⟨le_rfl, hT.le⟩).congr (fun y hy ↦ ?_) ?_
          · dsimp only [β]
            split_ifs with h1 h2
            · have hy0 : y = 0 := le_antisymm h1 hy.1
              subst hy0; ring
            · rfl
            · exact absurd hy.2 h2
          · dsimp only [β]
            rw [ite_eq_left_iff.mpr fun h0 ↦ absurd le_rfl h0]; ring
        have hnhds : Set.Icc 0 T ∈ 𝓝[Set.Ici 0] 0 := by
          refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hT)) ?_
          rintro y ⟨hy0, hyT⟩
          exact ⟨hy0, le_of_lt hyT⟩
        exact h_icc.mono_of_mem_nhdsWithin hnhds
      have hunion := h_left.union h_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rcases lt_trichotomy s T with hsT | hstT | hsT
      · rw [hβ'_mem ⟨hs0.le, hsT.le⟩]
        have hev : β =ᶠ[𝓝 s] α := by
          filter_upwards [Ioo_mem_nhds hs0 hsT] with y hy
          dsimp only [β]
          rw [ite_eq_right_iff.mpr fun hle ↦ absurd hy.1 (not_lt.mpr hle),
            ite_eq_left_iff.mpr fun hgt ↦ absurd hy.2.le hgt]
        have hd : HasDerivAt α (α' s) s :=
          (hα_deriv s ⟨hs0.le, hsT.le⟩).hasDerivAt (Icc_mem_nhds hs0 hsT)
        exact hd.congr_of_eventuallyEq hev
      · subst s
        rw [hβ'_geT le_rfl]
        have h_left : HasDerivWithinAt β (α' T) (Set.Iic T) T := by
          have h_icc : HasDerivWithinAt β (α' T) (Set.Icc 0 T) T := by
            refine (hα_deriv T ⟨hT.le, le_rfl⟩).congr (fun y hy ↦ ?_) ?_
            · dsimp only [β]
              split_ifs with h1 h2
              · have hy0 : y = 0 := le_antisymm h1 hy.1
                subst hy0; ring
              · rfl
              · exact absurd hy.2 h2
            · dsimp only [β]
              rw [ite_eq_right_iff.mpr fun hle ↦ absurd hT (not_lt.mpr hle),
                ite_eq_left_iff.mpr fun hgt ↦ absurd le_rfl hgt]
          have hnhds : Set.Icc 0 T ∈ 𝓝[Set.Iic T] T := by
            refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iic T) (Ioi_mem_nhds hT)) ?_
            rintro y ⟨hyT, hy0⟩
            exact ⟨le_of_lt hy0, hyT⟩
          exact h_icc.mono_of_mem_nhdsWithin hnhds
        have h_right : HasDerivWithinAt β (α' T) (Set.Ici T) T := by
          have hd : HasDerivWithinAt (fun y ↦ α T + (y - T) * α' T) (α' T) (Set.Ici T) T := by
            simpa using ((((hasDerivAt_id T).sub_const T).mul_const (α' T)).const_add
              (α T)).hasDerivWithinAt
          refine hd.congr (fun y (hy : T ≤ y) ↦ ?_) ?_
          · dsimp only [β]
            rw [ite_eq_right_iff.mpr fun hle ↦ absurd (lt_of_lt_of_le hT hy) (not_lt.mpr hle)]
            split_ifs with h2
            · have hyT : y = T := le_antisymm h2 hy
              subst hyT; ring
            · rfl
          · dsimp only [β]
            rw [ite_eq_right_iff.mpr fun hle ↦ absurd hT (not_lt.mpr hle),
              ite_eq_left_iff.mpr fun hgt ↦ absurd le_rfl hgt]; ring
        have hunion := h_left.union h_right
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · rw [hβ'_geT hsT.le]
        have hev : β =ᶠ[𝓝 s] fun y ↦ α T + (y - T) * α' T := by
          filter_upwards [Ioi_mem_nhds hsT] with y (hy : T < y)
          dsimp only [β]
          rw [ite_eq_right_iff.mpr fun hle ↦ absurd (lt_trans hT hy) (not_lt.mpr hle),
            ite_eq_right_iff.mpr fun hle ↦ absurd hy (not_lt.mpr hle)]
        have hd : HasDerivAt (fun y ↦ α T + (y - T) * α' T) (α' T) s := by
          simpa using ((((hasDerivAt_id s).sub_const T).mul_const (α' T)).const_add (α T))
        exact hd.congr_of_eventuallyEq hev
  · intro s hs
    refine ⟨?_, hβ'_mem hs⟩
    dsimp only [β]
    split_ifs with h1 h2
    · have hs0 : s = 0 := le_antisymm h1 hs.1
      subst hs0; ring
    · rfl
    · exact absurd hs.2 h2

private lemma duhamel_scalar_ibp {β β' : ℝ → ℝ}
    (hβ'_cont : Continuous β') (hβ_deriv : ∀ s : ℝ, HasDerivAt β (β' s) s)
    (lamSq r : ℝ) :
    ∫ u in (0 : ℝ)..r,
      (kernelOne u lamSq * β 0 + ∫ s in (0 : ℝ)..u, kernelOne (u - s) lamSq * β' s) =
    ∫ s in (0 : ℝ)..r, kernelOne (r - s) lamSq * β s := by
  have hβ_cont : Continuous β :=
    continuous_iff_continuousAt.mpr fun s ↦ (hβ_deriv s).continuousAt
  have hk_cont : Continuous fun x : ℝ ↦ kernelOne x lamSq :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kernelOne x lamSq).continuousAt
  have hdk_cont : Continuous fun x : ℝ ↦ derivKernelOne x lamSq :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_derivKernelOne x lamSq).continuousAt
  have h_integrand : ∀ u : ℝ,
      kernelOne u lamSq * β 0 + ∫ s in (0 : ℝ)..u, kernelOne (u - s) lamSq * β' s =
        ∫ s in (0 : ℝ)..u, derivKernelOne (u - s) lamSq * β s := by
    intro u
    have hd_prod : ∀ s : ℝ, HasDerivAt (fun x ↦ kernelOne (u - x) lamSq * β x)
        ((-derivKernelOne (u - s) lamSq) * β s + kernelOne (u - s) lamSq * β' s) s := by
      intro s
      have hsub : HasDerivAt (fun x ↦ u - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub u
      have hk1 : HasDerivAt (fun x ↦ kernelOne (u - x) lamSq)
          (-derivKernelOne (u - s) lamSq) s := by
        simpa [Function.comp_def, mul_neg_one] using
          (hasDerivAt_kernelOne (u - s) lamSq).comp s hsub
      exact hk1.mul (hβ_deriv s)
    have h_int1 : IntervalIntegrable
        (fun s ↦ (-derivKernelOne (u - s) lamSq) * β s) volume 0 u :=
      (((hdk_cont.comp (continuous_const.sub continuous_id)).neg).mul hβ_cont).intervalIntegrable
        0 u
    have h_int2 : IntervalIntegrable (fun s ↦ kernelOne (u - s) lamSq * β' s) volume 0 u :=
      ((hk_cont.comp (continuous_const.sub continuous_id)).mul hβ'_cont).intervalIntegrable 0 u
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hd_prod s) (h_int1.add h_int2)
    rw [intervalIntegral.integral_add h_int1 h_int2] at h_ftc
    have hk0 : kernelOne (u - u) lamSq = 0 := by simp [kernelOne_def]
    rw [sub_zero, hk0, zero_mul, zero_sub] at h_ftc
    have h_neg : (∫ s in (0 : ℝ)..u, (-derivKernelOne (u - s) lamSq) * β s) =
        -(∫ s in (0 : ℝ)..u, derivKernelOne (u - s) lamSq * β s) := by
      simp_rw [neg_mul]
      exact intervalIntegral.integral_neg
    rw [h_neg] at h_ftc
    linarith
  simp_rw [h_integrand]
  have hd_phi : ∀ u : ℝ, HasDerivAt
      (fun x ↦ ∫ s in (0 : ℝ)..x, kernelOne (x - s) lamSq * β s)
      (∫ s in (0 : ℝ)..u, derivKernelOne (u - s) lamSq * β s) u :=
    fun u ↦ duhamel_hasDerivAt hβ_cont u lamSq
  have hd_phi_cont : Continuous fun u : ℝ ↦
      ∫ s in (0 : ℝ)..u, derivKernelOne (u - s) lamSq * β s := by
    by_cases h1 : lamSq = 1
    · subst h1
      have h_eq : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, derivKernelOne (u - s) 1 * β s) =
          fun u : ℝ ↦ ((1 - u) * Real.exp (-u)) * (∫ s in (0 : ℝ)..u, Real.exp s * β s) +
            Real.exp (-u) * (∫ s in (0 : ℝ)..u, s * Real.exp s * β s) := by
        ext u
        have hi1 : Continuous fun s : ℝ ↦ (1 - u) * Real.exp (-u) * (Real.exp s * β s) := by
          fun_prop
        have hi2 : Continuous fun s : ℝ ↦ Real.exp (-u) * (s * Real.exp s * β s) := by fun_prop
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi1.intervalIntegrable 0 u)
            (hi2.intervalIntegrable 0 u)]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [derivKernelOne_one, show -(u - s) = -u + s by ring, Real.exp_add]
        ring
      rw [h_eq]
      have hi1 : Continuous fun s : ℝ ↦ Real.exp s * β s := by fun_prop
      have hi2 : Continuous fun s : ℝ ↦ s * Real.exp s * β s := by fun_prop
      exact ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * Real.exp (-u)).mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hi1.intervalIntegrable a b) 0)).add
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u)).mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hi2.intervalIntegrable a b) 0))
    · have h_eq : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, derivKernelOne (u - s) lamSq * β s) =
          fun u : ℝ ↦ (Real.exp (-u) * (∫ s in (0 : ℝ)..u, Real.exp s * β s) -
            lamSq * Real.exp (-lamSq * u) *
              (∫ s in (0 : ℝ)..u, Real.exp (lamSq * s) * β s)) / (1 - lamSq) := by
        ext u
        have hi1 : Continuous fun s : ℝ ↦ Real.exp (-u) * (Real.exp s * β s) := by fun_prop
        have hi2 : Continuous fun s : ℝ ↦
            lamSq * Real.exp (-lamSq * u) * (Real.exp (lamSq * s) * β s) := by fun_prop
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hi1.intervalIntegrable 0 u)
            (hi2.intervalIntegrable 0 u), ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [derivKernelOne_of_ne_one _ h1, show -(u - s) = -u + s by ring,
          show -lamSq * (u - s) = -lamSq * u + lamSq * s by ring, Real.exp_add, Real.exp_add]
        ring
      rw [h_eq]
      have hi1 : Continuous fun s : ℝ ↦ Real.exp s * β s := by fun_prop
      have hi2 : Continuous fun s : ℝ ↦ Real.exp (lamSq * s) * β s := by fun_prop
      exact (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u)).mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hi1.intervalIntegrable a b) 0)).sub
        ((by fun_prop : Continuous fun u : ℝ ↦ lamSq * Real.exp (-lamSq * u)).mul
          (intervalIntegral.continuous_primitive
            (fun a b ↦ hi2.intervalIntegrable a b) 0))).div_const (1 - lamSq)
  have h_ftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hd_phi u) (hd_phi_cont.intervalIntegrable 0 r)
  simpa using h_ftc2

/-- Integration-by-parts derivative identity (`\eqref{f}`) in $H_{\mathcal{L}}^1(G)$: for
$F, F' \in C^0([0, T], L^2(G))$ with $\partial_t F(t) = F'(t)$ on $[0, T]$, the Duhamel integral
$I[F](t) = \int_0^t E_1(t - s) F(s)\,ds$ is continuously differentiable in $H_{\mathcal{L}}^1(G)$
with
$$\partial_t I[F](t) = E_1(t) F(0) + I[F'](t).$$ -/
theorem hasDerivWithinAt_duhamelIntegral {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    {T : ℝ} (hT : 0 ≤ T)
    {F F' : ℝ → Lp ℂ 2 (TauCeti.haarProb G)}
    (hF_cont : ContinuousOn F (Set.Icc 0 T))
    (hF'_cont : ContinuousOn F' (Set.Icc 0 T))
    (hF_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F (F' t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (duhamelIntegral hbi h F)
      (wavePropOneSobolev hbi h (max t 0) (le_max_right t 0) (F 0) +
        duhamelIntegral hbi h F' t)
      (Set.Icc 0 T) t := by
  let J : ℝ → SpectralSobolevH hbi models 1 := fun r ↦
    wavePropOneSobolev hbi h (max r 0) (le_max_right r 0) (F 0) + duhamelIntegral hbi h F' r
  have hJ_cont : ContinuousOn J (Set.Icc 0 T) :=
    (continuous_wavePropOneSobolev_apply hbi h (F 0)).continuousOn.add
      (continuousOn_duhamelIntegral hbi h hT hF'_cont)
  let w := EvolutionC1Space.mkOfContinuous hT 0 J hJ_cont
  have h_eq_on : Set.EqOn w.val (duhamelIntegral hbi h F) (Set.Icc 0 T) := by
    intro r hr
    rw [EvolutionC1Space.mkOfContinuous_val_of_mem hT 0 J hJ_cont hr, zero_add]
    apply SpectralSobolevH.ext
    apply TauCeti.eq_of_fourierOp_eq_l2 h
    intro i
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = ∑ k : Fin (models i).dim,
        ((models i).basis.repr v).ofLp k • (models i).basis k :=
      ((models i).basis.sum_repr v).symm
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    refine (models i).basis.repr.injective (PiLp.ext fun j ↦ ?_)
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    let fourierEntry : Lp ℂ 2 (TauCeti.haarProb G) →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun g ↦ ⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ
          map_add' := fun f g ↦ by
            rw [(models i).fourierOp_congr_ae (Lp.coeFn_add f g),
              (models i).fourierOp_add ((Lp.memLp f).integrable one_le_two)
                ((Lp.memLp g).integrable one_le_two),
              add_apply, inner_add_right]
          map_smul' := fun c g ↦ by
            rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ c g,
              Complex.coe_algebraMap,
              (models i).fourierOp_congr_ae (Lp.coeFn_smul (c : ℂ) g),
              (models i).fourierOp_smul (c : ℂ) (g : G → ℂ),
              smul_apply, inner_smul_right, Complex.real_smul] }
        (Real.sqrt (models i).dim)
        (fun g ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          have h_op_hs :
              ‖(models i).fourierOp g‖ ≤ ((models i).fourierOp g).hilbertSchmidtNorm := by
            refine ((models i).fourierOp g).norm_le_hilbertSchmidtNorm
              (models i).basis.toHilbertBasis ?_
            rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
            exact ENNReal.ofReal_ne_top
          have h_inner_hs :
              ‖⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ‖ ≤
                ((models i).fourierOp g).hilbertSchmidtNorm := by
            calc ‖⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ‖
                ≤ ‖(models i).basis j‖ * ‖(models i).fourierOp g ((models i).basis k)‖ :=
                  norm_inner_le_norm _ _
              _ = ‖(models i).fourierOp g ((models i).basis k)‖ := by
                  rw [(models i).basis.norm_eq_one j, one_mul]
              _ ≤ ‖(models i).fourierOp g‖ * ‖(models i).basis k‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖(models i).fourierOp g‖ := by
                  rw [(models i).basis.norm_eq_one k, mul_one]
              _ ≤ ((models i).fourierOp g).hilbertSchmidtNorm := h_op_hs
          have h_l1_l2 : ∫ x, ‖(g : G → ℂ) x‖ ∂TauCeti.haarProb G ≤ ‖g‖ := by
            have hlp1 : eLpNorm g 1 (TauCeti.haarProb G) ≤ eLpNorm g 2 (TauCeti.haarProb G) :=
              eLpNorm_le_eLpNorm_of_exponent_le one_le_two
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)] at hlp1
            rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
            exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne hlp1
          calc ‖⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ‖
              ≤ ((models i).fourierOp g).hilbertSchmidtNorm := h_inner_hs
            _ ≤ Real.sqrt (models i).dim * ∫ x, ‖(g : G → ℂ) x‖ ∂TauCeti.haarProb G :=
                hilbertSchmidtNorm_fourierOp_le (models i) ((Lp.memLp g).integrable one_le_two)
            _ ≤ Real.sqrt (models i).dim * ‖g‖ :=
                mul_le_mul_of_nonneg_left h_l1_l2 (Real.sqrt_nonneg _))
    have hJ_int : IntervalIntegrable J volume 0 r :=
      (hJ_cont.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hF_int : ∀ τ ∈ Set.Icc 0 T,
        IntervalIntegrable
          (fun s ↦ wavePropOneSobolev hbi h (max (τ - s) 0) (le_max_right _ 0) (F s))
          volume 0 r := fun τ _ ↦
      (continuousOn_wavePropOneSobolev_comp hbi h
        (continuousOn_const.sub continuousOn_id)
        (hF_cont.mono (Set.Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
    have hF'_int : ∀ τ ∈ Set.Icc 0 T,
        IntervalIntegrable
          (fun s ↦ wavePropOneSobolev hbi h (max (τ - s) 0) (le_max_right _ 0) (F' s))
          volume 0 r := fun τ _ ↦
      (continuousOn_wavePropOneSobolev_comp hbi h
        (continuousOn_const.sub continuousOn_id)
        (hF'_cont.mono (Set.Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
    apply Complex.ext
    · -- Real part of the $(j, k)$ Fourier matrix coefficient
      let L_op : Lp ℂ 2 (TauCeti.haarProb G) →L[ℝ] ℝ := Complex.reCLM.comp fourierEntry
      let Λ : SpectralSobolevH hbi models 1 →L[ℝ] ℝ :=
        L_op.comp (SpectralSobolevH.valCLM.restrictScalars ℝ)
      have hL_wave : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (g : Lp ℂ 2 (TauCeti.haarProb G)),
          Λ (wavePropOneSobolev hbi h τ hτ g) =
            kernelOne τ (laplaceEigenvalue (I := I) (models i)) * L_op g := by
        intro τ hτ g
        change (⟪(models i).basis j,
          (models i).fourierOp (wavePropOne hbi h τ hτ g) ((models i).basis k)⟫_ℂ).re =
          kernelOne τ (laplaceEigenvalue (I := I) (models i)) *
            (⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ).re
        rw [fourierOp_wavePropOne, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
      have h_lhs_val : Λ (∫ u in (0 : ℝ)..r, J u) =
          ∫ u in (0 : ℝ)..r,
            (kernelOne u (laplaceEigenvalue (I := I) (models i)) * L_op (F 0) +
             ∫ s in (0 : ℝ)..u,
               kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F' s)) := by
        rw [← Λ.intervalIntegral_comp_comm hJ_int]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hu
        have hu_T : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans hr.2⟩
        have h_uicc_0u : Set.uIcc 0 u ⊆ Set.uIcc 0 r := by
          rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hr.1]
          exact Set.Icc_subset_Icc_right hu.2
        dsimp only [J, duhamelIntegral]
        rw [map_add, hL_wave (max u 0) (le_max_right u 0) (F 0), max_eq_left hu.1,
          ← Λ.intervalIntegral_comp_comm ((hF'_int u hu_T).mono_set h_uicc_0u)]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hu.1] at hs
        rw [hL_wave (max (u - s) 0) (le_max_right _ 0) (F' s), max_eq_left (sub_nonneg.mpr hs.2)]
      have h_rhs_val : Λ (duhamelIntegral hbi h F r) =
          ∫ s in (0 : ℝ)..r,
            kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F s) := by
        dsimp only [duhamelIntegral]
        rw [← Λ.intervalIntegral_comp_comm (hF_int r hr)]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hs
        rw [hL_wave (max (r - s) 0) (le_max_right _ 0) (F s), max_eq_left (sub_nonneg.mpr hs.2)]
      change Λ (∫ u in (0 : ℝ)..r, J u) = Λ (duhamelIntegral hbi h F r)
      rw [h_lhs_val, h_rhs_val]
      rcases eq_or_lt_of_le hT with rfl | hT_pos
      · have hr0 : r = 0 := le_antisymm hr.2 hr.1
        subst hr0
        simp
      · obtain ⟨β, β', hβ'_cont, hβ_deriv, hβ_eq⟩ := exists_c1_extension_on_Icc hT_pos
          (L_op.continuous.comp_continuousOn hF'_cont)
          (fun s hs ↦ L_op.hasFDerivAt.comp_hasDerivWithinAt s (hF_deriv s hs))
        simp only [Function.comp_apply] at hβ_eq
        have h_lhs_congr :
            ∫ u in (0 : ℝ)..r,
              (kernelOne u (laplaceEigenvalue (I := I) (models i)) * L_op (F 0) +
               ∫ s in (0 : ℝ)..u,
                 kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F' s)) =
            ∫ u in (0 : ℝ)..r,
              (kernelOne u (laplaceEigenvalue (I := I) (models i)) * β 0 +
               ∫ s in (0 : ℝ)..u,
                 kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * β' s) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hu
          rw [(hβ_eq 0 ⟨le_rfl, hT_pos.le⟩).1]
          congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hu.1] at hs
          rw [(hβ_eq s ⟨hs.1, hs.2.trans (hu.2.trans hr.2)⟩).2]
        have h_rhs_congr :
            ∫ s in (0 : ℝ)..r,
              kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * β s =
            ∫ s in (0 : ℝ)..r,
              kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hs
          rw [(hβ_eq s ⟨hs.1, hs.2.trans hr.2⟩).1]
        rw [h_lhs_congr,
          duhamel_scalar_ibp hβ'_cont hβ_deriv (laplaceEigenvalue (I := I) (models i)) r,
          h_rhs_congr]
    · -- Imaginary part of the $(j, k)$ Fourier matrix coefficient
      let L_op : Lp ℂ 2 (TauCeti.haarProb G) →L[ℝ] ℝ := Complex.imCLM.comp fourierEntry
      let Λ : SpectralSobolevH hbi models 1 →L[ℝ] ℝ :=
        L_op.comp (SpectralSobolevH.valCLM.restrictScalars ℝ)
      have hL_wave : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (g : Lp ℂ 2 (TauCeti.haarProb G)),
          Λ (wavePropOneSobolev hbi h τ hτ g) =
            kernelOne τ (laplaceEigenvalue (I := I) (models i)) * L_op g := by
        intro τ hτ g
        change (⟪(models i).basis j,
          (models i).fourierOp (wavePropOne hbi h τ hτ g) ((models i).basis k)⟫_ℂ).im =
          kernelOne τ (laplaceEigenvalue (I := I) (models i)) *
            (⟪(models i).basis j, (models i).fourierOp g ((models i).basis k)⟫_ℂ).im
        rw [fourierOp_wavePropOne, smul_apply, inner_smul_right, Complex.im_ofReal_mul]
      have h_lhs_val : Λ (∫ u in (0 : ℝ)..r, J u) =
          ∫ u in (0 : ℝ)..r,
            (kernelOne u (laplaceEigenvalue (I := I) (models i)) * L_op (F 0) +
             ∫ s in (0 : ℝ)..u,
               kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F' s)) := by
        rw [← Λ.intervalIntegral_comp_comm hJ_int]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hu
        have hu_T : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans hr.2⟩
        have h_uicc_0u : Set.uIcc 0 u ⊆ Set.uIcc 0 r := by
          rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hr.1]
          exact Set.Icc_subset_Icc_right hu.2
        dsimp only [J, duhamelIntegral]
        rw [map_add, hL_wave (max u 0) (le_max_right u 0) (F 0), max_eq_left hu.1,
          ← Λ.intervalIntegral_comp_comm ((hF'_int u hu_T).mono_set h_uicc_0u)]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hu.1] at hs
        rw [hL_wave (max (u - s) 0) (le_max_right _ 0) (F' s), max_eq_left (sub_nonneg.mpr hs.2)]
      have h_rhs_val : Λ (duhamelIntegral hbi h F r) =
          ∫ s in (0 : ℝ)..r,
            kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F s) := by
        dsimp only [duhamelIntegral]
        rw [← Λ.intervalIntegral_comp_comm (hF_int r hr)]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hs
        rw [hL_wave (max (r - s) 0) (le_max_right _ 0) (F s), max_eq_left (sub_nonneg.mpr hs.2)]
      change Λ (∫ u in (0 : ℝ)..r, J u) = Λ (duhamelIntegral hbi h F r)
      rw [h_lhs_val, h_rhs_val]
      rcases eq_or_lt_of_le hT with rfl | hT_pos
      · have hr0 : r = 0 := le_antisymm hr.2 hr.1
        subst hr0
        simp
      · obtain ⟨β, β', hβ'_cont, hβ_deriv, hβ_eq⟩ := exists_c1_extension_on_Icc hT_pos
          (L_op.continuous.comp_continuousOn hF'_cont)
          (fun s hs ↦ L_op.hasFDerivAt.comp_hasDerivWithinAt s (hF_deriv s hs))
        simp only [Function.comp_apply] at hβ_eq
        have h_lhs_congr :
            ∫ u in (0 : ℝ)..r,
              (kernelOne u (laplaceEigenvalue (I := I) (models i)) * L_op (F 0) +
               ∫ s in (0 : ℝ)..u,
                 kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F' s)) =
            ∫ u in (0 : ℝ)..r,
              (kernelOne u (laplaceEigenvalue (I := I) (models i)) * β 0 +
               ∫ s in (0 : ℝ)..u,
                 kernelOne (u - s) (laplaceEigenvalue (I := I) (models i)) * β' s) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hu
          rw [(hβ_eq 0 ⟨le_rfl, hT_pos.le⟩).1]
          congr 1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hu.1] at hs
          rw [(hβ_eq s ⟨hs.1, hs.2.trans (hu.2.trans hr.2)⟩).2]
        have h_rhs_congr :
            ∫ s in (0 : ℝ)..r,
              kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * β s =
            ∫ s in (0 : ℝ)..r,
              kernelOne (r - s) (laplaceEigenvalue (I := I) (models i)) * L_op (F s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hs
          rw [(hβ_eq s ⟨hs.1, hs.2.trans hr.2⟩).1]
        rw [h_lhs_congr,
          duhamel_scalar_ibp hβ'_cont hβ_deriv (laplaceEigenvalue (I := I) (models i)) r,
          h_rhs_congr]
  have hw_deriv := w.hasDerivWithinAt_val t ht
  rw [EvolutionC1Space.mkOfContinuous_deriv_of_mem hT 0 J hJ_cont ht] at hw_deriv
  exact hw_deriv.congr (fun r hr ↦ (h_eq_on hr).symm) (h_eq_on ht).symm

end DuhamelCalculus

end Papers.arxiv_2207_06645
