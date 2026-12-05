module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LpEstimate
public import Papers.arxiv_2203_04807.Bootstrap
public import Papers.arxiv_2203_04807.Blowup

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Non-Oscillation and Sign Blow-Up Near `(T^*, x^*)` (Section 4.2 & Remark 1.3)

This module formalizes Section 4.2 and Remark 1.3 of Yuusuke Sugiyama,
*"Formation of singularities for a family of 1D quasilinear wave equations"* (`arXiv:2203.04807`):

* `weighted_riemannS_riccati_ineq_from`: Riccati differential inequality
  $\frac{d}{dt} s(t, x_+(t)) \ge C^*_3 s^2 - C^*_4 T_b^{2(1-\lambda)} \varepsilon^{2\lambda}$
  along any forward $+$-characteristic $x_+$ on $[s_0, t_1] \subseteq [0, T_b]$.
* `riemannS_lower_bound_on_Icc`: uniform lower bound on $S(t, x)$ on $[0, T'] \times \mathbb{R}$
  from $\frac{d}{dt} s(t, x_+(t)) \ge -\eta^2$ and compactly supported initial data.
* `lim_gradient_blowup_no_oscillation`: formalization of **Remark 1.3**, eq. (1.10), proving
  that $\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}$ does not
  oscillate near $T^*$:
  $$\lim_{t \to T^{*-}} \left(\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}\right) = \infty.$$
* `sign_blowup_dt_dx_near_blowup`: formalization of **Remark 1.3**, eq. (1.11), establishing
  $u_t \to +\infty$ and $u_x \to -\infty$ near blow-up.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. Riccati inequality along general `+`-characteristics and lower bound on `S` -/

section NonOscillationAndSignBlowup

/-- Differential inequality for `s(t) = c(u(t, x_+(t)))^((λ - 1)/2) S(t, x_+(t))` along any
forward `+`-characteristic `x_+` on `[s₀, t₁] ⊆ [0, T_b]` (Section 4.2, eq. (4.7)). -/
lemma weighted_riemannS_riccati_ineq_from {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b I_φ ε s₀ t₁ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hI : 0 ≤ I_φ)
    (hε : 0 < ε)
    (_hs₀₁ : s₀ ≤ t₁)
    (hsol : IsClassicalWaveSol c lam (Icc s₀ t₁) u)
    (hbdd : ∀ t ∈ Icc s₀ t₁, ∀ x : ℝ,
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
      (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁)
    {xPlus : ℝ → ℝ}
    (hxPlus : IsPlusChar c u s₀ t₁ xPlus) :
    let s : ℝ → ℝ := fun t ↦ (c (u t (xPlus t))) ^ ((lam - 1) / 2) * riemannS c u t (xPlus t)
    let s' : ℝ → ℝ := fun t ↦
      deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannS c u t (xPlus t)) ^ 2 - (2 - lam) * (riemannR c u t (xPlus t)) ^ 2)
    ContinuousOn s (Icc s₀ t₁) ∧
    (∀ t ∈ Ioo s₀ t₁, HasDerivAt s (s' t) t) ∧
    (∀ t ∈ Ioo s₀ t₁,
      bootstrapC3 c₀ c₁ lam * (s t) ^ 2 -
        bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) ≤ s' t) := by
  intro s s'
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  refine ⟨?_, ?_, ?_⟩
  · have hcu := (hsol.continuousOn_c_comp).comp
      (continuousOn_id.prodMk hxPlus.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
    have hS := (continuousOn_riemannS_of_sol hsol).comp
      (continuousOn_id.prodMk hxPlus.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
    exact (hcu.rpow_const fun t ht ↦ Or.inl (by
      dsimp only [Function.comp_apply, uncurry_apply_pair, id_eq]
      linarith [(hbdd t ht (xPlus t)).2.1])).mul hS
  · intro t ht
    exact hasDerivAt_weighted_riemannS_plusChar hsol (Ioo_subset_Icc_self ht)
      (hxPlus.hasDerivAt ht) (by linarith [(hbdd t (Ioo_subset_Icc_self ht) (xPlus t)).2.1])
  · intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    have hb := hbdd t ht_cc (xPlus t)
    have hcp : 0 < c (u t (xPlus t)) := by linarith [hb.2.1]
    have hc'p : 0 < deriv c (u t (xPlus t)) := by linarith [hb.2.2.2.1]
    have hpow_split1 : (c (u t (xPlus t))) ^ ((lam - 3) / 2) =
        (c (u t (xPlus t))) ^ (-(lam + 1) / 2) *
          ((c (u t (xPlus t))) ^ ((lam - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((c (u t (xPlus t))) ^ ((lam - 1) / 2)) 2,
        ← Real.rpow_mul hcp.le, ← Real.rpow_add hcp]
      congr 1; push_cast; ring
    have hpow_ge : (2 * c₀) ^ (-(lam + 1) / 2) ≤ (c (u t (xPlus t))) ^ (-(lam + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hcp hb.2.2.1 (by linarith)
    have h2c0_eq : (2 * c₀) ^ (-(lam + 1) / 2) =
        2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2) :=
      Real.mul_rpow (by norm_num) hc₀.le
    have h2_div : (2 : ℝ) ^ (-(lam + 1) / 2) / 8 = 1 / 2 ^ ((lam + 7) / 2) := by
      rw [div_eq_mul_inv, one_div, ← Real.rpow_neg (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hcoeff1 :
        bootstrapC3 c₀ c₁ lam ≤
          lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4 := by
      calc bootstrapC3 c₀ c₁ lam
          = lam * c₁ * c₀ ^ (-(lam + 1) / 2) * (1 / 2 ^ ((lam + 7) / 2)) := by
            rw [bootstrapC3_def]; ring
        _ = lam * (c₁ / 2) * (2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2)) / 4 := by
            rw [← h2_div]; ring
        _ = lam * (c₁ / 2) * (2 * c₀) ^ (-(lam + 1) / 2) / 4 := by rw [h2c0_eq]
        _ ≤ lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4 := by
            have hc'_lo : c₁ / 2 ≤ deriv c (u t (xPlus t)) := by linarith [hb.2.2.2.1]
            gcongr
    have hterm1 :
        bootstrapC3 c₀ c₁ lam * (s t) ^ 2 ≤
          deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
            (lam * (riemannS c u t (xPlus t)) ^ 2) := by
      have heq :
          deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
              (lam * (riemannS c u t (xPlus t)) ^ 2) =
            (lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4) *
              (s t) ^ 2 := by
        dsimp [s]; rw [hpow_split1]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
    have hpow_le : (c (u t (xPlus t))) ^ ((lam - 3) / 2) ≤ (c₀ / 2) ^ ((lam - 3) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hb.2.1]) (by linarith)
    have hc02 : (c₀ / 2) ^ ((lam - 3) / 2) = c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
      congr 1
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2pow_le : (2 : ℝ) ^ ((3 - lam) / 2) ≤ 4 := by
      calc (2 : ℝ) ^ ((3 - lam) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hR2_le :
        (riemannR c u t (xPlus t)) ^ 2 ≤
          (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
      calc (riemannR c u t (xPlus t)) ^ 2
          = |riemannR c u t (xPlus t)| ^ 2 := (sq_abs _).symm
        _ ≤ (bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) ^ 2 := by
            gcongr; exact hb.1
        _ = (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 *
              (T_b ^ (1 - lam)) ^ 2 * (ε ^ lam) ^ 2 := by ring
        _ = (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 *
              T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
            rw [← Real.rpow_natCast (T_b ^ (1 - lam)) 2, ← Real.rpow_mul hTb.le,
              ← Real.rpow_natCast (ε ^ lam) 2, ← Real.rpow_mul hε.le]
            push_cast
            have h1 : (1 - lam) * 2 = 2 * (1 - lam) := by ring
            have h2 : lam * 2 = 2 * lam := by ring
            rw [h1, h2]
    have h2lam : 0 < 2 - lam := by linarith
    have hcoeff2 :
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam) ≤
          8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by
      calc deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam)
          = ((2 - lam) / 4) * deriv c (u t (xPlus t)) *
              (c (u t (xPlus t))) ^ ((lam - 3) / 2) := by ring
        _ ≤ ((2 - lam) / 4) * (2 * c₁) * (c₀ / 2) ^ ((lam - 3) / 2) := by
            gcongr; exact hb.2.2.2.2
        _ = ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2)) := by
            rw [hc02]; ring
        _ ≤ ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 4) := by gcongr
        _ = 2 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by ring
        _ ≤ 8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by gcongr; norm_num
    have hterm2 :
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
            ((2 - lam) * (riemannR c u t (xPlus t)) ^ 2) ≤
          bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
      calc deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
              ((2 - lam) * (riemannR c u t (xPlus t)) ^ 2)
          = (deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam)) *
              (riemannR c u t (xPlus t)) ^ 2 := by ring
        _ ≤ (8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2)) *
              ((bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam)) :=
            mul_le_mul hcoeff2 hR2_le (sq_nonneg _) (by positivity)
        _ = bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
            rw [bootstrapC4_def]; ring
    have hs'_eq : s' t =
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
          (lam * (riemannS c u t (xPlus t)) ^ 2) -
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
          ((2 - lam) * (riemannR c u t (xPlus t)) ^ 2) := by
      dsimp [s']; ring
    linarith

private lemma exists_spatial_lipschitz_c_comp {c : ℝ → ℝ} {lam T' : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u r z = 0) :
    ∃ K_c : ℝ, ∀ r ∈ Icc 0 T', ∀ y₁ y₂ : ℝ, ‖c (u r y₁) - c (u r y₂)‖ ≤ K_c * ‖y₁ - y₂‖ := by
  obtain ⟨M₀, _, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hM : ∀ r ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u r z = 0 := fun r hr z hz ↦
    hM₀ r hr z (by linarith)
  have hdx_cont : ContinuousOn (uncurry fun r y ↦ deriv c (u r y) * dx u r y)
      (Icc 0 T' ×ˢ Icc (-M) M) :=
    ((continuousOn_deriv_c_comp hsol).mul
      (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u)).mono
      (prod_mono_right (subset_univ _))
  obtain ⟨B_c, hBc⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hdx_cont).isBounded.subset_closedBall 0
  refine ⟨max B_c 0, spatial_lipschitz_of_deriv_bound hsol.contDiffAt_u hsol.contDiffAt_c
    fun r hr y ↦ ?_⟩
  by_cases hy : y ∈ Icc (-M) M
  · have hmem := hBc
      (mem_image_of_mem (uncurry fun s z ↦ deriv c (u s z) * dx u s z)
        (⟨hr, hy⟩ : (r, y) ∈ Icc 0 T' ×ˢ Icc (-M) M))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    dsimp only [uncurry] at hmem
    exact hmem.trans (le_max_left _ _)
  · have hgt : M < |y| := by
      by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
    rw [dx_eq_zero_of_abs_gt hM hr hgt, mul_zero, abs_zero]
    exact le_max_right _ _

/-- Uniform lower bound on `S(t, x)` on `[0, T'] × ℝ` (Section 4.2): because
`d/dt s(t, x_+(t)) ≥ -C^*_4 T_b^{2(1 - λ)} ε^{2λ}` along every `+`-characteristic and `S(0, ·)`
is continuous with compact support, `S` is uniformly bounded below on `[0, T') × ℝ`. -/
lemma riemannS_lower_bound_on_Icc {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b T' I_φ ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hT' : 0 < T') (hT'_le : T' ≤ T_b)
    (hI : 0 ≤ I_φ) (hε : 0 < ε)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0)
    (hbdd : ∀ t ∈ Icc 0 T', ∀ x : ℝ,
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
      (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁) :
    ∃ B_low : ℝ, 0 < B_low ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, -B_low ≤ riemannS c u t x := by
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hM : ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0 := fun t ht x hx ↦
    hM₀ t ht x (by linarith)
  obtain ⟨K_c, hlip⟩ := exists_spatial_lipschitz_c_comp hsol ⟨M₀, hM₀pos, hM₀⟩
  let s₀_fn : ℝ → ℝ := fun y ↦ (c (u 0 y)) ^ ((lam - 1) / 2) * riemannS c u 0 y
  have hs₀_cont : Continuous s₀_fn := by
    have hc0_cont : Continuous (fun y ↦ c (u 0 y)) :=
      continuousOn_univ.mp ((hsol.continuousOn_c_comp).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun z _ ↦ ⟨left_mem_Icc.mpr hT'.le, mem_univ _⟩)
    have hS0_cont : Continuous (fun y ↦ riemannS c u 0 y) :=
      continuousOn_univ.mp ((continuousOn_riemannS_of_sol hsol).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun z _ ↦ ⟨left_mem_Icc.mpr hT'.le, mem_univ _⟩)
    exact (hc0_cont.rpow_const fun y ↦
      Or.inl (by linarith [(hbdd 0 (left_mem_Icc.mpr hT'.le) y).2.1])).mul hS0_cont
  obtain ⟨B_init, hBinit⟩ :=
    (isCompact_Icc.image_of_continuousOn
      hs₀_cont.continuousOn (s := Icc (-M) M)).isBounded.subset_closedBall 0
  let M_init : ℝ := max B_init 0
  have hs₀_ge : ∀ y : ℝ, -M_init ≤ s₀_fn y := by
    intro y
    by_cases hy : y ∈ Icc (-M) M
    · have hmem := hBinit (mem_image_of_mem s₀_fn hy)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have habs : |s₀_fn y| ≤ M_init := hmem.trans (le_max_left _ _)
      exact (abs_le.mp habs).1
    · have hgt : M < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      obtain ⟨_, hS0⟩ := riemann_vanish_of_abs_ge hsol hM hT' (left_mem_Icc.mpr hT'.le) hgt.le
      change -M_init ≤ (c (u 0 y)) ^ ((lam - 1) / 2) * riemannS c u 0 y
      rw [hS0, mul_zero]
      linarith [le_max_right B_init 0]
  let ηSq : ℝ := bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam)
  have hC4_nn : 0 ≤ bootstrapC4 c₀ c₁ lam I_φ :=
    (bootstrapC4_pos hc₀ hc₁ hlam1 hI).le
  have hηSq_nn : 0 ≤ ηSq := by dsimp [ηSq]; positivity
  let S_weight_low : ℝ := M_init + ηSq * T_b
  have hSw_nn : 0 ≤ S_weight_low := by
    have : 0 ≤ M_init := le_max_right _ _
    dsimp [S_weight_low]; positivity
  let B_low : ℝ := (2 * c₀) ^ ((1 - lam) / 2) * S_weight_low + 1
  have hBlow_eq : B_low = (2 * c₀) ^ ((1 - lam) / 2) * S_weight_low + 1 := rfl
  refine ⟨B_low, by rw [hBlow_eq]; positivity, fun t ht x ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hb0 := hbdd 0 (left_mem_Icc.mpr hT'.le) x
    have hpow_ge : (2 * c₀) ^ ((lam - 1) / 2) ≤ (c (u 0 x)) ^ ((lam - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hb0.2.1]) hb0.2.2.1 (by linarith)
    have h1 : -S_weight_low ≤ (c (u 0 x)) ^ ((lam - 1) / 2) * riemannS c u 0 x := by
      have : -S_weight_low ≤ -M_init := by dsimp [S_weight_low]; nlinarith
      exact this.trans (hs₀_ge x)
    by_cases hS_nn : 0 ≤ riemannS c u 0 x
    · rw [hBlow_eq]
      linarith [show 0 ≤ (2 * c₀) ^ ((1 - lam) / 2) * S_weight_low by positivity]
    · push Not at hS_nn
      have h2 : (c (u 0 x)) ^ ((lam - 1) / 2) * riemannS c u 0 x ≤
          (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u 0 x :=
        mul_le_mul_of_nonpos_right hpow_ge hS_nn.le
      have h3 : -S_weight_low ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u 0 x := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * c₀) ((1 - lam) / 2))
      have hcancel : (2 * c₀) ^ ((1 - lam) / 2) * ((2 * c₀) ^ ((lam - 1) / 2) * riemannS c u 0 x) =
          riemannS c u 0 x := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      rw [hcancel] at h4
      rw [hBlow_eq]
      linarith
  · have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
    obtain ⟨xPlus, hxPlus, hxPlus_t⟩ := exists_isPlusChar_through
      (right_mem_Icc.mpr ht.1)
      (hsol.continuousOn_c_comp.mono (prod_mono_left hsub_t))
      (fun r hr ↦ hlip r (hsub_t hr)) x
    obtain ⟨hs_cont, hs_deriv, hs_ineq⟩ := weighted_riemannS_riccati_ineq_from
      hlam0 hlam1 hc₀ hc₁ hTb hI hε ht.1 (hsol.mono hsub_t)
      (fun r hr y ↦ hbdd r (hsub_t hr) y) hxPlus
    let s : ℝ → ℝ := fun r ↦ (c (u r (xPlus r))) ^ ((lam - 1) / 2) * riemannS c u r (xPlus r)
    let g : ℝ → ℝ := fun r ↦ s r + ηSq * r
    have hg_mono : MonotoneOn g (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (hs_cont.add (continuousOn_const.mul continuousOn_id))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hd := (hs_deriv r hr).add ((hasDerivAt_id r).const_mul ηSq)
          convert hd.hasDerivWithinAt using 1
          ext y; simp [g, s])
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have h1 := hs_ineq r hr
          have h2 : 0 ≤ bootstrapC3 c₀ c₁ lam * (s r) ^ 2 :=
            mul_nonneg (bootstrapC3_pos hc₀ hc₁ hlam0).le (sq_nonneg _)
          dsimp only [g, s, ηSq] at *; linarith)
    have hgt_ge := hg_mono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    have hg0 : -M_init ≤ g 0 := by
      dsimp [g, s]; rw [mul_zero, add_zero]; exact hs₀_ge (xPlus 0)
    have hst_ge : -S_weight_low ≤ s t := by
      dsimp [g] at hgt_ge
      have ht_le_Tb : t ≤ T_b := ht.2.trans hT'_le
      dsimp [S_weight_low]
      nlinarith
    have hbt := hbdd t ht x
    have hst_eq : s t = (c (u t x)) ^ ((lam - 1) / 2) * riemannS c u t x := by
      change (c (u t (xPlus t))) ^ ((lam - 1) / 2) * riemannS c u t (xPlus t) = _
      rw [hxPlus_t]
    rw [hst_eq] at hst_ge
    by_cases hS_nn : 0 ≤ riemannS c u t x
    · rw [hBlow_eq]
      linarith [show 0 ≤ (2 * c₀) ^ ((1 - lam) / 2) * S_weight_low by positivity]
    · push Not at hS_nn
      have hpow_ge : (2 * c₀) ^ ((lam - 1) / 2) ≤ (c (u t x)) ^ ((lam - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hbt.2.1]) hbt.2.2.1 (by linarith)
      have h2 : (c (u t x)) ^ ((lam - 1) / 2) * riemannS c u t x ≤
          (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u t x :=
        mul_le_mul_of_nonpos_right hpow_ge hS_nn.le
      have h3 : -S_weight_low ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u t x := hst_ge.trans h2
      have h4 := mul_le_mul_of_nonneg_left h3
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * c₀) ((1 - lam) / 2))
      have hcancel : (2 * c₀) ^ ((1 - lam) / 2) * ((2 * c₀) ^ ((lam - 1) / 2) * riemannS c u t x) =
          riemannS c u t x := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      rw [hcancel] at h4
      rw [hBlow_eq]
      linarith

/-! ### 2. Non-oscillation and sign blow-up (Remark 1.3, eqs. (1.10)–(1.11)) -/

private lemma riemannS_global_lower_bound {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b T_star M_φ I_φ ε_boot ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hTstar_pos : 0 < T_star)
    (hI : 0 ≤ I_φ) (hε : 0 < ε) (hε_le_boot : ε ≤ ε_boot)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ)
    (h_ex_T' : ∀ t : ℝ, 0 ≤ t → t < T_star →
      ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ T' ≤ T_b ∧ ENNReal.ofReal T' < lifespan c u)
    (hloc : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
      IsClassicalWaveSol c lam (Icc 0 T') u ∧
      ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0)
    (hboot : ∀ {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' ε : ℝ},
      0 < ε → ε ≤ ε_boot → 0 < T' → T' ≤ T_b →
      IsClassicalWaveSol c lam (Icc 0 T') u →
      (∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0) →
      HasScaledInitData c φ ε u →
      Differentiable ℝ φ → (∀ y : ℝ, |φ y| ≤ M_φ) →
      Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume →
      (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ →
      (∀ t ∈ Icc 0 T', ∀ x : ℝ,
        |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam ∧
        |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
        (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
        (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁ ∧
        |deriv c (u t x) / c (u t x)| ≤ 4 * c₁ / c₀) ∧
      ∀ t ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) t ≤ bootstrapC2 c₀ lam * I_φ * ε) :
    ∃ B_low : ℝ, 0 < B_low ∧ ∀ t ∈ Ico 0 T_star, ∀ x : ℝ, -B_low ≤ riemannS c u t x := by
  let ηSq : ℝ := bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam)
  have hC4_nn : 0 ≤ bootstrapC4 c₀ c₁ lam I_φ :=
    (bootstrapC4_pos hc₀ hc₁ hlam1 hI).le
  have hηSq_nn : 0 ≤ ηSq := by dsimp [ηSq]; positivity
  obtain ⟨T₀, hT₀, _, hT₀_le_Tb, hT₀_lt⟩ := h_ex_T' 0 le_rfl hTstar_pos
  obtain ⟨hsol0, M₀_init, hM₀_init_pos, hM₀_init⟩ := hloc T₀ hT₀ hT₀_lt
  obtain ⟨hbdd0, _⟩ := hboot hε hε_le_boot hT₀ hT₀_le_Tb
    hsol0 ⟨M₀_init, hM₀_init_pos, hM₀_init⟩ hinit hφ_diff hφ_bound hφ_int hI_le
  let M_init_rad : ℝ := M₀_init + 1
  let s₀_fn : ℝ → ℝ := fun y ↦ (c (u 0 y)) ^ ((lam - 1) / 2) * riemannS c u 0 y
  have hs₀_cont : Continuous s₀_fn := by
    have hc0_cont : Continuous (fun y ↦ c (u 0 y)) :=
      continuousOn_univ.mp ((hsol0.continuousOn_c_comp).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun z _ ↦ ⟨left_mem_Icc.mpr hT₀.le, mem_univ _⟩)
    have hS0_cont : Continuous (fun y ↦ riemannS c u 0 y) :=
      continuousOn_univ.mp ((continuousOn_riemannS_of_sol hsol0).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun z _ ↦ ⟨left_mem_Icc.mpr hT₀.le, mem_univ _⟩)
    exact (hc0_cont.rpow_const fun y ↦
      Or.inl (by linarith [(hbdd0 0 (left_mem_Icc.mpr hT₀.le) y).2.2.1])).mul hS0_cont
  obtain ⟨B_init, hBinit⟩ :=
    (isCompact_Icc.image_of_continuousOn hs₀_cont.continuousOn
      (s := Icc (-M_init_rad) M_init_rad)).isBounded.subset_closedBall 0
  let M_init : ℝ := max B_init 0
  have hs₀_ge : ∀ y : ℝ, -M_init ≤ s₀_fn y := by
    intro y
    by_cases hy : y ∈ Icc (-M_init_rad) M_init_rad
    · have hmem := hBinit (mem_image_of_mem s₀_fn hy)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact (abs_le.mp (hmem.trans (le_max_left _ _))).1
    · have hgt : M_init_rad < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      have hM_rad : ∀ s ∈ Icc 0 T₀, ∀ z : ℝ, M_init_rad ≤ |z| → u s z = 0 := fun s hs z hz ↦
        hM₀_init s hs z (by linarith)
      obtain ⟨_, hS0⟩ :=
        riemann_vanish_of_abs_ge hsol0 hM_rad hT₀ (left_mem_Icc.mpr hT₀.le) hgt.le
      change -M_init ≤ (c (u 0 y)) ^ ((lam - 1) / 2) * riemannS c u 0 y
      rw [hS0, mul_zero]; linarith [le_max_right B_init 0]
  let B_low : ℝ := (2 * c₀) ^ ((1 - lam) / 2) * (M_init + ηSq * T_b) + 1
  have hBlow_eq : B_low = (2 * c₀) ^ ((1 - lam) / 2) * (M_init + ηSq * T_b) + 1 := rfl
  have hBlow_pos : 0 < B_low := by
    have : 0 ≤ M_init := le_max_right _ _
    rw [hBlow_eq]; positivity
  refine ⟨B_low, hBlow_pos, fun t ht x ↦ ?_⟩
  obtain ⟨T', hT', ht_le_T', hT'_le_Tb, hT'_lt⟩ := h_ex_T' t ht.1 ht.2
  obtain ⟨hsol, hsupp⟩ := hloc T' hT' hT'_lt
  obtain ⟨hbdd_pt, _⟩ := hboot hε hε_le_boot hT' hT'_le_Tb hsol hsupp
    hinit hφ_diff hφ_bound hφ_int hI_le
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hb0 := hbdd_pt 0 (left_mem_Icc.mpr hT'.le) x
    by_cases hS_nn : 0 ≤ riemannS c u 0 x
    · rw [hBlow_eq]
      linarith [show 0 ≤ (2 * c₀) ^ ((1 - lam) / 2) * (M_init + ηSq * T_b) by
        have : 0 ≤ M_init := le_max_right _ _; positivity]
    · push Not at hS_nn
      have hpow_ge : (2 * c₀) ^ ((lam - 1) / 2) ≤ (c (u 0 x)) ^ ((lam - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hb0.2.2.1]) hb0.2.2.2.1 (by linarith)
      have h1 : -(M_init + ηSq * T_b) ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u 0 x := by
        have : -(M_init + ηSq * T_b) ≤ -M_init := by nlinarith
        exact this.trans ((hs₀_ge x).trans (mul_le_mul_of_nonpos_right hpow_ge hS_nn.le))
      have h4 := mul_le_mul_of_nonneg_left h1
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * c₀) ((1 - lam) / 2))
      have hcancel :
          (2 * c₀) ^ ((1 - lam) / 2) * ((2 * c₀) ^ ((lam - 1) / 2) * riemannS c u 0 x) =
            riemannS c u 0 x := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      rw [hcancel] at h4
      rw [hBlow_eq]; linarith
  · obtain ⟨K_c, hlip⟩ := exists_spatial_lipschitz_c_comp hsol hsupp
    have hsub_t : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht_le_T'
    obtain ⟨xPlus, hxPlus, hxPlus_t⟩ := exists_isPlusChar_through
      (right_mem_Icc.mpr ht.1)
      (hsol.continuousOn_c_comp.mono (prod_mono_left hsub_t))
      (fun r hr ↦ hlip r (hsub_t hr)) x
    obtain ⟨hs_cont, hs_deriv, hs_ineq⟩ := weighted_riemannS_riccati_ineq_from
      hlam0 hlam1 hc₀ hc₁ hTb hI hε ht.1 (hsol.mono hsub_t)
      (fun r hr y ↦ ⟨(hbdd_pt r (hsub_t hr) y).2.1, (hbdd_pt r (hsub_t hr) y).2.2.1,
        (hbdd_pt r (hsub_t hr) y).2.2.2.1, (hbdd_pt r (hsub_t hr) y).2.2.2.2.1,
        (hbdd_pt r (hsub_t hr) y).2.2.2.2.2.1⟩) hxPlus
    let s : ℝ → ℝ := fun r ↦ (c (u r (xPlus r))) ^ ((lam - 1) / 2) * riemannS c u r (xPlus r)
    let g : ℝ → ℝ := fun r ↦ s r + ηSq * r
    have hg_mono : MonotoneOn g (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (hs_cont.add (continuousOn_const.mul continuousOn_id))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hd := (hs_deriv r hr).add ((hasDerivAt_id r).const_mul ηSq)
          convert hd.hasDerivWithinAt using 1
          ext y; simp [g, s])
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have h1 := hs_ineq r hr
          have h2 : 0 ≤ bootstrapC3 c₀ c₁ lam * (s r) ^ 2 :=
            mul_nonneg (bootstrapC3_pos hc₀ hc₁ hlam0).le (sq_nonneg _)
          dsimp only [g, s, ηSq] at *; linarith)
    have hgt_ge := hg_mono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    have hg0 : -M_init ≤ g 0 := by
      dsimp [g, s]; rw [mul_zero, add_zero]; exact hs₀_ge (xPlus 0)
    have hst_ge : -(M_init + ηSq * T_b) ≤ s t := by
      dsimp [g] at hgt_ge
      have ht_le_Tb : t ≤ T_b := ht_le_T'.trans hT'_le_Tb
      nlinarith
    have hbt := hbdd_pt t ⟨ht.1, ht_le_T'⟩ x
    have hst_eq : s t = (c (u t x)) ^ ((lam - 1) / 2) * riemannS c u t x := by
      change (c (u t (xPlus t))) ^ ((lam - 1) / 2) * riemannS c u t (xPlus t) = _
      rw [hxPlus_t]
    rw [hst_eq] at hst_ge
    by_cases hS_nn : 0 ≤ riemannS c u t x
    · rw [hBlow_eq]
      linarith [show 0 ≤ (2 * c₀) ^ ((1 - lam) / 2) * (M_init + ηSq * T_b) by
        have : 0 ≤ M_init := le_max_right _ _; positivity]
    · push Not at hS_nn
      have hpow_ge : (2 * c₀) ^ ((lam - 1) / 2) ≤ (c (u t x)) ^ ((lam - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hbt.2.2.1]) hbt.2.2.2.1 (by linarith)
      have h1 : -(M_init + ηSq * T_b) ≤ (2 * c₀) ^ ((lam - 1) / 2) * riemannS c u t x :=
        hst_ge.trans (mul_le_mul_of_nonpos_right hpow_ge hS_nn.le)
      have h4 := mul_le_mul_of_nonneg_left h1
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * c₀) ((1 - lam) / 2))
      have hcancel :
          (2 * c₀) ^ ((1 - lam) / 2) * ((2 * c₀) ^ ((lam - 1) / 2) * riemannS c u t x) =
            riemannS c u t x := by
        rw [← mul_assoc, ← Real.rpow_add (by positivity)]
        have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      rw [hcancel] at h4
      rw [hBlow_eq]; linarith

private lemma riemannS_weighted_lower_on_plusChar {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b I_φ ε s₀ t₁ s_min ηSq : ℝ}
    {xPlus : ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hI : 0 ≤ I_φ) (hε : 0 < ε)
    (hs₀_lt_t₁ : s₀ < t₁)
    (hsol : IsClassicalWaveSol c lam (Icc s₀ t₁) u)
    (hbdd : ∀ r ∈ Icc s₀ t₁, ∀ y : ℝ,
      |riemannR c u r y| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
      (1 / 2) * c₀ ≤ c (u r y) ∧ c (u r y) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u r y) ∧ deriv c (u r y) ≤ 2 * c₁)
    (hxPlus : IsPlusChar c u s₀ t₁ xPlus)
    (hηSq_eq : ηSq = bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam))
    (hs_min : 0 ≤ s_min)
    (hs_s₀_ge :
      s_min ≤ (c (u s₀ (xPlus s₀))) ^ ((lam - 1) / 2) * riemannS c u s₀ (xPlus s₀))
    (hdrift_pos : ηSq + 1 ≤ bootstrapC3 c₀ c₁ lam * s_min ^ 2) :
    s_min ≤ (c (u t₁ (xPlus t₁))) ^ ((lam - 1) / 2) * riemannS c u t₁ (xPlus t₁) := by
  obtain ⟨hs_cont, hs_deriv, hs_ineq⟩ := weighted_riemannS_riccati_ineq_from
    hlam0 hlam1 hc₀ hc₁ hTb hI hε hs₀_lt_t₁.le hsol hbdd hxPlus
  let s : ℝ → ℝ := fun r ↦ (c (u r (xPlus r))) ^ ((lam - 1) / 2) * riemannS c u r (xPlus r)
  change s_min ≤ s s₀ at hs_s₀_ge
  change s_min ≤ s t₁
  by_contra hlt
  push Not at hlt
  let Z : Set ℝ := {r ∈ Icc s₀ t₁ | s r < s_min}
  have hZ_ne : Z.Nonempty := ⟨t₁, ⟨right_mem_Icc.mpr hs₀_lt_t₁.le, hlt⟩⟩
  have hZ_bdd : BddBelow Z := ⟨s₀, fun _ hr ↦ hr.1.1⟩
  let r_star : ℝ := sInf Z
  have hr_mem : r_star ∈ Icc s₀ t₁ :=
    ⟨le_csInf hZ_ne fun _ hr ↦ hr.1.1, csInf_le hZ_bdd ⟨right_mem_Icc.mpr hs₀_lt_t₁.le, hlt⟩⟩
  have hr_ge : s_min ≤ s r_star := by
    rcases eq_or_lt_of_le hr_mem.1 with heq | hr_gt
    · rw [← heq]; exact hs_s₀_ge
    · have hnhds : Icc s₀ t₁ ∈ 𝓝[<] r_star := by
        filter_upwards [Ioo_mem_nhdsLT hr_gt] with r hr
        exact ⟨hr.1.le, hr.2.le.trans hr_mem.2⟩
      have htend : Tendsto s (𝓝[<] r_star) (𝓝 (s r_star)) :=
        (hs_cont r_star hr_mem).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hr_gt] with r hr
      by_contra hr_lt_min; push Not at hr_lt_min
      have hrZ : r ∈ Z := ⟨⟨hr.1.le, hr.2.le.trans hr_mem.2⟩, hr_lt_min⟩
      exact (csInf_le hZ_bdd hrZ).not_gt hr.2
  have hr_lt_t₁ : r_star < t₁ := by
    rcases eq_or_lt_of_le hr_mem.2 with heq | hlt'
    · rw [heq] at hr_ge; linarith
    · exact hlt'
  have hr_gt_s₀ : s₀ < r_star := by
    rcases eq_or_lt_of_le hr_mem.1 with heq | hgt'
    · rw [← heq] at hr_ge
      let s' : ℝ → ℝ := fun r ↦
        deriv c (u r (xPlus r)) * (c (u r (xPlus r))) ^ ((lam - 3) / 2) / 4 *
          (lam * (riemannS c u r (xPlus r)) ^ 2 -
            (2 - lam) * (riemannR c u r (xPlus r)) ^ 2)
      have hs'_cont : ContinuousOn s' (Icc s₀ t₁) := by
        have hcu := (hsol.continuousOn_c_comp).comp
          (continuousOn_id.prodMk hxPlus.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩
        have hc' := (continuousOn_deriv_c_comp hsol).comp
          (continuousOn_id.prodMk hxPlus.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩
        have hR := (continuousOn_riemannR_of_sol hsol).comp
          (continuousOn_id.prodMk hxPlus.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩
        have hS := (continuousOn_riemannS_of_sol hsol).comp
          (continuousOn_id.prodMk hxPlus.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩
        exact ((hc'.mul (hcu.rpow_const fun r hr ↦ Or.inl (by
          dsimp only [Function.comp_apply, uncurry_apply_pair, id_eq]
          linarith [(hbdd r hr (xPlus r)).2.1]))).div_const 4).mul
          ((continuousOn_const.mul (hS.pow 2)).sub (continuousOn_const.mul (hR.pow 2)))
      have hs'_s₀_ge : 1 ≤ s' s₀ := by
        have hnhds : Icc s₀ t₁ ∈ 𝓝[>] s₀ := Icc_mem_nhdsGT hs₀_lt_t₁
        have htend : Tendsto s' (𝓝[>] s₀) (𝓝 (s' s₀)) :=
          (hs'_cont s₀ (left_mem_Icc.mpr hs₀_lt_t₁.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem hnhds)
        have h1 : bootstrapC3 c₀ c₁ lam * (s s₀) ^ 2 - ηSq ≤ s' s₀ := by
          have htend_lhs :
              Tendsto (fun r ↦ bootstrapC3 c₀ c₁ lam * (s r) ^ 2 - ηSq) (𝓝[>] s₀)
                (𝓝 (bootstrapC3 c₀ c₁ lam * (s s₀) ^ 2 - ηSq)) :=
            (((hs_cont s₀ (left_mem_Icc.mpr hs₀_lt_t₁.le)).tendsto.mono_left
              (nhdsWithin_le_of_mem hnhds)).pow 2).const_mul (bootstrapC3 c₀ c₁ lam) |>.sub
              tendsto_const_nhds
          refine le_of_tendsto_of_tendsto htend_lhs htend ?_
          filter_upwards [Ioo_mem_nhdsGT hs₀_lt_t₁] with r hr
          have h2 := hs_ineq r hr
          rw [← hηSq_eq] at h2
          exact h2
        have hsq_s₀ : s_min ^ 2 ≤ (s s₀) ^ 2 := by gcongr
        have hmul_s₀ : bootstrapC3 c₀ c₁ lam * s_min ^ 2 ≤ bootstrapC3 c₀ c₁ lam * (s s₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_s₀ (bootstrapC3_pos hc₀ hc₁ hlam0).le
        linarith
      have hs'_s₀_pos : 0 < s' s₀ := by linarith
      have hev_pos := ((hs'_cont s₀ (left_mem_Icc.mpr hs₀_lt_t₁.le)).eventually
        (lt_mem_nhds hs'_s₀_pos))
      rw [nhdsWithin_Icc_eq_nhdsGE hs₀_lt_t₁] at hev_pos
      obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_pos
      let b₀ : ℝ := min t₁ (s₀ + δ₀ / 2)
      have hb₀_gt : s₀ < b₀ := lt_min hs₀_lt_t₁ (by linarith)
      have hb₀_le : b₀ ≤ t₁ := min_le_left _ _
      have hs_mono_loc : MonotoneOn s (Icc s₀ b₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ b₀)
          (hs_cont.mono (Icc_subset_Icc_right hb₀_le))
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hs_deriv r ⟨hr.1, hr.2.trans_le hb₀_le⟩).hasDerivWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            have hdist : r ∈ Metric.ball s₀ δ₀ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
              have : r ≤ s₀ + δ₀ / 2 := hr.2.le.trans (min_le_right _ _)
              linarith
            exact (hδ₀_spec ⟨hdist, hr.1.le⟩).le)
      have h_none : ∀ r ∈ Icc s₀ b₀, r ∉ Z := fun r hr hrZ ↦
        hrZ.2.not_ge (hs_s₀_ge.trans (hs_mono_loc (left_mem_Icc.mpr hb₀_gt.le) hr hr.1))
      have hb₀_le_inf : b₀ ≤ r_star := le_csInf hZ_ne fun z hzZ ↦ by
        by_contra hlt_b₀; push Not at hlt_b₀
        exact h_none z ⟨hzZ.1.1, hlt_b₀.le⟩ hzZ
      linarith
    · exact hgt'
  have hs_eq_min : s r_star = s_min := by
    refine le_antisymm ?_ hr_ge
    by_contra hgt_min; push Not at hgt_min
    have hev_gt_min : ∀ᶠ r in 𝓝[>] r_star, s_min < s r := by
      have hnhds : Icc s₀ t₁ ∈ 𝓝[>] r_star :=
        mem_of_superset (Icc_mem_nhdsGT hr_lt_t₁) (Icc_subset_Icc_left hr_mem.1)
      exact ((hs_cont r_star hr_mem).tendsto.mono_left
        (nhdsWithin_le_of_mem hnhds)).eventually (lt_mem_nhds hgt_min)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_gt_min
    obtain ⟨z, hzZ, hz_lt⟩ := (csInf_lt_iff hZ_bdd hZ_ne).mp
      (show r_star < min t₁ (r_star + δ₂ / 2) from lt_min hr_lt_t₁ (by linarith))
    have hz_ge : r_star ≤ z := csInf_le hZ_bdd hzZ
    rcases eq_or_lt_of_le hz_ge with rfl | hz_pos
    · linarith [hzZ.2]
    · have hdist : z ∈ Metric.ball r_star δ₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_pos)]
        have : z ≤ r_star + δ₂ / 2 := hz_lt.le.trans (min_le_right _ _)
        linarith
      exact hzZ.2.not_gt (hδ₂_spec ⟨hdist, hz_pos⟩)
  have hs'_r_pos : 0 < deriv c (u r_star (xPlus r_star)) *
      (c (u r_star (xPlus r_star))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannS c u r_star (xPlus r_star)) ^ 2 -
          (2 - lam) * (riemannR c u r_star (xPlus r_star)) ^ 2) := by
    have h1 := hs_ineq r_star ⟨hr_gt_s₀, hr_lt_t₁⟩
    rw [← hηSq_eq] at h1
    change bootstrapC3 c₀ c₁ lam * (s r_star) ^ 2 - ηSq ≤ _ at h1
    rw [hs_eq_min] at h1
    linarith
  have hd_at := hs_deriv r_star ⟨hr_gt_s₀, hr_lt_t₁⟩
  have hev_gt : ∀ᶠ r in 𝓝[>] r_star, s_min < s r := by
    have hslope := (hd_at.tendsto_slope.mono_left
      (nhdsWithin_mono r_star fun _ (h : _ ∈ Ioi r_star) ↦ ne_of_gt h)).eventually
      (lt_mem_nhds hs'_r_pos)
    filter_upwards [hslope, self_mem_nhdsWithin] with r hr_sl (hr_gt : r_star < r)
    rw [slope_def_field] at hr_sl
    have hdiff_pos : 0 < s r - s r_star :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hr_gt)).mp hr_sl
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_gt
  let b₁ : ℝ := min t₁ (r_star + δ₁ / 2)
  have hb₁_gt : r_star < b₁ := lt_min hr_lt_t₁ (by linarith)
  have h_none : ∀ r ∈ Icc r_star b₁, r ∉ Z := fun r hr hrZ ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · linarith [hrZ.2]
    · have hdist : r ∈ Metric.ball r_star δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_pos)]
        have : r ≤ r_star + δ₁ / 2 := hr.2.trans (min_le_right _ _)
        linarith
      exact hrZ.2.not_gt (hδ₁_spec ⟨hdist, hr_pos⟩)
  have hb₁_le_inf : b₁ ≤ r_star := le_csInf hZ_ne fun z hzZ ↦ by
    by_contra hlt_b₁; push Not at hlt_b₁
    exact h_none z ⟨csInf_le hZ_bdd hzZ, hlt_b₁.le⟩ hzZ
  linarith

private lemma exists_delta_grad_exceeds {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b T_star M_φ I_φ ε_boot ε B_low : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hTstar_pos : 0 < T_star) (hTstar_le_Tb : T_star ≤ T_b)
    (hI : 0 ≤ I_φ) (hε : 0 < ε) (hε_le_boot : ε ≤ ε_boot)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ)
    (hlife_lt_top : lifespan c u < ⊤)
    (hTstar_eq : T_star = (lifespan c u).toReal)
    (hmem_life : ∀ t : ℝ, 0 ≤ t → t < T_star → ENNReal.ofReal t < lifespan c u)
    (h_ex_T' : ∀ t : ℝ, 0 ≤ t → t < T_star →
      ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ T' ≤ T_b ∧ ENNReal.ofReal T' < lifespan c u)
    (hloc : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
      IsClassicalWaveSol c lam (Icc 0 T') u ∧
      ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0)
    (hboot : ∀ {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' ε : ℝ},
      0 < ε → ε ≤ ε_boot → 0 < T' → T' ≤ T_b →
      IsClassicalWaveSol c lam (Icc 0 T') u →
      (∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0) →
      HasScaledInitData c φ ε u →
      Differentiable ℝ φ → (∀ y : ℝ, |φ y| ≤ M_φ) →
      Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume →
      (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ →
      (∀ t ∈ Icc 0 T', ∀ x : ℝ,
        |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam ∧
        |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
        (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
        (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁ ∧
        |deriv c (u t x) / c (u t x)| ≤ 4 * c₁ / c₀) ∧
      ∀ t ∈ Icc 0 T', riemannLpEnergy c u (2 / lam) t ≤ bootstrapC2 c₀ lam * I_φ * ε)
    (hS_global_low : ∀ t ∈ Ico 0 T_star, ∀ x : ℝ, -B_low ≤ riemannS c u t x)
    (hunbdd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T_star, ∀ x : ℝ, |dt u t x| + |dx u t x| ≤ M) :
    ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Ioo (T_star - δ) T_star, ∃ x : ℝ, M < |dt u t x| + |dx u t x| := by
  have hC3_pos : 0 < bootstrapC3 c₀ c₁ lam := bootstrapC3_pos hc₀ hc₁ hlam0
  let ηSq : ℝ := bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam)
  have hηSq_pos : 0 < ηSq := by
    have := bootstrapC4_pos hc₀ hc₁ hlam1 hI
    dsimp [ηSq]; positivity
  by_contra hnot
  push Not at hnot
  obtain ⟨M_raw, hM_raw⟩ := hnot
  let M₀ : ℝ := max M_raw 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let M_S : ℝ := max 1 (2 * c₀) * M₀
  have hM_S_nn : 0 ≤ M_S := by dsimp [M_S]; positivity
  let c_pow : ℝ := (2 * c₀) ^ ((lam - 1) / 2)
  have hcpow_pos : 0 < c_pow := Real.rpow_pos_of_pos (by positivity) _
  let L : ℝ := max (2 * M_S + 2)
    (Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) / c_pow + 1)
  have hL_pos : 0 < L := by
    linarith [le_max_left (2 * M_S + 2)
      (Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) / c_pow + 1)]
  -- Find `(s₀, x₀) ∈ (0, T_star) × ℝ` with `L < S(s₀, x₀)`.
  have hS_exceeds : ∃ s₀ ∈ Ioo 0 T_star, ∃ x₀ : ℝ, L < riemannS c u s₀ x₀ := by
    by_contra hnoS
    push Not at hnoS
    apply hunbdd
    let C_R : ℝ := bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam
    let B_RS : ℝ := max C_R (max L B_low)
    refine ⟨(1 + 2 / c₀) * B_RS, fun t ht x ↦ ?_⟩
    obtain ⟨T', hT', ht_le_T', hT'_le_Tb, hT'_lt⟩ := h_ex_T' t ht.1 ht.2
    obtain ⟨hsol, hsupp⟩ := hloc T' hT' hT'_lt
    obtain ⟨hbdd_pt, _⟩ := hboot hε hε_le_boot hT' hT'_le_Tb hsol hsupp
      hinit hφ_diff hφ_bound hφ_int hI_le
    have hbt := hbdd_pt t ⟨ht.1, ht_le_T'⟩ x
    have hR_le : |riemannR c u t x| ≤ B_RS :=
      hbt.2.1.trans (le_max_left _ _)
    have hS_le : |riemannS c u t x| ≤ B_RS := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hlow := hS_global_low t ht x
        have : -B_RS ≤ -B_low := by
          dsimp [B_RS]
          linarith [le_max_right L B_low, le_max_right C_R (max L B_low)]
        linarith
      · have hup : riemannS c u t x ≤ L := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · by_contra hgt; push Not at hgt
            have hcont_0 : ContinuousWithinAt (fun r ↦ riemannS c u r x) (Icc 0 T') 0 :=
              ((continuousOn_riemannS_of_sol hsol).comp
                (continuousOn_id.prodMk (continuousOn_const (c := x)))
                fun z hz ↦ ⟨hz, mem_univ _⟩) 0 (left_mem_Icc.mpr hT'.le)
            have htend_0 : Tendsto (fun r ↦ riemannS c u r x) (𝓝[>] 0)
                (𝓝 (riemannS c u 0 x)) :=
              hcont_0.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT'))
            have hev := (htend_0.eventually (lt_mem_nhds hgt)).and (Ioo_mem_nhdsGT hT')
            obtain ⟨s₁, hs₁_gt, hs₁_mem⟩ := hev.exists
            have hT'_star : T' < T_star := by
              rw [hTstar_eq]
              have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlife_lt_top.ne).mpr hT'_lt
              rwa [ENNReal.toReal_ofReal hT'.le] at h
            linarith [hnoS s₁ ⟨hs₁_mem.1, hs₁_mem.2.trans hT'_star⟩ x]
          · by_contra hgt; push Not at hgt
            linarith [hnoS t ⟨ht_pos, ht.2⟩ x]
        exact hup.trans ((le_max_left L B_low).trans (le_max_right C_R (max L B_low)))
    have hdt_le : |dt u t x| ≤ B_RS := by
      calc |dt u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / 2 := abs_dt_le_riemann c u t x
        _ ≤ (B_RS + B_RS) / 2 := by gcongr
        _ = B_RS := by ring
    have hdx_le : |dx u t x| ≤ (2 / c₀) * B_RS := by
      have hcpos : 0 < c (u t x) := by linarith [hbt.2.2.1]
      calc |dx u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / (2 * c (u t x)) :=
            abs_dx_le_riemann hcpos
        _ ≤ (B_RS + B_RS) / c₀ :=
            div_le_div₀ (by positivity) (by linarith) hc₀ (by linarith [hbt.2.2.1])
        _ = (2 / c₀) * B_RS := by ring
    calc |dt u t x| + |dx u t x| ≤ B_RS + (2 / c₀) * B_RS := add_le_add hdt_le hdx_le
      _ = (1 + 2 / c₀) * B_RS := by ring
  obtain ⟨s₀, hs₀_mem, x₀, hS_s₀⟩ := hS_exceeds
  -- Pick `t₁ ∈ (s₀, T_star)` where `|u_t(t₁, ·)| + |u_x(t₁, ·)| ≤ M₀`.
  obtain ⟨t₁, ht₁_mem, ht₁_bdd⟩ := hM_raw (T_star - s₀) (sub_pos.mpr hs₀_mem.2)
  have hs₀_lt_t₁ : s₀ < t₁ := by linarith [ht₁_mem.1]
  let T' : ℝ := (t₁ + T_star) / 2
  have hT' : 0 < T' := by dsimp [T']; linarith [hs₀_mem.1]
  have hT'_lt_star : T' < T_star := by dsimp [T']; linarith [ht₁_mem.2]
  have hT'_lt : ENNReal.ofReal T' < lifespan c u := hmem_life T' hT'.le hT'_lt_star
  have hT'_le_Tb : T' ≤ T_b := hT'_lt_star.le.trans hTstar_le_Tb
  obtain ⟨hsol, hsupp⟩ := hloc T' hT' hT'_lt
  obtain ⟨hbdd_pt, _⟩ := hboot hε hε_le_boot hT' hT'_le_Tb hsol hsupp
    hinit hφ_diff hφ_bound hφ_int hI_le
  obtain ⟨K_c, hlip⟩ := exists_spatial_lipschitz_c_comp hsol hsupp
  have hsub_01 : Icc s₀ t₁ ⊆ Icc 0 T' := fun r hr ↦
    ⟨hs₀_mem.1.le.trans hr.1, hr.2.trans (by dsimp [T']; linarith [ht₁_mem.2])⟩
  obtain ⟨xPlus, hxPlus, hxPlus_s₀⟩ := exists_isPlusChar_through
    (left_mem_Icc.mpr hs₀_lt_t₁.le)
    (hsol.continuousOn_c_comp.mono (prod_mono_left hsub_01))
    (fun r hr ↦ hlip r (hsub_01 hr)) x₀
  let s : ℝ → ℝ := fun r ↦ (c (u r (xPlus r))) ^ ((lam - 1) / 2) * riemannS c u r (xPlus r)
  let s_min : ℝ := c_pow * L
  have hs_min_pos : 0 < s_min := mul_pos hcpow_pos hL_pos
  have hs_s₀_ge : s_min ≤ s s₀ := by
    have hbs₀ := hbdd_pt s₀ (hsub_01 (left_mem_Icc.mpr hs₀_lt_t₁.le)) x₀
    have hpow_ge : c_pow ≤ (c (u s₀ x₀)) ^ ((lam - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hbs₀.2.2.1]) hbs₀.2.2.2.1 (by linarith)
    have hseq : s s₀ = (c (u s₀ x₀)) ^ ((lam - 1) / 2) * riemannS c u s₀ x₀ := by
      change (c (u s₀ (xPlus s₀))) ^ ((lam - 1) / 2) * riemannS c u s₀ (xPlus s₀) = _
      rw [hxPlus_s₀]
    rw [hseq]
    dsimp [s_min]
    exact mul_le_mul hpow_ge hS_s₀.le hL_pos.le (Real.rpow_nonneg (by linarith [hbs₀.2.2.1]) _)
  have hdrift_pos : ηSq + 1 ≤ bootstrapC3 c₀ c₁ lam * s_min ^ 2 := by
    have hL2 : Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) / c_pow ≤ L := by
      dsimp [L]
      linarith [le_max_right (2 * M_S + 2)
        (Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) / c_pow + 1)]
    have hs_ge : Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) ≤ s_min := by
      have h1 := mul_le_mul_of_nonneg_left hL2 hcpow_pos.le
      have h2 : c_pow * (Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) / c_pow) =
          Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) := by field_simp [hcpow_pos.ne']
      dsimp [s_min]; linarith
    have hsq_ge : (ηSq + 1) / bootstrapC3 c₀ c₁ lam ≤ s_min ^ 2 := by
      calc (ηSq + 1) / bootstrapC3 c₀ c₁ lam
          = (Real.sqrt ((ηSq + 1) / bootstrapC3 c₀ c₁ lam)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ s_min ^ 2 := by gcongr
    calc ηSq + 1 = bootstrapC3 c₀ c₁ lam * ((ηSq + 1) / bootstrapC3 c₀ c₁ lam) := by
          field_simp [hC3_pos.ne']
      _ ≤ bootstrapC3 c₀ c₁ lam * s_min ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge hC3_pos.le
  have hs_t₁_ge : s_min ≤ s t₁ := riemannS_weighted_lower_on_plusChar
    hlam0 hlam1 hc₀ hc₁ hTb hI hε hs₀_lt_t₁ (hsol.mono hsub_01)
    (fun r hr y ↦ ⟨(hbdd_pt r (hsub_01 hr) y).2.1, (hbdd_pt r (hsub_01 hr) y).2.2.1,
      (hbdd_pt r (hsub_01 hr) y).2.2.2.1, (hbdd_pt r (hsub_01 hr) y).2.2.2.2.1,
      (hbdd_pt r (hsub_01 hr) y).2.2.2.2.2.1⟩)
    hxPlus rfl hs_min_pos.le hs_s₀_ge hdrift_pos
  -- Contradiction at `t₁`: `S(t₁, xPlus t₁) > M_S` while `|u_t(t₁, ·)| + |u_x(t₁, ·)| ≤ M₀`.
  have hbt₁ := hbdd_pt t₁ (hsub_01 (right_mem_Icc.mpr hs₀_lt_t₁.le)) (xPlus t₁)
  have hpow_le : (c (u t₁ (xPlus t₁))) ^ ((lam - 1) / 2) ≤ (c₀ / 2) ^ ((lam - 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hbt₁.2.2.1]) (by linarith)
  have hS_t₁_nn : 0 ≤ riemannS c u t₁ (xPlus t₁) := by
    have : 0 ≤ (c (u t₁ (xPlus t₁))) ^ ((lam - 1) / 2) * riemannS c u t₁ (xPlus t₁) :=
      hs_min_pos.le.trans hs_t₁_ge
    exact nonneg_of_mul_nonneg_right this (Real.rpow_pos_of_pos (by linarith [hbt₁.2.2.1]) _)
  have hS_t₁_gt : M_S < riemannS c u t₁ (xPlus t₁) := by
    have h1 : s_min ≤ (c₀ / 2) ^ ((lam - 1) / 2) * riemannS c u t₁ (xPlus t₁) :=
      hs_t₁_ge.trans (mul_le_mul_of_nonneg_right hpow_le hS_t₁_nn)
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.rpow_nonneg (by positivity : 0 ≤ c₀ / 2) ((1 - lam) / 2))
    have hcancel : (c₀ / 2) ^ ((1 - lam) / 2) * ((c₀ / 2) ^ ((lam - 1) / 2) *
        riemannS c u t₁ (xPlus t₁)) = riemannS c u t₁ (xPlus t₁) := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity)]
      have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    rw [hcancel] at h2
    have h4_eq : (c₀ / 2) ^ ((1 - lam) / 2) * c_pow = 4 ^ ((lam - 1) / 2) := by
      dsimp [c_pow]
      have hc0_split : (c₀ / 2) ^ ((1 - lam) / 2) =
          c₀ ^ ((1 - lam) / 2) * 2 ^ ((lam - 1) / 2) := by
        rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
        congr 1
        rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      have h2c0_split : (2 * c₀) ^ ((lam - 1) / 2) =
          2 ^ ((lam - 1) / 2) * c₀ ^ ((lam - 1) / 2) :=
        Real.mul_rpow (by norm_num) hc₀.le
      rw [hc0_split, h2c0_split]
      have hc_one : c₀ ^ ((1 - lam) / 2) * c₀ ^ ((lam - 1) / 2) = 1 := by
        rw [← Real.rpow_add hc₀]
        have : (1 - lam) / 2 + (lam - 1) / 2 = 0 := by ring
        rw [this, Real.rpow_zero]
      have h4_pow : (2 : ℝ) ^ ((lam - 1) / 2) * 2 ^ ((lam - 1) / 2) =
          4 ^ ((lam - 1) / 2) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc c₀ ^ ((1 - lam) / 2) * 2 ^ ((lam - 1) / 2) *
              (2 ^ ((lam - 1) / 2) * c₀ ^ ((lam - 1) / 2))
          = (c₀ ^ ((1 - lam) / 2) * c₀ ^ ((lam - 1) / 2)) *
              (2 ^ ((lam - 1) / 2) * 2 ^ ((lam - 1) / 2)) := by ring
        _ = 4 ^ ((lam - 1) / 2) := by rw [hc_one, h4_pow, one_mul]
    have h4_ge : (1 / 2 : ℝ) ≤ 4 ^ ((lam - 1) / 2) := by
      calc (1 / 2 : ℝ) = 4 ^ (-(1 / 2 : ℝ)) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num), show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring,
              Real.rpow_neg_one]; norm_num
        _ ≤ 4 ^ ((lam - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hL_ge : 2 * M_S + 2 ≤ L := by dsimp [L]; exact le_max_left _ _
    have hprod_eq : (c₀ / 2) ^ ((1 - lam) / 2) * s_min = 4 ^ ((lam - 1) / 2) * L := by
      dsimp [s_min]; rw [← mul_assoc, h4_eq]
    rw [hprod_eq] at h2
    have h12 : (1 / 2 : ℝ) * (2 * M_S + 2) ≤ 4 ^ ((lam - 1) / 2) * L :=
      mul_le_mul h4_ge hL_ge (by linarith) (by linarith [h4_ge])
    linarith
  have hS_t₁_le : riemannS c u t₁ (xPlus t₁) ≤ M_S := by
    have hgrad := ht₁_bdd (xPlus t₁)
    have hgrad_le : |dt u t₁ (xPlus t₁)| + |dx u t₁ (xPlus t₁)| ≤ M₀ :=
      hgrad.trans (le_max_left _ _)
    have hc_le : c (u t₁ (xPlus t₁)) ≤ max 1 (2 * c₀) :=
      hbt₁.2.2.2.1.trans (le_max_right _ _)
    have h1_le : (1 : ℝ) ≤ max 1 (2 * c₀) := le_max_left _ _
    have h1_dt : dt u t₁ (xPlus t₁) ≤ |dt u t₁ (xPlus t₁)| := le_abs_self _
    have h2_dx : -c (u t₁ (xPlus t₁)) * dx u t₁ (xPlus t₁) ≤
        c (u t₁ (xPlus t₁)) * |dx u t₁ (xPlus t₁)| := by
      have hcpos : 0 < c (u t₁ (xPlus t₁)) := by linarith [hbt₁.2.2.1]
      calc -c (u t₁ (xPlus t₁)) * dx u t₁ (xPlus t₁)
          = c (u t₁ (xPlus t₁)) * (-dx u t₁ (xPlus t₁)) := by ring
        _ ≤ c (u t₁ (xPlus t₁)) * |dx u t₁ (xPlus t₁)| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) hcpos.le
    calc riemannS c u t₁ (xPlus t₁)
        = dt u t₁ (xPlus t₁) - c (u t₁ (xPlus t₁)) * dx u t₁ (xPlus t₁) :=
          riemannS_apply _ _ _ _
      _ ≤ |dt u t₁ (xPlus t₁)| + c (u t₁ (xPlus t₁)) * |dx u t₁ (xPlus t₁)| := by linarith
      _ ≤ max 1 (2 * c₀) * |dt u t₁ (xPlus t₁)| + max 1 (2 * c₀) * |dx u t₁ (xPlus t₁)| :=
          add_le_add
            (le_mul_of_one_le_left (abs_nonneg _) h1_le)
            (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
      _ = max 1 (2 * c₀) * (|dt u t₁ (xPlus t₁)| + |dx u t₁ (xPlus t₁)|) := by ring
      _ ≤ M_S := mul_le_mul_of_nonneg_left hgrad_le (by positivity)
  linarith

/-- **Remark 1.3 (, eq. (1.10), )**: for `0 < λ ≤ 1` and small
`0 < ε ≤ ε₀`, whenever `0 < T^* = (lifespan c u).toReal` and gradient blow-up occurs on
`[0, T^*)`, the spatial `L^∞` gradient norm `‖u_t(t)‖_{L^∞} + ‖u_x(t)‖_{L^∞}` does **not**
oscillate near `T^*`:
$$\lim_{t \to T^{*-}} \left(\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}\right) = \infty.$$ -/
theorem lim_gradient_blowup_no_oscillation {c φ : ℝ → ℝ} {c₀ c₁ lam M_φ I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hφ_diff : Differentiable ℝ φ) (hdφ₀ : deriv φ 0 < 0)
    (hMφ : 0 ≤ M_φ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hI : 0 ≤ I_φ) (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {u : ℝ → ℝ → ℝ} {ε : ℝ},
        0 < ε → ε ≤ ε₀ →
        HasScaledInitData c φ ε u →
        (∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
          IsClassicalWaveSol c lam (Icc 0 T') u ∧
          ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0) →
        0 < lifespan c u →
        (¬ ∃ M : ℝ, ∀ t ∈ Ico 0 (lifespan c u).toReal, ∀ x : ℝ, |dt u t x| + |dx u t x| ≤ M) →
        Filter.Tendsto
          (fun t : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (|dt u t x| + |dx u t x|))
          (𝓝[<] (lifespan c u).toReal) (𝓝 ⊤) ∧
        ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Ioo ((lifespan c u).toReal - δ) (lifespan c u).toReal,
            ∃ x : ℝ, M < |dt u t x| + |dx u t x| := by
  let T_b : ℝ := blowupTimeBound c₀ c₁ lam (deriv φ 0)
  have hTb : 0 < T_b := blowupTimeBound_pos hc₀ hc₁ hlam0 hdφ₀
  obtain ⟨ε_boot, hε_boot, hε_boot1, hboot⟩ :=
    bootstrap_bounds_on_Icc hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁ hTb hMφ hI
  obtain ⟨ε_life, hε_life, hε_life1, hlife_bound⟩ :=
    lifespan_le_blowupTimeBound hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁
      hφ_diff hdφ₀ hMφ hφ_bound hI hφ_int hI_le
  refine ⟨min ε_boot ε_life, lt_min hε_boot hε_life, (min_le_left _ _).trans hε_boot1,
    fun {u ε} hε hε_le hinit hloc hlife_pos hunbdd ↦ ?_⟩
  have hε_le_boot : ε ≤ ε_boot := hε_le.trans (min_le_left _ _)
  have hε_le_life : ε ≤ ε_life := hε_le.trans (min_le_right _ _)
  have hlife : lifespan c u ≤ ENNReal.ofReal T_b := hlife_bound hε hε_le_life hinit hloc
  obtain ⟨hlife_lt_top, hTstar_le_Tb⟩ := lifespan_lt_top_of_le hTb.le hlife
  set T_star : ℝ := (lifespan c u).toReal
  have hTstar_pos : 0 < T_star := ENNReal.toReal_pos hlife_pos.ne' hlife_lt_top.ne
  have hmem_life : ∀ t : ℝ, 0 ≤ t → t < T_star → ENNReal.ofReal t < lifespan c u := by
    intro t ht ht_lt
    rw [← ENNReal.ofReal_toReal hlife_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr ht_lt
  have h_ex_T' : ∀ t : ℝ, 0 ≤ t → t < T_star →
      ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ T' ≤ T_b ∧ ENNReal.ofReal T' < lifespan c u := by
    intro t ht ht_lt
    let T' : ℝ := (t + T_star) / 2
    have hT' : 0 < T' := by dsimp [T']; linarith
    have hT'_lt : T' < T_star := by dsimp [T']; linarith
    exact ⟨T', hT', by dsimp [T']; linarith, hT'_lt.le.trans hTstar_le_Tb,
      hmem_life T' hT'.le hT'_lt⟩
  obtain ⟨B_low, hB_low_pos, hS_global_low⟩ := riemannS_global_lower_bound
    hlam0 hlam1 hc₀ hc₁ hTb hTstar_pos hI hε hε_le_boot
    hinit hφ_diff hφ_bound hφ_int hI_le h_ex_T' hloc hboot
  have h_ed := exists_delta_grad_exceeds
    hlam0 hlam1 hc₀ hc₁ hTb hTstar_pos hTstar_le_Tb hI hε hε_le_boot
    hinit hφ_diff hφ_bound hφ_int hI_le hlife_lt_top rfl hmem_life h_ex_T' hloc hboot
    hS_global_low hunbdd
  refine ⟨?_, h_ed⟩
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro B
  obtain ⟨δ, hδ, hδ_spec⟩ := h_ed (B : ℝ)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : T_star - δ < T_star)] with t ht
  obtain ⟨x, hx⟩ := hδ_spec t ht
  have hlt_enn : (B : ℝ≥0∞) < ENNReal.ofReal (|dt u t x| + |dx u t x|) :=
    ENNReal.coe_lt_ofReal.mpr hx
  exact hlt_enn.trans_le (le_iSup (fun y : ℝ ↦ ENNReal.ofReal (|dt u t y| + |dx u t y|)) x)

/-- **Remark 1.3 (, eq. (1.11), )**: along any blow-up
sequence `(t_n, x_n) ∈ [0, T^*) × ℝ` with `S(t_n, x_n) → +∞` (in particular whenever
`|u_t(t_n, x_n)| + |u_x(t_n, x_n)| → ∞`), we have `u_t(t_n, x_n) → +∞` and `u_x(t_n, x_n) → -∞`,
with explicit bounds `u_t(t, x) ≥ (S(t, x) - C_1 ε^λ) / 2` and
`u_x(t, x) ≤ (C_1 ε^λ - S(t, x)) / (4 c_0)` whenever `S(t, x) ≥ C_1 ε^λ`. -/
theorem sign_blowup_dt_dx_near_blowup {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {c₀ C₁ eps lam t x : ℝ}
    (hc₀ : 0 < c₀)
    (hR_bdd : |riemannR c u t x| ≤ C₁ * eps ^ lam)
    (hc_lo : (1 / 2) * c₀ ≤ c (u t x)) (hc_hi : c (u t x) ≤ 2 * c₀)
    (hS_large : C₁ * eps ^ lam ≤ riemannS c u t x) :
    (riemannS c u t x - C₁ * eps ^ lam) / 2 ≤ dt u t x ∧
    dx u t x ≤ (C₁ * eps ^ lam - riemannS c u t x) / (4 * c₀) := by
  have hR_bounds := abs_le.mp hR_bdd
  have hcpos : 0 < c (u t x) := by linarith
  refine ⟨?_, ?_⟩
  · rw [dt_eq_half_add_riemann c u t x]
    linarith [hR_bounds.1]
  · rw [dx_eq_sub_riemann_div hcpos.ne']
    have hnum_nonpos : riemannR c u t x - riemannS c u t x ≤ C₁ * eps ^ lam - riemannS c u t x := by
      linarith [hR_bounds.2]
    have hnum_le0 : riemannR c u t x - riemannS c u t x ≤ 0 := by linarith
    have hdiv1 : (riemannR c u t x - riemannS c u t x) / (2 * c (u t x)) ≤
        (riemannR c u t x - riemannS c u t x) / (4 * c₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdiv2 : (riemannR c u t x - riemannS c u t x) / (4 * c₀) ≤
        (C₁ * eps ^ lam - riemannS c u t x) / (4 * c₀) :=
      div_le_div_of_nonneg_right hnum_nonpos (by positivity)
    exact hdiv1.trans hdiv2

end NonOscillationAndSignBlowup

end Papers.arxiv_2203_04807
