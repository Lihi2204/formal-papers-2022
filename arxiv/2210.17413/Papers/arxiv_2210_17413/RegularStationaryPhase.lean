module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.QuadraticPhase1D

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# One-Dimensional Quadratic Stationary Phase Expansion

Formalizes the one-dimensional quadratic stationary phase expansion with quantitative
$|\varphi|_{4,2} s^{-3/2}$ remainder (`oscillatory1D_quadratic_asymp_bound` and
`oscillatory1D_quadratic_asymp`), used as the inductive step for multidimensional stationary
phase in M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic
equation* (`arXiv:2210.17413`).

## Main declarations

- `oscillatory1D_quadratic_asymp_bound`: uniform $C(c) |\varphi|_{4,2} s^{-3/2}$ remainder bound
  for $\int_{\mathbb{R}} \varphi(y) e^{i s \frac{c}{2} y^2}\,dy$.
- `oscillatory1D_quadratic_asymp`: asymptotic expansion
  $\int_{\mathbb{R}} \varphi(y) e^{i s \frac{c}{2} y^2}\,dy -
  \left(\frac{2\pi}{s|c|}\right)^{1/2} e^{i\frac{\pi}{4}\mathrm{sgn}(c)} \varphi(0) =
  O(s^{-3/2})$ as $s \to +\infty$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 589–595 and 647–653.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap unitInterval

section OneDimQuadraticAsymptotics

private lemma tendsto_schwartz_zero_atTop (f : 𝓢(ℝ, ℂ)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun y : ℝ ↦ schwartzFunctional 0 1 f * (1 + ‖y‖) ^ (-1 : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
    have hb := norm_apply_le_schwartzFunctional f 0 1 y
    rw [pow_one] at hb
    rw [Real.rpow_neg_one, mul_comm, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · have h0 : Tendsto (fun y : ℝ ↦ schwartzFunctional 0 1 f * (1 + ‖y‖) ^ (-1 : ℝ)) atTop
        (𝓝 (schwartzFunctional 0 1 f * 0)) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_norm_atTop_atTop) |>.const_mul _
    simpa using h0

private lemma tendsto_schwartz_zero_atBot (f : 𝓢(ℝ, ℂ)) : Tendsto f atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun y : ℝ ↦ schwartzFunctional 0 1 f * (1 + ‖y‖) ^ (-1 : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with y _
    have hb := norm_apply_le_schwartzFunctional f 0 1 y
    rw [pow_one] at hb
    rw [Real.rpow_neg_one, mul_comm, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · have hnorm_bot : Tendsto (fun y : ℝ ↦ ‖y‖) atBot atTop := by
      simpa only [Real.norm_eq_abs] using tendsto_abs_atBot_atTop
    have h0 : Tendsto (fun y : ℝ ↦ schwartzFunctional 0 1 f * (1 + ‖y‖) ^ (-1 : ℝ)) atBot
        (𝓝 (schwartzFunctional 0 1 f * 0)) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp
        (tendsto_atTop_add_const_left atBot 1 hnorm_bot) |>.const_mul _
    simpa using h0

/-- Quantitative 1D quadratic stationary phase bound: for any $c \ne 0$, there exists $C \ge 0$
such that for all $\varphi \in \mathcal{S}(\mathbb{R})$ and $s \ge 1$,
$$
\left|\int_{\mathbb{R}} \varphi(y) e^{i s \frac{c}{2} y^2}\,dy -
  \left(\frac{2\pi}{s|c|}\right)^{1/2} e^{i\frac{\pi}{4}\mathrm{sgn}(c)} \varphi(0)\right|
\le C\, |\varphi|_{4,2}\, s^{-3/2}.
$$ -/
theorem oscillatory1D_quadratic_asymp_bound {c : ℝ} (hc : c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(ℝ, ℂ)) {s : ℝ}, 1 ≤ s →
      ‖(∫ y : ℝ, φ y * Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) -
        quadPhaseFactor1D s c * φ 0‖ ≤
        C * schwartzFunctional 4 2 φ * s ^ (-3 / 2 : ℝ) := by
  have hcabs : 0 < |c| := abs_pos.mpr hc
  let g0 : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := 1) zero_lt_one
  have hg0_app : ∀ y : ℝ, g0 y = (Real.exp (-y ^ 2) : ℂ) := fun y ↦ by
    rw [SchwartzMap.gaussian_apply, Real.norm_eq_abs, neg_one_mul]
    norm_cast
    rw [sq_abs]
  let C_tot : ℝ := (4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) +
      (1 + schwartzFunctional 4 2 g0) *
        (|c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
            4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) +
          |c| ^ (-2 : ℝ) *
            (2 * (1 + schwartzFunctional 4 2 g0) +
              28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
              (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
              ∫ y : ℝ, ‖deriv g0 y‖))
  have hC_nn : 0 ≤ C_tot := by
    have h1 := schwartzFunctional_nonneg 4 2 g0
    have h2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    have h3 : 0 ≤ ∫ y : ℝ, ‖deriv g0 y‖ := integral_nonneg fun _ ↦ norm_nonneg _
    dsimp only [C_tot]
    positivity
  refine ⟨C_tot, hC_nn, fun φ {s} hs ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  let R : 𝓢(ℝ, ℂ) := φ - φ 0 • g0
  have hR0 : R 0 = 0 := by simp [R, hg0_app]
  let M : ℝ := (1 + schwartzFunctional 4 2 g0) * schwartzFunctional 4 2 φ
  have hφ_nn : 0 ≤ schwartzFunctional 4 2 φ := schwartzFunctional_nonneg 4 2 φ
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith [schwartzFunctional_nonneg 4 2 g0]) hφ_nn
  have hφ0_le : ‖φ 0‖ ≤ schwartzFunctional 4 2 φ := by
    have h1 := norm_iteratedFDeriv_le_schwartzFunctional φ (Nat.zero_le 4) 2 0
    simpa using h1
  have hR_bound : ∀ (j : ℕ) (y : ℝ), j ≤ 4 →
      (1 + ‖y‖) ^ 2 * ‖iteratedFDeriv ℝ j R y‖ ≤ M := by
    intro j y hj
    have htri : ‖iteratedFDeriv ℝ j R y‖ ≤
        ‖iteratedFDeriv ℝ j φ y‖ + ‖φ 0‖ * ‖iteratedFDeriv ℝ j g0 y‖ := by
      have heq : iteratedFDeriv ℝ j R y =
          iteratedFDeriv ℝ j φ y - φ 0 • iteratedFDeriv ℝ j g0 y := by
        change iteratedFDeriv ℝ j ((φ : ℝ → ℂ) - ((φ 0 • g0 : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) y = _
        rw [iteratedFDeriv_sub ((φ.smooth (⊤ : ℕ∞)).of_le (by simp))
          (((φ 0 • g0).smooth (⊤ : ℕ∞)).of_le (by simp))]
        have hsm_it : iteratedFDeriv ℝ j (φ 0 • (g0 : ℝ → ℂ)) y =
            φ 0 • iteratedFDeriv ℝ j g0 y :=
          iteratedFDeriv_const_smul_apply ((g0.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp))
        rw [Pi.sub_apply]
        exact congrArg (fun M ↦ iteratedFDeriv ℝ j φ y - M) hsm_it
      rw [heq]
      exact (norm_sub_le _ _).trans (by rw [norm_smul])
    have h1 := norm_iteratedFDeriv_le_schwartzFunctional φ hj 2 y
    have h2 := norm_iteratedFDeriv_le_schwartzFunctional g0 hj 2 y
    have hpow_nn : 0 ≤ (1 + ‖y‖) ^ (2 : ℕ) := by positivity
    calc (1 + ‖y‖) ^ 2 * ‖iteratedFDeriv ℝ j R y‖
        ≤ (1 + ‖y‖) ^ 2 * ‖iteratedFDeriv ℝ j φ y‖ +
            ‖φ 0‖ * ((1 + ‖y‖) ^ 2 * ‖iteratedFDeriv ℝ j g0 y‖) := by nlinarith
      _ ≤ schwartzFunctional 4 2 φ +
            schwartzFunctional 4 2 φ * schwartzFunctional 4 2 g0 := by gcongr
      _ = M := by dsimp only [M]; ring
  let H := hadamardDiv1D R
  have hH_cd : ContDiff ℝ ∞ H := contDiff_hadamardDiv1D (R.smooth (⊤ : ℕ∞))
  obtain ⟨ht_top, ht_bot, hint_d1, hint_d2, _, hbound_d2⟩ :=
    hadamardDiv1D_deriv_integrable_and_bound (R.smooth (⊤ : ℕ∞)) hR0 hM_nn
      (fun j y hj ↦ hR_bound j y (by omega))
  have hH_top : Tendsto H atTop (𝓝 0) :=
    tendsto_hadamardDiv1D_zero ((R.smooth (⊤ : ℕ∞)).of_le (by decide)) hR0
      (tendsto_schwartz_zero_atTop R)
  have hH_bot : Tendsto H atBot (𝓝 0) :=
    tendsto_hadamardDiv1D_zero_atBot ((R.smooth (⊤ : ℕ∞)).of_le (by decide)) hR0
      (tendsto_schwartz_zero_atBot R)
  have hint_yH : Integrable (fun y : ℝ ↦ (y : ℂ) * H y) volume := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * H y) = R :=
      funext (mul_hadamardDiv1D ((R.smooth (⊤ : ℕ∞)).of_le (by decide)) hR0)
    rw [heq]
    exact R.integrable
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))
  have hψ_norm : ∀ y : ℝ, ‖ψ y‖ = 1 := fun y ↦ by
    dsimp only [ψ]
    rw [show Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) =
      ((s * (c / 2 * y ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hibp1 : (∫ y : ℝ, R y * ψ y) =
      -((Complex.I * ((s * c : ℝ) : ℂ))⁻¹) * ∫ y : ℝ, deriv H y * ψ y := by
    have hmul : (fun y : ℝ ↦ R y * ψ y) = fun y : ℝ ↦ (y : ℂ) * H y * ψ y := by
      ext y
      rw [mul_hadamardDiv1D ((R.smooth (⊤ : ℕ∞)).of_le (by decide)) hR0 y]
    rw [hmul]
    exact ibp_quad1D_schwartz_hadamard (hH_cd.of_le (by decide)) hH_top hH_bot hint_yH hint_d1
      hs_pos.ne' hc
  have hdH0_le : ‖deriv H 0‖ ≤ M := by
    have hdR_cd : ContDiff ℝ 1 (deriv R) := by
      have heq : deriv R = fun u : ℝ ↦ fderiv ℝ R u 1 := by ext u; simp
      rw [heq]
      exact ((R.smooth (⊤ : ℕ∞)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    have hH_eq : H = fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv R (0 + t • x) :=
      funext (hadamardDiv1D_eq_intervalIntegral R)
    rw [show deriv H 0 = ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • (0 : ℝ)) from by
      rw [hH_eq]; exact deriv_segmentAverage_unit hdR_cd 0]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans_eq
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have h20 : ‖deriv (deriv R) 0‖ ≤ M := by
      have hb := hR_bound 2 0 (by decide)
      rw [norm_iteratedFDeriv_two_real ((R.smooth (⊤ : ℕ∞)).of_le (by decide))] at hb
      simpa using hb
    calc t * ‖deriv (deriv R) (0 + t • (0 : ℝ))‖ ≤ 1 * M := by
          simpa using mul_le_mul ht.2 h20 (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  let R1 : ℝ → ℂ := fun y ↦ deriv H y - deriv H 0 * g0 y
  have hR1_0 : R1 0 = 0 := by simp [R1, hg0_app]
  have hR1_cd : ContDiff ℝ ∞ R1 := by
    have hdH_cd : ContDiff ℝ ∞ (deriv H) := by
      have heq : deriv H = fun u : ℝ ↦ fderiv ℝ H u 1 := by ext u; simp
      rw [heq]; exact (hH_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiff_const
    exact hdH_cd.sub (contDiff_const.mul (g0.smooth (⊤ : ℕ∞)))
  have hR1_top : Tendsto R1 atTop (𝓝 0) := by
    simpa [R1] using ht_top.sub ((tendsto_schwartz_zero_atTop g0).const_mul (deriv H 0))
  have hR1_bot : Tendsto R1 atBot (𝓝 0) := by
    simpa [R1] using ht_bot.sub ((tendsto_schwartz_zero_atBot g0).const_mul (deriv H 0))
  have hint_R1 : Integrable R1 volume :=
    hint_d1.sub (g0.integrable.const_mul (deriv H 0))
  let H1 := hadamardDiv1D R1
  have hH1_cd : ContDiff ℝ ∞ H1 := contDiff_hadamardDiv1D hR1_cd
  have hH1_top : Tendsto H1 atTop (𝓝 0) :=
    tendsto_hadamardDiv1D_zero (hR1_cd.of_le (by decide)) hR1_0 hR1_top
  have hH1_bot : Tendsto H1 atBot (𝓝 0) :=
    tendsto_hadamardDiv1D_zero_atBot (hR1_cd.of_le (by decide)) hR1_0 hR1_bot
  have hint_yH1 : Integrable (fun y : ℝ ↦ (y : ℂ) * H1 y) volume := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * H1 y) = R1 :=
      funext (mul_hadamardDiv1D (hR1_cd.of_le (by decide)) hR1_0)
    rw [heq]
    exact hint_R1
  have hd3_H_bound : ∀ z : ℝ, ‖deriv (deriv (deriv H)) z‖ ≤ M := by
    intro z
    have hdR_cd_infty : ContDiff ℝ ∞ (deriv R) := by
      have heq : deriv R = fun u : ℝ ↦ fderiv ℝ R u 1 := by ext u; simp
      rw [heq]; exact ((R.smooth (⊤ : ℕ∞)).fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    have hd2_cd : ContDiff ℝ ∞ (deriv (deriv R)) := by
      have heq : deriv (deriv R) = fun u : ℝ ↦ fderiv ℝ (deriv R) u 1 := by ext u; simp
      rw [heq]; exact (hdR_cd_infty.fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    have hd3_cd : ContDiff ℝ 1 (deriv (deriv (deriv R))) := by
      have heq : deriv (deriv (deriv R)) = fun u : ℝ ↦ fderiv ℝ (deriv (deriv R)) u 1 := by
        ext u; simp
      rw [heq]; exact (hd2_cd.fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    have hd2_eq_all : ∀ u : ℝ, deriv (deriv H) u =
        ∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • u) := by
      intro u
      have hfun : deriv H = fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • x) :=
        funext fun x ↦ by
          have hH_eq : H = fun w : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv R (0 + t • w) :=
            funext (hadamardDiv1D_eq_intervalIntegral R)
          rw [hH_eq]; exact deriv_segmentAverage_unit (hdR_cd_infty.of_le (by decide)) x
      rw [hfun]
      let G2 : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * deriv (deriv R) (0 + p.2 • p.1)
      have hG2 : ContDiff ℝ 1 G2 :=
        (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
          ((hd2_cd.of_le (by decide)).comp (contDiff_const.add (contDiff_snd.smul contDiff_fst)))
      have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G2) (x₀ := u)
        (a := 0) (b := 1) isOpen_univ hG2.contDiffOn (subset_univ _)).2
      have hderiv_G2 : ∀ t : ℝ,
          fderiv ℝ G2 (u, t) (1, 0) = ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • u) := by
        intro t
        have hd_t1 : HasDerivAt (fun w : ℝ ↦ 0 + t • w) t u := by
          simpa using (hasDerivAt_id u).const_mul t
        have hd_t2 : HasDerivAt (deriv (deriv R))
            (deriv (deriv (deriv R)) (0 + t • u)) (0 + t • u) :=
          (((hd2_cd.of_le (by decide)).differentiable one_ne_zero) (0 + t • u)).hasDerivAt
        have hmul := (hd_t2.scomp u hd_t1).const_mul (t : ℂ)
        have hd_comp : HasDerivAt (fun w : ℝ ↦ G2 (w, t))
            (((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • u)) u := by
          refine hmul.congr_deriv ?_
          rw [Complex.real_smul]; push_cast; ring
        have hd_pair : HasDerivAt (fun w : ℝ ↦ G2 (w, t)) (fderiv ℝ G2 (u, t) (1, 0)) u := by
          have hp : HasDerivAt (fun w : ℝ ↦ (w, t)) ((1 : ℝ), (0 : ℝ)) u :=
            (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
          exact (hG2.differentiable one_ne_zero (u, t)).hasFDerivAt.comp_hasDerivAt u hp
        exact hd_pair.unique hd_comp
      have hparam' : HasDerivAt
          (fun w : ℝ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • w))
          (∫ t in (0 : ℝ)..1, ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • u)) u := by
        refine hparam.congr_deriv ?_
        exact intervalIntegral.integral_congr fun t _ ↦ hderiv_G2 t
      exact hparam'.deriv
    have hd3_eq : deriv (deriv (deriv H)) z =
        ∫ t in (0 : ℝ)..1, ((t ^ 3 : ℝ) : ℂ) * deriv (deriv (deriv (deriv R))) (0 + t • z) := by
      rw [funext hd2_eq_all]
      let G3 : ℝ × ℝ → ℂ := fun p ↦ ((p.2 ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + p.2 • p.1)
      have hG3 : ContDiff ℝ 1 G3 :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_snd.pow 2)).mul
          (hd3_cd.comp (contDiff_const.add (contDiff_snd.smul contDiff_fst)))
      have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G3) (x₀ := z)
        (a := 0) (b := 1) isOpen_univ hG3.contDiffOn (subset_univ _)).2
      have hderiv_G3 : ∀ t : ℝ, fderiv ℝ G3 (z, t) (1, 0) =
          ((t ^ 3 : ℝ) : ℂ) * deriv (deriv (deriv (deriv R))) (0 + t • z) := by
        intro t
        have hd_t1 : HasDerivAt (fun w : ℝ ↦ 0 + t • w) t z := by
          simpa using (hasDerivAt_id z).const_mul t
        have hd_t2 : HasDerivAt (deriv (deriv (deriv R)))
            (deriv (deriv (deriv (deriv R))) (0 + t • z)) (0 + t • z) :=
          ((hd3_cd.differentiable one_ne_zero) (0 + t • z)).hasDerivAt
        have hmul := (hd_t2.scomp z hd_t1).const_mul ((t ^ 2 : ℝ) : ℂ)
        have hd_comp : HasDerivAt (fun w : ℝ ↦ G3 (w, t))
            (((t ^ 3 : ℝ) : ℂ) * deriv (deriv (deriv (deriv R))) (0 + t • z)) z := by
          refine hmul.congr_deriv ?_
          rw [Complex.real_smul]; push_cast; ring
        have hd_pair : HasDerivAt (fun w : ℝ ↦ G3 (w, t)) (fderiv ℝ G3 (z, t) (1, 0)) z := by
          have hp : HasDerivAt (fun w : ℝ ↦ (w, t)) ((1 : ℝ), (0 : ℝ)) z :=
            (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
          exact (hG3.differentiable one_ne_zero (z, t)).hasFDerivAt.comp_hasDerivAt z hp
        exact hd_pair.unique hd_comp
      have hparam' : HasDerivAt
          (fun w : ℝ ↦ ∫ t in (0 : ℝ)..1,
            ((t ^ 2 : ℝ) : ℂ) * deriv (deriv (deriv R)) (0 + t • w))
          (∫ t in (0 : ℝ)..1,
            ((t ^ 3 : ℝ) : ℂ) * deriv (deriv (deriv (deriv R))) (0 + t • z)) z := by
        refine hparam.congr_deriv ?_
        exact intervalIntegral.integral_congr fun t _ ↦ hderiv_G3 t
      exact hparam'.deriv
    rw [hd3_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht ↦ ?_).trans_eq
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le 3)]
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have h4 : ‖deriv (deriv (deriv (deriv R))) (0 + t • z)‖ ≤ M := by
      have hb := hR_bound 4 (0 + t • z) (le_refl 4)
      rw [norm_iteratedFDeriv_four_real ((R.smooth (⊤ : ℕ∞)).of_le (by decide))] at hb
      have h2 : (1 : ℝ) ≤ (1 + ‖0 + t • z‖) ^ (2 : ℕ) :=
        one_le_pow₀ (by linarith [norm_nonneg (0 + t • z)])
      nlinarith [norm_nonneg (deriv (deriv (deriv (deriv R))) (0 + t • z))]
    calc t ^ 3 * ‖deriv (deriv (deriv (deriv R))) (0 + t • z)‖ ≤ 1 * M := by gcongr
      _ = M := one_mul _
  let M1 : ℝ := (1 + schwartzFunctional 4 2 g0) * M
  have hM1_nn : 0 ≤ M1 := mul_nonneg (by linarith [schwartzFunctional_nonneg 4 2 g0]) hM_nn
  have hd1_H1_near : ∀ y ∈ Icc (-1 : ℝ) 1, ‖deriv H1 y‖ ≤ M1 := by
    intro y _
    have hdR1_cd : ContDiff ℝ 1 (deriv R1) := by
      have heq : deriv R1 = fun u : ℝ ↦ fderiv ℝ R1 u 1 := by ext u; simp
      rw [heq]; exact (hR1_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiff_const
    have hH1_eq : H1 = fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv R1 (0 + t • x) :=
      funext (hadamardDiv1D_eq_intervalIntegral R1)
    rw [show deriv H1 y = ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R1) (0 + t • y) from by
      rw [hH1_eq]; exact deriv_segmentAverage_unit hdR1_cd y]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M1) fun t ht ↦ ?_).trans_eq
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have hd2_R1 : ∀ z : ℝ, ‖deriv (deriv R1) z‖ ≤ M1 := fun z ↦ by
      have hsub : deriv (deriv R1) z =
          deriv (deriv (deriv H)) z - deriv H 0 * deriv (deriv g0) z := by
        have h1 : deriv R1 = fun u : ℝ ↦ deriv (deriv H) u - deriv H 0 * deriv g0 u := by
          ext u
          have hdH_diff : DifferentiableAt ℝ (deriv H) u := by
            have hdH_cd : ContDiff ℝ 1 (deriv H) := by
              have heq : deriv H = fun w : ℝ ↦ fderiv ℝ H w 1 := by ext w; simp
              rw [heq]; exact (hH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
            exact (hdH_cd.differentiable one_ne_zero) u
          have hg0_diff : DifferentiableAt ℝ g0 u :=
            ((g0.smooth (⊤ : ℕ∞)).differentiable (by decide)) u
          exact (hdH_diff.hasDerivAt.sub (hg0_diff.hasDerivAt.const_mul (deriv H 0))).deriv
        rw [h1]
        have hd2H_diff : DifferentiableAt ℝ (deriv (deriv H)) z := by
          have hdH_cd : ContDiff ℝ 2 (deriv H) := by
            have heq : deriv H = fun w : ℝ ↦ fderiv ℝ H w 1 := by ext w; simp
            rw [heq]; exact (hH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
          have hd2H_cd : ContDiff ℝ 1 (deriv (deriv H)) := by
            have heq : deriv (deriv H) = fun w : ℝ ↦ fderiv ℝ (deriv H) w 1 := by ext w; simp
            rw [heq]; exact (hdH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
          exact (hd2H_cd.differentiable one_ne_zero) z
        have hdg0_diff : DifferentiableAt ℝ (deriv g0) z := by
          have hdg0_cd : ContDiff ℝ 1 (deriv g0) := by
            have heq : deriv g0 = fun w : ℝ ↦ fderiv ℝ g0 w 1 := by ext w; simp
            rw [heq]; exact ((g0.smooth (⊤ : ℕ∞)).fderiv_right
              (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
          exact (hdg0_cd.differentiable one_ne_zero) z
        exact (hd2H_diff.hasDerivAt.sub (hdg0_diff.hasDerivAt.const_mul (deriv H 0))).deriv
      rw [hsub]
      have hg0_d2 : ‖deriv (deriv g0) z‖ ≤ schwartzFunctional 4 2 g0 := by
        have hb := norm_iteratedFDeriv_le_schwartzFunctional g0 (by decide : 2 ≤ 4) 2 z
        rw [norm_iteratedFDeriv_two_real ((g0.smooth (⊤ : ℕ∞)).of_le (by decide))] at hb
        have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg z])
        nlinarith [norm_nonneg (deriv (deriv g0) z)]
      calc ‖deriv (deriv (deriv H)) z - deriv H 0 * deriv (deriv g0) z‖
          ≤ ‖deriv (deriv (deriv H)) z‖ + ‖deriv H 0‖ * ‖deriv (deriv g0) z‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul])
        _ ≤ M + M * schwartzFunctional 4 2 g0 := by gcongr; exact hd3_H_bound z
        _ = M1 := by dsimp only [M1]; ring
    calc t * ‖deriv (deriv R1) (0 + t • y)‖ ≤ 1 * M1 :=
          mul_le_mul ht.2 (hd2_R1 _) (norm_nonneg _) zero_le_one
      _ = M1 := one_mul _
  have hR1_sup : ∀ y : ℝ, ‖R1 y‖ ≤ 7 * M := by
    intro y
    have hdH_le : ‖deriv H y‖ ≤ 6 * M := by
      have hH_cd1 : ContDiff ℝ 1 (deriv H) := by
        have heq : deriv H = fun w : ℝ ↦ fderiv ℝ H w 1 := by ext w; simp
        rw [heq]; exact (hH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
      by_cases hy : |y| ≤ 1
      · have hycc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
        have h1' : ‖deriv H y‖ ≤ M := by
          have hH_eq : H = fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv R (0 + t • x) :=
            funext (hadamardDiv1D_eq_intervalIntegral R)
          have hdR_cd : ContDiff ℝ 1 (deriv R) := by
            have heq : deriv R = fun u : ℝ ↦ fderiv ℝ R u 1 := by ext u; simp
            rw [heq]; exact ((R.smooth (⊤ : ℕ∞)).fderiv_right
              (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
          rw [show deriv H y = ∫ t in (0 : ℝ)..1, (t : ℂ) * deriv (deriv R) (0 + t • y) from by
            rw [hH_eq]; exact deriv_segmentAverage_unit hdR_cd y]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
            fun t ht ↦ ?_).trans_eq (by simp)
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          have hb := hR_bound 2 (0 + t • y) (by decide)
          rw [norm_iteratedFDeriv_two_real ((R.smooth (⊤ : ℕ∞)).of_le (by decide))] at hb
          have h2 : (1 : ℝ) ≤ (1 + ‖0 + t • y‖) ^ (2 : ℕ) :=
            one_le_pow₀ (by linarith [norm_nonneg (0 + t • y)])
          have h2' : ‖deriv (deriv R) (0 + t • y)‖ ≤ M := by
            nlinarith [norm_nonneg (deriv (deriv R) (0 + t • y))]
          calc t * ‖deriv (deriv R) (0 + t • y)‖ ≤ 1 * M := by gcongr; exact ht.2
            _ = M := one_mul _
        linarith
      · push Not at hy
        have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
        rw [(hasDerivAt_hadamardDiv1D_ne ((R.smooth (⊤ : ℕ∞)).of_le (by decide)) hR0 hy0).deriv]
        have hy1 : 1 ≤ |y| := hy.le
        have hinv1 : |y|⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹ := by
          rw [show 2 * (1 + ‖y‖)⁻¹ = ((1 + ‖y‖) / 2)⁻¹ by field_simp,
            inv_le_inv₀ (by positivity) (by positivity)]
          linarith [Real.norm_eq_abs y]
        have hinv2 : (|y| ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          calc (|y| ^ 2)⁻¹ = (|y|⁻¹) ^ 2 := (inv_pow _ 2).symm
            _ ≤ (2 * (1 + ‖y‖)⁻¹) ^ 2 := by gcongr
            _ = 4 * ((1 + ‖y‖) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; ring
        have hpow_le : (1 + ‖y‖) ^ (-2 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
          right
          have : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
          simpa [Real.rpow_natCast] using this
        have hR0y : ‖R y‖ ≤ M := by
          have hb := hR_bound 0 y (by decide)
          rw [norm_iteratedFDeriv_zero] at hb
          have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
          nlinarith [norm_nonneg (R y)]
        have hR1y : ‖deriv R y‖ ≤ M := by
          have hb := hR_bound 1 y (by decide)
          rw [norm_iteratedFDeriv_one, norm_fderiv_eq_norm_deriv] at hb
          have h2 : (1 : ℝ) ≤ (1 + ‖y‖) ^ (2 : ℕ) := one_le_pow₀ (by linarith [norm_nonneg y])
          nlinarith [norm_nonneg (deriv R y)]
        have h1' : ‖-((y : ℂ) ^ 2)⁻¹ * R y‖ ≤ 4 * M := by
          rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          calc (|y| ^ 2)⁻¹ * ‖R y‖ ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * M := by gcongr
            _ ≤ (4 * 1) * M := by gcongr
            _ = 4 * M := by ring
        have h2' : ‖((y : ℂ))⁻¹ * deriv R y‖ ≤ 2 * M := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hinv_le1 : |y|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
          calc |y|⁻¹ * ‖deriv R y‖ ≤ 1 * M := by gcongr
            _ ≤ 2 * M := by linarith
        calc ‖-((y : ℂ) ^ 2)⁻¹ * R y + ((y : ℂ))⁻¹ * deriv R y‖
            ≤ ‖-((y : ℂ) ^ 2)⁻¹ * R y‖ + ‖((y : ℂ))⁻¹ * deriv R y‖ := norm_add_le _ _
          _ ≤ 4 * M + 2 * M := add_le_add h1' h2'
          _ = 6 * M := by ring
    have hg0_le1 : ‖g0 y‖ ≤ 1 := by
      rw [hg0_app, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg y]
    calc ‖R1 y‖ ≤ ‖deriv H y‖ + ‖deriv H 0‖ * ‖g0 y‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ 6 * M + M * 1 := by gcongr
      _ = 7 * M := by ring
  have hd1_H1_far : ∀ {y : ℝ}, 1 ≤ |y| →
      ‖deriv H1 y‖ ≤ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) +
        (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖) := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
    rw [(hasDerivAt_hadamardDiv1D_ne (hR1_cd.of_le (by decide)) hR1_0 hy0).deriv]
    have hinv1 : |y|⁻¹ ≤ 2 * (1 + ‖y‖)⁻¹ := by
      rw [show 2 * (1 + ‖y‖)⁻¹ = ((1 + ‖y‖) / 2)⁻¹ by field_simp,
        inv_le_inv₀ (by positivity) (by positivity)]
      linarith [Real.norm_eq_abs y]
    have hinv2 : (|y| ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      calc (|y| ^ 2)⁻¹ = (|y|⁻¹) ^ 2 := (inv_pow _ 2).symm
        _ ≤ (2 * (1 + ‖y‖)⁻¹) ^ 2 := by gcongr
        _ = 4 * ((1 + ‖y‖) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; ring
    have h1 : ‖-((y : ℂ) ^ 2)⁻¹ * R1 y‖ ≤ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc (|y| ^ 2)⁻¹ * ‖R1 y‖ ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * (7 * M) := by
            gcongr; exact hR1_sup y
        _ = 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
    have hdR1_y : deriv R1 y = deriv (deriv H) y - deriv H 0 * deriv g0 y := by
      have h1' : deriv R1 = fun u : ℝ ↦ deriv (deriv H) u - deriv H 0 * deriv g0 u := by
        ext u
        have hdH_diff : DifferentiableAt ℝ (deriv H) u := by
          have hdH_cd : ContDiff ℝ 1 (deriv H) := by
            have heq : deriv H = fun w : ℝ ↦ fderiv ℝ H w 1 := by ext w; simp
            rw [heq]; exact (hH_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
          exact (hdH_cd.differentiable one_ne_zero) u
        have hg0_diff : DifferentiableAt ℝ g0 u :=
          ((g0.smooth (⊤ : ℕ∞)).differentiable (by decide)) u
        exact (hdH_diff.hasDerivAt.sub (hg0_diff.hasDerivAt.const_mul (deriv H 0))).deriv
      exact congr_fun h1' y
    have h2 : ‖((y : ℂ))⁻¹ * deriv R1 y‖ ≤ ‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hdR1_y]
      have hle1 : |y|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
      have htri : ‖deriv (deriv H) y - deriv H 0 * deriv g0 y‖ ≤
          ‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖ := by
        calc ‖deriv (deriv H) y - deriv H 0 * deriv g0 y‖
            ≤ ‖deriv (deriv H) y‖ + ‖deriv H 0‖ * ‖deriv g0 y‖ :=
              (norm_sub_le _ _).trans (by rw [norm_mul])
          _ ≤ ‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖ := by gcongr
      calc |y|⁻¹ * ‖deriv (deriv H) y - deriv H 0 * deriv g0 y‖
          ≤ 1 * (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖) := by gcongr
        _ = ‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖ := one_mul _
    calc ‖-((y : ℂ) ^ 2)⁻¹ * R1 y + ((y : ℂ))⁻¹ * deriv R1 y‖
        ≤ ‖-((y : ℂ) ^ 2)⁻¹ * R1 y‖ + ‖((y : ℂ))⁻¹ * deriv R1 y‖ := norm_add_le _ _
      _ ≤ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) + (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖) :=
          add_le_add h1 h2
  have h1_H1_all : ∀ y : ℝ,
      ‖deriv H1 y‖ ≤
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M1) y +
          (28 * M * (1 + ‖y‖) ^ (-2 : ℝ) + (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖)) := by
    intro y
    have hpos : 0 ≤ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) + (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖) := by
      positivity
    by_cases hy : |y| ≤ 1
    · have hycc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      rw [indicator_of_mem hycc]
      linarith [hd1_H1_near y hycc]
    · push Not at hy
      have hnot : y ∉ Icc (-1 : ℝ) 1 := fun h ↦ not_le.mpr hy (abs_le.mpr h)
      rw [indicator_of_notMem hnot, zero_add]
      exact hd1_H1_far hy.le
  have hint_rpow : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) volume := by
    simpa using integrable_one_add_norm_rpow_neg ℝ
  have hint_dg0 : Integrable (deriv g0) volume := by
    refine (hint_rpow.const_mul (schwartzFunctional 1 2 g0)).mono'
      (((g0.smooth (⊤ : ℕ∞)).of_le (by decide)).continuous_deriv le_rfl).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hb := norm_iteratedFDeriv_le_schwartzFunctional g0 (le_refl 1) 2 y
    rw [← norm_fderiv_eq_norm_deriv, ← norm_iteratedFDeriv_one,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, mul_comm, inv_mul_eq_div, le_div_iff₀' (by positivity)]
    linarith
  have hdom_H1 : Integrable (fun y : ℝ ↦
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M1) y +
        (28 * M * (1 + ‖y‖) ^ (-2 : ℝ) + (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖))) volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).add
      ((hint_rpow.const_mul (28 * M)).add (hint_d2.norm.add (hint_dg0.norm.const_mul M)))
  have hint_dH1 : Integrable (deriv H1) volume := by
    have hH1_1 : ContDiff ℝ 1 H1 := hH1_cd.of_le (by decide)
    exact hdom_H1.mono' (hH1_1.continuous_deriv le_rfl).aestronglyMeasurable
      (ae_of_all _ h1_H1_all)
  have hbound_dH1 : (∫ y : ℝ, ‖deriv H1 y‖) ≤
      (2 * (1 + schwartzFunctional 4 2 g0) +
        28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
        (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
        ∫ y : ℝ, ‖deriv g0 y‖) * M := by
    have hd2_H_int : Integrable (fun y : ℝ ↦ ‖deriv (deriv H) y‖) volume := hint_d2.norm
    refine (integral_mono hint_dH1.norm hdom_H1 h1_H1_all).trans ?_
    have hint_part1 : Integrable (fun y : ℝ ↦ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M1) y) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_part2 : Integrable (fun y : ℝ ↦ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ)) volume :=
      hint_rpow.const_mul (28 * M)
    have hint_part3 : Integrable (fun y : ℝ ↦ M * ‖deriv g0 y‖) volume :=
      hint_dg0.norm.const_mul M
    rw [integral_add
        (f := fun y : ℝ ↦ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ M1) y)
        (g := fun y : ℝ ↦ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ) + (‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖))
        hint_part1 (hint_part2.add (hd2_H_int.add hint_part3)),
      integral_add
        (f := fun y : ℝ ↦ 28 * M * (1 + ‖y‖) ^ (-2 : ℝ))
        (g := fun y : ℝ ↦ ‖deriv (deriv H) y‖ + M * ‖deriv g0 y‖)
        hint_part2 (hd2_H_int.add hint_part3),
      integral_add
        (f := fun y : ℝ ↦ ‖deriv (deriv H) y‖)
        (g := fun y : ℝ ↦ M * ‖deriv g0 y‖)
        hd2_H_int hint_part3,
      integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      integral_const_mul, integral_const_mul]
    have hmul_le : (1 - -1 : ℝ) * M1 +
        ((28 * M * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
          ((∫ y : ℝ, ‖deriv (deriv H) y‖) + M * ∫ y : ℝ, ‖deriv g0 y‖)) ≤
        (2 * (1 + schwartzFunctional 4 2 g0) +
          28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
          (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
          ∫ y : ℝ, ‖deriv g0 y‖) * M := by
      calc (1 - -1 : ℝ) * M1 +
          ((28 * M * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
            ((∫ y : ℝ, ‖deriv (deriv H) y‖) + M * ∫ y : ℝ, ‖deriv g0 y‖))
        ≤ (1 - -1 : ℝ) * M1 +
          ((28 * M * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
            ((2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) * M + M * ∫ y : ℝ, ‖deriv g0 y‖)) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add hbound_d2 le_rfl))
        _ = (2 * (1 + schwartzFunctional 4 2 g0) +
            28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
            (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
            ∫ y : ℝ, ‖deriv g0 y‖) * M := by
          dsimp only [M1]; ring
    exact hmul_le
  have hibp2 : (∫ y : ℝ, R1 y * ψ y) =
      -((Complex.I * ((s * c : ℝ) : ℂ))⁻¹) * ∫ y : ℝ, deriv H1 y * ψ y := by
    have hmul : (fun y : ℝ ↦ R1 y * ψ y) = fun y : ℝ ↦ (y : ℂ) * H1 y * ψ y := by
      ext y
      rw [mul_hadamardDiv1D (hR1_cd.of_le (by decide)) hR1_0 y]
    rw [hmul]
    exact ibp_quad1D_schwartz_hadamard (hH1_cd.of_le (by decide)) hH1_top hH1_bot hint_yH1 hint_dH1
      hs_pos.ne' hc
  have hg0_int_bound : ‖∫ y : ℝ, g0 y * ψ y‖ ≤
      (Real.sqrt (2 * Real.pi / |c|) + 4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) *
        s ^ (-1 / 2 : ℝ) := by
    have h1 := norm_gaussian_quad_sub_quadPhaseFactor1D_le hs_pos hc
    have h2 := norm_quadPhaseFactor1D hs_pos hc
    have hsplit : (∫ y : ℝ, g0 y * ψ y) =
        quadPhaseFactor1D s c +
          ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c) := by
      have heq : (fun y : ℝ ↦ g0 y * ψ y) = fun y : ℝ ↦ (Real.exp (-y ^ 2) : ℂ) * ψ y := by
        ext y; rw [hg0_app]
      rw [heq]
      ring
    rw [hsplit]
    have hq_eq : Real.sqrt (2 * Real.pi / (s * |c|)) =
        Real.sqrt (2 * Real.pi / |c|) * s ^ (-1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / (s * |c|) = (2 * Real.pi / |c|) * s⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_inv,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
        show s ^ (1 / 2 : ℝ) = Real.sqrt s from (Real.sqrt_eq_rpow s).symm]
    have hs_pow_le : s ^ (-3 / 2 : ℝ) ≤ s ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    calc ‖quadPhaseFactor1D s c +
            ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c)‖
        ≤ ‖quadPhaseFactor1D s c‖ +
            ‖(∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * Real.pi / |c|) * s ^ (-1 / 2 : ℝ) +
            4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ) := by
          rw [h2, hq_eq]; exact add_le_add_right h1 _
      _ ≤ Real.sqrt (2 * Real.pi / |c|) * s ^ (-1 / 2 : ℝ) +
            4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) := by gcongr
      _ = (Real.sqrt (2 * Real.pi / |c|) + 4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) *
            s ^ (-1 / 2 : ℝ) := by ring
  have hdH_int_split : (∫ y : ℝ, deriv H y * ψ y) =
      deriv H 0 * (∫ y : ℝ, g0 y * ψ y) + ∫ y : ℝ, R1 y * ψ y := by
    have hfun : (fun y : ℝ ↦ deriv H y * ψ y) =
        fun y : ℝ ↦ deriv H 0 * (g0 y * ψ y) + R1 y * ψ y := by
      ext y; dsimp only [R1]; ring
    have hint_g0_piece : Integrable (fun y : ℝ ↦ g0 y * ψ y) volume :=
      g0.integrable.norm.mono'
        ((g0.continuous.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [norm_mul, hψ_norm, mul_one])
    have hint_R1_piece : Integrable (fun y : ℝ ↦ R1 y * ψ y) volume :=
      hint_R1.norm.mono'
        ((hR1_cd.continuous.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [norm_mul, hψ_norm, mul_one])
    rw [hfun, integral_add (hint_g0_piece.const_mul _) hint_R1_piece, integral_const_mul]
  have hdH1_int_norm : ‖∫ y : ℝ, deriv H1 y * ψ y‖ ≤ ∫ y : ℝ, ‖deriv H1 y‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_mul, hψ_norm, mul_one]
  let k : ℂ := Complex.I * ((s * c : ℝ) : ℂ)
  have hk_norm : ‖k⁻¹‖ = |c|⁻¹ * s⁻¹ := by
    dsimp only [k]
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hs_pos, mul_inv, mul_comm]
  have hR_int_bound : ‖∫ y : ℝ, R y * ψ y‖ ≤
      (|c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
          4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) +
        |c| ^ (-2 : ℝ) *
          (2 * (1 + schwartzFunctional 4 2 g0) +
            28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
            (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
            ∫ y : ℝ, ‖deriv g0 y‖)) * M * s ^ (-3 / 2 : ℝ) := by
    rw [hibp1, hdH_int_split, hibp2]
    change ‖-k⁻¹ * (deriv H 0 * (∫ y : ℝ, g0 y * ψ y) + -k⁻¹ * ∫ y : ℝ, deriv H1 y * ψ y)‖ ≤ _
    rw [norm_mul, norm_neg, hk_norm]
    have hs_inv_half : s⁻¹ * s ^ (-1 / 2 : ℝ) = s ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos]; norm_num
    have hs_inv_sq : (s⁻¹) ^ 2 ≤ s ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    have h_inner : ‖deriv H 0 * (∫ y : ℝ, g0 y * ψ y) + -k⁻¹ * ∫ y : ℝ, deriv H1 y * ψ y‖ ≤
        M * ((Real.sqrt (2 * Real.pi / |c|) +
            4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * s ^ (-1 / 2 : ℝ)) +
          (|c|⁻¹ * s⁻¹) *
            ((2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖) * M) := by
      calc ‖deriv H 0 * (∫ y : ℝ, g0 y * ψ y) + -k⁻¹ * ∫ y : ℝ, deriv H1 y * ψ y‖
          ≤ ‖deriv H 0‖ * ‖∫ y : ℝ, g0 y * ψ y‖ +
              ‖-k⁻¹‖ * ‖∫ y : ℝ, deriv H1 y * ψ y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
        _ ≤ M * ((Real.sqrt (2 * Real.pi / |c|) +
              4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * s ^ (-1 / 2 : ℝ)) +
            (|c|⁻¹ * s⁻¹) *
              ((2 * (1 + schwartzFunctional 4 2 g0) +
                  28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                  (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                  ∫ y : ℝ, ‖deriv g0 y‖) * M) := by
            rw [norm_neg, hk_norm]
            gcongr
            exact hdH1_int_norm.trans hbound_dH1
    have h_c2 : |c|⁻¹ * |c|⁻¹ = |c| ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hcabs]; norm_num
    calc |c|⁻¹ * s⁻¹ *
            ‖deriv H 0 * (∫ y : ℝ, g0 y * ψ y) + -k⁻¹ * ∫ y : ℝ, deriv H1 y * ψ y‖
        ≤ |c|⁻¹ * s⁻¹ *
            (M * ((Real.sqrt (2 * Real.pi / |c|) +
                4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * s ^ (-1 / 2 : ℝ)) +
              (|c|⁻¹ * s⁻¹) *
                ((2 * (1 + schwartzFunctional 4 2 g0) +
                    28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                    (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                    ∫ y : ℝ, ‖deriv g0 y‖) * M)) := by gcongr
      _ = |c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
              4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * M * (s⁻¹ * s ^ (-1 / 2 : ℝ)) +
            (|c|⁻¹ * |c|⁻¹) *
              (2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖) * M * (s⁻¹ ^ 2) := by ring
      _ ≤ |c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
              4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * M * s ^ (-3 / 2 : ℝ) +
            |c| ^ (-2 : ℝ) *
              (2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖) * M * s ^ (-3 / 2 : ℝ) := by
          rw [hs_inv_half, h_c2]
          have h_c2_nonneg : 0 ≤ |c| ^ (-2 : ℝ) *
              (2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖) * M := by
            have h1 := schwartzFunctional_nonneg 4 2 g0
            have h2 : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
            have h3 : 0 ≤ ∫ y : ℝ, ‖deriv g0 y‖ := integral_nonneg fun _ ↦ norm_nonneg _
            positivity
          gcongr
      _ = (|c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
              4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) +
            |c| ^ (-2 : ℝ) *
              (2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖)) * M * s ^ (-3 / 2 : ℝ) := by ring
  have hmain_split : (∫ y : ℝ, φ y * ψ y) - quadPhaseFactor1D s c * φ 0 =
      φ 0 * ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c) +
        ∫ y : ℝ, R y * ψ y := by
    have hfun : (fun y : ℝ ↦ φ y * ψ y) =
        fun y : ℝ ↦ φ 0 * ((Real.exp (-y ^ 2) : ℂ) * ψ y) + R y * ψ y := by
      ext y; dsimp only [R]
      rw [sub_apply, smul_apply, smul_eq_mul, hg0_app]
      ring
    have hint_g0ψ : Integrable (fun y : ℝ ↦ (Real.exp (-y ^ 2) : ℂ) * ψ y) volume := by
      have heq : (fun y : ℝ ↦ (Real.exp (-y ^ 2) : ℂ) * ψ y) = fun y : ℝ ↦ g0 y * ψ y := by
        ext y; rw [hg0_app]
      rw [heq]
      exact g0.integrable.norm.mono'
        ((g0.continuous.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [norm_mul, hψ_norm, mul_one])
    have hint_Rψ : Integrable (fun y : ℝ ↦ R y * ψ y) volume :=
      R.integrable.norm.mono'
        ((R.continuous.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by rw [norm_mul, hψ_norm, mul_one])
    rw [hfun, integral_add (hint_g0ψ.const_mul _) hint_Rψ, integral_const_mul]
    ring
  rw [hmain_split]
  have hlead_bound : ‖φ 0 * ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c)‖ ≤
      (4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) *
        schwartzFunctional 4 2 φ * s ^ (-3 / 2 : ℝ) := by
    rw [norm_mul]
    calc ‖φ 0‖ * ‖(∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c‖
        ≤ schwartzFunctional 4 2 φ *
            (4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ) * s ^ (-3 / 2 : ℝ)) := by
          gcongr
          exact norm_gaussian_quad_sub_quadPhaseFactor1D_le hs_pos hc
      _ = (4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * schwartzFunctional 4 2 φ *
            s ^ (-3 / 2 : ℝ) := by ring
  calc ‖φ 0 * ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c) +
          ∫ y : ℝ, R y * ψ y‖
      ≤ ‖φ 0 * ((∫ y : ℝ, (Real.exp (-y ^ 2) : ℂ) * ψ y) - quadPhaseFactor1D s c)‖ +
          ‖∫ y : ℝ, R y * ψ y‖ := norm_add_le _ _
    _ ≤ (4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) * schwartzFunctional 4 2 φ * s ^ (-3 / 2 : ℝ) +
          (|c|⁻¹ * (Real.sqrt (2 * Real.pi / |c|) +
              4 * Real.sqrt Real.pi * |c| ^ (-3 / 2 : ℝ)) +
            |c| ^ (-2 : ℝ) *
              (2 * (1 + schwartzFunctional 4 2 g0) +
                28 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) +
                (2 + 26 * (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))) +
                ∫ y : ℝ, ‖deriv g0 y‖)) * M * s ^ (-3 / 2 : ℝ) :=
        add_le_add hlead_bound hR_int_bound
    _ = C_tot * schwartzFunctional 4 2 φ * s ^ (-3 / 2 : ℝ) := by
        dsimp only [C_tot, M]; ring

/-- One-dimensional quadratic stationary phase expansion: for $\varphi \in \mathcal{S}(\mathbb{R})$
and $c \ne 0$,
$$
\int_{\mathbb{R}} \varphi(y) e^{i s \frac{c}{2} y^2}\,dy -
  \left(\frac{2\pi}{s|c|}\right)^{1/2} e^{i\frac{\pi}{4}\mathrm{sgn}(c)} \varphi(0)
= O(s^{-3/2}), \qquad s \to +\infty.
$$ -/
theorem oscillatory1D_quadratic_asymp (φ : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : c ≠ 0) :
    (fun s : ℝ ↦
      (∫ y : ℝ, φ y * Complex.exp (Complex.I * ((s * (c / 2 * y ^ 2) : ℝ) : ℂ))) -
        quadPhaseFactor1D s c * φ 0) =O[atTop]
      (fun s : ℝ ↦ s ^ (-3 / 2 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := oscillatory1D_quadratic_asymp_bound hc
  refine Asymptotics.IsBigO.of_bound (C * schwartzFunctional 4 2 φ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
  exact hC φ hs

end OneDimQuadraticAsymptotics

end Papers.arxiv_2210_17413
