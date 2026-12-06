module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099v2, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11099.DerivativeDynamics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Characteristic Determinant Evolution and Density Blow-Up Mechanics

Section 5.4 characteristic simple-wave determinant ODE (`simpleWaveDet_along_char_hasDerivWithinAt`,
with the sign counterexample `not_simpleWaveDet_ode_positive_sign` for line 766) and
Section 7 characteristic density blow-up (`density_eq_one_sub_div_and_tendsto_iff`,
`density_blowup_along_char_at_first_zero`) for Olga S. Rozanova, *On the behavior of
multidimensional radially symmetric solutions of the repulsive Euler-Poisson equations*
(`arXiv:2201.11099v2`).

## Main declarations

* `simpleWaveDet_along_char_hasDerivWithinAt`, `not_simpleWaveDet_ode_positive_sign`: repair
  and counterexample for `\dot\Delta = -((d + 3) F + r F_r) \Delta` (line 766 sign correction).
* `density_eq_one_sub_div_and_tendsto_iff`, `density_blowup_along_char_at_first_zero`: Section 7
  characteristic blow-up (`v → -∞`, `λ → -∞`, `n → +∞` as `t → t_*⁻`).

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 5.4 determinant ODE
(lines 764–768) and Section 7 density behavior (lines 1057–1067).

## Formalization Notes

* Line 766 omits a minus sign in `\dot\Delta = ((d + 3) F + r F_r) \Delta`; the true evolution is
  `-((d + 3) F + r F_r) \Delta` (`simpleWaveDet_along_char_hasDerivWithinAt`,
  `not_simpleWaveDet_ode_positive_sign`). See `README.md` (`## Formalization Notes`).
-/

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2201_11099

public noncomputable section

/-! ### 1. Section 5.4 Simple-Wave Determinant ODE (`\dot\Delta` Sign Repair) -/

/-- **Section 5.4 simple-wave determinant ODE (line 766 sign repair)**: along any
characteristic `r(t) = charRadiusCurve d G F r₀ t` (`r₀ > 0`, `G 0 r₀ < 1 / d`) of a `C¹` polar
solution `IsPolarColdPlasmaSolOn d I F G`, `Δ(t) = simpleWaveDet I F G t (r t)` satisfies
`HasDerivWithinAt Δ (-(((d + 3) * F t (r t) + r t * derivWithin (F t) (Ici 0) (r t)) * Δ t))`
on `I` at `t`. -/
theorem simpleWaveDet_along_char_hasDerivWithinAt {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I) {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ I) :
    let r := charRadiusCurve d G F r₀
    let Δ := fun s ↦ simpleWaveDet I F G s (r s)
    HasDerivWithinAt Δ
      (-(((d : ℝ) + 3) * F t (r t) + r t * derivWithin (F t) (Ici 0) (r t)) * Δ t) I t := by
  intro r Δ
  let u := fun s ↦ r s * derivWithin (F s) (Ici 0) (r s)
  let v := fun s ↦ r s * derivWithin (G s) (Ici 0) (r s)
  let W := fun s ↦ F s (r s) * (1 - (d : ℝ) * G s (r s)) * u s +
    (F s (r s) ^ 2 + G s (r s)) * v s
  have hr_pos : ∀ s, 0 < r s := fun s ↦ charRadiusCurve_pos d G F hr₀ s
  have hW_eq : ∀ s ∈ I, r s * Δ s = W s := fun s hs ↦ by
    dsimp [Δ, W, u, v]
    rw [simpleWaveDet_eq_of_polarSol hpol hs (hr_pos s).le, simpleWaveInitDet_def]
    ring
  have hΔ_eq : ∀ s ∈ I, Δ s = W s / r s := fun s hs ↦ by
    rw [← hW_eq s hs, mul_div_cancel_left₀ _ (hr_pos s).ne']
  obtain ⟨hud, hvd⟩ := polarSol_uv_hasDerivWithinAt hd hI0 hI_sub hI_conv hI_ud hpol hr₀.le hG₀ ht
  have hsol_c := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := F 0 r₀) hG₀) t
  have hchar : ∀ s ∈ I, G s (r s) = (charTraj d (G 0 r₀) (F 0 r₀) s).1 ∧
      F s (r s) = (charTraj d (G 0 r₀) (F 0 r₀) s).2 :=
    fun s hs ↦ polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol hr₀.le hG₀ hs
  have hFd : HasDerivWithinAt (fun s ↦ F s (r s)) (-F t (r t) ^ 2 - G t (r t)) I t :=
    (hsol_c.2.hasDerivWithinAt.congr (fun s hs ↦ (hchar s hs).2) (hchar t ht).2).congr_deriv
      (by rw [(hchar t ht).1, (hchar t ht).2])
  have hGd : HasDerivWithinAt (fun s ↦ G s (r s))
      (F t (r t) - (d : ℝ) * F t (r t) * G t (r t)) I t :=
    (hsol_c.1.hasDerivWithinAt.congr (fun s hs ↦ (hchar s hs).1) (hchar t ht).1).congr_deriv
      (by rw [(hchar t ht).1, (hchar t ht).2])
  have hrd : HasDerivWithinAt r (F t (r t) * r t) I t :=
    (hchar t ht).2 ▸ (hasDerivAt_charRadiusCurve hd G F hG₀ t).hasDerivWithinAt (s := I)
  have hA : HasDerivWithinAt (fun s ↦ F s (r s) * (1 - (d : ℝ) * G s (r s)))
      ((-F t (r t) ^ 2 - G t (r t)) * (1 - (d : ℝ) * G t (r t)) +
        F t (r t) * (-(d : ℝ) * (F t (r t) - (d : ℝ) * F t (r t) * G t (r t)))) I t :=
    hFd.mul (((hasDerivWithinAt_const t I (1 : ℝ)).fun_sub (hGd.const_mul (d : ℝ))).congr_deriv
      (by ring))
  have hB : HasDerivWithinAt (fun s ↦ F s (r s) ^ 2 + G s (r s))
      (2 * F t (r t) ^ (2 - 1) * (-F t (r t) ^ 2 - G t (r t)) +
        (F t (r t) - (d : ℝ) * F t (r t) * G t (r t))) I t :=
    (hFd.pow 2).add hGd
  have hWd : HasDerivWithinAt W (-(((d : ℝ) + 2) * F t (r t) + u t) * (r t * Δ t)) I t :=
    ((hA.mul hud).add (hB.mul hvd)).congr_deriv (by rw [hW_eq t ht]; dsimp [W]; ring)
  refine ((hWd.div hrd (hr_pos t).ne').congr hΔ_eq (hΔ_eq t ht)).congr_deriv ?_
  rw [← hW_eq t ht]; dsimp [u]; field_simp [(hr_pos t).ne']; ring

/-- **Counterexample to the positive sign in `\dot\Delta` (line 766)**: for `d = 2`, there
exists a `C¹` polar solution `(F, G)` on `[0, t_star)` starting from `IsInitialData 2 F₀ G₀` such
that along `r(t)` starting at `r₀ = 1`, `Δ(t) = simpleWaveDet (Ico 0 t_star) F G t (r t)` does
not satisfy `\dot\Delta(0) = +((d + 3) F + r F_r) \Delta(0)`. -/
theorem not_simpleWaveDet_ode_positive_sign :
    ∃ (t_star : ℝ) (_ : 0 < t_star) (F₀ G₀ : ℝ → ℝ) (F G : ℝ → ℝ → ℝ),
      IsInitialData 2 F₀ G₀ ∧ IsPolarColdPlasmaSolOn 2 (Ico 0 t_star) F G ∧
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      ¬ HasDerivWithinAt (fun s ↦ simpleWaveDet (Ico 0 t_star) F G s
          (charRadiusCurve 2 G F 1 s))
        ((((2 : ℕ) + 3 : ℝ) * F 0 (charRadiusCurve 2 G F 1 0) +
          charRadiusCurve 2 G F 1 0 *
            derivWithin (F 0) (Ici 0) (charRadiusCurve 2 G F 1 0)) *
          simpleWaveDet (Ico 0 t_star) F G 0 (charRadiusCurve 2 G F 1 0))
        (Ico 0 t_star) 0 := by
  let F₀ : ℝ → ℝ := fun _ ↦ 1
  let G₀ : ℝ → ℝ := fun r ↦ -(1 / 4 : ℝ) * Real.exp (-r ^ 2)
  have hr2_exp (r : ℝ) : r ^ 2 * Real.exp (-r ^ 2) ≤ 1 := by
    have h1 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  have hG₀_d (r : ℝ) : HasDerivAt G₀ ((1 / 2 : ℝ) * r * Real.exp (-r ^ 2)) r :=
    (((((hasDerivAt_id r).pow 2).neg).exp).const_mul (-(1 / 4 : ℝ))).congr_deriv (by dsimp; ring)
  have hG₀_c2 : ContDiffOn ℝ 2 G₀ (Ici 0) :=
    (contDiff_const.mul ((contDiff_id.pow 2).neg.exp)).contDiffOn
  have hinit : IsInitialData 2 F₀ G₀ := (isInitialData_def 2 F₀ G₀).mpr
    ⟨contDiff_const.contDiffOn, hG₀_c2, fun r hr ↦ by
      rw [radialDensityProfile_def, radialDivProfile_def,
        (hG₀_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)]
      dsimp [G₀]
      have hpos1 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-r ^ 2) := by positivity
      linarith [hr2_exp r]⟩
  let ψ : ℝ → ℝ → ℝ := fun g τ ↦ (charFlowDeriv 2 g 1 1 0 τ).2
  have hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc (-(1 / 4 : ℝ)) 0 ×ˢ Icc (0 : ℝ) 1) := by
    have heq : EqOn (Function.uncurry ψ) (fun p : ℝ × ℝ ↦ (fderivWithin ℝ
        (fun q : (ℝ × ℝ) × ℝ ↦ charTraj 2 q.1.1 q.1.2 q.2)
        ({p : ℝ × ℝ | p.1 < 1 / ((2 : ℕ) : ℝ)} ×ˢ univ) ((p.1, (1 : ℝ)), p.2)
        (((1 : ℝ), (0 : ℝ)), (0 : ℝ))).2) (Icc (-(1 / 4 : ℝ)) 0 ×ˢ Icc (0 : ℝ) 1) :=
      fun p hp ↦ congrArg Prod.snd (charFlowDeriv_eq_fderivWithin (by decide : 2 ≤ 2)
        (hp.1.2.trans_lt (by norm_num)) 1 0 p.2)
    have hfd : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ
        (fun q : (ℝ × ℝ) × ℝ ↦ charTraj 2 q.1.1 q.1.2 q.2)
        ({p : ℝ × ℝ | p.1 < 1 / ((2 : ℕ) : ℝ)} ×ˢ univ) ((p.1, (1 : ℝ)), p.2))
        (Icc (-(1 / 4 : ℝ)) 0 ×ˢ Icc (0 : ℝ) 1) :=
      ((contDiffOn_charTraj (by decide : 2 ≤ 2)).continuousOn_fderivWithin
        (isOpen_charDom 2).uniqueDiffOn (by simp)).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨hp.1.2.trans_lt (by norm_num), mem_univ _⟩
    exact (continuous_snd.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))).continuous
        |>.comp_continuousOn hfd)).congr heq
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψ_cont
  let B := max B₀ 0; have hB_nn : 0 ≤ B := le_max_right _ _
  let t_star := min (1 : ℝ) (1 / (B + 1))
  have ht_star : 0 < t_star := lt_min zero_lt_one (by positivity)
  have hq_pos : ∀ r₀ > 0, ∀ t ∈ timeInterval (t_star : WithTop ℝ),
      0 < charVarQ 2 G₀ F₀ r₀ t := fun r₀ hr₀ t ht ↦ by
    rw [timeInterval_coe] at ht; rw [charVarQ_def]
    have hG₀_mem : G₀ r₀ ∈ Icc (-(1 / 4 : ℝ)) 0 := by
      have hexp := Real.exp_pos (-r₀ ^ 2)
      have hexp1 : Real.exp (-r₀ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact ⟨by dsimp [G₀]; nlinarith, by dsimp [G₀]; nlinarith⟩
    have hG₀_lt : G₀ r₀ < 1 / ((2 : ℕ) : ℝ) := hG₀_mem.2.trans_lt (by norm_num)
    have hF₀' : derivWithin F₀ (Ici 0) r₀ = 0 :=
      (hasDerivWithinAt_const r₀ (Ici 0) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r₀ hr₀.le)
    have hG₀' : r₀ * derivWithin G₀ (Ici 0) r₀ = (1 / 2 : ℝ) * r₀ ^ 2 * Real.exp (-r₀ ^ 2) := by
      rw [(hG₀_d r₀).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r₀ hr₀.le)]; ring
    have hrg_le : |r₀ * derivWithin G₀ (Ici 0) r₀| ≤ 1 / 2 := by
      rw [hG₀', abs_of_nonneg (by positivity)]; linarith [hr2_exp r₀]
    have hp1_bd : ∀ τ ∈ Icc 0 t, |charVarP1 2 G₀ F₀ r₀ τ| ≤ B := fun τ hτ ↦ by
      have hpair := charVarPair_eq_charFlowDeriv (by decide : 2 ≤ 2) (F₀ := F₀)
        (hG₀_c2.of_le one_le_two) contDiff_const.contDiffOn hr₀ hG₀_lt τ
      have hlin := (fderiv ℝ (fun p : ℝ × ℝ ↦ charTraj 2 p.1 p.2 τ) (G₀ r₀, 1)).map_smul
        (r₀ * derivWithin G₀ (Ici 0) r₀) ((1 : ℝ), (0 : ℝ))
      have hp1_eq : charVarP1 2 G₀ F₀ r₀ τ = (r₀ * derivWithin G₀ (Ici 0) r₀) * ψ (G₀ r₀) τ := by
        have h1 := congrArg Prod.snd hpair
        dsimp [F₀] at h1
        rw [charFlowDeriv_def, hF₀', mul_zero,
          show (r₀ * derivWithin G₀ (Ici 0) r₀, (0 : ℝ)) =
            (r₀ * derivWithin G₀ (Ici 0) r₀) • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, hlin] at h1
        simpa [ψ, charFlowDeriv_def] using h1
      have hψ_bd : |ψ (G₀ r₀) τ| ≤ B := (Real.norm_eq_abs _ ▸ hB₀ (G₀ r₀, τ)
        ⟨hG₀_mem, hτ.1, hτ.2.trans (ht.2.le.trans (min_le_left _ _))⟩).trans (le_max_left _ _)
      rw [hp1_eq, abs_mul]
      exact (mul_le_mul hrg_le hψ_bd (abs_nonneg _) (by positivity)).trans (by linarith [hB_nn])
    have hint_le : |∫ τ in (0 : ℝ)..t, charVarP1 2 G₀ F₀ r₀ τ| ≤ B * t := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) fun τ hτ ↦
        (Real.norm_eq_abs _).trans_le
          (hp1_bd τ (by rw [uIoc_of_le ht.1] at hτ; exact ⟨hτ.1.le, hτ.2⟩))
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hi
    have hBt : B * t < 1 := by
      have h1 : t < 1 / (B + 1) := ht.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1; nlinarith [ht.1]
    linarith [(abs_le.mp hint_le).1]
  obtain ⟨F, G, hpol, _, h0, _, _, _⟩ := reconstruct_polarSol_of_q_pos (by decide : 2 ≤ 2)
    (WithTop.coe_lt_coe.mpr ht_star) hinit ⟨1 / 4, 1, by norm_num, fun r _ ↦
      ⟨by dsimp [G₀]; linarith [Real.exp_pos (-r ^ 2)], by norm_num [F₀]⟩⟩ hq_pos
  rw [timeInterval_coe] at hpol
  refine ⟨t_star, ht_star, F₀, G₀, F, G, hinit, hpol, h0, fun hbad ↦ ?_⟩
  have hgood := simpleWaveDet_along_char_hasDerivWithinAt (by decide : 2 ≤ 2)
    (left_mem_Ico.mpr ht_star) Ico_subset_Ici_self (convex_Ico 0 t_star)
    (uniqueDiffOn_Ico 0 t_star) hpol (by norm_num : (0 : ℝ) < 1)
    (by rw [(h0 1 zero_le_one).2]; dsimp [G₀]; linarith [Real.exp_pos (-1 : ℝ)])
    (left_mem_Ico.mpr ht_star)
  have hdeq :=
    (hgood.derivWithin (uniqueDiffOn_Ico 0 t_star 0 (left_mem_Ico.mpr ht_star))).symm.trans
      (hbad.derivWithin (uniqueDiffOn_Ico 0 t_star 0 (left_mem_Ico.mpr ht_star)))
  rw [charRadiusCurve_zero] at hdeq
  have hF01 : F 0 1 = 1 := (h0 1 zero_le_one).1
  have hG01 : G 0 1 = -(1 / 4 : ℝ) * Real.exp (-1) := by
    rw [(h0 1 zero_le_one).2]; dsimp [G₀]; norm_num
  have hFr01 : derivWithin (F 0) (Ici 0) 1 = 0 := by
    rw [derivWithin_congr (fun ρ hρ ↦ (h0 ρ hρ).1) (h0 1 zero_le_one).1]
    exact (hasDerivWithinAt_const 1 (Ici 0) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 1 zero_le_one)
  have hGr01 : derivWithin (G 0) (Ici 0) 1 = (1 / 2 : ℝ) * Real.exp (-1) := by
    rw [derivWithin_congr (fun ρ hρ ↦ (h0 ρ hρ).2) (h0 1 zero_le_one).2]
    simpa using (hG₀_d 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 1 zero_le_one)
  have hΔ0 : simpleWaveDet (Ico 0 t_star) F G 0 1 =
      (1 - (1 / 4 : ℝ) * Real.exp (-1)) * ((1 / 2 : ℝ) * Real.exp (-1)) := by
    rw [simpleWaveDet_eq_of_polarSol hpol (left_mem_Ico.mpr ht_star) zero_le_one,
      simpleWaveInitDet_def, hF01, hG01, hFr01, hGr01]
    ring
  have hexp_ne : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hΔ0_pos : 0 < simpleWaveDet (Ico 0 t_star) F G 0 1 := by
    rw [hΔ0]; exact mul_pos (by linarith) (mul_pos (by norm_num) (Real.exp_pos _))
  rw [hF01, hFr01] at hdeq; norm_num at hdeq; linarith

/-! ### 2. Section 7 Density Blow-Up Mechanics (`n → +∞` as `t → t_*⁻`) -/

/-- **Section 7 equivalence** (`Radial_EP_5.tex`, lines 1061–1062): along any characteristic curve
with bounded electric component `G`, `n = 1 - λ` (`λ = v + d G`), so `n → +∞ ↔ λ → -∞ ↔ v → -∞`. -/
theorem density_eq_one_sub_div_and_tendsto_iff {d : ℕ} {t_star : ℝ} {G v : ℝ → ℝ}
    (hG_bdd : ∃ M : ℝ, ∀ t, |G t| ≤ M) :
    let lam := fun t ↦ v t + (d : ℝ) * G t
    let n := fun t ↦ 1 - lam t
    (∀ t, n t = 1 - (v t + (d : ℝ) * G t)) ∧
    ((Tendsto n (𝓝[<] t_star) atTop ↔ Tendsto lam (𝓝[<] t_star) atBot) ∧
      (Tendsto lam (𝓝[<] t_star) atBot ↔ Tendsto v (𝓝[<] t_star) atBot)) := by
  intro lam n; obtain ⟨M, hM⟩ := hG_bdd
  refine ⟨fun _ ↦ rfl, ⟨?_, ?_⟩⟩
  · constructor <;> intro h
    · simpa [lam, n, sub_eq_neg_add] using
        (tendsto_neg_atTop_atBot.comp h).atBot_add (tendsto_const_nhds (x := (1 : ℝ)))
    · simpa [n, sub_eq_neg_add] using
        (tendsto_neg_atBot_atTop.comp h).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  · constructor <;> intro h
    · refine tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [tendsto_atBot.mp h (B - (d : ℝ) * M)] with t ht
      have hGt := (abs_le.mp (hM t)).1
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp [lam] at ht; nlinarith
    · refine tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [tendsto_atBot.mp h (B - (d : ℝ) * M)] with t ht
      have hGt := (abs_le.mp (hM t)).2
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp [lam]; nlinarith

/-- **Section 7 characteristic blow-up of `v`, `λ = div E`, and density `n = 1 - λ`**
(`Radial_EP_5.tex`, lines 1057–1067): if `q(t) = charVarQ d G₀ F₀ r₀ t` is positive on
`[0, t_star)` and vanishes at `t_star > 0`, then `p₂(t_star) < 0`, so `v = p₂ / q → -∞`,
`λ = v + d G → -∞`, and `n = 1 - λ → +∞` as `t → t_star⁻`, matching any `C¹` polar solution on
`[0, t_star)`. -/
theorem density_blowup_along_char_at_first_zero {d : ℕ} (hd : 2 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (Ici 0)) (hG₀ : ContDiffOn ℝ 1 G₀ (Ici 0))
    (hn₀ : ∀ r ≥ 0, 0 < radialDensityProfile d G₀ r) {r₀ t_star : ℝ} (hr₀ : 0 < r₀)
    (ht_star : 0 < t_star) (hq_pos : ∀ t ∈ Ico 0 t_star, 0 < charVarQ d G₀ F₀ r₀ t)
    (hq_zero : charVarQ d G₀ F₀ r₀ t_star = 0) :
    let c := charTraj d (G₀ r₀) (F₀ r₀)
    let q := charVarQ d G₀ F₀ r₀
    let p₂ := charVarP2 d G₀ F₀ r₀
    let v := fun t ↦ p₂ t / q t
    let lam := fun t ↦ v t + (d : ℝ) * (c t).1
    let n_char := fun t ↦ 1 - lam t
    p₂ t_star < 0 ∧
    Tendsto v (𝓝[<] t_star) atBot ∧
    Tendsto lam (𝓝[<] t_star) atBot ∧
    Tendsto n_char (𝓝[<] t_star) atTop ∧
    (∀ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ico 0 t_star) F G →
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) →
      let r := charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀
      (∀ t ∈ Ico 0 t_star, r t * derivWithin (G t) (Ici 0) (r t) = v t ∧
        radialDivProfile d (G t) (r t) = lam t ∧
        radialDensityProfile d (G t) (r t) = n_char t) ∧
      Tendsto (fun t ↦ r t * derivWithin (G t) (Ici 0) (r t)) (𝓝[<] t_star) atBot ∧
      Tendsto (fun t ↦ radialDivProfile d (G t) (r t)) (𝓝[<] t_star) atBot ∧
      Tendsto (fun t ↦ radialDensityProfile d (G t) (r t)) (𝓝[<] t_star) atTop) := by
  intro c q p₂ v lam n_char
  have hG₀_lt : G₀ r₀ < 1 / (d : ℝ) := lt_inv_dim_of_pos_density_profile (by omega) hG₀
    (fun r hr ↦ by rw [← radialDivProfile_def, ← radialDensityProfile_def]; exact hn₀ r hr)
    r₀ hr₀.le
  have hmatr := hasDerivAt_charVar_matr hd hG₀ hF₀ hr₀ hG₀_lt
  have hsol_c := isCharSol_charTraj hd (F₀ := F₀ r₀) hG₀_lt
  let N : ℝ → ℝ := fun τ ↦ (1 - (d : ℝ) * (c τ).1) * q τ - p₂ τ
  have hN_exp := charRadius_eq_exp convex_univ (fun τ _ ↦ (by
    have hc := (isCharSol_iff d _ _).mp hsol_c τ
    exact ((((hasDerivAt_const τ (1 : ℝ)).sub (hc.1.const_mul (d : ℝ))).mul
      (hmatr τ).2.2.2.1).sub (hmatr τ).2.2.2.2.2).congr_deriv (by dsimp [N, c]; ring) :
      HasDerivAt N (-(d : ℝ) * (c τ).2 * N τ) τ).hasDerivWithinAt)
    (continuous_const.mul hsol_c.continuous_F).continuousOn (mem_univ 0) (mem_univ t_star)
  have hN0_pos : 0 < N 0 := by
    dsimp [N, c, q, p₂]; rw [charTraj_zero]; dsimp only
    rw [(hmatr 0).1, (hmatr 0).2.2.1]
    have h0 := hn₀ r₀ hr₀.le
    rw [radialDensityProfile_def, radialDivProfile_def] at h0
    linarith
  have hN_pos : 0 < N t_star := by rw [hN_exp]; exact mul_pos hN0_pos (Real.exp_pos _)
  have hp2_neg : p₂ t_star < 0 := by
    have hNt : N t_star = -p₂ t_star := by dsimp [N, q]; rw [hq_zero, mul_zero, zero_sub]
    linarith
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun t ↦ (hmatr t).2.2.2.1.continuousAt
  have hq_gt : Tendsto q (𝓝[<] t_star) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [q, hq_zero] using
      (hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto q (𝓝[<] t_star) (𝓝 (q t_star))),
      eventually_of_mem (Ioo_mem_nhdsLT ht_star) fun t ht ↦ hq_pos t ⟨ht.1.le, ht.2⟩⟩
  have hinv_top : Tendsto (fun t ↦ (q t)⁻¹) (𝓝[<] t_star) atTop :=
    tendsto_inv_nhdsGT_zero.comp hq_gt
  have hp2_cont : Continuous p₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hmatr t).2.2.2.2.2.continuousAt
  have hneg_p2 : Tendsto (fun t ↦ -p₂ t) (𝓝[<] t_star) (𝓝 (-p₂ t_star)) :=
    (hp2_cont.neg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hv_bot : Tendsto v (𝓝[<] t_star) atBot := by
    have hprod : Tendsto (fun t ↦ (-p₂ t) * (q t)⁻¹) (𝓝[<] t_star) atTop :=
      hneg_p2.pos_mul_atTop (neg_pos.mpr hp2_neg) hinv_top
    simpa [v, div_eq_mul_inv, Function.comp_def] using tendsto_neg_atTop_atBot.comp hprod
  have hc1_lim : Tendsto (fun t ↦ (d : ℝ) * (c t).1) (𝓝[<] t_star)
      (𝓝 ((d : ℝ) * (c t_star).1)) :=
    ((continuous_const.mul hsol_c.continuous_G).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hlam_bot : Tendsto lam (𝓝[<] t_star) atBot := hv_bot.atBot_add hc1_lim
  have hn_top : Tendsto n_char (𝓝[<] t_star) atTop := by
    simpa [n_char, sub_eq_neg_add] using
      (tendsto_neg_atBot_atTop.comp hlam_bot).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨hp2_neg, hv_bot, hlam_bot, hn_top, fun F G hpol h0 ↦ ?_⟩
  intro r
  have hmatch : ∀ t ∈ Ico 0 t_star, r t * derivWithin (G t) (Ici 0) (r t) = v t ∧
      radialDivProfile d (G t) (r t) = lam t ∧
      radialDensityProfile d (G t) (r t) = n_char t := fun t ht ↦ by
    have hjac := (polarSol_radon_jacobian_eq hd (left_mem_Ico.mpr ht_star) Ico_subset_Ici_self
      (convex_Ico 0 t_star) (uniqueDiffOn_Ico 0 t_star) hpol hr₀
      (by rw [(h0 r₀ hr₀.le).2]; exact hG₀_lt)).2 t ht
    have hchar := polarSol_eq_charTraj_along_char hd (left_mem_Ico.mpr ht_star) Ico_subset_Ici_self
      (convex_Ico 0 t_star) (uniqueDiffOn_Ico 0 t_star) hpol hr₀.le
      (by rw [(h0 r₀ hr₀.le).2]; exact hG₀_lt) ht
    have hr_eq : charRadiusCurve d G F r₀ t = r t := by
      simp [r, charRadiusCurve_def, (h0 r₀ hr₀.le).1, (h0 r₀ hr₀.le).2]
    have hev : (fun ρ ↦ charTraj d (G 0 ρ) (F 0 ρ) t) =ᶠ[𝓝 r₀]
        fun ρ ↦ charTraj d (G₀ ρ) (F₀ ρ) t := by
      filter_upwards [Ioi_mem_nhds hr₀] with ρ hρ; rw [(h0 ρ hρ.le).2, (h0 ρ hρ.le).1]
    have hp2_eq : charVarP2 d (G 0) (F 0) r₀ t = p₂ t := by
      dsimp [p₂]; rw [charVarP2_def, charVarP2_def]; congr 1
      exact (hev.fun_comp Prod.fst).deriv_eq
    have hq_eq : charVarQ d (G 0) (F 0) r₀ t = q t :=
      charVarQ_congr hr₀ (fun ρ hρ ↦ (h0 ρ hρ).2) (fun ρ hρ ↦ (h0 ρ hρ).1) t
    have hv_t : r t * derivWithin (G t) (Ici 0) (r t) = v t := by
      have hG_eq := hjac.2.1; rw [hr_eq, hq_eq, hp2_eq] at hG_eq
      exact eq_div_of_mul_eq (hq_pos t ht).ne' ((mul_comm _ (q t)).trans hG_eq)
    have hGt_eq : G t (r t) = (c t).1 := by
      rw [← hr_eq, hchar.1]; dsimp [c]; rw [(h0 r₀ hr₀.le).1, (h0 r₀ hr₀.le).2]
    have hlam_t : radialDivProfile d (G t) (r t) = lam t := by
      rw [radialDivProfile_def, hv_t, hGt_eq]; dsimp [lam]; ring
    exact ⟨hv_t, hlam_t, by rw [radialDensityProfile_def, hlam_t]⟩
  refine ⟨hmatch,
    hv_bot.congr' (eventually_of_mem (Ioo_mem_nhdsLT ht_star) fun t ht ↦
      (hmatch t ⟨ht.1.le, ht.2⟩).1.symm),
    hlam_bot.congr' (eventually_of_mem (Ioo_mem_nhdsLT ht_star) fun t ht ↦
      (hmatch t ⟨ht.1.le, ht.2⟩).2.1.symm),
    hn_top.congr' (eventually_of_mem (Ioo_mem_nhdsLT ht_star) fun t ht ↦
      (hmatch t ⟨ht.1.le, ht.2⟩).2.2.symm)⟩

end

end Papers.arxiv_2201_11099
