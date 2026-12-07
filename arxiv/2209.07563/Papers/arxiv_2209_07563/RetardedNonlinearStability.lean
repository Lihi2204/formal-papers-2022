module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Pell, Samantha Brozak, Tin Phan,
   Fuqing Wu, Yang Kuang, "The emergence of a virus variant: dynamics of a competition model
   with cross-immunity time-delay validated by wastewater surveillance data for COVID-19",
   arXiv:2209.07563 (v2), https://arxiv.org/abs/2209.07563v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07563.EquilibriaLocalStability
public import Papers.arxiv_2209_07563.WellPosedness

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Nonlinear Retarded Local Stability, Instability, and Delay Invariance

Nonlinear Lyapunov stability, local asymptotic stability
(`IsRetardedLocallyAsymptoticallyStable`), instability (`¬ IsRetardedLyapunovStable`), and
delay-invariance equivalences in the uniform history norm `ODE.historySupNorm τ` for all
cross-immunity delays `τ ≥ 0` at the steady states $E_0$, $E_1$, and $E_2$ of Section 2.2 of
Pell, Brozak, Phan, Wu, and Kuang (`arXiv:2209.07563v2`) under standard Lean axioms.

## Main declarations

* Retarded equilibrium invariance & nonlinear instability:
  `Papers.arxiv_2209_07563.competitionRetardedField_const_eq_zero_iff`,
  `Papers.arxiv_2209_07563.not_isRetardedLyapunovStable_diseaseFreeEq`,
  `Papers.arxiv_2209_07563.not_isRetardedLyapunovStable_strainOneEq`,
  `Papers.arxiv_2209_07563.not_isRetardedLyapunovStable_strainTwoEq`.
* Nonlinear retarded Lyapunov & local asymptotic stability for all `τ ≥ 0`:
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_diseaseFreeEq`,
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_strainOneEq`,
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_strainTwoEq`.
* Nonlinear harmless-delay invariance equivalences:
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_diseaseFreeEq_delay_iff`,
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_strainOneEq_delay_iff`,
  `Papers.arxiv_2209_07563.isRetardedLocallyAsymptoticallyStable_strainTwoEq_delay_iff`.

## Source correspondence

* `Draft6.tex` (`arXiv:2209.07563v2`), Section 2.2:
  Propositions 4, 6, 8 (`\label{LAS E0}`, L375–585) and
  Proposition 9 (L586–594, harmless delay for all $\tau \ge 0$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07563

open Filter Matrix Metric ODE Set Topology

variable {a d β₁ β₂ γ₁ γ₂ d₁ d₂ : ℝ}

/-! ### 1. Retarded Equilibrium Bridge and Triangular Damping Helpers -/

/-- A constant history `fun _ ↦ xStar` is a steady state of `competitionRetardedField` if and
only if `IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar`. -/
theorem competitionRetardedField_const_eq_zero_iff (a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ : ℝ)
    (xStar : Fin 4 → ℝ) :
    competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (fun _ ↦ xStar) = 0 ↔
      IsEquilibriumPoint a d β₁ β₂ γ₁ γ₂ d₁ d₂ xStar := by
  rw [competitionRetardedField_apply, isEquilibriumPoint_iff]

private lemma global_sol_coord_hasDerivWithinAt {φ x : ℝ → (Fin 4 → ℝ)} {τ : ℝ}
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ x u i)
      (competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ (x t) (x (t - τ)) i) (Ici 0) t := by
  have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivWithinAt t (hx.hasDerivWithinAt t ht)
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, competitionRetardedField_apply,
    historySegment_apply, add_zero, ← sub_eq_add_neg] using hd

private lemma continuousOn_coord_Ici {τ : ℝ} {φ x : ℝ → (Fin 4 → ℝ)}
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (i : Fin 4) : ContinuousOn (fun u ↦ x u i) (Ici (-τ)) :=
  (continuous_apply i).comp_continuousOn hx.continuousOn

private lemma abs_add_le_of_sub_le {z c R : ℝ} (h : |z - c| ≤ R) (hc : 0 ≤ c) :
    |z| ≤ c + R := by
  rw [← sub_add_cancel z c]; linarith [abs_add_le (z - c) c, abs_of_nonneg hc]

private lemma coord_sub_le_of_norm_le {x xStar : Fin 4 → ℝ} {R : ℝ}
    (h : ‖x - xStar‖ ≤ R) (i : Fin 4) : |x i - xStar i| ≤ R := by
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (x - xStar) i).trans h

private lemma pi_norm_le_half_of_coord_le {x xStar : Fin 4 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0 - xStar 0| ≤ r / 2) (h1 : |x 1 - xStar 1| ≤ r / 2)
    (h2 : |x 2 - xStar 2| ≤ r / 2) (h3 : |x 3 - xStar 3| ≤ r / 2) :
    ‖x - xStar‖ ≤ r / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  fin_cases i <;> simp only [Real.norm_eq_abs, Pi.sub_apply] <;>
    first | exact h0 | exact h1 | exact h2 | exact h3

private lemma delayed_sub_le_Icc {τ δ M T : ℝ} {x : ℝ → Fin 4 → ℝ} {xStar : Fin 4 → ℝ}
    {i : Fin 4} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (hinit : ∀ θ ∈ Icc (-τ) 0, |x θ i - xStar i| ≤ δ)
    (hbd : ∀ s ∈ Icc 0 T, |x s i - xStar i| ≤ M * δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |x (s - τ) i - xStar i| ≤ M * δ := by
  rcases le_or_gt (s - τ) 0 with hle | hgt
  · exact (hinit (s - τ) ⟨by linarith [hs.1], hle⟩).trans (le_mul_of_one_le_left hδ hM)
  · exact hbd (s - τ) ⟨hgt.le, by linarith [hs.2, hτ]⟩

private lemma exp_decay_le_init_Icc {μ : ℝ} (hμ : 0 < μ) {u : ℝ → ℝ} {δ T : ℝ}
    (h0 : |u 0| ≤ δ) (hbd : ∀ t ∈ Icc 0 T, |u t| ≤ |u 0| * Real.exp (-μ * t))
    {s : ℝ} (hs : s ∈ Icc 0 T) : |u s| ≤ δ :=
  (hbd s hs).trans ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hμ.le]))).trans h0)

private lemma retarded_delta_mem {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) :
    r / (2 * C) ∈ Ioo 0 r :=
  ⟨by positivity,
    (div_le_div_of_nonneg_left hr.le two_pos (by linarith)).trans_lt (half_lt_self hr)⟩

private lemma retarded_init_props {τ δ : ℝ} {φ x : ℝ → Fin 4 → ℝ} {xStar : Fin 4 → ℝ}
    (hτ : 0 ≤ τ) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hx : IsGlobalRetardedSol τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) φ x)
    (hinit : historySupNorm τ (φ - fun _ ↦ xStar) < δ) :
    ContinuousOn x (Ici 0) ∧ (∀ i : Fin 4, ContinuousOn (fun u ↦ x u i) (Ici 0)) ∧
      (∀ θ ∈ Icc (-τ) 0, ∀ i : Fin 4, |x θ i - xStar i| < δ) ∧ ‖x 0 - xStar‖ < δ := by
  have hsub := Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)
  refine ⟨hx.continuousOn.mono hsub, fun i ↦ (continuousOn_coord_Ici hx i).mono hsub,
    fun θ hθ i ↦ ?_, ?_⟩
  · rw [hx.eqOn hθ]
    have hle : |φ θ i - xStar i| ≤ ‖φ θ - xStar‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (φ θ - xStar) i
    exact (hle.trans (norm_apply_le_historySupNorm (hφ.sub continuousOn_const) hθ)).trans_lt hinit
  · rw [hx.apply_zero hτ]
    exact (norm_apply_le_historySupNorm (hφ.sub continuousOn_const)
      ⟨neg_nonpos.mpr hτ, le_rfl⟩).trans_lt hinit

/-- Varying-rate scalar linear damping bound on `[0, T]` with `q(t) ≥ μ > 0`. -/
private lemma abs_le_of_ge_damped_forcing_Icc {μ M r0 : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    {q r f : ℝ → ℝ} (hq_cont : ContinuousOn q (Ici 0)) (hr_cont : ContinuousOn r (Ici 0))
    (hr_deriv : ∀ t ≥ 0, HasDerivWithinAt r (-(q t) * r t + f t) (Ici t) t)
    {T : ℝ} (hT : 0 ≤ T) (hq_ge : ∀ t ∈ Icc 0 T, μ ≤ q t)
    (hr0 : |r 0| ≤ r0) (hf_le : ∀ t ∈ Icc 0 T, |f t| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |r t| ≤ max r0 (M / μ) ∧ |r t| ≤ r0 * Real.exp (-μ * t) + M / μ := by
  have hr0_nn : 0 ≤ r0 := (abs_nonneg _).trans hr0
  let B : ℝ := M / μ; have hB_nn : 0 ≤ B := div_nonneg hM hμ.le
  let Q : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, q s
  have hq_int : IntervalIntegrable q MeasureTheory.volume 0 T :=
    (hq_cont.mono (uIcc_of_le hT ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hQ_cont : ContinuousOn Q (Icc 0 T) := by
    simpa only [Q, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  have hQ_deriv : ∀ u ∈ Ico 0 T, HasDerivWithinAt Q (q u) (Ici u) u := fun u hu ↦ by
    have : Fact (u ∈ Icc 0 T) := ⟨⟨hu.1, hu.2.le⟩⟩
    have hd : HasDerivWithinAt Q (q u) (Icc 0 T) u :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hq_int.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2.le))
        ((hq_cont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Icc u)
        ((hq_cont.mono Icc_subset_Ici_self) u ⟨hu.1, hu.2.le⟩)
    exact hd.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hu.2, fun z hz ↦ ⟨hu.1.trans hz.2, hz.1.le⟩⟩)
  have hQt : μ * t ≤ Q t := by
    have hmono := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
      (hq_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
      fun s hs ↦ hq_ge s ⟨hs.1, hs.2.trans ht.2⟩
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have hbound (sgn : ℝ) (hsgn : |sgn| = 1) :
      sgn * r t ≤ max r0 B ∧ sgn * r t ≤ r0 * Real.exp (-μ * t) + B := by
    let W : ℝ → ℝ := fun u ↦ (sgn * r u - B) * Real.exp (Q u)
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := W)
      (V' := fun u ↦ (sgn * f u - q u * B) * Real.exp (Q u)) (a := 0) (b := T) (lam := 0)
      (((continuousOn_const.mul (hr_cont.mono Icc_subset_Ici_self)).sub continuousOn_const).mul
        (Real.continuous_exp.comp_continuousOn hQ_cont))
      (fun u hu ↦ ((((hr_deriv u hu.1).const_mul sgn).sub_const B).mul
        (hQ_deriv u hu).exp).congr_deriv (by ring))
      (fun u hu ↦ by
        simp only [zero_mul, neg_zero]
        have hf_u : sgn * f u ≤ M := by
          have h := le_abs_self (sgn * f u); rw [abs_mul, hsgn, one_mul] at h
          exact h.trans (hf_le u ⟨hu.1, hu.2.le⟩)
        have hqB : M ≤ q u * B :=
          (mul_div_cancel₀ M hμ.ne').symm.trans_le
            (mul_le_mul_of_nonneg_right (hq_ge u ⟨hu.1, hu.2.le⟩) hB_nn)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) ht
    have hW0 : W 0 = sgn * r 0 - B := by simp [W, Q]
    have hWt : W t * Real.exp (-Q t) = sgn * r t - B := by
      dsimp [W]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, hW0] at hle
    have heQ_pos : 0 < Real.exp (-Q t) := Real.exp_pos _
    have hsr0 : sgn * r 0 ≤ r0 := by
      have h := le_abs_self (sgn * r 0); rw [abs_mul, hsgn, one_mul] at h; exact h.trans hr0
    have hsr_sub : sgn * r t ≤ (r0 - B) * Real.exp (-Q t) + B := by
      have h1 := mul_le_mul_of_nonneg_right (hle.trans (sub_le_sub_right hsr0 B)) heQ_pos.le
      have h2 := mul_le_mul_of_nonneg_right hle heQ_pos.le; rw [hWt] at h2; linarith
    have heQ_le : Real.exp (-Q t) ≤ Real.exp (-μ * t) := Real.exp_le_exp.mpr (by linarith)
    have hexp_le1 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    rcases le_total r0 B with hrb | hbr
    · have h0 : (r0 - B) * Real.exp (-Q t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrb) heQ_pos.le
      exact ⟨by linarith [le_max_right r0 B],
        by linarith [mul_nonneg hr0_nn (Real.exp_pos (-μ * t)).le]⟩
    · have h1 : (r0 - B) * Real.exp (-Q t) ≤ (r0 - B) * Real.exp (-μ * t) :=
        mul_le_mul_of_nonneg_left heQ_le (sub_nonneg.mpr hbr)
      have h2 : (r0 - B) * Real.exp (-μ * t) ≤ r0 - B :=
        mul_le_of_le_one_right (sub_nonneg.mpr hbr) hexp_le1
      exact ⟨by linarith [le_max_left r0 B],
        by linarith [mul_nonneg hB_nn (Real.exp_pos (-μ * t)).le]⟩
  exact ⟨abs_le.mpr ⟨by linarith [(hbound (-1) (by norm_num)).1],
      by simpa only [one_mul] using (hbound 1 (by norm_num)).1⟩,
    abs_le.mpr ⟨by linarith [(hbound (-1) (by norm_num)).2],
      by simpa only [one_mul] using (hbound 1 (by norm_num)).2⟩⟩

private lemma abs_le_max_one_div_of_ge_damped {μ K δ r0 : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) {q r f : ℝ → ℝ} (hq_cont : ContinuousOn q (Ici 0))
    (hr_cont : ContinuousOn r (Ici 0))
    (hr_deriv : ∀ t ≥ 0, HasDerivWithinAt r (-(q t) * r t + f t) (Ici t) t)
    {T : ℝ} (hT : 0 ≤ T) (hq_ge : ∀ t ∈ Icc 0 T, μ ≤ q t) (hr0 : |r 0| ≤ δ)
    (hf_le : ∀ t ∈ Icc 0 T, |f t| ≤ K * δ) (hC : r0 = max 1 (K / μ))
    {t : ℝ} (ht : t ∈ Icc 0 T) : |r t| ≤ r0 * δ := by
  have hbd := (abs_le_of_ge_damped_forcing_Icc hμ (mul_nonneg hK hδ) hq_cont hr_cont hr_deriv
    hT hq_ge hr0 hf_le ht).1
  rwa [hC, max_mul_of_nonneg 1 (K / μ) hδ, one_mul, show K / μ * δ = (K * δ) / μ by ring]

private lemma tendsto_zero_of_ge_damped_forcing {μ : ℝ} (hμ : 0 < μ)
    {q r f : ℝ → ℝ} (hq_cont : ContinuousOn q (Ici 0)) (hr_cont : ContinuousOn r (Ici 0))
    (hr_deriv : ∀ t ≥ 0, HasDerivWithinAt r (-(q t) * r t + f t) (Ici t) t)
    (hq_ge : ∀ t ≥ 0, μ ≤ q t) (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hf_lim (μ * (ε / 4)) (by positivity)
  let T₀ : ℝ := max T₁ 0; have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
  have hshift_c : ContinuousOn (fun u : ℝ ↦ T₀ + u) (Ici 0) :=
    continuousOn_const.add continuousOn_id
  have hqs_c : ContinuousOn (fun u ↦ q (T₀ + u)) (Ici 0) :=
    hq_cont.comp hshift_c fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith
  have hrs_c : ContinuousOn (fun u ↦ r (T₀ + u)) (Ici 0) :=
    hr_cont.comp hshift_c fun u hu ↦ by simp only [mem_Ici] at hu ⊢; linarith
  have hrs_d : ∀ u ≥ 0, HasDerivWithinAt (fun v ↦ r (T₀ + v))
      (-(q (T₀ + u)) * r (T₀ + u) + f (T₀ + u)) (Ici u) u := fun u hu ↦ by
    simpa only [Function.comp_def, mul_one] using (hr_deriv (T₀ + u) (by linarith)).comp u
      (((hasDerivAt_id u).const_add T₀).hasDerivWithinAt (s := Ici u))
      (fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith)
  have hexp_lim : Tendsto (fun u : ℝ ↦ |r T₀| * Real.exp (-μ * u)) atTop (𝓝 0) := by
    have h1 :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
    simpa only [Function.comp_def, id_eq, mul_zero] using h1.const_mul |r T₀|
  obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨T₀ + max U 0, fun t ht ↦ ?_⟩
  let u : ℝ := t - T₀; have hu_nn : 0 ≤ u := by dsimp [u]; linarith [le_max_right U 0]
  have hbd := (abs_le_of_ge_damped_forcing_Icc hμ (M := μ * (ε / 4)) (by positivity)
    hqs_c hrs_c hrs_d hu_nn (fun s hs ↦ hq_ge (T₀ + s) (by linarith [hs.1]))
    (r0 := |r T₀|) (by simp) (fun s hs ↦ by
      simpa [Real.dist_eq] using (hT₁ (T₀ + s) ((le_max_left _ _).trans (by linarith [hs.1]))).le)
    ⟨hu_nn, le_rfl⟩).2
  have hexp_u : |r T₀| * Real.exp (-μ * u) < ε / 2 := by
    have h := hU u (by dsimp [u]; linarith [le_max_left U 0])
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at h
  have hconst_u : μ * (ε / 4) / μ = ε / 4 := mul_div_cancel_left₀ (ε / 4) hμ.ne'
  rw [Real.dist_eq, sub_zero, show r t = r (T₀ + u) by dsimp [u]; ring_nf]; linarith

private lemma abs_le_exp_of_mul_deriv {g r : ℝ → ℝ} {T μ : ℝ}
    (hg_cont : ContinuousOn g (Ici 0))
    (hr_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt r (g s * r s) (Ici 0) s)
    (hg_le : ∀ s ∈ Icc 0 T, g s ≤ -μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |r t| ≤ |r 0| * Real.exp (-μ * t) := by
  have hsol : r t = Real.exp (∫ s in (0 : ℝ)..t, g s) * r 0 :=
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont
      (fun s hs ↦ by simpa only [smul_eq_mul] using hr_deriv s hs) self_mem_Ici ht.1
  rw [hsol, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (hg_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Ici_self)).intervalIntegrable
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on ht.1 hg_int intervalIntegrable_const
      (g := fun _ ↦ -μ) fun s hs ↦ hg_le s ⟨hs.1, hs.2.trans ht.2⟩

private lemma norm_lt_of_Icc_half_barrier {x : ℝ → Fin 4 → ℝ} {xStar : Fin 4 → ℝ} {r : ℝ}
    (hr : 0 < r) (hx_cont : ContinuousOn x (Ici 0)) (hx0 : ‖x 0 - xStar‖ < r)
    (hIcc : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖x s - xStar‖ ≤ r) → ‖x T - xStar‖ ≤ r / 2) :
    ∀ t ≥ 0, ‖x t - xStar‖ < r := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Ici 0 | r ≤ ‖x s - xStar‖}
  have hnorm_c : ContinuousOn (fun s ↦ ‖x s - xStar‖) (Ici 0) :=
    (hx_cont.sub continuousOn_const).norm
  have hmem : sInf S ∈ S :=
    (hnorm_c.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem ⟨t, ht, hnot⟩
      ⟨0, fun _ hs ↦ hs.1⟩
  have hT_pos : 0 < sInf S := lt_of_le_of_ne hmem.1 fun h0 ↦ by linarith [h0 ▸ hmem.2, hx0]
  have hsub : ∀ s ∈ Icc 0 (sInf S), ‖x s - xStar‖ ≤ r := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · refine le_of_tendsto ((hnorm_c (sInf S) hmem.1).mono_left <| nhdsWithin_le_iff.mpr <|
        mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun u hu ↦ hu.1.le) ?_
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with u hu
      by_contra hge; push Not at hge
      exact (not_le_of_gt hu.2) (csInf_le ⟨0, fun _ hr' ↦ hr'.1⟩ ⟨hu.1.le, hge.le⟩)
    · by_contra hge; push Not at hge
      exact (not_le_of_gt hlt) (csInf_le ⟨0, fun _ hr' ↦ hr'.1⟩ ⟨hs.1, hge.le⟩)
  linarith [hIcc hmem.1 hsub, hmem.2]

private lemma euclidean_fin2_hurwitz_lyapunov_bound
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHurwitzStable) :
    let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      e.toContinuousLinearMap.comp
        ((M.mulVecLin.toContinuousLinearMap).comp e.symm.toContinuousLinearMap)
    ∃ (c₁ c₂ cb κ μ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < cb ∧ 0 < κ ∧ 0 < μ ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), c₁ * ‖z‖ ^ 2 ≤ B.lyapunovQuadratic z ∧
        B.lyapunovQuadratic z ≤ c₂ * ‖z‖ ^ 2) ∧
      (∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2), |B.lyapunovBilinForm z₁ z₂| ≤ cb * ‖z₁‖ * ‖z₂‖) ∧
      ∀ {y y' : ℝ → EuclideanSpace ℝ (Fin 2)} {T Cg : ℝ},
        0 ≤ T → 0 ≤ Cg → ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t) →
        (∀ t ∈ Ico 0 T, ‖y' t - B (y t)‖ ≤ κ * ‖y t‖ + Cg) →
        ∀ t ∈ Icc 0 T, B.lyapunovQuadratic (y t) ≤
          B.lyapunovQuadratic (y 0) * Real.exp (-μ * t) +
            (2 * cb ^ 2 * Cg ^ 2) / μ * (1 - Real.exp (-μ * t)) := by
  intro e B
  have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e _).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).mpr hM)
  obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := hB.exists_lyapunovQuadratic_bounds
  obtain ⟨cb, hcb, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  let κ : ℝ := 1 / (8 * cb); let μ : ℝ := 1 / (4 * c₂); have hμ : 0 < μ := by positivity
  refine ⟨c₁, c₂, cb, κ, μ, hc₁, hc₂, hcb, by positivity, hμ, hbounds, hub, ?_⟩
  intro y y' T Cg hT hCg hy_cont hy_deriv hy_err t ht
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (y s)
  have hV_c : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn hy_cont
  have hV_le : ∀ s ∈ Ico 0 T, 2 * B.lyapunovBilinForm (y s) (y' s) ≤
      -μ * V s + 2 * cb ^ 2 * Cg ^ 2 := fun s hs ↦ by
    set z := y s; set w := y' s - B z
    have hV's : 2 * B.lyapunovBilinForm z (y' s) = -(‖z‖ ^ 2) + 2 * B.lyapunovBilinForm z w := by
      rw [show y' s = B z + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have h1 : 2 * B.lyapunovBilinForm z w ≤ 2 * cb * ‖z‖ * (κ * ‖z‖ + Cg) := by
      linarith [(le_abs_self _).trans (hub z w), mul_le_mul_of_nonneg_left (hy_err s hs)
        (by positivity : 0 ≤ 2 * cb * ‖z‖)]
    have h3 : 2 * cb * ‖z‖ * (κ * ‖z‖) = (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      dsimp [κ]; field_simp [hcb.ne']; ring
    have h4 : 2 * cb * ‖z‖ * Cg ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 + 2 * cb ^ 2 * Cg ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ - 2 * cb * Cg)]
    have hVs_div : μ * V s ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      have hdiv := mul_le_mul_of_nonneg_left (hbounds z).2 hμ.le
      rwa [show μ * (c₂ * ‖z‖ ^ 2) = (1 / 4 : ℝ) * ‖z‖ ^ 2 by dsimp [μ]; field_simp [hc₂.ne']]
        at hdiv
    linarith
  have hle_exp : ∀ s ∈ Ico 0 T, V s ≤
      V 0 * Real.exp (-μ * s) + (2 * cb ^ 2 * Cg ^ 2) / μ * (1 - Real.exp (-μ * s)) :=
    fun s hs ↦ le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ
      (hV_c.mono Ico_subset_Icc_self) (fun u hu ↦ hB.hasDerivWithinAt_lyapunovQuadratic_comp
        (hy_deriv u hu)) hV_le hs
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp
    · refine le_of_tendsto_of_tendsto ((hV_c t ⟨ht.1, le_rfl⟩).mono_left <|
          nhdsWithin_le_iff.mpr <|
          mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
        (((by fun_prop : Continuous fun s ↦ V 0 * Real.exp (-μ * s) +
          (2 * cb ^ 2 * Cg ^ 2) / μ * (1 - Real.exp (-μ * s))).continuousAt).mono_left
            nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs; exact hle_exp s ⟨hs.1.le, hs.2⟩
  · exact hle_exp t ⟨ht.1, hlt⟩

private lemma fin2_norm_le_euclidean {e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (he : e = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv)
    (v : Fin 2 → ℝ) : max |v 0| |v 1| ≤ ‖e v‖ ∧ ‖e v‖ ≤ 2 * max |v 0| |v 1| := by
  have hsq : ‖e v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    subst he; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ha : |v 0| ≤ ‖e v‖ := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (v 1), sq_abs (v 0), norm_nonneg (e v)]
  have hb : |v 1| ≤ ‖e v‖ := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_abs (v 1), norm_nonneg (e v)]
  have h0 : v 0 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
    rw [← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h1 : v 1 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
    rw [← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  exact ⟨max_le ha hb,
    le_of_sq_le_sq (by nlinarith [sq_nonneg (max |v 0| |v 1|)]) (by positivity)⟩

/-- Scalar `[0, T]` trapping and `t → +∞` convergence for the bilinear `(S, I_k)` subsystem
around an endemic boundary equilibrium. -/
private lemma fin2_bilinear_hurwitz_controls {d β sStar iStar : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hs : 0 < sStar) (hi : 0 < iStar) :
    ∃ (rmax : ℝ) (K : ℝ → ℝ), 0 < rmax ∧ (∀ Mg : ℝ, 1 ≤ K Mg) ∧
      (∀ {u₀ u₁ g₀ g₁ : ℝ → ℝ} {T Mg δ : ℝ}, 0 ≤ T → 0 ≤ Mg → 0 ≤ δ →
        ContinuousOn u₀ (Ici 0) → ContinuousOn u₁ (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt u₀
          ((-d - β * iStar) * u₀ t - β * sStar * u₁ t - β * u₀ t * u₁ t - g₀ t) (Ici t) t) →
        (∀ t ≥ 0, HasDerivWithinAt u₁
          (β * iStar * u₀ t + β * u₀ t * u₁ t + g₁ t) (Ici t) t) →
        (∀ t ∈ Icc 0 T, |u₀ t| ≤ rmax) → max |u₀ 0| |u₁ 0| ≤ δ →
        (∀ t ∈ Icc 0 T, |g₀ t| + |g₁ t| ≤ Mg * δ) →
        ∀ t ∈ Icc 0 T, max |u₀ t| |u₁ t| ≤ K Mg * δ) ∧
      (∀ {u₀ u₁ g₀ g₁ : ℝ → ℝ} {Rp : ℝ}, 0 ≤ Rp →
        ContinuousOn u₀ (Ici 0) → ContinuousOn u₁ (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt u₀
          ((-d - β * iStar) * u₀ t - β * sStar * u₁ t - β * u₀ t * u₁ t - g₀ t) (Ici t) t) →
        (∀ t ≥ 0, HasDerivWithinAt u₁
          (β * iStar * u₀ t + β * u₀ t * u₁ t + g₁ t) (Ici t) t) →
        (∀ t ≥ 0, |u₀ t| ≤ rmax) → (∀ t ≥ 0, max |u₀ t| |u₁ t| ≤ Rp) →
        Tendsto g₀ atTop (𝓝 0) → Tendsto g₁ atTop (𝓝 0) →
        Tendsto u₀ atTop (𝓝 0) ∧ Tendsto u₁ atTop (𝓝 0)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-d - β * iStar, -β * sStar; β * iStar, 0]
  have hM : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith, by nlinarith [mul_pos (mul_pos (sq_pos_of_pos hβ) hs) hi]⟩
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.toContinuousLinearMap.comp
      ((M.mulVecLin.toContinuousLinearMap).comp e.symm.toContinuousLinearMap)
  obtain ⟨c₁, c₂, cb, κ, μ, hc₁, hc₂, hcb, hκ, hμ, hbounds, _, hlyap⟩ :=
    euclidean_fin2_hurwitz_lyapunov_bound hM
  let rmax : ℝ := κ / (2 * β); have hrmax : 0 < rmax := by positivity
  let K : ℝ → ℝ := fun Mg ↦ max 1 (Real.sqrt ((4 * c₂ + 2 * cb ^ 2 * (2 * Mg) ^ 2 / μ) / c₁))
  let e₀ : Fin 2 → ℝ := Pi.single 0 1; let e₁ : Fin 2 → ℝ := Pi.single 1 1
  have hB_eq : ∀ v : Fin 2 → ℝ, B (e v) = e (M *ᵥ v) := fun v ↦ by
    dsimp [B]; simp [ContinuousLinearEquiv.symm_apply_apply]
  have hstep : ∀ {u₀ u₁ g₀ g₁ : ℝ → ℝ} {T₀ S R Cg : ℝ}, 0 ≤ T₀ → 0 ≤ S → 0 ≤ R → 0 ≤ Cg →
      ContinuousOn u₀ (Ici 0) → ContinuousOn u₁ (Ici 0) →
      (∀ t ≥ 0, HasDerivWithinAt u₀
        ((-d - β * iStar) * u₀ t - β * sStar * u₁ t - β * u₀ t * u₁ t - g₀ t) (Ici t) t) →
      (∀ t ≥ 0, HasDerivWithinAt u₁
        (β * iStar * u₀ t + β * u₀ t * u₁ t + g₁ t) (Ici t) t) →
      (∀ s ∈ Ico 0 S, |u₀ (T₀ + s)| ≤ rmax) → max |u₀ T₀| |u₁ T₀| ≤ R →
      (∀ s ∈ Ico 0 S, 2 * (|g₀ (T₀ + s)| + |g₁ (T₀ + s)|) ≤ Cg) →
      c₁ * (max |u₀ (T₀ + S)| |u₁ (T₀ + S)|) ^ 2 ≤
        (4 * c₂ * R ^ 2) * Real.exp (-μ * S) +
          (2 * cb ^ 2 * Cg ^ 2) / μ * (1 - Real.exp (-μ * S)) := by
    intro u₀ u₁ g₀ g₁ T₀ S R Cg hT₀ hS hR hCg hu₀_c hu₁_c hu₀_d hu₁_d hu₀_bd hinit_R hg_bd
    let p : ℝ → Fin 2 → ℝ := fun s ↦ u₀ (T₀ + s) • e₀ + u₁ (T₀ + s) • e₁
    let p' : ℝ → Fin 2 → ℝ := fun s ↦
      ((-d - β * iStar) * u₀ (T₀ + s) - β * sStar * u₁ (T₀ + s) -
        β * u₀ (T₀ + s) * u₁ (T₀ + s) - g₀ (T₀ + s)) • e₀ +
      (β * iStar * u₀ (T₀ + s) + β * u₀ (T₀ + s) * u₁ (T₀ + s) + g₁ (T₀ + s)) • e₁
    have hp_eq : ∀ s, p s 0 = u₀ (T₀ + s) ∧ p s 1 = u₁ (T₀ + s) := fun s ↦ by simp [p, e₀, e₁]
    have shift_d {f f' : ℝ → ℝ} (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici t) t)
        {s : ℝ} (hs : 0 ≤ s) :
        HasDerivWithinAt (fun u ↦ f (T₀ + u)) (f' (T₀ + s)) (Ici s) s := by
      have hg : HasDerivWithinAt (fun u : ℝ ↦ T₀ + u) (0 + 1) (Ici s) s :=
        ((hasDerivAt_const s T₀).add (hasDerivAt_id s)).hasDerivWithinAt
      rw [zero_add] at hg
      simpa only [Function.comp_def, mul_one] using
        (hf (T₀ + s) (by linarith)).comp s hg
          (fun z hz ↦ by simp only [mem_Ici] at hz ⊢; linarith)
    have ht_c : ContinuousOn (fun u : ℝ ↦ T₀ + u) (Icc 0 S) :=
      continuousOn_const.add continuousOn_id
    have hp_c : ContinuousOn p (Icc 0 S) :=
      ((hu₀_c.comp ht_c fun u hu ↦ by simp only [mem_Ici]; linarith [hu.1, hT₀]).smul
          continuousOn_const).add
        ((hu₁_c.comp ht_c fun u hu ↦ by simp only [mem_Ici]; linarith [hu.1, hT₀]).smul
          continuousOn_const)
    have hy_bd := hlyap (y := fun s ↦ e (p s)) (y' := fun s ↦ e (p' s)) hS hCg
      (e.continuous.comp_continuousOn hp_c)
      (fun s hs ↦ e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s
        (((shift_d hu₀_d hs.1).smul_const e₀).add ((shift_d hu₁_d hs.1).smul_const e₁)))
      (fun s hs ↦ by
        let err : Fin 2 → ℝ :=
          ![-β * p s 0 * p s 1 - g₀ (T₀ + s), β * p s 0 * p s 1 + g₁ (T₀ + s)]
        have hdiff : e (p' s) - B (e (p s)) = e err := by
          rw [hB_eq, ← map_sub]; congr 1; ext i; fin_cases i <;>
            simp [err, p, p', e₀, e₁, M, dotProduct, Fin.sum_univ_two] <;> ring
        rw [hdiff]
        have hquad : β * |p s 0| * |p s 1| ≤ β * rmax * ‖e (p s)‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [(hp_eq s).1] using hu₀_bd s hs)
            hβ.le) ((le_max_right _ _).trans (fin2_norm_le_euclidean rfl (p s)).1)
            (abs_nonneg _) (by positivity)
        have h0 : |err 0| ≤ β * rmax * ‖e (p s)‖ + (|g₀ (T₀ + s)| + |g₁ (T₀ + s)|) := by
          calc |err 0| ≤ |-β * p s 0 * p s 1| + |g₀ (T₀ + s)| := abs_sub _ _
            _ = β * |p s 0| * |p s 1| + |g₀ (T₀ + s)| := by simp [abs_mul, abs_neg, abs_of_pos hβ]
            _ ≤ _ := by linarith [abs_nonneg (g₁ (T₀ + s))]
        have h1 : |err 1| ≤ β * rmax * ‖e (p s)‖ + (|g₀ (T₀ + s)| + |g₁ (T₀ + s)|) := by
          calc |err 1| ≤ |β * p s 0 * p s 1| + |g₁ (T₀ + s)| := abs_add_le _ _
            _ = β * |p s 0| * |p s 1| + |g₁ (T₀ + s)| := by simp [abs_mul, abs_of_pos hβ]
            _ ≤ _ := by linarith [abs_nonneg (g₀ (T₀ + s))]
        have herr := (fin2_norm_le_euclidean rfl err).2.trans
          (mul_le_mul_of_nonneg_left (max_le h0 h1) two_pos.le)
        have h2r : 2 * β * rmax = κ := by dsimp [rmax]; field_simp [hβ.ne']
        have hg_s := hg_bd s hs; nlinarith [norm_nonneg (e (p s))]) S ⟨hS, le_rfl⟩
    have hmax0 : max |p 0 0| |p 0 1| ≤ R := by
      simpa only [(hp_eq 0).1, (hp_eq 0).2, add_zero] using hinit_R
    have hn0 : ‖e (p 0)‖ ≤ 2 * R :=
      (fin2_norm_le_euclidean rfl (p 0)).2.trans (mul_le_mul_of_nonneg_left hmax0 two_pos.le)
    have h0 : B.lyapunovQuadratic (e (p 0)) ≤ 4 * c₂ * R ^ 2 := by
      calc B.lyapunovQuadratic (e (p 0)) ≤ c₂ * ‖e (p 0)‖ ^ 2 := (hbounds _).2
        _ ≤ c₂ * (2 * R) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn0 2) hc₂.le
        _ = 4 * c₂ * R ^ 2 := by ring
    have hlow : c₁ * (max |u₀ (T₀ + S)| |u₁ (T₀ + S)|) ^ 2 ≤ B.lyapunovQuadratic (e (p S)) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [(hp_eq S).1, (hp_eq S).2] using (fin2_norm_le_euclidean rfl (p S)).1) 2)
        hc₁.le).trans (hbounds _).1
    linarith [mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-μ * S)).le]
  refine ⟨rmax, K, hrmax, fun _ ↦ le_max_left _ _, ?_, ?_⟩
  · intro u₀ u₁ g₀ g₁ T Mg δ hT hMg hδ hu₀_c hu₁_c hu₀_d hu₁_d hu₀_bd hp0 hg_bd t ht
    have hy := hstep (T₀ := 0) (S := t) (R := δ) (Cg := 2 * Mg * δ) le_rfl ht.1 hδ (by positivity)
      hu₀_c hu₁_c hu₀_d hu₁_d
      (fun s hs ↦ by rw [zero_add]; exact hu₀_bd s ⟨hs.1, (hs.2.trans_le ht.2).le⟩)
      (by simpa only [zero_add] using hp0)
      (fun s hs ↦ by
        rw [zero_add]
        exact (mul_le_mul_of_nonneg_left (hg_bd s ⟨hs.1, (hs.2.trans_le ht.2).le⟩)
          two_pos.le).trans_eq (by ring))
    rw [zero_add] at hy
    have h1 : (4 * c₂ * δ ^ 2) * Real.exp (-μ * t) ≤ 4 * c₂ * δ ^ 2 :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    have h2 : (2 * cb ^ 2 * (2 * Mg * δ) ^ 2) / μ * (1 - Real.exp (-μ * t)) ≤
        (2 * cb ^ 2 * (2 * Mg * δ) ^ 2) / μ :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-μ * t)])
    have hsq : (max |u₀ t| |u₁ t|) ^ 2 ≤
        ((4 * c₂ + 2 * cb ^ 2 * (2 * Mg) ^ 2 / μ) / c₁) * δ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith [show 4 * c₂ * δ ^ 2 + 2 * cb ^ 2 * (2 * Mg * δ) ^ 2 / μ =
        (4 * c₂ + 2 * cb ^ 2 * (2 * Mg) ^ 2 / μ) * δ ^ 2 by ring]
    have hsq' : (max |u₀ t| |u₁ t|) ^ 2 ≤
        (Real.sqrt ((4 * c₂ + 2 * cb ^ 2 * (2 * Mg) ^ 2 / μ) / c₁) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    have hle : max |u₀ t| |u₁ t| ≤
        Real.sqrt ((4 * c₂ + 2 * cb ^ 2 * (2 * Mg) ^ 2 / μ) / c₁) * δ :=
      le_of_sq_le_sq hsq' (by positivity)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  · intro u₀ u₁ g₀ g₁ Rp hRp hu₀_c hu₁_c hu₀_d hu₁_d hu₀_bd hp_bd hg₀_lim hg₁_lim
    have hbd_lim : ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, max |u₀ t| |u₁ t| < ε := fun ε hε ↦ by
      let Cg : ℝ := Real.sqrt (c₁ * μ * (ε / 2) ^ 2 / (2 * cb ^ 2))
      have hCg_pos : 0 < Cg := Real.sqrt_pos.mpr (by positivity)
      have hCg_eq : (2 * cb ^ 2 * Cg ^ 2) / μ = c₁ * ε ^ 2 / 4 := by
        dsimp [Cg]; rw [Real.sq_sqrt (by positivity)]; field_simp [hcb.ne', hμ.ne']; ring
      have hg_lim : Tendsto (fun t ↦ 2 * (|g₀ t| + |g₁ t|)) atTop (𝓝 0) := by
        simpa only [abs_zero, add_zero, mul_zero] using
          ((hg₀_lim.abs).add (hg₁_lim.abs)).const_mul 2
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hg_lim Cg hCg_pos
      let T₀ : ℝ := max T₂ 0; have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
      have hexp_lim :
          Tendsto (fun s : ℝ ↦ (4 * c₂ * Rp ^ 2) * Real.exp (-μ * s)) atTop (𝓝 0) := by
        have h1 :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
        simpa only [Function.comp_def, id_eq, mul_zero] using h1.const_mul (4 * c₂ * Rp ^ 2)
      obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hexp_lim (c₁ * ε ^ 2 / 4) (by positivity)
      refine ⟨T₀ + max S 0, fun t ht ↦ ?_⟩
      let s : ℝ := t - T₀; have hs_nn : 0 ≤ s := by dsimp [s]; linarith [le_max_right S 0]
      have hy := hstep hT₀_nn hs_nn hRp hCg_pos.le hu₀_c hu₁_c hu₀_d hu₁_d
        (fun u hu ↦ hu₀_bd (T₀ + u) (by linarith [hu.1])) (hp_bd T₀ hT₀_nn)
        (fun u hu ↦ by
          have h := hT₂ (T₀ + u) ((le_max_left _ _).trans (by linarith [hu.1]))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le)
      rw [show T₀ + s = t by dsimp [s]; ring] at hy
      have hexp_s : (4 * c₂ * Rp ^ 2) * Real.exp (-μ * s) < c₁ * ε ^ 2 / 4 := by
        have h := hS s (by dsimp [s]; linarith [le_max_left S 0])
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)] at h
      have h2 : (2 * cb ^ 2 * Cg ^ 2) / μ * (1 - Real.exp (-μ * s)) ≤ c₁ * ε ^ 2 / 4 :=
        (mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-μ * s)])).trans_eq
          hCg_eq
      have hc1_lt : c₁ * (max |u₀ t| |u₁ t|) ^ 2 < c₁ * ε ^ 2 := by
        have hc1_eps : 0 < c₁ * ε ^ 2 := by positivity
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left hc1_lt hc₁.le)
    exact ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨T, hT⟩ := hbd_lim ε hε; ⟨T, fun t ht ↦ by
        simpa [Real.dist_eq] using (le_max_left _ _).trans_lt (hT t ht)⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨T, hT⟩ := hbd_lim ε hε; ⟨T, fun t ht ↦ by
        simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hT t ht)⟩⟩

private lemma isRetardedLocallyAsymptoticallyStable_of_core
    {τ : ℝ} {F : (ℝ → (Fin 4 → ℝ)) → (Fin 4 → ℝ)} {xStar : Fin 4 → ℝ}
    (hf0 : F (fun _ ↦ xStar) = 0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcore : ∀ {r : ℝ}, 0 < r → r ≤ r₀ →
      ∃ δ ∈ Ioo 0 r, ∀ {φ x : ℝ → (Fin 4 → ℝ)},
        ContinuousOn φ (Icc (-τ) 0) → IsGlobalRetardedSol τ F φ x →
        historySupNorm τ (φ - fun _ ↦ xStar) < δ →
        (∀ t ≥ 0, ‖x t - xStar‖ < r) ∧ Tendsto x atTop (𝓝 xStar)) :
    IsRetardedLocallyAsymptoticallyStable τ F xStar := by
  refine isRetardedLocallyAsymptoticallyStable_iff.mpr
    ⟨isRetardedLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hcore (lt_min hε hr₀) (min_le_right _ _)
    exact ⟨δ, hδ.1, fun φ x hφ hx hinit t ht ↦
      (h hφ hx hinit).1 t ht |>.trans_le (min_le_left _ _)⟩
  · obtain ⟨δ₀, hδ₀, h⟩ := hcore hr₀ le_rfl
    exact ⟨δ₀, hδ₀.1, fun φ x hφ hx hinit ↦ (h hφ hx hinit).2⟩

private lemma tendsto_mul_zero_of_bounded {g u : ℝ → ℝ} {M : ℝ}
    (hg : ∀ t ≥ 0, |g t| ≤ M) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t ↦ g t * u t) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun t : ℝ ↦ M * ‖u t‖) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (hg t ht) (abs_nonneg (u t)))
    (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hu).const_mul M))

private lemma tendsto_exp_decay_zero {u : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hbd : ∀ t ≥ 0, |u t| ≤ |u 0| * Real.exp (-μ * t)) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun t : ℝ ↦ |u 0| * Real.exp (-μ * t)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [Real.norm_eq_abs] using hbd t ht) ?_)
  have hexp :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
  simpa only [Function.comp_def, id_eq, mul_zero] using hexp.const_mul |u 0|

private lemma tendsto_sub_const_atTop {f : ℝ → ℝ} {L : ℝ} (τ : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) : Tendsto (fun t ↦ f (t - τ)) atTop (𝓝 L) :=
  hf.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma tendsto_of_sub_tendsto_zero {u : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun t ↦ u t - c) atTop (𝓝 0)) : Tendsto u atTop (𝓝 c) := by
  simpa only [sub_add_cancel, zero_add] using h.add_const c

private lemma tendsto_pi4_nhds {x : ℝ → Fin 4 → ℝ} {xStar : Fin 4 → ℝ}
    (h0 : Tendsto (fun t ↦ x t 0) atTop (𝓝 (xStar 0)))
    (h1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 (xStar 1)))
    (h2 : Tendsto (fun t ↦ x t 2) atTop (𝓝 (xStar 2)))
    (h3 : Tendsto (fun t ↦ x t 3) atTop (𝓝 (xStar 3))) : Tendsto x atTop (𝓝 xStar) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

/-! ### 2. Nonlinear Retarded Instability (`E₀`, `E₁`, `E₂`) for All `τ ≥ 0` -/

private lemma strainOne_invasion_rate (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁) :
    β₂ * (strainOneEq a d β₁ γ₁ d₁ 0 + strainOneEq a d β₁ γ₁ d₁ 3) - (γ₂ + d₂) =
      (d₂ + γ₂) * (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁)) / (a * β₁) *
        (basicReprodNum a d β₂ γ₂ d₂ - strainOneExclusionBound a d β₁ γ₁ d₁) := by
  let r₁ : ℝ := basicReprodNum a d β₁ γ₁ d₁
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
  have hden1 : 0 < γ₁ * r₁ + d₁ := by positivity
  have hden : 0 < d * (γ₁ * r₁ + d₁) := by positivity
  simp only [strainOneEq_zero, strainOneEq_three, strainOneExclusionBound_apply]
  rw [basicReprodNum_apply (a := a) (d := d) (β := β₂) (γ := γ₂) (μ := d₂)]
  change β₂ * ((γ₁ + d₁) / β₁ + γ₁ / β₁ * (r₁ - 1)) - (γ₂ + d₂) =
    (d₂ + γ₂) * (d * (γ₁ * r₁ + d₁)) / (a * β₁) *
      (a * β₂ / (d * (d₂ + γ₂)) - a * β₁ / (d * (γ₁ * r₁ + d₁)))
  field_simp [ha.ne', hd.ne', hβ₁.ne', (add_pos hd₂ hγ₂).ne', hden1.ne', hden.ne']; ring

private lemma strainTwo_invasion_rate (ha : 0 < a) (hd : 0 < d) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hd₁ : 0 < d₁) :
    β₁ * strainTwoEq a d β₂ γ₂ d₂ 0 - (γ₁ + d₁) =
      (d₁ + γ₁) * (basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ - 1) := by
  rw [strainTwoEq_zero, basicReprodNum_apply, basicReprodNum_apply]
  field_simp [ha.ne', hd.ne', hβ₂.ne', (add_pos hd₁ hγ₁).ne']; ring

private lemma not_isRetardedLyapunovStable_of_coord_growth
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) {xStar : Fin 4 → ℝ} (hxStar : xStar ∈ nonnegStateSet)
    (k : Fin 4) {g : (Fin 4 → ℝ) → ℝ} (hxk : xStar k = 0)
    (hg_cont : Continuous g) (hg_pos : 0 < g xStar)
    (hcoord : ∀ x y, competitionStepField a d β₁ β₂ γ₁ γ₂ d₁ d₂ x y k = g x * x k) :
    ¬ IsRetardedLyapunovStable τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) xStar := by
  rw [isRetardedLyapunovStable_iff]; rintro ⟨_, hstab⟩
  let η : ℝ := g xStar / 2; have hη : 0 < η := half_pos hg_pos
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := xStar)) η hη
  let ε : ℝ := ρ / 2; have hε : 0 < ε := half_pos hρ
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let φ : ℝ → (Fin 4 → ℝ) := fun _ ↦ xStar + Pi.single k s
  have hφ_nn : IsNonnegHistory τ φ := isNonnegHistory_iff.mpr ⟨continuousOn_const, fun _ _ i ↦ by
    dsimp [φ]; by_cases hi : i = k
    · rw [hi, hxk, Pi.single_eq_same, zero_add]; exact hs.le
    · simp [Pi.single_eq_of_ne hi, mem_nonnegStateSet_iff.mp hxStar i]⟩
  obtain ⟨x, hx_sol, _⟩ :=
    existsUnique_nonneg_isGlobalRetardedSol ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hφ_nn
  have hdiff_norm : historySupNorm τ (φ - fun _ ↦ xStar) = s := by
    rw [historySupNorm_congr (fun _ _ ↦ by simp [φ] :
        EqOn (φ - fun _ ↦ xStar) (fun _ ↦ Pi.single k s) (Icc (-τ) 0))]
    have hsup : historySupNorm τ (fun _ : ℝ ↦ (Pi.single k s : Fin 4 → ℝ)) =
        ‖(Pi.single k s : Fin 4 → ℝ)‖ := le_antisymm
      (historySupNorm_le_of_forall_le hτ fun _ _ ↦ le_rfl)
      (norm_apply_le_historySupNorm continuousOn_const ⟨neg_nonpos.mpr hτ, le_rfl⟩)
    rw [hsup, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hs]
  have hx_ball : ∀ t ≥ 0, ‖x t - xStar‖ < ε :=
    hδ_stab φ x continuousOn_const hx_sol (hdiff_norm.symm ▸ (min_le_left _ _).trans_lt
      (half_lt_self hδ))
  let u : ℝ → ℝ := fun t ↦ x t k
  have hu0 : u 0 = s := by simp [u, hx_sol.apply_zero hτ, φ, hxk]
  have hg_c : ContinuousOn (fun r ↦ g (x r)) (Ici 0) :=
    (hg_cont.comp_continuousOn hx_sol.continuousOn).mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))
  let T : ℝ := (ε / s + 1) / η; have hT : 0 ≤ T := by positivity
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (g (x t) • u t) (Ici 0) t := fun t ht ↦ by
    simpa only [hcoord, smul_eq_mul] using global_sol_coord_hasDerivWithinAt hx_sol k ht
  have hsol : u T = Real.exp (∫ r in (0 : ℝ)..T, g (x r)) * u 0 := by
    simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      ordConnected_Ici hg_c hu_deriv self_mem_Ici hT
  have hint_le : η * T ≤ ∫ r in (0 : ℝ)..T, g (x r) := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT
      intervalIntegrable_const ((hg_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
      (f := fun _ ↦ η) fun r hr ↦ by
        have hdist : dist (x r) xStar < ρ := by
          rw [dist_eq_norm]; exact (hx_ball r hr.1).trans (half_lt_self hρ)
        have habs := (abs_lt.mp (by simpa [Real.dist_eq] using hρ_ball hdist)).1
        dsimp [η] at habs ⊢; linarith
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  have h1 : 1 + η * T ≤ Real.exp (∫ r in (0 : ℝ)..T, g (x r)) :=
    (by linarith [Real.add_one_le_exp (η * T)] : 1 + η * T ≤ Real.exp (η * T)).trans
      (Real.exp_le_exp.mpr hint_le)
  have h2 : (1 + η * T) * s = ε + 2 * s := by dsimp [T]; field_simp [hη.ne', hs.ne']; ring
  have huT_le : u T < ε := by
    have hnorm : |x T k - xStar k| ≤ ‖x T - xStar‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x T - xStar) k
    simpa [u, hxk] using (le_abs_self _).trans_lt (hnorm.trans_lt (hx_ball T hT))
  rw [hsol, hu0] at huT_le; nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

/-- For any delay `τ ≥ 0`, positive parameters, and $1 < R_1$ or $1 < R_2$, the disease-free
equilibrium $E_0$ is nonlinearly Lyapunov unstable in `ODE.historySupNorm τ`. -/
theorem not_isRetardedLyapunovStable_diseaseFreeEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hunst : 1 < basicReprodNum a d β₁ γ₁ d₁ ∨ 1 < basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsRetardedLyapunovStable τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ)
      (diseaseFreeEq a d) := by
  have hx0_nn := (diseaseFreeEq_mem_nonnegStateSet ha hd).1
  rcases hunst with hr₁ | hr₂
  · refine not_isRetardedLyapunovStable_of_coord_growth ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hx0_nn
      1 (diseaseFreeEq_one a d)
      (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₁ * x 0 - (γ₁ + d₁)) ?_
      (fun x _ ↦ by simp [competitionStepField_one]; ring)
    rw [diseaseFreeEq_zero, basicReprodNum_apply] at *
    have h1 : d * (d₁ + γ₁) < a * β₁ := (one_lt_div (mul_pos hd (add_pos hd₁ hγ₁))).mp hr₁
    rw [show β₁ * (a / d) - (γ₁ + d₁) = (a * β₁ - d * (d₁ + γ₁)) / d by
      field_simp [hd.ne']; ring]
    exact div_pos (sub_pos.mpr h1) hd
  · refine not_isRetardedLyapunovStable_of_coord_growth ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hx0_nn
      2 (diseaseFreeEq_two a d)
      (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₂ * (x 0 + x 3) - (γ₂ + d₂)) ?_
      (fun x _ ↦ by simp [competitionStepField_two]; ring)
    rw [diseaseFreeEq_zero, diseaseFreeEq_three, add_zero, basicReprodNum_apply] at *
    have h1 : d * (d₂ + γ₂) < a * β₂ := (one_lt_div (mul_pos hd (add_pos hd₂ hγ₂))).mp hr₂
    rw [show β₂ * (a / d) - (γ₂ + d₂) = (a * β₂ - d * (d₂ + γ₂)) / d by
      field_simp [hd.ne']; ring]
    exact div_pos (sub_pos.mpr h1) hd

/-- For any delay `τ ≥ 0`, positive parameters, $1 < R_1$, and
$\frac{a \beta_1}{d (\gamma_1 R_1 + d_1)} < R_2$, the strain-1 equilibrium $E_1$ is nonlinearly
Lyapunov unstable in `ODE.historySupNorm τ`. -/
theorem not_isRetardedLyapunovStable_strainOneEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : strainOneExclusionBound a d β₁ γ₁ d₁ < basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsRetardedLyapunovStable τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ)
      (strainOneEq a d β₁ γ₁ d₁) := by
  have hpos := (strainOneEq_pos_iff hd hβ₁ hγ₁ hd₁).mpr hr₁
  have hx1_nn : strainOneEq a d β₁ γ₁ d₁ ∈ nonnegStateSet := mem_nonnegStateSet_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2]
  refine not_isRetardedLyapunovStable_of_coord_growth ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hx1_nn
    2 (strainOneEq_two a d β₁ γ₁ d₁)
    (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₂ * (x 0 + x 3) - (γ₂ + d₂)) ?_
    (fun x _ ↦ by simp [competitionStepField_two]; ring)
  rw [strainOne_invasion_rate ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁]
  have hr₁_pos : 0 < basicReprodNum a d β₁ γ₁ d₁ := zero_lt_one.trans hr₁
  exact mul_pos (by positivity) (sub_pos.mpr hbound)

/-- For any delay `τ ≥ 0`, positive parameters, $1 < R_2$, and $1 < R_1 / R_2$, the strain-2
equilibrium $E_2$ is nonlinearly Lyapunov unstable in `ODE.historySupNorm τ`. -/
theorem not_isRetardedLyapunovStable_strainTwoEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : 1 < basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂) :
    ¬ IsRetardedLyapunovStable τ (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ)
      (strainTwoEq a d β₂ γ₂ d₂) := by
  have hpos := (strainTwoEq_pos_iff hd hβ₂ hγ₂ hd₂).mpr hr₂
  have hx2_nn : strainTwoEq a d β₂ γ₂ d₂ ∈ nonnegStateSet := mem_nonnegStateSet_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2]
  refine not_isRetardedLyapunovStable_of_coord_growth ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hx2_nn
    1 (strainTwoEq_one a d β₂ γ₂ d₂)
    (by fun_prop : Continuous fun x : Fin 4 → ℝ ↦ β₁ * x 0 - (γ₁ + d₁)) ?_
    (fun x _ ↦ by simp [competitionStepField_one]; ring)
  rw [strainTwo_invasion_rate ha hd hβ₂ hγ₁ hd₁]
  exact mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hratio)

/-! ### 3. Nonlinear Retarded Local Asymptotic Stability at $E_0$ for All `τ ≥ 0` -/

/-- For any delay `τ ≥ 0`, positive parameters, and $\max(R_1, R_2) < 1$, the disease-free
equilibrium $E_0$ is nonlinearly locally asymptotically stable in `ODE.historySupNorm τ`. -/
theorem isRetardedLocallyAsymptoticallyStable_diseaseFreeEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hmax : max (basicReprodNum a d β₁ γ₁ d₁) (basicReprodNum a d β₂ γ₂ d₂) < 1) :
    IsRetardedLocallyAsymptoticallyStable τ
      (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (diseaseFreeEq a d) := by
  have hf0 : competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (fun _ ↦ diseaseFreeEq a d) = 0 :=
    (competitionRetardedField_const_eq_zero_iff a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ _).mpr
      (isEquilibriumPoint_diseaseFreeEq hd.ne')
  obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hmax
  let μ₁ : ℝ := (d₁ + γ₁) * (1 - basicReprodNum a d β₁ γ₁ d₁) / 2
  let μ₂ : ℝ := (d₂ + γ₂) * (1 - basicReprodNum a d β₂ γ₂ d₂) / 2
  have hμ₁ : 0 < μ₁ := div_pos (mul_pos (add_pos hd₁ hγ₁) (sub_pos.mpr hr₁)) two_pos
  have hμ₂ : 0 < μ₂ := div_pos (mul_pos (add_pos hd₂ hγ₂) (sub_pos.mpr hr₂)) two_pos
  have hgap₁ : β₁ * (a / d) - (γ₁ + d₁) = -(2 * μ₁) := by
    dsimp [μ₁]; rw [basicReprodNum_apply]; field_simp [hd.ne']; ring
  have hgap₂ : β₂ * (a / d) - (γ₂ + d₂) = -(2 * μ₂) := by
    dsimp [μ₂]; rw [basicReprodNum_apply]; field_simp [hd.ne']; ring
  let r₀ : ℝ := min (μ₁ / β₁) (μ₂ / (2 * β₂)); have hr₀ : 0 < r₀ := by positivity
  refine isRetardedLocallyAsymptoticallyStable_of_core hf0 hr₀ fun {r} hr_pos hr_le ↦ ?_
  let E₀ : Fin 4 → ℝ := diseaseFreeEq a d
  let C₃ : ℝ := max 1 ((γ₁ + β₂ * r₀) / d); let C₀ : ℝ := max 1 ((β₁ + β₂) * (a / d + r₀) / d)
  let C : ℝ := max C₀ C₃; have hC₁ : 1 ≤ C := (le_max_left 1 _).trans (le_max_left _ _)
  let δ : ℝ := r / (2 * C); have hδ_mem := retarded_delta_mem hr_pos hC₁
  refine ⟨δ, hδ_mem, fun {φ x} hφ_cont hx hinit ↦ ?_⟩
  obtain ⟨hx_cont0, hxc, hinit_c, hx0_norm⟩ := retarded_init_props hτ hφ_cont hx hinit
  have hx0_mem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hIcc : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖x s - E₀‖ ≤ r) →
      ∀ t ∈ Icc 0 T, |x t 1| ≤ |x 0 1| * Real.exp (-μ₁ * t) ∧
        |x t 2| ≤ |x 0 2| * Real.exp (-μ₂ * t) ∧ ‖x t - E₀‖ ≤ r / 2 := by
    intro T hT hbd
    have hs0_bd : ∀ s ∈ Icc 0 T, |x s 0 - a / d| ≤ r₀ := fun s hs ↦ by
      simpa [E₀] using (coord_sub_le_of_norm_le (hbd s hs) 0).trans hr_le
    have hs3_bd : ∀ s ∈ Icc 0 T, |x s 3| ≤ r₀ := fun s hs ↦ by
      simpa [E₀] using (coord_sub_le_of_norm_le (hbd s hs) 3).trans hr_le
    have h1_bd : ∀ t ∈ Icc 0 T, |x t 1| ≤ |x 0 1| * Real.exp (-μ₁ * t) := fun t ht ↦
      abs_le_exp_of_mul_deriv (g := fun s ↦ β₁ * x s 0 - (γ₁ + d₁)) (r := fun u ↦ x u 1)
        (μ := μ₁) ((continuousOn_const.mul (hxc 0)).sub continuousOn_const)
        (fun s hs ↦ (global_sol_coord_hasDerivWithinAt hx 1 hs).congr_deriv (by
          simp only [competitionStepField_one]; ring))
        (fun s hs ↦ by
          have hβr : β₁ * (x s 0 - a / d) ≤ μ₁ :=
            (mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hs0_bd s hs)).trans
              (min_le_left _ _)) hβ₁.le).trans_eq (mul_div_cancel₀ μ₁ hβ₁.ne')
          linarith [hgap₁]) ht
    have h2_bd : ∀ t ∈ Icc 0 T, |x t 2| ≤ |x 0 2| * Real.exp (-μ₂ * t) := fun t ht ↦
      abs_le_exp_of_mul_deriv (g := fun s ↦ β₂ * (x s 0 + x s 3) - (γ₂ + d₂))
        (r := fun u ↦ x u 2) (μ := μ₂)
        ((continuousOn_const.mul ((hxc 0).add (hxc 3))).sub continuousOn_const)
        (fun s hs ↦ (global_sol_coord_hasDerivWithinAt hx 2 hs).congr_deriv (by
          simp only [competitionStepField_two]; ring))
        (fun s hs ↦ by
          have h0s : x s 0 - a / d ≤ r₀ := (le_abs_self _).trans (hs0_bd s hs)
          have h3s : x s 3 ≤ r₀ := (le_abs_self _).trans (hs3_bd s hs)
          have hle := mul_le_mul_of_nonneg_left (show x s 0 - a / d + x s 3 ≤ 2 * (μ₂ / (2 * β₂))
            by linarith [min_le_right (μ₁ / β₁) (μ₂ / (2 * β₂))]) hβ₂.le
          rw [show β₂ * (2 * (μ₂ / (2 * β₂))) = μ₂ by field_simp [hβ₂.ne']] at hle
          linarith [hgap₂]) ht
    have h1_del : ∀ s ∈ Icc 0 T, |x s 1| ≤ δ := fun s hs ↦
      exp_decay_le_init_Icc hμ₁ (by simpa [E₀] using (hinit_c 0 hx0_mem 1).le) h1_bd hs
    have h2_del : ∀ s ∈ Icc 0 T, |x s 2| ≤ δ := fun s hs ↦
      exp_decay_le_init_Icc hμ₂ (by simpa [E₀] using (hinit_c 0 hx0_mem 2).le) h2_bd hs
    have h3_bd : ∀ t ∈ Icc 0 T, |x t 3| ≤ C₃ * δ := fun t ht ↦
      abs_le_max_one_div_of_ge_damped hd (by positivity) hδ_mem.1.le (q := fun _ ↦ d)
        (r := fun u ↦ x u 3) (f := fun s ↦ γ₁ * x (s - τ) 1 - β₂ * x s 3 * x s 2)
        continuousOn_const (hxc 3)
        (fun s hs ↦ ((global_sol_coord_hasDerivWithinAt hx 3 hs).mono
          (Ici_subset_Ici.mpr hs)).congr_deriv (by simp [competitionStepField_three]; ring))
        hT (fun _ _ ↦ le_rfl) (by simpa [E₀] using (hinit_c 0 hx0_mem 3).le)
        (fun s hs ↦ by
          have hdel1 : |x (s - τ) 1| ≤ δ := by
            simpa [E₀] using delayed_sub_le_Icc (xStar := E₀) hτ hδ_mem.1.le le_rfl
              (fun θ hθ ↦ (hinit_c θ hθ 1).le) (fun u hu ↦ by simpa [E₀] using h1_del u hu) hs
          have hsub := abs_sub (γ₁ * x (s - τ) 1) (β₂ * x s 3 * x s 2)
          simp only [abs_mul, abs_of_pos hγ₁, abs_of_pos hβ₂] at hsub
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hs3_bd s hs) hβ₂.le) (h2_del s hs)
            (abs_nonneg _) (by positivity)
          linarith [mul_le_mul_of_nonneg_left hdel1 hγ₁.le]) rfl ht
    have h0_bd : ∀ t ∈ Icc 0 T, |x t 0 - a / d| ≤ C₀ * δ := fun t ht ↦
      abs_le_max_one_div_of_ge_damped hd (by positivity) hδ_mem.1.le (q := fun _ ↦ d)
        (r := fun u ↦ x u 0 - a / d) (f := fun s ↦ -β₁ * x s 0 * x s 1 - β₂ * x s 0 * x s 2)
        continuousOn_const ((hxc 0).sub continuousOn_const)
        (fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 0 hs).sub_const (a / d)).mono
          (Ici_subset_Ici.mpr hs)).congr_deriv (by
          simp only [competitionStepField_zero]; linear_combination -(mul_div_cancel₀ a hd.ne')))
        hT (fun _ _ ↦ le_rfl) (by simpa [E₀] using (hinit_c 0 hx0_mem 0).le)
        (fun s hs ↦ by
          have hx0_abs := abs_add_le_of_sub_le (hs0_bd s hs) (div_pos ha hd).le
          have hsub : |-β₁ * x s 0 * x s 1 - β₂ * x s 0 * x s 2| ≤
              β₁ * |x s 0| * |x s 1| + β₂ * |x s 0| * |x s 2| := by
            rw [show -β₁ * x s 0 * x s 1 - β₂ * x s 0 * x s 2 =
              -(β₁ * x s 0 * x s 1 + β₂ * x s 0 * x s 2) by ring, abs_neg]
            simpa only [abs_mul, abs_of_pos hβ₁, abs_of_pos hβ₂] using
              abs_add_le (β₁ * x s 0 * x s 1) (β₂ * x s 0 * x s 2)
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hx0_abs hβ₁.le) (h1_del s hs)
            (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hx0_abs hβ₂.le) (h2_del s hs)
            (abs_nonneg _) (by positivity)
          linarith) rfl ht
    have hCδ : C * δ = r / 2 := by dsimp [δ]; field_simp [(show (0 : ℝ) < C by linarith).ne']
    intro t ht
    refine ⟨h1_bd t ht, h2_bd t ht,
      pi_norm_le_half_of_coord_le (x := x t) (xStar := E₀) hr_pos.le
        (by
          simpa [E₀] using (h0_bd t ht).trans
            ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_mem.1.le).trans_eq hCδ))
        (by
          simpa [E₀] using (h1_del t ht).trans
            ((le_mul_of_one_le_left hδ_mem.1.le hC₁).trans_eq hCδ))
        (by
          simpa [E₀] using (h2_del t ht).trans
            ((le_mul_of_one_le_left hδ_mem.1.le hC₁).trans_eq hCδ))
        (by
          simpa [E₀] using (h3_bd t ht).trans
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_mem.1.le).trans_eq hCδ))⟩
  have hall_lt : ∀ t ≥ 0, ‖x t - E₀‖ < r :=
    norm_lt_of_Icc_half_barrier hr_pos hx_cont0 (hx0_norm.trans hδ_mem.2)
      fun {T} hT hbd ↦ (hIcc hT hbd T ⟨hT, le_rfl⟩).2.2
  refine ⟨hall_lt, ?_⟩
  have h1_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := tendsto_exp_decay_zero hμ₁ fun t ht ↦
    (hIcc ht (fun s hs ↦ (hall_lt s hs.1).le) t ⟨ht, le_rfl⟩).1
  have h2_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := tendsto_exp_decay_zero hμ₂ fun t ht ↦
    (hIcc ht (fun s hs ↦ (hall_lt s hs.1).le) t ⟨ht, le_rfl⟩).2.1
  have h3_bdd : ∀ t ≥ 0, |x t 3| ≤ r := fun t ht ↦ by
    simpa [E₀] using coord_sub_le_of_norm_le (hall_lt t ht).le 3
  have h0_bdd : ∀ t ≥ 0, |x t 0| ≤ a / d + r := fun t ht ↦ abs_add_le_of_sub_le
    (by simpa [E₀] using coord_sub_le_of_norm_le (hall_lt t ht).le 0) (div_pos ha hd).le
  have h3_lim : Tendsto (fun t ↦ x t 3) atTop (𝓝 0) :=
    tendsto_zero_of_ge_damped_forcing hd (q := fun _ ↦ d) (r := fun u ↦ x u 3)
      (f := fun s ↦ γ₁ * x (s - τ) 1 - β₂ * x s 3 * x s 2) continuousOn_const (hxc 3)
      (fun s hs ↦ ((global_sol_coord_hasDerivWithinAt hx 3 hs).mono
        (Ici_subset_Ici.mpr hs)).congr_deriv (by simp [competitionStepField_three]; ring))
      (fun _ _ ↦ le_rfl)
      (by
        simpa only [mul_zero, sub_zero, mul_assoc] using
          ((tendsto_sub_const_atTop τ h1_lim).const_mul γ₁).sub
            ((tendsto_mul_zero_of_bounded h3_bdd h2_lim).const_mul β₂))
  have h0_rhs : Tendsto (fun s ↦ -β₁ * x s 0 * x s 1 - β₂ * x s 0 * x s 2) atTop (𝓝 0) :=
    (by
      simpa only [neg_zero, mul_zero, sub_zero] using
        ((tendsto_mul_zero_of_bounded h0_bdd h1_lim).const_mul β₁).neg.sub
          ((tendsto_mul_zero_of_bounded h0_bdd h2_lim).const_mul β₂) :
      Tendsto (fun s ↦ -(β₁ * (x s 0 * x s 1)) - β₂ * (x s 0 * x s 2)) atTop (𝓝 0)).congr
      fun s ↦ by ring
  have h0_lim : Tendsto (fun t ↦ x t 0 - a / d) atTop (𝓝 0) :=
    tendsto_zero_of_ge_damped_forcing hd (q := fun _ ↦ d) (r := fun u ↦ x u 0 - a / d)
      (f := fun s ↦ -β₁ * x s 0 * x s 1 - β₂ * x s 0 * x s 2) continuousOn_const
      ((hxc 0).sub continuousOn_const)
      (fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 0 hs).sub_const (a / d)).mono
        (Ici_subset_Ici.mpr hs)).congr_deriv (by
          simp only [competitionStepField_zero]; linear_combination -(mul_div_cancel₀ a hd.ne')))
      (fun _ _ ↦ le_rfl) h0_rhs
  exact tendsto_pi4_nhds
    (by simpa only [diseaseFreeEq_zero] using tendsto_of_sub_tendsto_zero h0_lim)
    (by simpa only [diseaseFreeEq_one] using h1_lim)
    (by simpa only [diseaseFreeEq_two] using h2_lim)
    (by simpa only [diseaseFreeEq_three] using h3_lim)

/-! ### 4. Nonlinear Retarded Local Asymptotic Stability at $E_1$ for All `τ ≥ 0` -/

/-- For any delay `τ ≥ 0`, positive parameters, $1 < R_1$, and
$R_2 < \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, the strain-1 equilibrium $E_1$ is nonlinearly
locally asymptotically stable in `ODE.historySupNorm τ`. -/
theorem isRetardedLocallyAsymptoticallyStable_strainOneEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ < strainOneExclusionBound a d β₁ γ₁ d₁) :
    IsRetardedLocallyAsymptoticallyStable τ
      (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainOneEq a d β₁ γ₁ d₁) := by
  let E₁ : Fin 4 → ℝ := strainOneEq a d β₁ γ₁ d₁
  have hpos := (strainOneEq_pos_iff hd hβ₁ hγ₁ hd₁).mpr hr₁
  have hf0 : competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (fun _ ↦ E₁) = 0 :=
    (competitionRetardedField_const_eq_zero_iff a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ _).mpr
      (isEquilibriumPoint_strainOneEq hd hβ₁ hγ₁ hd₁)
  have hE1_0 : β₁ * E₁ 0 = γ₁ + d₁ := by dsimp [E₁]; rw [strainOneEq_zero]; field_simp [hβ₁.ne']
  have hE1_eq0 : a - d * E₁ 0 - β₁ * E₁ 0 * E₁ 1 = 0 := by
    simpa [competitionRetardedField_apply, competitionStepField_zero, E₁] using congr_fun hf0 0
  have hE1_eq3 : γ₁ * E₁ 1 - d * E₁ 3 = 0 := by
    simpa [competitionRetardedField_apply, competitionStepField_three, E₁] using congr_fun hf0 3
  let μ₂ : ℝ := -(β₂ * (E₁ 0 + E₁ 3) - (γ₂ + d₂)) / 2
  have hμ₂ : 0 < μ₂ := by
    dsimp [μ₂, E₁]; rw [strainOne_invasion_rate ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁]
    have hr₁_pos : 0 < basicReprodNum a d β₁ γ₁ d₁ := zero_lt_one.trans hr₁
    have hc : 0 < (d₂ + γ₂) * (d * (γ₁ * basicReprodNum a d β₁ γ₁ d₁ + d₁)) / (a * β₁) := by
      positivity
    linarith [mul_pos hc (sub_pos.mpr hbound)]
  have hgap₂ : β₂ * (E₁ 0 + E₁ 3) - (γ₂ + d₂) = -(2 * μ₂) := by dsimp [μ₂]; ring
  obtain ⟨rmax, K, hrmax, hK_ge, htrap, hlim⟩ :=
    fin2_bilinear_hurwitz_controls hd hβ₁ hpos.1 hpos.2.1
  let r₀ : ℝ := min (μ₂ / (2 * β₂)) rmax; have hr₀ : 0 < r₀ := by positivity
  refine isRetardedLocallyAsymptoticallyStable_of_core hf0 hr₀ fun {r} hr_pos hr_le ↦ ?_
  let Mg : ℝ := β₂ * (E₁ 0 + r₀); have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity [hpos.1]
  let Cp : ℝ := K Mg; have hCp : 1 ≤ Cp := hK_ge Mg
  let C₃ : ℝ := max 1 ((γ₁ * Cp + β₂ * (E₁ 3 + r₀)) / d)
  let C : ℝ := max Cp C₃; have hC₁ : 1 ≤ C := hCp.trans (le_max_left _ _)
  let δ : ℝ := r / (2 * C); have hδ_mem := retarded_delta_mem hr_pos hC₁
  refine ⟨δ, hδ_mem, fun {φ x} hφ_cont hx hinit ↦ ?_⟩
  obtain ⟨hx_cont0, hxc, hinit_c, hx0_norm⟩ := retarded_init_props hτ hφ_cont hx hinit
  have hx0_mem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  let u₀ : ℝ → ℝ := fun s ↦ x s 0 - E₁ 0; let u₁ : ℝ → ℝ := fun s ↦ x s 1 - E₁ 1
  let u₃ : ℝ → ℝ := fun s ↦ x s 3 - E₁ 3; let g₀ : ℝ → ℝ := fun s ↦ β₂ * x s 0 * x s 2
  have hu₀_c : ContinuousOn u₀ (Ici 0) := (hxc 0).sub continuousOn_const
  have hu₁_c : ContinuousOn u₁ (Ici 0) := (hxc 1).sub continuousOn_const
  have hu₀_d : ∀ s ≥ 0, HasDerivWithinAt u₀
      ((-d - β₁ * E₁ 1) * u₀ s - β₁ * E₁ 0 * u₁ s - β₁ * u₀ s * u₁ s - g₀ s) (Ici s) s :=
    fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 0 hs).sub_const (E₁ 0)).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by
        simp only [competitionStepField_zero, u₀, u₁, g₀]; linear_combination hE1_eq0)
  have hu₁_d : ∀ s ≥ 0, HasDerivWithinAt u₁
      (β₁ * E₁ 1 * u₀ s + β₁ * u₀ s * u₁ s + (0 : ℝ)) (Ici s) s :=
    fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 1 hs).sub_const (E₁ 1)).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by
        simp only [competitionStepField_one, u₀, u₁, add_zero]; linear_combination x s 1 * hE1_0)
  have hu₃_d : ∀ s ≥ 0, HasDerivWithinAt u₃
      (-d * u₃ s + (γ₁ * (x (s - τ) 1 - E₁ 1) - β₂ * x s 3 * x s 2)) (Ici s) s :=
    fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 3 hs).sub_const (E₁ 3)).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by
        simp only [competitionStepField_three, u₃]; linear_combination hE1_eq3)
  have hIcc : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖x s - E₁‖ ≤ r) →
      ∀ t ∈ Icc 0 T, |x t 2| ≤ |x 0 2| * Real.exp (-μ₂ * t) ∧ ‖x t - E₁‖ ≤ r / 2 := by
    intro T hT hbd
    have hs0_bd : ∀ s ∈ Icc 0 T, |u₀ s| ≤ r₀ := fun s hs ↦
      (coord_sub_le_of_norm_le (hbd s hs) 0).trans hr_le
    have hs3_bd : ∀ s ∈ Icc 0 T, |u₃ s| ≤ r₀ := fun s hs ↦
      (coord_sub_le_of_norm_le (hbd s hs) 3).trans hr_le
    have h2_bd : ∀ t ∈ Icc 0 T, |x t 2| ≤ |x 0 2| * Real.exp (-μ₂ * t) := fun t ht ↦
      abs_le_exp_of_mul_deriv (g := fun s ↦ β₂ * (x s 0 + x s 3) - (γ₂ + d₂))
        (r := fun u ↦ x u 2) (μ := μ₂)
        ((continuousOn_const.mul ((hxc 0).add (hxc 3))).sub continuousOn_const)
        (fun s hs ↦ (global_sol_coord_hasDerivWithinAt hx 2 hs).congr_deriv (by
          simp only [competitionStepField_two]; ring))
        (fun s hs ↦ by
          have h0s : x s 0 - E₁ 0 ≤ r₀ := (le_abs_self _).trans (hs0_bd s hs)
          have h3s : x s 3 - E₁ 3 ≤ r₀ := (le_abs_self _).trans (hs3_bd s hs)
          have hle := mul_le_mul_of_nonneg_left (show (x s 0 - E₁ 0) + (x s 3 - E₁ 3) ≤
            2 * (μ₂ / (2 * β₂)) by linarith [min_le_left (μ₂ / (2 * β₂)) rmax]) hβ₂.le
          rw [show β₂ * (2 * (μ₂ / (2 * β₂))) = μ₂ by field_simp [hβ₂.ne']] at hle
          linarith [hgap₂]) ht
    have h2_del : ∀ s ∈ Icc 0 T, |x s 2| ≤ δ := fun s hs ↦
      exp_decay_le_init_Icc hμ₂ (by simpa [E₁] using (hinit_c 0 hx0_mem 2).le) h2_bd hs
    have hp_bd : ∀ t ∈ Icc 0 T, max |u₀ t| |u₁ t| ≤ Cp * δ := fun t ht ↦
      htrap (g₁ := fun _ ↦ 0) hT hMg hδ_mem.1.le hu₀_c hu₁_c hu₀_d hu₁_d
        (fun s hs ↦ (hs0_bd s hs).trans (min_le_right _ _))
        (max_le (hinit_c 0 hx0_mem 0).le (hinit_c 0 hx0_mem 1).le)
        (fun s hs ↦ by
          have hx0_abs := abs_add_le_of_sub_le (hs0_bd s hs) hpos.1.le
          simp only [g₀, abs_zero, add_zero, abs_mul, abs_of_pos hβ₂]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hx0_abs hβ₂.le) (h2_del s hs)
            (abs_nonneg _) (by have := hpos.1; positivity)).trans_eq (by dsimp [Mg])) t ht
    have h3_bd : ∀ t ∈ Icc 0 T, |u₃ t| ≤ C₃ * δ := fun t ht ↦
      abs_le_max_one_div_of_ge_damped hd (by have := hpos.2.2.2; positivity) hδ_mem.1.le
        (q := fun _ ↦ d) (r := u₃)
        (f := fun s ↦ γ₁ * (x (s - τ) 1 - E₁ 1) - β₂ * x s 3 * x s 2) continuousOn_const
        ((hxc 3).sub continuousOn_const) hu₃_d hT (fun _ _ ↦ le_rfl) (hinit_c 0 hx0_mem 3).le
        (fun s hs ↦ by
          have hdel1 := delayed_sub_le_Icc (xStar := E₁) hτ hδ_mem.1.le hCp
            (fun θ hθ ↦ (hinit_c θ hθ 1).le)
            (fun u hu ↦ (le_max_right _ _).trans (hp_bd u hu)) hs
          have hx3_abs := abs_add_le_of_sub_le (hs3_bd s hs) hpos.2.2.2.le
          have hsub := abs_sub (γ₁ * (x (s - τ) 1 - E₁ 1)) (β₂ * x s 3 * x s 2)
          simp only [abs_mul, abs_of_pos hγ₁, abs_of_pos hβ₂] at hsub
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hx3_abs hβ₂.le) (h2_del s hs)
            (abs_nonneg _) (by have := hpos.2.2.2; positivity)
          linarith [mul_le_mul_of_nonneg_left hdel1 hγ₁.le]) rfl ht
    have hCδ : C * δ = r / 2 := by dsimp [δ]; field_simp [(show (0 : ℝ) < C by linarith).ne']
    intro t ht
    refine ⟨h2_bd t ht, pi_norm_le_half_of_coord_le (x := x t) (xStar := E₁) hr_pos.le
      (((le_max_left _ _).trans (hp_bd t ht)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_mem.1.le).trans_eq hCδ))
      (((le_max_right _ _).trans (hp_bd t ht)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_mem.1.le).trans_eq hCδ))
      (by
        simpa [E₁] using (h2_del t ht).trans
          ((le_mul_of_one_le_left hδ_mem.1.le hC₁).trans_eq hCδ))
      ((h3_bd t ht).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_mem.1.le).trans_eq hCδ))⟩
  have hall_lt : ∀ t ≥ 0, ‖x t - E₁‖ < r :=
    norm_lt_of_Icc_half_barrier hr_pos hx_cont0 (hx0_norm.trans hδ_mem.2)
      fun {T} hT hbd ↦ (hIcc hT hbd T ⟨hT, le_rfl⟩).2
  refine ⟨hall_lt, ?_⟩
  have h2_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := tendsto_exp_decay_zero hμ₂ fun t ht ↦
    (hIcc ht (fun s hs ↦ (hall_lt s hs.1).le) t ⟨ht, le_rfl⟩).1
  have h0_bdd : ∀ t ≥ 0, |x t 0| ≤ E₁ 0 + r := fun t ht ↦
    abs_add_le_of_sub_le (coord_sub_le_of_norm_le (hall_lt t ht).le 0) hpos.1.le
  have h3_bdd : ∀ t ≥ 0, |x t 3| ≤ E₁ 3 + r := fun t ht ↦
    abs_add_le_of_sub_le (coord_sub_le_of_norm_le (hall_lt t ht).le 3) hpos.2.2.2.le
  have hg₀_lim : Tendsto g₀ atTop (𝓝 0) := by
    simpa only [g₀, mul_assoc, mul_zero] using
      (tendsto_mul_zero_of_bounded h0_bdd h2_lim).const_mul β₂
  obtain ⟨hu₀_lim, hu₁_lim⟩ := hlim (u₀ := u₀) (u₁ := u₁) (g₁ := fun _ ↦ 0) hr_pos.le
    hu₀_c hu₁_c hu₀_d hu₁_d
    (fun t ht ↦
      (coord_sub_le_of_norm_le (hall_lt t ht).le 0).trans (hr_le.trans (min_le_right _ _)))
    (fun t ht ↦ max_le (coord_sub_le_of_norm_le (hall_lt t ht).le 0)
      (coord_sub_le_of_norm_le (hall_lt t ht).le 1)) hg₀_lim tendsto_const_nhds
  have hu₃_lim : Tendsto u₃ atTop (𝓝 0) :=
    tendsto_zero_of_ge_damped_forcing hd (q := fun _ ↦ d) (r := u₃)
      (f := fun s ↦ γ₁ * (x (s - τ) 1 - E₁ 1) - β₂ * x s 3 * x s 2)
      continuousOn_const ((hxc 3).sub continuousOn_const) hu₃_d (fun _ _ ↦ le_rfl)
      (by
        simpa only [mul_zero, sub_zero, mul_assoc] using
          ((tendsto_sub_const_atTop τ hu₁_lim).const_mul γ₁).sub
            ((tendsto_mul_zero_of_bounded h3_bdd h2_lim).const_mul β₂))
  exact tendsto_pi4_nhds (tendsto_of_sub_tendsto_zero hu₀_lim)
    (tendsto_of_sub_tendsto_zero hu₁_lim) (by simpa only [E₁, strainOneEq_two] using h2_lim)
    (tendsto_of_sub_tendsto_zero hu₃_lim)

/-! ### 5. Nonlinear Retarded Local Asymptotic Stability at $E_2$ for All `τ ≥ 0` -/

/-- For any delay `τ ≥ 0`, positive parameters, $1 < R_2$, and $R_1 / R_2 < 1$, the strain-2
equilibrium $E_2$ is nonlinearly locally asymptotically stable in `ODE.historySupNorm τ`. -/
theorem isRetardedLocallyAsymptoticallyStable_strainTwoEq
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ < 1) :
    IsRetardedLocallyAsymptoticallyStable τ
      (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainTwoEq a d β₂ γ₂ d₂) := by
  let E₂ : Fin 4 → ℝ := strainTwoEq a d β₂ γ₂ d₂
  have hpos := (strainTwoEq_pos_iff hd hβ₂ hγ₂ hd₂).mpr hr₂
  have hf0 : competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ (fun _ ↦ E₂) = 0 :=
    (competitionRetardedField_const_eq_zero_iff a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ _).mpr
      (isEquilibriumPoint_strainTwoEq hd hβ₂ hγ₂ hd₂)
  have hE2_0 : β₂ * E₂ 0 = γ₂ + d₂ := by dsimp [E₂]; rw [strainTwoEq_zero]; field_simp [hβ₂.ne']
  have hE2_eq0 : a - d * E₂ 0 - β₂ * E₂ 0 * E₂ 2 = 0 := by
    simpa [competitionRetardedField_apply, competitionStepField_zero, E₂] using congr_fun hf0 0
  let μ₁ : ℝ := -(β₁ * E₂ 0 - (γ₁ + d₁)) / 2
  have hμ₁ : 0 < μ₁ := by
    dsimp [μ₁, E₂]; rw [strainTwo_invasion_rate ha hd hβ₂ hγ₁ hd₁]
    linarith [mul_neg_of_pos_of_neg (add_pos hd₁ hγ₁) (sub_neg.mpr hratio)]
  have hgap₁ : β₁ * E₂ 0 - (γ₁ + d₁) = -(2 * μ₁) := by dsimp [μ₁]; ring
  obtain ⟨rmax, K, hrmax, hK_ge, htrap, hlim⟩ :=
    fin2_bilinear_hurwitz_controls hd hβ₂ hpos.1 hpos.2.2.1
  let r₀ : ℝ := min (min (μ₁ / β₁) rmax) (E₂ 2 / 2)
  have hr₀ : 0 < r₀ := by positivity [hpos.2.2.1]
  refine isRetardedLocallyAsymptoticallyStable_of_core hf0 hr₀ fun {r} hr_pos hr_le ↦ ?_
  let C₃ : ℝ := max 1 (γ₁ / d); let Mg : ℝ := β₁ * (E₂ 0 + r₀) + β₂ * (E₂ 2 + r₀) * C₃
  have hMg : 0 ≤ Mg := by dsimp [Mg]; positivity [hpos.1, hpos.2.2.1]
  let Cp : ℝ := K Mg; let C : ℝ := max Cp C₃
  have hC₁ : 1 ≤ C := (hK_ge Mg).trans (le_max_left _ _)
  let δ : ℝ := r / (2 * C); have hδ_mem := retarded_delta_mem hr_pos hC₁
  refine ⟨δ, hδ_mem, fun {φ x} hφ_cont hx hinit ↦ ?_⟩
  obtain ⟨hx_cont0, hxc, hinit_c, hx0_norm⟩ := retarded_init_props hτ hφ_cont hx hinit
  have hx0_mem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  let u₀ : ℝ → ℝ := fun s ↦ x s 0 - E₂ 0; let u₂ : ℝ → ℝ := fun s ↦ x s 2 - E₂ 2
  let g₀ : ℝ → ℝ := fun s ↦ β₁ * x s 0 * x s 1; let g₁ : ℝ → ℝ := fun s ↦ β₂ * x s 3 * x s 2
  have hu₀_c : ContinuousOn u₀ (Ici 0) := (hxc 0).sub continuousOn_const
  have hu₂_c : ContinuousOn u₂ (Ici 0) := (hxc 2).sub continuousOn_const
  have hu₀_d : ∀ s ≥ 0, HasDerivWithinAt u₀
      ((-d - β₂ * E₂ 2) * u₀ s - β₂ * E₂ 0 * u₂ s - β₂ * u₀ s * u₂ s - g₀ s) (Ici s) s :=
    fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 0 hs).sub_const (E₂ 0)).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by
        simp only [competitionStepField_zero, u₀, u₂, g₀]; linear_combination hE2_eq0)
  have hu₂_d : ∀ s ≥ 0, HasDerivWithinAt u₂
      (β₂ * E₂ 2 * u₀ s + β₂ * u₀ s * u₂ s + g₁ s) (Ici s) s :=
    fun s hs ↦ (((global_sol_coord_hasDerivWithinAt hx 2 hs).sub_const (E₂ 2)).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by
        simp only [competitionStepField_two, u₀, u₂, g₁]; linear_combination x s 2 * hE2_0)
  have hx3_d : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ x u 3)
      (-(d + β₂ * x s 2) * x s 3 + γ₁ * x (s - τ) 1) (Ici s) s :=
    fun s hs ↦ ((global_sol_coord_hasDerivWithinAt hx 3 hs).mono
      (Ici_subset_Ici.mpr hs)).congr_deriv (by simp only [competitionStepField_three]; ring)
  have hIcc : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖x s - E₂‖ ≤ r) →
      ∀ t ∈ Icc 0 T, |x t 1| ≤ |x 0 1| * Real.exp (-μ₁ * t) ∧ ‖x t - E₂‖ ≤ r / 2 := by
    intro T hT hbd
    have hs0_bd : ∀ s ∈ Icc 0 T, |u₀ s| ≤ r₀ := fun s hs ↦
      (coord_sub_le_of_norm_le (hbd s hs) 0).trans hr_le
    have hs2_bd : ∀ s ∈ Icc 0 T, |u₂ s| ≤ r₀ := fun s hs ↦
      (coord_sub_le_of_norm_le (hbd s hs) 2).trans hr_le
    have h1_bd : ∀ t ∈ Icc 0 T, |x t 1| ≤ |x 0 1| * Real.exp (-μ₁ * t) := fun t ht ↦
      abs_le_exp_of_mul_deriv (g := fun s ↦ β₁ * x s 0 - (γ₁ + d₁)) (r := fun u ↦ x u 1)
        (μ := μ₁) ((continuousOn_const.mul (hxc 0)).sub continuousOn_const)
        (fun s hs ↦ (global_sol_coord_hasDerivWithinAt hx 1 hs).congr_deriv (by
          simp only [competitionStepField_one]; ring))
        (fun s hs ↦ by
          have hβr : β₁ * (x s 0 - E₂ 0) ≤ μ₁ :=
            (mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hs0_bd s hs)).trans
              ((min_le_left _ _).trans (min_le_left _ _))) hβ₁.le).trans_eq
              (mul_div_cancel₀ μ₁ hβ₁.ne')
          linarith [hgap₁]) ht
    have h1_del : ∀ s ∈ Icc 0 T, |x s 1| ≤ δ := fun s hs ↦
      exp_decay_le_init_Icc hμ₁ (by simpa [E₂] using (hinit_c 0 hx0_mem 1).le) h1_bd hs
    have h3_bd : ∀ t ∈ Icc 0 T, |x t 3| ≤ C₃ * δ := fun t ht ↦
      abs_le_max_one_div_of_ge_damped hd hγ₁.le hδ_mem.1.le (q := fun s ↦ d + β₂ * x s 2)
        (r := fun u ↦ x u 3) (f := fun s ↦ γ₁ * x (s - τ) 1)
        (continuousOn_const.add (continuousOn_const.mul (hxc 2))) (hxc 3) hx3_d hT
        (fun s hs ↦ by
          have h2ge : 0 ≤ x s 2 := by
            linarith [(neg_le_abs (u₂ s)).trans (hs2_bd s hs),
              min_le_right (min (μ₁ / β₁) rmax) (E₂ 2 / 2), hpos.2.2.1]
          linarith [mul_nonneg hβ₂.le h2ge])
        (by simpa [E₂] using (hinit_c 0 hx0_mem 3).le)
        (fun s hs ↦ by
          have hdel1 : |x (s - τ) 1| ≤ δ := by
            simpa [E₂] using delayed_sub_le_Icc (xStar := E₂) hτ hδ_mem.1.le le_rfl
              (fun θ hθ ↦ (hinit_c θ hθ 1).le) (fun u hu ↦ by simpa [E₂] using h1_del u hu) hs
          simpa only [abs_mul, abs_of_pos hγ₁] using mul_le_mul_of_nonneg_left hdel1 hγ₁.le)
        rfl ht
    have hp_bd : ∀ t ∈ Icc 0 T, max |u₀ t| |u₂ t| ≤ Cp * δ := fun t ht ↦
      htrap hT hMg hδ_mem.1.le hu₀_c hu₂_c hu₀_d hu₂_d
        (fun s hs ↦ (hs0_bd s hs).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (max_le (hinit_c 0 hx0_mem 0).le (hinit_c 0 hx0_mem 2).le)
        (fun s hs ↦ by
          have hx0_abs := abs_add_le_of_sub_le (hs0_bd s hs) hpos.1.le
          have hx2_abs := abs_add_le_of_sub_le (hs2_bd s hs) hpos.2.2.1.le
          simp only [g₀, g₁, abs_mul, abs_of_pos hβ₁, abs_of_pos hβ₂]
          have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hx0_abs hβ₁.le) (h1_del s hs)
            (abs_nonneg _) (by have := hpos.1; positivity)
          have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left (h3_bd s hs) hβ₂.le) hx2_abs
            (abs_nonneg _) (by positivity)
          linarith [show β₁ * (E₂ 0 + r₀) * δ + β₂ * (C₃ * δ) * (E₂ 2 + r₀) = Mg * δ by
            dsimp [Mg]; ring]) t ht
    have hCδ : C * δ = r / 2 := by dsimp [δ]; field_simp [(show (0 : ℝ) < C by linarith).ne']
    intro t ht
    refine ⟨h1_bd t ht, pi_norm_le_half_of_coord_le (x := x t) (xStar := E₂) hr_pos.le
      (((le_max_left _ _).trans (hp_bd t ht)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_mem.1.le).trans_eq hCδ))
      (by
        simpa [E₂] using (h1_del t ht).trans
          ((le_mul_of_one_le_left hδ_mem.1.le hC₁).trans_eq hCδ))
      (((le_max_right _ _).trans (hp_bd t ht)).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_mem.1.le).trans_eq hCδ))
      (by
        simpa [E₂] using (h3_bd t ht).trans
          ((mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_mem.1.le).trans_eq hCδ))⟩
  have hall_lt : ∀ t ≥ 0, ‖x t - E₂‖ < r :=
    norm_lt_of_Icc_half_barrier hr_pos hx_cont0 (hx0_norm.trans hδ_mem.2)
      fun {T} hT hbd ↦ (hIcc hT hbd T ⟨hT, le_rfl⟩).2
  refine ⟨hall_lt, ?_⟩
  have h1_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := tendsto_exp_decay_zero hμ₁ fun t ht ↦
    (hIcc ht (fun s hs ↦ (hall_lt s hs.1).le) t ⟨ht, le_rfl⟩).1
  have h3_lim : Tendsto (fun t ↦ x t 3) atTop (𝓝 0) :=
    tendsto_zero_of_ge_damped_forcing hd (q := fun s ↦ d + β₂ * x s 2) (r := fun u ↦ x u 3)
      (f := fun s ↦ γ₁ * x (s - τ) 1) (continuousOn_const.add (continuousOn_const.mul (hxc 2)))
      (hxc 3) hx3_d (fun t ht ↦ by
        have h2bd := (coord_sub_le_of_norm_le (hall_lt t ht).le 2).trans hr_le
        have h2ge : 0 ≤ x t 2 := by
          linarith [(neg_le_abs (x t 2 - E₂ 2)).trans h2bd,
            min_le_right (min (μ₁ / β₁) rmax) (E₂ 2 / 2), hpos.2.2.1]
        linarith [mul_nonneg hβ₂.le h2ge])
      (by simpa only [mul_zero] using (tendsto_sub_const_atTop τ h1_lim).const_mul γ₁)
  have h0_bdd : ∀ t ≥ 0, |x t 0| ≤ E₂ 0 + r := fun t ht ↦
    abs_add_le_of_sub_le (coord_sub_le_of_norm_le (hall_lt t ht).le 0) hpos.1.le
  have h2_bdd : ∀ t ≥ 0, |x t 2| ≤ E₂ 2 + r := fun t ht ↦
    abs_add_le_of_sub_le (coord_sub_le_of_norm_le (hall_lt t ht).le 2) hpos.2.2.1.le
  have hg₀_lim : Tendsto g₀ atTop (𝓝 0) := by
    simpa only [g₀, mul_assoc, mul_zero] using
      (tendsto_mul_zero_of_bounded h0_bdd h1_lim).const_mul β₁
  have hg₁_lim : Tendsto g₁ atTop (𝓝 0) :=
    (by simpa only [mul_zero] using (tendsto_mul_zero_of_bounded h2_bdd h3_lim).const_mul β₂ :
      Tendsto (fun t ↦ β₂ * (x t 2 * x t 3)) atTop (𝓝 0)).congr fun t ↦ by dsimp [g₁]; ring
  obtain ⟨hu₀_lim, hu₂_lim⟩ := hlim (u₀ := u₀) (u₁ := u₂) hr_pos.le hu₀_c hu₂_c hu₀_d hu₂_d
    (fun t ht ↦ (coord_sub_le_of_norm_le (hall_lt t ht).le 0).trans
      (hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))))
    (fun t ht ↦ max_le (coord_sub_le_of_norm_le (hall_lt t ht).le 0)
      (coord_sub_le_of_norm_le (hall_lt t ht).le 2)) hg₀_lim hg₁_lim
  exact tendsto_pi4_nhds (tendsto_of_sub_tendsto_zero hu₀_lim)
    (by simpa only [E₂, strainTwoEq_one] using h1_lim)
    (tendsto_of_sub_tendsto_zero hu₂_lim) (by simpa only [E₂, strainTwoEq_three] using h3_lim)

/-! ### 6. Nonlinear Harmless-Delay Invariance Equivalences for All `τ ≥ 0` -/

private lemma iff_pair_of_pos {P Q R : Prop} (hp : P) (hq : Q) (hr : R) :
    (P ↔ Q) ∧ (P ↔ R) :=
  ⟨⟨fun _ ↦ hq, fun _ ↦ hp⟩, ⟨fun _ ↦ hr, fun _ ↦ hp⟩⟩

private lemma iff_pair_of_neg {P Q R : Prop} (hp : ¬ P) (hq : ¬ Q) (hr : ¬ R) :
    (P ↔ Q) ∧ (P ↔ R) :=
  ⟨⟨fun h ↦ absurd h hp, fun h ↦ absurd h hq⟩, ⟨fun h ↦ absurd h hp, fun h ↦ absurd h hr⟩⟩

/-- Off the threshold lines $R_1 = 1$ and $R_2 = 1$, nonlinear local asymptotic stability of $E_0$
in `ODE.historySupNorm τ` for any delay `τ ≥ 0` is equivalent to zero-delay retarded local
asymptotic stability and to zero-delay ODE local asymptotic stability. -/
theorem isRetardedLocallyAsymptoticallyStable_diseaseFreeEq_delay_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hr₁ : basicReprodNum a d β₁ γ₁ d₁ ≠ 1) (hr₂ : basicReprodNum a d β₂ γ₂ d₂ ≠ 1) :
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (diseaseFreeEq a d) ↔
      IsRetardedLocallyAsymptoticallyStable 0
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) (diseaseFreeEq a d)) ∧
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (diseaseFreeEq a d) ↔
      IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
        (diseaseFreeEq a d)) := by
  rcases lt_or_gt_of_ne hr₁ with h1lt | h1gt
  · rcases lt_or_gt_of_ne hr₂ with h2lt | h2gt
    · have hmax := max_lt h1lt h2lt
      exact iff_pair_of_pos
        (isRetardedLocallyAsymptoticallyStable_diseaseFreeEq
          ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hmax)
        (isRetardedLocallyAsymptoticallyStable_diseaseFreeEq
          ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hmax)
        (isLocallyAsymptoticallyStable_diseaseFreeEq hd hγ₁ hγ₂ hd₁ hd₂ hmax)
    · exact iff_pair_of_neg
        (fun h ↦ not_isRetardedLyapunovStable_diseaseFreeEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ
          (Or.inr h2gt) (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
        (fun h ↦ not_isRetardedLyapunovStable_diseaseFreeEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl
          (Or.inr h2gt) (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
        (fun h ↦ not_isLyapunovStable_diseaseFreeEq
          hγ₁ hγ₂ hd₁ hd₂ (Or.inr h2gt) h.isLyapunovStable)
  · exact iff_pair_of_neg
      (fun h ↦ not_isRetardedLyapunovStable_diseaseFreeEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ
        (Or.inl h1gt) (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isRetardedLyapunovStable_diseaseFreeEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl
        (Or.inl h1gt) (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isLyapunovStable_diseaseFreeEq
        hγ₁ hγ₂ hd₁ hd₂ (Or.inl h1gt) h.isLyapunovStable)

/-- When $1 < R_1$ and $R_2 \ne \frac{a \beta_1}{d (\gamma_1 R_1 + d_1)}$, nonlinear local
asymptotic stability of $E_1$ in `ODE.historySupNorm τ` for any delay `τ ≥ 0` is equivalent to
zero-delay retarded local asymptotic stability and to zero-delay ODE local asymptotic stability. -/
theorem isRetardedLocallyAsymptoticallyStable_strainOneEq_delay_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₁ : 1 < basicReprodNum a d β₁ γ₁ d₁)
    (hbound : basicReprodNum a d β₂ γ₂ d₂ ≠ strainOneExclusionBound a d β₁ γ₁ d₁) :
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainOneEq a d β₁ γ₁ d₁) ↔
      IsRetardedLocallyAsymptoticallyStable 0
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) (strainOneEq a d β₁ γ₁ d₁)) ∧
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainOneEq a d β₁ γ₁ d₁) ↔
      IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
        (strainOneEq a d β₁ γ₁ d₁)) := by
  rcases lt_or_gt_of_ne hbound with hlt | hgt
  · exact iff_pair_of_pos
      (isRetardedLocallyAsymptoticallyStable_strainOneEq
        ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hr₁ hlt)
      (isRetardedLocallyAsymptoticallyStable_strainOneEq
        ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hr₁ hlt)
      (isLocallyAsymptoticallyStable_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hr₁ hlt)
  · exact iff_pair_of_neg
      (fun h ↦ not_isRetardedLyapunovStable_strainOneEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hr₁ hgt
        (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isRetardedLyapunovStable_strainOneEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl
        hr₁ hgt (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isLyapunovStable_strainOneEq ha hd hβ₁ hγ₁ hγ₂ hd₁ hd₂ hgt h.isLyapunovStable)

/-- Off the invasion threshold $R_1 / R_2 = 1$ with $1 < R_2$, nonlinear local asymptotic
stability of $E_2$ in `ODE.historySupNorm τ` for any delay `τ ≥ 0` is equivalent to zero-delay
retarded local asymptotic stability and to zero-delay ODE local asymptotic stability. -/
theorem isRetardedLocallyAsymptoticallyStable_strainTwoEq_delay_iff
    (ha : 0 < a) (hd : 0 < d) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hr₂ : 1 < basicReprodNum a d β₂ γ₂ d₂)
    (hratio : basicReprodNum a d β₁ γ₁ d₁ / basicReprodNum a d β₂ γ₂ d₂ ≠ 1) :
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainTwoEq a d β₂ γ₂ d₂) ↔
      IsRetardedLocallyAsymptoticallyStable 0
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ 0) (strainTwoEq a d β₂ γ₂ d₂)) ∧
    (IsRetardedLocallyAsymptoticallyStable τ
        (competitionRetardedField a d β₁ β₂ γ₁ γ₂ d₁ d₂ τ) (strainTwoEq a d β₂ γ₂ d₂) ↔
      IsLocallyAsymptoticallyStable (competitionODEField a d β₁ β₂ γ₁ γ₂ d₁ d₂)
        (strainTwoEq a d β₂ γ₂ d₂)) := by
  rcases lt_or_gt_of_ne hratio with hlt | hgt
  · exact iff_pair_of_pos
      (isRetardedLocallyAsymptoticallyStable_strainTwoEq
        ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hr₂ hlt)
      (isRetardedLocallyAsymptoticallyStable_strainTwoEq
        ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl hr₂ hlt)
      (isLocallyAsymptoticallyStable_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hr₂ hlt)
  · exact iff_pair_of_neg
      (fun h ↦ not_isRetardedLyapunovStable_strainTwoEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ hτ hr₂ hgt
        (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isRetardedLyapunovStable_strainTwoEq ha hd hβ₁ hβ₂ hγ₁ hγ₂ hd₁ hd₂ le_rfl
        hr₂ hgt (isRetardedLocallyAsymptoticallyStable_iff.mp h).1)
      (fun h ↦ not_isLyapunovStable_strainTwoEq ha hd hβ₂ hγ₁ hγ₂ hd₁ hd₂ hgt h.isLyapunovStable)

end Papers.arxiv_2209_07563
