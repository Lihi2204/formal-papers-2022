module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_11280.AnnularChaosModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Chaotic Dynamics for Non-Degenerate and Degenerate Periodic Predator-Prey Weights
Chaotic dynamics under overlapping and degenerate alternating periodic weights for planar
predator-prey models and smooth periodic bump witnesses (`\label{sec3}`–`\label{sec3.2}`,
`\label{th3.2}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`).

## Main declarations
- `exists_chaoticDynamics_of_overlappingWeights`
- `exists_chaoticDynamics_of_degenerateAlternatingWeights`
- `exists_subharmonic_coexistenceStates_of_chaoticLogVolterra`
- `exists_smoothPeriodicWeights_chaoticLogVolterra_overlapping`
- `exists_smoothPeriodicWeights_chaoticLogVolterra_degenerate`

## Source correspondence
- `arXiv:2212.11280v1`, `LG-MH-Z4.tex`.

## Formalization Notes
None. -/
@[expose] public section
namespace Papers.arxiv_2212_11280
open Dynamics Function intervalIntegral Metric Real Set Topology

/-! ### 1. Chaotic Dynamics under Overlapping Periodic Weights -/
private lemma linLB {f g : ℝ → ℝ} (hfg : AdmissibleNonlinearities f g) :
    let η := min (deriv f 0) (deriv g 0) / 2
    0 < η ∧ ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → η * s ^ 2 ≤ s * f s ∧ η * s ^ 2 ≤ s * g s := by
  let η := min (deriv f 0) (deriv g 0) / 2
  have hη : 0 < η := half_pos (lt_min hfg.2.2.2.2.1 hfg.2.2.2.2.2.1)
  have hbd {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0) (hlt : η < deriv φ 0) :
      ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → η * s ^ 2 ≤ s * φ s := by
    have hd := (hφ.differentiable one_ne_zero 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hd
    obtain ⟨δ, hδ_pos, hδ⟩ := hd (deriv φ 0 - η) (sub_pos.mpr hlt)
    refine ⟨δ / 2, half_pos hδ_pos, fun s hs ↦ ?_⟩
    rcases eq_or_ne s 0 with rfl | hne; · simp
    have hlt' : |s⁻¹ * φ s - deriv φ 0| < deriv φ 0 - η := by
      simpa [Real.dist_eq, hφ0, smul_eq_mul] using
        hδ (x := s) hne (by simpa [Real.dist_eq] using hs.trans_lt (half_lt_self hδ_pos))
    calc η * s ^ 2 ≤ (s⁻¹ * φ s) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hlt').1]) (sq_nonneg s)
      _ = s * φ s := by field_simp [hne]
  obtain ⟨δ₁, hδ₁, h1⟩ := hbd hfg.1 hfg.2.2.1
    (by dsimp [η]; linarith [min_le_left (deriv f 0) (deriv g 0), hfg.2.2.2.2.1])
  obtain ⟨δ₂, hδ₂, h2⟩ := hbd hfg.2.1 hfg.2.2.2.1
    (by dsimp [η]; linarith [min_le_right (deriv f 0) (deriv g 0), hfg.2.2.2.2.2.1])
  exact ⟨hη, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦
    ⟨h1 s (hs.trans (min_le_left _ _)), h2 s (hs.trans (min_le_right _ _))⟩⟩
private lemma chaosInner {T T₀ lam r₁ r₀ : ℝ} {ℓ : ℕ} {α β₀ f g : ℝ → ℝ} (hℓ : 2 ≤ ℓ)
    (hlam : 0 < lam) (hw₀ : AdmissibleWeights T α β₀) (hfg : AdmissibleNonlinearities f g)
    (hT₀ : 0 < T₀) (hT₀T : T₀ < T) (hα_zero : ∀ t ∈ Icc T₀ T, α t = 0) (hr₁ : 0 < r₁)
    (hr₁₀ : r₁ ≤ r₀)
    (hinner : ∀ z₀ : ℝ × ℝ, z₀.1 ∈ Icc 0 r₁ → 0 ≤ z₀.2 → euclidRad z₀ = r₀ →
      (2 * (ℓ : ℝ)) * π < odePolarAngle lam α β₀ f g (initFirstQuadAngle z₀) z₀ T₀) :
    ∃ K_lam > 0, ∀ {β : ℝ → ℝ} (hw : AdmissibleWeights T α β),
      (∀ t ∈ Icc 0 T₀, β t = β₀ t) → K_lam < ∫ t in T₀..T, β t →
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
          ∃ (hlam_nn : 0 ≤ lam), InducesChaoticDynamics ℓ (planarPoincareMap hlam_nn hw hfg) Q := by
  obtain ⟨R₀, hr₀R, houter⟩ := exists_outerRadius_odePolarAngle_lt_three_pi_div_two
    hlam.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg hT₀.le r₀
  let Q := annularFirstQuadRect hr₁ hr₁₀ hr₀R
  let Φ₁ := planarFlowHomeo hlam.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg 0 T₀
  have hQ_ne0 : ∀ z ∈ Q.carrier, z ≠ (0, 0) :=
    fun z hz ↦ euclidRad_pos_iff.mp
      (by linarith [((mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mp hz).2.2.1])
  have hrad_c : Continuous (fun z : ℝ × ℝ ↦ euclidRad (Φ₁ z)) :=
    continuous_euclidRad.comp Φ₁.continuous
  obtain ⟨z_min, hz_minQ, hmin⟩ :=
    Q.isCompact_carrier.exists_isMinOn Q.nonempty_carrier hrad_c.continuousOn
  obtain ⟨z_max, _, hmax⟩ :=
    Q.isCompact_carrier.exists_isMaxOn Q.nonempty_carrier hrad_c.continuousOn
  have hmin_pos : 0 < euclidRad (Φ₁ z_min) := euclidRad_pos_iff.mpr
    ((planarFlow_eq_zero_iff hlam.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg 0 T₀
      z_min).not.mpr (hQ_ne0 z_min hz_minQ))
  let r_lam := min r₁ (euclidRad (Φ₁ z_min)); let R_lam := max (euclidRad (Φ₁ z_max)) R₀ + 1
  have hr_pos : 0 < r_lam := lt_min hr₁ hmin_pos
  have hr_lt : r_lam < R_lam := by
    linarith [min_le_left r₁ (euclidRad (Φ₁ z_min)), le_max_right (euclidRad (Φ₁ z_max)) R₀]
  have hg_pos : 0 < g r_lam :=
    (pos_iff_pos_of_mul_pos (hfg.2.2.2.2.2.2.1 r_lam hr_pos.ne').2).mpr hr_pos
  refine ⟨(R_lam + R₀) / (lam * g r_lam), div_pos (by linarith) (mul_pos hlam hg_pos),
    fun {β} hw hβ_eq hβi ↦ ?_⟩
  let R := annularFourthQuadRect hr_pos hr_lt
  let Θ : ℝ × ℝ → ℝ := fun z ↦ odePolarAngle lam α β₀ f g (initFirstQuadAngle z) z T₀
  let Φ₁' := planarFlowHomeo hlam.le hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg 0 T₀
  let Φ₂' := planarFlowHomeo hlam.le hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg T₀ T
  have hΦ₁_eq : (⇑Φ₁' : ℝ × ℝ → ℝ × ℝ) = ⇑Φ₁ := funext fun z ↦
    eq_planarFlow_of_hasDerivWithinAt ⟨le_rfl, hT₀.le⟩ ⟨hT₀.le, le_rfl⟩ hw₀.2.1 hw₀.2.2.1 hfg.1
      hfg.2.1 (planarFlow_init lam α β f g 0 z) fun s hs ↦ by
        have hd := (hasDerivAt_planarFlow hlam.le hw.2.1 hw.2.2.1 hw.alpha_nonneg
          hw.beta_nonneg hfg 0 z s).hasDerivWithinAt (s := Icc 0 T₀)
        rwa [generalPlanarField_apply, hβ_eq s hs, ← generalPlanarField_apply] at hd
  have htwist : StretchesAlongMulti ℓ (fun j ↦ {z ∈ Q.carrier | Φ₁ z ∈ R.carrier ∧
      Θ z ∈ Icc (3 * π / 2 + 2 * (j : ℝ) * π) (2 * π + 2 * (j : ℝ) * π)}) (⇑Φ₁') Q R := by
    rw [hΦ₁_eq]; exact stretchesAlongMulti_of_polarTwist hr₁ hr₁₀ hr₀R hr_pos hr_lt
      Φ₁.continuous.continuousOn ((continuousOn_odePolarAngle_punctured hlam.le hw₀.2.1 hw₀.2.2.1
        hw₀.alpha_nonneg hw₀.beta_nonneg hfg T₀).mono fun z hz ↦ hQ_ne0 z hz)
      (fun z hz ↦ let hm := (mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mp hz
        planarFlow_eq_euclidRad_polar hlam.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg
          hfg (hQ_ne0 z hz) (initFirstQuadAngle_spec hm.1.1 hm.2.1 (hQ_ne0 z hz)).2 T₀)
      (fun z hz ↦ ⟨(min_le_right _ _).trans (hmin hz),
        (hmax hz).trans (by linarith [le_max_left (euclidRad (Φ₁ z_max)) R₀])⟩)
      (fun z hz ↦ let ⟨hzQ, hrad⟩ := (mem_annularFirstQuadRect_sides hr₁ hr₁₀ hr₀R).1.mp hz
        let hm := (mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mp hzQ
        hinner z hm.1 hm.2.1 hrad)
      (fun z hz ↦ let ⟨hzQ, hrad⟩ := (mem_annularFirstQuadRect_sides hr₁ hr₁₀ hr₀R).2.mp hz
        let hm := (mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mp hzQ
        houter z hm.1.1 hm.2.1 hrad)
  have hΦ₂_eq : (⇑Φ₂' : ℝ × ℝ → ℝ × ℝ) =
      fun p ↦ (p.1, p.2 + (lam * ∫ t in T₀..T, β t) * g p.1) := funext fun p ↦ by
    change planarFlow lam α β f g T₀ T p = _
    rw [planarFlow_on_alpha_zero hw.2.1 hw.2.2.1 hfg.1 hfg.2.1 (uIcc_of_le hT₀T.le ▸ hα_zero)]
    exact Prod.ext rfl (by ring)
  have hshear : StretchesAlong (⇑Φ₂') R Q := hΦ₂_eq ▸ stretchesAlong_of_verticalShear hr₁ hr₁₀ hr₀R
    hr_pos hr_lt (min_le_left _ _) hfg.2.1.continuous hfg.2.2.2.1
    ((div_lt_iff₀ (mul_pos hlam hg_pos)).mp hβi |>.trans_eq (by ring))
  have hcomp : Φ₁'.trans Φ₂' = planarPoincareMap hlam.le hw hfg :=
    Homeomorph.ext fun p ↦ planarFlow_comp hlam.le hw.2.1 hw.2.2.1 hw.alpha_nonneg
      hw.beta_nonneg hfg 0 T₀ T p
  exact ⟨Q.carrier, Q.isCompact_carrier,
    fun p hp ↦ let hm := (mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mp hp; ⟨hm.1.1, hm.2.1⟩,
    hlam.le, hcomp ▸ (inducesChaoticDynamics_comp_of_stretchesAlongMulti hℓ htwist hshear).1⟩
/-- Overlapping-weight chaotic dynamics: if `α, β₀` are `T`-periodic nonnegative continuous weights
with `α(t̂) β₀(t̂) > 0` at some `t̂ ∈ [0, T₀]` and `α ≡ 0` on `[T₀, T]`, then for every `ℓ ≥ 2` and
large `λ`, there is `K_λ > 0` (depending only on `α, β₀` on `[0, T₀]`) such that any admissible `β`
matching `β₀` on `[0, T₀]` with `∫_{T₀}^T β > K_λ` induces `ℓ`-symbol chaos in `{x, y ≥ 0}`. -/
theorem exists_chaoticDynamics_of_overlappingWeights {T T₀ : ℝ} {α β₀ f g : ℝ → ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hw₀ : AdmissibleWeights T α β₀) (hfg : AdmissibleNonlinearities f g)
    (hT₀ : 0 < T₀) (hT₀T : T₀ < T) (hoverlap : ∃ t_hat ∈ Icc 0 T₀, 0 < α t_hat * β₀ t_hat)
    (hα_zero : ∀ t ∈ Icc T₀ T, α t = 0) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ K_lam > 0,
      ∀ {β : ℝ → ℝ} (hw : AdmissibleWeights T α β),
      (∀ t ∈ Icc 0 T₀, β t = β₀ t) → K_lam < ∫ t in T₀..T, β t →
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
          ∃ (hlam_nn : 0 ≤ lam), InducesChaoticDynamics ℓ (planarPoincareMap hlam_nn hw hfg) Q := by
  obtain ⟨t_hat, ht_hat, hprod⟩ := hoverlap
  have hα_pos : 0 < α t_hat := by
    by_contra! hle; have := hw₀.alpha_nonneg t_hat; have := hw₀.beta_nonneg t_hat; nlinarith
  have hβ_pos : 0 < β₀ t_hat := by
    by_contra! hle; have := hw₀.alpha_nonneg t_hat; have := hw₀.beta_nonneg t_hat; nlinarith
  let ς₀ := min (α t_hat) (β₀ t_hat) / 2
  have hς₀_pos : 0 < ς₀ := half_pos (lt_min hα_pos hβ_pos)
  obtain ⟨ε, _, hε_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt continuous_const hw₀.2.1).inter (isOpen_lt continuous_const hw₀.2.2.1)) t_hat
    ⟨show ς₀ < α t_hat by dsimp [ς₀]; linarith [min_le_left (α t_hat) (β₀ t_hat)],
     show ς₀ < β₀ t_hat by dsimp [ς₀]; linarith [min_le_right (α t_hat) (β₀ t_hat)]⟩
  let aJ := max 0 (t_hat - ε / 2); let bJ := min T₀ (t_hat + ε / 2)
  have haJ_lt : aJ < bJ := lt_min (max_lt hT₀ (by linarith [ht_hat.2]))
    (max_lt (by linarith [ht_hat.1]) (by linarith))
  have hJ_ge (t : ℝ) (ht : t ∈ Icc aJ bJ) : ς₀ ≤ α t ∧ ς₀ ≤ β₀ t := by
    have hb : t ∈ ball t_hat ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right 0 (t_hat - ε / 2)],
        by linarith [ht.2, min_le_right T₀ (t_hat + ε / 2)]⟩
    exact ⟨(hε_sub hb).1.le, (hε_sub hb).2.le⟩
  obtain ⟨hη_pos, δ, hδ_pos, hδ⟩ := linLB hfg; let η := min (deriv f 0) (deriv g 0) / 2
  let lam_star := (2 * (ℓ : ℝ) * π) / (η * ς₀ * (bJ - aJ))
  have hden_pos : 0 < η * ς₀ * (bJ - aJ) := mul_pos (mul_pos hη_pos hς₀_pos) (sub_pos.mpr haJ_lt)
  have hlam_star_pos : 0 < lam_star := div_pos (by positivity) hden_pos
  refine ⟨lam_star, hlam_star_pos, fun lam hlam_gt ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam_star_pos.trans hlam_gt
  obtain ⟨r₀, hr₀_pos, hr₀_box⟩ := exists_euclidRad_planarFlow_mem_box (T₀ := T₀) hlam_pos.le
    hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg hδ_pos
  refine chaosInner hℓ hlam_pos hw₀ hfg hT₀ hT₀T hα_zero hr₀_pos le_rfl fun z₀ _ _ hrad ↦ ?_
  have hz₀_ne : z₀ ≠ (0, 0) := euclidRad_pos_iff.mp (hrad ▸ hr₀_pos)
  let θ := odePolarAngle lam α β₀ f g (initFirstQuadAngle z₀) z₀
  have hmono := monotone_odePolarAngle hlam_pos.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg
    hw₀.beta_nonneg hfg hz₀_ne (initFirstQuadAngle z₀)
  have hvel_c := continuous_polarAngVel_planarFlow hlam_pos.le hw₀.2.1 hw₀.2.2.1
    hw₀.alpha_nonneg hw₀.beta_nonneg hfg hz₀_ne
  have hvel_ge (s : ℝ) (hs : s ∈ Icc aJ bJ) :
      lam * η * ς₀ ≤ polarAngVel lam α β₀ f g s (planarFlow lam α β₀ f g 0 s z₀) := by
    set p := planarFlow lam α β₀ f g 0 s z₀
    have hbox := hr₀_box z₀ hrad.le s ⟨(le_max_left 0 _).trans hs.1, hs.2.trans (min_le_left T₀ _)⟩
    have hp_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := sum_sq_pos_iff.mpr ((planarFlow_eq_zero_iff hlam_pos.le
      hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg 0 s z₀).not.mpr hz₀_ne)
    have hαp : η * ς₀ * p.2 ^ 2 ≤ α s * (p.2 * f p.2) :=
      (by ring : η * ς₀ * p.2 ^ 2 = ς₀ * (η * p.2 ^ 2)).le.trans
        (mul_le_mul (hJ_ge s hs).1 (hδ p.2 hbox.2).1 (by positivity) (hw₀.alpha_nonneg s))
    have hβp : η * ς₀ * p.1 ^ 2 ≤ β₀ s * (p.1 * g p.1) :=
      (by ring : η * ς₀ * p.1 ^ 2 = ς₀ * (η * p.1 ^ 2)).le.trans
        (mul_le_mul (hJ_ge s hs).2 (hδ p.1 hbox.1).2 (by positivity) (hw₀.beta_nonneg s))
    rw [polarAngVel_def]; exact (le_div_iff₀ hp_pos).mpr (by rw [mul_add]; nlinarith)
  have hdiff : θ bJ - θ aJ = ∫ s in aJ..bJ,
      polarAngVel lam α β₀ f g s (planarFlow lam α β₀ f g 0 s z₀) := by
    simp only [θ, odePolarAngle_def]; linarith [integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (hvel_c.intervalIntegrable 0 aJ)
      (hvel_c.intervalIntegrable aJ bJ)]
  have hint := hdiff ▸ (((integral_const (a := aJ) (b := bJ) (lam * η * ς₀)).trans
    (by rw [smul_eq_mul, mul_comm])).symm.le.trans (integral_mono_on haJ_lt.le
      intervalIntegrable_const (hvel_c.intervalIntegrable aJ bJ) hvel_ge))
  have hθ0 := hmono (le_max_left 0 (t_hat - ε / 2))
  change odePolarAngle lam α β₀ f g (initFirstQuadAngle z₀) z₀ 0 ≤ θ aJ at hθ0
  rw [odePolarAngle_zero, initFirstQuadAngle_def] at hθ0
  have hlt : 2 * (ℓ : ℝ) * π < lam * η * ς₀ * (bJ - aJ) :=
    ((div_lt_iff₀ hden_pos).mp hlam_gt).trans_eq (by ring)
  linarith [arccos_nonneg (z₀.1 / euclidRad z₀), hmono (min_le_left T₀ (t_hat + ε / 2))]

/-! ### 2. Chaotic Dynamics under Degenerate Alternating Multi-Hump Weights -/
private def rq : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | n + 1, p => ((rq n p).2, -(rq n p).1)
private lemma rq4 (q : ℕ) (p : ℝ × ℝ) : rq (4 * q) p = p := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 4 * (q + 1) = (((4 * q + 1) + 1) + 1) + 1 by omega]; simp [rq, ih]
private lemma rqAbs {δ : ℝ} (n : ℕ) {p : ℝ × ℝ} (hx : |p.1| ≤ δ) (hy : |p.2| ≤ δ) :
    |(rq n p).1| ≤ δ ∧ |(rq n p).2| ≤ δ := by
  induction n with | zero => exact ⟨hx, hy⟩ | succ _ ih => simpa [rq] using ⟨ih.2, ih.1⟩
private lemma rqPol (n : ℕ) (ρ θ : ℝ) : rq n (ρ * cos θ, ρ * sin θ) =
    (ρ * cos (θ - (n : ℝ) * (π / 2)), ρ * sin (θ - (n : ℝ) * (π / 2))) := by
  induction n with
  | zero => simp [rq]
  | succ n ih =>
    rw [rq, ih, Nat.cast_add_one,
      show θ - ((n : ℝ) + 1) * (π / 2) = (θ - (n : ℝ) * (π / 2)) + -(π / 2) by ring,
      cos_add, sin_add, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
    exact Prod.ext (by ring) (by ring)
private lemma rqTurn {z : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} (hmono : Monotone θ) (hθc : Continuous θ)
    (hpol : ∀ s, z s = (euclidRad (z s) * cos (θ s), euclidRad (z s) * sin (θ s)))
    {n : ℕ} {u v : ℝ} (huv : u ≤ v)
    (hlo : (n : ℝ) * (π / 2) < θ u) (hhi : θ u ≤ ((n + 1 : ℕ) : ℝ) * (π / 2))
    (hcst : ∀ s ∈ Icc u v, (rq n (z s)).2 = (rq n (z u)).2)
    (hpos : 0 < (rq n (z u)).2) (hdrop : (rq n (z v)).1 < -(rq n (z v)).2) :
    0 < (rq (n + 1) (z v)).1 ∧ (rq (n + 1) (z v)).1 < (rq (n + 1) (z v)).2 ∧
      ((n + 1 : ℕ) : ℝ) * (π / 2) < θ v ∧ θ v < ((n + 2 : ℕ) : ℝ) * (π / 2) := by
  have hv_pos : 0 < (rq n (z v)).2 := hcst v ⟨huv, le_rfl⟩ ▸ hpos
  refine ⟨hv_pos, by dsimp [rq]; linarith, lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · have hw1 : 0 ≤ (rq n (z v)).1 := by
      rw [hpol v, rqPol]; exact mul_nonneg (sqrt_nonneg _) (cos_nonneg_of_mem_Icc
        ⟨by linarith [hlo, hmono huv, pi_pos], by push_cast at hle; linarith⟩)
    linarith
  · obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc huv hθc.continuousOn
      ⟨by push_cast at hhi ⊢; linarith [pi_pos], hge⟩
    have hw2 : (rq n (z s)).2 = 0 := by
      rw [hpol s, rqPol, show θ s - (n : ℝ) * (π / 2) = π by push_cast at hθs; linarith,
        sin_pi, mul_zero]
    linarith [hcst s hs]
/-- Degenerate alternating-hump chaotic dynamics: if `[0, T₀]` contains `ℓ = 2m` (`m ≥ 2`)
alternating positive `α`-humps on `[t₀ j, t₁ j]` and `β₀`-humps on `[t₂ j, t₃ j]` and `α ≡ 0` on
`[T₀, T]`, then for large `λ`, there is `K_λ > 0` (depending only on `α, β₀` on `[0, T₀]`) such
that any admissible `β` matching `β₀` on `[0, T₀]` with `∫_{T₀}^T β > K_λ` yields `(ℓ / 2)`-symbol
chaos. -/
theorem exists_chaoticDynamics_of_degenerateAlternatingWeights {T T₀ : ℝ} {α β₀ f g : ℝ → ℝ}
    {ℓ : ℕ} (hℓ_even : Even ℓ) (hℓ_ge : 4 ≤ ℓ) (hw₀ : AdmissibleWeights T α β₀)
    (hfg : AdmissibleNonlinearities f g) (hT₀ : 0 < T₀) (hT₀T : T₀ < T) (t₀ t₁ t₂ t₃ : Fin ℓ → ℝ)
    (hord_in : ∀ j : Fin ℓ, 0 ≤ t₀ j ∧ t₀ j < t₁ j ∧ t₁ j ≤ t₂ j ∧ t₂ j < t₃ j ∧ t₃ j ≤ T₀)
    (hord_step : ∀ (j : ℕ) (hj : j + 1 < ℓ), t₃ ⟨j, by omega⟩ ≤ t₀ ⟨j + 1, hj⟩)
    (hα_supp : ∀ t ∈ Icc 0 T₀, (∀ j : Fin ℓ, t ∉ Icc (t₀ j) (t₁ j)) → α t = 0)
    (hβ_supp : ∀ t ∈ Icc 0 T₀, (∀ j : Fin ℓ, t ∉ Icc (t₂ j) (t₃ j)) → β₀ t = 0)
    (hα_pos : ∀ j : Fin ℓ, 0 < ∫ s in t₀ j..t₁ j, α s)
    (hβ_pos : ∀ j : Fin ℓ, 0 < ∫ s in t₂ j..t₃ j, β₀ s)
    (hα_zero : ∀ t ∈ Icc T₀ T, α t = 0) :
    ∃ lam_star > 0, ∀ lam > lam_star, ∃ K_lam > 0,
      ∀ {β : ℝ → ℝ} (hw : AdmissibleWeights T α β),
      (∀ t ∈ Icc 0 T₀, β t = β₀ t) → K_lam < ∫ t in T₀..T, β t →
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
          ∃ (hlam_nn : 0 ≤ lam),
            InducesChaoticDynamics (ℓ / 2) (planarPoincareMap hlam_nn hw hfg) Q := by
  obtain ⟨m, rfl⟩ := hℓ_even
  have hm2 : 2 ≤ m := by omega
  rw [show (m + m) / 2 = m by omega]
  have hord_lt : ∀ {i k : Fin (m + m)}, i < k → t₃ i ≤ t₀ k := by
    intro ⟨i, hi⟩ ⟨k, hk⟩ hik; change i < k at hik
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hik) with rfl | hlt
      · exact hord_step i hk
      · have ho := hord_in ⟨k, by omega⟩
        exact (ih (by omega) hlt).trans
          ((ho.2.1.le.trans ho.2.2.1).trans (ho.2.2.2.1.le.trans (hord_step k hk)))
  have ht₂_mono : ∀ {i k : Fin (m + m)}, i ≤ k → t₂ i ≤ t₂ k := fun {i k} hik ↦
    (eq_or_lt_of_le hik).elim (· ▸ le_rfl) fun hlt ↦ by
      linarith [(hord_in i).2.2.2.1, hord_lt hlt, (hord_in k).2.1, (hord_in k).2.2.1]
  have hz_Icc {w : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous w)
      (h : ∀ s ∈ Ioo a b, w s = 0) : ∀ s ∈ Icc a b, w s = 0 := fun _ hs ↦
    closure_minimal (t := w ⁻¹' {0}) h (isClosed_singleton.preimage hc) (closure_Ioo hab.ne ▸ hs)
  have hβ_off (j : Fin (m + m)) {a : ℝ} (ha0 : 0 ≤ a) (haj : a ≤ t₀ j)
      (hprev : ∀ k : Fin (m + m), k < j → t₃ k ≤ a) : ∀ s ∈ Icc a (t₂ j), β₀ s = 0 := by
    have ho := hord_in j
    refine hz_Icc (by linarith) hw₀.2.2.1 (fun s hs ↦ hβ_supp s
      ⟨by linarith [hs.1], by linarith [hs.2, ho.2.2.2.1, ho.2.2.2.2]⟩ fun k hk ↦ ?_)
    rcases lt_or_ge k j with hlt | hge
    · linarith [hprev k hlt, hk.2, hs.1]
    · linarith [ht₂_mono hge, hk.1, hs.2]
  have hα_off (j : Fin (m + m)) {b : ℝ} (hbj : t₃ j ≤ b) (hbT : b ≤ T₀)
      (hnext : ∀ k : Fin (m + m), j < k → b ≤ t₀ k) : ∀ s ∈ Icc (t₂ j) b, α s = 0 := by
    have ho := hord_in j
    refine hz_Icc (by linarith) hw₀.2.1 (fun s hs ↦ hα_supp s
      ⟨by linarith [hs.1, ho.1, ho.2.1, ho.2.2.1], by linarith [hs.2]⟩ fun k hk ↦ ?_)
    rcases le_or_gt k j with hle | hgt
    · linarith [(hord_in k).2.2.1, ht₂_mono hle, hk.2, hs.1]
    · linarith [hnext k hgt, hk.1, hs.2]
  have int_sub {w : ℝ → ℝ} (hc : Continuous w) (hnn : ∀ s, 0 ≤ w s) {a c d b : ℝ}
      (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : ∫ s in c..d, w s ≤ ∫ s in a..b, w s := by
    have hi := fun u v ↦ hc.intervalIntegrable (μ := MeasureTheory.volume) u v
    linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hac fun s _ ↦ hnn s,
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hdb fun s _ ↦ hnn s,
      integral_add_adjacent_intervals (hi a c) (hi c d),
      integral_add_adjacent_intervals (hi a d) (hi d b)]
  obtain ⟨hη_pos, δ, hδ_pos, hδ⟩ := linLB hfg; let η := min (deriv f 0) (deriv g 0) / 2
  let mass : Fin (m + m) → ℝ := fun j ↦ min (∫ s in t₀ j..t₁ j, α s) (∫ s in t₂ j..t₃ j, β₀ s)
  obtain ⟨j_min, _, hj_min⟩ :=
    Finset.exists_min_image Finset.univ mass ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmass_pos : 0 < mass j_min := lt_min (hα_pos j_min) (hβ_pos j_min)
  let lam_star := 4 / (η * mass j_min)
  have hlam_star_pos : 0 < lam_star := div_pos (by norm_num) (mul_pos hη_pos hmass_pos)
  refine ⟨lam_star, hlam_star_pos, fun lam hlam_gt ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam_star_pos.trans hlam_gt
  obtain ⟨r₀, hr₀_pos, hr₀_box⟩ := exists_euclidRad_planarFlow_mem_box (T₀ := T₀) hlam_pos.le
    hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg hδ_pos
  have hc_gt : 4 ≤ lam * η * mass j_min := by
    have := (div_lt_iff₀ (mul_pos hη_pos hmass_pos)).mp hlam_gt; dsimp [η] at *; nlinarith
  have hmass (j : Fin (m + m)) : 4 ≤ lam * η * (∫ s in t₀ j..t₁ j, α s) ∧
      4 ≤ lam * η * (∫ s in t₂ j..t₃ j, β₀ s) :=
    ⟨hc_gt.trans (mul_le_mul_of_nonneg_left
        ((hj_min j (Finset.mem_univ j)).trans (min_le_left _ _)) (by positivity)),
     hc_gt.trans (mul_le_mul_of_nonneg_left
        ((hj_min j (Finset.mem_univ j)).trans (min_le_right _ _)) (by positivity))⟩
  refine chaosInner hm2 hlam_pos hw₀ hfg hT₀ hT₀T hα_zero (half_pos hr₀_pos)
    (half_le_self hr₀_pos.le) fun z₀ hx₀ hy₀ hrad ↦ ?_
  have hz₀_ne : z₀ ≠ (0, 0) := euclidRad_pos_iff.mp (hrad ▸ hr₀_pos)
  obtain ⟨hθ₀_Icc, hinit⟩ := initFirstQuadAngle_spec hx₀.1 hy₀ hz₀_ne
  let z := fun s ↦ planarFlow lam α β₀ f g 0 s z₀
  let θ := odePolarAngle lam α β₀ f g (initFirstQuadAngle z₀) z₀
  have hmono := monotone_odePolarAngle hlam_pos.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg
    hw₀.beta_nonneg hfg hz₀_ne (initFirstQuadAngle z₀)
  have hpol' (s : ℝ) := planarFlow_eq_euclidRad_polar hlam_pos.le hw₀.2.1 hw₀.2.2.1
    hw₀.alpha_nonneg hw₀.beta_nonneg hfg hz₀_ne hinit s
  have hθc : Continuous θ := Differentiable.continuous fun t ↦
    (hasDerivAt_odePolarAngle hlam_pos.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg
      hz₀_ne _ t).differentiableAt
  have hcomp (a b : ℝ) : z b = planarFlow lam α β₀ f g a b (z a) :=
    (planarFlow_comp hlam_pos.le hw₀.2.1 hw₀.2.2.1 hw₀.alpha_nonneg hw₀.beta_nonneg hfg 0 a b
      z₀).symm
  have hβ_sh {u v : ℝ} (huv : u ≤ v) (h0 : ∀ s ∈ Icc u v, β₀ s = 0) :
      (∀ s ∈ Icc u v, (z s).2 = (z u).2) ∧
        (z v).1 = (z u).1 - lam * f (z u).2 * ∫ s in u..v, α s :=
    ⟨fun s hs ↦ by rw [hcomp u s, planarFlow_on_beta_zero hw₀.2.1 hw₀.2.2.1 hfg.1 hfg.2.1
        (uIcc_of_le hs.1 ▸ fun r hr ↦ h0 r ⟨hr.1, hr.2.trans hs.2⟩)],
     by rw [hcomp u v, planarFlow_on_beta_zero hw₀.2.1 hw₀.2.2.1 hfg.1 hfg.2.1
        (uIcc_of_le huv ▸ h0)]⟩
  have hα_sh {u v : ℝ} (huv : u ≤ v) (h0 : ∀ s ∈ Icc u v, α s = 0) :
      (∀ s ∈ Icc u v, (z s).1 = (z u).1) ∧
        (z v).2 = (z u).2 + lam * g (z u).1 * ∫ s in u..v, β₀ s :=
    ⟨fun s hs ↦ by rw [hcomp u s, planarFlow_on_alpha_zero hw₀.2.1 hw₀.2.2.1 hfg.1 hfg.2.1
        (uIcc_of_le hs.1 ▸ fun r hr ↦ h0 r ⟨hr.1, hr.2.trans hs.2⟩)],
     by rw [hcomp u v, planarFlow_on_alpha_zero hw₀.2.1 hw₀.2.2.1 hfg.1 hfg.2.1
        (uIcc_of_le huv ▸ h0)]⟩
  have qstep (n : ℕ) {u v I : ℝ} {ψ : ℝ → ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T₀) (huv : u ≤ v)
      (hc : 0 ≤ (rq n (z u)).1 ∧ (rq n (z u)).1 < (rq n (z u)).2)
      (hlo : (n : ℝ) * (π / 2) < θ u) (hhi : θ u ≤ ((n + 1 : ℕ) : ℝ) * (π / 2))
      (hψ : ∀ r, |r| ≤ δ → η * r ^ 2 ≤ r * ψ r) (hI4 : 4 ≤ lam * η * I)
      (hcst : ∀ s ∈ Icc u v, (rq n (z s)).2 = (rq n (z u)).2)
      (hsh : (rq n (z v)).1 = (rq n (z u)).1 - lam * ψ ((rq n (z u)).2) * I) :
      (0 ≤ (rq (n + 1) (z v)).1 ∧ (rq (n + 1) (z v)).1 < (rq (n + 1) (z v)).2) ∧
        ((n + 1 : ℕ) : ℝ) * (π / 2) < θ v ∧ θ v ≤ ((n + 2 : ℕ) : ℝ) * (π / 2) := by
    set b := (rq n (z u)).2; have hb : 0 < b := lt_of_le_of_lt hc.1 hc.2
    have hbox_u := hr₀_box z₀ hrad.le u ⟨hu0, huT⟩
    have hψb : η * b ≤ ψ b := le_of_mul_le_mul_left
      (by dsimp [η] at *; nlinarith [hψ b (rqAbs n hbox_u.1 hbox_u.2).2]) hb
    have hI0 : 0 ≤ I :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ lam * η * I) (mul_pos hlam_pos hη_pos)
    have h4b : 4 * b ≤ lam * ψ b * I := ((mul_le_mul_of_nonneg_right hI4 hb.le).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψb hlam_pos.le) hI0)
    have hqt := rqTurn hmono hθc hpol' huv hlo hhi hcst hb
      (by rw [hsh, hcst v ⟨huv, le_rfl⟩]; linarith [hc.2])
    exact ⟨⟨hqt.1.le, hqt.2.1⟩, hqt.2.2.1, hqt.2.2.2.le⟩
  have hf_neg : ∀ r, |r| ≤ δ → η * r ^ 2 ≤ r * (-f (-r)) :=
    fun r hr ↦ by simpa using (hδ (-r) (by simpa)).1
  have hg_neg : ∀ r, |r| ≤ δ → η * r ^ 2 ≤ r * (-g (-r)) :=
    fun r hr ↦ by simpa using (hδ (-r) (by simpa)).2
  let u : ℕ → ℝ := fun q ↦ if h : q = 0 ∨ m < q then 0 else t₃ ⟨2 * q - 1, by omega⟩
  have hind : ∀ q ≤ m, u q ≤ T₀ ∧ (0 ≤ (z (u q)).1 ∧ (z (u q)).1 < (z (u q)).2) ∧
      2 * (q : ℝ) * π < θ (u q) ∧ θ (u q) ≤ 2 * (q : ℝ) * π + π / 2 := by
    intro q; induction q with
    | zero =>
      intro _; have hsq : z₀.1 ^ 2 + z₀.2 ^ 2 = r₀ ^ 2 := by
        rw [← hrad, euclidRad_def, sq_sqrt (by positivity)]
      have hθ0_pos : 0 < initFirstQuadAngle z₀ :=
        arccos_pos.mpr ((div_lt_one (hrad ▸ hr₀_pos)).mpr (by linarith [hx₀.2]))
      simpa [u, z, θ] using
        ⟨hT₀.le, ⟨hx₀.1, by nlinarith [hx₀.1, hx₀.2, hy₀, hr₀_pos]⟩, hθ0_pos, hθ₀_Icc.2⟩
    | succ q ih =>
      intro hqm; obtain ⟨huT, hc0, hlo0, hhi0⟩ := ih (by omega)
      let j1 : Fin (m + m) := ⟨2 * q, by omega⟩; let j2 : Fin (m + m) := ⟨2 * q + 1, by omega⟩
      have ho1 := hord_in j1; have ho2 := hord_in j2
      have hstep12 : t₃ j1 ≤ t₀ j2 := hord_lt (Fin.lt_def.mpr (by dsimp [j1, j2]; omega))
      have huq : 0 ≤ u q ∧ u q ≤ t₀ j1 ∧ ∀ k : Fin (m + m), k < j1 → t₃ k ≤ u q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp only [u, true_or, ↓reduceDIte]
          exact ⟨le_rfl, ho1.1, fun k hk ↦ absurd (Fin.lt_def.mp hk) (by dsimp [j1]; omega)⟩
        · let j0 : Fin (m + m) := ⟨2 * q - 1, by omega⟩
          have huq_eq : u q = t₃ j0 := by
            simp only [u, j0, show ¬(q = 0 ∨ m < q) by omega, ↓reduceDIte]
          have ho0 := hord_in j0; rw [huq_eq]
          refine ⟨by linarith, hord_lt (Fin.lt_def.mpr (by dsimp [j0, j1]; omega)), fun k hk ↦ ?_⟩
          have hle : k ≤ j0 :=
            Fin.le_def.mpr (by have := Fin.lt_def.mp hk; dsimp [j0, j1] at *; omega)
          exact (eq_or_lt_of_le hle).elim (· ▸ le_rfl) fun hlt ↦ by linarith [hord_lt hlt]
      have huv1 : u q ≤ t₂ j1 := huq.2.1.trans (ho1.2.1.le.trans ho1.2.2.1)
      obtain ⟨hy_c1, hzx1⟩ := hβ_sh huv1 (hβ_off j1 huq.1 huq.2.1 huq.2.2)
      have hA1 : 4 ≤ lam * η * ∫ s in u q..t₂ j1, α s := (hmass j1).1.trans
        (mul_le_mul_of_nonneg_left
          (int_sub hw₀.2.1 hw₀.alpha_nonneg huq.2.1 ho1.2.1.le ho1.2.2.1) (by positivity))
      have hq1 := qstep (4 * q) huq.1 huT huv1 (by simpa [rq4] using hc0)
        (by push_cast; linarith) (by push_cast; linarith) (fun r hr ↦ (hδ r hr).1) hA1
        (fun s hs ↦ by simpa [rq4] using hy_c1 s hs) (by simpa [rq4] using hzx1)
      have huv2 : t₂ j1 ≤ t₀ j2 := ho1.2.2.2.1.le.trans hstep12
      obtain ⟨hx_c2, hzy2⟩ := hα_sh huv2 (hα_off j1 hstep12 (by linarith) fun k hk ↦ by
        have hle : j2 ≤ k :=
          Fin.le_def.mpr (by have := Fin.lt_def.mp hk; dsimp [j1, j2] at *; omega)
        exact (eq_or_lt_of_le hle).elim (· ▸ le_rfl) fun hlt ↦
          by linarith [hord_lt hlt, ho2.2.1, ho2.2.2.1, ho2.2.2.2.1])
      have hB1 : 4 ≤ lam * η * ∫ s in t₂ j1..t₀ j2, β₀ s := (hmass j1).2.trans
        (mul_le_mul_of_nonneg_left
          (int_sub hw₀.2.2.1 hw₀.beta_nonneg le_rfl ho1.2.2.2.1.le hstep12) (by positivity))
      have hq2 := qstep (4 * q + 1) (by linarith) (by linarith) huv2 hq1.1 hq1.2.1 hq1.2.2 hg_neg
        hB1 (fun s hs ↦ by simpa [rq, rq4] using congrArg Neg.neg (hx_c2 s hs))
        (by simp only [rq, rq4, neg_neg]; rw [hzy2]; ring)
      have huv3 : t₀ j2 ≤ t₂ j2 := ho2.2.1.le.trans ho2.2.2.1
      obtain ⟨hy_c3, hzx3⟩ := hβ_sh huv3 (hβ_off j2 ho2.1 le_rfl fun _ hk ↦ hord_lt hk)
      have hA2 : 4 ≤ lam * η * ∫ s in t₀ j2..t₂ j2, α s := (hmass j2).1.trans
        (mul_le_mul_of_nonneg_left
          (int_sub hw₀.2.1 hw₀.alpha_nonneg le_rfl ho2.2.1.le ho2.2.2.1) (by positivity))
      have hq3 := qstep (4 * q + 2) ho2.1 (by linarith) huv3 hq2.1 hq2.2.1 hq2.2.2 hf_neg hA2
        (fun s hs ↦ by simpa [rq, rq4] using congrArg Neg.neg (hy_c3 s hs))
        (by simp only [rq, rq4, neg_neg]; rw [hzx3]; ring)
      have huv4 : t₂ j2 ≤ t₃ j2 := ho2.2.2.2.1.le
      obtain ⟨hx_c4, hzy4⟩ := hα_sh huv4 (hα_off j2 le_rfl ho2.2.2.2.2 fun _ hk ↦ hord_lt hk)
      have hq4 := qstep (4 * q + 3) (by linarith) (by linarith) huv4 hq3.1 hq3.2.1 hq3.2.2
        (fun r hr ↦ (hδ r hr).2) (hmass j2).2
        (fun s hs ↦ by simpa [rq, rq4] using hx_c4 s hs)
        (by simp only [rq, rq4, neg_neg]; rw [hzy4]; ring)
      have hidx : (⟨2 * (q + 1) - 1, by omega⟩ : Fin (m + m)) = j2 := Fin.ext (by dsimp [j2]; omega)
      have hu1_eq : u (q + 1) = t₃ j2 := by
        simp only [u, show ¬(q + 1 = 0 ∨ m < q + 1) by omega, ↓reduceDIte, hidx]
      rw [hu1_eq]; exact ⟨ho2.2.2.2.2,
        by simpa [show 4 * q + 3 + 1 = 4 * (q + 1) by omega, rq4] using hq4.1,
        by push_cast at hq4 ⊢; linarith [hq4.2.1], by push_cast at hq4 ⊢; linarith [hq4.2.2]⟩
  obtain ⟨hu_m, _, hθ_m, _⟩ := hind m le_rfl; exact hθ_m.trans_le (hmono hu_m)

/-! ### 3. Volterra Coexistence Chaos and Smooth Periodic Bump Witnesses -/
/-- Logarithmic conjugacy transfer: chaotic dynamics of `planarPoincareMap` for `logVolterraField`
on `ℓ ≥ 2` symbols produces positive subharmonic coexistence states of minimal period `n * T`. -/
theorem exists_subharmonic_coexistenceStates_of_chaoticLogVolterra {T lam : ℝ} {α β : ℝ → ℝ}
    {ℓ : ℕ} (hlam : 0 ≤ lam) (hw : AdmissibleWeights T α β) {Q : Set (ℝ × ℝ)}
    (hchaos : InducesChaoticDynamics ℓ
      (planarPoincareMap hlam hw admissibleNonlinearities_expSubOne) Q) {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : ℝ → ℝ × ℝ, IsCoexistenceState ((n : ℝ) * T) lam α β z ∧
      HasMinimalPeriodMultiple n T z := by
  have hℓ2 : 2 ≤ ℓ := hchaos.1
  let s : ℤ → Fin ℓ := fun i ↦ if i % (n : ℤ) = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hs_min : ∀ d : ℕ, 1 ≤ d → d < n → ∃ i : ℤ, s (i + (d : ℤ)) ≠ s i := fun d hd hdn ↦
    ⟨0, by
      have hd_mod : (0 + (d : ℤ)) % (n : ℤ) ≠ 0 := by
        rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      simp only [s, Int.zero_emod, ↓reduceIte, hd_mod]
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  obtain ⟨w₀, _, hw_fix, hw_min⟩ := exists_minimalPeriod_of_inducesChaoticDynamics hchaos
    (by omega : 1 ≤ n) s (fun i ↦ by simp only [s, Int.add_emod_right]) hs_min
  let w := fun t ↦ planarFlow lam α β expSubOne expSubOne 0 t w₀; let z := expCoord ∘ w
  have hw_per : IsPeriodicSol ((n : ℝ) * T) (logVolterraField lam α β) w :=
    (periodic_sol_iff_poincare_fixed hlam hw admissibleNonlinearities_expSubOne (by omega : 1 ≤ n)
      w₀).mp hw_fix
  have hz_coex : IsCoexistenceState ((n : ℝ) * T) lam α β z :=
    isCoexistenceState_expCoord_iff.mpr hw_per
  have hz_min : ∀ d : ℕ, 1 ≤ d → d < n → ¬ Periodic z ((d : ℝ) * T) := fun d hd hdn hper ↦
    hw_min d hd hdn ((periodic_sol_iff_poincare_fixed hlam hw admissibleNonlinearities_expSubOne hd
      w₀).mpr ⟨fun t ↦ expCoord_injective (hper t), hw_per.2⟩)
  refine ⟨z, hz_coex, ⟨by omega, ?_, hz_coex.1.1, hz_min⟩⟩
  by_contra hnc; rw [isNonconstantSol_iff] at hnc; push Not at hnc
  exact hz_min 1 le_rfl hn fun t ↦ by rw [hnc (t + (1 : ℕ) * T), hnc t]
private noncomputable def posSq (u : ℝ) : ℝ := (max 0 u) ^ 2
private lemma cdPosSq : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  have hd (u : ℝ) : HasDerivAt posSq (2 * max 0 u) u := by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · rw [max_eq_left hlt.le, mul_zero]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by simp [posSq, max_eq_left hx.le])
    · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add, show posSq 0 = 0 by simp [posSq], sub_zero, smul_eq_mul]
      exact (le_total t 0).elim (fun h ↦ by simp [posSq, max_eq_left h]) fun h ↦ by
        rw [posSq, max_eq_right h, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
          show |t|⁻¹ * |t| ^ 2 = |t| by field_simp [abs_ne_zero.mpr ht]]
    · rw [max_eq_right hgt.le]
      exact ((hasDerivAt_pow 2 u).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by simp [posSq, max_eq_right hx.le])
  exact ⟨fun u ↦ (hd u).differentiableAt,
    (show deriv posSq = fun u ↦ 2 * max 0 u from funext fun u ↦ (hd u).deriv) ▸ by fun_prop⟩
private noncomputable def cbump (T a b t : ℝ) : ℝ :=
  posSq (cos (2 * π / T * (t - (a + b) / 2)) - cos (π * (b - a) / T))
private lemma cdCbump (T a b : ℝ) : ContDiff ℝ 1 (cbump T a b) := cdPosSq.comp (by fun_prop)
private lemma perCbump {T : ℝ} (hT : T ≠ 0) (a b : ℝ) : Periodic (cbump T a b) T :=
  fun t ↦ by simp only [cbump, show 2 * π / T * (t + T - (a + b) / 2) =
    2 * π / T * (t - (a + b) / 2) + 2 * π by field_simp [hT]; ring, cos_add_two_pi]
private lemma zeroCbump {T a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    (ht : t ∈ Icc 0 T) (hout : t ≤ a ∨ b ≤ t) : cbump T a b t = 0 := by
  have hT : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab hbT)
  have hθ0 : 0 ≤ π * (b - a) / T := div_nonneg (mul_nonneg pi_pos.le (sub_pos.mpr hab).le) hT.le
  let u := |t - (a + b) / 2|; let θ := 2 * π / T * u
  have hu_ge : (b - a) / 2 ≤ u := by
    rw [le_abs]; rcases hout with h | h <;> [right; left] <;> linarith
  have hu_le : u ≤ T - (b - a) / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hθ1 : π * (b - a) / T ≤ θ :=
    (show π * (b - a) / T = 2 * π / T * ((b - a) / 2) by field_simp [hT.ne']) ▸
      mul_le_mul_of_nonneg_left hu_ge (by positivity)
  have hθ2 : θ ≤ 2 * π - π * (b - a) / T :=
    (show 2 * π - π * (b - a) / T = 2 * π / T * (T - (b - a) / 2) by field_simp [hT.ne']) ▸
      mul_le_mul_of_nonneg_left hu_le (by positivity)
  have hφ : cos (2 * π / T * (t - (a + b) / 2)) ≤ cos (π * (b - a) / T) := by
    have heq : cos (2 * π / T * (t - (a + b) / 2)) = cos θ := by
      rw [← cos_abs (2 * π / T * (t - (a + b) / 2)), abs_mul, abs_of_nonneg (by positivity)]
    rw [heq]; exact (le_total θ π).elim (fun h ↦ cos_le_cos_of_nonneg_of_le_pi hθ0 h hθ1)
      fun h ↦ (cos_two_pi_sub θ) ▸ cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)
  rw [cbump, posSq, max_eq_left (sub_nonpos.mpr hφ), zero_pow two_ne_zero]
private lemma intCbumpPos {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T) :
    0 < ∫ t in a..b, cbump T a b t := by
  have hT : 0 < T := lt_of_le_of_lt ha (lt_of_lt_of_le hab hbT)
  have hθ_pos : 0 < π * (b - a) / T := div_pos (mul_pos pi_pos (sub_pos.mpr hab)) hT
  have hlt1 : cos (π * (b - a) / T) < 1 := cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩
    ⟨hθ_pos.le, (div_le_iff₀ hT).mpr (by nlinarith [pi_pos])⟩ hθ_pos
  exact intervalIntegral.integral_pos hab (cdCbump T a b).continuous.continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
      dsimp [cbump, posSq]
      rw [sub_self, mul_zero, cos_zero, max_eq_right (by linarith)]; positivity⟩
private lemma boostBeta {T T₀ K_lam : ℝ} {α β₀ ψ : ℝ → ℝ} (hT₀T : T₀ ≤ T)
    (hw0 : AdmissibleWeights T α β₀) (hβ₀_c1 : ContDiff ℝ 1 β₀) (hψ_c1 : ContDiff ℝ 1 ψ)
    (hψ_per : Periodic ψ T) (hψ_nn : ∀ t, 0 ≤ ψ t) (hψ_zero : ∀ t ∈ Icc 0 T₀, ψ t = 0)
    (hψ_int : 0 < ∫ t in T₀..T, ψ t) :
    ∃ β : ℝ → ℝ, AdmissibleWeights T α β ∧ ContDiff ℝ 1 β ∧
      (∀ t ∈ Icc 0 T₀, β t = β₀ t) ∧ K_lam < ∫ t in T₀..T, β t := by
  let M := max (K_lam / ∫ t in T₀..T, ψ t) 0 + 1; have hM_nn : 0 ≤ M := by positivity
  refine ⟨fun t ↦ β₀ t + M * ψ t, ⟨hw0.1, hw0.2.1,
    hβ₀_c1.continuous.add (continuous_const.mul hψ_c1.continuous), hw0.2.2.2.1,
    fun t ↦ by simp [hw0.2.2.2.2.1 t, hψ_per t],
    fun t ↦ ⟨hw0.alpha_nonneg t, add_nonneg (hw0.beta_nonneg t) (mul_nonneg hM_nn (hψ_nn t))⟩⟩,
    hβ₀_c1.add (contDiff_const.mul hψ_c1), fun t ht ↦ by simp [hψ_zero t ht], ?_⟩
  rw [intervalIntegral.integral_add (hβ₀_c1.continuous.intervalIntegrable _ _)
      ((hψ_c1.continuous.intervalIntegrable _ _).const_mul M), intervalIntegral.integral_const_mul]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hT₀T
      fun t _ ↦ hw0.beta_nonneg t,
    (div_lt_iff₀ hψ_int).mp
      (lt_of_le_of_lt (le_max_left (K_lam / ∫ t in T₀..T, ψ t) 0) (lt_add_one _))]
/-- Smooth intended-domain witness of overlapping periodic weights inducing chaotic dynamics on
`ℓ ≥ 2` symbols for `logVolterraField`. -/
theorem exists_smoothPeriodicWeights_chaoticLogVolterra_overlapping {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (α β : ℝ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (hw : AdmissibleWeights (2 * π) α β),
      ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧
        (∃ t ∈ Icc 0 π, 0 < α t * β t) ∧ (∀ t ∈ Icc π (2 * π), α t = 0) ∧
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
          InducesChaoticDynamics ℓ
            (planarPoincareMap hlam hw admissibleNonlinearities_expSubOne) Q := by
  let α := cbump (2 * π) 0 π; have h2pi : 0 < 2 * π := by positivity
  have hα_c1 : ContDiff ℝ 1 α := cdCbump ..
  have hα_zero : ∀ t ∈ Icc π (2 * π), α t = 0 := fun t ht ↦ zeroCbump le_rfl pi_pos
    (by linarith [pi_pos]) ⟨by linarith [ht.1, pi_pos], ht.2⟩ (Or.inr ht.1)
  have hw0 : AdmissibleWeights (2 * π) α (fun _ ↦ 1) := ⟨h2pi, hα_c1.continuous, continuous_const,
    perCbump h2pi.ne' 0 π, fun _ ↦ rfl, fun _ ↦ ⟨sq_nonneg _, zero_le_one⟩⟩
  have hov : 0 < α (π / 2) * (1 : ℝ) := by
    dsimp [α, cbump, posSq]
    rw [show (π / 2 - (0 + π) / 2 : ℝ) = 0 by ring, mul_zero, cos_zero,
      show π * (π - 0) / (2 * π) = π / 2 by rw [sub_zero]; field_simp [pi_pos.ne'], cos_pi_div_two]
    norm_num
  obtain ⟨lam_star, _, hmain⟩ := exists_chaoticDynamics_of_overlappingWeights hℓ hw0
    admissibleNonlinearities_expSubOne pi_pos (by linarith [pi_pos])
    ⟨π / 2, ⟨by positivity, by linarith [pi_pos]⟩, hov⟩ hα_zero
  obtain ⟨K_lam, _, hK⟩ := hmain (lam_star + 1) (lt_add_one _)
  obtain ⟨β, hwM, hβ_c1, hβ_eq, hβi⟩ := boostBeta (K_lam := K_lam) (by linarith [pi_pos])
    hw0 contDiff_const (cdCbump ..) (perCbump h2pi.ne' π (2 * π)) (fun _ ↦ sq_nonneg _)
    (fun t ht ↦ zeroCbump pi_pos.le (by linarith [pi_pos]) le_rfl
      ⟨ht.1, by linarith [ht.2, pi_pos]⟩ (Or.inl ht.2))
    (intCbumpPos pi_pos.le (by linarith [pi_pos]) le_rfl)
  obtain ⟨Q, hQc, hQs, hlam_nn, hch⟩ := hK hwM hβ_eq hβi
  exact ⟨α, β, lam_star + 1, hlam_nn, hwM, hα_c1, hβ_c1, ⟨π / 2,
    ⟨by positivity, by linarith [pi_pos]⟩,
    by rw [hβ_eq (π / 2) ⟨by positivity, by linarith [pi_pos]⟩]; exact hov⟩,
    hα_zero, Q, hQc, hQs, hch⟩
/-- Smooth intended-domain witness of degenerate alternating periodic weights inducing chaotic
dynamics on `ℓ / 2` symbols (`Even ℓ`, `4 ≤ ℓ`) for `logVolterraField`. -/
theorem exists_smoothPeriodicWeights_chaoticLogVolterra_degenerate {ℓ : ℕ} (hℓ_even : Even ℓ)
    (hℓ_ge : 4 ≤ ℓ) :
    ∃ (T T₀ : ℝ) (α β : ℝ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (hw : AdmissibleWeights T α β),
      0 < T₀ ∧ T₀ < T ∧ ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧ (∀ t ∈ Icc T₀ T, α t = 0) ∧
        ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ Q ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
          InducesChaoticDynamics (ℓ / 2)
            (planarPoincareMap hlam hw admissibleNonlinearities_expSubOne) Q := by
  let T₀ : ℝ := 2 * (ℓ : ℝ); let T : ℝ := 2 * (ℓ : ℝ) + 1
  have hT₀ : 0 < T₀ := by dsimp [T₀]; exact_mod_cast (by omega : 0 < 2 * ℓ)
  have hT₀T : T₀ < T := lt_add_one _; have hT : 0 < T := hT₀.trans hT₀T
  let t₀ : Fin ℓ → ℝ := fun j ↦ 2 * (j : ℝ); let t₁ : Fin ℓ → ℝ := fun j ↦ 2 * (j : ℝ) + 1
  let t₃ : Fin ℓ → ℝ := fun j ↦ 2 * (j : ℝ) + 2
  let α : ℝ → ℝ := fun t ↦ ∑ j : Fin ℓ, cbump T (t₀ j) (t₁ j) t
  let β₀ : ℝ → ℝ := fun t ↦ ∑ j : Fin ℓ, cbump T (t₁ j) (t₃ j) t
  have hord_in (j : Fin ℓ) : 0 ≤ t₀ j ∧ t₀ j < t₁ j ∧ t₁ j ≤ t₁ j ∧ t₁ j < t₃ j ∧ t₃ j ≤ T₀ := by
    have : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast j.isLt
    dsimp [t₀, t₁, t₃, T₀]; exact ⟨by positivity, by linarith, le_rfl, by linarith, by linarith⟩
  have hα_c1 : ContDiff ℝ 1 α := ContDiff.sum fun _ _ ↦ cdCbump ..
  have hβ₀_c1 : ContDiff ℝ 1 β₀ := ContDiff.sum fun _ _ ↦ cdCbump ..
  have hw0 : AdmissibleWeights T α β₀ := ⟨hT, hα_c1.continuous, hβ₀_c1.continuous,
    fun t ↦ Finset.sum_congr rfl fun j _ ↦ perCbump hT.ne' (t₀ j) (t₁ j) t,
    fun t ↦ Finset.sum_congr rfl fun j _ ↦ perCbump hT.ne' (t₁ j) (t₃ j) t,
    fun _ ↦ ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩⟩
  have supp_sum (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 T)
      (hm : ∀ j : Fin ℓ, t ∉ Icc (2 * (j : ℝ) + a) (2 * (j : ℝ) + a + 1)) :
      (∑ j : Fin ℓ, cbump T (2 * (j : ℝ) + a) (2 * (j : ℝ) + a + 1) t) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hj : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast j.isLt
      have hout : t ≤ 2 * (j : ℝ) + a ∨ 2 * (j : ℝ) + a + 1 ≤ t := by
        rcases not_and_or.mp (hm j) with h | h <;> [left; right] <;> linarith
      exact zeroCbump (by positivity) (by linarith) (by dsimp [T]; linarith) ht hout
  have single_pos (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : Fin ℓ) :
      0 < ∫ s in (2 * (j : ℝ) + a)..(2 * (j : ℝ) + a + 1),
        (∑ k : Fin ℓ, cbump T (2 * (k : ℝ) + a) (2 * (k : ℝ) + a + 1) s) := by
    have hj : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast j.isLt
    exact (intCbumpPos (by positivity) (by linarith) (by dsimp [T]; linarith)).trans_le
      (integral_mono_on (by linarith) ((cdCbump ..).continuous.intervalIntegrable _ _)
        ((ContDiff.sum fun _ _ ↦ cdCbump ..).continuous.intervalIntegrable _ _)
        fun s _ ↦ Finset.single_le_sum
          (f := fun k : Fin ℓ ↦ cbump T (2 * (k : ℝ) + a) (2 * (k : ℝ) + a + 1) s)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hα_zero : ∀ t ∈ Icc T₀ T, α t = 0 := fun t ht ↦ by
    simpa [α, t₀, t₁] using supp_sum 0 le_rfl zero_le_one t ⟨hT₀.le.trans ht.1, ht.2⟩ fun j hj ↦ by
      have : (j : ℝ) + 1 ≤ ℓ := by exact_mod_cast j.isLt
      dsimp [T₀] at ht; linarith [ht.1, hj.2]
  obtain ⟨lam_star, _, hmain⟩ := exists_chaoticDynamics_of_degenerateAlternatingWeights hℓ_even
    hℓ_ge hw0 admissibleNonlinearities_expSubOne hT₀ hT₀T t₀ t₁ t₁ t₃ hord_in
    (fun j _ ↦ by dsimp [t₀, t₃]; push_cast; linarith)
    (fun t ht hm ↦ by
      simpa [α, t₀, t₁] using supp_sum 0 le_rfl zero_le_one t ⟨ht.1, ht.2.trans hT₀T.le⟩
        (by simpa [t₀, t₁] using hm))
    (fun t ht hm ↦ by
      simpa [β₀, t₁, t₃, add_assoc, one_add_one_eq_two] using supp_sum 1 zero_le_one le_rfl t
        ⟨ht.1, ht.2.trans hT₀T.le⟩ (by simpa [t₁, t₃, add_assoc, one_add_one_eq_two] using hm))
    (fun j ↦ by simpa [α, t₀, t₁] using single_pos 0 le_rfl zero_le_one j)
    (fun j ↦ by
      simpa [β₀, t₁, t₃, add_assoc, one_add_one_eq_two] using single_pos 1 zero_le_one le_rfl j)
    hα_zero
  obtain ⟨K_lam, _, hK⟩ := hmain (lam_star + 1) (lt_add_one _)
  obtain ⟨β, hwM, hβ_c1, hβ_eq, hβi⟩ := boostBeta (K_lam := K_lam) hT₀T.le hw0 hβ₀_c1
    (cdCbump ..) (perCbump hT.ne' T₀ T) (fun _ ↦ sq_nonneg _)
    (fun t ht ↦ zeroCbump hT₀.le hT₀T le_rfl ⟨ht.1, ht.2.trans hT₀T.le⟩ (Or.inl ht.2))
    (intCbumpPos hT₀.le hT₀T le_rfl)
  obtain ⟨Q, hQc, hQs, hlam_nn, hch⟩ := hK hwM hβ_eq hβi
  exact ⟨T, T₀, α, β, lam_star + 1, hlam_nn, hwM, hT₀, hT₀T, hα_c1, hβ_c1,
    hα_zero, Q, hQc, hQs, hch⟩

end Papers.arxiv_2212_11280
