module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.RadialAsymptotics
public import Papers.arxiv_2203_02950.OscillatoryMaxima

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Minimum-Time Implicit Function Theorem (Lemma 6) and Oscillatory Radial Structure

Formalizes the minimum-time return $\hat{\mathcal{T}}^*(\theta_0)$ to the $n$-th primary-distance
minimum near $\pi$, its deck $\pi$-periodicity and uniform $\theta_0$-Lipschitz continuity, the
order-$6$ asymptotic expansion of Lemma 6, and the instantiation of the oscillatory $n$-maxima and
global $n$-th collision-time uniqueness theorems for `fullEjectionRTBP` and `fullEjectionHill`
under standard Lean axioms.

## Main declarations

- `xiTimeMax`, `timeRemConst`, `timeLipConst`.
- `tStarRTBP`, `tStarHill`, `tStarRTBP_add_pi`, `tStarHill_add_pi`.
- `tStarRTBP_spec`, `tStarHill_spec`, `abs_tStarRTBP_sub_tStarRTBP_le`,
  `abs_tStarHill_sub_tStarHill_le`, `continuous_tStarRTBP`, `continuous_tStarHill`.
- `abs_tStarRTBP_sub_asymp_le`, `abs_tStarHill_sub_asymp_le` (Lemma 6).
- `oscillatory_fullEjectionRTBP`, `oscillatory_fullEjectionHill`,
  `eq_nth_min_of_first_collision_rtbp`, `eq_nth_min_of_first_collision_hill`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7, Lemma 6 (`main.tex:1552–1631`): `tStarRTBP`, `tStarRTBP_spec`,
  `abs_tStarRTBP_sub_asymp_le`.
- Section 8 (`main.tex:1715–1741`): `tStarHill`, `tStarHill_spec`,
  `abs_tStarHill_sub_asymp_le`.

## Formalization Notes

None (Lemma 6 uses only the exact position components $\mathcal{U}_6^e(\pi)$, $\mathcal{V}_6^e(\pi)$
of Lemma 5 together with $\mathcal{U}_0^e(\pi) = \mathcal{V}_0^e(\pi) = 0$).
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Thresholds, constants, and canonical `tStar` selectors -/

/-- Small-parameter threshold `1 / 200` for minimum-time and oscillatory radial bounds. -/
def xiTimeMax : ℝ := 1 / 200
theorem xiTimeMax_def : xiTimeMax = 1 / 200 := by rfl
theorem xiTimeMax_pos : 0 < xiTimeMax := by norm_num [xiTimeMax_def]
theorem xiTimeMax_le_pertXiMax : xiTimeMax ≤ pertXiMax := by
  rw [xiTimeMax_def, pertXiMax_def]

/-- Order-`8` remainder constant `5 × 10¹¹` for Lemma 6 (`|tStar - π - t₁*| ≤ C α |ξ|^8 / n²`). -/
def timeRemConst : ℝ := 500000000000
theorem timeRemConst_def : timeRemConst = 500000000000 := by rfl
theorem timeRemConst_pos : 0 < timeRemConst := by norm_num [timeRemConst_def]

/-- Uniform `θ₀`-Lipschitz constant `2 × 10¹¹` (`radLipConst`) for `n^2 * |t*(θ₁) - t*(θ₂)|`. -/
def timeLipConst : ℝ := 200000000000
theorem timeLipConst_def : timeLipConst = 200000000000 := by rfl
theorem timeLipConst_pos : 0 < timeLipConst := by norm_num [timeLipConst_def]

/-- Canonical minimum-time return $\hat{\mathcal{T}}^*(\theta_0)$ near $\pi$ for the RTBP. -/
def tStarRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  implicitRootIcc (fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T))
    Real.pi (Real.pi / (12 * (n : ℝ)))

theorem tStarRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    tStarRTBP μ n ξ θ₀ =
      implicitRootIcc (fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T))
        Real.pi (Real.pi / (12 * (n : ℝ))) := by rfl

/-- Canonical minimum-time return $\hat{\mathcal{T}}^*(\theta_0)$ near $\pi$ (Hill). -/
def tStarHill (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  implicitRootIcc (fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T))
    Real.pi (Real.pi / (12 * (n : ℝ)))

theorem tStarHill_def (n : ℕ) (ξ θ₀ : ℝ) :
    tStarHill n ξ θ₀ =
      implicitRootIcc (fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T))
        Real.pi (Real.pi / (12 * (n : ℝ))) := by rfl

/-! ### 2. Deck `π`-periodicity of `tStar` -/

private lemma tStar_window_subset_Icc_two_pi {n : ℕ} (hn : 1 ≤ n) :
    Icc (Real.pi - Real.pi / (12 * (n : ℝ))) (Real.pi + Real.pi / (12 * (n : ℝ))) ⊆
      Icc 0 (2 * Real.pi) := fun T hT ↦ by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  exact ⟨by linarith [hT.1, Real.pi_pos], by linarith [hT.2, Real.pi_pos]⟩

private lemma tStar_window_subset_Ioo_two_pi {n : ℕ} (hn : 1 ≤ n) :
    Icc (Real.pi - Real.pi / (12 * (n : ℝ))) (Real.pi + Real.pi / (12 * (n : ℝ))) ⊆
      Ioo 0 (2 * Real.pi) := fun T hT ↦ by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  exact ⟨by linarith [hT.1, Real.pi_pos], by linarith [hT.2, Real.pi_pos]⟩

private lemma implicitRootIcc_congr {g₁ g₂ : ℝ → ℝ} {T₀ δ : ℝ}
    (h : Set.EqOn g₁ g₂ (Icc (T₀ - δ) (T₀ + δ))) :
    implicitRootIcc g₁ T₀ δ = implicitRootIcc g₂ T₀ δ := by
  have hex : (∃ t ∈ Icc (T₀ - δ) (T₀ + δ), g₁ t = 0) ↔
      (∃ t ∈ Icc (T₀ - δ) (T₀ + δ), g₂ t = 0) :=
    ⟨fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, (h ht).symm.trans hz⟩,
     fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, (h ht).trans hz⟩⟩
  rw [implicitRootIcc_def, implicitRootIcc_def]
  split_ifs with h1 h2 h2
  · have hcongr : ∀ p q : ℝ → Prop, p = q →
        ∀ (hp : ∃ t, p t) (hq : ∃ t, q t), hp.choose = hq.choose := by
      rintro p _ rfl hp hq; rfl
    exact hcongr _ _ (funext fun t ↦ propext (and_congr_right fun ht ↦ by rw [h ht])) h1 h2
  · exact absurd (hex.mp h1) h2
  · exact absurd (hex.mpr h2) h1
  · rfl

/-- Deck `π`-periodicity of `tStarRTBP` in `θ₀`. -/
theorem tStarRTBP_add_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    tStarRTBP μ n ξ (θ₀ + Real.pi) = tStarRTBP μ n ξ θ₀ := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [tStarRTBP_def, tStarRTBP_def]
    simp only [Nat.cast_zero, mul_zero, div_zero]
    exact implicitRootIcc_congr fun T hT ↦ by
      have hpi : T = Real.pi := by linarith [hT.1, hT.2]
      subst hpi
      rw [fullEjectionRTBP_add_pi μ 0 ξ θ₀ Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
        scaledSqDistDeriv_neg]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [tStarRTBP_def, tStarRTBP_def]
    exact implicitRootIcc_congr fun T hT ↦ by
      rw [fullEjectionRTBP_add_pi μ n ξ θ₀ T (tStar_window_subset_Icc_two_pi hn hT),
        scaledSqDistDeriv_neg]

/-- Deck `π`-periodicity of `tStarHill` in `θ₀`. -/
theorem tStarHill_add_pi (n : ℕ) (ξ θ₀ : ℝ) :
    tStarHill n ξ (θ₀ + Real.pi) = tStarHill n ξ θ₀ := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [tStarHill_def, tStarHill_def]
    simp only [Nat.cast_zero, mul_zero, div_zero]
    exact implicitRootIcc_congr fun T hT ↦ by
      have hpi : T = Real.pi := by linarith [hT.1, hT.2]
      subst hpi
      rw [fullEjectionHill_add_pi 0 ξ θ₀ Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
        scaledSqDistDeriv_neg]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [tStarHill_def, tStarHill_def]
    exact implicitRootIcc_congr fun T hT ↦ by
      rw [fullEjectionHill_add_pi n ξ θ₀ T (tStar_window_subset_Icc_two_pi hn hT),
        scaledSqDistDeriv_neg]

/-! ### 3. Abstract 1D minimum-time IFT engine near `T = π` -/

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    linarith
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  linarith

private lemma abs_lead_pi_bound {α ξ : ℝ} (hα₀ : 0 ≤ α) (θ : ℝ) :
    |-15 * α * Real.pi * (3 * Real.cos (4 * θ) + 1) / 4 * ξ ^ 6| ≤ 60 * α * |ξ| ^ 6 := by
  have hc4 : |3 * Real.cos (4 * θ) + 1| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_one]
    have hcos := Real.abs_cos_le_one (4 * θ)
    linarith
  have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
  have h1 : Real.pi * |3 * Real.cos (4 * θ) + 1| ≤ 4 * 4 :=
    mul_le_mul hpi4 hc4 (abs_nonneg _) (by norm_num)
  have hnum : 15 * α * Real.pi * |3 * Real.cos (4 * θ) + 1| / 4 ≤ 60 * α := by
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 15 * α)
    linarith
  rw [show -15 * α * Real.pi * (3 * Real.cos (4 * θ) + 1) / 4 * ξ ^ 6 =
      (-((15 * α * Real.pi * (3 * Real.cos (4 * θ) + 1)) / 4)) * ξ ^ 6 by ring,
    abs_mul, abs_neg, abs_div, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 15 * α * Real.pi),
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
  exact mul_le_mul_of_nonneg_right hnum (by positivity)

private lemma tStar_lowerSlope_of_secondDeriv {n : ℕ} {α ξ : ℝ} {g g' : ℝ → ℝ}
    (hn : 1 ≤ n) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (hcont : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hderiv : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt g (g' T) T)
    (hg'' : ∀ T ∈ Icc 0 (2 * Real.pi),
      |g' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
        (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6)) :
    ∀ t₁ ∈ Icc (Real.pi - Real.pi / (12 * (n : ℝ))) (Real.pi + Real.pi / (12 * (n : ℝ))),
      ∀ t₂ ∈ Icc (Real.pi - Real.pi / (12 * (n : ℝ))) (Real.pi + Real.pi / (12 * (n : ℝ))),
      t₁ ≤ t₂ → (n : ℝ) ^ 2 * (t₂ - t₁) ≤ g t₂ - g t₁ := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub_oo : Icc t₁ t₂ ⊆ Ioo 0 (2 * Real.pi) := fun t ht ↦
    tStar_window_subset_Ioo_two_pi hn ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
    (hcont.mono (hsub_oo.trans Ioo_subset_Icc_self))
    (fun t ht ↦ hderiv t (hsub_oo (Ioo_subset_Icc_self ht)))
  have hc_win : c ∈ Icc (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ))) :=
    ⟨ht₁.1.trans hc.1.le, hc.2.le.trans ht₂.2⟩
  have harg : 2 * (n : ℝ) * c =
      2 * (n : ℝ) * (c - Real.pi) + ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have hc_abs : |2 * (n : ℝ) * (c - Real.pi)| ≤ Real.pi / 6 := by
    have h1 : -(Real.pi / (12 * (n : ℝ))) ≤ c - Real.pi := by linarith [hc_win.1]
    have h2 : c - Real.pi ≤ Real.pi / (12 * (n : ℝ)) := by linarith [hc_win.2]
    have h3 : 2 * (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 6 := by
      field_simp [hn_pos.ne']; ring
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))]
    · linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (n : ℝ))]
  have hcos : 7 / 9 ≤ Real.cos (2 * (n : ℝ) * c) := by
    rw [harg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul]
    have h1 : 1 - Real.cos (2 * (n : ℝ) * (c - Real.pi)) ≤
        (2 * (n : ℝ) * (c - Real.pi)) ^ 2 / 2 := one_sub_cos_le_half_sq _
    have h2 : (2 * (n : ℝ) * (c - Real.pi)) ^ 2 ≤ (Real.pi / 6) ^ 2 := by
      rw [← sq_abs (2 * (n : ℝ) * (c - Real.pi))]
      exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
    have h3 : (Real.pi / 6) ^ 2 ≤ (4 / 6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) 2
    linarith
  have hrem := (abs_le.mp (hg'' c (Ioo_subset_Icc_self (hsub_oo (Ioo_subset_Icc_self hc))))).1
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have hrad2 : radApproxConst2 * α * |ξ| ^ 6 ≤ 1 / 2 := by
    rw [radApproxConst2_def]
    have h2 : 100000000000 * α ≤ 100000000000 := by nlinarith
    have hmul := mul_le_mul h2 hξ6 (by positivity) (by positivity)
    linarith
  have hg'_lb : (n : ℝ) ^ 2 ≤ g' c := by
    have h1 : (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) ≤ (n : ℝ) ^ 2 * (1 / 2) :=
      mul_le_mul_of_nonneg_left hrad2 (by positivity)
    have h2 : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) -
        (n : ℝ) ^ 2 * (1 / 2) := by
      have hsub := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
      nlinarith [sq_nonneg (n : ℝ)]
    have h3 : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) -
        (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) := by linarith
    linarith [hrem]
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  nlinarith [sub_pos.mpr hlt]

private lemma tStar_ball_approx {n : ℕ} {α ξ θ₀ : ℝ} {g g' : ℝ → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (hcont : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hderiv : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt g (g' T) T)
    (hg'' : ∀ T ∈ Icc 0 (2 * Real.pi),
      |g' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
        (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6))
    (hpi : |g Real.pi - (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)| ≤
      radPiConst * α * |ξ| ^ 8)
    {T : ℝ} (hT : T ∈ Icc (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ))))
    (hTr : |T - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) :
    |g T - (2 * (n : ℝ) ^ 2 * (T - Real.pi) +
      (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6))| ≤
      (2 * timeRemConst) * α * |ξ| ^ 8 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hδ_pos : 0 < Real.pi / (12 * (n : ℝ)) := by positivity
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have hMVT : |g T - g Real.pi - 2 * (n : ℝ) ^ 2 * (T - Real.pi)| ≤
      ((n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) +
        (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2) * |T - Real.pi| := by
    rcases eq_or_ne T Real.pi with rfl | hne
    · simp
    let a := min T Real.pi
    let b := max T Real.pi
    have hab : a < b := lt_of_le_of_ne min_le_max (by
      rcases lt_or_gt_of_ne hne with h | h <;> simp [a, b, h.le, h.ne])
    have hsub_ab : Icc a b ⊆ Ioo 0 (2 * Real.pi) := fun x hx ↦
      tStar_window_subset_Ioo_two_pi hn
        ⟨le_trans (le_min hT.1 (by linarith [hδ_pos])) hx.1,
         hx.2.trans (max_le hT.2 (by linarith [hδ_pos]))⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab
      (hcont.mono (hsub_ab.trans Ioo_subset_Icc_self))
      (fun x hx ↦ hderiv x (hsub_ab (Ioo_subset_Icc_self hx)))
    have hc_dist : |c - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2 := by
      have hc1 : min T Real.pi ≤ c := hc.1.le
      have hc2 : c ≤ max T Real.pi := hc.2.le
      rw [abs_le] at hTr ⊢
      rcases le_total T Real.pi with hle | hle
      · rw [min_eq_left hle] at hc1; rw [max_eq_right hle] at hc2
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hle] at hc1; rw [max_eq_left hle] at hc2
        exact ⟨by linarith, by linarith⟩
    have hc_cos : |2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) - 2 * (n : ℝ) ^ 2| ≤
        (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 := by
      have harg : 2 * (n : ℝ) * c =
          2 * (n : ℝ) * (c - Real.pi) + ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
      have h1m : |Real.cos (2 * (n : ℝ) * c) - 1| ≤
          (2 * (n : ℝ) * (c - Real.pi)) ^ 2 / 2 := by
        rw [harg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        exact one_sub_cos_le_half_sq _
      have hsq : (2 * (n : ℝ) * (c - Real.pi)) ^ 2 ≤
          4 * (n : ℝ) ^ 2 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 := by
        have hc2 : (c - Real.pi) ^ 2 ≤ (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 := by
          rw [← sq_abs (c - Real.pi)]
          exact pow_le_pow_left₀ (abs_nonneg _) hc_dist 2
        calc (2 * (n : ℝ) * (c - Real.pi)) ^ 2 = 4 * (n : ℝ) ^ 2 * (c - Real.pi) ^ 2 := by ring
          _ ≤ 4 * (n : ℝ) ^ 2 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
      have hmul : |2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) - 2 * (n : ℝ) ^ 2| =
          2 * (n : ℝ) ^ 2 * |Real.cos (2 * (n : ℝ) * c) - 1| := by
        rw [show 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) - 2 * (n : ℝ) ^ 2 =
          (2 * (n : ℝ) ^ 2) * (Real.cos (2 * (n : ℝ) * c) - 1) by ring,
          abs_mul, abs_of_pos (by positivity)]
      rw [hmul]
      calc 2 * (n : ℝ) ^ 2 * |Real.cos (2 * (n : ℝ) * c) - 1|
          ≤ 2 * (n : ℝ) ^ 2 * ((2 * (n : ℝ) * (c - Real.pi)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h1m (by positivity)
        _ = (n : ℝ) ^ 2 * (2 * (n : ℝ) * (c - Real.pi)) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 := by ring
    have hg'c := (abs_add_le (g' c - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c))
      (2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * c) - 2 * (n : ℝ) ^ 2)).trans
      (add_le_add (hg'' c (Ioo_subset_Icc_self (hsub_ab (Ioo_subset_Icc_self hc)))) hc_cos)
    rw [sub_add_sub_cancel] at hg'c
    have hdiff_eq : g T - g Real.pi = g' c * (T - Real.pi) := by
      rcases lt_or_gt_of_ne hne with h | h
      · have ha : a = T := min_eq_left h.le
        have hb : b = Real.pi := max_eq_right h.le
        rw [ha, hb, eq_div_iff (sub_pos.mpr h).ne'] at hslope
        linarith
      · have ha : a = Real.pi := min_eq_right h.le
        have hb : b = T := max_eq_left h.le
        rw [ha, hb, eq_div_iff (sub_pos.mpr h).ne'] at hslope
        linarith
    rw [hdiff_eq, show g' c * (T - Real.pi) - 2 * (n : ℝ) ^ 2 * (T - Real.pi) =
      (g' c - 2 * (n : ℝ) ^ 2) * (T - Real.pi) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hg'c (abs_nonneg _)
  have hquad_simplify : (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 =
      4 * 8000000 ^ 2 * α ^ 2 * |ξ| ^ 12 := by
    field_simp [hn2_pos.ne']
  have hquad_le : 4 * 8000000 ^ 2 * α ^ 2 * |ξ| ^ 12 ≤ (n : ℝ) ^ 2 * (4 * α * |ξ| ^ 6) := by
    have hα2 : α ^ 2 ≤ α := by nlinarith
    have hξ12 : 4 * 8000000 ^ 2 * |ξ| ^ 12 ≤ 4 * |ξ| ^ 6 := by
      have h1 : 4 * 8000000 ^ 2 * |ξ| ^ 6 ≤ 4 := by
        have hm := mul_le_mul_of_nonneg_left hξ6 (by positivity : (0 : ℝ) ≤ 4 * 8000000 ^ 2)
        linarith
      calc 4 * 8000000 ^ 2 * |ξ| ^ 12 = (4 * 8000000 ^ 2 * |ξ| ^ 6) * |ξ| ^ 6 := by ring
        _ ≤ 4 * |ξ| ^ 6 := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc 4 * 8000000 ^ 2 * α ^ 2 * |ξ| ^ 12
        = α ^ 2 * (4 * 8000000 ^ 2 * |ξ| ^ 12) := by ring
      _ ≤ α * (4 * |ξ| ^ 6) := mul_le_mul hα2 hξ12 (by positivity) hα₀
      _ = 4 * α * |ξ| ^ 6 := by ring
      _ ≤ (n : ℝ) ^ 2 * (4 * α * |ξ| ^ 6) := le_mul_of_one_le_left (by positivity) h1_le_n2
  have hslope_err : ((n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) +
        (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2) * |T - Real.pi| ≤
      600000000000 * α * |ξ| ^ 8 := by
    have hsum1 : (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) +
        (n : ℝ) ^ 4 * 4 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ^ 2 ≤
        (n : ℝ) ^ 2 * (100000000004 * α * |ξ| ^ 6) := by
      rw [hquad_simplify, radApproxConst2_def]
      linarith [hquad_le]
    have hprod1 := mul_le_mul hsum1 hTr (abs_nonneg _) (by positivity)
    have hrhs : (n : ℝ) ^ 2 * (100000000004 * α * |ξ| ^ 6) *
          (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ≤
        600000000000 * α * |ξ| ^ 8 := by
      have hcancel : (n : ℝ) ^ 2 * (100000000004 * α * |ξ| ^ 6) *
            (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) =
          800000000032000000 * α ^ 2 * |ξ| ^ 4 * |ξ| ^ 8 := by
        field_simp [hn2_pos.ne']; ring
      have hξ4 : |ξ| ^ 4 ≤ (1 / 200 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 4
      have hα2 : α ^ 2 ≤ α := by nlinarith
      have hC4 : 800000000032000000 * |ξ| ^ 4 ≤ 600000000000 := by linarith
      rw [hcancel]
      calc 800000000032000000 * α ^ 2 * |ξ| ^ 4 * |ξ| ^ 8
          = α ^ 2 * (800000000032000000 * |ξ| ^ 4) * |ξ| ^ 8 := by ring
        _ ≤ α * 600000000000 * |ξ| ^ 8 := by gcongr
        _ = 600000000000 * α * |ξ| ^ 8 := by ring
    exact hprod1.trans hrhs
  have htri := (abs_add_le
    (g T - g Real.pi - 2 * (n : ℝ) ^ 2 * (T - Real.pi))
    (g Real.pi - (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6))).trans
    (add_le_add (hMVT.trans hslope_err) hpi)
  rw [show g T - g Real.pi - 2 * (n : ℝ) ^ 2 * (T - Real.pi) +
      (g Real.pi - (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)) =
    g T - (2 * (n : ℝ) ^ 2 * (T - Real.pi) +
      (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)) by ring] at htri
  rw [radPiConst_def] at htri
  rw [timeRemConst_def]
  have hnonneg : 0 ≤ α * |ξ| ^ 8 := by positivity
  linarith

private lemma tStar_core_spec {n : ℕ} {α ξ θ₀ : ℝ} {g g' : ℝ → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (hcont : ContinuousOn g (Icc 0 (2 * Real.pi)))
    (hderiv : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt g (g' T) T)
    (hg'' : ∀ T ∈ Icc 0 (2 * Real.pi),
      |g' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
        (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6))
    (hpi : |g Real.pi - (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)| ≤
      radPiConst * α * |ξ| ^ 8) :
    let δ := Real.pi / (12 * (n : ℝ))
    let t := implicitRootIcc g Real.pi δ
    t ∈ Ioo (Real.pi - δ) (Real.pi + δ) ∧
      g t = 0 ∧
      (∀ T ∈ Icc (Real.pi - δ) (Real.pi + δ), g T = 0 → T = t) ∧
      |t - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2 ∧
      |t - (Real.pi + 15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) *
          ξ ^ 6)| ≤
        timeRemConst * α * |ξ| ^ 8 / (n : ℝ) ^ 2 := by
  intro δ t
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsub_cc : Icc (Real.pi - δ) (Real.pi + δ) ⊆ Icc 0 (2 * Real.pi) :=
    tStar_window_subset_Icc_two_pi hn
  have hslope := tStar_lowerSlope_of_secondDeriv hn hα₀ hα₁ hξ hcont hderiv hg''
  have hlead_pi := abs_lead_pi_bound (ξ := ξ) hα₀ θ₀
  have hξ2 : |ξ| ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 2
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have hrad_pi_le : radPiConst * α * |ξ| ^ 8 ≤ 7600000 * α * |ξ| ^ 6 := by
    rw [radPiConst_def]
    have h1 : 300000000000 * |ξ| ^ 2 ≤ 7600000 := by linarith
    calc 300000000000 * α * |ξ| ^ 8 = (300000000000 * |ξ| ^ 2) * (α * |ξ| ^ 6) := by ring
      _ ≤ 7600000 * (α * |ξ| ^ 6) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 7600000 * α * |ξ| ^ 6 := by ring
  have hpi_abs : |g Real.pi| ≤ 8000000 * α * |ξ| ^ 6 := by
    have htri := abs_add_le
      (g Real.pi - (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6))
      (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)
    rw [sub_add_cancel] at htri
    have hnonneg : 0 ≤ α * |ξ| ^ 6 := by positivity
    linarith
  have hB : 8000000 * α * |ξ| ^ 6 < (n : ℝ) ^ 2 * δ := by
    have h8e6 : 8000000 * α * |ξ| ^ 6 ≤ 1 / 8 := by
      have h1 : 8000000 * α ≤ 8000000 := by nlinarith
      have h2 := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hδ_lb : 1 / 4 < (n : ℝ) * δ := by
      dsimp [δ]; rw [show (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 12 by
        field_simp [hn_pos.ne']]
      linarith
    have hn_le_n2δ : (n : ℝ) * δ ≤ (n : ℝ) ^ 2 * δ := by nlinarith
    linarith
  obtain ⟨hIoo, hzero, huniq, hloc⟩ := implicitRootIcc_mem_Ioo_of_lowerSlope hδ_pos hn2_pos
    (hcont.mono hsub_cc) hslope hpi_abs hB
  have hloc' : |t - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2 :=
    hloc.trans (div_le_div_of_nonneg_right hpi_abs hn2_pos.le)
  have hc0 : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  have haff := abs_implicitRootIcc_sub_affine_on_ball_le hδ_pos.le hn2_pos hc0
    (hcont.mono hsub_cc) hslope (hpi_abs.trans hB.le)
    (div_le_div_of_nonneg_right hpi_abs hn2_pos.le)
    (fun T hT hTr ↦ tStar_ball_approx hn hα₀ hα₁ hξ hcont hderiv hg'' hpi hT hTr)
  have htarget_eq : Real.pi -
      (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6) / (2 * (n : ℝ) ^ 2) =
      Real.pi + 15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) * ξ ^ 6 := by
    ring
  have hdiv_eq : (2 * timeRemConst) * α * |ξ| ^ 8 / (2 * (n : ℝ) ^ 2) =
      timeRemConst * α * |ξ| ^ 8 / (n : ℝ) ^ 2 := by ring
  rw [htarget_eq, hdiv_eq] at haff
  exact ⟨hIoo, hzero, huniq, hloc', haff⟩

/-! ### 4. RTBP and Hill `tStar` theorems and Lemma 6 -/

/-- Combined minimum-time IFT specification for `tStarRTBP`. -/
theorem tStarRTBP_spec {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    let δ := Real.pi / (12 * (n : ℝ))
    tStarRTBP μ n ξ θ₀ ∈ Ioo (Real.pi - δ) (Real.pi + δ) ∧
      scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) = 0 ∧
      (∀ T ∈ Icc (Real.pi - δ) (Real.pi + δ),
        scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T) = 0 → T = tStarRTBP μ n ξ θ₀) ∧
      |tStarRTBP μ n ξ θ₀ - Real.pi| ≤ 8000000 * μ * |ξ| ^ 6 / (n : ℝ) ^ 2 ∧
      |tStarRTBP μ n ξ θ₀ -
          (Real.pi + 15 * μ * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) *
            ξ ^ 6)| ≤
        timeRemConst * μ * |ξ| ^ 8 / (n : ℝ) ^ 2 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  exact tStar_core_spec hn hμ.1.le hμ.2.le hξ hsol.continuousOn_scaledSqDistDeriv
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
    (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₀ hT)
    (abs_scaledSqDistDeriv_fullEjectionRTBP_pi_sub_le hμ hn hξp θ₀)

/-- Lemma 6: order-`6` asymptotic expansion of `tStarRTBP`. -/
theorem abs_tStarRTBP_sub_asymp_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    |tStarRTBP μ n ξ θ₀ -
        (Real.pi + 15 * μ * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) *
          ξ ^ 6)| ≤
      timeRemConst * μ * |ξ| ^ 8 / (n : ℝ) ^ 2 :=
  (tStarRTBP_spec hμ hn hξ θ₀).2.2.2.2

/-- Uniform `θ₀`-Lipschitz continuity of `tStarRTBP` with `1 / n^2` scaling. -/
theorem abs_tStarRTBP_sub_tStarRTBP_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₁ θ₂ : ℝ) :
    |tStarRTBP μ n ξ θ₁ - tStarRTBP μ n ξ θ₂| ≤
      timeLipConst * μ * |ξ| ^ 6 / (n : ℝ) ^ 2 * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol1 := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₁
  have hsol2 := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₂
  have hsub := tStar_window_subset_Icc_two_pi hn
  have hs1 := tStarRTBP_spec hμ hn hξ θ₁
  have hs2 := tStarRTBP_spec hμ hn hξ θ₂
  have h8e6 : 8000000 * μ * |ξ| ^ 6 ≤ (n : ℝ) ^ 2 * (Real.pi / (12 * (n : ℝ))) := by
    have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
    have h1 : 8000000 * μ * |ξ| ^ 6 ≤ 1 / 8 := by
      have hμ' : 8000000 * μ ≤ 8000000 := by nlinarith [hμ.2]
      have hm := mul_le_mul hμ' hξ6 (by positivity) (by positivity)
      linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hδ : 1 / 4 < (n : ℝ) * (Real.pi / (12 * (n : ℝ))) := by
      rw [show (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 12 by field_simp [hn_pos.ne']]
      linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hδ2 : (n : ℝ) * (Real.pi / (12 * (n : ℝ))) ≤
        (n : ℝ) ^ 2 * (Real.pi / (12 * (n : ℝ))) := by nlinarith
    linarith
  have hstep := abs_implicitRootIcc_sub_implicitRootIcc_le
    (g₁ := fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₁ T))
    (g₂ := fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₂ T))
    (by positivity : 0 ≤ Real.pi / (12 * (n : ℝ))) hn2_pos
    (hsol1.continuousOn_scaledSqDistDeriv.mono hsub)
    (tStar_lowerSlope_of_secondDeriv hn hμ.1.le hμ.2.le hξ hsol1.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol1.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₁ hT))
    (by exact (by
      have h := abs_scaledSqDistDeriv_fullEjectionRTBP_pi_sub_le hμ hn hξp θ₁
      have hξ2 : |ξ| ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 2
      have hlead := abs_lead_pi_bound (ξ := ξ) hμ.1.le θ₁
      have hrad : radPiConst * μ * |ξ| ^ 8 ≤ 7600000 * μ * |ξ| ^ 6 := by
        rw [radPiConst_def]
        have h1 : 300000000000 * |ξ| ^ 2 ≤ 7600000 := by linarith
        calc 300000000000 * μ * |ξ| ^ 8 = (300000000000 * |ξ| ^ 2) * (μ * |ξ| ^ 6) := by ring
          _ ≤ 7600000 * (μ * |ξ| ^ 6) := mul_le_mul_of_nonneg_right h1 (by positivity [hμ.1.le])
          _ = 7600000 * μ * |ξ| ^ 6 := by ring
      have hpi_le : |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₁ Real.pi)| ≤
          8000000 * μ * |ξ| ^ 6 := by
        have htri := abs_add_le
          (scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₁ Real.pi) -
            (-15 * μ * Real.pi * (3 * Real.cos (4 * θ₁) + 1) / 4 * ξ ^ 6))
          (-15 * μ * Real.pi * (3 * Real.cos (4 * θ₁) + 1) / 4 * ξ ^ 6)
        rw [sub_add_cancel] at htri
        have hnonneg : 0 ≤ μ * |ξ| ^ 6 := by positivity [hμ.1.le]
        linarith
      exact hpi_le.trans h8e6))
    (hsol2.continuousOn_scaledSqDistDeriv.mono hsub)
    (tStar_lowerSlope_of_secondDeriv hn hμ.1.le hμ.2.le hξ hsol2.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol2.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₂ hT))
    (by exact (by
      have h := abs_scaledSqDistDeriv_fullEjectionRTBP_pi_sub_le hμ hn hξp θ₂
      have hξ2 : |ξ| ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 2
      have hlead := abs_lead_pi_bound (ξ := ξ) hμ.1.le θ₂
      have hrad : radPiConst * μ * |ξ| ^ 8 ≤ 7600000 * μ * |ξ| ^ 6 := by
        rw [radPiConst_def]
        have h1 : 300000000000 * |ξ| ^ 2 ≤ 7600000 := by linarith
        calc 300000000000 * μ * |ξ| ^ 8 = (300000000000 * |ξ| ^ 2) * (μ * |ξ| ^ 6) := by ring
          _ ≤ 7600000 * (μ * |ξ| ^ 6) := mul_le_mul_of_nonneg_right h1 (by positivity [hμ.1.le])
          _ = 7600000 * μ * |ξ| ^ 6 := by ring
      have hpi_le : |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₂ Real.pi)| ≤
          8000000 * μ * |ξ| ^ 6 := by
        have htri := abs_add_le
          (scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₂ Real.pi) -
            (-15 * μ * Real.pi * (3 * Real.cos (4 * θ₂) + 1) / 4 * ξ ^ 6))
          (-15 * μ * Real.pi * (3 * Real.cos (4 * θ₂) + 1) / 4 * ξ ^ 6)
        rw [sub_add_cancel] at htri
        have hnonneg : 0 ≤ μ * |ξ| ^ 6 := by positivity [hμ.1.le]
        linarith
      exact hpi_le.trans h8e6))
  have hdiff := abs_scaledSqDistDeriv_fullEjectionRTBP_sub_angle_le hμ hn hξp θ₁ θ₂
    (hsub (Ioo_subset_Icc_self hs2.1))
  change |tStarRTBP μ n ξ θ₁ - tStarRTBP μ n ξ θ₂| ≤
    |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₁ (tStarRTBP μ n ξ θ₂)) -
      scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₂ (tStarRTBP μ n ξ θ₂))| / (n : ℝ) ^ 2 at hstep
  rw [radLipConst_def, ← timeLipConst_def] at hdiff
  exact hstep.trans ((div_le_div_of_nonneg_right hdiff hn2_pos.le).trans_eq (by ring))

/-- Continuity of `θ₀ ↦ tStarRTBP μ n ξ θ₀`. -/
theorem continuous_tStarRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) : Continuous (tStarRTBP μ n ξ) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := timeLipConst * μ * |ξ| ^ 6 / (n : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity [timeLipConst_pos.le, hμ.1.le]
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun θ hθ ↦ ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  calc |tStarRTBP μ n ξ θ - tStarRTBP μ n ξ θ₀|
      ≤ K * |θ - θ₀| := abs_tStarRTBP_sub_tStarRTBP_le hμ hn hξ θ θ₀
    _ ≤ (K + 1) * |θ - θ₀| := by nlinarith [abs_nonneg (θ - θ₀)]
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hθ (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Combined minimum-time IFT specification for `tStarHill`. -/
theorem tStarHill_spec {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    let δ := Real.pi / (12 * (n : ℝ))
    tStarHill n ξ θ₀ ∈ Ioo (Real.pi - δ) (Real.pi + δ) ∧
      scaledSqDistDeriv (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) = 0 ∧
      (∀ T ∈ Icc (Real.pi - δ) (Real.pi + δ),
        scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T) = 0 → T = tStarHill n ξ θ₀) ∧
      |tStarHill n ξ θ₀ - Real.pi| ≤ 8000000 * |ξ| ^ 6 / (n : ℝ) ^ 2 ∧
      |tStarHill n ξ θ₀ -
          (Real.pi + 15 * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) *
            ξ ^ 6)| ≤
        timeRemConst * |ξ| ^ 8 / (n : ℝ) ^ 2 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  rw [tStarHill_def]
  simpa only [mul_one, one_mul] using
    tStar_core_spec hn (α := 1) zero_le_one le_rfl hξ hsol.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun T hT ↦ by
        simpa only [mul_one] using
          abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₀ hT)
      (by
        simpa only [mul_one, one_mul] using
          abs_scaledSqDistDeriv_fullEjectionHill_pi_sub_le hn hξp θ₀)

/-- Hill limit counterpart of Lemma 6: order-`6` asymptotic expansion of `tStarHill`. -/
theorem abs_tStarHill_sub_asymp_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax)
    (θ₀ : ℝ) :
    |tStarHill n ξ θ₀ -
        (Real.pi + 15 * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / (8 * (n : ℝ) ^ 2) * ξ ^ 6)| ≤
      timeRemConst * |ξ| ^ 8 / (n : ℝ) ^ 2 :=
  (tStarHill_spec hn hξ θ₀).2.2.2.2

/-- Uniform `θ₀`-Lipschitz continuity of `tStarHill` with `1 / n^2` scaling. -/
theorem abs_tStarHill_sub_tStarHill_le {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax)
    (θ₁ θ₂ : ℝ) :
    |tStarHill n ξ θ₁ - tStarHill n ξ θ₂| ≤
      timeLipConst * |ξ| ^ 6 / (n : ℝ) ^ 2 * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol1 := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₁
  have hsol2 := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₂
  have hsub := tStar_window_subset_Icc_two_pi hn
  have hs1 := tStarHill_spec hn hξ θ₁
  have hs2 := tStarHill_spec hn hξ θ₂
  have h8e6 : 8000000 * |ξ| ^ 6 ≤ (n : ℝ) ^ 2 * (Real.pi / (12 * (n : ℝ))) := by
    have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
    have h1 : 8000000 * |ξ| ^ 6 ≤ 1 / 8 := by linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hδ : 1 / 4 < (n : ℝ) * (Real.pi / (12 * (n : ℝ))) := by
      rw [show (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 12 by field_simp [hn_pos.ne']]
      linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hδ2 : (n : ℝ) * (Real.pi / (12 * (n : ℝ))) ≤
        (n : ℝ) ^ 2 * (Real.pi / (12 * (n : ℝ))) := by nlinarith
    linarith
  have hcenter : ∀ θ, |scaledSqDistDeriv (fullEjectionHill n ξ θ Real.pi)| ≤
      (n : ℝ) ^ 2 * (Real.pi / (12 * (n : ℝ))) := fun θ ↦ by
    have h := abs_scaledSqDistDeriv_fullEjectionHill_pi_sub_le hn hξp θ
    have hξ2 : |ξ| ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 2
    have hlead : |-15 * Real.pi * (3 * Real.cos (4 * θ) + 1) / 4 * ξ ^ 6| ≤ 60 * |ξ| ^ 6 := by
      simpa only [mul_one] using abs_lead_pi_bound (α := 1) (ξ := ξ) zero_le_one θ
    have hrad : radPiConst * |ξ| ^ 8 ≤ 7600000 * |ξ| ^ 6 := by
      rw [radPiConst_def]
      have h1 : 300000000000 * |ξ| ^ 2 ≤ 7600000 := by linarith
      calc 300000000000 * |ξ| ^ 8 = (300000000000 * |ξ| ^ 2) * |ξ| ^ 6 := by ring
        _ ≤ 7600000 * |ξ| ^ 6 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpi_le : |scaledSqDistDeriv (fullEjectionHill n ξ θ Real.pi)| ≤ 8000000 * |ξ| ^ 6 := by
      have htri := abs_add_le
        (scaledSqDistDeriv (fullEjectionHill n ξ θ Real.pi) -
          (-15 * Real.pi * (3 * Real.cos (4 * θ) + 1) / 4 * ξ ^ 6))
        (-15 * Real.pi * (3 * Real.cos (4 * θ) + 1) / 4 * ξ ^ 6)
      rw [sub_add_cancel] at htri
      have hnonneg : 0 ≤ |ξ| ^ 6 := by positivity
      linarith
    exact hpi_le.trans h8e6
  have hstep := abs_implicitRootIcc_sub_implicitRootIcc_le
    (g₁ := fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₁ T))
    (g₂ := fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₂ T))
    (by positivity : 0 ≤ Real.pi / (12 * (n : ℝ))) hn2_pos
    (hsol1.continuousOn_scaledSqDistDeriv.mono hsub)
    (tStar_lowerSlope_of_secondDeriv hn zero_le_one le_rfl hξ hsol1.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol1.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun T hT ↦ by
        simpa only [mul_one] using
          abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₁ hT))
    (hcenter θ₁)
    (hsol2.continuousOn_scaledSqDistDeriv.mono hsub)
    (tStar_lowerSlope_of_secondDeriv hn zero_le_one le_rfl hξ hsol2.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol2.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun T hT ↦ by
        simpa only [mul_one] using
          abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₂ hT))
    (hcenter θ₂)
  have hdiff := abs_scaledSqDistDeriv_fullEjectionHill_sub_angle_le hn hξp θ₁ θ₂
    (hsub (Ioo_subset_Icc_self hs2.1))
  change |tStarHill n ξ θ₁ - tStarHill n ξ θ₂| ≤
    |scaledSqDistDeriv (fullEjectionHill n ξ θ₁ (tStarHill n ξ θ₂)) -
      scaledSqDistDeriv (fullEjectionHill n ξ θ₂ (tStarHill n ξ θ₂))| / (n : ℝ) ^ 2 at hstep
  rw [radLipConst_def, ← timeLipConst_def] at hdiff
  exact hstep.trans ((div_le_div_of_nonneg_right hdiff hn2_pos.le).trans_eq (by ring))

/-- Continuity of `θ₀ ↦ tStarHill n ξ θ₀`. -/
theorem continuous_tStarHill {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) :
    Continuous (tStarHill n ξ) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := timeLipConst * |ξ| ^ 6 / (n : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity [timeLipConst_pos.le]
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun θ hθ ↦ ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  calc |tStarHill n ξ θ - tStarHill n ξ θ₀|
      ≤ K * |θ - θ₀| := abs_tStarHill_sub_tStarHill_le hn hξ θ θ₀
    _ ≤ (K + 1) * |θ - θ₀| := by nlinarith [abs_nonneg (θ - θ₀)]
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hθ (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-! ### 5. Instantiation of oscillatory `n`-maxima and global collision-time uniqueness -/

private lemma radApproxConst0_bound {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hξ : |ξ| ≤ xiTimeMax) : radApproxConst0 * α * |ξ| ^ 6 / (n : ℝ) ≤ 1 / 8 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  refine (div_le_self (by rw [radApproxConst0_def]; positivity) hn1).trans ?_
  rw [radApproxConst0_def]
  have h1 : 10000000000 * α ≤ 10000000000 := by nlinarith
  have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
  linarith

private lemma radApproxConst1_bound {α ξ : ℝ} (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hξ : |ξ| ≤ xiTimeMax) : radApproxConst1 * α * |ξ| ^ 6 ≤ 1 / 2 := by
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  rw [radApproxConst1_def]
  have h1 : 30000000000 * α ≤ 30000000000 := by nlinarith
  have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
  linarith

private lemma radApproxConst2_bound {α ξ : ℝ} (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hξ : |ξ| ≤ xiTimeMax) : radApproxConst2 * α * |ξ| ^ 6 ≤ 1 / 2 := by
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  rw [radApproxConst2_def]
  have h1 : 100000000000 * α ≤ 100000000000 := by nlinarith
  have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
  linarith

private lemma tStar_eta_bound {n : ℕ} {η : ℝ} (hn : 1 ≤ n)
    (hη : η = Real.pi / (12 * (n : ℝ))) : (n : ℝ) * η ≤ Real.pi / 12 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  subst hη
  rw [show (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 12 by field_simp [hn_pos.ne']]

/-- Oscillatory `n`-maxima and interior-collision characterization along `fullEjectionRTBP` on
`[0, tStarRTBP]`. -/
theorem oscillatory_fullEjectionRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    let R := fun T ↦ scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T)
    let R' := fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T)
    let t := tStarRTBP μ n ξ θ₀
    StrictMono (oscillatoryMaxRoot R' n) ∧
      (∀ k : Fin n, oscillatoryMaxRoot R' n k ∈ Ioo 0 t ∧
        IsLocalMax R (oscillatoryMaxRoot R' n k) ∧
        R' (oscillatoryMaxRoot R' n k) = 0 ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| ≤
          radApproxConst1 * μ * |ξ| ^ 6 / (n : ℝ) ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      {T : ℝ | T ∈ Ioo 0 t ∧ IsLocalMax R T} = range (oscillatoryMaxRoot R' n) ∧
      Nat.card {T : ℝ | T ∈ Ioo 0 t ∧ IsLocalMax R T} = n ∧
      StrictMono (oscillatoryMinRoot R' n) ∧
      (∀ j : Fin (n - 1), oscillatoryMinRoot R' n j ∈ Ioo 0 t ∧
        R' (oscillatoryMinRoot R' n j) = 0 ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ≤
          radApproxConst1 * μ * |ξ| ^ 6 / (n : ℝ) ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      ((∀ T ∈ Ioo 0 t, 0 < R T) ↔ ∀ j : Fin (n - 1), 0 < R (oscillatoryMinRoot R' n j)) := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  have hspec := tStarRTBP_spec hμ hn hξ θ₀
  have hsub_cc : Icc 0 (tStarRTBP μ n ξ θ₀) ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans (tStar_window_subset_Icc_two_pi hn (Ioo_subset_Icc_self hspec.1)).2⟩
  have hsub_oo : Ioo 0 (tStarRTBP μ n ξ θ₀) ⊆ Ioo 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans (tStar_window_subset_Ioo_two_pi hn (Ioo_subset_Icc_self hspec.1)).2⟩
  have hR_nn : 0 ≤ scaledSqDist (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) := by
    rw [scaledSqDist_def]; positivity
  exact natCard_isLocalMax_and_pos_of_oscillatory hn (η := Real.pi / (12 * (n : ℝ)))
    (abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩)
    (tStar_eta_bound hn rfl)
    (radApproxConst0_bound hn hμ.1.le hμ.2.le hξ)
    (radApproxConst1_bound hμ.1.le hμ.2.le hξ)
    (radApproxConst2_bound hμ.1.le hμ.2.le hξ)
    (hsol.continuousOn_scaledSqDist.mono hsub_cc)
    (hsol.continuousOn_scaledSqDistDeriv.mono hsub_cc)
    (scaledSqDist_fullEjectionRTBP_zero μ n ξ θ₀) hR_nn
    (scaledSqDistDeriv_fullEjectionRTBP_zero μ n ξ θ₀) hspec.2.1
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDist_Ioo (hsub_oo hT))
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo (hsub_oo hT))
    (fun T hT ↦ abs_scaledSqDist_fullEjectionRTBP_sub_le hμ hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))
    (fun T hT ↦ abs_scaledSqDistDeriv_fullEjectionRTBP_sub_le hμ hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))
    (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))

/-- Oscillatory `n`-maxima and interior-collision characterization along `fullEjectionHill` on
`[0, tStarHill]`. -/
theorem oscillatory_fullEjectionHill {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    let R := fun T ↦ scaledSqDist (fullEjectionHill n ξ θ₀ T)
    let R' := fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T)
    let t := tStarHill n ξ θ₀
    StrictMono (oscillatoryMaxRoot R' n) ∧
      (∀ k : Fin n, oscillatoryMaxRoot R' n k ∈ Ioo 0 t ∧
        IsLocalMax R (oscillatoryMaxRoot R' n k) ∧
        R' (oscillatoryMaxRoot R' n k) = 0 ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| ≤
          radApproxConst1 * |ξ| ^ 6 / (n : ℝ) ∧
        |oscillatoryMaxRoot R' n k - (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      {T : ℝ | T ∈ Ioo 0 t ∧ IsLocalMax R T} = range (oscillatoryMaxRoot R' n) ∧
      Nat.card {T : ℝ | T ∈ Ioo 0 t ∧ IsLocalMax R T} = n ∧
      StrictMono (oscillatoryMinRoot R' n) ∧
      (∀ j : Fin (n - 1), oscillatoryMinRoot R' n j ∈ Ioo 0 t ∧
        R' (oscillatoryMinRoot R' n j) = 0 ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ≤
          radApproxConst1 * |ξ| ^ 6 / (n : ℝ) ∧
        |oscillatoryMinRoot R' n j - ((((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| <
          Real.pi / (6 * (n : ℝ))) ∧
      ((∀ T ∈ Ioo 0 t, 0 < R T) ↔ ∀ j : Fin (n - 1), 0 < R (oscillatoryMinRoot R' n j)) := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  have hspec := tStarHill_spec hn hξ θ₀
  have hsub_cc : Icc 0 (tStarHill n ξ θ₀) ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans (tStar_window_subset_Icc_two_pi hn (Ioo_subset_Icc_self hspec.1)).2⟩
  have hsub_oo : Ioo 0 (tStarHill n ξ θ₀) ⊆ Ioo 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans (tStar_window_subset_Ioo_two_pi hn (Ioo_subset_Icc_self hspec.1)).2⟩
  have hR_nn : 0 ≤ scaledSqDist (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) := by
    rw [scaledSqDist_def]; positivity
  exact natCard_isLocalMax_and_pos_of_oscillatory hn (η := Real.pi / (12 * (n : ℝ)))
    (abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩)
    (tStar_eta_bound hn rfl)
    (by simpa only [mul_one] using radApproxConst0_bound hn zero_le_one le_rfl hξ)
    (by simpa only [mul_one] using radApproxConst1_bound zero_le_one le_rfl hξ)
    (by simpa only [mul_one] using radApproxConst2_bound zero_le_one le_rfl hξ)
    (hsol.continuousOn_scaledSqDist.mono hsub_cc)
    (hsol.continuousOn_scaledSqDistDeriv.mono hsub_cc)
    (scaledSqDist_fullEjectionHill_zero n ξ θ₀) hR_nn
    (scaledSqDistDeriv_fullEjectionHill_zero n ξ θ₀) hspec.2.1
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDist_Ioo (hsub_oo hT))
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo (hsub_oo hT))
    (fun T hT ↦ abs_scaledSqDist_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))
    (fun T hT ↦ abs_scaledSqDistDeriv_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))
    (fun T hT ↦ abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self (hsub_oo hT)))

/-- Global `n`-th collision-time uniqueness along `fullEjectionRTBP` without a priori upper bound
on `T_col`. -/
theorem eq_nth_min_of_first_collision_rtbp {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ T_col : ℝ) {R_orb : ℝ → ℝ}
    (hT_col_zero : T_col ≤ 2 * Real.pi → scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T_col) = 0)
    (hR_orb : ∀ T ∈ Ioo 0 (min T_col (2 * Real.pi)),
      R_orb T = scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T))
    (hcard : Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧ IsLocalMax R_orb T} = n) :
    0 < T_col ∧
      T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) ∧
      T_col < 2 * Real.pi ∧
      T_col = tStarRTBP μ n ξ θ₀ ∧
      scaledSqDist (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) = 0 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  have hspec := tStarRTBP_spec hμ hn hξ θ₀
  have hR_nn : 0 ≤ scaledSqDist (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) := by
    rw [scaledSqDist_def]; positivity
  exact eq_nth_min_of_first_collision_natCard_isLocalMax hn (η := Real.pi / (12 * (n : ℝ)))
    (abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩)
    (tStar_eta_bound hn rfl)
    (radApproxConst0_bound hn hμ.1.le hμ.2.le hξ)
    (radApproxConst1_bound hμ.1.le hμ.2.le hξ)
    (radApproxConst2_bound hμ.1.le hμ.2.le hξ)
    hsol.continuousOn_scaledSqDist hsol.continuousOn_scaledSqDistDeriv
    hR_nn hspec.2.1
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDist_Ioo hT)
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
    (fun T hT ↦ abs_scaledSqDist_fullEjectionRTBP_sub_le hμ hn hξp θ₀ (Ioo_subset_Icc_self hT))
    (fun T hT ↦ abs_scaledSqDistDeriv_fullEjectionRTBP_sub_le hμ hn hξp θ₀
      (Ioo_subset_Icc_self hT))
    (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₀
      (Ioo_subset_Icc_self hT))
    hT_col_zero hR_orb hcard

/-- Global `n`-th collision-time uniqueness along `fullEjectionHill` without a priori upper bound
on `T_col`. -/
theorem eq_nth_min_of_first_collision_hill {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ T_col : ℝ) {R_orb : ℝ → ℝ}
    (hT_col_zero : T_col ≤ 2 * Real.pi → scaledSqDist (fullEjectionHill n ξ θ₀ T_col) = 0)
    (hR_orb : ∀ T ∈ Ioo 0 (min T_col (2 * Real.pi)),
      R_orb T = scaledSqDist (fullEjectionHill n ξ θ₀ T))
    (hcard : Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧ IsLocalMax R_orb T} = n) :
    0 < T_col ∧
      T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) ∧
      T_col < 2 * Real.pi ∧
      T_col = tStarHill n ξ θ₀ ∧
      scaledSqDist (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) = 0 := by
  have hξp := hξ.trans xiTimeMax_le_pertXiMax
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  have hspec := tStarHill_spec hn hξ θ₀
  have hR_nn : 0 ≤ scaledSqDist (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) := by
    rw [scaledSqDist_def]; positivity
  exact eq_nth_min_of_first_collision_natCard_isLocalMax hn (η := Real.pi / (12 * (n : ℝ)))
    (abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩)
    (tStar_eta_bound hn rfl)
    (by simpa only [mul_one] using radApproxConst0_bound hn zero_le_one le_rfl hξ)
    (by simpa only [mul_one] using radApproxConst1_bound zero_le_one le_rfl hξ)
    (by simpa only [mul_one] using radApproxConst2_bound zero_le_one le_rfl hξ)
    hsol.continuousOn_scaledSqDist hsol.continuousOn_scaledSqDistDeriv
    hR_nn hspec.2.1
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDist_Ioo hT)
    (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
    (fun T hT ↦ abs_scaledSqDist_fullEjectionHill_sub_le hn hξp θ₀ (Ioo_subset_Icc_self hT))
    (fun T hT ↦ abs_scaledSqDistDeriv_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self hT))
    (fun T hT ↦ abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₀
      (Ioo_subset_Icc_self hT))
    hT_col_zero hR_orb hcard

end

end Papers.arxiv_2203_02950

