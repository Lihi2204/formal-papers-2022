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

public import Papers.arxiv_2203_02950.AngularMomentumAsymptotics
public import Papers.arxiv_2203_02950.EjectionCollisionCharacterization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Terminal Collision and Interior Collision Exclusion

Formalizes the phase-space box bounds on `[0, 2π]`, terminal primary collision at
`tStar` when the angular-momentum return map vanishes, and quantitative $\xi^9$
arch-precession exclusion of all interior primary collisions on `(0, tStar)` for both
`fullEjectionRTBP` and `fullEjectionHill` under standard Lean axioms.

## Main declarations

- `fullEjectionRTBP_box_bounds`, `fullEjectionHill_box_bounds`.
- `scaledSqDist_fullEjectionRTBP_tStar_eq_zero`, `scaledSqDist_fullEjectionHill_tStar_eq_zero`.
- `no_interior_collision_fullEjectionRTBP_of_angMomFn_eq_zero`,
  `no_interior_collision_fullEjectionHill_of_angMomFn_eq_zero`.
- `fullEjectionRTBP_n_ec_of_angMomFn_eq_zero`, `fullEjectionHill_n_ec_of_angMomFn_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1693–1695`): verification that each zero $\theta_0$ of
  $\mathcal{M}(n, \theta_0)$ yields a genuine $n$-EC orbit without premature interior
  collisions on $(0, \hat{\mathcal{T}}^*(\theta_0))$ via the Lemma 2 / Lemma 6 / Lemma 7
  estimates and arch-precession separation.
- Section 8 (`main.tex:1725–1741`): Hill limit ($\mu = 1$) counterpart.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Phase-space box bounds on `[0, 2π]` -/

/-- Phase-space box bounds on `[0, 2π]` required by `eqOn_of_isScaledRTBPSolutionOn`. -/
theorem fullEjectionRTBP_box_bounds {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    ∀ T ∈ Icc 0 (2 * Real.pi),
      fullEjectionRTBP μ n ξ θ₀ T 0 ^ 2 + fullEjectionRTBP μ n ξ θ₀ T 1 ^ 2 ≤ 2 ∧
        |fullEjectionRTBP μ n ξ θ₀ T 2| ≤ 2 * (n : ℝ) ∧
        |fullEjectionRTBP μ n ξ θ₀ T 3| ≤ 2 * (n : ℝ) := fun _ hT ↦
  ⟨fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hT,
   abs_fullEjectionRTBP_two_le hμ hn hξ θ₀ hT,
   abs_fullEjectionRTBP_three_le hμ hn hξ θ₀ hT⟩

/-- Phase-space box bounds on `[0, 2π]` required by `eqOn_of_isScaledHillSolutionOn`. -/
theorem fullEjectionHill_box_bounds {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    ∀ T ∈ Icc 0 (2 * Real.pi),
      fullEjectionHill n ξ θ₀ T 0 ^ 2 + fullEjectionHill n ξ θ₀ T 1 ^ 2 ≤ 2 ∧
        |fullEjectionHill n ξ θ₀ T 2| ≤ 2 * (n : ℝ) ∧
        |fullEjectionHill n ξ θ₀ T 3| ≤ 2 * (n : ℝ) := fun _ hT ↦
  ⟨fullEjectionHill_norm_sq_le_two hn hξ θ₀ hT,
   abs_fullEjectionHill_two_le hn hξ θ₀ hT,
   abs_fullEjectionHill_three_le hn hξ θ₀ hT⟩

/-! ### 2. Terminal collision at `tStar` from vanishing angular momentum -/

private lemma tStar_mem_Ioo_two_pi {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ)))) :
    t ∈ Ioo 0 (2 * Real.pi) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩

private lemma one_sub_cos_le_half_sq' (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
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

private lemma secondDeriv_nonneg_near_pi {n : ℕ} {α ξ t R'' : ℝ}
    (hn : 1 ≤ n) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (ht : t ∈ Ioo (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ))))
    (hR'' : |R'' - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * t)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6)) :
    0 ≤ R'' := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have harg : 2 * (n : ℝ) * t =
      2 * (n : ℝ) * (t - Real.pi) + ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have ht_abs : |2 * (n : ℝ) * (t - Real.pi)| ≤ Real.pi / 6 := by
    have h1 : -(Real.pi / (12 * (n : ℝ))) ≤ t - Real.pi := by linarith [ht.1]
    have h2 : t - Real.pi ≤ Real.pi / (12 * (n : ℝ)) := by linarith [ht.2]
    have h3 : 2 * (n : ℝ) * (Real.pi / (12 * (n : ℝ))) = Real.pi / 6 := by
      field_simp [hn_pos.ne']; ring
    rw [abs_le]; constructor
    · linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))]
    · linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (n : ℝ))]
  have hcos : 7 / 9 ≤ Real.cos (2 * (n : ℝ) * t) := by
    rw [harg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul]
    have h1 : 1 - Real.cos (2 * (n : ℝ) * (t - Real.pi)) ≤
        (2 * (n : ℝ) * (t - Real.pi)) ^ 2 / 2 := one_sub_cos_le_half_sq' _
    have h2 : (2 * (n : ℝ) * (t - Real.pi)) ^ 2 ≤ (Real.pi / 6) ^ 2 := by
      rw [← sq_abs (2 * (n : ℝ) * (t - Real.pi))]
      exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
    have h3 : (Real.pi / 6) ^ 2 ≤ (4 / 6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) 2
    linarith
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have hrc2 : radApproxConst2 * α * |ξ| ^ 6 ≤ 1 / 2 := by
    rw [radApproxConst2_def]
    have h1 : 100000000000 * α ≤ 100000000000 := by nlinarith
    have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
    linarith
  have hlow := (abs_le.mp hR'').1
  have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Terminal primary collision at `tStarRTBP` whenever `angMomFnRTBP μ n ξ θ₀ = 0`
(`μ ∈ (0, 1)`, `1 ≤ n`, `|ξ| ≤ xiTimeMax`). -/
theorem scaledSqDist_fullEjectionRTBP_tStar_eq_zero {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) {θ₀ : ℝ}
    (hang : angMomFnRTBP μ n ξ θ₀ = 0) :
    let t := tStarRTBP μ n ξ θ₀
    fullEjectionRTBP μ n ξ θ₀ t 0 = 0 ∧
      fullEjectionRTBP μ n ξ θ₀ t 1 = 0 ∧
      scaledSqDist (fullEjectionRTBP μ n ξ θ₀ t) = 0 := by
  intro t
  have hspec := tStarRTBP_spec hμ hn hξ θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have ht_cc := Ioo_subset_Icc_self ht_oo
  have hR_le : fullEjectionRTBP μ n ξ θ₀ t 0 ^ 2 + fullEjectionRTBP μ n ξ θ₀ t 1 ^ 2 ≤ 4 :=
    (fullEjectionRTBP_norm_sq_le_two hμ hn (hξ.trans xiTimeMax_le_pertXiMax) θ₀ ht_cc).trans
      (by norm_num)
  have hrad0 : fullEjectionRTBP μ n ξ θ₀ t 0 * fullEjectionRTBP μ n ξ θ₀ t 2 +
      fullEjectionRTBP μ n ξ θ₀ t 1 * fullEjectionRTBP μ n ξ θ₀ t 3 = 0 := by
    have h1 := hspec.2.1
    rw [scaledSqDistDeriv_def] at h1
    linarith
  have hrad2_full : 0 ≤ scaledSqDistSecondDerivRTBP μ n ξ (fullEjectionRTBP μ n ξ θ₀ t) :=
    secondDeriv_nonneg_near_pi hn hμ.1.le hμ.2.le hξ hspec.1
      (abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn
        (hξ.trans xiTimeMax_le_pertXiMax) θ₀ ht_cc)
  have hrad2 : 0 ≤ fullEjectionRTBP μ n ξ θ₀ t 0 *
        scaledRTBPField μ n ξ ![fullEjectionRTBP μ n ξ θ₀ t 0,
          fullEjectionRTBP μ n ξ θ₀ t 1, fullEjectionRTBP μ n ξ θ₀ t 2,
          fullEjectionRTBP μ n ξ θ₀ t 3] 2 +
      fullEjectionRTBP μ n ξ θ₀ t 2 ^ 2 +
      fullEjectionRTBP μ n ξ θ₀ t 1 *
        scaledRTBPField μ n ξ ![fullEjectionRTBP μ n ξ θ₀ t 0,
          fullEjectionRTBP μ n ξ θ₀ t 1, fullEjectionRTBP μ n ξ θ₀ t 2,
          fullEjectionRTBP μ n ξ θ₀ t 3] 3 +
      fullEjectionRTBP μ n ξ θ₀ t 3 ^ 2 := by
    have hvec : ![fullEjectionRTBP μ n ξ θ₀ t 0, fullEjectionRTBP μ n ξ θ₀ t 1,
        fullEjectionRTBP μ n ξ θ₀ t 2, fullEjectionRTBP μ n ξ θ₀ t 3] =
        fullEjectionRTBP μ n ξ θ₀ t := by
      ext i; fin_cases i <;> rfl
    rw [hvec]; rw [scaledSqDistSecondDerivRTBP_def] at hrad2_full; linarith
  have hang' : fullEjectionRTBP μ n ξ θ₀ t 0 * fullEjectionRTBP μ n ξ θ₀ t 3 -
      fullEjectionRTBP μ n ξ θ₀ t 1 * fullEjectionRTBP μ n ξ θ₀ t 2 = 0 := by
    simpa only [angMomFnRTBP_def, angMom_def] using hang
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans (by rw [xiTimeMax_def]; norm_num)
  obtain ⟨h0, h1⟩ := (angMom_eq_zero_iff_collision_of_radial_min_rtbp hμ hn hξ12 hR_le hrad0
    hrad2).mp hang'
  exact ⟨h0, h1, by rw [scaledSqDist_def, h0, h1]; ring⟩

/-- Terminal primary collision at `tStarHill` whenever `angMomFnHill n ξ θ₀ = 0`
(`1 ≤ n`, `|ξ| ≤ xiTimeMax`). -/
theorem scaledSqDist_fullEjectionHill_tStar_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) {θ₀ : ℝ} (hang : angMomFnHill n ξ θ₀ = 0) :
    let t := tStarHill n ξ θ₀
    fullEjectionHill n ξ θ₀ t 0 = 0 ∧
      fullEjectionHill n ξ θ₀ t 1 = 0 ∧
      scaledSqDist (fullEjectionHill n ξ θ₀ t) = 0 := by
  intro t
  have hspec := tStarHill_spec hn hξ θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have ht_cc := Ioo_subset_Icc_self ht_oo
  have hR_le : fullEjectionHill n ξ θ₀ t 0 ^ 2 + fullEjectionHill n ξ θ₀ t 1 ^ 2 ≤ 4 :=
    (fullEjectionHill_norm_sq_le_two hn (hξ.trans xiTimeMax_le_pertXiMax) θ₀ ht_cc).trans
      (by norm_num)
  have hrad0 : fullEjectionHill n ξ θ₀ t 0 * fullEjectionHill n ξ θ₀ t 2 +
      fullEjectionHill n ξ θ₀ t 1 * fullEjectionHill n ξ θ₀ t 3 = 0 := by
    have h1 := hspec.2.1
    rw [scaledSqDistDeriv_def] at h1
    linarith
  have hrad2_full : 0 ≤ scaledSqDistSecondDerivHill n ξ (fullEjectionHill n ξ θ₀ t) := by
    have hsub := abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn
      (hξ.trans xiTimeMax_le_pertXiMax) θ₀ ht_cc
    refine secondDeriv_nonneg_near_pi hn (α := 1) zero_le_one le_rfl hξ hspec.1 ?_
    simpa only [mul_one] using hsub
  have hrad2 : 0 ≤ fullEjectionHill n ξ θ₀ t 0 *
        scaledHillField n ξ ![fullEjectionHill n ξ θ₀ t 0,
          fullEjectionHill n ξ θ₀ t 1, fullEjectionHill n ξ θ₀ t 2,
          fullEjectionHill n ξ θ₀ t 3] 2 +
      fullEjectionHill n ξ θ₀ t 2 ^ 2 +
      fullEjectionHill n ξ θ₀ t 1 *
        scaledHillField n ξ ![fullEjectionHill n ξ θ₀ t 0,
          fullEjectionHill n ξ θ₀ t 1, fullEjectionHill n ξ θ₀ t 2,
          fullEjectionHill n ξ θ₀ t 3] 3 +
      fullEjectionHill n ξ θ₀ t 3 ^ 2 := by
    have hvec : ![fullEjectionHill n ξ θ₀ t 0, fullEjectionHill n ξ θ₀ t 1,
        fullEjectionHill n ξ θ₀ t 2, fullEjectionHill n ξ θ₀ t 3] =
        fullEjectionHill n ξ θ₀ t := by
      ext i; fin_cases i <;> rfl
    rw [hvec]; rw [scaledSqDistSecondDerivHill_def] at hrad2_full; linarith
  have hang' : fullEjectionHill n ξ θ₀ t 0 * fullEjectionHill n ξ θ₀ t 3 -
      fullEjectionHill n ξ θ₀ t 1 * fullEjectionHill n ξ θ₀ t 2 = 0 := by
    simpa only [angMomFnHill_def, angMom_def] using hang
  have hξ12 : |ξ| ≤ 1 / 12 := hξ.trans (by rw [xiTimeMax_def]; norm_num)
  obtain ⟨h0, h1⟩ := (angMom_eq_zero_iff_collision_of_radial_min_hill hn hξ12 hR_le hrad0
    hrad2).mp hang'
  exact ⟨h0, h1, by rw [scaledSqDist_def, h0, h1]; ring⟩

/-! ### 3. Torque-integrability, sharpened minimum-time estimate, and arch contradiction -/

private lemma continuousOn_disk_lip'' {B : ℝ} {W : ℝ → ℝ → ℝ} {U : ℝ → (Fin 4 → ℝ)}
    {S : Set ℝ} (hU : ContinuousOn U S) (hD : ∀ T ∈ S, U T 0 ^ 2 + U T 1 ^ 2 ≤ 4)
    (hB : 0 ≤ B) (hlip : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ^ 2 + v₁ ^ 2 ≤ 4 → u₂ ^ 2 + v₂ ^ 2 ≤ 4 →
      |W u₁ v₁ - W u₂ v₂| ≤ B * (|u₁ - u₂| + |v₁ - v₂|)) :
    ContinuousOn (fun T ↦ W (U T 0) (U T 1)) S := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousOn_iff.mp hU t ht (ε / (2 * (B + 1))) (by positivity)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hpi : ‖U s - U t‖ < ε / (2 * (B + 1)) := by
    simpa [dist_eq_norm] using hcont s hs hst
  have h0 : |U s 0 - U t 0| < ε / (2 * (B + 1)) :=
    (norm_le_pi_norm (U s - U t) 0).trans_lt hpi
  have h1 : |U s 1 - U t 1| < ε / (2 * (B + 1)) :=
    (norm_le_pi_norm (U s - U t) 1).trans_lt hpi
  rw [Real.dist_eq]
  calc |W (U s 0) (U s 1) - W (U t 0) (U t 1)|
      ≤ B * (|U s 0 - U t 0| + |U s 1 - U t 1|) := hlip (hD s hs) (hD t ht)
    _ ≤ (B + 1) * (|U s 0 - U t 0| + |U s 1 - U t 1|) := by
        nlinarith [abs_nonneg (U s 0 - U t 0), abs_nonneg (U s 1 - U t 1)]
    _ < (B + 1) * (ε / (2 * (B + 1)) + ε / (2 * (B + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add h0 h1) (by linarith)
    _ = ε := by field_simp; ring

private lemma intervalIntegrable_rtbpTorqueW_fullEjection' {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1)
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a b : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hb : b ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1))
      MeasureTheory.volume a b :=
  ((continuousOn_disk_lip'' (continuousOn_fullEjectionRTBP μ n ξ θ₀)
    (fun s hs ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hs).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂
      (hξ.trans pertXiMax_le_inv_five))).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_rtbpTorqueW_unpert' {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1)
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a b : ℝ) :
    IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
      MeasureTheory.volume a b :=
  ((continuousOn_disk_lip'' (continuous_unpertEjection n ξ θ₀).continuousOn
    (fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂
      (hξ.trans pertXiMax_le_inv_five))).mono
    (Set.subset_univ (uIcc a b))).intervalIntegrable

private lemma intervalIntegrable_hillTorqueW_fullEjection' {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a b : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hb : b ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun s ↦ hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1))
      MeasureTheory.volume a b :=
  ((continuousOn_disk_lip'' (continuousOn_fullEjectionHill n ξ θ₀)
    (fun s hs ↦ (fullEjectionHill_norm_sq_le_two hn hξ θ₀ hs).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_hillTorqueW_sub_hillTorqueW_le hd₁ hd₂)).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_hillTorqueW_unpert' (n : ℕ) (ξ θ₀ a b : ℝ) :
    IntervalIntegrable (fun s ↦ hillTorqueW ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
      MeasureTheory.volume a b :=
  ((continuousOn_disk_lip'' (continuous_unpertEjection n ξ θ₀).continuousOn
    (fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_hillTorqueW_sub_hillTorqueW_le hd₁ hd₂)).mono
    (Set.subset_univ (uIcc a b))).intervalIntegrable

private lemma sharpened_min_dist_core {k n : ℕ} {α ξ T_j : ℝ}
    {U₀ U : ℝ → (Fin 4 → ℝ)} {R' R'' : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (hT_oo : T_j ∈ Ioo 0 (2 * Real.pi)) (hR'_Tj : R' T_j = 0)
    (hT_near : |T_j - (k : ℝ) * Real.pi / (n : ℝ)| < Real.pi / (6 * (n : ℝ)))
    (hR'_cont : ContinuousOn R' (Icc 0 (2 * Real.pi)))
    (hR'_deriv : ∀ T ∈ Ioo 0 (2 * Real.pi), HasDerivAt R' (R'' T) T)
    (hR'_val : ∀ T ∈ Icc 0 (2 * Real.pi), R' T = scaledSqDistDeriv (U T))
    (hR'' : ∀ T ∈ Icc 0 (2 * Real.pi),
      |R'' T - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
        (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6))
    (hU₀_eq : ∀ T, U T = U₀ T + (U T - U₀ T))
    (hU₀_zero : U₀ ((k : ℝ) * Real.pi / (n : ℝ)) 0 = 0 ∧
      U₀ ((k : ℝ) * Real.pi / (n : ℝ)) 1 = 0)
    (hpert_pos : |(U ((k : ℝ) * Real.pi / (n : ℝ)) 0 - U₀ ((k : ℝ) * Real.pi / (n : ℝ)) 0)| +
        |(U ((k : ℝ) * Real.pi / (n : ℝ)) 1 - U₀ ((k : ℝ) * Real.pi / (n : ℝ)) 1)| ≤
      2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ))
    (hU_vel : |U ((k : ℝ) * Real.pi / (n : ℝ)) 2| ≤ 2 * (n : ℝ) ∧
      |U ((k : ℝ) * Real.pi / (n : ℝ)) 3| ≤ 2 * (n : ℝ)) :
    |T_j - (k : ℝ) * Real.pi / (n : ℝ)| ≤ 19200000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2 := by
  have hn : 1 ≤ n := le_trans hk hkn.le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn_lt : (k : ℝ) < n := by exact_mod_cast hkn
  let c_k : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
  have hc_oo : c_k ∈ Ioo 0 (2 * Real.pi) := by
    refine ⟨div_pos (mul_pos hk_pos Real.pi_pos) hn_pos, ?_⟩
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hc_cc : c_k ∈ Icc 0 (2 * Real.pi) := Ioo_subset_Icc_self hc_oo
  have hU_pos_sum : |U c_k 0| + |U c_k 1| ≤ 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) := by
    have h0 : U c_k 0 = U c_k 0 - U₀ c_k 0 := by
      have := congrFun (hU₀_eq c_k) 0; simp only [Pi.add_apply, Pi.sub_apply] at this
      rw [hU₀_zero.1] at *; ring
    have h1 : U c_k 1 = U c_k 1 - U₀ c_k 1 := by
      have := congrFun (hU₀_eq c_k) 1; simp only [Pi.add_apply, Pi.sub_apply] at this
      rw [hU₀_zero.2] at *; ring
    rw [h0, h1]; exact hpert_pos
  have hRc_le : |R' c_k| ≤ 8 * pertM1 * α * |ξ| ^ 6 := by
    rw [hR'_val c_k hc_cc, scaledSqDistDeriv_def, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (U c_k 0 * U c_k 2) (U c_k 1 * U c_k 3)
    rw [abs_mul, abs_mul] at htri
    have hm0 : |U c_k 0| * |U c_k 2| ≤ |U c_k 0| * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hU_vel.1 (abs_nonneg _)
    have hm1 : |U c_k 1| * |U c_k 3| ≤ |U c_k 1| * (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hU_vel.2 (abs_nonneg _)
    have h4n : 2 * (|U c_k 0| * |U c_k 2| + |U c_k 1| * |U c_k 3|) ≤
        4 * (n : ℝ) * (|U c_k 0| + |U c_k 1|) := by linarith
    have hm4n := mul_le_mul_of_nonneg_left hU_pos_sum (by positivity : 0 ≤ 4 * (n : ℝ))
    have heq : 4 * (n : ℝ) * (2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ)) = 8 * pertM1 * α * |ξ| ^ 6 := by
      field_simp [hn_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left htri (by norm_num)).trans (h4n.trans (hm4n.trans_eq heq))
  rcases eq_or_ne T_j c_k with heq | hne
  · rw [heq, sub_self, abs_zero]
    positivity [pertM1_pos.le]
  let a := min T_j c_k
  let b := max T_j c_k
  have hab : a < b := min_lt_max.mpr hne
  have hsub_oo : Icc a b ⊆ Ioo 0 (2 * Real.pi) := fun s hs ↦
    ⟨(lt_min hT_oo.1 hc_oo.1).trans_le hs.1, hs.2.trans_lt (max_lt hT_oo.2 hc_oo.2)⟩
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope R' R'' hab
    (hR'_cont.mono (hsub_oo.trans Ioo_subset_Icc_self))
    fun s hs ↦ hR'_deriv s (hsub_oo (Ioo_subset_Icc_self hs))
  have hc_dist : |c - c_k| ≤ |T_j - c_k| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_eq : a = T_j := min_eq_left hlt.le
      have hb_eq : b = c_k := max_eq_right hlt.le
      rw [ha_eq, hb_eq] at hc_mem
      rw [abs_of_neg (sub_neg.mpr hc_mem.2), abs_of_neg (sub_neg.mpr hlt)]
      linarith [hc_mem.1]
    · have ha_eq : a = c_k := min_eq_right hgt.le
      have hb_eq : b = T_j := max_eq_left hgt.le
      rw [ha_eq, hb_eq] at hc_mem
      rw [abs_of_pos (sub_pos.mpr hc_mem.1), abs_of_pos (sub_pos.mpr hgt)]
      linarith [hc_mem.2]
  have harg_bd : |2 * (n : ℝ) * (c - c_k)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
    calc 2 * (n : ℝ) * |c - c_k| ≤ 2 * (n : ℝ) * |T_j - c_k| :=
          mul_le_mul_of_nonneg_left hc_dist (by positivity)
      _ ≤ 2 * (n : ℝ) * (Real.pi / (6 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hT_near.le (by positivity)
      _ = Real.pi / 3 := by field_simp [hn_pos.ne']; ring
  have hcos_ge : 1 / 2 ≤ Real.cos (2 * (n : ℝ) * c) := by
    have hc_arg : 2 * (n : ℝ) * c =
        2 * (n : ℝ) * (c - c_k) + ((2 * k : ℕ) : ℝ) * Real.pi := by
      dsimp [c_k]; push_cast; field_simp [hn_pos.ne']; ring
    rw [hc_arg, Real.cos_add_nat_mul_pi, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Real.cos_abs (2 * (n : ℝ) * (c - c_k))]
    have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) harg_bd
    rwa [Real.cos_pi_div_three] at hcos_mono
  have hR''_ge : (n : ℝ) ^ 2 / 2 ≤ R'' c := by
    have hrem := (abs_le.mp (hR'' c (Ioo_subset_Icc_self (hsub_oo (Ioo_subset_Icc_self hc_mem))))).1
    have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
    have hrc2 : radApproxConst2 * α * |ξ| ^ 6 ≤ 1 / 2 := by
      rw [radApproxConst2_def]
      have h1 : 100000000000 * α ≤ 100000000000 := by nlinarith
      have hm := mul_le_mul h1 hξ6 (by positivity) (by positivity)
      linarith
    have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff_eq : |R' b - R' a| = |R'' c| * (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  have hba_eq : b - a = |T_j - c_k| := by
    dsimp [a, b]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, abs_of_neg (sub_neg.mpr hlt)]; ring
    · rw [max_eq_left hgt.le, min_eq_right hgt.le, abs_of_pos (sub_pos.mpr hgt)]
  have hRba_eq : |R' b - R' a| = |R' c_k| := by
    dsimp [a, b]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le, hR'_Tj, sub_zero]
    · rw [max_eq_left hgt.le, min_eq_right hgt.le, hR'_Tj, zero_sub, abs_neg]
  rw [hba_eq, hRba_eq] at hdiff_eq
  have hR''_abs : (n : ℝ) ^ 2 / 2 ≤ |R'' c| :=
    hR''_ge.trans (le_abs_self _)
  have hn2_pos : 0 < (n : ℝ) ^ 2 / 2 := by positivity
  have hstep : (n : ℝ) ^ 2 / 2 * |T_j - c_k| ≤ 8 * pertM1 * α * |ξ| ^ 6 := by
    calc (n : ℝ) ^ 2 / 2 * |T_j - c_k| ≤ |R'' c| * |T_j - c_k| :=
          mul_le_mul_of_nonneg_right hR''_abs (abs_nonneg _)
      _ = |R' c_k| := hdiff_eq.symm
      _ ≤ 8 * pertM1 * α * |ξ| ^ 6 := hRc_le
  have hfin : |T_j - c_k| ≤ 2 * (8 * pertM1 * α * |ξ| ^ 6) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)]
    linarith
  exact hfin.trans_eq (by rw [pertM1_def]; ring)

private lemma no_interior_collision_zero_contradiction {k n : ℕ}
    {α ξ θ₀ I_pert_k I_pert_n I_tail_k I_tail_n arch_k arch_n : ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax)
    (hzero_k : (n : ℝ) / (k : ℝ) * I_pert_k + arch_k + (n : ℝ) / (k : ℝ) * I_tail_k = 0)
    (hzero_n : I_pert_n + arch_n + I_tail_n = 0)
    (hpert_k : |I_pert_k| ≤ 12000000000000000 * ((k : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ))
    (hpert_n : |I_pert_n| ≤ 12000000000000000 * ((n : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ))
    (htail_k : |I_tail_k| ≤ 2500000 * |ξ| ^ 6 * (19200000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2))
    (htail_n : |I_tail_n| ≤ 2500000 * |ξ| ^ 6 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2))
    (harch : |(arch_k - arch_n) -
        15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9| ≤
      25000000000 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11)
    (hcos : 1 / 2 ≤ |Real.cos (4 * θ₀)|) :
    False := by
  have hn : 1 ≤ n := le_trans hk hkn.le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1_le_k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_le_n : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
  have h1_le_nk : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by linarith
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_inv_n : 1 / (n : ℝ) ≤ ((n : ℝ) - (k : ℝ)) / (n : ℝ) :=
    div_le_div_of_nonneg_right h1_le_nk hn_pos.le
  have h_nk_pos : 0 < ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by positivity
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ2 : |ξ| ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ hξ_pos.le hξ1 2
  have hξ3 : |ξ| ^ 3 ≤ (1 / 1000000 : ℝ) ^ 3 := pow_le_pow_left₀ hξ_pos.le hξ1 3
  have hpow9_pos : 0 < |ξ| ^ 9 := pow_pos hξ_pos 9
  let scale : ℝ := (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 9
  have hscale_pos : 0 < scale := mul_pos h_nk_pos hpow9_pos
  have hpk : |(n : ℝ) / (k : ℝ) * I_pert_k| ≤ (1 / 4 : ℝ) * scale := by
    rw [abs_mul, abs_of_pos (div_pos hn_pos hk_pos)]
    have hm1 := mul_le_mul_of_nonneg_left hpert_k (div_pos hn_pos hk_pos).le
    have heq1 : (n : ℝ) / (k : ℝ) *
        (12000000000000000 * ((k : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ)) =
        12000000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) := by
      field_simp [hk_pos.ne', hn_pos.ne']
    rw [heq1] at hm1
    have hm2 : 12000000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) ≤
        12000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
      rw [show |ξ| ^ 12 = |ξ| ^ 3 * |ξ| ^ 9 by ring]
      gcongr
    have hnum : 12000000000000000 * |ξ| ^ 3 ≤ 1 / 4 := by linarith
    calc (n : ℝ) / (k : ℝ) * |I_pert_k|
        ≤ 12000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) :=
          hm1.trans hm2
      _ = (12000000000000000 * |ξ| ^ 3) * scale := by dsimp [scale]; ring
      _ ≤ (1 / 4 : ℝ) * scale := mul_le_mul_of_nonneg_right hnum hscale_pos.le
  have hpn : |I_pert_n| ≤ (1 / 4 : ℝ) * scale := by
    have heq1 : 12000000000000000 * ((n : ℝ) / (n : ℝ)) * α * |ξ| ^ 12 / (n : ℝ) =
        12000000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq1] at hpert_n
    have hm2 : 12000000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) ≤
        12000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
      rw [show |ξ| ^ 12 = |ξ| ^ 3 * |ξ| ^ 9 by ring]
      gcongr
    have hnum : 12000000000000000 * |ξ| ^ 3 ≤ 1 / 4 := by linarith
    calc |I_pert_n|
        ≤ 12000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) :=
          hpert_n.trans hm2
      _ = (12000000000000000 * |ξ| ^ 3) * scale := by dsimp [scale]; ring
      _ ≤ (1 / 4 : ℝ) * scale := mul_le_mul_of_nonneg_right hnum hscale_pos.le
  have htk : |(n : ℝ) / (k : ℝ) * I_tail_k| ≤ (1 / 4 : ℝ) * scale := by
    rw [abs_mul, abs_of_pos (div_pos hn_pos hk_pos)]
    have hm1 := mul_le_mul_of_nonneg_left htail_k (div_pos hn_pos hk_pos).le
    have heq1 : (n : ℝ) / (k : ℝ) *
        (2500000 * |ξ| ^ 6 * (19200000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2)) =
        48000000000000000 * α * |ξ| ^ 12 * (1 / (k : ℝ)) * (1 / (n : ℝ)) := by
      field_simp [hk_pos.ne', hn_pos.ne']; ring
    rw [heq1] at hm1
    have h_inv_k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ h1_le_k hk_pos.le
    have hm2 : 48000000000000000 * α * |ξ| ^ 12 * (1 / (k : ℝ)) * (1 / (n : ℝ)) ≤
        48000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * 1 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
      rw [show |ξ| ^ 12 = |ξ| ^ 3 * |ξ| ^ 9 by ring]
      gcongr
    have hnum : 48000000000000000 * |ξ| ^ 3 ≤ 1 / 4 := by linarith
    calc (n : ℝ) / (k : ℝ) * |I_tail_k|
        ≤ 48000000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * 1 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) :=
          hm1.trans hm2
      _ = (48000000000000000 * |ξ| ^ 3) * scale := by dsimp [scale]; ring
      _ ≤ (1 / 4 : ℝ) * scale := mul_le_mul_of_nonneg_right hnum hscale_pos.le
  have htn : |I_tail_n| ≤ (1 / 4 : ℝ) * scale := by
    have heq1 : 2500000 * |ξ| ^ 6 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) =
        20000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) * (1 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [heq1] at htail_n
    have h_inv_n1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ h1_le_n hn_pos.le
    have hm2 : 20000000000000 * α * |ξ| ^ 12 * (1 / (n : ℝ)) * (1 / (n : ℝ)) ≤
        20000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * 1 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
      rw [show |ξ| ^ 12 = |ξ| ^ 3 * |ξ| ^ 9 by ring]
      gcongr
    have hnum : 20000000000000 * |ξ| ^ 3 ≤ 1 / 4 := by linarith
    calc |I_tail_n|
        ≤ 20000000000000 * 1 * (|ξ| ^ 3 * |ξ| ^ 9) * 1 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) :=
          htail_n.trans hm2
      _ = (20000000000000 * |ξ| ^ 3) * scale := by dsimp [scale]; ring
      _ ≤ (1 / 4 : ℝ) * scale := mul_le_mul_of_nonneg_right hnum hscale_pos.le
  have harch_rem : 25000000000 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11 ≤
      (1 / 4 : ℝ) * scale := by
    have hnum : 25000000000 * |ξ| ^ 2 ≤ 1 / 4 := by linarith
    calc 25000000000 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 11
        = (25000000000 * |ξ| ^ 2) * scale := by dsimp [scale]; ring
      _ ≤ (1 / 4 : ℝ) * scale := mul_le_mul_of_nonneg_right hnum hscale_pos.le
  have hid : 15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9 =
      -((arch_k - arch_n) -
        15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9) -
      ((n : ℝ) / (k : ℝ) * I_pert_k + (n : ℝ) / (k : ℝ) * I_tail_k - I_pert_n - I_tail_n) := by
    linear_combination hzero_k - hzero_n
  have hmain_upper :
      |15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9| ≤
        (5 / 4 : ℝ) * scale := by
    rw [hid]
    have ht1 := abs_sub
      (-((arch_k - arch_n) -
        15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9))
      ((n : ℝ) / (k : ℝ) * I_pert_k + (n : ℝ) / (k : ℝ) * I_tail_k - I_pert_n - I_tail_n)
    rw [abs_neg] at ht1
    have ht2 := abs_sub
      ((n : ℝ) / (k : ℝ) * I_pert_k + (n : ℝ) / (k : ℝ) * I_tail_k - I_pert_n) I_tail_n
    have ht3 := abs_sub ((n : ℝ) / (k : ℝ) * I_pert_k + (n : ℝ) / (k : ℝ) * I_tail_k) I_pert_n
    have ht4 := abs_add_le ((n : ℝ) / (k : ℝ) * I_pert_k) ((n : ℝ) / (k : ℝ) * I_tail_k)
    linarith [harch, harch_rem, hpk, hpn, htk, htn]
  have hmain_lower :
      (135 / 4 : ℝ) * scale ≤
        |15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9| := by
    have hrew : 15 * Real.pi ^ 2 * ((k : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) *
          Real.cos (4 * θ₀) * ξ ^ 9 =
        -(15 / 2 * Real.pi ^ 2 * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * Real.cos (4 * θ₀) * ξ ^ 9) := by
      ring
    rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 15 / 2),
      abs_of_pos (sq_pos_of_pos Real.pi_pos),
      abs_of_pos h_nk_pos, abs_pow]
    have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : (135 / 4 : ℝ) * ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 9) ≤
        (15 / 2 * Real.pi ^ 2 * (((n : ℝ) - (k : ℝ)) / (n : ℝ))) * |Real.cos (4 * θ₀)| *
          |ξ| ^ 9 := by
      calc (135 / 4 : ℝ) * ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) * |ξ| ^ 9)
          = (15 / 2 * 9 * (((n : ℝ) - (k : ℝ)) / (n : ℝ))) * (1 / 2) * |ξ| ^ 9 := by ring
        _ ≤ (15 / 2 * Real.pi ^ 2 * (((n : ℝ) - (k : ℝ)) / (n : ℝ))) * |Real.cos (4 * θ₀)| *
            |ξ| ^ 9 := by gcongr
    exact h1
  linarith

/-! ### 4. Interior collision exclusion and full `n`-EC orbit theorems -/

/-- For every nonzero `ξ` with `|ξ| ≤ xiMainMax` and any zero `θ₀` of `angMomFnRTBP μ n ξ`,
the trajectory `fullEjectionRTBP μ n ξ θ₀` has no interior primary collision on
`(0, tStarRTBP μ n ξ θ₀)`. -/
theorem no_interior_collision_fullEjectionRTBP_of_angMomFn_eq_zero {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hang : angMomFnRTBP μ n ξ θ₀ = 0) :
    ∀ T ∈ Ioo 0 (tStarRTBP μ n ξ θ₀),
      0 < scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T) ∧
        ¬(fullEjectionRTBP μ n ξ θ₀ T 0 = 0 ∧ fullEjectionRTBP μ n ξ θ₀ T 1 = 0) := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hξ5 := hξp.trans pertXiMax_le_inv_five
  have hosc := oscillatory_fullEjectionRTBP hμ hn hξt θ₀
  have hsol := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀
  have hcos := one_half_le_abs_cos_four_of_angMomFnRTBP_eq_zero hμ hn hξ0 hξ hang
  have htStar_col := scaledSqDist_fullEjectionRTBP_tStar_eq_zero hμ hn hξt hang
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have htStar_oo := tStar_mem_Ioo_two_pi hn (tStarRTBP_spec hμ hn hξt θ₀).1
  have htStar_cc := Ioo_subset_Icc_self htStar_oo
  have hpos_all : ∀ T ∈ Ioo 0 (tStarRTBP μ n ξ θ₀),
      0 < scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T) := by
    refine hosc.2.2.2.2.2.2.mpr fun j ↦ ?_
    by_contra hle
    push Not at hle
    let T_j := oscillatoryMinRoot (fun T ↦ scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T)) n j
    have hTj_spec := hosc.2.2.2.2.2.1 j
    have hTj_oo : T_j ∈ Ioo 0 (2 * Real.pi) :=
      ⟨hTj_spec.1.1, hTj_spec.1.2.trans htStar_oo.2⟩
    have hTj_cc := Ioo_subset_Icc_self hTj_oo
    have hR_Tj0 : scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T_j) = 0 := by
      have hnn : 0 ≤ scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T_j) := by
        rw [scaledSqDist_def]; positivity
      linarith
    have hU_Tj0 : fullEjectionRTBP μ n ξ θ₀ T_j 0 = 0 ∧
        fullEjectionRTBP μ n ξ θ₀ T_j 1 = 0 := by
      rw [scaledSqDist_def] at hR_Tj0
      have hs0 := sq_nonneg (fullEjectionRTBP μ n ξ θ₀ T_j 0)
      have hs1 := sq_nonneg (fullEjectionRTBP μ n ξ θ₀ T_j 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    let k : ℕ := (j : ℕ) + 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; have := j.isLt; omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let c_k : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
    have hc_cc : c_k ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, by
      rw [div_le_iff₀ hn_pos]; nlinarith [show (k : ℝ) ≤ n by exact_mod_cast hkn.le, Real.pi_pos]⟩
    have hU0_zero : unpertEjection n ξ θ₀ c_k 0 = 0 ∧ unpertEjection n ξ θ₀ c_k 1 = 0 := by
      have harg : (n : ℝ) * c_k = (k : ℝ) * Real.pi := by dsimp [c_k]; field_simp [hn_pos.ne']
      rw [unpertEjection_apply_zero, unpertEjection_apply_one, harg, Real.sin_nat_mul_pi]
      simp
    have hpert_pos : |fullEjectionRTBP μ n ξ θ₀ c_k 0 - unpertEjection n ξ θ₀ c_k 0| +
        |fullEjectionRTBP μ n ξ θ₀ c_k 1 - unpertEjection n ξ θ₀ c_k 1| ≤
        2 * pertM1 * μ * |ξ| ^ 6 / (n : ℝ) := by
      have hw := (weightedStateNorm_le_weightedSupNorm n
        (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hc_cc).trans
        (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξp θ₀)
      have hxi6 : ξ ^ 6 = |ξ| ^ 6 := by rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, ← sq_abs ξ]; ring
      rw [hxi6] at hw
      have hpos := abs_pos_sum_le_weightedStateNorm hn (pertFixedPointRTBP μ n ξ θ₀ c_k)
      rw [fullEjectionRTBP_def, Pi.add_apply, add_sub_cancel_left, Pi.add_apply,
        add_sub_cancel_left]
      exact hpos.trans (div_le_div_of_nonneg_right hw hn_pos.le)
    have hTj_sharp := sharpened_min_dist_core hk hkn hμ.1.le hμ.2.le hξt hTj_oo hTj_spec.2.1
      hTj_spec.2.2.2 hsol.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun _ _ ↦ rfl)
      (fun T hT ↦ abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le hμ hn hξp θ₀ hT)
      (fun T ↦ by ext i; simp) hU0_zero hpert_pos
      ⟨abs_fullEjectionRTBP_two_le hμ hn hξp θ₀ hc_cc,
       abs_fullEjectionRTBP_three_le hμ hn hξp θ₀ hc_cc⟩
    have hm_k : modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ T_j) = 0 :=
      modAngMom_zero_pos ξ hU_Tj0.1 hU_Tj0.2
    have hm_n : modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) = 0 :=
      modAngMom_zero_pos ξ htStar_col.1 htStar_col.2.1
    rw [modAngMom_fullEjectionRTBP_eq_integral hμ hn hξp θ₀ hTj_cc] at hm_k
    rw [modAngMom_fullEjectionRTBP_eq_integral hμ hn hξp θ₀ htStar_cc] at hm_n
    have hint_k : (∫ s in (0 : ℝ)..T_j, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) = 0 :=
      (mul_eq_zero.mp hm_k).resolve_left hμ.1.ne'
    have hint_n : (∫ s in (0 : ℝ)..(tStarRTBP μ n ξ θ₀), rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) = 0 :=
      (mul_eq_zero.mp hm_n).resolve_left hμ.1.ne'
    let I_pert_k := (∫ s in (0 : ℝ)..c_k, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) -
      (∫ s in (0 : ℝ)..c_k, rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
    let I_pert_n := (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) -
      (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
    let I_tail_k := ∫ s in c_k..T_j, rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)
    let I_tail_n := ∫ s in Real.pi..(tStarRTBP μ n ξ θ₀), rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)
    let arch_k := (1 / (k : ℝ)) * ∑ m ∈ Finset.range k,
      rtbpArchIntegral μ n ξ (θ₀ - (m : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)
    let arch_n := (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
      rtbpArchIntegral μ n ξ (θ₀ - (m : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)
    have hsplit_k : (∫ s in (0 : ℝ)..T_j, rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) =
        I_pert_k + (k : ℝ) / (n : ℝ) * arch_k + I_tail_k := by
      have h1 := intervalIntegrable_rtbpTorqueW_fullEjection' hμ hn hξp θ₀ 0 c_k
        (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hc_cc
      have h2 := intervalIntegrable_rtbpTorqueW_fullEjection' hμ hn hξp θ₀ c_k T_j hc_cc hTj_cc
      have hunp := integral_rtbpTorqueW_unpertEjection_mul_pi_div hμ hn hξ5 θ₀ k
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hunp' : ∫ s in (0 : ℝ)..c_k, rtbpTorqueW μ n ξ
          (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1) =
          (k : ℝ) / (n : ℝ) * arch_k := by
        dsimp only [c_k, arch_k]
        rw [hunp, ← mul_assoc]
        congr 1
        field_simp [hk_ne, hn_pos.ne']
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hunp']
      dsimp only [I_pert_k, I_tail_k]; ring
    have hsplit_n : (∫ s in (0 : ℝ)..(tStarRTBP μ n ξ θ₀), rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) =
        I_pert_n + arch_n + I_tail_n := by
      have h1 := intervalIntegrable_rtbpTorqueW_fullEjection' hμ hn hξp θ₀ 0 Real.pi
        (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
      have h2 := intervalIntegrable_rtbpTorqueW_fullEjection' hμ hn hξp θ₀ Real.pi
        (tStarRTBP μ n ξ θ₀) hpi_mem htStar_cc
      have hunp := integral_rtbpTorqueW_unpertEjection_mul_pi_div hμ hn hξ5 θ₀ n
      have hunp' : ∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
          (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1) = arch_n := by
        have heq : (n : ℝ) * Real.pi / (n : ℝ) = Real.pi := by field_simp [hn_pos.ne']
        rwa [heq] at hunp
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hunp']
      dsimp [I_pert_n, I_tail_n]; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hzero_k : (n : ℝ) / (k : ℝ) * I_pert_k + arch_k + (n : ℝ) / (k : ℝ) * I_tail_k = 0 := by
      have hm := congrArg (fun x ↦ (n : ℝ) / (k : ℝ) * x) (hint_k.symm.trans hsplit_k)
      simp only [mul_zero] at hm
      calc (n : ℝ) / (k : ℝ) * I_pert_k + arch_k + (n : ℝ) / (k : ℝ) * I_tail_k
          = (n : ℝ) / (k : ℝ) * (I_pert_k + (k : ℝ) / (n : ℝ) * arch_k + I_tail_k) := by
              field_simp [hk_ne, hn_pos.ne']
        _ = 0 := hm.symm
    have hzero_n : I_pert_n + arch_n + I_tail_n = 0 := hsplit_n.symm.trans hint_n
    have hpk := abs_integral_rtbpTorqueW_fullEjection_sub_unpert_le hμ hn hkn.le hξp θ₀
    have hpn := abs_integral_rtbpTorqueW_fullEjection_sub_unpert_le hμ hn le_rfl hξp θ₀
    rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_pos.ne']] at hpn
    have htk := (abs_integral_rtbpTorqueW_fullEjection_tail_le hμ hn hξp θ₀ c_k T_j
      hc_cc hTj_cc).trans (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hTj_sharp)
        (by positivity))
    have htn := (abs_integral_rtbpTorqueW_fullEjection_tail_le hμ hn hξp θ₀ Real.pi
      (tStarRTBP μ n ξ θ₀) hpi_mem htStar_cc).trans
      (mul_le_mul_of_nonneg_left (tStarRTBP_spec hμ hn hξt θ₀).2.2.2.1 (by positivity))
    have harch := abs_rtbpArchIntegral_avg_sub_le hμ hk hkn hξ5 (α := θ₀)
    exact no_interior_collision_zero_contradiction hk hkn hμ.1.le hμ.2.le hξ0 hξ hzero_k hzero_n
      hpk hpn htk htn harch hcos
  refine fun T hT ↦ ⟨hpos_all T hT, fun ⟨h0, h1⟩ ↦ ?_⟩
  have hlt := hpos_all T hT
  rw [scaledSqDist_def, h0, h1] at hlt
  linarith

/-- For every nonzero `ξ` with `|ξ| ≤ xiMainMax` and any zero `θ₀` of `angMomFnHill n ξ`,
the trajectory `fullEjectionHill n ξ θ₀` has no interior primary collision on
`(0, tStarHill n ξ θ₀)`. -/
theorem no_interior_collision_fullEjectionHill_of_angMomFn_eq_zero {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hang : angMomFnHill n ξ θ₀ = 0) :
    ∀ T ∈ Ioo 0 (tStarHill n ξ θ₀),
      0 < scaledSqDist (fullEjectionHill n ξ θ₀ T) ∧
        ¬(fullEjectionHill n ξ θ₀ T 0 = 0 ∧ fullEjectionHill n ξ θ₀ T 1 = 0) := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hξ5 := hξp.trans pertXiMax_le_inv_five
  have hosc := oscillatory_fullEjectionHill hn hξt θ₀
  have hsol := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀
  have hcos := one_half_le_abs_cos_four_of_angMomFnHill_eq_zero hn hξ0 hξ hang
  have htStar_col := scaledSqDist_fullEjectionHill_tStar_eq_zero hn hξt hang
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have htStar_oo := tStar_mem_Ioo_two_pi hn (tStarHill_spec hn hξt θ₀).1
  have htStar_cc := Ioo_subset_Icc_self htStar_oo
  have hpos_all : ∀ T ∈ Ioo 0 (tStarHill n ξ θ₀),
      0 < scaledSqDist (fullEjectionHill n ξ θ₀ T) := by
    refine hosc.2.2.2.2.2.2.mpr fun j ↦ ?_
    by_contra hle
    push Not at hle
    let T_j := oscillatoryMinRoot (fun T ↦ scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T)) n j
    have hTj_spec := hosc.2.2.2.2.2.1 j
    have hTj_oo : T_j ∈ Ioo 0 (2 * Real.pi) :=
      ⟨hTj_spec.1.1, hTj_spec.1.2.trans htStar_oo.2⟩
    have hTj_cc := Ioo_subset_Icc_self hTj_oo
    have hR_Tj0 : scaledSqDist (fullEjectionHill n ξ θ₀ T_j) = 0 := by
      have hnn : 0 ≤ scaledSqDist (fullEjectionHill n ξ θ₀ T_j) := by
        rw [scaledSqDist_def]; positivity
      linarith
    have hU_Tj0 : fullEjectionHill n ξ θ₀ T_j 0 = 0 ∧
        fullEjectionHill n ξ θ₀ T_j 1 = 0 := by
      rw [scaledSqDist_def] at hR_Tj0
      have hs0 := sq_nonneg (fullEjectionHill n ξ θ₀ T_j 0)
      have hs1 := sq_nonneg (fullEjectionHill n ξ θ₀ T_j 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    let k : ℕ := (j : ℕ) + 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkn : k < n := by dsimp [k]; have := j.isLt; omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let c_k : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
    have hc_cc : c_k ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, by
      rw [div_le_iff₀ hn_pos]; nlinarith [show (k : ℝ) ≤ n by exact_mod_cast hkn.le, Real.pi_pos]⟩
    have hU0_zero : unpertEjection n ξ θ₀ c_k 0 = 0 ∧ unpertEjection n ξ θ₀ c_k 1 = 0 := by
      have harg : (n : ℝ) * c_k = (k : ℝ) * Real.pi := by dsimp [c_k]; field_simp [hn_pos.ne']
      rw [unpertEjection_apply_zero, unpertEjection_apply_one, harg, Real.sin_nat_mul_pi]
      simp
    have hpert_pos : |fullEjectionHill n ξ θ₀ c_k 0 - unpertEjection n ξ θ₀ c_k 0| +
        |fullEjectionHill n ξ θ₀ c_k 1 - unpertEjection n ξ θ₀ c_k 1| ≤
        2 * pertM1 * 1 * |ξ| ^ 6 / (n : ℝ) := by
      have hw := (weightedStateNorm_le_weightedSupNorm n
        (continuousOn_pertFixedPointHill n ξ θ₀) hc_cc).trans
        (weightedSupNorm_pertFixedPointHill_le hn hξp θ₀)
      have hxi6 : ξ ^ 6 = |ξ| ^ 6 := by rw [show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, ← sq_abs ξ]; ring
      rw [hxi6] at hw
      have hpos := abs_pos_sum_le_weightedStateNorm hn (pertFixedPointHill n ξ θ₀ c_k)
      rw [fullEjectionHill_def, Pi.add_apply, add_sub_cancel_left, Pi.add_apply,
        add_sub_cancel_left]
      simpa only [mul_one] using hpos.trans (div_le_div_of_nonneg_right hw hn_pos.le)
    have hTj_sharp := sharpened_min_dist_core hk hkn zero_le_one le_rfl hξt hTj_oo hTj_spec.2.1
      hTj_spec.2.2.2 hsol.continuousOn_scaledSqDistDeriv
      (fun T hT ↦ hsol.hasDerivAt_scaledSqDistDeriv_Ioo hT)
      (fun _ _ ↦ rfl)
      (fun T hT ↦ by
        simpa only [mul_one] using
          abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le hn hξp θ₀ hT)
      (fun T ↦ by ext i; simp) hU0_zero hpert_pos
      ⟨abs_fullEjectionHill_two_le hn hξp θ₀ hc_cc,
       abs_fullEjectionHill_three_le hn hξp θ₀ hc_cc⟩
    have hm_k : modAngMom ξ (fullEjectionHill n ξ θ₀ T_j) = 0 :=
      modAngMom_zero_pos ξ hU_Tj0.1 hU_Tj0.2
    have hm_n : modAngMom ξ (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) = 0 :=
      modAngMom_zero_pos ξ htStar_col.1 htStar_col.2.1
    rw [modAngMom_fullEjectionHill_eq_integral hn hξp θ₀ hTj_cc] at hm_k
    rw [modAngMom_fullEjectionHill_eq_integral hn hξp θ₀ htStar_cc] at hm_n
    let I_pert_k := (∫ s in (0 : ℝ)..c_k, hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) -
      (∫ s in (0 : ℝ)..c_k, hillTorqueW ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
    let I_pert_n := (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) -
      (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
    let I_tail_k := ∫ s in c_k..T_j, hillTorqueW ξ
      (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)
    let I_tail_n := ∫ s in Real.pi..(tStarHill n ξ θ₀), hillTorqueW ξ
      (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)
    let arch_k := (1 / (k : ℝ)) * ∑ m ∈ Finset.range k,
      hillArchIntegral n ξ (θ₀ - (m : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)
    let arch_n := (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
      hillArchIntegral n ξ (θ₀ - (m : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)
    have hsplit_k : (∫ s in (0 : ℝ)..T_j, hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) =
        I_pert_k + (k : ℝ) / (n : ℝ) * arch_k + I_tail_k := by
      have h1 := intervalIntegrable_hillTorqueW_fullEjection' hn hξp θ₀ 0 c_k
        (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hc_cc
      have h2 := intervalIntegrable_hillTorqueW_fullEjection' hn hξp θ₀ c_k T_j hc_cc hTj_cc
      have hunp := integral_hillTorqueW_unpertEjection_mul_pi_div hn ξ θ₀ k
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hunp' : ∫ s in (0 : ℝ)..c_k, hillTorqueW ξ
          (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1) =
          (k : ℝ) / (n : ℝ) * arch_k := by
        dsimp only [c_k, arch_k]
        rw [hunp, ← mul_assoc]
        congr 1
        field_simp [hk_ne, hn_pos.ne']
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hunp']
      dsimp only [I_pert_k, I_tail_k]; ring
    have hsplit_n : (∫ s in (0 : ℝ)..(tStarHill n ξ θ₀), hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) =
        I_pert_n + arch_n + I_tail_n := by
      have h1 := intervalIntegrable_hillTorqueW_fullEjection' hn hξp θ₀ 0 Real.pi
        (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
      have h2 := intervalIntegrable_hillTorqueW_fullEjection' hn hξp θ₀ Real.pi
        (tStarHill n ξ θ₀) hpi_mem htStar_cc
      have hunp := integral_hillTorqueW_unpertEjection_mul_pi_div hn ξ θ₀ n
      have hunp' : ∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
          (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1) = arch_n := by
        have heq : (n : ℝ) * Real.pi / (n : ℝ) = Real.pi := by field_simp [hn_pos.ne']
        rwa [heq] at hunp
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hunp']
      dsimp only [I_pert_n, I_tail_n]; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hzero_k : (n : ℝ) / (k : ℝ) * I_pert_k + arch_k + (n : ℝ) / (k : ℝ) * I_tail_k = 0 := by
      have hm := congrArg (fun x ↦ (n : ℝ) / (k : ℝ) * x) (hm_k.symm.trans hsplit_k)
      simp only [mul_zero] at hm
      calc (n : ℝ) / (k : ℝ) * I_pert_k + arch_k + (n : ℝ) / (k : ℝ) * I_tail_k
          = (n : ℝ) / (k : ℝ) * (I_pert_k + (k : ℝ) / (n : ℝ) * arch_k + I_tail_k) := by
              field_simp [hk_ne, hn_pos.ne']
        _ = 0 := hm.symm
    have hzero_n : I_pert_n + arch_n + I_tail_n = 0 := hsplit_n.symm.trans hm_n
    have hpk := abs_integral_hillTorqueW_fullEjection_sub_unpert_le hn hkn.le hξp θ₀
    have hpn := abs_integral_hillTorqueW_fullEjection_sub_unpert_le hn le_rfl hξp θ₀
    rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_pos.ne']] at hpn
    have htk := (abs_integral_hillTorqueW_fullEjection_tail_le hn hξp θ₀ c_k T_j
      hc_cc hTj_cc).trans (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hTj_sharp)
        (by positivity))
    have htn := (abs_integral_hillTorqueW_fullEjection_tail_le hn hξp θ₀ Real.pi
      (tStarHill n ξ θ₀) hpi_mem htStar_cc).trans
      (mul_le_mul_of_nonneg_left (tStarHill_spec hn hξt θ₀).2.2.2.1 (by positivity))
    have harch := abs_hillArchIntegral_avg_sub_le hk hkn hξ5 (α := θ₀)
    exact no_interior_collision_zero_contradiction hk hkn zero_le_one le_rfl hξ0 hξ
      hzero_k hzero_n
      (by simpa only [mul_one] using hpk)
      (by simpa only [mul_one] using hpn)
      (by simpa only [mul_one] using htk)
      (by simpa only [mul_one] using htn)
      harch hcos
  refine fun T hT ↦ ⟨hpos_all T hT, fun ⟨h0, h1⟩ ↦ ?_⟩
  have hlt := hpos_all T hT
  rw [scaledSqDist_def, h0, h1] at hlt
  linarith

/-- Complete scaled RTBP `n`-EC orbit package at any zero `θ₀` of `angMomFnRTBP μ n ξ`
(`μ ∈ (0, 1)`, `1 ≤ n`, `ξ ≠ 0`, `|ξ| ≤ xiMainMax`). -/
theorem fullEjectionRTBP_n_ec_of_angMomFn_eq_zero {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hang : angMomFnRTBP μ n ξ θ₀ = 0) :
    let T_col := tStarRTBP μ n ξ θ₀
    let U := fullEjectionRTBP μ n ξ θ₀
    T_col ∈ Ioo 0 (2 * Real.pi) ∧
      T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) ∧
      IsScaledRTBPSolutionOn μ n ξ (Icc 0 T_col) U ∧
      (∀ T ∈ Icc 0 (2 * Real.pi),
        U T 0 ^ 2 + U T 1 ^ 2 ≤ 2 ∧ |U T 2| ≤ 2 * (n : ℝ) ∧ |U T 3| ≤ 2 * (n : ℝ)) ∧
      U 0 = scaledEjectionInit n θ₀ ∧
      U T_col 0 = 0 ∧ U T_col 1 = 0 ∧ scaledSqDist (U T_col) = 0 ∧
      (∀ T ∈ Ioo 0 T_col, 0 < scaledSqDist (U T) ∧ ¬(U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} = n := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hspec := tStarRTBP_spec hμ hn hξt θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle56 : tStarRTBP μ n ξ θ₀ ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) := by
    have hdiff : Real.pi / (12 * (n : ℝ)) ≤ 5 * Real.pi / (6 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    linarith [hspec.1.2]
  have hsub : Icc 0 (tStarRTBP μ n ξ θ₀) ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans ht_oo.2.le⟩
  have hsol := (isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₀).mono hsub
  have hterm := scaledSqDist_fullEjectionRTBP_tStar_eq_zero hμ hn hξt hang
  have hno_int := no_interior_collision_fullEjectionRTBP_of_angMomFn_eq_zero hμ hn hξ0 hξ hang
  have hosc := (oscillatory_fullEjectionRTBP hμ hn hξt θ₀).2.2.2.1
  refine ⟨ht_oo, hle56, hsol, fullEjectionRTBP_box_bounds hμ hn hξp θ₀,
    by rw [fullEjectionRTBP_zero_time, scaledEjectionInit_def],
    hterm.1, hterm.2.1, hterm.2.2, hno_int, ?_⟩
  simpa only [← scaledSqDist_def] using hosc

/-- Complete scaled Hill `n`-EC orbit package at any zero `θ₀` of `angMomFnHill n ξ`
(`1 ≤ n`, `ξ ≠ 0`, `|ξ| ≤ xiMainMax`). -/
theorem fullEjectionHill_n_ec_of_angMomFn_eq_zero {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hang : angMomFnHill n ξ θ₀ = 0) :
    let T_col := tStarHill n ξ θ₀
    let U := fullEjectionHill n ξ θ₀
    T_col ∈ Ioo 0 (2 * Real.pi) ∧
      T_col ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) ∧
      IsScaledHillSolutionOn n ξ (Icc 0 T_col) U ∧
      (∀ T ∈ Icc 0 (2 * Real.pi),
        U T 0 ^ 2 + U T 1 ^ 2 ≤ 2 ∧ |U T 2| ≤ 2 * (n : ℝ) ∧ |U T 3| ≤ 2 * (n : ℝ)) ∧
      U 0 = scaledEjectionInit n θ₀ ∧
      U T_col 0 = 0 ∧ U T_col 1 = 0 ∧ scaledSqDist (U T_col) = 0 ∧
      (∀ T ∈ Ioo 0 T_col, 0 < scaledSqDist (U T) ∧ ¬(U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {T : ℝ | T ∈ Ioo 0 T_col ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} = n := by
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hspec := tStarHill_spec hn hξt θ₀
  have ht_oo := tStar_mem_Ioo_two_pi hn hspec.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle56 : tStarHill n ξ θ₀ ≤ Real.pi + 5 * Real.pi / (6 * (n : ℝ)) := by
    have hdiff : Real.pi / (12 * (n : ℝ)) ≤ 5 * Real.pi / (6 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    linarith [hspec.1.2]
  have hsub : Icc 0 (tStarHill n ξ θ₀) ⊆ Icc 0 (2 * Real.pi) := fun T hT ↦
    ⟨hT.1, hT.2.trans ht_oo.2.le⟩
  have hsol := (isScaledHillSolutionOn_fullEjectionHill hn hξp θ₀).mono hsub
  have hterm := scaledSqDist_fullEjectionHill_tStar_eq_zero hn hξt hang
  have hno_int := no_interior_collision_fullEjectionHill_of_angMomFn_eq_zero hn hξ0 hξ hang
  have hosc := (oscillatory_fullEjectionHill hn hξt θ₀).2.2.2.1
  refine ⟨ht_oo, hle56, hsol, fullEjectionHill_box_bounds hn hξp θ₀,
    by rw [fullEjectionHill_zero_time, scaledEjectionInit_def],
    hterm.1, hterm.2.1, hterm.2.2, hno_int, ?_⟩
  simpa only [← scaledSqDist_def] using hosc

end

end Papers.arxiv_2203_02950
