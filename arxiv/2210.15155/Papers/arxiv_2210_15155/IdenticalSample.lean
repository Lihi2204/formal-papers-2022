module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kreer, Ayse Kizilersu, Jake Guscott,
   Lukas Christopher Schmitz, Anthony W. Thomas, "Maximum likelihood estimation for
   left-truncated log-logistic distributions with a given truncation point", arXiv:2210.15155
   (v1), https://arxiv.org/abs/2210.15155. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15155.ProfileLocus

/-!
# Identical-Sample Necessity and Non-Existence of MLE

Formalizes Theorem `thm:identical` (necessity of at least two distinct observations) of Kreer,
Kizilersu, Guscott, Schmitz, and Thomas (`arXiv:2210.15155v1`): when all observations
$X_1 = X_2 = \dots = X_N = c > 1$ are equal, the threshold parameters evaluate explicitly to
$\beta_0 = (\ln c)^{-1}$ and $\beta_C = \ln 2 / \ln c$, the profile locus is
$\Lambda(\beta) = c^\beta - 2$ for $\beta > \beta_C$, and the profile likelihood
$\tilde{\varphi}(\beta)$ is continuous and strictly increasing on $(0, \infty)$, so neither
$\tilde{\varphi}$, $\varphi$, nor the interior MLE equations admit a finite maximum or solution.

## Main declarations

- `identical_const_of_all_eq`, `all_eq_of_identical`: equivalence between pairwise equality and a
  common constant observation $c$.
- `betaZero_of_identical`, `betaCrit_of_identical`, `betaCrit_lt_betaZero_of_identical`:
  Theorem `thm:identical` (1).
- `c_rpow_sub_two_pos_of_betaCrit_lt`, `mleScoreLambda_eq_zero_of_identical`,
  `profileLambda_of_identical`: Theorem `thm:identical` (2).
- `profilePhi_of_le_betaCrit_of_identical`, `profilePhi_of_betaCrit_lt_of_identical`,
  `profilePhi_betaCrit_of_identical`, `tendsto_profilePhi_betaCrit_of_identical`,
  `profileScoreBeta_of_betaCrit_lt_of_identical`,
  `betaCrit_mul_rpow_sub_one_gt_of_betaCrit_lt`, `profileScoreBeta_pos_of_identical`,
  `strictMonoOn_profilePhi_of_identical`, `not_exists_isMaxOn_profilePhi_of_identical`,
  `not_exists_isMaxOn_objectivePhi_of_identical`, `not_exists_mle_solution_of_identical`:
  Theorem `thm:identical` (3).
- `strictMonoOn_profilePhi_of_all_eq`, `not_exists_mle_solution_of_all_eq`,
  `identicalSample_summary`: pairwise-equality corollaries and unified theorem wrapper.

## Source correspondence

- `loglogistic_paper_final.tex`, Section 2.3 (`thm:identical`),
  lines 351–377, and Section 5.3 (`Proof of Theorem thm:identical`), lines 1091–1138.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15155

open Filter Set Topology

public section

/-! ### Constant-Sample Reduction and Part (1): Threshold Parameters -/

/-- A nonempty sample whose observations are pairwise equal is identically constant. -/
theorem identical_const_of_all_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (heq : ∀ i j, X i = X j) :
    ∃ c : ℝ, ∀ i, X i = c :=
  ⟨X ⟨0, hN⟩, fun i ↦ heq i ⟨0, hN⟩⟩

/-- An identically constant sample has all observations pairwise equal. -/
theorem all_eq_of_identical {N : ℕ} {c : ℝ} {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    ∀ i j, X i = X j :=
  fun i j ↦ (hX i).trans (hX j).symm

/-- Sample log-sum $S = N \ln c$ for a constant sample $X_i = c$. -/
theorem sampleLogSum_of_identical {N : ℕ} {c : ℝ} {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    sampleLogSum X = (N : ℝ) * Real.log c := by
  rw [sampleLogSum_def]
  simp [hX]

/-- Auxiliary function $q(\beta) = c^{-\beta}$ for a constant sample $X_i = c$ with $N \ge 1$. -/
theorem sampleInvPowerMean_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) (β : ℝ) :
    sampleInvPowerMean X β = c ^ (-β) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sampleInvPowerMean_def]
  simp [hX, hN0]

/-- Exact formula $\beta_0 = (\ln c)^{-1}$ for an identical sample $X_i = c > 1$
(Theorem `thm:identical` (1)). -/
theorem betaZero_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c) {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) :
    betaZero X = (Real.log c)⁻¹ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlog : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  rw [betaZero_def, sampleLogSum_of_identical hX]
  field_simp [hN0, hlog]

private lemma rpow_log_two_div_log {c : ℝ} (hc : 1 < c) :
    c ^ (Real.log 2 / Real.log c) = 2 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlogc : Real.log c ≠ 0 := (Real.log_pos hc).ne'
  rw [Real.rpow_def_of_pos hc0, mul_div_cancel₀ _ hlogc, Real.exp_log (by norm_num)]

/-- Exact formula $\beta_C = \ln 2 / \ln c$ for an identical sample $X_i = c > 1$
(Theorem `thm:identical` (1)). -/
theorem betaCrit_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c) {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) :
    betaCrit X = Real.log 2 / Real.log c := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  have hβ_pos : 0 < Real.log 2 / Real.log c :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos hc)
  refine (betaCrit_unique hN hX1 hβ_pos ?_).symm
  rw [sampleInvPowerMean_of_identical hN hX, Real.rpow_neg (zero_lt_one.trans hc).le,
    rpow_log_two_div_log hc]
  norm_num

/-- Identity $c^{\beta_C} = 2$ for an identical sample $X_i = c > 1$. -/
theorem rpow_betaCrit_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c) {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) :
    c ^ betaCrit X = 2 := by
  rw [betaCrit_of_identical hN hc hX, rpow_log_two_div_log hc]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  simpa using Real.log_lt_log (by norm_num) h2

/-- Strict inequality $\beta_C < \beta_0$ for an identical sample $X_i = c > 1$. -/
theorem betaCrit_lt_betaZero_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    betaCrit X < betaZero X := by
  rw [betaCrit_of_identical hN hc hX, betaZero_of_identical hN hc hX, div_eq_mul_inv]
  exact mul_lt_of_lt_one_left (inv_pos.mpr (Real.log_pos hc)) log_two_lt_one

/-! ### Part (2): Explicit Profile Locus Formula for $\beta > \beta_C$ -/

/-- Positivity of $c^\beta - 2$ when $\beta > \beta_C$ for an identical sample $X_i = c > 1$. -/
theorem c_rpow_sub_two_pos_of_betaCrit_lt {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    0 < c ^ β - 2 := by
  have hlt : (2 : ℝ) < c ^ β := by
    rw [← rpow_betaCrit_of_identical hN hc hX]
    exact Real.rpow_lt_rpow_of_exponent_lt hc hβ
  linarith

/-- For $\beta > \beta_C$, $\lambda = c^\beta - 2$ solves the first MLE equation
`mleScoreLambda X 1 lam β = 0` (Theorem `thm:identical` (2)). -/
theorem mleScoreLambda_eq_zero_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    mleScoreLambda X 1 (c ^ β - 2) β = 0 := by
  have hlam : 0 < c ^ β - 2 := c_rpow_sub_two_pos_of_betaCrit_lt hN hc hX hβ
  rw [mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ (hX i).symm ▸ zero_lt_one.trans hc) hlam β,
    lambdaRHSRational_def, lambdaLHSRational_def]
  simp only [hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne', (by linarith : c ^ β - 1 ≠ 0)]
  ring

/-- Explicit formula $\Lambda(\beta) = c^\beta - 2$ for $\beta > \beta_C$
(Theorem `thm:identical` (2)). -/
theorem profileLambda_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c) {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    profileLambda X β = c ^ β - 2 := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  have hlam : 0 < c ^ β - 2 := c_rpow_sub_two_pos_of_betaCrit_lt hN hc hX hβ
  refine (profileLambda_unique hN hX1 ((betaCrit_pos hN hX1).trans hβ) hlam ?_).symm
  rw [← sub_eq_zero,
    ← mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ zero_lt_one.trans (hX1 i)) hlam β]
  exact mleScoreLambda_eq_zero_of_identical hN hc hX hβ

/-! ### Part (3): Profile Likelihood, Monotonicity, and Non-Existence of Finite Maxima -/

/-- Boundary branch $\tilde{\varphi}(\beta) = N \ln \beta - N \beta \ln c$ for
$\beta \le \beta_C$ (Theorem `thm:identical` (3)). -/
theorem profilePhi_of_le_betaCrit_of_identical {N : ℕ} {c : ℝ} {X : Fin N → ℝ}
    (hX : ∀ i, X i = c) {β : ℝ} (hβ : β ≤ betaCrit X) :
    profilePhi X β = (N : ℝ) * Real.log β - (N : ℝ) * β * Real.log c := by
  rw [profilePhi_of_le_betaCrit X hβ, sampleLogSum_of_identical hX]
  ring

/-- Interior branch $\tilde{\varphi}(\beta) = -N \ln(c^\beta - 1) + N \ln \beta +
N \beta \ln c - 2 N \ln 2$ for $\beta > \beta_C$ (Theorem `thm:identical` (3)). -/
theorem profilePhi_of_betaCrit_lt_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    profilePhi X β =
      -(N : ℝ) * Real.log (c ^ β - 1) + (N : ℝ) * Real.log β +
        (N : ℝ) * β * Real.log c - 2 * (N : ℝ) * Real.log 2 := by
  have hlam : 0 < c ^ β - 2 := c_rpow_sub_two_pos_of_betaCrit_lt hN hc hX hβ
  rw [profilePhi_eq_log_one_add hN (fun i ↦ (hX i).symm ▸ hc) β,
    profileLambda_of_identical hN hc hX hβ, sampleLogSum_of_identical hX]
  simp only [hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show c ^ β - 2 + c ^ β = 2 * (c ^ β - 1) by ring,
    show 1 + (c ^ β - 2) = c ^ β - 1 by ring]
  rw [Real.log_mul (by norm_num) (by linarith : c ^ β - 1 ≠ 0)]
  ring

/-- Value of the profile likelihood at the critical threshold:
$\tilde{\varphi}(\beta_C) = N \ln \beta_C - N \ln 2$. -/
theorem profilePhi_betaCrit_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    profilePhi X (betaCrit X) = (N : ℝ) * Real.log (betaCrit X) - (N : ℝ) * Real.log 2 := by
  rw [profilePhi_of_le_betaCrit_of_identical hX le_rfl, betaCrit_of_identical hN hc hX,
    mul_assoc, div_mul_cancel₀ _ (Real.log_pos hc).ne']

/-- Continuity limit $\lim_{\beta \to \beta_C} \tilde{\varphi}(\beta) = N \ln \beta_C -
N \ln 2$ for an identical sample (Theorem `thm:identical` (3)). -/
theorem tendsto_profilePhi_betaCrit_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    Tendsto (profilePhi X) (𝓝 (betaCrit X))
      (𝓝 ((N : ℝ) * Real.log (betaCrit X) - (N : ℝ) * Real.log 2)) := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  rw [← profilePhi_betaCrit_of_identical hN hc hX]
  exact continuousAt_profilePhi hN hX1 (betaCrit_pos hN hX1)

/-- Profile $\beta$-score on $(0, \beta_C]$ for an identical sample:
$N(\beta^{-1} - \ln c)$. -/
theorem profileScoreBeta_of_le_betaCrit_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : β ≤ betaCrit X) :
    profileScoreBeta X β = (N : ℝ) * (β⁻¹ - Real.log c) := by
  rw [profileScoreBeta_of_le_betaCrit (fun i ↦ (hX i).symm ▸ zero_lt_one.trans hc) hβ,
    betaZero_of_identical hN hc hX, inv_inv]

/-- Profile $\beta$-score on $(\beta_C, \infty)$ for an identical sample:
$N\left(\beta^{-1} - \frac{\ln c}{c^\beta - 1}\right)$ (Theorem `thm:identical` (3)). -/
theorem profileScoreBeta_of_betaCrit_lt_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    profileScoreBeta X β = (N : ℝ) * (β⁻¹ - Real.log c / (c ^ β - 1)) := by
  have hlam : 0 < c ^ β - 2 := c_rpow_sub_two_pos_of_betaCrit_lt hN hc hX hβ
  rw [profileScoreBeta_apply, profileLambda_of_identical hN hc hX hβ]
  simp only [hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(by linarith : c ^ β - 1 ≠ 0)]
  ring

/-- Normalized form of the profile $\beta$-score on $(\beta_C, \infty)$ for an identical sample:
$N\left(\beta^{-1} - \beta_C^{-1} \frac{\ln 2}{c^\beta - 1}\right)$. -/
theorem profileScoreBeta_of_betaCrit_lt_of_identical' {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : 1 < c) {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    profileScoreBeta X β =
      (N : ℝ) * (β⁻¹ - (betaCrit X)⁻¹ * (Real.log 2 / (c ^ β - 1))) := by
  rw [profileScoreBeta_of_betaCrit_lt_of_identical hN hc hX hβ,
    betaCrit_of_identical hN hc hX, inv_div, div_mul_div_cancel₀ (Real.log_pos (by norm_num)).ne']

/-- Key inequality $\beta \ln 2 < \beta_C (c^\beta - 1)$ for $\beta > \beta_C$
(Theorem `thm:identical` (3)). -/
theorem betaCrit_mul_rpow_sub_one_gt_of_betaCrit_lt {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : betaCrit X < β) :
    β * Real.log 2 < betaCrit X * (c ^ β - 1) := by
  let d : ℝ → ℝ := fun b ↦ betaCrit X * (c ^ b - 1) - b * Real.log 2
  have hd_deriv : ∀ b : ℝ, HasDerivAt d ((c ^ b - 1) * Real.log 2) b := fun b ↦ by
    have hrpow : HasDerivAt (fun t : ℝ ↦ c ^ t) (c ^ b * Real.log c) b := by
      convert (hasDerivAt_id' b).const_rpow (zero_lt_one.trans hc) using 1; ring
    have hmul : betaCrit X * (c ^ b * Real.log c) = c ^ b * Real.log 2 := by
      rw [betaCrit_of_identical hN hc hX, mul_left_comm, div_mul_cancel₀ _ (Real.log_pos hc).ne',
        mul_comm]
    refine (((hrpow.sub_const 1).const_mul (betaCrit X)).sub
      ((hasDerivAt_id' b).mul_const (Real.log 2))).congr_deriv ?_
    rw [hmul]; ring
  have hd_mono : StrictMonoOn d (Ici (betaCrit X)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (betaCrit X))
      (fun b _ ↦ (hd_deriv b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
    rw [interior_Ici] at hb
    rw [(hd_deriv b).deriv]
    exact mul_pos (sub_pos.mpr (Real.one_lt_rpow hc
      ((betaCrit_pos hN (fun i ↦ (hX i).symm ▸ hc)).trans hb))) (Real.log_pos (by norm_num))
  have hd_crit : 0 < d (betaCrit X) := by
    dsimp [d]
    rw [rpow_betaCrit_of_identical hN hc hX]
    nlinarith [betaCrit_pos hN (fun i ↦ (hX i).symm ▸ hc), log_two_lt_one]
  exact sub_pos.mp (hd_crit.trans (hd_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hβ.le) hβ))

/-- Strict positivity of `profileScoreBeta X β` for all $\beta > 0$ when $X_i = c > 1$. -/
theorem profileScoreBeta_pos_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) {β : ℝ} (hβ : 0 < β) :
    0 < profileScoreBeta X β := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  rcases le_or_gt β (betaCrit X) with hle | hgt
  · rw [profileScoreBeta_of_le_betaCrit (fun i ↦ zero_lt_one.trans (hX1 i)) hle]
    exact mul_pos hNpos (sub_pos.mpr
      (inv_strictAnti₀ hβ (hle.trans_lt (betaCrit_lt_betaZero_of_identical hN hc hX))))
  · rw [profileScoreBeta_of_betaCrit_lt_of_identical' hN hc hX hgt]
    have hbc : 0 < betaCrit X := betaCrit_pos hN hX1
    have hsub1 : 0 < c ^ β - 1 := by linarith [c_rpow_sub_two_pos_of_betaCrit_lt hN hc hX hgt]
    have hineq := betaCrit_mul_rpow_sub_one_gt_of_betaCrit_lt hN hc hX hgt
    have heq : (betaCrit X)⁻¹ * (Real.log 2 / (c ^ β - 1)) =
        Real.log 2 / (betaCrit X * (c ^ β - 1)) := by field_simp [hbc.ne', hsub1.ne']
    exact mul_pos hNpos (sub_pos.mpr (by
      rw [heq, ← one_div, div_lt_div_iff₀ (mul_pos hbc hsub1) hβ, one_mul]; linarith))

/-- Strict monotonicity of the profile likelihood $\tilde{\varphi}$ on $(0, \infty)$ for an
identical sample $X_i = c > 1$ (Theorem `thm:identical` (3)). -/
theorem strictMonoOn_profilePhi_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    StrictMonoOn (profilePhi X) (Ioi 0) := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  have hcont : ContinuousOn (profilePhi X) (Ioi 0) := continuousOn_profilePhi hN hX1
  have hbc : 0 < betaCrit X := betaCrit_pos hN hX1
  have hleft : StrictMonoOn (profilePhi X) (Ioc 0 (betaCrit X)) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 (betaCrit X)) (hcont.mono Ioc_subset_Ioi_self)
      fun β hβ ↦ by
        rw [interior_Ioc] at hβ
        rw [(hasDerivAt_profilePhi_of_ne_betaCrit hN hX1 hβ.1 hβ.2.ne).deriv]
        exact profileScoreBeta_pos_of_identical hN hc hX hβ.1
  have hright : StrictMonoOn (profilePhi X) (Ici (betaCrit X)) :=
    strictMonoOn_of_deriv_pos (convex_Ici (betaCrit X))
      (hcont.mono (Ici_subset_Ioi.mpr hbc)) fun β hβ ↦ by
        rw [interior_Ici] at hβ
        rw [(hasDerivAt_profilePhi_of_ne_betaCrit hN hX1 (hbc.trans hβ) hβ.ne').deriv]
        exact profileScoreBeta_pos_of_identical hN hc hX (hbc.trans hβ)
  intro a ha b hb hab
  rcases le_or_gt b (betaCrit X) with hble | hbgt
  · exact hleft ⟨ha, hble.trans' hab.le⟩ ⟨hb, hble⟩ hab
  · rcases lt_or_ge a (betaCrit X) with halt | hage
    · exact (hleft ⟨ha, halt.le⟩ ⟨hbc, le_rfl⟩ halt).trans
        (hright (mem_Ici.mpr le_rfl) (mem_Ici.mpr hbgt.le) hbgt)
    · exact hright (mem_Ici.mpr hage) (mem_Ici.mpr hbgt.le) hab

/-- Non-existence of a finite maximum of the profile likelihood $\tilde{\varphi}$ on $(0, \infty)$
for an identical sample $X_i = c > 1$ (Theorem `thm:identical` (3)). -/
theorem not_exists_isMaxOn_profilePhi_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    ¬ ∃ β₀ ∈ Ioi (0 : ℝ), IsMaxOn (profilePhi X) (Ioi 0) β₀ := by
  rintro ⟨β₀, hβ₀, hmax⟩
  have hβ₁ : β₀ + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hβ₀])
  exact (strictMonoOn_profilePhi_of_identical hN hc hX hβ₀ hβ₁ (lt_add_one β₀)).not_ge
    (hmax hβ₁)

/-- Non-existence of a global maximum of $\varphi(\lambda, \beta)$ on
$[0, \infty) \times (0, \infty)$ for an identical sample $X_i = c > 1$. -/
theorem not_exists_isMaxOn_objectivePhi_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    ¬ ∃ p ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      IsMaxOn (fun q : ℝ × ℝ ↦ objectivePhi X q.1 q.2) (Ici 0 ×ˢ Ioi 0) p := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  rintro ⟨⟨lam₀, β₀⟩, ⟨hlam₀, hβ₀⟩, hmax⟩
  have hβ₁ : β₀ + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hβ₀])
  have hmem : (profileLambda X (β₀ + 1), β₀ + 1) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    ⟨profileLambda_nonneg hN hX1 (β₀ + 1), hβ₁⟩
  have hle_max : objectivePhi X (profileLambda X (β₀ + 1)) (β₀ + 1) ≤ objectivePhi X lam₀ β₀ :=
    hmax hmem
  rw [← profilePhi_apply] at hle_max
  linarith [objectivePhi_le_profilePhi hN hX1 hlam₀ hβ₀,
    strictMonoOn_profilePhi_of_identical hN hc hX hβ₀ hβ₁ (lt_add_one β₀)]

/-- Non-existence of an interior solution $(\lambda, \beta) \in (0, \infty) \times (0, \infty)$
to the first-order MLE equations for an identical sample $X_i = c > 1$. -/
theorem not_exists_mle_solution_of_identical {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 1 < c)
    {X : Fin N → ℝ} (hX : ∀ i, X i = c) :
    ¬ ∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧
      mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0 := by
  have hX1 : ∀ i, 1 < X i := fun i ↦ (hX i).symm ▸ hc
  rintro ⟨lam, β, hlam, hβ, hscoreL, hscoreB⟩
  have hrat : lambdaRHSRational X β lam = lambdaLHSRational lam := by
    rw [← sub_eq_zero,
      ← mleScoreLambda_eq_lambdaRHSRational_sub (fun i ↦ zero_lt_one.trans (hX1 i)) hlam β]
    exact hscoreL
  have hlam_eq : lam = profileLambda X β := profileLambda_unique hN hX1 hβ hlam hrat
  have hcrit : betaCrit X < β := by_contra fun hle ↦ by
    rw [profileLambda_of_le_betaCrit X (not_lt.mp hle)] at hlam_eq
    exact hlam.ne' hlam_eq
  have hscore_eq : profileScoreBeta X β = 0 := by
    rw [profileScoreBeta_eq_mul_mleScoreBeta hN hX1 hcrit, ← hlam_eq, hscoreB, mul_zero]
  exact (profileScoreBeta_pos_of_identical hN hc hX hβ).ne' hscore_eq

/-! ### Pairwise-Equality Corollaries and Top-Level Summary -/

/-- Strict monotonicity of $\tilde{\varphi}$ on $(0, \infty)$ when all observations are equal
and greater than $1$. -/
theorem strictMonoOn_profilePhi_of_all_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (heq : ∀ i j, X i = X j) :
    StrictMonoOn (profilePhi X) (Ioi 0) := by
  obtain ⟨c, hXc⟩ := identical_const_of_all_eq hN heq
  exact strictMonoOn_profilePhi_of_identical hN ((hXc ⟨0, hN⟩) ▸ hX ⟨0, hN⟩) hXc

/-- Non-existence of a finite maximum of $\tilde{\varphi}$ on $(0, \infty)$ when all
observations are equal and greater than $1$. -/
theorem not_exists_isMaxOn_profilePhi_of_all_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (heq : ∀ i j, X i = X j) :
    ¬ ∃ β₀ ∈ Ioi (0 : ℝ), IsMaxOn (profilePhi X) (Ioi 0) β₀ := by
  obtain ⟨c, hXc⟩ := identical_const_of_all_eq hN heq
  exact not_exists_isMaxOn_profilePhi_of_identical hN ((hXc ⟨0, hN⟩) ▸ hX ⟨0, hN⟩) hXc

/-- Non-existence of a global maximum of $\varphi$ on $[0, \infty) \times (0, \infty)$ when all
observations are equal and greater than $1$. -/
theorem not_exists_isMaxOn_objectivePhi_of_all_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (heq : ∀ i j, X i = X j) :
    ¬ ∃ p ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      IsMaxOn (fun q : ℝ × ℝ ↦ objectivePhi X q.1 q.2) (Ici 0 ×ˢ Ioi 0) p := by
  obtain ⟨c, hXc⟩ := identical_const_of_all_eq hN heq
  exact not_exists_isMaxOn_objectivePhi_of_identical hN ((hXc ⟨0, hN⟩) ▸ hX ⟨0, hN⟩) hXc

/-- Non-existence of an interior solution to the first-order MLE equations when all
observations are equal and greater than $1$. -/
theorem not_exists_mle_solution_of_all_eq {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hX : ∀ i, 1 < X i) (heq : ∀ i j, X i = X j) :
    ¬ ∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧
      mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0 := by
  obtain ⟨c, hXc⟩ := identical_const_of_all_eq hN heq
  exact not_exists_mle_solution_of_identical hN ((hXc ⟨0, hN⟩) ▸ hX ⟨0, hN⟩) hXc

/-- **Theorem `thm:identical`** (summary): for a sample $X_1 = \dots = X_N > 1$, the
thresholds, profile locus, profile likelihood monotonicity, and non-existence of finite maxima
and interior MLE solutions all hold simultaneously. -/
theorem identicalSample_summary {N : ℕ} (hN : 0 < N) {X : Fin N → ℝ}
    (hXpos : ∀ i, 1 < X i) (heq : ∀ i j, X i = X j) :
    betaZero X = (Real.log (X ⟨0, hN⟩))⁻¹ ∧
      betaCrit X = Real.log 2 / Real.log (X ⟨0, hN⟩) ∧
      (∀ β, betaCrit X < β →
        profileLambda X β = (X ⟨0, hN⟩) ^ β - 2 ∧
          mleScoreLambda X 1 ((X ⟨0, hN⟩) ^ β - 2) β = 0) ∧
      ContinuousOn (profilePhi X) (Ioi 0) ∧
      StrictMonoOn (profilePhi X) (Ioi 0) ∧
      (¬ ∃ β₀ ∈ Ioi (0 : ℝ), IsMaxOn (profilePhi X) (Ioi 0) β₀) ∧
      (¬ ∃ lam β : ℝ, 0 < lam ∧ 0 < β ∧
        mleScoreLambda X 1 lam β = 0 ∧ mleScoreBeta X 1 lam β = 0) := by
  have hXc : ∀ i, X i = X ⟨0, hN⟩ := fun i ↦ heq i ⟨0, hN⟩
  have hc : 1 < X ⟨0, hN⟩ := hXpos ⟨0, hN⟩
  exact ⟨betaZero_of_identical hN hc hXc, betaCrit_of_identical hN hc hXc,
    fun β hβ ↦ ⟨profileLambda_of_identical hN hc hXc hβ,
      mleScoreLambda_eq_zero_of_identical hN hc hXc hβ⟩,
    continuousOn_profilePhi hN hXpos,
    strictMonoOn_profilePhi_of_identical hN hc hXc,
    not_exists_isMaxOn_profilePhi_of_identical hN hc hXc,
    not_exists_mle_solution_of_identical hN hc hXc⟩

end

end Papers.arxiv_2210_15155
