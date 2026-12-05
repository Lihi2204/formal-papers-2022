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

public import Papers.arxiv_2203_02950.ArchSplitting
public import Papers.arxiv_2203_02950.RootSymmetryEngine

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Angular-Momentum Asymptotics (Lemma 7), Angle-Lipschitz Continuity, and Four-Root Counting

Formalizes the angular-momentum return maps `angMomFnRTBP` and `angMomFnHill` evaluated at the
minimum-time return `tStar`, their deck `π`-periodicity, order-`6` asymptotic expansion (Lemma 7,
`\eqref{eqppal}`), uniform `θ₀`-Lipschitz continuity, continuity, and unconditional `Nat.card = 4`
zero-counting theorems on `[0, π)` via `perturbedSinFourRootIco` under standard Lean axioms.

## Main declarations

- `xiMainMax`, `angMomRemConst`, `angMomLipConst`.
- `modAngMomFnRTBP`, `angMomFnRTBP`, `modAngMomFnHill`, `angMomFnHill`,
  `modAngMomFnRTBP_add_pi`, `angMomFnRTBP_add_pi`, `modAngMomFnHill_add_pi`,
  `angMomFnHill_add_pi`.
- `scaledSqDist_fullEjectionRTBP_tStar_le`, `scaledSqDist_fullEjectionHill_tStar_le`,
  `abs_modAngMomFnRTBP_sub_angMomFnRTBP_le`, `abs_modAngMomFnHill_sub_angMomFnHill_le`.
- `abs_modAngMomFnRTBP_sub_asymp_le`, `abs_angMomFnRTBP_sub_asymp_le`,
  `abs_modAngMomFnHill_sub_asymp_le`, `abs_angMomFnHill_sub_asymp_le` (Lemma 7).
- `abs_angMomFnRTBP_sub_angle_le`, `abs_angMomFnHill_sub_angle_le`,
  `continuous_angMomFnRTBP`, `continuous_angMomFnHill`.
- `natCard_angMomFnRTBP_roots_Ico_zero_pi_eq_four`, `angMomFnRTBP_roots_Ico_zero_pi_spec`,
  `natCard_angMomFnHill_roots_Ico_zero_pi_eq_four`, `angMomFnHill_roots_Ico_zero_pi_spec`,
  `one_half_le_abs_cos_four_of_angMomFnRTBP_eq_zero`,
  `one_half_le_abs_cos_four_of_angMomFnHill_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7, Lemma 7 (`main.tex:1636–1687`) and four-root counting (`main.tex:1689–1695`):
  `abs_angMomFnRTBP_sub_asymp_le`, `natCard_angMomFnRTBP_roots_Ico_zero_pi_eq_four`,
  `angMomFnRTBP_roots_Ico_zero_pi_spec`.
- Section 8 (`main.tex:1715–1741`): Hill limit (`μ = 1`) counterparts.

## Formalization Notes

None (uses only Lemma 6 and the exact `U₀^e` arch-splitting; unaffected by the velocity typo in
Lemma 5).
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Thresholds, constants, and return-time angular momentum maps -/

/-- Small-parameter threshold `10⁻⁶` (`L̂ = 10¹²`) for Lemma 7 and the main theorems. -/
def xiMainMax : ℝ := 1 / 1000000
theorem xiMainMax_def : xiMainMax = 1 / 1000000 := by rfl
theorem xiMainMax_pos : 0 < xiMainMax := by norm_num [xiMainMax_def]
theorem xiMainMax_le_xiTimeMax : xiMainMax ≤ xiTimeMax := by
  rw [xiMainMax_def, xiTimeMax_def]; norm_num
theorem xiMainMax_le_pertXiMax : xiMainMax ≤ pertXiMax :=
  xiMainMax_le_xiTimeMax.trans xiTimeMax_le_pertXiMax

/-- Order-`8` remainder constant `10⁷` for Lemma 7 (`|M - (-15απ/4 sin(4θ₀) ξ^6)| ≤ C α |ξ|^8`). -/
def angMomRemConst : ℝ := 10000000
theorem angMomRemConst_def : angMomRemConst = 10000000 := by rfl
theorem angMomRemConst_pos : 0 < angMomRemConst := by norm_num [angMomRemConst_def]

/-- Order-`8` co-rotating remainder Lipschitz constant `5 × 10⁸` for `angMomFn`. -/
def angMomLipConst : ℝ := 500000000
theorem angMomLipConst_def : angMomLipConst = 500000000 := by rfl
theorem angMomLipConst_pos : 0 < angMomLipConst := by norm_num [angMomLipConst_def]

/-- Modified angular momentum evaluated at the minimum-time return `tStarRTBP` (RTBP). -/
def modAngMomFnRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀))

theorem modAngMomFnRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMomFnRTBP μ n ξ θ₀ =
      modAngMom ξ (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) := by rfl

/-- Angular momentum evaluated at the minimum-time return `tStarRTBP` (RTBP). -/
def angMomFnRTBP (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  angMom (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀))

theorem angMomFnRTBP_def (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    angMomFnRTBP μ n ξ θ₀ =
      angMom (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) := by rfl

/-- Modified angular momentum evaluated at the minimum-time return `tStarHill` (Hill). -/
def modAngMomFnHill (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  modAngMom ξ (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀))

theorem modAngMomFnHill_def (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMomFnHill n ξ θ₀ =
      modAngMom ξ (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) := by rfl

/-- Angular momentum evaluated at the minimum-time return `tStarHill` (Hill). -/
def angMomFnHill (n : ℕ) (ξ θ₀ : ℝ) : ℝ :=
  angMom (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀))

theorem angMomFnHill_def (n : ℕ) (ξ θ₀ : ℝ) :
    angMomFnHill n ξ θ₀ =
      angMom (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) := by rfl

/-! ### 2. Unconditional `[0, 2π]` containment and deck `π`-periodicity -/

private lemma implicitRootIcc_pi_mem_Icc_two_pi (g : ℝ → ℝ) (n : ℕ) :
    implicitRootIcc g Real.pi (Real.pi / (12 * (n : ℝ))) ∈ Icc 0 (2 * Real.pi) := by
  have hmem : ∀ t ∈ Icc (Real.pi - Real.pi / (12 * (n : ℝ)))
      (Real.pi + Real.pi / (12 * (n : ℝ))), t ∈ Icc 0 (2 * Real.pi) := fun t ht ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, div_zero, sub_zero, add_zero, mem_Icc] at ht
      have hpi : t = Real.pi := by linarith
      subst hpi; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  rw [implicitRootIcc_def]
  split_ifs with h
  · exact hmem h.choose h.choose_spec.1
  · exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

/-- Unconditional `[0, 2π]` containment for `tStarRTBP`. -/
theorem tStarRTBP_mem_Icc_two_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    tStarRTBP μ n ξ θ₀ ∈ Icc 0 (2 * Real.pi) := by
  rw [tStarRTBP_def]
  exact implicitRootIcc_pi_mem_Icc_two_pi _ n

/-- Unconditional `[0, 2π]` containment for `tStarHill`. -/
theorem tStarHill_mem_Icc_two_pi (n : ℕ) (ξ θ₀ : ℝ) :
    tStarHill n ξ θ₀ ∈ Icc 0 (2 * Real.pi) := by
  rw [tStarHill_def]
  exact implicitRootIcc_pi_mem_Icc_two_pi _ n

/-- Deck `π`-periodicity of `modAngMomFnRTBP` in `θ₀`. -/
theorem modAngMomFnRTBP_add_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMomFnRTBP μ n ξ (θ₀ + Real.pi) = modAngMomFnRTBP μ n ξ θ₀ := by
  rw [modAngMomFnRTBP_def, modAngMomFnRTBP_def, tStarRTBP_add_pi,
    fullEjectionRTBP_add_pi μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) (tStarRTBP_mem_Icc_two_pi μ n ξ θ₀),
    modAngMom_neg]

/-- Deck `π`-periodicity of `angMomFnRTBP` in `θ₀`. -/
theorem angMomFnRTBP_add_pi (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    angMomFnRTBP μ n ξ (θ₀ + Real.pi) = angMomFnRTBP μ n ξ θ₀ := by
  rw [angMomFnRTBP_def, angMomFnRTBP_def, tStarRTBP_add_pi,
    fullEjectionRTBP_add_pi μ n ξ θ₀ (tStarRTBP μ n ξ θ₀) (tStarRTBP_mem_Icc_two_pi μ n ξ θ₀),
    angMom_neg]

/-- Deck `π`-periodicity of `modAngMomFnHill` in `θ₀`. -/
theorem modAngMomFnHill_add_pi (n : ℕ) (ξ θ₀ : ℝ) :
    modAngMomFnHill n ξ (θ₀ + Real.pi) = modAngMomFnHill n ξ θ₀ := by
  rw [modAngMomFnHill_def, modAngMomFnHill_def, tStarHill_add_pi,
    fullEjectionHill_add_pi n ξ θ₀ (tStarHill n ξ θ₀) (tStarHill_mem_Icc_two_pi n ξ θ₀),
    modAngMom_neg]

/-- Deck `π`-periodicity of `angMomFnHill` in `θ₀`. -/
theorem angMomFnHill_add_pi (n : ℕ) (ξ θ₀ : ℝ) :
    angMomFnHill n ξ (θ₀ + Real.pi) = angMomFnHill n ξ θ₀ := by
  rw [angMomFnHill_def, angMomFnHill_def, tStarHill_add_pi,
    fullEjectionHill_add_pi n ξ θ₀ (tStarHill n ξ θ₀) (tStarHill_mem_Icc_two_pi n ξ θ₀),
    angMom_neg]

/-! ### 3. Radial bound at `tStar` and `modAngMom` vs `angMom` comparison -/

private lemma scaledSqDist_tStar_core {n : ℕ} {α ξ t R : ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    (ht : |t - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2)
    (hR : |R - Real.sin ((n : ℝ) * t) ^ 2| ≤ radApproxConst0 * α * |ξ| ^ 6 / (n : ℝ)) :
    R ≤ 20000000000 * α * |ξ| ^ 6 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsin_eq : Real.sin ((n : ℝ) * t) ^ 2 = Real.sin ((n : ℝ) * (t - Real.pi)) ^ 2 := by
    have hs : Real.sin ((n : ℝ) * t) =
        (-1 : ℝ) ^ n * Real.sin ((n : ℝ) * (t - Real.pi)) := by
      rw [show (n : ℝ) * t = (n : ℝ) * (t - Real.pi) + (n : ℝ) * Real.pi by ring,
        Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
    rw [hs, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsin_abs : |Real.sin ((n : ℝ) * (t - Real.pi))| ≤
      8000000 * α * |ξ| ^ 6 / (n : ℝ) := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left ht hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have hsin_sq : Real.sin ((n : ℝ) * t) ^ 2 ≤
      64000000000000 * α ^ 2 * |ξ| ^ 12 / (n : ℝ) ^ 2 := by
    rw [hsin_eq, ← sq_abs (Real.sin ((n : ℝ) * (t - Real.pi)))]
    exact (pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2).trans_eq (by ring)
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
  have h64 : 64000000000000 * |ξ| ^ 6 ≤ 1 := by linarith
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsin_rad : Real.sin ((n : ℝ) * t) ^ 2 ≤ radApproxConst0 * α * |ξ| ^ 6 / (n : ℝ) := by
    have hnum : 64000000000000 * α ^ 2 * |ξ| ^ 12 ≤ 1 * α * |ξ| ^ 6 := by
      calc 64000000000000 * α ^ 2 * |ξ| ^ 12 = (64000000000000 * |ξ| ^ 6) * α ^ 2 * |ξ| ^ 6 := by
            ring
        _ ≤ 1 * α * |ξ| ^ 6 := by gcongr
    have hdiv1 := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (n : ℝ) ^ 2)
    have hdiv2 : 1 * α * |ξ| ^ 6 / (n : ℝ) ^ 2 ≤ 1 * α * |ξ| ^ 6 / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hn2
    have hdiv3 : 1 * α * |ξ| ^ 6 / (n : ℝ) ≤ radApproxConst0 * α * |ξ| ^ 6 / (n : ℝ) := by
      rw [radApproxConst0_def]; gcongr; norm_num
    exact hsin_sq.trans (hdiv1.trans (hdiv2.trans hdiv3))
  have hR_le := (abs_le.mp hR).2
  rw [radApproxConst0_def] at hR_le hsin_rad
  have hadd := add_le_add hR_le hsin_rad
  rw [sub_add_cancel] at hadd
  exact hadd.trans_eq (by ring)

private lemma modAngMom_sub_angMom_core {n : ℕ} {α ξ R : ℝ}
    (hR0 : 0 ≤ R) (hR : R ≤ 20000000000 * α * |ξ| ^ 6 / (n : ℝ)) :
    2 * |ξ| ^ 3 * R ^ 2 ≤ 800000000000000000000 * α ^ 2 * |ξ| ^ 15 / (n : ℝ) ^ 2 := by
  have hsq : R ^ 2 ≤ (20000000000 * α * |ξ| ^ 6 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)

/-- Upper bound `scaledSqDist (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) ≤ 2e10 μ |ξ|^6 / n`.
-/
theorem scaledSqDist_fullEjectionRTBP_tStar_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    scaledSqDist (fullEjectionRTBP μ n ξ θ₀ (tStarRTBP μ n ξ θ₀)) ≤
      20000000000 * μ * |ξ| ^ 6 / (n : ℝ) :=
  scaledSqDist_tStar_core hn hμ.1.le hμ.2.le hξ (tStarRTBP_spec hμ hn hξ θ₀).2.2.2.1
    (abs_scaledSqDist_fullEjectionRTBP_sub_le hμ hn (hξ.trans xiTimeMax_le_pertXiMax) θ₀
      (tStarRTBP_mem_Icc_two_pi μ n ξ θ₀))

/-- Upper bound `scaledSqDist (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) ≤ 2e10 |ξ|^6 / n`. -/
theorem scaledSqDist_fullEjectionHill_tStar_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    scaledSqDist (fullEjectionHill n ξ θ₀ (tStarHill n ξ θ₀)) ≤
      20000000000 * |ξ| ^ 6 / (n : ℝ) := by
  have hR := abs_scaledSqDist_fullEjectionHill_sub_le hn
    (hξ.trans xiTimeMax_le_pertXiMax) θ₀ (tStarHill_mem_Icc_two_pi n ξ θ₀)
  simpa only [mul_one] using scaledSqDist_tStar_core hn (α := 1) zero_le_one le_rfl hξ
    (by simpa only [mul_one] using (tStarHill_spec hn hξ θ₀).2.2.2.1)
    (by simpa only [mul_one] using hR)

/-- Order-`15` difference between `modAngMomFnRTBP` and `angMomFnRTBP`. -/
theorem abs_modAngMomFnRTBP_sub_angMomFnRTBP_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    |modAngMomFnRTBP μ n ξ θ₀ - angMomFnRTBP μ n ξ θ₀| ≤
      800000000000000000000 * μ ^ 2 * |ξ| ^ 15 / (n : ℝ) ^ 2 := by
  rw [modAngMomFnRTBP_def, angMomFnRTBP_def, abs_modAngMom_sub_angMom_eq]
  exact modAngMom_sub_angMom_core (by rw [scaledSqDist_def]; positivity)
    (scaledSqDist_fullEjectionRTBP_tStar_le hμ hn hξ θ₀)

/-- Order-`15` difference between `modAngMomFnHill` and `angMomFnHill`. -/
theorem abs_modAngMomFnHill_sub_angMomFnHill_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiTimeMax) (θ₀ : ℝ) :
    |modAngMomFnHill n ξ θ₀ - angMomFnHill n ξ θ₀| ≤
      800000000000000000000 * |ξ| ^ 15 / (n : ℝ) ^ 2 := by
  rw [modAngMomFnHill_def, angMomFnHill_def, abs_modAngMom_sub_angMom_eq]
  simpa only [one_pow, mul_one] using modAngMom_sub_angMom_core (α := 1)
    (by rw [scaledSqDist_def]; positivity)
    (by simpa only [mul_one] using scaledSqDist_fullEjectionHill_tStar_le hn hξ θ₀)

/-! ### 4. Torque-integrability and single-arch sum helpers -/

private lemma continuousOn_disk_lip' {B : ℝ} {W : ℝ → ℝ → ℝ} {U : ℝ → (Fin 4 → ℝ)}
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

private lemma intervalIntegrable_rtbpTorqueW_fullEjection {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1)
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a b : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hb : b ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1))
      MeasureTheory.volume a b := by
  have hξ5 : |ξ| ≤ 1 / 5 := hξ.trans pertXiMax_le_inv_five
  have hcont := continuousOn_disk_lip' (continuousOn_fullEjectionRTBP μ n ξ θ₀)
    (fun s hs ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hs).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂ hξ5)
  exact (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_hillTorqueW_fullEjection {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ a b : ℝ)
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hb : b ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun s ↦ hillTorqueW ξ
        (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1))
      MeasureTheory.volume a b :=
  ((continuousOn_disk_lip' (continuousOn_fullEjectionHill n ξ θ₀)
    (fun s hs ↦ (fullEjectionHill_norm_sq_le_two hn hξ θ₀ hs).trans (by norm_num))
    (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
    (fun hd₁ hd₂ ↦ abs_hillTorqueW_sub_hillTorqueW_le hd₁ hd₂)).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma abs_archAvg_sub_asymp_le {n : ℕ} (hn : 1 ≤ n) {ξ θ₀ : ℝ} {I : ℝ → ℝ}
    (hI : ∀ α : ℝ, |I α - (-15 * Real.pi / 4 * Real.sin (4 * α) * ξ ^ 6)| ≤ 5000000 * |ξ| ^ 8) :
    |(1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
          I (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) -
        (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      5000000 * |ξ| ^ 8 + 240 * |ξ| ^ 9 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let L : ℝ := -15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6
  have hsumL : (1 / (n : ℝ)) * (∑ _j ∈ Finset.range n, L) = L := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hterm : ∀ j ∈ Finset.range n,
      |I (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) - L| ≤ 5000000 * |ξ| ^ 8 + 240 * |ξ| ^ 9 :=
    fun j hj ↦ by
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      let δ : ℝ := (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3
      have hδ : |δ| ≤ 4 * |ξ| ^ 3 := by
        dsimp [δ]; rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
          abs_of_pos Real.pi_pos, abs_of_pos hn_pos, abs_pow]
        have hjn' : (j : ℝ) * Real.pi / (n : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_lt_four]
        exact mul_le_mul_of_nonneg_right hjn' (by positivity)
      have hsin : |-15 * Real.pi / 4 * (Real.sin (4 * (θ₀ - δ)) - Real.sin (4 * θ₀)) * ξ ^ 6| ≤
          240 * |ξ| ^ 9 := by
        have hs : |Real.sin (4 * (θ₀ - δ)) - Real.sin (4 * θ₀)| ≤ 16 * |ξ| ^ 3 := by
          refine (Real.abs_sin_sub_sin_le (4 * (θ₀ - δ)) (4 * θ₀)).trans ?_
          rw [show 4 * (θ₀ - δ) - 4 * θ₀ = -(4 * δ) by ring, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hcoeff : |-15 * Real.pi / 4| ≤ 15 := by
          rw [show -15 * Real.pi / 4 = -(15 * Real.pi / 4) by ring, abs_neg, abs_div, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos Real.pi_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [Real.pi_lt_four]
        rw [abs_mul, abs_mul, abs_pow]
        have hm := mul_le_mul hcoeff hs (abs_nonneg _) (by positivity)
        have hm' := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ |ξ| ^ 6)
        exact hm'.trans_eq (by ring)
      have htri := abs_add_le (I (θ₀ - δ) - (-15 * Real.pi / 4 * Real.sin (4 * (θ₀ - δ)) * ξ ^ 6))
        (-15 * Real.pi / 4 * (Real.sin (4 * (θ₀ - δ)) - Real.sin (4 * θ₀)) * ξ ^ 6)
      refine (le_of_eq_of_le (by dsimp [L]; congr 1; ring) htri).trans ?_
      exact add_le_add (hI (θ₀ - δ)) hsin
  calc |(1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
            I (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) - L|
      = (1 / (n : ℝ)) * |∑ j ∈ Finset.range n,
          (I (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) - L)| := by
          conv_lhs => rw [← hsumL, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (one_div_pos.mpr hn_pos)]
    _ ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
          |I (θ₀ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) - L| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range n, (5000000 * |ξ| ^ 8 + 240 * |ξ| ^ 9) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = 5000000 * |ξ| ^ 8 + 240 * |ξ| ^ 9 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma abs_sin_four_shift_lip' (α₁ α₂ δ : ℝ) :
    |(Real.sin (4 * (α₁ - δ)) - Real.sin (4 * α₁)) -
        (Real.sin (4 * (α₂ - δ)) - Real.sin (4 * α₂))| ≤ 32 * |δ| * |α₁ - α₂| := by
  have hid : ∀ α : ℝ, Real.sin (4 * (α - δ)) - Real.sin (4 * α) =
      (Real.cos (4 * δ) - 1) * Real.sin (4 * α) - Real.sin (4 * δ) * Real.cos (4 * α) :=
    fun α ↦ by rw [show 4 * (α - δ) = 4 * α - 4 * δ by ring, Real.sin_sub]; ring
  rw [hid α₁, hid α₂,
    show (Real.cos (4 * δ) - 1) * Real.sin (4 * α₁) - Real.sin (4 * δ) * Real.cos (4 * α₁) -
      ((Real.cos (4 * δ) - 1) * Real.sin (4 * α₂) - Real.sin (4 * δ) * Real.cos (4 * α₂)) =
      (Real.cos (4 * δ) - 1) * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) -
        Real.sin (4 * δ) * (Real.cos (4 * α₁) - Real.cos (4 * α₂)) by ring]
  have hc0 : |Real.cos (4 * δ) - 1| ≤ 4 * |δ| := by
    simpa [Real.cos_zero, abs_mul] using Real.abs_cos_sub_cos_le (4 * δ) 0
  have hs0 : |Real.sin (4 * δ)| ≤ 4 * |δ| := by
    simpa [abs_mul] using Real.abs_sin_le_abs (x := 4 * δ)
  have hsα : |Real.sin (4 * α₁) - Real.sin (4 * α₂)| ≤ 4 * |α₁ - α₂| := by
    simpa [← mul_sub, abs_mul] using Real.abs_sin_sub_sin_le (4 * α₁) (4 * α₂)
  have hcα : |Real.cos (4 * α₁) - Real.cos (4 * α₂)| ≤ 4 * |α₁ - α₂| := by
    simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (4 * α₁) (4 * α₂)
  have ht := abs_sub ((Real.cos (4 * δ) - 1) * (Real.sin (4 * α₁) - Real.sin (4 * α₂)))
    (Real.sin (4 * δ) * (Real.cos (4 * α₁) - Real.cos (4 * α₂)))
  rw [abs_mul, abs_mul] at ht
  exact ht.trans ((add_le_add (mul_le_mul hc0 hsα (abs_nonneg _) (by positivity))
    (mul_le_mul hs0 hcα (abs_nonneg _) (by positivity))).trans_eq (by ring))

private lemma abs_archAvg_sub_angle_le {n : ℕ} (hn : 1 ≤ n) {ξ θ₁ θ₂ : ℝ} {I : ℝ → ℝ}
    (hI : ∀ α₁ α₂ : ℝ, |(I α₁ - I α₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * α₁) - Real.sin (4 * α₂)) * ξ ^ 6)| ≤
      250000000 * |ξ| ^ 8 * |α₁ - α₂|) :
    |(1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
          (I (θ₁ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            I (θ₂ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3))) -
        (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let L : ℝ := -15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6
  have hsumL : (1 / (n : ℝ)) * (∑ _j ∈ Finset.range n, L) = L := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hterm : ∀ j ∈ Finset.range n,
      |(I (θ₁ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
          I (θ₂ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) - L| ≤
        (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂| := fun j hj ↦ by
    let δ : ℝ := (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hδ : |δ| ≤ 4 * |ξ| ^ 3 := by
      dsimp [δ]; rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
        abs_of_pos Real.pi_pos, abs_of_pos hn_pos, abs_pow]
      have hjn' : (j : ℝ) * Real.pi / (n : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_lt_four]
      exact mul_le_mul_of_nonneg_right hjn' (by positivity)
    have hshift : |-15 * Real.pi / 4 * ((Real.sin (4 * (θ₁ - δ)) - Real.sin (4 * θ₁)) -
          (Real.sin (4 * (θ₂ - δ)) - Real.sin (4 * θ₂))) * ξ ^ 6| ≤
        1920 * |ξ| ^ 9 * |θ₁ - θ₂| := by
      have hs := (abs_sin_four_shift_lip' θ₁ θ₂ δ).trans
        (mul_le_mul_of_nonneg_right (by linarith : 32 * |δ| ≤ 128 * |ξ| ^ 3) (abs_nonneg _))
      have hcoeff : |-15 * Real.pi / 4| ≤ 15 := by
        rw [show -15 * Real.pi / 4 = -(15 * Real.pi / 4) by ring, abs_neg, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [Real.pi_lt_four]
      rw [abs_mul, abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hs (abs_nonneg _) (by positivity))
        (by positivity : 0 ≤ |ξ| ^ 6)).trans_eq (by ring)
    have h1 := hI (θ₁ - δ) (θ₂ - δ)
    rw [show (θ₁ - δ) - (θ₂ - δ) = θ₁ - θ₂ by ring] at h1
    have htri := abs_add_le
      ((I (θ₁ - δ) - I (θ₂ - δ)) -
        (-15 * Real.pi / 4 * (Real.sin (4 * (θ₁ - δ)) - Real.sin (4 * (θ₂ - δ))) * ξ ^ 6))
      (-15 * Real.pi / 4 * ((Real.sin (4 * (θ₁ - δ)) - Real.sin (4 * θ₁)) -
        (Real.sin (4 * (θ₂ - δ)) - Real.sin (4 * θ₂))) * ξ ^ 6)
    refine (le_of_eq_of_le (by dsimp [L]; congr 1; ring) htri).trans ?_
    exact (add_le_add h1 hshift).trans_eq (by ring)
  calc |(1 / (n : ℝ)) * (∑ j ∈ Finset.range n,
            (I (θ₁ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
              I (θ₂ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3))) - L|
      = (1 / (n : ℝ)) * |∑ j ∈ Finset.range n,
          ((I (θ₁ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            I (θ₂ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) - L)| := by
          conv_lhs => rw [← hsumL, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (one_div_pos.mpr hn_pos)]
    _ ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
          |(I (θ₁ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) -
            I (θ₂ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3)) - L| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.range n,
          (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']

/-! ### 5. Lemma 7: order-`6` asymptotic expansion of `modAngMomFn` and `angMomFn` -/

private lemma modAngMomFn_sub_asymp_core {n : ℕ} {α ξ t θ₀ M_val I_pert I_unp I_tail : ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiMainMax)
    (hM : M_val = α * (I_pert + I_unp + I_tail))
    (hpert : |I_pert| ≤ 12000000000000000 * α * |ξ| ^ 12 / (n : ℝ))
    (hunp : |I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      5000000 * |ξ| ^ 8 + 240 * |ξ| ^ 9)
    (htail : |I_tail| ≤ 2500000 * |ξ| ^ 6 * |t - Real.pi|)
    (ht : |t - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) :
    |M_val - (-15 * α * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      6000000 * α * |ξ| ^ 8 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ4 : |ξ| ^ 4 ≤ (1 / 1000000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 4
  have hp_bd : α * |I_pert| ≤ α * |ξ| ^ 8 := by
    have h1 : 12000000000000000 * |ξ| ^ 4 ≤ 1 := by linarith
    have h1' : α * (12000000000000000 * |ξ| ^ 4) * (α * |ξ| ^ 8) ≤ 1 * (α * |ξ| ^ 8) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hp1 : α * |I_pert| ≤ α * (12000000000000000 * α * |ξ| ^ 12) := by
      have hdiv : 12000000000000000 * α * |ξ| ^ 12 / (n : ℝ) ≤
          12000000000000000 * α * |ξ| ^ 12 := div_le_self (by positivity) hn1
      exact mul_le_mul_of_nonneg_left (hpert.trans hdiv) hα₀
    exact hp1.trans (h1'.trans_eq' (by ring) |>.trans_eq (one_mul _))
  have hu_bd : α * |I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      5001000 * α * |ξ| ^ 8 := by
    have h9 : 240 * |ξ| ^ 9 ≤ 1000 * |ξ| ^ 8 := by
      rw [show |ξ| ^ 9 = |ξ| * |ξ| ^ 8 by ring]; nlinarith [pow_nonneg (abs_nonneg ξ) 8]
    have h1 : |I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
        5001000 * |ξ| ^ 8 := by linarith
    exact (mul_le_mul_of_nonneg_left h1 hα₀).trans_eq (by ring)
  have ht_bd : α * |I_tail| ≤ α * |ξ| ^ 8 := by
    have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2500000 * |ξ| ^ 6)
    have h1 : 20000000000000 * |ξ| ^ 4 ≤ 1 := by linarith
    have h2 : α * (20000000000000 * |ξ| ^ 4) * (α * |ξ| ^ 8) ≤ 1 * (α * |ξ| ^ 8) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hdiv : 2500000 * |ξ| ^ 6 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) ≤
        20000000000000 * α * |ξ| ^ 12 := by
      have := div_le_self (by positivity : 0 ≤ 20000000000000 * α * |ξ| ^ 12) hn2
      linarith [show 2500000 * |ξ| ^ 6 * (8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2) =
        20000000000000 * α * |ξ| ^ 12 / (n : ℝ) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (htail.trans (hm.trans hdiv)) hα₀).trans
      (h2.trans_eq' (by ring) |>.trans_eq (one_mul _))
  rw [hM, show α * (I_pert + I_unp + I_tail) -
      (-15 * α * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6) =
      α * I_pert + α * (I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)) + α * I_tail by
      ring]
  have htri1 := abs_add_le
    (α * I_pert + α * (I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6))) (α * I_tail)
  have htri2 := abs_add_le (α * I_pert)
    (α * (I_unp - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)))
  simp only [abs_mul, abs_of_nonneg hα₀] at htri1 htri2
  have hnonneg : 0 ≤ α * |ξ| ^ 8 := by positivity
  linarith

private lemma mod_to_ang_rem_le {n : ℕ} {α ξ : ℝ} (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hξ : |ξ| ≤ xiMainMax) :
    800000000000000000000 * α ^ 2 * |ξ| ^ 15 / (n : ℝ) ^ 2 ≤ α * |ξ| ^ 8 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ7 : |ξ| ^ 7 ≤ (1 / 1000000 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 7
  have hdiv : 800000000000000000000 * α ^ 2 * |ξ| ^ 15 / (n : ℝ) ^ 2 ≤
      800000000000000000000 * α ^ 2 * |ξ| ^ 15 := div_le_self (by positivity) hn2
  have h1 : 800000000000000000000 * |ξ| ^ 7 ≤ 1 := by linarith
  have h1α : 800000000000000000000 * |ξ| ^ 7 * α ≤ 1 :=
    (mul_le_mul h1 hα₁ hα₀ zero_le_one).trans_eq (one_mul _)
  have h2 : (800000000000000000000 * |ξ| ^ 7 * α) * (α * |ξ| ^ 8) ≤ 1 * (α * |ξ| ^ 8) :=
    mul_le_mul_of_nonneg_right h1α (by positivity)
  exact hdiv.trans (h2.trans_eq' (by ring) |>.trans_eq (one_mul _))

/-- Order-`6` asymptotic expansion of `modAngMomFnRTBP` (Lemma 7, modified angular momentum). -/
theorem abs_modAngMomFnRTBP_sub_asymp_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |modAngMomFnRTBP μ n ξ θ₀ - (-15 * μ * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      6000000 * μ * |ξ| ^ 8 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξ5 := hξp.trans pertXiMax_le_inv_five
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have ht_mem := tStarRTBP_mem_Icc_two_pi μ n ξ θ₀
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hFTC := modAngMom_fullEjectionRTBP_eq_integral hμ hn hξp θ₀ ht_mem
  have hint1 := intervalIntegrable_rtbpTorqueW_fullEjection hμ hn hξp θ₀ 0 Real.pi
    (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
  have hint2 := intervalIntegrable_rtbpTorqueW_fullEjection hμ hn hξp θ₀ Real.pi
    (tStarRTBP μ n ξ θ₀) hpi_mem ht_mem
  have hint_unp : IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
      (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
      MeasureTheory.volume 0 Real.pi := by
    have hc : ContinuousOn (fun s ↦ rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)) (Icc 0 Real.pi) :=
      continuousOn_disk_lip' (continuous_unpertEjection n ξ θ₀).continuousOn
        (fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ₀ s).trans (by norm_num))
        (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
        (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂ hξ5)
    exact hc.intervalIntegrable_of_Icc Real.pi_pos.le
  let I_pert := (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
      (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)) -
    (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
      (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
  let I_unp := ∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
    (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)
  let I_tail := ∫ s in Real.pi..(tStarRTBP μ n ξ θ₀), rtbpTorqueW μ n ξ
    (fullEjectionRTBP μ n ξ θ₀ s 0) (fullEjectionRTBP μ n ξ θ₀ s 1)
  have hM : modAngMomFnRTBP μ n ξ θ₀ = μ * (I_pert + I_unp + I_tail) := by
    rw [modAngMomFnRTBP_def, hFTC]
    dsimp [I_pert, I_unp, I_tail]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  have hpert := abs_integral_rtbpTorqueW_fullEjection_sub_unpert_le hμ hn (m := n) le_rfl hξp θ₀
  rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne],
    div_self hn_ne, mul_one] at hpert
  have hunp_eq := integral_rtbpTorqueW_unpertEjection_mul_pi_div hμ hn hξ5 θ₀ n
  rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne]] at hunp_eq
  have hunp := abs_archAvg_sub_asymp_le hn (θ₀ := θ₀)
    (fun α ↦ abs_rtbpArchIntegral_sub_le hμ hn hξ5)
  rw [← hunp_eq] at hunp
  exact modAngMomFn_sub_asymp_core hn hμ.1.le hμ.2.le hξ hM hpert hunp
    (abs_integral_rtbpTorqueW_fullEjection_tail_le hμ hn hξp θ₀ Real.pi (tStarRTBP μ n ξ θ₀)
      hpi_mem ht_mem)
    (tStarRTBP_spec hμ hn hξt θ₀).2.2.2.1

/-- Lemma 7 (`main.tex:1636–1687`): order-`6` asymptotic expansion of `angMomFnRTBP`. -/
theorem abs_angMomFnRTBP_sub_asymp_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |angMomFnRTBP μ n ξ θ₀ - (-15 * μ * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      angMomRemConst * μ * |ξ| ^ 8 := by
  have hm := abs_modAngMomFnRTBP_sub_asymp_le hμ hn hξ θ₀
  have hd := (abs_modAngMomFnRTBP_sub_angMomFnRTBP_le hμ hn
    (hξ.trans xiMainMax_le_xiTimeMax) θ₀).trans (mod_to_ang_rem_le hn hμ.1.le hμ.2.le hξ)
  have htri := abs_add_le
    (modAngMomFnRTBP μ n ξ θ₀ - (-15 * μ * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6))
    (-(modAngMomFnRTBP μ n ξ θ₀ - angMomFnRTBP μ n ξ θ₀))
  rw [abs_neg] at htri
  have hnonneg : 0 ≤ μ * |ξ| ^ 8 := by positivity [hμ.1.le]
  rw [angMomRemConst_def]
  refine (le_of_eq_of_le (by congr 1; ring) htri).trans (by linarith)

/-- Order-`6` asymptotic expansion of `modAngMomFnHill` (Hill limit). -/
theorem abs_modAngMomFnHill_sub_asymp_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |modAngMomFnHill n ξ θ₀ - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      6000000 * |ξ| ^ 8 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξ5 := hξp.trans pertXiMax_le_inv_five
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have ht_mem := tStarHill_mem_Icc_two_pi n ξ θ₀
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hFTC := modAngMom_fullEjectionHill_eq_integral hn hξp θ₀ ht_mem
  have hint1 := intervalIntegrable_hillTorqueW_fullEjection hn hξp θ₀ 0 Real.pi
    (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
  have hint2 := intervalIntegrable_hillTorqueW_fullEjection hn hξp θ₀ Real.pi
    (tStarHill n ξ θ₀) hpi_mem ht_mem
  let I_pert := (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
      (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)) -
    (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
      (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1))
  let I_unp := ∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
    (unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ s 1)
  let I_tail := ∫ s in Real.pi..(tStarHill n ξ θ₀), hillTorqueW ξ
    (fullEjectionHill n ξ θ₀ s 0) (fullEjectionHill n ξ θ₀ s 1)
  have hM : modAngMomFnHill n ξ θ₀ = 1 * (I_pert + I_unp + I_tail) := by
    rw [modAngMomFnHill_def, hFTC, one_mul]
    dsimp [I_pert, I_unp, I_tail]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  have hpert := abs_integral_hillTorqueW_fullEjection_sub_unpert_le hn (m := n) le_rfl hξp θ₀
  rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne],
    div_self hn_ne, mul_one] at hpert
  have hunp_eq := integral_hillTorqueW_unpertEjection_mul_pi_div hn ξ θ₀ n
  rw [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne]] at hunp_eq
  have hunp := abs_archAvg_sub_asymp_le hn (θ₀ := θ₀)
    (fun α ↦ abs_hillArchIntegral_sub_le hn hξ5)
  rw [← hunp_eq] at hunp
  simpa only [mul_one, one_mul] using
    modAngMomFn_sub_asymp_core hn zero_le_one le_rfl hξ hM (by simpa only [mul_one] using hpert)
      hunp (abs_integral_hillTorqueW_fullEjection_tail_le hn hξp θ₀ Real.pi (tStarHill n ξ θ₀)
        hpi_mem ht_mem)
      (by simpa only [mul_one] using (tStarHill_spec hn hξt θ₀).2.2.2.1)

/-- Hill limit counterpart of Lemma 7: order-`6` asymptotic expansion of `angMomFnHill`. -/
theorem abs_angMomFnHill_sub_asymp_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₀ : ℝ) :
    |angMomFnHill n ξ θ₀ - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      angMomRemConst * |ξ| ^ 8 := by
  have hm := abs_modAngMomFnHill_sub_asymp_le hn hξ θ₀
  have hm2 := mod_to_ang_rem_le (α := 1) hn zero_le_one le_rfl hξ
  have hd := (abs_modAngMomFnHill_sub_angMomFnHill_le hn
    (hξ.trans xiMainMax_le_xiTimeMax) θ₀).trans
      (by simpa only [one_pow, one_mul, mul_one] using hm2)
  have htri := abs_add_le
    (modAngMomFnHill n ξ θ₀ - (-15 * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6))
    (-(modAngMomFnHill n ξ θ₀ - angMomFnHill n ξ θ₀))
  rw [abs_neg] at htri
  have hnonneg : 0 ≤ |ξ| ^ 8 := by positivity
  rw [angMomRemConst_def]
  refine (le_of_eq_of_le (by congr 1; ring) htri).trans (by linarith)

/-! ### 6. Co-rotating `θ₀`-Lipschitz continuity and continuity of `angMomFn` -/

private lemma abs_scaledSqDist_fullEjection_mvt_le {n : ℕ} {α ξ : ℝ}
    (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiTimeMax)
    {U : ℝ → (Fin 4 → ℝ)}
    (hcont : ContinuousOn (fun T ↦ scaledSqDist (U T)) (Icc 0 (2 * Real.pi)))
    (hderiv : ∀ T ∈ Ioo 0 (2 * Real.pi),
      HasDerivAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) T)
    (hbd : ∀ T ∈ Icc 0 (2 * Real.pi),
      |scaledSqDistDeriv (U T) - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤
        (n : ℝ) * (radApproxConst1 * α * |ξ| ^ 6))
    {a b : ℝ} (ha : a ∈ Ioo 0 (2 * Real.pi)) (hb : b ∈ Ioo 0 (2 * Real.pi)) :
    |scaledSqDist (U a) - scaledSqDist (U b)| ≤ 2 * (n : ℝ) * |a - b| := by
  have hderiv_bd : ∀ T ∈ Ioo 0 (2 * Real.pi), |scaledSqDistDeriv (U T)| ≤ 2 * (n : ℝ) :=
    fun T hT ↦ by
      have h1 := hbd T (Ioo_subset_Icc_self hT)
      have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiTimeMax_def) 6
      have hrc1 : radApproxConst1 * α * |ξ| ^ 6 ≤ 1 / 2 := by
        rw [radApproxConst1_def]
        have : 30000000000 * α ≤ 30000000000 := by nlinarith
        have := mul_le_mul this hξ6 (by positivity) (by positivity)
        linarith
      have hsin : |(n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤ (n : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg n) (Real.abs_sin_le_one _)
      have htri := abs_add_le (scaledSqDistDeriv (U T) - (n : ℝ) * Real.sin (2 * (n : ℝ) * T))
        ((n : ℝ) * Real.sin (2 * (n : ℝ) * T))
      rw [sub_add_cancel] at htri
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hmvt : ∀ {x y : ℝ}, x ∈ Ioo 0 (2 * Real.pi) → y ∈ Ioo 0 (2 * Real.pi) → x < y →
      |scaledSqDist (U y) - scaledSqDist (U x)| ≤ 2 * (n : ℝ) * (y - x) := fun {x y} hx hy hlt ↦ by
    have hsub_cc : Icc x y ⊆ Icc 0 (2 * Real.pi) := fun s hs ↦
      ⟨hx.1.le.trans hs.1, hs.2.trans hy.2.le⟩
    have hsub_oo : Ioo x y ⊆ Ioo 0 (2 * Real.pi) := fun s hs ↦
      ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ scaledSqDist (U s))
      (fun s ↦ scaledSqDistDeriv (U s)) hlt (hcont.mono hsub_cc) fun s hs ↦ hderiv s (hsub_oo hs)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hderiv_bd c (hsub_oo hc)) (sub_pos.mpr hlt).le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [abs_sub_comm (scaledSqDist (U a)), abs_sub_comm a b,
      abs_of_pos (sub_pos.mpr hlt)]
    exact hmvt ha hb hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hmvt hb ha hgt

private lemma abs_scaledSqDist_corot_angle_le {n : ℕ} (hn : 1 ≤ n) {α ξ θ₁ θ₂ t₂ : ℝ}
    {U₁ U₂ W₁ W₂ : Fin 4 → ℝ}
    (h1 : U₁ = phaseRot θ₁ (unpertEjection n ξ 0 t₂ + W₁))
    (h2 : U₂ = phaseRot θ₂ (unpertEjection n ξ 0 t₂ + W₂))
    (_hd1 : U₁ 0 ^ 2 + U₁ 1 ^ 2 ≤ 2) (_hd2 : U₂ 0 ^ 2 + U₂ 1 ^ 2 ≤ 2)
    (hW : weightedStateNorm n (W₁ - W₂) ≤ pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂|) :
    |scaledSqDist U₁ - scaledSqDist U₂| ≤
      52000000000 * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set p₁ := unpertEjection n ξ 0 t₂ + W₁
  set p₂ := unpertEjection n ξ 0 t₂ + W₂
  have hp1_sq : p₁ 0 ^ 2 + p₁ 1 ^ 2 ≤ 2 := by
    have := scaledSqDist_phaseRot θ₁ p₁
    rw [← h1, scaledSqDist_def, scaledSqDist_def] at this; linarith
  have hp2_sq : p₂ 0 ^ 2 + p₂ 1 ^ 2 ≤ 2 := by
    have := scaledSqDist_phaseRot θ₂ p₂
    rw [← h2, scaledSqDist_def, scaledSqDist_def] at this; linarith
  have hp_abs : |p₁ 0 + p₂ 0| ≤ 4 ∧ |p₁ 1 + p₂ 1| ≤ 4 := by
    have h01 : |p₁ 0| ≤ 2 := by
      nlinarith [abs_nonneg (p₁ 0), sq_abs (p₁ 0), sq_nonneg (p₁ 1), hp1_sq]
    have h02 : |p₂ 0| ≤ 2 := by
      nlinarith [abs_nonneg (p₂ 0), sq_abs (p₂ 0), sq_nonneg (p₂ 1), hp2_sq]
    have h11 : |p₁ 1| ≤ 2 := by
      nlinarith [abs_nonneg (p₁ 1), sq_abs (p₁ 1), sq_nonneg (p₁ 0), hp1_sq]
    have h12 : |p₂ 1| ≤ 2 := by
      nlinarith [abs_nonneg (p₂ 1), sq_abs (p₂ 1), sq_nonneg (p₂ 0), hp2_sq]
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  have hpos : |p₁ 0 - p₂ 0| + |p₁ 1 - p₂ 1| ≤
      pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| / (n : ℝ) := by
    have heq : p₁ - p₂ = W₁ - W₂ := by dsimp [p₁, p₂]; abel
    have hW' : weightedStateNorm n (p₁ - p₂) ≤
        pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
      rw [heq]; exact hW
    have h := (abs_pos_sum_le_weightedStateNorm hn (p₁ - p₂)).trans
      (div_le_div_of_nonneg_right hW' hn_pos.le)
    simpa only [Pi.sub_apply] using h
  rw [h1, h2, scaledSqDist_phaseRot, scaledSqDist_phaseRot, scaledSqDist_def, scaledSqDist_def,
    show (p₁ 0 ^ 2 + p₁ 1 ^ 2) - (p₂ 0 ^ 2 + p₂ 1 ^ 2) =
      (p₁ 0 + p₂ 0) * (p₁ 0 - p₂ 0) + (p₁ 1 + p₂ 1) * (p₁ 1 - p₂ 1) by ring]
  have htri := abs_add_le ((p₁ 0 + p₂ 0) * (p₁ 0 - p₂ 0)) ((p₁ 1 + p₂ 1) * (p₁ 1 - p₂ 1))
  rw [abs_mul, abs_mul] at htri
  have hm := htri.trans (add_le_add
    (mul_le_mul_of_nonneg_right hp_abs.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hp_abs.2 (abs_nonneg _)))
  rw [pertCorotAngleLip_def] at hpos
  have h4 : 4 * |p₁ 0 - p₂ 0| + 4 * |p₁ 1 - p₂ 1| ≤
      52000000000 * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hpos (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  exact hm.trans h4

private lemma angMomFn_sub_angle_core {n : ℕ} {α ξ θ₁ θ₂ t₁ t₂ R₁ R₂
    M₁ M₂ A₁ A₂ I_pert1 I_pert2 I_unp1 I_unp2 I_tail1 I_tail2 : ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ xiMainMax)
    (hA₁ : A₁ = M₁ - 2 * ξ ^ 3 * R₁ ^ 2) (hA₂ : A₂ = M₂ - 2 * ξ ^ 3 * R₂ ^ 2)
    (hM₁ : M₁ = α * (I_pert1 + I_unp1 + I_tail1))
    (hM₂ : M₂ = α * (I_pert2 + I_unp2 + I_tail2))
    (hpert : |I_pert1 - I_pert2| ≤
      4000000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂|)
    (hunp : |(I_unp1 - I_unp2) -
        (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂|)
    (htail : |I_tail1 - I_tail2| ≤
      2500000 * |ξ| ^ 6 * |t₁ - t₂| + 10000000 * |ξ| ^ 6 * |t₂ - Real.pi| * |θ₁ - θ₂|)
    (ht12 : |t₁ - t₂| ≤ timeLipConst * α * |ξ| ^ 6 / (n : ℝ) ^ 2 * |θ₁ - θ₂|)
    (ht2 : |t₂ - Real.pi| ≤ 8000000 * α * |ξ| ^ 6 / (n : ℝ) ^ 2)
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁_bd : R₁ ≤ 20000000000 * α * |ξ| ^ 6 / (n : ℝ))
    (hR₂_bd : R₂ ≤ 20000000000 * α * |ξ| ^ 6 / (n : ℝ))
    (hR_lip : |R₁ - R₂| ≤ 452000000000 * α * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂|) :
    |(A₁ - A₂) -
        (-15 * α * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      angMomLipConst * α * |ξ| ^ 8 * |θ₁ - θ₂| := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hξ1 : |ξ| ≤ 1 / 1000000 := hξ.trans_eq xiMainMax_def
  have hξ4 : |ξ| ^ 4 ≤ (1 / 1000000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 4
  have hξ7 : |ξ| ^ 7 ≤ (1 / 1000000 : ℝ) ^ 7 := pow_le_pow_left₀ (abs_nonneg ξ) hξ1 7
  have hp_bd : α * |I_pert1 - I_pert2| ≤ α * |ξ| ^ 8 * |θ₁ - θ₂| := by
    have hdiv : 4000000000000000000 * α * |ξ| ^ 12 / (n : ℝ) * |θ₁ - θ₂| ≤
        4000000000000000000 * α * |ξ| ^ 12 * |θ₁ - θ₂| :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hn1) (abs_nonneg _)
    have h1 : 4000000000000000000 * |ξ| ^ 4 ≤ 1 := by linarith
    have h1α : 4000000000000000000 * |ξ| ^ 4 * α ≤ 1 :=
      (mul_le_mul h1 hα₁ hα₀ zero_le_one).trans_eq (one_mul _)
    have h2 : (4000000000000000000 * |ξ| ^ 4 * α) * (α * |ξ| ^ 8 * |θ₁ - θ₂|) ≤
        1 * (α * |ξ| ^ 8 * |θ₁ - θ₂|) :=
      mul_le_mul_of_nonneg_right h1α (by positivity)
    exact (mul_le_mul_of_nonneg_left (hpert.trans hdiv) hα₀).trans
      (h2.trans_eq' (by ring) |>.trans_eq (one_mul _))
  have hu_bd : α * |(I_unp1 - I_unp2) -
      (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      250001000 * α * |ξ| ^ 8 * |θ₁ - θ₂| := by
    have h9 : 1920 * |ξ| ^ 9 ≤ 1000 * |ξ| ^ 8 := by
      have hmul := mul_le_mul_of_nonneg_right hξ1 (pow_nonneg (abs_nonneg ξ) 8)
      calc 1920 * |ξ| ^ 9 = 1920 * (|ξ| * |ξ| ^ 8) := by ring
        _ ≤ 1920 * ((1 / 1000000 : ℝ) * |ξ| ^ 8) := by gcongr
        _ ≤ 1000 * |ξ| ^ 8 := by linarith [pow_nonneg (abs_nonneg ξ) 8]
    have h1 : (250000000 * |ξ| ^ 8 + 1920 * |ξ| ^ 9) * |θ₁ - θ₂| ≤
        250001000 * |ξ| ^ 8 * |θ₁ - θ₂| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hunp.trans h1) hα₀).trans_eq (by ring)
  have ht_bd : α * |I_tail1 - I_tail2| ≤ α * |ξ| ^ 8 * |θ₁ - θ₂| := by
    have h1 : 2500000 * |ξ| ^ 6 * |t₁ - t₂| +
          10000000 * |ξ| ^ 6 * |t₂ - Real.pi| * |θ₁ - θ₂| ≤
        500080000000000000 * α * |ξ| ^ 12 * |θ₁ - θ₂| := by
      have hm1 : 2500000 * |ξ| ^ 6 * |t₁ - t₂| ≤
          500000000000000000 * α * |ξ| ^ 12 / (n : ℝ) ^ 2 * |θ₁ - θ₂| :=
        (mul_le_mul_of_nonneg_left ht12 (by positivity)).trans_eq (by rw [timeLipConst_def]; ring)
      have hm2 : 10000000 * |ξ| ^ 6 * |t₂ - Real.pi| * |θ₁ - θ₂| ≤
          80000000000000 * α * |ξ| ^ 12 / (n : ℝ) ^ 2 * |θ₁ - θ₂| :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by positivity))
          (abs_nonneg _)).trans_eq (by ring)
      have hadd : 2500000 * |ξ| ^ 6 * |t₁ - t₂| +
            10000000 * |ξ| ^ 6 * |t₂ - Real.pi| * |θ₁ - θ₂| ≤
          500080000000000000 * α * |ξ| ^ 12 / (n : ℝ) ^ 2 * |θ₁ - θ₂| :=
        (add_le_add hm1 hm2).trans_eq (by ring)
      exact hadd.trans (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hn2) (abs_nonneg _))
    have h2 : 500080000000000000 * |ξ| ^ 4 ≤ 1 := by linarith
    have h2α : 500080000000000000 * |ξ| ^ 4 * α ≤ 1 :=
      (mul_le_mul h2 hα₁ hα₀ zero_le_one).trans_eq (one_mul _)
    have h3 : (500080000000000000 * |ξ| ^ 4 * α) * (α * |ξ| ^ 8 * |θ₁ - θ₂|) ≤
        1 * (α * |ξ| ^ 8 * |θ₁ - θ₂|) :=
      mul_le_mul_of_nonneg_right h2α (by positivity)
    exact (mul_le_mul_of_nonneg_left (htail.trans h1) hα₀).trans
      (h3.trans_eq' (by ring) |>.trans_eq (one_mul _))
  have hr_bd : |2 * ξ ^ 3 * (R₁ ^ 2 - R₂ ^ 2)| ≤ α * |ξ| ^ 8 * |θ₁ - θ₂| := by
    have hsum : |R₁ + R₂| ≤ 40000000000 * α * |ξ| ^ 6 / (n : ℝ) := by
      rw [abs_of_nonneg (add_nonneg hR₁0 hR₂0)]
      exact (add_le_add hR₁_bd hR₂_bd).trans_eq (by ring)
    rw [show 2 * ξ ^ 3 * (R₁ ^ 2 - R₂ ^ 2) = 2 * ξ ^ 3 * ((R₁ + R₂) * (R₁ - R₂)) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hsum hR_lip (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ 2 * |ξ| ^ 3)
    have hdiv : 36160000000000000000000 * α ^ 2 * |ξ| ^ 15 / (n : ℝ) ^ 2 * |θ₁ - θ₂| ≤
        36160000000000000000000 * α ^ 2 * |ξ| ^ 15 * |θ₁ - θ₂| :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hn2) (abs_nonneg _)
    have h1 : 36160000000000000000000 * |ξ| ^ 7 ≤ 1 := by
      calc 36160000000000000000000 * |ξ| ^ 7 ≤ 36160000000000000000000 * (1 / 1000000 : ℝ) ^ 7 :=
            by gcongr
        _ ≤ 1 := by norm_num
    have h1α : 36160000000000000000000 * |ξ| ^ 7 * α ≤ 1 :=
      (mul_le_mul h1 hα₁ hα₀ zero_le_one).trans_eq (one_mul _)
    have h2 : (36160000000000000000000 * |ξ| ^ 7 * α) * (α * |ξ| ^ 8 * |θ₁ - θ₂|) ≤
        1 * (α * |ξ| ^ 8 * |θ₁ - θ₂|) :=
      mul_le_mul_of_nonneg_right h1α (by positivity)
    exact hprod.trans ((le_of_eq (by ring)).trans (hdiv.trans
      (h2.trans_eq' (by ring) |>.trans_eq (one_mul _))))
  rw [hA₁, hA₂, hM₁, hM₂, show (α * (I_pert1 + I_unp1 + I_tail1) - 2 * ξ ^ 3 * R₁ ^ 2) -
      (α * (I_pert2 + I_unp2 + I_tail2) - 2 * ξ ^ 3 * R₂ ^ 2) -
      (-15 * α * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6) =
      (α * (I_pert1 - I_pert2) +
        α * ((I_unp1 - I_unp2) -
          (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)) +
        α * (I_tail1 - I_tail2)) - 2 * ξ ^ 3 * (R₁ ^ 2 - R₂ ^ 2) by ring]
  have htri1 := abs_sub
    (α * (I_pert1 - I_pert2) +
      α * ((I_unp1 - I_unp2) -
        (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)) +
      α * (I_tail1 - I_tail2))
    (2 * ξ ^ 3 * (R₁ ^ 2 - R₂ ^ 2))
  have htri2 := abs_add_le
    (α * (I_pert1 - I_pert2) +
      α * ((I_unp1 - I_unp2) -
        (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)))
    (α * (I_tail1 - I_tail2))
  have htri3 := abs_add_le (α * (I_pert1 - I_pert2))
    (α * ((I_unp1 - I_unp2) -
      (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)))
  simp only [abs_mul, abs_of_nonneg hα₀] at htri2 htri3
  have hnonneg : 0 ≤ α * |ξ| ^ 8 * |θ₁ - θ₂| := by positivity
  rw [angMomLipConst_def]; linarith

/-- Co-rotating `θ₀`-Lipschitz bound on the remainder of `angMomFnRTBP`. -/
theorem abs_angMomFnRTBP_sub_angle_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₁ θ₂ : ℝ) :
    |(angMomFnRTBP μ n ξ θ₁ - angMomFnRTBP μ n ξ θ₂) -
        (-15 * μ * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      angMomLipConst * μ * |ξ| ^ 8 * |θ₁ - θ₂| := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξ5 := hξp.trans pertXiMax_le_inv_five
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  let t₁ := tStarRTBP μ n ξ θ₁; let t₂ := tStarRTBP μ n ξ θ₂
  have ht₁_mem := tStarRTBP_mem_Icc_two_pi μ n ξ θ₁
  have ht₂_mem := tStarRTBP_mem_Icc_two_pi μ n ξ θ₂
  have ht₁_oo : t₁ ∈ Ioo 0 (2 * Real.pi) := by
    have hs := (tStarRTBP_spec hμ hn hξt θ₁).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  have ht₂_oo : t₂ ∈ Ioo 0 (2 * Real.pi) := by
    have hs := (tStarRTBP_spec hμ hn hξt θ₂).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  have hFTC := fun θ ↦ modAngMom_fullEjectionRTBP_eq_integral hμ hn hξp θ
    (tStarRTBP_mem_Icc_two_pi μ n ξ θ)
  have hint : ∀ θ, (∫ s in (0 : ℝ)..(tStarRTBP μ n ξ θ), rtbpTorqueW μ n ξ
        (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1)) =
      (∫ s in (0 : ℝ)..Real.pi,
          (rtbpTorqueW μ n ξ
              (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1) -
            rtbpTorqueW μ n ξ
              (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))) +
      (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
          (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1)) +
      (∫ s in Real.pi..(tStarRTBP μ n ξ θ), rtbpTorqueW μ n ξ
          (fullEjectionRTBP μ n ξ θ s 0) (fullEjectionRTBP μ n ξ θ s 1)) := fun θ ↦ by
    have h1 := intervalIntegrable_rtbpTorqueW_fullEjection hμ hn hξp θ 0 Real.pi
      (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
    have hu : IntervalIntegrable (fun s ↦ rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))
        MeasureTheory.volume 0 Real.pi :=
      (continuousOn_disk_lip' (continuous_unpertEjection n ξ θ).continuousOn
        (fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ s).trans (by norm_num))
        (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
        (fun hd₁ hd₂ ↦ abs_rtbpTorqueW_sub_rtbpTorqueW_le hμ hn hd₁ hd₂ hξ5))
        |>.intervalIntegrable_of_Icc Real.pi_pos.le
    have h2 := intervalIntegrable_rtbpTorqueW_fullEjection hμ hn hξp θ Real.pi
      (tStarRTBP μ n ξ θ) hpi_mem (tStarRTBP_mem_Icc_two_pi μ n ξ θ)
    rw [intervalIntegral.integral_sub h1 hu,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  have hunp_eq : ∀ θ, (∫ s in (0 : ℝ)..Real.pi, rtbpTorqueW μ n ξ
        (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1)) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
        rtbpArchIntegral μ n ξ (θ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) := fun θ ↦ by
    simpa only [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne]] using
      integral_rtbpTorqueW_unpertEjection_mul_pi_div hμ hn hξ5 θ n
  have hA_eq : ∀ θ, angMomFnRTBP μ n ξ θ = modAngMomFnRTBP μ n ξ θ -
      2 * ξ ^ 3 * scaledSqDist (fullEjectionRTBP μ n ξ θ (tStarRTBP μ n ξ θ)) ^ 2 := fun θ ↦ by
    rw [angMomFnRTBP_def, modAngMomFnRTBP_def, modAngMom_eq_angMom_add]; ring
  have hunp_lip := abs_archAvg_sub_angle_le hn (θ₁ := θ₁) (θ₂ := θ₂)
    (fun _ _ ↦ abs_rtbpArchIntegral_sub_lip hμ hn hξ5)
  simp only [Finset.sum_sub_distrib, mul_sub] at hunp_lip
  rw [← hunp_eq θ₁, ← hunp_eq θ₂] at hunp_lip
  have hsol1 := isScaledRTBPSolutionOn_fullEjectionRTBP hμ hn hξp θ₁
  have hRmvt := abs_scaledSqDist_fullEjection_mvt_le hμ.2.le hξt
    hsol1.continuousOn_scaledSqDist (fun T hT ↦ hsol1.hasDerivAt_scaledSqDist_Ioo hT)
    (fun T hT ↦ abs_scaledSqDistDeriv_fullEjectionRTBP_sub_le hμ hn hξp θ₁ hT) ht₁_oo ht₂_oo
  have hcorot_cont : ∀ θ, ContinuousOn (corotPertFixedPointRTBP μ n ξ θ) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ by
      have hc := continuousOn_pi.mp (continuousOn_pertFixedPointRTBP μ n ξ θ)
      rw [funext (corotPertFixedPointRTBP_def μ n ξ θ), continuousOn_pi]; intro i; fin_cases i
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointRTBP μ n ξ θ s) 0) _
        simp only [phaseRot_apply_zero]
        exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointRTBP μ n ξ θ s) 1) _
        simp only [phaseRot_apply_one]
        exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointRTBP μ n ξ θ s) 2) _
        simp only [phaseRot_apply_two]
        exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointRTBP μ n ξ θ s) 3) _
        simp only [phaseRot_apply_three]
        exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)
  have hW_lip := (weightedStateNorm_le_weightedSupNorm n
    ((hcorot_cont θ₁).sub (hcorot_cont θ₂)) ht₂_mem).trans
    (weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le hμ hn hξp θ₁ θ₂)
  have hdec : ∀ θ, fullEjectionRTBP μ n ξ θ t₂ =
      phaseRot θ (unpertEjection n ξ 0 t₂ + corotPertFixedPointRTBP μ n ξ θ t₂) := fun θ ↦ by
    rw [fullEjectionRTBP_def, unpertEjection_eq_phaseRot n ξ θ t₂, corotPertFixedPointRTBP_def,
      phaseRot_add_vec, phaseRot_cancel_neg]
  have hR_corot := abs_scaledSqDist_corot_angle_le hn (hdec θ₁) (hdec θ₂)
    (fullEjectionRTBP_norm_sq_le_two hμ hn hξp θ₁ ht₂_mem)
    (fullEjectionRTBP_norm_sq_le_two hμ hn hξp θ₂ ht₂_mem) hW_lip
  have hR_lip : |scaledSqDist (fullEjectionRTBP μ n ξ θ₁ t₁) -
        scaledSqDist (fullEjectionRTBP μ n ξ θ₂ t₂)| ≤
      452000000000 * μ * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
    have htri := abs_add_le
      (scaledSqDist (fullEjectionRTBP μ n ξ θ₁ t₁) - scaledSqDist (fullEjectionRTBP μ n ξ θ₁ t₂))
      (scaledSqDist (fullEjectionRTBP μ n ξ θ₁ t₂) - scaledSqDist (fullEjectionRTBP μ n ξ θ₂ t₂))
    rw [sub_add_sub_cancel] at htri
    have hm1 : 2 * (n : ℝ) * |t₁ - t₂| ≤ 400000000000 * μ * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
      have ht := mul_le_mul_of_nonneg_left (abs_tStarRTBP_sub_tStarRTBP_le hμ hn hξt θ₁ θ₂)
        (by positivity : 0 ≤ 2 * (n : ℝ))
      rw [timeLipConst_def] at ht
      exact ht.trans_eq (by field_simp [hn_ne]; ring)
    exact (htri.trans (add_le_add (hRmvt.trans hm1) hR_corot)).trans_eq (by ring)
  exact angMomFn_sub_angle_core hn hμ.1.le hμ.2.le hξ (hA_eq θ₁) (hA_eq θ₂)
    (by rw [modAngMomFnRTBP_def, hFTC θ₁, hint θ₁])
    (by rw [modAngMomFnRTBP_def, hFTC θ₂, hint θ₂])
    (abs_integral_rtbpTorqueW_fullEjection_sub_unpert_angle_le hμ hn hξp θ₁ θ₂)
    (le_of_eq_of_le (by congr 1; ring) hunp_lip)
    (abs_integral_rtbpTorqueW_fullEjection_tail_angle_le hμ hn hξp θ₁ θ₂ Real.pi t₁ t₂
      hpi_mem ht₁_mem ht₂_mem)
    (abs_tStarRTBP_sub_tStarRTBP_le hμ hn hξt θ₁ θ₂) (tStarRTBP_spec hμ hn hξt θ₂).2.2.2.1
    (by rw [scaledSqDist_def]; positivity) (by rw [scaledSqDist_def]; positivity)
    (scaledSqDist_fullEjectionRTBP_tStar_le hμ hn hξt θ₁)
    (scaledSqDist_fullEjectionRTBP_tStar_le hμ hn hξt θ₂) hR_lip

/-- Co-rotating `θ₀`-Lipschitz bound on the remainder of `angMomFnHill`. -/
theorem abs_angMomFnHill_sub_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) (θ₁ θ₂ : ℝ) :
    |(angMomFnHill n ξ θ₁ - angMomFnHill n ξ θ₂) -
        (-15 * Real.pi / 4 * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)) * ξ ^ 6)| ≤
      angMomLipConst * |ξ| ^ 8 * |θ₁ - θ₂| := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hξp := hξ.trans xiMainMax_le_pertXiMax
  have hξt := hξ.trans xiMainMax_le_xiTimeMax
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  let t₁ := tStarHill n ξ θ₁; let t₂ := tStarHill n ξ θ₂
  have ht₁_mem := tStarHill_mem_Icc_two_pi n ξ θ₁
  have ht₂_mem := tStarHill_mem_Icc_two_pi n ξ θ₂
  have ht₁_oo : t₁ ∈ Ioo 0 (2 * Real.pi) := by
    have hs := (tStarHill_spec hn hξt θ₁).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  have ht₂_oo : t₂ ∈ Ioo 0 (2 * Real.pi) := by
    have hs := (tStarHill_spec hn hξt θ₂).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hw : Real.pi / (12 * (n : ℝ)) ≤ Real.pi / 12 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  have hFTC := fun θ ↦ modAngMom_fullEjectionHill_eq_integral hn hξp θ
    (tStarHill_mem_Icc_two_pi n ξ θ)
  have hint : ∀ θ, (∫ s in (0 : ℝ)..(tStarHill n ξ θ), hillTorqueW ξ
        (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1)) =
      (∫ s in (0 : ℝ)..Real.pi,
          (hillTorqueW ξ
              (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1) -
            hillTorqueW ξ
              (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))) +
      (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
          (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1)) +
      (∫ s in Real.pi..(tStarHill n ξ θ), hillTorqueW ξ
          (fullEjectionHill n ξ θ s 0) (fullEjectionHill n ξ θ s 1)) := fun θ ↦ by
    have h1 := intervalIntegrable_hillTorqueW_fullEjection hn hξp θ 0 Real.pi
      (left_mem_Icc.mpr (by linarith [Real.pi_pos])) hpi_mem
    have hu : IntervalIntegrable (fun s ↦ hillTorqueW ξ
        (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1))
        MeasureTheory.volume 0 Real.pi :=
      (continuousOn_disk_lip' (continuous_unpertEjection n ξ θ).continuousOn
        (fun s _ ↦ (unpertEjection_norm_sq_le_one n ξ θ s).trans (by norm_num))
        (by positivity : 0 ≤ 1250000 * |ξ| ^ 6)
        (fun hd₁ hd₂ ↦ abs_hillTorqueW_sub_hillTorqueW_le hd₁ hd₂))
        |>.intervalIntegrable_of_Icc Real.pi_pos.le
    have h2 := intervalIntegrable_hillTorqueW_fullEjection hn hξp θ Real.pi
      (tStarHill n ξ θ) hpi_mem (tStarHill_mem_Icc_two_pi n ξ θ)
    rw [intervalIntegral.integral_sub h1 hu,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  have hunp_eq : ∀ θ, (∫ s in (0 : ℝ)..Real.pi, hillTorqueW ξ
        (unpertEjection n ξ θ s 0) (unpertEjection n ξ θ s 1)) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
        hillArchIntegral n ξ (θ - (j : ℝ) * Real.pi / (n : ℝ) * ξ ^ 3) := fun θ ↦ by
    simpa only [show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [hn_ne]] using
      integral_hillTorqueW_unpertEjection_mul_pi_div hn ξ θ n
  have hA_eq : ∀ θ, angMomFnHill n ξ θ = modAngMomFnHill n ξ θ -
      2 * ξ ^ 3 * scaledSqDist (fullEjectionHill n ξ θ (tStarHill n ξ θ)) ^ 2 := fun θ ↦ by
    rw [angMomFnHill_def, modAngMomFnHill_def, modAngMom_eq_angMom_add]; ring
  have hunp_lip := abs_archAvg_sub_angle_le hn (θ₁ := θ₁) (θ₂ := θ₂)
    (fun _ _ ↦ abs_hillArchIntegral_sub_lip hn (hξp.trans pertXiMax_le_inv_five))
  simp only [Finset.sum_sub_distrib, mul_sub] at hunp_lip
  rw [← hunp_eq θ₁, ← hunp_eq θ₂] at hunp_lip
  have hsol1 := isScaledHillSolutionOn_fullEjectionHill hn hξp θ₁
  have hRmvt := abs_scaledSqDist_fullEjection_mvt_le le_rfl hξt
    hsol1.continuousOn_scaledSqDist (fun T hT ↦ hsol1.hasDerivAt_scaledSqDist_Ioo hT)
    (fun T hT ↦ by
      simpa only [mul_one] using abs_scaledSqDistDeriv_fullEjectionHill_sub_le hn hξp θ₁ hT)
    ht₁_oo ht₂_oo
  have hcorot_cont : ∀ θ, ContinuousOn (corotPertFixedPointHill n ξ θ) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ by
      have hc := continuousOn_pi.mp (continuousOn_pertFixedPointHill n ξ θ)
      rw [funext (corotPertFixedPointHill_def n ξ θ), continuousOn_pi]; intro i; fin_cases i
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 0) _
        simp only [phaseRot_apply_zero]
        exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 1) _
        simp only [phaseRot_apply_one]
        exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 2) _
        simp only [phaseRot_apply_two]
        exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 3) _
        simp only [phaseRot_apply_three]
        exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)
  have hW_lip : weightedStateNorm n
      (corotPertFixedPointHill n ξ θ₁ t₂ - corotPertFixedPointHill n ξ θ₂ t₂) ≤
      pertCorotAngleLip * 1 * |ξ| ^ 6 * |θ₁ - θ₂| := by
    have h := (weightedStateNorm_le_weightedSupNorm n
      ((hcorot_cont θ₁).sub (hcorot_cont θ₂)) ht₂_mem).trans
      (weightedSupNorm_pertFixedPointHill_corot_sub_angle_le hn hξp θ₁ θ₂)
    exact (show weightedStateNorm n
      (corotPertFixedPointHill n ξ θ₁ t₂ - corotPertFixedPointHill n ξ θ₂ t₂) ≤
      pertCorotAngleLip * |ξ| ^ 6 * |θ₁ - θ₂| from h).trans_eq (by ring)
  have hdec : ∀ θ, fullEjectionHill n ξ θ t₂ =
      phaseRot θ (unpertEjection n ξ 0 t₂ + corotPertFixedPointHill n ξ θ t₂) := fun θ ↦ by
    rw [fullEjectionHill_def, unpertEjection_eq_phaseRot n ξ θ t₂, corotPertFixedPointHill_def,
      phaseRot_add_vec, phaseRot_cancel_neg]
  have hR_corot := abs_scaledSqDist_corot_angle_le hn (α := 1) (hdec θ₁) (hdec θ₂)
    (fullEjectionHill_norm_sq_le_two hn hξp θ₁ ht₂_mem)
    (fullEjectionHill_norm_sq_le_two hn hξp θ₂ ht₂_mem) hW_lip
  have hR_lip : |scaledSqDist (fullEjectionHill n ξ θ₁ t₁) -
        scaledSqDist (fullEjectionHill n ξ θ₂ t₂)| ≤
      452000000000 * 1 * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
    have htri := abs_add_le
      (scaledSqDist (fullEjectionHill n ξ θ₁ t₁) - scaledSqDist (fullEjectionHill n ξ θ₁ t₂))
      (scaledSqDist (fullEjectionHill n ξ θ₁ t₂) - scaledSqDist (fullEjectionHill n ξ θ₂ t₂))
    rw [sub_add_sub_cancel] at htri
    have hm1 : 2 * (n : ℝ) * |t₁ - t₂| ≤ 400000000000 * 1 * |ξ| ^ 6 / (n : ℝ) * |θ₁ - θ₂| := by
      have ht := mul_le_mul_of_nonneg_left (abs_tStarHill_sub_tStarHill_le hn hξt θ₁ θ₂)
        (by positivity : 0 ≤ 2 * (n : ℝ))
      rw [timeLipConst_def] at ht
      exact ht.trans_eq (by field_simp [hn_ne]; ring)
    exact (htri.trans (add_le_add (hRmvt.trans hm1) hR_corot)).trans_eq (by ring)
  have hpert_ang := abs_integral_hillTorqueW_fullEjection_sub_unpert_angle_le hn hξp θ₁ θ₂
  simpa only [mul_one, one_mul] using angMomFn_sub_angle_core hn (α := 1) zero_le_one le_rfl hξ
    (hA_eq θ₁) (hA_eq θ₂)
    (by rw [modAngMomFnHill_def, hFTC θ₁, hint θ₁, one_mul])
    (by rw [modAngMomFnHill_def, hFTC θ₂, hint θ₂, one_mul])
    (by simpa only [mul_one] using hpert_ang)
    (le_of_eq_of_le (by congr 1; ring) hunp_lip)
    (abs_integral_hillTorqueW_fullEjection_tail_angle_le hn hξp θ₁ θ₂ Real.pi t₁ t₂
      hpi_mem ht₁_mem ht₂_mem)
    (by simpa only [mul_one] using abs_tStarHill_sub_tStarHill_le hn hξt θ₁ θ₂)
    (by simpa only [mul_one] using (tStarHill_spec hn hξt θ₂).2.2.2.1)
    (by rw [scaledSqDist_def]; positivity) (by rw [scaledSqDist_def]; positivity)
    (by simpa only [mul_one] using scaledSqDist_fullEjectionHill_tStar_le hn hξt θ₁)
    (by simpa only [mul_one] using scaledSqDist_fullEjectionHill_tStar_le hn hξt θ₂)
    hR_lip

private lemma continuous_of_sin_four_lip {M : ℝ → ℝ} {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|) :
    Continuous M := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := 4 * A + L
  have hK : 0 ≤ K := by positivity
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun θ hθ ↦ ?_⟩
  rw [Real.dist_eq] at hθ ⊢
  have htri := abs_add_le
    ((M θ - M θ₀) - (-A * (Real.sin (4 * θ) - Real.sin (4 * θ₀))))
    (-A * (Real.sin (4 * θ) - Real.sin (4 * θ₀)))
  rw [sub_add_cancel] at htri
  have hsin : |-A * (Real.sin (4 * θ) - Real.sin (4 * θ₀))| ≤ 4 * A * |θ - θ₀| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hA]
    have hs := (Real.abs_sin_sub_sin_le (4 * θ) (4 * θ₀)).trans_eq <| by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (mul_le_mul_of_nonneg_left hs hA).trans_eq (by ring)
  calc |M θ - M θ₀| ≤ L * |θ - θ₀| + 4 * A * |θ - θ₀| := htri.trans (add_le_add (hlip θ θ₀) hsin)
    _ = K * |θ - θ₀| := by dsimp [K]; ring
    _ ≤ (K + 1) * |θ - θ₀| := by nlinarith [abs_nonneg (θ - θ₀)]
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hθ (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity of `θ₀ ↦ angMomFnRTBP μ n ξ θ₀` for `|ξ| ≤ xiMainMax`. -/
theorem continuous_angMomFnRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) : Continuous (angMomFnRTBP μ n ξ) :=
  continuous_of_sin_four_lip (A := 15 * μ * Real.pi / 4 * ξ ^ 6)
    (L := angMomLipConst * μ * |ξ| ^ 8) (by positivity [hμ.1.le])
    (by positivity [hμ.1.le, angMomLipConst_pos.le]) fun θ₁ θ₂ ↦
      (le_of_eq_of_le (by congr 1; ring)
        (abs_angMomFnRTBP_sub_angle_le hμ hn hξ θ₁ θ₂)).trans_eq (by ring)

/-- Continuity of `θ₀ ↦ angMomFnHill n ξ θ₀` for `|ξ| ≤ xiMainMax`. -/
theorem continuous_angMomFnHill {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ xiMainMax) :
    Continuous (angMomFnHill n ξ) :=
  continuous_of_sin_four_lip (A := 15 * Real.pi / 4 * ξ ^ 6)
    (L := angMomLipConst * |ξ| ^ 8) (by positivity) (by positivity [angMomLipConst_pos.le])
    fun θ₁ θ₂ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_angle_le hn hξ θ₁ θ₂)).trans_eq (by ring)

/-! ### 7. Unconditional four-root counting and `cos(4 θ₀)` separation -/

private lemma four_roots_params_ok {α ξ : ℝ} (hα : 0 < α) (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) :
    let A := 15 * α * Real.pi / 4 * ξ ^ 6
    let B := α * angMomRemConst * |ξ| ^ 8
    let L := α * angMomLipConst * |ξ| ^ 8
    0 < A ∧ B ≤ A / 4 ∧ L ≤ A ∧ B / (2 * A) = 2 * angMomRemConst / (15 * Real.pi) * ξ ^ 2 := by
  intro A B L
  have hξ2_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ0
  have hξ6_pos : 0 < ξ ^ 6 := (pow_pos hξ2_pos 3).trans_eq (by ring)
  have hA : 0 < A := by dsimp [A]; positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hξ_sq : |ξ| ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq xiMainMax_def) 2
  have h8_eq : |ξ| ^ 8 = ξ ^ 6 * |ξ| ^ 2 := by
    rw [show |ξ| ^ 8 = |ξ| ^ 6 * |ξ| ^ 2 by ring,
      show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, sq_abs, show (ξ ^ 2) ^ 3 = ξ ^ 6 by ring]
  have hBA : B ≤ A / 4 := by
    have hrem : angMomRemConst * |ξ| ^ 2 ≤ 1 := by rw [angMomRemConst_def]; linarith
    have hB_le : B ≤ α * ξ ^ 6 := by
      rw [show B = (angMomRemConst * |ξ| ^ 2) * (α * ξ ^ 6) by dsimp [B]; rw [h8_eq]; ring]
      exact mul_le_of_le_one_left (by positivity) hrem
    have hA_ge : α * ξ ^ 6 ≤ A / 4 := by
      dsimp [A]; nlinarith [show 0 ≤ α * ξ ^ 6 by positivity]
    exact hB_le.trans hA_ge
  have hLA : L ≤ A := by
    have hlip : angMomLipConst * |ξ| ^ 2 ≤ 1 := by rw [angMomLipConst_def]; linarith
    have hL_le : L ≤ α * ξ ^ 6 := by
      rw [show L = (angMomLipConst * |ξ| ^ 2) * (α * ξ ^ 6) by dsimp [L]; rw [h8_eq]; ring]
      exact mul_le_of_le_one_left (by positivity) hlip
    have hA_ge : α * ξ ^ 6 ≤ A := by
      dsimp [A]; nlinarith [show 0 ≤ α * ξ ^ 6 by positivity]
    exact hL_le.trans hA_ge
  have hratio : B / (2 * A) = 2 * angMomRemConst / (15 * Real.pi) * ξ ^ 2 := by
    dsimp [A, B]; rw [h8_eq, sq_abs]
    field_simp [hα.ne', Real.pi_pos.ne', hξ6_pos.ne']; ring
  exact ⟨hA, hBA, hLA, hratio⟩

/-- Unconditional four-root cardinality theorem for `angMomFnRTBP` on `[0, π)`. -/
theorem natCard_angMomFnRTBP_roots_Ico_zero_pi_eq_four {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) :
    Nat.card {θ : ℝ | θ ∈ Ico 0 Real.pi ∧ angMomFnRTBP μ n ξ θ = 0} = 4 := by
  obtain ⟨hA, hBA, hLA, _⟩ := four_roots_params_ok hμ.1 hξ0 hξ
  exact natCard_roots_Ico_zero_pi_eq_four (continuous_angMomFnRTBP hμ hn hξ)
    (angMomFnRTBP_add_pi μ n ξ) hA hBA hLA
    (fun θ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnRTBP_sub_asymp_le hμ hn hξ θ)).trans_eq (by ring))
    (fun θ₁ θ₂ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnRTBP_sub_angle_le hμ hn hξ θ₁ θ₂)).trans_eq (by ring))

/-- Complete four-root parameterization of `angMomFnRTBP` on `[0, π)` with `O(ξ^2)` modulo-`π`
boxes `< π / 24`. -/
theorem angMomFnRTBP_roots_Ico_zero_pi_spec {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) :
    let θ_root := perturbedSinFourRootIco (angMomFnRTBP μ n ξ)
    Function.Injective θ_root ∧
      (∀ m : Fin 4, θ_root m ∈ Ico 0 Real.pi ∧
        angMomFnRTBP μ n ξ (θ_root m) = 0 ∧
        ∃ k : ℤ,
          |θ_root m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
            2 * angMomRemConst / (15 * Real.pi) * ξ ^ 2 ∧
          |θ_root m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24) ∧
      {θ : ℝ | θ ∈ Ico 0 Real.pi ∧ angMomFnRTBP μ n ξ θ = 0} = range θ_root := by
  obtain ⟨hA, hBA, hLA, hratio⟩ := four_roots_params_ok hμ.1 hξ0 hξ
  have hspec := perturbedSinFourRootIco_spec (continuous_angMomFnRTBP hμ hn hξ)
    (angMomFnRTBP_add_pi μ n ξ) hA hBA hLA
    (fun θ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnRTBP_sub_asymp_le hμ hn hξ θ)).trans_eq (by ring))
    (fun θ₁ θ₂ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnRTBP_sub_angle_le hμ hn hξ θ₁ θ₂)).trans_eq (by ring))
  rw [hratio] at hspec
  exact hspec

/-- Unconditional four-root cardinality theorem for `angMomFnHill` on `[0, π)`. -/
theorem natCard_angMomFnHill_roots_Ico_zero_pi_eq_four {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) :
    Nat.card {θ : ℝ | θ ∈ Ico 0 Real.pi ∧ angMomFnHill n ξ θ = 0} = 4 := by
  obtain ⟨hA, hBA, hLA, _⟩ := four_roots_params_ok zero_lt_one hξ0 hξ
  exact natCard_roots_Ico_zero_pi_eq_four (continuous_angMomFnHill hn hξ)
    (angMomFnHill_add_pi n ξ) hA hBA hLA
    (fun θ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_asymp_le hn hξ θ)).trans_eq (by ring))
    (fun θ₁ θ₂ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_angle_le hn hξ θ₁ θ₂)).trans_eq (by ring))

/-- Complete four-root parameterization of `angMomFnHill` on `[0, π)` with `O(ξ^2)` modulo-`π`
boxes `< π / 24`. -/
theorem angMomFnHill_roots_Ico_zero_pi_spec {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) :
    let θ_root := perturbedSinFourRootIco (angMomFnHill n ξ)
    Function.Injective θ_root ∧
      (∀ m : Fin 4, θ_root m ∈ Ico 0 Real.pi ∧
        angMomFnHill n ξ (θ_root m) = 0 ∧
        ∃ k : ℤ,
          |θ_root m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
            2 * angMomRemConst / (15 * Real.pi) * ξ ^ 2 ∧
          |θ_root m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24) ∧
      {θ : ℝ | θ ∈ Ico 0 Real.pi ∧ angMomFnHill n ξ θ = 0} = range θ_root := by
  obtain ⟨hA, hBA, hLA, hratio⟩ := four_roots_params_ok zero_lt_one hξ0 hξ
  have hspec := perturbedSinFourRootIco_spec (continuous_angMomFnHill hn hξ)
    (angMomFnHill_add_pi n ξ) hA hBA hLA
    (fun θ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_asymp_le hn hξ θ)).trans_eq (by ring))
    (fun θ₁ θ₂ ↦ (le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_angle_le hn hξ θ₁ θ₂)).trans_eq (by ring))
  rw [hratio] at hspec
  exact hspec

private lemma one_half_le_abs_cos_four_core {α ξ M_val θ₀ : ℝ}
    (hα : 0 < α) (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax)
    (hM0 : M_val = 0)
    (hM : |M_val - (-15 * α * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6)| ≤
      angMomRemConst * α * |ξ| ^ 8) :
    1 / 2 ≤ |Real.cos (4 * θ₀)| := by
  obtain ⟨hA, hBA, _, _⟩ := four_roots_params_ok hα hξ0 hξ
  rw [hM0, zero_sub, show -(-15 * α * Real.pi / 4 * Real.sin (4 * θ₀) * ξ ^ 6) =
      (15 * α * Real.pi / 4 * ξ ^ 6) * Real.sin (4 * θ₀) by ring, abs_mul,
    abs_of_pos hA] at hM
  have hsin : |Real.sin (4 * θ₀)| ≤ 1 / 4 := by
    have hBA' : angMomRemConst * α * |ξ| ^ 8 ≤ (15 * α * Real.pi / 4 * ξ ^ 6) * (1 / 4) := by
      linarith [hBA]
    exact le_of_mul_le_mul_left (hM.trans hBA') hA
  have hsin2 : Real.sin (4 * θ₀) ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsin 2).trans_eq (by norm_num)
  have hcos2 : 1 / 4 ≤ Real.cos (4 * θ₀) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (4 * θ₀)]
  rw [← sq_abs (Real.cos (4 * θ₀))] at hcos2
  nlinarith [abs_nonneg (Real.cos (4 * θ₀))]

/-- Lower bound `1 / 2 ≤ |cos (4 * θ₀)|` at any zero of `angMomFnRTBP` (`0 < |ξ| ≤ xiMainMax`). -/
theorem one_half_le_abs_cos_four_of_angMomFnRTBP_eq_zero {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hzero : angMomFnRTBP μ n ξ θ₀ = 0) :
    1 / 2 ≤ |Real.cos (4 * θ₀)| :=
  one_half_le_abs_cos_four_core hμ.1 hξ0 hξ hzero
    ((abs_angMomFnRTBP_sub_asymp_le hμ hn hξ θ₀).trans_eq (by ring))

/-- Lower bound `1 / 2 ≤ |cos (4 * θ₀)|` at any zero of `angMomFnHill` (`0 < |ξ| ≤ xiMainMax`). -/
theorem one_half_le_abs_cos_four_of_angMomFnHill_eq_zero {n : ℕ}
    (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : ξ ≠ 0) (hξ : |ξ| ≤ xiMainMax) {θ₀ : ℝ}
    (hzero : angMomFnHill n ξ θ₀ = 0) :
    1 / 2 ≤ |Real.cos (4 * θ₀)| :=
  one_half_le_abs_cos_four_core zero_lt_one hξ0 hξ hzero
    ((le_of_eq_of_le (by congr 1; ring)
      (abs_angMomFnHill_sub_asymp_le hn hξ θ₀)).trans_eq (by ring))

end

end Papers.arxiv_2203_02950
