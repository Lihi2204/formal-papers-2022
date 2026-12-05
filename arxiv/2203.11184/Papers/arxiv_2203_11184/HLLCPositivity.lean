module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11184.HLLCSolver

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5.2, 5.3.2 & 5.3.3: Three-Point HLLC Scheme, Positivity, and Admissibility Analysis

Formalization of the three-point HLLC scheme and its structural and positivity properties from
Sections 5.2, 5.3.2, and 5.3.3 of Abgrall, Rai, Renac (`arXiv:2203.11184`, eqs. (50), (74),
(81), (83)–(84)) under standard Lean axioms:
- `threePointUpdate`, `hllcThreePointUpdateOfSpeeds`, `hllcThreePointUpdate`, and the exact
  seven-state convex combination decomposition under half-CFL
  (`hllcThreePointUpdateOfSpeeds_eq_convexComb`, `hllcThreePointUpdate_eq_convexComb`).
- Preservation of material interfaces and pure phases (`hllcThreePointUpdate_material_interface`,
  `hllcThreePointUpdate_purePhase`).
- Star-state admissibility via the negative-discriminant condition eq. (83) (`hllcDiscriminant`,
  `hllcDiscriminant_neg_of_lt`, `hllcDiscriminant_neg_of_gt`,
  `hllcStarStateLeft_admissible_of_speeds`, `hllcStarStateRight_admissible_of_speeds`,
  `hllcStarStateLeft_admissible`, `hllcStarStateRight_admissible`).
- Discrete maximum principles for `Γ` and `Π` (`hllcThreePointUpdate_eos_formula`,
  `hllcThreePointUpdate_eos_bounds`), repaired admissibility
  (`hllcThreePointUpdate_admissible_purePhase`, `hllcThreePointUpdate_admissible_of_upper_pInf`),
  and a multicomponent counterexample (`not_threePoint_admissible_multicomp`). -/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix

/-! ### Sections 5.2 & 5.3: Three-Point Scheme and Seven-State Convex Combination -/

/-- General nonconservative three-point update (eq. (50)). -/
def threePointUpdate {d : ℕ}
    (dMinus dPlus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  uC - (dt / h) • (dMinus uC uR n + dPlus uL uC n)

/-- HLLC three-point update with explicit interface wave speeds `(sL₁, sR₁)` and `(sL₂, sR₂)`. -/
def hllcThreePointUpdateOfSpeeds {d : ℕ} (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) (sL₁ sR₁ sL₂ sR₂ : ℝ) : Fin (d + 4) → ℝ :=
  threePointUpdate (fun a b m => dHLLCMinusOfSpeeds a b m sL₂ sR₂)
    (fun a b m => dHLLCPlusOfSpeeds a b m sL₁ sR₁) dt h uL uC uR n

/-- HLLC three-point update (eq. (74)) with the Section 5.4.4 wave speed estimates. -/
def hllcThreePointUpdate {d : ℕ} (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  threePointUpdate dHLLCMinus dHLLCPlus dt h uL uC uR n

lemma threePointUpdate_def {d : ℕ}
    (dMinus dPlus : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    threePointUpdate dMinus dPlus dt h uL uC uR n =
      uC - (dt / h) • (dMinus uC uR n + dPlus uL uC n) := by rfl

lemma hllcThreePointUpdateOfSpeeds_def {d : ℕ} (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) (sL₁ sR₁ sL₂ sR₂ : ℝ) :
    hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂ =
      threePointUpdate (fun a b m => dHLLCMinusOfSpeeds a b m sL₂ sR₂)
        (fun a b m => dHLLCPlusOfSpeeds a b m sL₁ sR₁) dt h uL uC uR n := by rfl

lemma hllcThreePointUpdate_def {d : ℕ} (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) :
    hllcThreePointUpdate dt h uL uC uR n =
      threePointUpdate dHLLCMinus dHLLCPlus dt h uL uC uR n := by rfl

lemma hllcThreePointUpdate_eq_ofSpeeds {d : ℕ} (dt h : ℝ) (uL uC uR : Fin (d + 4) → ℝ)
    (n : Fin d → ℝ) :
    hllcThreePointUpdate dt h uL uC uR n =
      hllcThreePointUpdateOfSpeeds dt h uL uC uR n
        (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)
        (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n) := by
  rw [hllcThreePointUpdate_def, hllcThreePointUpdateOfSpeeds_def,
    threePointUpdate_def, threePointUpdate_def, dHLLCMinus_def, dHLLCPlus_def]

private lemma half_sub_dHLLCMinus_decomp {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {lam sL sR : ℝ} (hlam : 0 ≤ lam) (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0)
    (hcfl : lam * |sL| ≤ 1 / 2) :
    let sStar := hllcStarSpeed uL uR n sL sR
    0 ≤ 1 / 2 + lam * min sL 0 ∧ 0 ≤ lam * (min sStar 0 - min sL 0) ∧
      0 ≤ lam * (min sR 0 - min sStar 0) ∧ 0 ≤ -(lam * min sR 0) ∧
      (1 / 2 + lam * min sL 0) + lam * (min sStar 0 - min sL 0) +
        lam * (min sR 0 - min sStar 0) + -(lam * min sR 0) = 1 / 2 ∧
      (1 / 2 : ℝ) • uL - lam • dHLLCMinusOfSpeeds uL uR n sL sR =
        (1 / 2 + lam * min sL 0) • uL + (lam * (min sStar 0 - min sL 0)) •
          hllcStarStateLeft uL uR n sL sR +
        (lam * (min sR 0 - min sStar 0)) • hllcStarStateRight uL uR n sL sR +
        (-(lam * min sR 0)) • uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hcons := hllc_global_consistency_of_speeds uL uR n hρL hρR hsLs.ne' hssR.ne' hqL hqR hqSum
  dsimp only at hcons
  have hb₁ : 0 ≤ 1 / 2 + lam * min sL 0 := by
    linarith [mul_le_mul_of_nonneg_left
      (le_min (neg_abs_le sL) (neg_nonpos.mpr (abs_nonneg sL))) hlam]
  refine ⟨hb₁, mul_nonneg hlam (sub_nonneg.mpr (min_le_min_right 0 hsLs.le)),
    mul_nonneg hlam (sub_nonneg.mpr (min_le_min_right 0 hssR.le)),
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (min_le_right _ _)), by ring, ?_⟩
  rw [dHLLCMinusOfSpeeds_def]; dsimp only; rw [hllcFluxStarRight_def]
  split_ifs with h1 h2 h3
  · rw [min_eq_right h1.le, min_eq_right (lt_trans h1 hsLs).le,
      min_eq_right (lt_trans (lt_trans h1 hsLs) hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  · push Not at h1
    rw [min_eq_left h1, min_eq_right h2.le, min_eq_right (lt_trans h2 hssR).le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at h1 h2; rw [min_eq_left h1, min_eq_left h2, min_eq_right h3.le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1 h2 h3; rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj

private lemma half_sub_dHLLCPlus_decomp {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {lam sL sR : ℝ} (hlam : 0 ≤ lam) (hρL : density uL ≠ 0) (hρR : density uR ≠ 0)
    (hsLs : sL < hllcStarSpeed uL uR n sL sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hqL : hllcMassFluxLeft uL n sL ≠ 0) (hqR : hllcMassFluxRight uR n sR ≠ 0)
    (hqSum : hllcMassFluxLeft uL n sL + hllcMassFluxRight uR n sR ≠ 0)
    (hcfl : lam * |sR| ≤ 1 / 2) :
    let sStar := hllcStarSpeed uL uR n sL sR
    0 ≤ lam * max sL 0 ∧ 0 ≤ lam * (max sStar 0 - max sL 0) ∧
      0 ≤ lam * (max sR 0 - max sStar 0) ∧ 0 ≤ 1 / 2 - lam * max sR 0 ∧
      lam * max sL 0 + lam * (max sStar 0 - max sL 0) +
        lam * (max sR 0 - max sStar 0) + (1 / 2 - lam * max sR 0) = 1 / 2 ∧
      (1 / 2 : ℝ) • uR - lam • dHLLCPlusOfSpeeds uL uR n sL sR =
        (lam * max sL 0) • uL + (lam * (max sStar 0 - max sL 0)) •
          hllcStarStateLeft uL uR n sL sR +
        (lam * (max sR 0 - max sStar 0)) • hllcStarStateRight uL uR n sL sR +
        (1 / 2 - lam * max sR 0) • uR := by
  dsimp only; set sStar := hllcStarSpeed uL uR n sL sR
  have hcons := hllc_global_consistency_of_speeds uL uR n hρL hρR hsLs.ne' hssR.ne' hqL hqR hqSum
  dsimp only at hcons
  have ha₄ : 0 ≤ 1 / 2 - lam * max sR 0 := by
    linarith [mul_le_mul_of_nonneg_left (max_le (le_abs_self sR) (abs_nonneg sR)) hlam]
  refine ⟨mul_nonneg hlam (le_max_right _ _),
    mul_nonneg hlam (sub_nonneg.mpr (max_le_max_right 0 hsLs.le)),
    mul_nonneg hlam (sub_nonneg.mpr (max_le_max_right 0 hssR.le)), ha₄, by ring, ?_⟩
  rw [dHLLCPlusOfSpeeds_def]; dsimp only; rw [hllcFluxStarLeft_def]
  split_ifs with h1 h2 h3
  · rw [max_eq_left h1.le, max_eq_left (lt_trans h1 hsLs).le,
      max_eq_left (lt_trans (lt_trans h1 hsLs) hssR).le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1
    rw [max_eq_right h1, max_eq_left h2.le, max_eq_left (lt_trans h2 hssR).le]
    ext j; have hj := congrFun hcons j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    linear_combination -lam * hj
  · push Not at h1 h2; rw [max_eq_right h1, max_eq_right h2, max_eq_left h3.le]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · push Not at h1 h2 h3; rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- Exact seven-state convex combination decomposition of `hllcThreePointUpdateOfSpeeds` (eq. (74))
under wave interlacing, global consistency hypotheses, and half-CFL. -/
theorem hllcThreePointUpdateOfSpeeds_eq_convexComb {d : ℕ} {dt h : ℝ}
    (uL uC uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) {sL₁ sR₁ sL₂ sR₂ : ℝ}
    (hdt : 0 ≤ dt) (hh : 0 < h)
    (hρL : 0 < density uL) (hρC : 0 < density uC) (hρR : 0 < density uR)
    (hsL₁ : sL₁ < hllcStarSpeed uL uC n sL₁ sR₁) (hsR₁ : hllcStarSpeed uL uC n sL₁ sR₁ < sR₁)
    (hsL₂ : sL₂ < hllcStarSpeed uC uR n sL₂ sR₂) (hsR₂ : hllcStarSpeed uC uR n sL₂ sR₂ < sR₂)
    (hqL₁ : hllcMassFluxLeft uL n sL₁ ≠ 0) (hqR₁ : hllcMassFluxRight uC n sR₁ ≠ 0)
    (hqSum₁ : hllcMassFluxLeft uL n sL₁ + hllcMassFluxRight uC n sR₁ ≠ 0)
    (hqL₂ : hllcMassFluxLeft uC n sL₂ ≠ 0) (hqR₂ : hllcMassFluxRight uR n sR₂ ≠ 0)
    (hqSum₂ : hllcMassFluxLeft uC n sL₂ + hllcMassFluxRight uR n sR₂ ≠ 0)
    (hcfl : (dt / h) * max (max |sL₁| |sR₁|) (max |sL₂| |sR₂|) ≤ 1 / 2) :
    ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ℝ,
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧ 0 ≤ w₅ ∧ 0 ≤ w₆ ∧ 0 ≤ w₇ ∧
      w₁ + w₂ + w₃ + w₄ + w₅ + w₆ + w₇ = 1 ∧
      hllcThreePointUpdateOfSpeeds dt h uL uC uR n sL₁ sR₁ sL₂ sR₂ =
        w₁ • uL + w₂ • hllcStarStateLeft uL uC n sL₁ sR₁ +
          w₃ • hllcStarStateRight uL uC n sL₁ sR₁ + w₄ • uC +
          w₅ • hllcStarStateLeft uC uR n sL₂ sR₂ +
          w₆ • hllcStarStateRight uC uR n sL₂ sR₂ + w₇ • uR := by
  have hlam : 0 ≤ dt / h := div_nonneg hdt hh.le
  have hP := half_sub_dHLLCPlus_decomp uL uC n hlam hρL.ne' hρC.ne' hsL₁ hsR₁ hqL₁ hqR₁ hqSum₁
    (le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hlam) hcfl)
  have hM := half_sub_dHLLCMinus_decomp uC uR n hlam hρC.ne' hρR.ne' hsL₂ hsR₂ hqL₂ hqR₂ hqSum₂
    (le_trans (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hlam) hcfl)
  dsimp only at hP hM
  rcases hP with ⟨ha₁, ha₂, ha₃, ha₄, haSum, haEq⟩
  rcases hM with ⟨hb₁, hb₂, hb₃, hb₄, hbSum, hbEq⟩
  refine ⟨_, _, _, (1 / 2 - (dt / h) * max sR₁ 0) + (1 / 2 + (dt / h) * min sL₂ 0), _, _, _,
    ha₁, ha₂, ha₃, add_nonneg ha₄ hb₁, hb₂, hb₃, hb₄, by linarith, ?_⟩
  rw [hllcThreePointUpdateOfSpeeds_def, threePointUpdate_def]
  ext j; have hjP := congrFun haEq j; have hjM := congrFun hbEq j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hjP hjM ⊢
  linear_combination hjP + hjM

/-- Exact seven-state convex combination decomposition of `hllcThreePointUpdate` (eq. (74)) on
admissible states `uL, uC, uR ∈ Ω_GM` under half-CFL (eq. (75)). -/
theorem hllcThreePointUpdate_eq_convexComb {d : ℕ} {dt h : ℝ}
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    (n : Fin d → ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : (dt / h) *
      max (max |hllcWaveSpeedLeft uL uC n| |hllcWaveSpeedRight uL uC n|)
        (max |hllcWaveSpeedLeft uC uR n| |hllcWaveSpeedRight uC uR n|) ≤ 1 / 2) :
    let sL₁ := hllcWaveSpeedLeft uL uC n
    let sR₁ := hllcWaveSpeedRight uL uC n
    let sL₂ := hllcWaveSpeedLeft uC uR n
    let sR₂ := hllcWaveSpeedRight uC uR n
    ∃ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ℝ,
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧ 0 ≤ w₅ ∧ 0 ≤ w₆ ∧ 0 ≤ w₇ ∧
      w₁ + w₂ + w₃ + w₄ + w₅ + w₆ + w₇ = 1 ∧
      hllcThreePointUpdate dt h uL uC uR n =
        w₁ • uL + w₂ • hllcStarStateLeft uL uC n sL₁ sR₁ +
          w₃ • hllcStarStateRight uL uC n sL₁ sR₁ + w₄ • uC +
          w₅ • hllcStarStateLeft uC uR n sL₂ sR₂ +
          w₆ • hllcStarStateRight uC uR n sL₂ sR₂ + w₇ • uR := by
  dsimp only; rw [hllcThreePointUpdate_eq_ofSpeeds]
  have hint₁ := hllcStarSpeed_interlacing huL huC n
  have hint₂ := hllcStarSpeed_interlacing huC huR n
  have hqL₁ := hllcMassFluxLeft_pos huL huC n; have hqR₁ := hllcMassFluxRight_pos huL huC n
  have hqL₂ := hllcMassFluxLeft_pos huC huR n; have hqR₂ := hllcMassFluxRight_pos huC huR n
  exact hllcThreePointUpdateOfSpeeds_eq_convexComb uL uC uR n hdt hh
    huL.density_pos huC.density_pos huR.density_pos hint₁.1 hint₁.2 hint₂.1 hint₂.2
    hqL₁.ne' hqR₁.ne' (add_pos hqL₁ hqR₁).ne' hqL₂.ne' hqR₂.ne' (add_pos hqL₂ hqR₂).ne' hcfl

/-! ### Section 5.3.2: Material Interface and Pure Phase Preservation on the 3-Point Update -/

/-- Preservation of uniform-velocity, uniform-pressure material interfaces by the HLLC three-point
update (Section 5.3.2, eq. (81), `main.tex:1457–1460`). -/
theorem hllcThreePointUpdate_material_interface {d : ℕ} (dt h : ℝ)
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    {v₀ : Fin d → ℝ} {p₀ : ℝ}
    (hvL : velocity uL = v₀) (hvC : velocity uC = v₀) (hvR : velocity uR = v₀)
    (hpL : pressure uL = p₀) (hpC : pressure uC = p₀) (hpR : pressure uR = p₀)
    (n : Fin d → ℝ) :
    let uNew := hllcThreePointUpdate dt h uL uC uR n
    momentum uNew = density uNew • v₀ ∧
      totalEnergy uNew =
        ((v₀ ⬝ᵥ v₀) / 2) * density uNew + p₀ * gammaParam uNew + piParam uNew := by
  dsimp only
  have hM := (dHLLC_material_interface huC huR (hvC.trans hvR.symm) (hpC.trans hpR.symm) n).1
  have hP := (dHLLC_material_interface huL huC (hvL.trans hvC.symm) (hpL.trans hpC.symm) n).2
  rw [hvC, hpC] at hM; rw [hvL, hpL] at hP
  rw [hllcThreePointUpdate_def, threePointUpdate_def]
  constructor
  · ext i
    have hMi := congrFun hM.1 i; have hPi := congrFun hP.1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hMi hPi
    simp only [momentum_sub, momentum_smul, momentum_add, density_sub, density_smul, density_add,
      Pi.smul_apply, smul_eq_mul, hMi, hPi,
      momentum_eq_density_mul_velocity huC.density_ne_zero i, hvC]; ring
  · have hEC : totalEnergy uC =
        ((v₀ ⬝ᵥ v₀) / 2) * density uC + p₀ * gammaParam uC + piParam uC := by
      rw [totalEnergy_eq_internal_add_kinetic huC.density_ne_zero,
        internalEnergyDensity_eq_pressure_mul_gammaParam huC.gammaParam_ne_zero, hvC, hpC]; ring
    simp only [totalEnergy_sub, totalEnergy_smul, totalEnergy_add, density_sub, density_smul,
      density_add, gammaParam_sub, gammaParam_smul, gammaParam_add, piParam_sub, piParam_smul,
      piParam_add, hM.2, hP.2, hEC]; ring

/-- Preservation of pure phases by the HLLC three-point update (`main.tex:1462`). -/
theorem hllcThreePointUpdate_purePhase {d : ℕ} (dt h : ℝ) {uL uC uR : Fin (d + 4) → ℝ}
    (hΓL : gammaParam uL = gammaParam uC) (hΓR : gammaParam uC = gammaParam uR)
    (hPiL : piParam uL = piParam uC) (hPiR : piParam uC = piParam uR) (n : Fin d → ℝ) :
    gammaParam (hllcThreePointUpdate dt h uL uC uR n) = gammaParam uC ∧
      piParam (hllcThreePointUpdate dt h uL uC uR n) = piParam uC := by
  have hM := dHLLC_purePhase hΓR hPiR n; have hP := dHLLC_purePhase hΓL hPiL n
  rw [hllcThreePointUpdate_def, threePointUpdate_def]
  simp [hM.1, hM.2.1, hP.2.2.1, hP.2.2.2]

/-! ### Section 5.3.3: Star-State Positivity and Admissibility -/

/-- Quadratic discriminant `𝒟 = (p + p_∞)² - 2 ρ (u - s)² (p + p_∞) / (γ - 1)` (eq. (83)). -/
def hllcDiscriminant (ρ p pInfVal γ u s : ℝ) : ℝ :=
  (p + pInfVal) ^ 2 - 2 * ρ * (u - s) ^ 2 * ((p + pInfVal) / (γ - 1))

lemma hllcDiscriminant_def (ρ p pInfVal γ u s : ℝ) :
    hllcDiscriminant ρ p pInfVal γ u s =
      (p + pInfVal) ^ 2 - 2 * ρ * (u - s) ^ 2 * ((p + pInfVal) / (γ - 1)) := by rfl

private lemma hllcDiscriminant_neg_of_abs_gt {ρ p pInfVal γ u s : ℝ}
    (hρ : 0 < ρ) (hpp : 0 < p + pInfVal) (hγ : 1 < γ)
    (hs : Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ) < |u - s|) :
    hllcDiscriminant ρ p pInfVal γ u s < 0 := by
  have hγpos : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hsq : (Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ)) ^ 2 <
      |u - s| ^ 2 := pow_lt_pow_left₀ hs (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sq_abs] at hsq
  have hmul := mul_lt_mul_of_pos_left hsq (show 0 < 2 * ρ * ((p + pInfVal) / (γ - 1)) by positivity)
  have hlhs : 2 * ρ * ((p + pInfVal) / (γ - 1)) *
      ((γ - 1) / (2 * γ) * (γ * (p + pInfVal) / ρ)) = (p + pInfVal) ^ 2 := by
    field_simp [hρ.ne', hγpos.ne', hγ1.ne']
  rw [hllcDiscriminant_def]; linarith

/-- Negative discriminant criterion for the left wave speed (`main.tex:1485`). -/
theorem hllcDiscriminant_neg_of_lt {ρ p pInfVal γ u s : ℝ}
    (hρ : 0 < ρ) (hpp : 0 < p + pInfVal) (hγ : 1 < γ)
    (hs : s < u - Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ)) :
    hllcDiscriminant ρ p pInfVal γ u s < 0 :=
  hllcDiscriminant_neg_of_abs_gt hρ hpp hγ <| by
    have h0 : 0 ≤ Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ) := by positivity
    rw [abs_of_pos (by linarith)]; linarith

/-- Negative discriminant criterion for the right wave speed (`main.tex:1485`). -/
theorem hllcDiscriminant_neg_of_gt {ρ p pInfVal γ u s : ℝ}
    (hρ : 0 < ρ) (hpp : 0 < p + pInfVal) (hγ : 1 < γ)
    (hs : u + Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ) < s) :
    hllcDiscriminant ρ p pInfVal γ u s < 0 :=
  hllcDiscriminant_neg_of_abs_gt hρ hpp hγ <| by
    have h0 : 0 ≤ Real.sqrt ((γ - 1) / (2 * γ)) * Real.sqrt (γ * (p + pInfVal) / ρ) := by positivity
    rw [abs_of_neg (by linarith)]; linarith

private lemma star_internalEnergy_gt_pInf {ρ p pInfVal γ Δs δ σ e0 : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hΔ : 0 < Δs) (hδ : 0 < δ) (hδ_eq : δ = Δs - σ)
    (he0 : ρ * e0 = (p + pInfVal) / (γ - 1) + pInfVal)
    (hdisc : (p + pInfVal) ^ 2 - 2 * ρ * Δs ^ 2 * ((p + pInfVal) / (γ - 1)) < 0) :
    pInfVal < ((Δs / δ) * ρ) * (e0 + σ * (σ / 2 + p / (ρ * Δs))) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hquad : δ * (((Δs / δ) * ρ) * (e0 + σ * (σ / 2 + p / (ρ * Δs))) - pInfVal) =
      (Δs * ρ / 2) * σ ^ 2 + (p + pInfVal) * σ + Δs * ((p + pInfVal) / (γ - 1)) := by
    have he0' : e0 = ((p + pInfVal) / (γ - 1) + pInfVal) / ρ := by
      rw [← he0, mul_div_cancel_left₀ _ hρ.ne']
    rw [he0', hδ_eq]; have hsub : Δs - σ ≠ 0 := hδ_eq ▸ hδ.ne'
    field_simp [hsub, hρ.ne', hΔ.ne', hγ1]; ring
  set a := Δs * ρ / 2; set b := p + pInfVal; set c := Δs * ((p + pInfVal) / (γ - 1))
  have ha : 0 < a := by positivity
  have h4ac : b ^ 2 - 4 * a * c < 0 := by dsimp only [a, b, c]; linarith
  have hpos : 0 < a * σ ^ 2 + b * σ + c := by
    nlinarith [sq_nonneg (2 * a * σ + b),
      show 4 * a * (a * σ ^ 2 + b * σ + c) = (2 * a * σ + b) ^ 2 - (b ^ 2 - 4 * a * c) by ring]
  rw [← hquad] at hpos; linarith [(mul_pos_iff_of_pos_left hδ).mp hpos]

private lemma internalEnergy_eq_gamma_pInf {d : ℕ} {u : Fin (d + 4) → ℝ} (hu : Admissible u) :
    density u * specificInternalEnergy u = (pressure u + pInf u) / (gamma u - 1) + pInf u := by
  rw [specificInternalEnergy_def, mul_div_cancel₀ _ hu.density_ne_zero, gamma_sub_one,
    div_inv_eq_mul, pressure_add_pInf_eq hu.gammaParam_ne_zero hu.gammaParam_add_one_pos.ne',
    div_mul_cancel₀ _ hu.gammaParam_ne_zero]; ring

/-- Admissibility of the left HLLC star state `u^\star_L ∈ Ω_GM` for general wave speeds. -/
theorem hllcStarStateLeft_admissible_of_speeds {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (hsLu : sL < normalVel uL n) (hsLs : sL < hllcStarSpeed uL uR n sL sR)
    (hdisc : hllcDiscriminant (density uL) (pressure uL) (pInf uL)
      (gamma uL) (normalVel uL n) sL < 0) :
    Admissible (hllcStarStateLeft uL uR n sL sR) := by
  have hρStar := density_hllcStarStateLeft_pos huL.density_pos n hsLu hsLs
  refine admissible_iff.2 ⟨hρStar, ?_, by simpa using huL.gammaParam_pos,
    by simpa using huL.piParam_nonneg⟩
  have heStar := specificInternalEnergy_hllcStarStateLeft huL.density_pos hn hsLu hsLs
  dsimp only at heStar
  have hρe : internalEnergyDensity (hllcStarStateLeft uL uR n sL sR) =
      ((normalVel uL n - sL) / (hllcStarSpeed uL uR n sL sR - sL) * density uL) *
        (specificInternalEnergy uL + (normalVel uL n - hllcStarSpeed uL uR n sL sR) *
          ((normalVel uL n - hllcStarSpeed uL uR n sL sR) / 2 +
            pressure uL / (density uL * (normalVel uL n - sL)))) := by
    rw [← mul_div_cancel₀ (internalEnergyDensity _) hρStar.ne', ← specificInternalEnergy_def,
      heStar, density_hllcStarStateLeft, hllcMassFluxLeft_def]; congr 1; ring
  rw [show pInf (hllcStarStateLeft uL uR n sL sR) = pInf uL by simp [pInf_def, pInfOfParams_def],
    hρe]
  exact star_internalEnergy_gt_pInf huL.density_pos huL.gamma_gt_one (sub_pos.mpr hsLu)
    (sub_pos.mpr hsLs) (by ring) (internalEnergy_eq_gamma_pInf huL)
    (by rw [hllcDiscriminant_def] at hdisc; exact hdisc)

/-- Admissibility of the right HLLC star state `u^\star_R ∈ Ω_GM` for general wave speeds. -/
theorem hllcStarStateRight_admissible_of_speeds {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huR : Admissible uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {sL sR : ℝ}
    (huRs : normalVel uR n < sR) (hssR : hllcStarSpeed uL uR n sL sR < sR)
    (hdisc : hllcDiscriminant (density uR) (pressure uR) (pInf uR)
      (gamma uR) (normalVel uR n) sR < 0) :
    Admissible (hllcStarStateRight uL uR n sL sR) := by
  have hρStar := density_hllcStarStateRight_pos huR.density_pos n huRs hssR
  refine admissible_iff.2 ⟨hρStar, ?_, by simpa using huR.gammaParam_pos,
    by simpa using huR.piParam_nonneg⟩
  have heStar := specificInternalEnergy_hllcStarStateRight huR.density_pos hn huRs hssR
  dsimp only at heStar
  have hρe : internalEnergyDensity (hllcStarStateRight uL uR n sL sR) =
      ((sR - normalVel uR n) / (sR - hllcStarSpeed uL uR n sL sR) * density uR) *
        (specificInternalEnergy uR + (hllcStarSpeed uL uR n sL sR - normalVel uR n) *
          ((hllcStarSpeed uL uR n sL sR - normalVel uR n) / 2 +
            pressure uR / (density uR * (sR - normalVel uR n)))) := by
    rw [← mul_div_cancel₀ (internalEnergyDensity _) hρStar.ne', ← specificInternalEnergy_def,
      heStar, density_hllcStarStateRight, hllcMassFluxRight_def]
  rw [show pInf (hllcStarStateRight uL uR n sL sR) = pInf uR by simp [pInf_def, pInfOfParams_def],
    hρe]
  exact star_internalEnergy_gt_pInf huR.density_pos huR.gamma_gt_one (sub_pos.mpr huRs)
    (sub_pos.mpr hssR) (by ring) (internalEnergy_eq_gamma_pInf huR)
    (by rw [hllcDiscriminant_def] at hdisc
        have : (sR - normalVel uR n) ^ 2 = (normalVel uR n - sR) ^ 2 := by ring
        linarith)

/-- Unconditional admissibility of the left HLLC star state `u^\star_L ∈ Ω_GM`. -/
theorem hllcStarStateLeft_admissible {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    Admissible (hllcStarStateLeft uL uR n
      (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n)) := by
  have hlt := hllcWaveSpeedLeft_lt_sub_soundSpeed_factor huL huR n
  rw [soundSpeed_eq_sqrt_pressure huL.gammaParam_ne_zero huL.gammaParam_add_one_pos.ne'] at hlt
  exact hllcStarStateLeft_admissible_of_speeds huL hn
    (by linarith [hllcWaveSpeedLeft_le_minWaveSpeed huL huR n, huL.soundSpeed_pos])
    (hllcStarSpeed_interlacing huL huR n).1
    (hllcDiscriminant_neg_of_lt huL.density_pos huL.pressure_add_pInf_pos huL.gamma_gt_one hlt)

/-- Unconditional admissibility of the right HLLC star state `u^\star_R ∈ Ω_GM`. -/
theorem hllcStarStateRight_admissible {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    Admissible (hllcStarStateRight uL uR n
      (hllcWaveSpeedLeft uL uR n) (hllcWaveSpeedRight uL uR n)) := by
  have hgt := add_soundSpeed_factor_lt_hllcWaveSpeedRight huL huR n
  rw [soundSpeed_eq_sqrt_pressure huR.gammaParam_ne_zero huR.gammaParam_add_one_pos.ne'] at hgt
  exact hllcStarStateRight_admissible_of_speeds huR hn
    (by linarith [maxWaveSpeed_le_hllcWaveSpeedRight huL huR n, huR.soundSpeed_pos])
    (hllcStarSpeed_interlacing huL huR n).2
    (hllcDiscriminant_neg_of_gt huR.density_pos huR.pressure_add_pInf_pos huR.gamma_gt_one hgt)

/-! ### Section 5.3.3: EOS Maximum Principles, Repaired Admissibility, and Counterexample -/

private lemma eos_dHLLCMinusOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    gammaParam (dHLLCMinusOfSpeeds uL uR n sL sR) =
        min (hllcStarSpeed uL uR n sL sR) 0 * (gammaParam uR - gammaParam uL) ∧
      piParam (dHLLCMinusOfSpeeds uL uR n sL sR) =
        min (hllcStarSpeed uL uR n sL sR) 0 * (piParam uR - piParam uL) := by
  rw [dHLLCMinusOfSpeeds_def]; dsimp only; rw [hllcFluxStarRight_def]
  split_ifs with h1 h2
  · rw [min_eq_right (lt_trans h1 hsLs).le]; simp
  · rw [min_eq_right h2.le]; simp
  · push Not at h2; rw [min_eq_left h2]; simp [gammaParam_physFluxDot, piParam_physFluxDot]
  · push Not at h2; rw [min_eq_left h2]; simp [gammaParam_physFluxDot, piParam_physFluxDot]

private lemma eos_dHLLCPlusOfSpeeds {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    {sL sR : ℝ} (hsLs : sL < hllcStarSpeed uL uR n sL sR) :
    gammaParam (dHLLCPlusOfSpeeds uL uR n sL sR) =
        max (hllcStarSpeed uL uR n sL sR) 0 * (gammaParam uR - gammaParam uL) ∧
      piParam (dHLLCPlusOfSpeeds uL uR n sL sR) =
        max (hllcStarSpeed uL uR n sL sR) 0 * (piParam uR - piParam uL) := by
  rw [dHLLCPlusOfSpeeds_def]; dsimp only; rw [hllcFluxStarLeft_def]
  split_ifs with h1 h2
  · rw [max_eq_left (lt_trans h1 hsLs).le]; simp [gammaParam_physFluxDot, piParam_physFluxDot]
  · rw [max_eq_left h2.le]; simp [gammaParam_physFluxDot, piParam_physFluxDot]
  · push Not at h2; rw [max_eq_right h2]; simp
  · push Not at h2; rw [max_eq_right h2]; simp

/-- Explicit three-point convex-combination formula for `Γ` and `Π` (eq. (84)). -/
theorem hllcThreePointUpdate_eos_formula {d : ℕ} (dt h : ℝ)
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    (n : Fin d → ℝ) :
    let sStar₁ := hllcStarSpeed uL uC n (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)
    let sStar₂ := hllcStarSpeed uC uR n (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)
    let uNew := hllcThreePointUpdate dt h uL uC uR n
    gammaParam uNew =
      (1 - (dt / h) * (max sStar₁ 0 - min sStar₂ 0)) * gammaParam uC -
        (dt / h) * min sStar₂ 0 * gammaParam uR + (dt / h) * max sStar₁ 0 * gammaParam uL ∧
    piParam uNew =
      (1 - (dt / h) * (max sStar₁ 0 - min sStar₂ 0)) * piParam uC -
        (dt / h) * min sStar₂ 0 * piParam uR + (dt / h) * max sStar₁ 0 * piParam uL := by
  dsimp only
  have hM := eos_dHLLCMinusOfSpeeds uC uR n (hllcStarSpeed_interlacing huC huR n).1
  have hP := eos_dHLLCPlusOfSpeeds uL uC n (hllcStarSpeed_interlacing huL huC n).1
  rw [hllcThreePointUpdate_def, threePointUpdate_def, dHLLCMinus_def, dHLLCPlus_def]
  exact ⟨by simp only [gammaParam_sub, gammaParam_smul, gammaParam_add, hM.1, hP.1]; ring,
    by simp only [piParam_sub, piParam_smul, piParam_add, hM.2, hP.2]; ring⟩

private lemma convex3_bounds {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    min (min x y) z ≤ a * x + b * y + c * z ∧ a * x + b * y + c * z ≤ max (max x y) z := by
  set m := min (min x y) z; set M := max (max x y) z
  have h1 := mul_le_mul_of_nonneg_left (le_trans (min_le_left _ z) (min_le_left x y) : m ≤ x) ha
  have h2 := mul_le_mul_of_nonneg_left (le_trans (min_le_left _ z) (min_le_right x y) : m ≤ y) hb
  have h3 := mul_le_mul_of_nonneg_left (min_le_right (min x y) z : m ≤ z) hc
  have h4 := mul_le_mul_of_nonneg_left (le_trans (le_max_left x y) (le_max_left _ z) : x ≤ M) ha
  have h5 := mul_le_mul_of_nonneg_left (le_trans (le_max_right x y) (le_max_left _ z) : y ≤ M) hb
  have h6 := mul_le_mul_of_nonneg_left (le_max_right (max x y) z : z ≤ M) hc
  exact ⟨by linarith [show (a + b + c) * m = m by rw [hsum, one_mul]],
    by linarith [show (a + b + c) * M = M by rw [hsum, one_mul]]⟩

/-- Discrete maximum principles for `Γ` and `Π` under half-CFL on the contact wave speeds
(eq. (84), `main.tex:1490`). -/
theorem hllcThreePointUpdate_eos_bounds {d : ℕ} {dt h : ℝ}
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    (n : Fin d → ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : (dt / h) * max
      |hllcStarSpeed uL uC n (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)|
      |hllcStarSpeed uC uR n (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)| ≤ 1 / 2) :
    let uNew := hllcThreePointUpdate dt h uL uC uR n
    min (min (gammaParam uL) (gammaParam uC)) (gammaParam uR) ≤ gammaParam uNew ∧
      gammaParam uNew ≤ max (max (gammaParam uL) (gammaParam uC)) (gammaParam uR) ∧
    min (min (piParam uL) (piParam uC)) (piParam uR) ≤ piParam uNew ∧
      piParam uNew ≤ max (max (piParam uL) (piParam uC)) (piParam uR) := by
  dsimp only
  set sStar₁ := hllcStarSpeed uL uC n (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)
  set sStar₂ := hllcStarSpeed uC uR n (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)
  set a := (dt / h) * max sStar₁ 0; set c := -((dt / h) * min sStar₂ 0); set b := 1 - a - c
  have hlam : 0 ≤ dt / h := div_nonneg hdt hh.le
  have ha : 0 ≤ a := mul_nonneg hlam (le_max_right _ _)
  have hc : 0 ≤ c := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (min_le_right _ _))
  have ha_le : a ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left
    (le_trans (max_le (le_abs_self _) (abs_nonneg _)) (le_max_left _ _)) hlam) hcfl
  have hc_le : c ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_min (neg_abs_le sStar₂) (neg_nonpos.mpr (abs_nonneg sStar₂))) hlam
    linarith [le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam) hcfl]
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hsum : a + b + c = 1 := by dsimp only [b]; ring
  have heos := hllcThreePointUpdate_eos_formula dt h huL huC huR n; dsimp only at heos
  have hΓ := convex3_bounds ha hb hc hsum (x := gammaParam uL) (y := gammaParam uC)
    (z := gammaParam uR)
  have hPi := convex3_bounds ha hb hc hsum (x := piParam uL) (y := piParam uC) (z := piParam uR)
  rw [show gammaParam (hllcThreePointUpdate dt h uL uC uR n) =
      a * gammaParam uL + b * gammaParam uC + c * gammaParam uR by rw [heos.1]; ring,
    show piParam (hllcThreePointUpdate dt h uL uC uR n) =
      a * piParam uL + b * piParam uC + c * piParam uR by rw [heos.2]; ring]
  exact ⟨hΓ.1, hΓ.2, hPi.1, hPi.2⟩

private lemma abs_le_max_of_between {a x b : ℝ} (h1 : a < x) (h2 : x < b) :
    |x| ≤ max |a| |b| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private lemma convexComb_fin_internalEnergy {d : ℕ} {M : ℝ} :
    ∀ {n : ℕ} {w : Fin n → ℝ} {u : Fin n → (Fin (d + 4) → ℝ)},
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (∀ i, 0 < density (u i)) → (∀ i, M < internalEnergyDensity (u i)) →
      0 < density (∑ i, w i • u i) ∧ M < internalEnergyDensity (∑ i, w i • u i)
  | 0, _, _, _, hsum, _, _ => by simp at hsum
  | n + 1, w, u, hw, hsum, hρ, he => by
    rw [Fin.sum_univ_succ] at hsum ⊢
    set s := ∑ i : Fin n, w i.succ
    rcases (Finset.sum_nonneg fun i _ => hw i.succ : 0 ≤ s).eq_or_lt with hs0 | hs_pos
    · have hzero : ∀ i : Fin n, w i.succ = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j.succ).mp hs0.symm i (Finset.mem_univ i)
      have hw0 : w 0 = 1 := by linarith
      simp [hzero, hw0, hρ 0, he 0]
    · have ih := convexComb_fin_internalEnergy (n := n)
        (w := fun i => w i.succ / s) (u := fun i => u i.succ)
        (fun i => div_nonneg (hw i.succ) hs_pos.le)
        (by rw [← Finset.sum_div, div_self hs_pos.ne'])
        (fun i => hρ i.succ) (fun i => he i.succ)
      set v := ∑ i : Fin n, (w i.succ / s) • u i.succ
      have hv_eq : s • v = ∑ i : Fin n, w i.succ • u i.succ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [← hv_eq]
      have hconc := concaveOn_internalEnergyDensity d
      have hle := hconc.2 (hρ 0) ih.1 (hw 0) hs_pos.le hsum
      simp only [smul_eq_mul] at hle
      have hlt : M < w 0 * internalEnergyDensity (u 0) + s * internalEnergyDensity v := by
        rcases (hw 0).eq_or_lt with h0 | h0pos
        · rw [← h0, zero_add] at hsum; rw [← h0, hsum]; linarith [ih.2]
        · linarith [mul_lt_mul_of_pos_left (he 0) h0pos, mul_lt_mul_of_pos_left ih.2 hs_pos,
            show (w 0 + s) * M = M by rw [hsum, one_mul]]
      exact ⟨hconc.1 (hρ 0) ih.1 (hw 0) hs_pos.le hsum, lt_of_lt_of_le hlt hle⟩

private lemma convexComb7_internalEnergy {d : ℕ} {M : ℝ}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin (d + 4) → ℝ} {w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hw₅ : 0 ≤ w₅) (hw₆ : 0 ≤ w₆) (hw₇ : 0 ≤ w₇)
    (hsum : w₁ + w₂ + w₃ + w₄ + w₅ + w₆ + w₇ = 1)
    (hρ₁ : 0 < density u₁) (hρ₂ : 0 < density u₂) (hρ₃ : 0 < density u₃) (hρ₄ : 0 < density u₄)
    (hρ₅ : 0 < density u₅) (hρ₆ : 0 < density u₆) (hρ₇ : 0 < density u₇)
    (he₁ : M < internalEnergyDensity u₁) (he₂ : M < internalEnergyDensity u₂)
    (he₃ : M < internalEnergyDensity u₃) (he₄ : M < internalEnergyDensity u₄)
    (he₅ : M < internalEnergyDensity u₅) (he₆ : M < internalEnergyDensity u₆)
    (he₇ : M < internalEnergyDensity u₇) :
    0 < density (w₁ • u₁ + w₂ • u₂ + w₃ • u₃ + w₄ • u₄ + w₅ • u₅ + w₆ • u₆ + w₇ • u₇) ∧
      M < internalEnergyDensity
        (w₁ • u₁ + w₂ • u₂ + w₃ • u₃ + w₄ • u₄ + w₅ • u₅ + w₆ • u₆ + w₇ • u₇) := by
  let w : Fin 7 → ℝ := ![w₁, w₂, w₃, w₄, w₅, w₆, w₇]
  let u : Fin 7 → (Fin (d + 4) → ℝ) := ![u₁, u₂, u₃, u₄, u₅, u₆, u₇]
  have hvec : (∑ i : Fin 7, w i • u i) =
      w₁ • u₁ + w₂ • u₂ + w₃ • u₃ + w₄ • u₄ + w₅ • u₅ + w₆ • u₆ + w₇ • u₇ := by
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      w, u, Matrix.cons_val_zero, Matrix.cons_val_succ]; abel
  rw [← hvec]
  exact convexComb_fin_internalEnergy (w := w) (u := u) (fun i => by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_succ, w]; linarith) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)

/-- Pure-phase admissibility of the HLLC three-point update under half-CFL. -/
theorem hllcThreePointUpdate_admissible_purePhase {d : ℕ} {dt h : ℝ}
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    (hΓL : gammaParam uL = gammaParam uC) (hΓR : gammaParam uC = gammaParam uR)
    (hPiL : piParam uL = piParam uC) (hPiR : piParam uC = piParam uR)
    (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : (dt / h) *
      max (max |hllcWaveSpeedLeft uL uC n| |hllcWaveSpeedRight uL uC n|)
        (max |hllcWaveSpeedLeft uC uR n| |hllcWaveSpeedRight uC uR n|) ≤ 1 / 2) :
    Admissible (hllcThreePointUpdate dt h uL uC uR n) := by
  have hpure := hllcThreePointUpdate_purePhase dt h hΓL hΓR hPiL hPiR n
  have hS1L := hllcStarStateLeft_admissible huL huC hn
  have hS1R := hllcStarStateRight_admissible huL huC hn
  have hS2L := hllcStarStateLeft_admissible huC huR hn
  have hS2R := hllcStarStateRight_admissible huC huR hn
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₇, hsum, heq⟩ :=
    hllcThreePointUpdate_eq_convexComb huL huC huR n hdt hh hcfl
  have hcomb := convexComb7_internalEnergy hw₁ hw₂ hw₃ hw₄ hw₅ hw₆ hw₇ hsum
    huL.density_pos hS1L.density_pos hS1R.density_pos huC.density_pos
    hS2L.density_pos hS2R.density_pos huR.density_pos
    (by simpa [pInf_def, pInfOfParams_def, hΓL, hPiL] using huL.pInf_lt_internalEnergyDensity)
    (by simpa [pInf_def, pInfOfParams_def, hΓL, hPiL] using hS1L.pInf_lt_internalEnergyDensity)
    (by simpa [pInf_def, pInfOfParams_def] using hS1R.pInf_lt_internalEnergyDensity)
    huC.pInf_lt_internalEnergyDensity
    (by simpa [pInf_def, pInfOfParams_def] using hS2L.pInf_lt_internalEnergyDensity)
    (by simpa [pInf_def, pInfOfParams_def, hΓR, hPiR] using hS2R.pInf_lt_internalEnergyDensity)
    (by simpa [pInf_def, pInfOfParams_def, hΓR, hPiR] using huR.pInf_lt_internalEnergyDensity)
  rw [← heq] at hcomb
  exact admissible_iff.2 ⟨hcomb.1,
    by simpa [pInf_def, pInfOfParams_def, hpure.1, hpure.2] using hcomb.2,
    by rw [hpure.1]; exact huC.gammaParam_pos, by rw [hpure.2]; exact huC.piParam_nonneg⟩

/-- Repaired multicomponent admissibility of the HLLC three-point update under a uniform upper
bound `MPi / (mΓ + 1) < internalEnergyDensity ·` on all input and intermediate star states
(`0 < mΓ`, `0 ≤ mPi`) together with half-CFL. -/
theorem hllcThreePointUpdate_admissible_of_upper_pInf {d : ℕ} {dt h mΓ MΓ mPi MPi : ℝ}
    {uL uC uR : Fin (d + 4) → ℝ} (huL : Admissible uL) (huC : Admissible uC) (huR : Admissible uR)
    {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) (hmΓ : 0 < mΓ) (hmPi : 0 ≤ mPi)
    (hΓL : mΓ ≤ gammaParam uL ∧ gammaParam uL ≤ MΓ)
    (hΓC : mΓ ≤ gammaParam uC ∧ gammaParam uC ≤ MΓ)
    (hΓR : mΓ ≤ gammaParam uR ∧ gammaParam uR ≤ MΓ)
    (hPiL : mPi ≤ piParam uL ∧ piParam uL ≤ MPi)
    (hPiC : mPi ≤ piParam uC ∧ piParam uC ≤ MPi)
    (hPiR : mPi ≤ piParam uR ∧ piParam uR ≤ MPi)
    (heL : MPi / (mΓ + 1) < internalEnergyDensity uL)
    (heC : MPi / (mΓ + 1) < internalEnergyDensity uC)
    (heR : MPi / (mΓ + 1) < internalEnergyDensity uR)
    (heS1L : MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateLeft uL uC n
      (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)))
    (heS1R : MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateRight uL uC n
      (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)))
    (heS2L : MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateLeft uC uR n
      (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)))
    (heS2R : MPi / (mΓ + 1) < internalEnergyDensity (hllcStarStateRight uC uR n
      (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)))
    (hdt : 0 ≤ dt) (hh : 0 < h)
    (hcfl : (dt / h) *
      max (max |hllcWaveSpeedLeft uL uC n| |hllcWaveSpeedRight uL uC n|)
        (max |hllcWaveSpeedLeft uC uR n| |hllcWaveSpeedRight uC uR n|) ≤ 1 / 2) :
    Admissible (hllcThreePointUpdate dt h uL uC uR n) := by
  have hint₁ := hllcStarSpeed_interlacing huL huC n
  have hint₂ := hllcStarSpeed_interlacing huC huR n
  have heos := hllcThreePointUpdate_eos_bounds huL huC huR n hdt hh <|
    le_trans (mul_le_mul_of_nonneg_left (max_le_max (abs_le_max_of_between hint₁.1 hint₁.2)
      (abs_le_max_of_between hint₂.1 hint₂.2)) (div_nonneg hdt hh.le)) hcfl
  dsimp only at heos
  have hΓlo : mΓ ≤ gammaParam (hllcThreePointUpdate dt h uL uC uR n) :=
    le_trans (le_min (le_min hΓL.1 hΓC.1) hΓR.1) heos.1
  have hPilo : mPi ≤ piParam (hllcThreePointUpdate dt h uL uC uR n) :=
    le_trans (le_min (le_min hPiL.1 hPiC.1) hPiR.1) heos.2.2.1
  have hPihi : piParam (hllcThreePointUpdate dt h uL uC uR n) ≤ MPi :=
    le_trans heos.2.2.2 (max_le (max_le hPiL.2 hPiC.2) hPiR.2)
  have hpInf_le : pInf (hllcThreePointUpdate dt h uL uC uR n) ≤ MPi / (mΓ + 1) := by
    rw [pInf_def, pInfOfParams_def]
    exact le_trans (div_le_div_of_nonneg_right hPihi (by linarith))
      (div_le_div_of_nonneg_left (le_trans hmPi (le_trans hPiL.1 hPiL.2)) (by linarith)
        (by linarith))
  have hS1L := hllcStarStateLeft_admissible huL huC hn
  have hS1R := hllcStarStateRight_admissible huL huC hn
  have hS2L := hllcStarStateLeft_admissible huC huR hn
  have hS2R := hllcStarStateRight_admissible huC huR hn
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₇, hsum, heq⟩ :=
    hllcThreePointUpdate_eq_convexComb huL huC huR n hdt hh hcfl
  have hcomb := convexComb7_internalEnergy hw₁ hw₂ hw₃ hw₄ hw₅ hw₆ hw₇ hsum
    huL.density_pos hS1L.density_pos hS1R.density_pos huC.density_pos
    hS2L.density_pos hS2R.density_pos huR.density_pos heL heS1L heS1R heC heS2L heS2R heR
  rw [← heq] at hcomb
  exact admissible_iff.2 ⟨hcomb.1, lt_of_le_of_lt hpInf_le hcomb.2,
    lt_of_lt_of_le hmΓ hΓlo, le_trans hmPi hPilo⟩

/-- Concrete disproof of unconditional multicomponent positivity for the three-point HLLC scheme
(Section 5.3.3, `main.tex:1467–1493`): all inputs and star states lie in `Ω_GM` and half-CFL holds
(`21/44 ≤ 1/2`), yet the updated state violates `p_∞ < ρe`. -/
theorem not_threePoint_admissible_multicomp :
    ∃ (dt h : ℝ) (uL uC uR : Fin 5 → ℝ) (n : Fin 1 → ℝ),
      0 < dt ∧ 0 < h ∧ n ⬝ᵥ n = 1 ∧
      uL ∈ admissibleSet 1 ∧ uC ∈ admissibleSet 1 ∧ uR ∈ admissibleSet 1 ∧
      Admissible (hllcStarStateLeft uL uC n
        (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)) ∧
      Admissible (hllcStarStateRight uL uC n
        (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n)) ∧
      Admissible (hllcStarStateLeft uC uR n
        (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)) ∧
      Admissible (hllcStarStateRight uC uR n
        (hllcWaveSpeedLeft uC uR n) (hllcWaveSpeedRight uC uR n)) ∧
      (dt / h) *
        max (max |hllcWaveSpeedLeft uL uC n| |hllcWaveSpeedRight uL uC n|)
          (max |hllcWaveSpeedLeft uC uR n| |hllcWaveSpeedRight uC uR n|) ≤ 1 / 2 ∧
      ¬ Admissible (hllcThreePointUpdate dt h uL uC uR n) := by
  let uL : Fin 5 → ℝ := mkState 1 ![10] (209 / 4 : ℝ) 18 38
  let uC : Fin 5 → ℝ := mkState 1 ![10] (401 / 8 : ℝ) 1 0
  let n : Fin 1 → ℝ := ![1]
  have hn : n ⬝ᵥ n = 1 := by simp [n]
  have huL : Admissible uL := admissible_iff.2 ⟨by simp [uL],
    by simp [uL, pInf_def, pInfOfParams_def, internalEnergyDensity_def]; norm_num,
    by simp [uL], by simp [uL]⟩
  have huC : Admissible uC := admissible_iff.2 ⟨by simp [uC],
    by simp [uC, pInf_def, pInfOfParams_def, internalEnergyDensity_def]; norm_num,
    by simp [uC], by simp [uC]⟩
  have hρL : density uL = 1 := by simp [uL]
  have hρC : density uC = 1 := by simp [uC]
  have hvL : velocity uL = ![10] := by ext i; fin_cases i; simp [uL, velocity_def]
  have hvC : velocity uC = ![10] := by ext i; fin_cases i; simp [uC, velocity_def]
  have hpL : pressure uL = -143 / 72 := by
    simp [pressure_def, internalEnergyDensity_def, uL]; norm_num
  have hpC : pressure uC = 1 / 8 := by simp [pressure_def, internalEnergyDensity_def, uC]; norm_num
  have hgL : gamma uL = 19 / 18 := by simp [gamma_def, gammaOfGamma_def, uL]; norm_num
  have hgC : gamma uC = 2 := by simp [gamma_def, gammaOfGamma_def, uC]; norm_num
  have hpInfL : pInf uL = 2 := by simp [pInf_def, pInfOfParams_def, uL]; norm_num
  have hpInfC : pInf uC = 0 := by simp [pInf_def, pInfOfParams_def, uC]
  have huLn : normalVel uL n = 10 := by simp [normalVel_def, hvL, n]
  have huCn : normalVel uC n = 10 := by simp [normalVel_def, hvC, n]
  have hγm : hllcGammaMax uL uC = 2 := by rw [hllcGammaMax_def, hgL, hgC]; norm_num
  have hcLH₁ : hllcSoundSpeedLeft uL uC = 1 / 6 := by
    rw [hllcSoundSpeedLeft_def, hγm, hpL, hpInfL, hρL,
      show (2 : ℝ) * (-143 / 72 + 2) / 1 = (1 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcRH₁ : hllcSoundSpeedRight uL uC = 1 / 2 := by
    rw [hllcSoundSpeedRight_def, hγm, hpC, hpInfC, hρC,
      show (2 : ℝ) * (1 / 8 + 0) / 1 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcCC : hllcSoundSpeedLeft uC uC = 1 / 2 ∧ hllcSoundSpeedRight uC uC = 1 / 2 := by
    have hsq : Real.sqrt (max (2 : ℝ) 2 * (1 / 8 + 0) / 1) = 1 / 2 := by
      rw [max_self, show (2 : ℝ) * (1 / 8 + 0) / 1 = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact ⟨by rw [hllcSoundSpeedLeft_def, hllcGammaMax_def, hgC, hpC, hpInfC, hρC, hsq],
      by rw [hllcSoundSpeedRight_def, hllcGammaMax_def, hgC, hpC, hpInfC, hρC, hsq]⟩
  have hsL₁ : hllcWaveSpeedLeft uL uC n = 7 / 2 := by
    rw [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def]; dsimp only
    rw [hγm, hcLH₁, hcRH₁, huLn, huCn, hpL, hpC, hρC]; split_ifs <;> norm_num at *
  have hsR₁ : hllcWaveSpeedRight uL uC n = 21 / 2 := by
    rw [hllcWaveSpeedRight_def, hllcTildeSpeeds_def]; dsimp only
    rw [hγm, hcLH₁, hcRH₁, huLn, huCn, hpL, hpC, hρL, hρC]; split_ifs <;> norm_num at *
  have hsL₂ : hllcWaveSpeedLeft uC uC n = 19 / 2 := by
    rw [hllcWaveSpeedLeft_def, hllcTildeSpeeds_def]; dsimp only; rw [hcCC.1, huCn]; norm_num
  have hsR₂ : hllcWaveSpeedRight uC uC n = 21 / 2 := by
    rw [hllcWaveSpeedRight_def, hllcTildeSpeeds_def]; dsimp only; rw [hcCC.2, huCn]; norm_num
  have hsStar₁ : hllcStarSpeed uL uC n
      (hllcWaveSpeedLeft uL uC n) (hllcWaveSpeedRight uL uC n) = 611 / 63 := by
    rw [hllcStarSpeed_def, hllcMassFluxLeft_def, hllcMassFluxRight_def, hsL₁, hsR₁, huLn, huCn,
      hpL, hpC, hρL, hρC]; norm_num
  refine ⟨1, 22, uL, uC, uC, n, by norm_num, by norm_num, hn,
    mem_admissibleSet_iff.mpr huL, mem_admissibleSet_iff.mpr huC, mem_admissibleSet_iff.mpr huC,
    hllcStarStateLeft_admissible huL huC hn, hllcStarStateRight_admissible huL huC hn,
    hllcStarStateLeft_admissible huC huC hn, hllcStarStateRight_admissible huC huC hn,
    by rw [hsL₁, hsR₁, hsL₂, hsR₂]; norm_num, ?_⟩
  intro hadm
  have hlt := hadm.pInf_lt_internalEnergyDensity
  have hP : dHLLCPlus uL uC n = physFluxDot uC n - physFluxDot uL n +
      (611 / 63 : ℝ) • ((gammaParam uC - gammaParam uL) • eGamma 1 +
        (piParam uC - piParam uL) • ePi 1) := by
    rw [dHLLCPlus_def, dHLLCPlusOfSpeeds_def]; dsimp only
    rw [hsStar₁, hsL₁, ite_eq_left_iff.mpr (by norm_num)]
  set uNew := hllcThreePointUpdate 1 22 uL uC uC n
  have huNew : uNew = uC - (1 / 22 : ℝ) • (physFluxDot uC n - physFluxDot uL n +
      (611 / 63 : ℝ) • ((gammaParam uC - gammaParam uL) • eGamma 1 +
        (piParam uC - piParam uL) • ePi 1)) := by
    dsimp only [uNew]
    rw [hllcThreePointUpdate_def, threePointUpdate_def, (dHLLC_consistent huC n).1, zero_add, hP]
  have huNew_mk : uNew = mkState 1 ![1961 / 198] (4963 / 99) (11773 / 1386) (23218 / 1386) := by
    rw [huNew, physFluxDot_apply huL.density_ne_zero, physFluxDot_apply huC.density_ne_zero]
    apply state_ext
    · simp only [density_sub, density_smul, density_add, density_mkState, density_eGamma,
        density_ePi, uL, uC, hvL, hvC, n, dotProduct, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero]; norm_num
    · ext i; fin_cases i
      simp only [momentum_sub, momentum_smul, momentum_add, momentum_mkState, momentum_eGamma,
        momentum_ePi, uL, uC, hvL, hvC, hpL, hpC, n, dotProduct, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero]; norm_num
    · simp only [totalEnergy_sub, totalEnergy_smul, totalEnergy_add, totalEnergy_mkState,
        totalEnergy_eGamma, totalEnergy_ePi, uL, uC, hvL, hvC, hpL, hpC, n, dotProduct,
        Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]; norm_num
    · simp only [gammaParam_sub, gammaParam_smul, gammaParam_add, gammaParam_mkState,
        gammaParam_eGamma, gammaParam_ePi, uL, uC]; norm_num
    · simp only [piParam_sub, piParam_smul, piParam_add, piParam_mkState,
        piParam_eGamma, piParam_ePi, uL, uC]; norm_num
  rw [huNew_mk, pInf_def, pInfOfParams_def, internalEnergyDensity_def, Fin.sum_univ_one] at hlt
  simp only [density_mkState, momentum_mkState, totalEnergy_mkState, gammaParam_mkState,
    piParam_mkState, Fin.isValue, Matrix.cons_val_zero] at hlt
  norm_num at hlt

end

end Papers.arxiv_2203_11184
