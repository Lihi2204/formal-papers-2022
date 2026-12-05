module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14596.Stability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order MUSCL-FSLP Intended-Domain Witness and Positivity Counterexamples

Companion witness module to `Papers.«arxiv-2203.14596».Stability` providing a concrete
non-degenerate ideal-gas ($\gamma = 5/3$) realization for second-order conservative MUSCL-FSLP
admissibility together with compiling counterexamples refuting primitive-variable minmod MUSCL
positivity under the half-CFL condition and showing that componentwise conservative minmod can
reconstruct non-admissible traces without an explicit trace-admissibility guard.

## Main declarations

* `Papers.«arxiv-2203.14596».musclFslpStep_admissible_intended_domain_witness`: non-degenerate
  ideal-gas ($\gamma = 5/3$) second-order MUSCL realization (`Uminus ≠ Uplus`) with non-constant
  velocity, pressure, and gravitational potential and $\theta = 1/2$ satisfying every hypothesis of
  `musclFslpStep_admissible` simultaneously under the half-CFL condition.
* `Papers.«arxiv-2203.14596».not_primMusclFslpStep_admissible_of_half_cfl`: ideal-gas
  ($\gamma = 5/3$) counterexample showing that primitive-variable minmod MUSCL reconstruction
  violates cell-average midpoint conservation and exits `admissibleSet` under all standing
  assumptions and half-CFL variants.
* `Papers.«arxiv-2203.14596».not_musclStateLeft_admissible_of_admissible`: ideal-gas
  counterexample showing that componentwise conservative minmod reconstruction can produce
  non-admissible interface traces from admissible cell averages.

## Source correspondence

Corresponds to `main.tex`, Section 6.2 (`\label{eq:O2}`,
`\label{CFL unsplit 2}`).

## Formalization notes

* Section 6.2 (`\label{eq:O2}`, `\label{CFL unsplit 2}`, lines 1300–1356):
  `not_primMusclFslpStep_admissible_of_half_cfl` and
  `not_musclStateLeft_admissible_of_admissible`.
-/

public section

namespace Papers.arxiv_2203_14596

private lemma idealGas53_sqrt_bounds_muscl :
    (142 / 100 : ℝ) < (11 / 10 : ℝ) * Real.sqrt (5 / 3) ∧
      (11 / 10 : ℝ) * Real.sqrt (5 / 3) < (1421 / 1000 : ℝ) := by
  have hsq : ((11 / 10 : ℝ) * Real.sqrt (5 / 3)) ^ 2 = 121 / 60 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha_pos : 0 < (11 / 10 : ℝ) * Real.sqrt (5 / 3) := by positivity
  constructor <;> nlinarith

/-- Non-degenerate intended-domain witness for `musclFslpStep_admissible`: a monotone ideal-gas
($\gamma = 5/3$) profile with minmod-limited conservative MUSCL reconstruction (`Uminus 0 ≠
Uplus 0`), non-constant velocity, pressure, and gravitational potential, and intermediate
$\theta = 1/2$ satisfies every hypothesis of `musclFslpStep_admissible` simultaneously under the
half-CFL condition (`dt / dx = 1 / 25`), preserving admissibility of `musclFslpStep`. -/
theorem musclFslpStep_admissible_intended_domain_witness :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 / 20 else 1 / 10
    let e0 : ℤ → ℝ := fun j ↦ if j ≤ -1 then 3 / 2 else if j = 0 then 9 / 4 else 3
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, e0 j + u j ^ 2 / 2)
    let Uminus := musclStateLeft U
    let Uplus := musclStateRight U
    let pminus : ℤ → ℝ := fun j ↦ statePressure eos (Uminus j)
    let pplus : ℤ → ℝ := fun j ↦ statePressure eos (Uplus j)
    let φ : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 / 4 else 1 / 2
    let aFace : ℤ → ℝ := fun _ ↦ 4
    let aInt : ℤ → ℝ := fun _ ↦ 4
    let θFace : ℤ → ℝ := fun _ ↦ 1 / 2
    let dt : ℝ := 1 / 25
    let dx : ℝ := 1
    (0 < dt ∧ 0 < dx) ∧
      (Uminus 0 ≠ Uplus 0 ∧ velocity (Uminus 0) ≠ velocity (Uplus 0) ∧
        pminus 0 ≠ pplus 0 ∧ φ (-1) ≠ φ 0 ∧ φ 0 ≠ φ 1) ∧
      (∀ j, (1 / 2 : ℝ) • Uminus j + (1 / 2 : ℝ) • Uplus j = U j) ∧
      (∀ j, Uminus j ∈ admissibleSet) ∧ (∀ j, Uplus j ∈ admissibleSet) ∧
      (∀ k,
        let V := subgridState Uminus Uplus
        let q := subgridScalar pminus pplus
        let ψ := subgridCellConst φ
        let aSub := subgridFaceParam aFace aInt
        (dt / dx) *
          (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
              (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
            (uPos (interfaceVelAt V q ψ aSub k) - uNeg (interfaceVelAt V q ψ aSub (k - 1)))) <
          1 / 2) ∧
      (∀ j, musclFslpStep dt dx U Uminus Uplus pminus pplus φ aFace θFace j ∈ admissibleSet) := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 / 20 else 1 / 10
  let e0 : ℤ → ℝ := fun j ↦ if j ≤ -1 then 3 / 2 else if j = 0 then 9 / 4 else 3
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, e0 j + u j ^ 2 / 2)
  let Uminus := musclStateLeft U
  let Uplus := musclStateRight U
  let pminus : ℤ → ℝ := fun j ↦ statePressure eos (Uminus j)
  let pplus : ℤ → ℝ := fun j ↦ statePressure eos (Uplus j)
  let φ : ℤ → ℝ := fun j ↦ if j ≤ -1 then 0 else if j = 0 then 1 / 4 else 1 / 2
  let aFace : ℤ → ℝ := fun _ ↦ 4
  let aInt : ℤ → ℝ := fun _ ↦ 4
  let θFace : ℤ → ℝ := fun _ ↦ 1 / 2
  let θInt : ℤ → ℝ := fun _ ↦ 1 / 2
  let dt : ℝ := 1 / 25
  let dx : ℝ := 1
  have hU_val : ∀ j : ℤ, U j = if j ≤ -1 then (1, 0, 3 / 2)
      else if j = 0 then (1, 1 / 20, 1801 / 800) else (1, 1 / 10, 601 / 200) := fun j ↦ by
    dsimp [U, u, e0]
    split_ifs <;> norm_num
  have hUm_val : ∀ j : ℤ, Uminus j = if j ≤ -1 then (1, 0, 3 / 2)
      else if j = 0 then (1, 1 / 40, 3001 / 1600) else (1, 1 / 10, 601 / 200) := fun j ↦ by
    dsimp only [Uminus]
    rw [musclStateLeft_def, hU_val (j - 1), hU_val j, hU_val (j + 1)]
    rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
    · have h1 : j - 1 ≤ -1 := by omega
      have h2 : j ≤ -1 := hj_lt.le
      have h3 : j + 1 ≤ -1 := by omega
      simp [h1, h2, h3]
    · simp only [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
        NumericalAnalysis.FiniteVolume.minmod_def]
      norm_num
    · rcases lt_trichotomy j 0 with hj_lt0 | rfl | hj_gt0
      · omega
      · simp only [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
          NumericalAnalysis.FiniteVolume.minmod_def]
        norm_num
      · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj_gt1
        · simp only [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
            NumericalAnalysis.FiniteVolume.minmod_def]
          norm_num
        · have h1 : ¬(j - 1 ≤ -1) := by omega
          have h2 : ¬(j ≤ -1) := by omega
          have h3 : ¬(j + 1 ≤ -1) := by omega
          have h10 : j - 1 ≠ 0 := by omega
          have h20 : j ≠ 0 := by omega
          have h30 : j + 1 ≠ 0 := by omega
          simp [h1, h2, h3, h10, h20, h30]
  have hUp_val : ∀ j : ℤ, Uplus j = if j ≤ -1 then (1, 0, 3 / 2)
      else if j = 0 then (1, 3 / 40, 4203 / 1600) else (1, 1 / 10, 601 / 200) := fun j ↦ by
    dsimp only [Uplus]
    rw [musclStateRight_def, hU_val (j - 1), hU_val j, hU_val (j + 1)]
    rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
    · have h1 : j - 1 ≤ -1 := by omega
      have h2 : j ≤ -1 := hj_lt.le
      have h3 : j + 1 ≤ -1 := by omega
      simp [h1, h2, h3]
    · simp only [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
        NumericalAnalysis.FiniteVolume.minmod_def]
      norm_num
    · rcases lt_trichotomy j 0 with hj_lt0 | rfl | hj_gt0
      · omega
      · simp only [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
          NumericalAnalysis.FiniteVolume.minmod_def]
        norm_num
      · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj_gt1
        · simp only [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
            NumericalAnalysis.FiniteVolume.minmod_def]
          norm_num
        · have h1 : ¬(j - 1 ≤ -1) := by omega
          have h2 : ¬(j ≤ -1) := by omega
          have h3 : ¬(j + 1 ≤ -1) := by omega
          have h10 : j - 1 ≠ 0 := by omega
          have h20 : j ≠ 0 := by omega
          have h30 : j + 1 ≠ 0 := by omega
          simp [h1, h2, h3, h10, h20, h30]
  have hUminus_adm : ∀ j, Uminus j ∈ admissibleSet := fun j ↦ by
    rw [hUm_val j, mem_admissibleSet_iff, internalEnergyDensity_mk]
    split_ifs <;> norm_num
  have hUplus_adm : ∀ j, Uplus j ∈ admissibleSet := fun j ↦ by
    rw [hUp_val j, mem_admissibleSet_iff, internalEnergyDensity_mk]
    split_ifs <;> norm_num
  let V := subgridState Uminus Uplus
  let q := subgridScalar pminus pplus
  let ψ := subgridCellConst φ
  let aSub := subgridFaceParam aFace aInt
  let θSub := subgridFaceParam θFace θInt
  have hV_val : ∀ k : ℤ, V k = if k ≤ -1 then (1, 0, 3 / 2)
      else if k = 0 then (1, 1 / 40, 3001 / 1600)
      else if k = 1 then (1, 3 / 40, 4203 / 1600)
      else (1, 1 / 10, 601 / 200) := fun k ↦ by
    dsimp only [V]
    rw [subgridState_def, hUm_val (k / 2), hUp_val (k / 2)]
    rcases le_or_gt k (-1) with hk_neg | hk_nn
    · have hk2 : k / 2 ≤ -1 := by omega
      simp [hk_neg, hk2]
    · rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have hk2 : ¬(k / 2 ≤ -1) := by omega
          have hk20 : k / 2 ≠ 0 := by omega
          have hkn : ¬(k ≤ -1) := by omega
          simp [hk2, hk20, hkn, hk0, hk1]
  have hψ_val : ∀ k : ℤ, ψ k = if k ≤ -1 then 0 else if k = 0 then 1 / 4
      else if k = 1 then 1 / 4 else 1 / 2 := fun k ↦ by
    dsimp only [ψ]
    rw [subgridCellConst_def]
    dsimp only [φ]
    rcases le_or_gt k (-1) with hk_neg | hk_nn
    · have hk2 : k / 2 ≤ -1 := by omega
      simp [hk_neg, hk2]
    · rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have hk2 : ¬(k / 2 ≤ -1) := by omega
          have hk20 : k / 2 ≠ 0 := by omega
          have hkn : ¬(k ≤ -1) := by omega
          simp [hk2, hk20, hkn, hk0, hk1]
  have hp_ideal : ∀ {m E : ℝ}, 0 < E - m ^ 2 / 2 →
      statePressure eos (1, m, E) = (2 / 3 : ℝ) * (E - m ^ 2 / 2) := fun {m E} he ↦ by
    rw [statePressure_def, stateEntropy_def, specificInternalEnergy_def, internalEnergyDensity_mk]
    have h1 : (1 / (1 : ℝ)) = 1 := by norm_num
    have h2 : (E - m ^ 2 / (2 * 1)) / 1 = E - m ^ 2 / 2 := by ring
    rw [h1, h2]
    change (idealGasEOS (5 / 3) (by norm_num)).pEOS 1
      ((idealGasEOS (5 / 3) (by norm_num)).sEOS 1 (E - m ^ 2 / 2)) = _
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos,
      (idealGasEOS (5 / 3) (by norm_num)).eEOS_sEOS 1 (E - m ^ 2 / 2) one_pos he]
    ring
  have hpminus_val : ∀ j : ℤ, pminus j = if j ≤ -1 then 1
      else if j = 0 then 6001 / 4800 else 2 := fun j ↦ by
    dsimp [pminus]
    rw [hUm_val j]
    split_ifs
    · rw [hp_ideal (by norm_num)]; norm_num
    · rw [hp_ideal (by norm_num)]; norm_num
    · rw [hp_ideal (by norm_num)]; norm_num
  have hpplus_val : ∀ j : ℤ, pplus j = if j ≤ -1 then 1
      else if j = 0 then 2799 / 1600 else 2 := fun j ↦ by
    dsimp [pplus]
    rw [hUp_val j]
    split_ifs
    · rw [hp_ideal (by norm_num)]; norm_num
    · rw [hp_ideal (by norm_num)]; norm_num
    · rw [hp_ideal (by norm_num)]; norm_num
  have hq_val : ∀ k : ℤ, q k = if k ≤ -1 then 1 else if k = 0 then 6001 / 4800
      else if k = 1 then 2799 / 1600 else 2 := fun k ↦ by
    dsimp only [q]
    rw [subgridScalar_def, hpminus_val (k / 2), hpplus_val (k / 2)]
    rcases le_or_gt k (-1) with hk_neg | hk_nn
    · have hk2 : k / 2 ≤ -1 := by omega
      simp [hk_neg, hk2]
    · rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have hk2 : ¬(k / 2 ≤ -1) := by omega
          have hk20 : k / 2 ≠ 0 := by omega
          have hkn : ¬(k ≤ -1) := by omega
          simp [hk2, hk20, hkn, hk0, hk1]
  have haSub_val : ∀ k : ℤ, aSub k = 4 := fun k ↦ by
    dsimp only [aSub]; rw [subgridFaceParam_def]; dsimp only [aFace, aInt]; split_ifs <;> rfl
  have hθSub_val : ∀ k : ℤ, θSub k = 1 / 2 := fun k ↦ by
    dsimp only [θSub]; rw [subgridFaceParam_def]; dsimp only [θFace, θInt]; split_ifs <;> rfl
  have hV_adm : ∀ k, V k ∈ admissibleSet := fun k ↦ by
    dsimp only [V]; rw [subgridState_def]; split_ifs
    · exact hUminus_adm (k / 2)
    · exact hUplus_adm (k / 2)
  have he_V : ∀ k, specificInternalEnergy (V k) =
      if k ≤ -1 then 3 / 2 else if k = 0 then 6001 / 3200
      else if k = 1 then 8397 / 3200 else 3 := fun k ↦ by
    rw [specificInternalEnergy_def, hV_val k]
    split_ifs <;> simp only [internalEnergyDensity_mk] <;> norm_num
  have he_V_pos : ∀ k, 0 < specificInternalEnergy (V k) := fun k ↦ by
    rw [he_V k]; split_ifs <;> norm_num
  have hexp_sV : ∀ k, Real.exp (stateEntropy eos (V k)) = specificInternalEnergy (V k) :=
    fun k ↦ by
      have hV1 : (V k).1 = 1 := by rw [hV_val k]; split_ifs <;> rfl
      have hs : stateEntropy eos (V k) = eos.sEOS 1 (specificInternalEnergy (V k)) := by
        rw [stateEntropy_def, hV1, one_div, inv_one]
      have he := eos.eEOS_sEOS 1 (specificInternalEnergy (V k)) one_pos (he_V_pos k)
      rw [← hs, idealGasEOS_eEOS_apply] at he
      simpa using he
  have htau_val : ∀ k,
      rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) =
          (if k = -1 then 151679 / 153600 else if k = 0 then 152164 / 153600
           else if k = 1 then 151677 / 153600 else 1) ∧
        rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) =
          (if k = -1 then 156481 / 153600 else if k = 0 then 156956 / 153600
           else if k = 1 then 156483 / 153600 else 1) := fun k ↦ by
    simp only [rpTauLStar_def, rpTauRStar_def, rpUStar_def, rpPiJump_def, velocity_def,
      haSub_val, hV_val, hq_val, hψ_val]
    rcases lt_trichotomy k (-1) with hk_lt | rfl | hk_gt
    · have hk0 : k ≤ -1 := hk_lt.le
      have hk1 : k + 1 ≤ -1 := by omega
      have hne1 : k ≠ -1 := hk_lt.ne
      have hne0 : k ≠ 0 := by omega
      have hne1' : k ≠ 1 := by omega
      simp [hk0, hk1, hne1, hne0, hne1']
    · norm_num
    · rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have hk2 : ¬(k ≤ -1) := by omega
          have hk3 : ¬(k + 1 ≤ -1) := by omega
          have hk4 : k + 1 ≠ 0 := by omega
          have hk5 : k + 1 ≠ 1 := by omega
          have hne1 : k ≠ -1 := by omega
          simp [hk2, hk3, hk0, hk1, hk4, hk5, hne1]
  have htau : ∀ k,
      0 < rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
        0 < rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) := fun k ↦ by
    rw [(htau_val k).1, (htau_val k).2]
    split_ifs <;> norm_num
  have hdp_bd : ∀ m : ℤ, ∀ {τ : ℝ}, 19 / 20 ≤ τ →
      -eos.dpdTau τ (stateEntropy eos (V m)) ≤ 16 := by
    intro m τ hτ_lo
    have hdp : -eos.dpdTau τ (stateEntropy eos (V m)) =
        (10 / 9 : ℝ) * specificInternalEnergy (V m) * τ ^ (-8 / 3 : ℝ) := by
      change -((idealGasEOS (5 / 3) (by norm_num)).dpdTau τ (stateEntropy eos (V m))) = _
      rw [idealGasEOS_dpdTau_apply (5 / 3) (by norm_num), hexp_sV m]
      have hexp : -(5 / 3 : ℝ) - 1 = -8 / 3 := by norm_num
      rw [hexp]
      ring
    have hrpow_le : τ ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-3 : ℝ) := by
      have h1 : τ ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-8 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hτ_lo (by norm_num)
      have h2 : (19 / 20 : ℝ) ^ (-8 / 3 : ℝ) ≤ (19 / 20 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      exact le_trans h1 h2
    have hpow3 : (19 / 20 : ℝ) ^ (-3 : ℝ) = (20 / 19 : ℝ) ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hpow3] at hrpow_le
    have he_hi : specificInternalEnergy (V m) ≤ 3 := by
      rw [he_V m]; split_ifs <;> norm_num
    rw [hdp]
    have hmul : (10 / 9 : ℝ) * specificInternalEnergy (V m) * τ ^ (-8 / 3 : ℝ) ≤
        (10 / 9 : ℝ) * 3 * (20 / 19 : ℝ) ^ 3 := by
      gcongr
    linarith [show (10 / 9 : ℝ) * 3 * (20 / 19 : ℝ) ^ 3 ≤ 16 by norm_num]
  have hV1 : ∀ k, (1 / (V k).1 : ℝ) = 1 := fun k ↦ by rw [hV_val k]; split_ifs <;> norm_num
  have hsubL : ∀ k, ∀ τ ∈ Set.uIcc (1 / (V k).1)
      (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
        (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
      -eos.dpdTau τ (stateEntropy eos (V k)) ≤ aSub k ^ 2 := by
    intro k τ hτ_mem
    rw [(htau_val k).1, hV1 k] at hτ_mem
    have hτ_lo : 19 / 20 ≤ τ := by
      split_ifs at hτ_mem
      · rw [Set.uIcc_of_ge (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_of_ge (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_of_ge (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_self, Set.mem_singleton_iff] at hτ_mem; linarith
    rw [haSub_val k, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact hdp_bd k hτ_lo
  have hsubR : ∀ k, ∀ τ ∈ Set.uIcc (1 / (V (k + 1)).1)
      (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
        (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
      -eos.dpdTau τ (stateEntropy eos (V (k + 1))) ≤ aSub k ^ 2 := by
    intro k τ hτ_mem
    rw [(htau_val k).2, hV1 (k + 1)] at hτ_mem
    have hτ_lo : 19 / 20 ≤ τ := by
      split_ifs at hτ_mem
      · rw [Set.uIcc_of_le (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_of_le (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_of_le (by norm_num)] at hτ_mem; linarith [hτ_mem.1]
      · rw [Set.uIcc_self, Set.mem_singleton_iff] at hτ_mem; linarith
    rw [haSub_val k, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact hdp_bd (k + 1) hτ_lo
  have hpEOS_upper : ∀ m : ℤ, ∀ {τ : ℝ}, 19 / 20 ≤ τ → τ ≤ 1 →
      eos.pEOS τ (stateEntropy eos (V m)) ≤
        (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-2 : ℝ) := fun m {τ} hτ_lo hτ_hi ↦ by
    change (idealGasEOS (5 / 3) (by norm_num)).pEOS τ (stateEntropy eos (V m)) ≤ _
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (by linarith),
      idealGasEOS_eEOS_apply, hexp_sV m, show (1 - 5 / 3 : ℝ) = -2 / 3 by norm_num]
    have hrpow : τ ^ (-2 / 3 : ℝ) / τ = τ ^ (-5 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one τ, ← Real.rpow_add (by linarith)]
      congr 1; norm_num
    have hrpow_le : τ ^ (-5 / 3 : ℝ) ≤ τ ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) hτ_hi (by norm_num)
    calc
      (5 / 3 - 1) * (τ ^ (-2 / 3 : ℝ) * specificInternalEnergy (V m)) / τ
        = (2 / 3 : ℝ) * specificInternalEnergy (V m) * (τ ^ (-2 / 3 : ℝ) / τ) := by ring
      _ = (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-5 / 3 : ℝ) := by rw [hrpow]
      _ ≤ (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-2 : ℝ) := by
        gcongr; linarith [he_V_pos m]
  have hpEOS_lower : ∀ m : ℤ, ∀ {τ : ℝ}, 1 ≤ τ →
      (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-2 : ℝ) ≤
        eos.pEOS τ (stateEntropy eos (V m)) := fun m {τ} hτ_lo ↦ by
    change _ ≤ (idealGasEOS (5 / 3) (by norm_num)).pEOS τ (stateEntropy eos (V m))
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ (by linarith),
      idealGasEOS_eEOS_apply, hexp_sV m, show (1 - 5 / 3 : ℝ) = -2 / 3 by norm_num]
    have hrpow : τ ^ (-2 / 3 : ℝ) / τ = τ ^ (-5 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one τ, ← Real.rpow_add (by linarith)]
      congr 1; norm_num
    have hrpow_ge : τ ^ (-2 : ℝ) ≤ τ ^ (-5 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hτ_lo (by norm_num)
    calc
      (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-2 : ℝ)
        ≤ (2 / 3 : ℝ) * specificInternalEnergy (V m) * τ ^ (-5 / 3 : ℝ) := by
          gcongr; linarith [he_V_pos m]
      _ = (2 / 3 : ℝ) * specificInternalEnergy (V m) * (τ ^ (-2 / 3 : ℝ) / τ) := by rw [hrpow]
      _ = (5 / 3 - 1) * (τ ^ (-2 / 3 : ℝ) * specificInternalEnergy (V m)) / τ := by ring
  have hvel_V : ∀ k : ℤ, velocity (V k) = if k ≤ -1 then 0 else if k = 0 then 1 / 40
      else if k = 1 then 3 / 40 else 1 / 10 := fun k ↦ by
    rw [velocity_def, hV_val k]; split_ifs <;> norm_num
  have hpow_neg2 : ∀ {r : ℝ}, 0 < r → r ^ (-2 : ℝ) = r⁻¹ ^ 2 := fun {r} hr ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, inv_pow]
  have hCoL_sub : ∀ k, (1 - θSub k) ^ 2 * (velocity (V (k + 1)) - velocity (V k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
          (stateEntropy eos (V k)) -
        rpPiLStar (velocity (V k)) (q k) (V k).1 (ψ k)
          (velocity (V (k + 1))) (q (k + 1)) (V (k + 1)).1 (ψ (k + 1)) (aSub k)) ^ 2 /
        (2 * aSub k ^ 2) := fun k ↦ by
    rcases eq_or_ne k (-1) with rfl | hk_m1
    · have hLHS : (1 - θSub (-1)) ^ 2 *
          (velocity (V ((-1) + 1)) - velocity (V (-1))) ^ 2 / 8 = 1 / 51200 := by
        rw [show (-1 + 1 : ℤ) = 0 by norm_num, hθSub_val (-1), hvel_V 0, hvel_V (-1)]
        norm_num
      have htauL := (htau_val (-1)).1
      simp only [ite_true] at htauL
      have hpEOS_hi := hpEOS_upper (-1) (τ := 151679 / 153600) (by norm_num) (by norm_num)
      rw [he_V (-1), hpow_neg2 (by norm_num)] at hpEOS_hi
      norm_num at hpEOS_hi
      have hpiL : rpPiLStar (velocity (V (-1))) (q (-1)) (V (-1)).1 (ψ (-1))
          (velocity (V ((-1) + 1))) (q ((-1) + 1)) (V ((-1) + 1)).1 (ψ ((-1) + 1)) (aSub (-1)) =
          11521 / 9600 := by
        simp only [rpPiLStar_def, rpPiStar_def, rpPiJump_def, show (-1 + 1 : ℤ) = 0 by norm_num,
          haSub_val, hV_val, hq_val, hψ_val]
        norm_num
      have hdiff : (1 / 10 : ℝ) ≤
          11521 / 9600 - eos.pEOS (151679 / 153600) (stateEntropy eos (V (-1))) := by linarith
      have hsq : (1 / 10 : ℝ) ^ 2 ≤
          (eos.pEOS (151679 / 153600) (stateEntropy eos (V (-1))) - 11521 / 9600) ^ 2 := by
        nlinarith
      rw [hLHS, htauL, hpiL, haSub_val (-1)]
      linarith
    · rcases eq_or_ne k 1 with rfl | hk_1
      · have hLHS : (1 - θSub 1) ^ 2 *
            (velocity (V (1 + 1)) - velocity (V 1)) ^ 2 / 8 = 1 / 51200 := by
          rw [show (1 + 1 : ℤ) = 2 by norm_num, hθSub_val 1, hvel_V 2, hvel_V 1]
          norm_num
        have htauL := (htau_val 1).1
        simp only [show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
          ite_false, ite_true] at htauL
        have hpEOS_hi := hpEOS_upper 1 (τ := 151677 / 153600) (by norm_num) (by norm_num)
        rw [he_V 1, hpow_neg2 (by norm_num)] at hpEOS_hi
        norm_num at hpEOS_hi
        have hpiL : rpPiLStar (velocity (V 1)) (q 1) (V 1).1 (ψ 1)
            (velocity (V (1 + 1))) (q (1 + 1)) (V (1 + 1)).1 (ψ (1 + 1)) (aSub 1) =
            6239 / 3200 := by
          simp only [rpPiLStar_def, rpPiStar_def, rpPiJump_def,
            show (1 + 1 : ℤ) = 2 by norm_num, haSub_val, hV_val, hq_val, hψ_val]
          norm_num
        have hdiff : (1 / 10 : ℝ) ≤
            6239 / 3200 - eos.pEOS (151677 / 153600) (stateEntropy eos (V 1)) := by linarith
        have hsq : (1 / 10 : ℝ) ^ 2 ≤
            (eos.pEOS (151677 / 153600) (stateEntropy eos (V 1)) - 6239 / 3200) ^ 2 := by
          nlinarith
        rw [hLHS, htauL, hpiL, haSub_val 1]
        linarith
      · rcases eq_or_ne k 0 with rfl | hk_0
        · have hLHS : (1 - θSub 0) ^ 2 *
              (velocity (V (0 + 1)) - velocity (V 0)) ^ 2 / 8 = 1 / 12800 := by
            rw [show (0 + 1 : ℤ) = 1 by norm_num, hθSub_val 0, hvel_V 1, hvel_V 0]
            norm_num
          have htauL := (htau_val 0).1
          simp only [show (0 : ℤ) ≠ -1 by decide, ite_false, ite_true] at htauL
          have hpEOS_hi := hpEOS_upper 0 (τ := 152164 / 153600) (by norm_num) (by norm_num)
          rw [he_V 0, hpow_neg2 (by norm_num)] at hpEOS_hi
          norm_num at hpEOS_hi
          have hpiL : rpPiLStar (velocity (V 0)) (q 0) (V 0).1 (ψ 0)
              (velocity (V (0 + 1))) (q (0 + 1)) (V (0 + 1)).1 (ψ (0 + 1)) (aSub 0) =
              6719 / 4800 := by
            simp only [rpPiLStar_def, rpPiStar_def, rpPiJump_def,
              show (0 + 1 : ℤ) = 1 by norm_num, haSub_val, hV_val, hq_val, hψ_val]
            norm_num
          have hdiff : (1 / 10 : ℝ) ≤
              6719 / 4800 - eos.pEOS (152164 / 153600) (stateEntropy eos (V 0)) := by linarith
          have hsq : (1 / 10 : ℝ) ^ 2 ≤
              (eos.pEOS (152164 / 153600) (stateEntropy eos (V 0)) - 6719 / 4800) ^ 2 := by
            nlinarith
          rw [hLHS, htauL, hpiL, haSub_val 0]
          linarith
        · have hzero : velocity (V (k + 1)) - velocity (V k) = 0 := by
            rw [hvel_V, hvel_V]
            rcases lt_or_gt_of_ne hk_m1 with hk_lt | hk_gt
            · have hk1 : k ≤ -1 := by omega
              have hk2 : k + 1 ≤ -1 := by omega
              simp only [hk1, hk2, ite_true, sub_self]
            · have hk1 : ¬(k ≤ -1) := by omega
              have hk2 : ¬(k + 1 ≤ -1) := by omega
              have hk20 : k + 1 ≠ 0 := by omega
              have hk21 : k + 1 ≠ 1 := by omega
              simp only [hk1, hk2, hk_0, hk_1, hk20, hk21, ite_false, sub_self]
          rw [hzero]; norm_num; positivity
  have hCoR_sub : ∀ k, (1 - θSub k) ^ 2 * (velocity (V (k + 1)) - velocity (V k)) ^ 2 / 8 ≤
      (eos.pEOS (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k))
          (stateEntropy eos (V (k + 1))) -
        rpPiRStar (velocity (V k)) (q k) (V k).1 (ψ k)
          (velocity (V (k + 1))) (q (k + 1)) (V (k + 1)).1 (ψ (k + 1)) (aSub k)) ^ 2 /
        (2 * aSub k ^ 2) := fun k ↦ by
    rcases eq_or_ne k (-1) with rfl | hk_m1
    · have hLHS : (1 - θSub (-1)) ^ 2 *
          (velocity (V ((-1) + 1)) - velocity (V (-1))) ^ 2 / 8 = 1 / 51200 := by
        rw [show (-1 + 1 : ℤ) = 0 by norm_num, hθSub_val (-1), hvel_V 0, hvel_V (-1)]
        norm_num
      have htauR := (htau_val (-1)).2
      simp only [ite_true] at htauR
      have hpEOS_lo := hpEOS_lower 0 (τ := 156481 / 153600) (by norm_num)
      rw [he_V 0, hpow_neg2 (by norm_num)] at hpEOS_lo
      norm_num at hpEOS_lo
      have hpiR : rpPiRStar (velocity (V (-1))) (q (-1)) (V (-1)).1 (ψ (-1))
          (velocity (V ((-1) + 1))) (q ((-1) + 1)) (V ((-1) + 1)).1 (ψ ((-1) + 1)) (aSub (-1)) =
          9121 / 9600 := by
        simp only [rpPiRStar_def, rpPiStar_def, rpPiJump_def, show (-1 + 1 : ℤ) = 0 by norm_num,
          haSub_val, hV_val, hq_val, hψ_val]
        norm_num
      have hdiff : (1 / 10 : ℝ) ≤
          eos.pEOS (156481 / 153600) (stateEntropy eos (V 0)) - 9121 / 9600 := by linarith
      have hsq : (1 / 10 : ℝ) ^ 2 ≤
          (eos.pEOS (156481 / 153600) (stateEntropy eos (V 0)) - 9121 / 9600) ^ 2 := by
        nlinarith
      rw [hLHS, htauR, hpiR, show (-1 + 1 : ℤ) = 0 by norm_num, haSub_val (-1)]
      linarith
    · rcases eq_or_ne k 1 with rfl | hk_1
      · have hLHS : (1 - θSub 1) ^ 2 *
            (velocity (V (1 + 1)) - velocity (V 1)) ^ 2 / 8 = 1 / 51200 := by
          rw [show (1 + 1 : ℤ) = 2 by norm_num, hθSub_val 1, hvel_V 2, hvel_V 1]
          norm_num
        have htauR := (htau_val 1).2
        simp only [show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide,
          ite_false, ite_true] at htauR
        have hpEOS_lo := hpEOS_lower 2 (τ := 156483 / 153600) (by norm_num)
        rw [he_V 2, hpow_neg2 (by norm_num)] at hpEOS_lo
        norm_num at hpEOS_lo
        have hpiR : rpPiRStar (velocity (V 1)) (q 1) (V 1).1 (ψ 1)
            (velocity (V (1 + 1))) (q (1 + 1)) (V (1 + 1)).1 (ψ (1 + 1)) (aSub 1) =
            5439 / 3200 := by
          simp only [rpPiRStar_def, rpPiStar_def, rpPiJump_def,
            show (1 + 1 : ℤ) = 2 by norm_num, haSub_val, hV_val, hq_val, hψ_val]
          norm_num
        have hdiff : (1 / 10 : ℝ) ≤
            eos.pEOS (156483 / 153600) (stateEntropy eos (V 2)) - 5439 / 3200 := by linarith
        have hsq : (1 / 10 : ℝ) ^ 2 ≤
            (eos.pEOS (156483 / 153600) (stateEntropy eos (V 2)) - 5439 / 3200) ^ 2 := by
          nlinarith
        rw [hLHS, htauR, hpiR, show (1 + 1 : ℤ) = 2 by norm_num, haSub_val 1]
        linarith
      · rcases eq_or_ne k 0 with rfl | hk_0
        · have hLHS : (1 - θSub 0) ^ 2 *
              (velocity (V (0 + 1)) - velocity (V 0)) ^ 2 / 8 = 1 / 12800 := by
            rw [show (0 + 1 : ℤ) = 1 by norm_num, hθSub_val 0, hvel_V 1, hvel_V 0]
            norm_num
          have htauR := (htau_val 0).2
          simp only [show (0 : ℤ) ≠ -1 by decide, ite_false, ite_true] at htauR
          have hpEOS_lo := hpEOS_lower 1 (τ := 156956 / 153600) (by norm_num)
          rw [he_V 1, hpow_neg2 (by norm_num)] at hpEOS_lo
          norm_num at hpEOS_lo
          have hpiR : rpPiRStar (velocity (V 0)) (q 0) (V 0).1 (ψ 0)
              (velocity (V (0 + 1))) (q (0 + 1)) (V (0 + 1)).1 (ψ (0 + 1)) (aSub 0) =
              6719 / 4800 := by
            simp only [rpPiRStar_def, rpPiStar_def, rpPiJump_def,
              show (0 + 1 : ℤ) = 1 by norm_num, haSub_val, hV_val, hq_val, hψ_val]
            norm_num
          have hdiff : (1 / 10 : ℝ) ≤
              eos.pEOS (156956 / 153600) (stateEntropy eos (V 1)) - 6719 / 4800 := by linarith
          have hsq : (1 / 10 : ℝ) ^ 2 ≤
              (eos.pEOS (156956 / 153600) (stateEntropy eos (V 1)) - 6719 / 4800) ^ 2 := by
            nlinarith
          rw [hLHS, htauR, hpiR, show (0 + 1 : ℤ) = 1 by norm_num, haSub_val 0]
          linarith
        · have hzero : velocity (V (k + 1)) - velocity (V k) = 0 := by
            rw [hvel_V, hvel_V]
            rcases lt_or_gt_of_ne hk_m1 with hk_lt | hk_gt
            · have hk1 : k ≤ -1 := by omega
              have hk2 : k + 1 ≤ -1 := by omega
              simp only [hk1, hk2, ite_true, sub_self]
            · have hk1 : ¬(k ≤ -1) := by omega
              have hk2 : ¬(k + 1 ≤ -1) := by omega
              have hk20 : k + 1 ≠ 0 := by omega
              have hk21 : k + 1 ≠ 1 := by omega
              simp only [hk1, hk2, hk_0, hk_1, hk20, hk21, ite_false, sub_self]
          rw [hzero]; norm_num; positivity
  have hCoL : ∀ j,
      (1 - θFace j) ^ 2 *
          (velocity (musclStateLeft U (j + 1)) - velocity (musclStateRight U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauLStar (musclStateRight U j).1 (velocity (musclStateRight U j))
            (pplus j) (φ j) (musclStateLeft U (j + 1)).1
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1)) (φ (j + 1)) (aFace j))
            (stateEntropy eos (musclStateRight U j)) -
          rpPiLStar (velocity (musclStateRight U j)) (pplus j) (musclStateRight U j).1 (φ j)
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1))
            (musclStateLeft U (j + 1)).1 (φ (j + 1)) (aFace j)) ^ 2 / (2 * aFace j ^ 2) :=
    fun j ↦ by
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      have h3 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hk := hCoL_sub (2 * j + 1)
      simpa only [V, q, ψ, aSub, θSub, Uminus, Uplus, subgridState_def, subgridScalar_def,
        subgridCellConst_def, subgridFaceParam_def, h1, h2, h3, h4, show (1 : ℤ) ≠ 0 by decide,
        ite_false, ite_true] using hk
  have hCoR : ∀ j,
      (1 - θFace j) ^ 2 *
          (velocity (musclStateLeft U (j + 1)) - velocity (musclStateRight U j)) ^ 2 / 8 ≤
        (eos.pEOS (rpTauRStar (musclStateRight U j).1 (velocity (musclStateRight U j))
            (pplus j) (φ j) (musclStateLeft U (j + 1)).1
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1)) (φ (j + 1)) (aFace j))
            (stateEntropy eos (musclStateLeft U (j + 1))) -
          rpPiRStar (velocity (musclStateRight U j)) (pplus j) (musclStateRight U j).1 (φ j)
            (velocity (musclStateLeft U (j + 1))) (pminus (j + 1))
            (musclStateLeft U (j + 1)).1 (φ (j + 1)) (aFace j)) ^ 2 / (2 * aFace j ^ 2) :=
    fun j ↦ by
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      have h3 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hk := hCoR_sub (2 * j + 1)
      simpa only [V, q, ψ, aSub, θSub, Uminus, Uplus, subgridState_def, subgridScalar_def,
        subgridCellConst_def, subgridFaceParam_def, h1, h2, h3, h4, show (1 : ℤ) ≠ 0 by decide,
        ite_false, ite_true] using hk
  have huStar_val : ∀ k, interfaceVelAt V q ψ aSub k =
      if k = -1 then -1921 / 38400 else if k = 0 then -119 / 9600
      else if k = 1 then 319 / 12800 else if k ≤ -2 then 0 else 1 / 10 := fun k ↦ by
    rw [interfaceVelAt_def, interfaceVel_def, hvel_V, hvel_V]
    rcases lt_trichotomy k (-1) with hk_lt | rfl | hk_gt
    · have hk1 : k ≤ -1 := hk_lt.le
      have hk2 : k + 1 ≤ -1 := by omega
      have hne1 : k ≠ -1 := hk_lt.ne
      have hne0 : k ≠ 0 := by omega
      have hne1' : k ≠ 1 := by omega
      have hkm2 : k ≤ -2 := by omega
      simp only [hk1, hk2, hne1, hne0, hne1', hkm2, ite_true, ite_false, hV_val, hq_val, hψ_val,
        haSub_val]
      norm_num
    · simp only [hV_val, hq_val, hψ_val, haSub_val]
      norm_num
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp only [hV_val, hq_val, hψ_val, haSub_val]
        norm_num
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp only [hV_val, hq_val, hψ_val, haSub_val]
          norm_num
        · have hkn1 : ¬(k ≤ -1) := by omega
          have hkn2 : ¬(k + 1 ≤ -1) := by omega
          have hkm2 : ¬(k ≤ -2) := by omega
          have hne1 : k ≠ -1 := by omega
          have hk20 : k + 1 ≠ 0 := by omega
          have hk21 : k + 1 ≠ 1 := by omega
          simp only [hkn1, hkn2, hk0, hk1, hkm2, hne1, hk20, hk21, ite_false, hV_val, hq_val,
            hψ_val, haSub_val]
          norm_num
  have huPos_bd : ∀ m, uPos (interfaceVelAt V q ψ aSub m) ≤ 1 / 10 := fun m ↦ by
    rw [huStar_val m, uPos_def]; split_ifs <;> norm_num
  have huNeg_bd : ∀ m, -uNeg (interfaceVelAt V q ψ aSub m) ≤ 1 / 10 := fun m ↦ by
    rw [huStar_val m, uNeg_def]; split_ifs <;> norm_num
  have hcfl : ∀ k, (dt / dx) *
      (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
          (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
        (uPos (interfaceVelAt V q ψ aSub k) - uNeg (interfaceVelAt V q ψ aSub (k - 1)))) <
      1 / 2 := fun k ↦ by
    have hp := huPos_bd k
    have hn := huNeg_bd (k - 1)
    rw [hV1 (k - 1), hV1 k, hV1 (k + 1), haSub_val (k - 1), haSub_val k]
    dsimp [dt, dx]
    norm_num
    linarith
  have hnondeg : Uminus 0 ≠ Uplus 0 ∧ velocity (Uminus 0) ≠ velocity (Uplus 0) ∧
      pminus 0 ≠ pplus 0 ∧ φ (-1) ≠ φ 0 ∧ φ 0 ≠ φ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hUm_val 0, hUp_val 0]; norm_num
    · rw [velocity_def, velocity_def, hUm_val 0, hUp_val 0]; norm_num
    · rw [hpminus_val 0, hpplus_val 0]; norm_num
    · dsimp [φ]; norm_num
    · dsimp [φ]; norm_num
  have hmid : ∀ j, (1 / 2 : ℝ) • Uminus j + (1 / 2 : ℝ) • Uplus j = U j :=
    musclStateLeft_midpoint_musclStateRight U
  have hres := musclFslpStep_conservative_admissible eos (by norm_num) (by norm_num)
    hUminus_adm hUplus_adm (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) htau hsubL hsubR hCoL hCoR hcfl
  exact ⟨⟨by norm_num, by norm_num⟩, hnondeg, hmid, hUminus_adm, hUplus_adm, hcfl, hres⟩

/-- Counterexample showing that primitive-variable minmod MUSCL reconstruction
(`primMusclStateLeft`, `primMusclStateRight`) violates cell-average midpoint conservation and
fails to preserve admissibility of `musclFslpStep` under the half-CFL condition: for an ideal gas
($\gamma = 5/3$) with $\rho \equiv 1$, $p \equiv 1/100$, $\phi \equiv 0$, $\theta \equiv 1$,
$a_{j+1/2} = \frac{11}{10}\max(\rho_j c_j, \rho_{j+1} c_{j+1})$, $u_j = -2$ ($j \le -1$),
$u_0 = 0$, $u_j = 2$ ($j \ge 1$), $\Delta x = 1$, and $\Delta t = 1/10$, every standing
admissibility, star-volume positivity, interval subcharacteristic, low-Mach compatibility,
cell-centered half-CFL (both outflow and swapped-index forms), and subdivided-grid half-CFL
condition holds, yet `(musclFslpStep ... 0).2.2 < 0` and `musclFslpStep ... 0 ∉ admissibleSet`. -/
theorem not_primMusclFslpStep_admissible_of_half_cfl :
    let eos := idealGasEOS (5 / 3) (by norm_num)
    let eLaw : ℝ → ℝ → ℝ := fun τ pVal ↦ (3 / 2 : ℝ) * τ * pVal
    let ρ : ℤ → ℝ := fun _ ↦ 1
    let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then -2 else if j = 0 then 0 else 2
    let p : ℤ → ℝ := fun _ ↦ 1 / 100
    let φ : ℤ → ℝ := fun _ ↦ 0
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ conservativeFromPrim eLaw (ρ j) (u j) (p j)
    let Uminus := primMusclStateLeft eLaw ρ u p
    let Uplus := primMusclStateRight eLaw ρ u p
    let aFace : ℤ → ℝ := fun j ↦
      interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
        (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
    let aInt : ℤ → ℝ := fun j ↦ aFace j
    let θFace : ℤ → ℝ := fun _ ↦ 1
    let V := subgridState Uminus Uplus
    let q := subgridScalar p p
    let ψ := subgridCellConst φ
    let aSub := subgridFaceParam aFace aInt
    let dt : ℝ := 1 / 10
    let dx : ℝ := 1
    (0 < dt ∧ 0 < dx) ∧
      (∀ j, U j ∈ admissibleSet ∧ Uminus j ∈ admissibleSet ∧ Uplus j ∈ admissibleSet) ∧
      (∀ j, p j = statePressure eos (U j) ∧
        p j = statePressure eos (Uminus j) ∧ p j = statePressure eos (Uplus j)) ∧
      ((1 / 2 : ℝ) • Uminus 0 + (1 / 2 : ℝ) • Uplus 0 ≠ U 0) ∧
      (∀ k,
        0 < rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
          0 < rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)) ∧
      (∀ k, ∀ τ ∈ Set.uIcc (1 / (V k).1)
          (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V k)) ≤ aSub k ^ 2) ∧
      (∀ k, ∀ τ ∈ Set.uIcc (1 / (V (k + 1)).1)
          (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
            (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
        -eos.dpdTau τ (stateEntropy eos (V (k + 1))) ≤ aSub k ^ 2) ∧
      (∀ j, (dt / dx) *
        (2 * max (1 / (U j).1) (1 / (U (j + 1)).1) * aFace j +
          (uPos (interfaceVelAt U p φ aFace (j - 1)) -
            uNeg (interfaceVelAt U p φ aFace j))) < 1 / 2) ∧
      (∀ j, (dt / dx) *
        (2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * aFace (j - 1))
            (max (1 / (U j).1) (1 / (U (j + 1)).1) * aFace j) +
          (uPos (interfaceVelAt U p φ aFace j) -
            uNeg (interfaceVelAt U p φ aFace (j - 1)))) < 1 / 2) ∧
      (∀ k, (dt / dx) *
        (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
            (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
          (uPos (interfaceVelAt V q ψ aSub k) -
            uNeg (interfaceVelAt V q ψ aSub (k - 1)))) < 1 / 2) ∧
      (musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0).2.2 < 0 ∧
      musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0 ∉ admissibleSet := by
  dsimp only
  let eos := idealGasEOS (5 / 3) (by norm_num)
  let eLaw : ℝ → ℝ → ℝ := fun τ pVal ↦ (3 / 2 : ℝ) * τ * pVal
  let ρ : ℤ → ℝ := fun _ ↦ 1
  let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then -2 else if j = 0 then 0 else 2
  let p : ℤ → ℝ := fun _ ↦ 1 / 100
  let φ : ℤ → ℝ := fun _ ↦ 0
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ conservativeFromPrim eLaw (ρ j) (u j) (p j)
  let Uminus := primMusclStateLeft eLaw ρ u p
  let Uplus := primMusclStateRight eLaw ρ u p
  let aFace : ℤ → ℝ := fun j ↦
    interfaceAcousticImpedance (11 / 10) (stateSoundSpeed eos (U j))
      (stateSoundSpeed eos (U (j + 1))) (U j).1 (U (j + 1)).1
  let aInt : ℤ → ℝ := fun j ↦ aFace j
  let θFace : ℤ → ℝ := fun _ ↦ 1
  let V := subgridState Uminus Uplus
  let q := subgridScalar p p
  let ψ := subgridCellConst φ
  let aSub := subgridFaceParam aFace aInt
  let dt : ℝ := 1 / 10
  let dx : ℝ := 1
  let a0 : ℝ := (11 / 100 : ℝ) * Real.sqrt (5 / 3)
  have hbnds := idealGas53_sqrt_bounds_muscl
  have ha0_lo : (142 / 1000 : ℝ) < a0 := by dsimp [a0]; linarith [hbnds.1]
  have ha0_hi : a0 < (1421 / 10000 : ℝ) := by dsimp [a0]; linarith [hbnds.2]
  have ha0_pos : 0 < a0 := by linarith
  have ha0_sq : a0 ^ 2 = 121 / 6000 := by
    dsimp [a0]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH_adm : ∀ v : ℝ, conservativeFromPrim eLaw 1 v (1 / 100) ∈ admissibleSet := fun v ↦ by
    rw [conservativeFromPrim_def, mem_admissibleSet_iff, internalEnergyDensity_mk]
    dsimp [eLaw]
    exact ⟨one_pos, by ring_nf; norm_num⟩
  have hH_e : ∀ v : ℝ, specificInternalEnergy (conservativeFromPrim eLaw 1 v (1 / 100)) =
      3 / 200 := fun v ↦ by
    rw [specificInternalEnergy_def, conservativeFromPrim_def, internalEnergyDensity_mk]
    dsimp [eLaw]; ring
  have hH_p : ∀ v : ℝ, (1 / 100 : ℝ) =
      statePressure eos (conservativeFromPrim eLaw 1 v (1 / 100)) := fun v ↦ by
    rw [statePressure_def, stateEntropy_def, hH_e v, conservativeFromPrim_def]
    have h1 : (1 / (1 : ℝ)) = 1 := by norm_num
    rw [h1]
    change (1 / 100 : ℝ) = (idealGasEOS (5 / 3) (by norm_num)).pEOS 1
      ((idealGasEOS (5 / 3) (by norm_num)).sEOS 1 (3 / 200))
    rw [idealGasEOS_pEOS_apply (5 / 3) (by norm_num) _ one_pos,
      (idealGasEOS (5 / 3) (by norm_num)).eEOS_sEOS 1 (3 / 200) one_pos (by norm_num)]
    norm_num
  have hH_c : ∀ v : ℝ,
      stateSoundSpeed eos (conservativeFromPrim eLaw 1 v (1 / 100)) =
        (1 / 10 : ℝ) * Real.sqrt (5 / 3) := fun v ↦ by
    rw [stateSoundSpeed_def, stateEntropy_def, hH_e v, conservativeFromPrim_def]
    have h1 : (1 / (1 : ℝ)) = 1 := by norm_num
    rw [h1]
    have hsq : eos.soundSpeed 1 (eos.sEOS 1 (3 / 200)) ^ 2 =
        ((1 / 10 : ℝ) * Real.sqrt (5 / 3)) ^ 2 := by
      change (idealGasEOS (5 / 3) (by norm_num)).soundSpeed 1
        ((idealGasEOS (5 / 3) (by norm_num)).sEOS 1 (3 / 200)) ^ 2 = _
      rw [idealGasEOS_soundSpeed_sq (5 / 3) (by norm_num) _ one_pos,
        (idealGasEOS (5 / 3) (by norm_num)).eEOS_sEOS 1 (3 / 200) one_pos (by norm_num),
        mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hpos1 := eos.soundSpeed_pos (τ := 1) (eos.sEOS 1 (3 / 200)) one_pos
    have hpos2 : 0 ≤ (1 / 10 : ℝ) * Real.sqrt (5 / 3) := by positivity
    nlinarith [sq_nonneg (eos.soundSpeed 1 (eos.sEOS 1 (3 / 200)) -
      (1 / 10 : ℝ) * Real.sqrt (5 / 3))]
  have huL_val : ∀ j : ℤ,
      NumericalAnalysis.FiniteVolume.musclLeftPlus (u (j - 1)) (u j) (u (j + 1)) =
        if j ≤ -1 then -2 else if j = 0 then -1 else 2 := fun j ↦ by
    dsimp only [u]
    rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
    · have h1 : j - 1 ≤ -1 := by omega
      have h2 : j ≤ -1 := hj_lt.le
      have h3 : j + 1 ≤ -1 := by omega
      simp [h1, h2, h3]
    · simp [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
        NumericalAnalysis.FiniteVolume.minmod_def]
    · rcases eq_or_ne j 0 with rfl | hj0
      · norm_num [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
          NumericalAnalysis.FiniteVolume.minmod_def]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj1
        · norm_num [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
            NumericalAnalysis.FiniteVolume.minmod_def]
        · have h1 : ¬(j - 1 ≤ -1) := by omega
          have h2 : ¬(j ≤ -1) := by omega
          have h3 : ¬(j + 1 ≤ -1) := by omega
          have h10 : j - 1 ≠ 0 := by omega
          have h30 : j + 1 ≠ 0 := by omega
          simp [h1, h2, h3, h10, hj0, h30]
  have huR_val : ∀ j : ℤ,
      NumericalAnalysis.FiniteVolume.musclRightMinus (u (j - 1)) (u j) (u (j + 1)) =
        if j ≤ -1 then -2 else if j = 0 then 1 else 2 := fun j ↦ by
    dsimp only [u]
    rcases lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
    · have h1 : j - 1 ≤ -1 := by omega
      have h2 : j ≤ -1 := hj_lt.le
      have h3 : j + 1 ≤ -1 := by omega
      simp [h1, h2, h3]
    · simp [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
        NumericalAnalysis.FiniteVolume.minmod_def]
    · rcases eq_or_ne j 0 with rfl | hj0
      · norm_num [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
          NumericalAnalysis.FiniteVolume.minmod_def]
      · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj1
        · norm_num [NumericalAnalysis.FiniteVolume.musclRightMinus_def,
            NumericalAnalysis.FiniteVolume.minmod_def]
        · have h1 : ¬(j - 1 ≤ -1) := by omega
          have h2 : ¬(j ≤ -1) := by omega
          have h3 : ¬(j + 1 ≤ -1) := by omega
          have h10 : j - 1 ≠ 0 := by omega
          have h30 : j + 1 ≠ 0 := by omega
          simp [h1, h2, h3, h10, hj0, h30]
  have hconstL : ∀ c : ℝ, NumericalAnalysis.FiniteVolume.musclLeftPlus c c c = c := fun c ↦ by
    simp
  have hconstR : ∀ c : ℝ, NumericalAnalysis.FiniteVolume.musclRightMinus c c c = c := fun c ↦ by
    simp
  have hUm_eq : ∀ j, Uminus j = conservativeFromPrim eLaw 1
      (if j ≤ -1 then -2 else if j = 0 then -1 else 2) (1 / 100) := fun j ↦ by
    dsimp only [Uminus, ρ, p]
    rw [primMusclStateLeft_def, hconstL 1, hconstL (1 / 100), huL_val j]
  have hUp_eq : ∀ j, Uplus j = conservativeFromPrim eLaw 1
      (if j ≤ -1 then -2 else if j = 0 then 1 else 2) (1 / 100) := fun j ↦ by
    dsimp only [Uplus, ρ, p]
    rw [primMusclStateRight_def, hconstR 1, hconstR (1 / 100), huR_val j]
  have hadm_all : ∀ j, U j ∈ admissibleSet ∧ Uminus j ∈ admissibleSet ∧
      Uplus j ∈ admissibleSet := fun j ↦ by
    rw [hUm_eq j, hUp_eq j]
    exact ⟨hH_adm (u j), hH_adm _, hH_adm _⟩
  have hp_all : ∀ j, p j = statePressure eos (U j) ∧
      p j = statePressure eos (Uminus j) ∧ p j = statePressure eos (Uplus j) := fun j ↦ by
    rw [hUm_eq j, hUp_eq j]
    exact ⟨hH_p (u j), hH_p _, hH_p _⟩
  have hmid_fail : (1 / 2 : ℝ) • Uminus 0 + (1 / 2 : ℝ) • Uplus 0 ≠ U 0 := by
    intro h
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h
    rw [hUm_eq 0, hUp_eq 0] at h3
    dsimp [U, ρ, u, p] at h3
    simp only [conservativeFromPrim_def] at h3
    dsimp [eLaw] at h3
    norm_num at h3
  have haFace_eq : ∀ j, aFace j = a0 := fun j ↦ by
    dsimp [aFace, U, ρ, p]
    rw [hH_c (u j), hH_c (u (j + 1)), interfaceAcousticImpedance_def]
    have h1 : (conservativeFromPrim eLaw 1 (u j) (1 / 100)).1 = 1 := rfl
    have h2 : (conservativeFromPrim eLaw 1 (u (j + 1)) (1 / 100)).1 = 1 := rfl
    rw [h1, h2]
    dsimp [a0]
    norm_num
    ring
  have haSub_eq : ∀ k, aSub k = a0 := fun k ↦ by
    dsimp [aSub, aInt]; rw [subgridFaceParam_def]; split_ifs <;> exact haFace_eq _
  have hV_eq : ∀ k, V k = conservativeFromPrim eLaw 1
      (if k ≤ -1 then -2 else if k = 0 then -1 else if k = 1 then 1 else 2) (1 / 100) :=
    fun k ↦ by
      dsimp only [V]
      rw [subgridState_def, hUm_eq (k / 2), hUp_eq (k / 2)]
      rcases le_or_gt k (-1) with hk_neg | hk_nn
      · have hk2 : k / 2 ≤ -1 := by omega
        simp [hk_neg, hk2]
      · rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · rcases eq_or_ne k 1 with rfl | hk1
          · norm_num
          · have hk2 : ¬(k / 2 ≤ -1) := by omega
            have hk20 : k / 2 ≠ 0 := by omega
            have hkn : ¬(k ≤ -1) := by omega
            simp [hk2, hk20, hkn, hk0, hk1]
  have hV1 : ∀ k, (V k).1 = 1 := fun k ↦ by rw [hV_eq k, conservativeFromPrim_def]
  have hvel_V : ∀ k, velocity (V k) =
      (if k ≤ -1 then -2 else if k = 0 then -1 else if k = 1 then 1 else 2) := fun k ↦ by
    rw [velocity_def, hV_eq k, conservativeFromPrim_def]; norm_num
  have hq_eq : ∀ k, q k = 1 / 100 := fun k ↦ by
    dsimp [q, p]; rw [subgridScalar_def]; split_ifs <;> rfl
  have hψ_eq : ∀ k, ψ k = 0 := fun _ ↦ rfl
  have hvel_jump_nonneg : ∀ k, 0 ≤ velocity (V (k + 1)) - velocity (V k) := fun k ↦ by
    rw [hvel_V (k + 1), hvel_V k]
    split_ifs <;> (try omega) <;> norm_num
  have htau_ge1 : ∀ k,
      1 ≤ rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
        1 ≤ rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) := fun k ↦ by
    simp only [rpTauLStar_def, rpTauRStar_def, rpUStar_def, rpPiJump_def,
      hV1, hq_eq, hψ_eq, haSub_eq, sub_self, zero_div, mul_zero, sub_zero, one_div, inv_one]
    have hjmp := hvel_jump_nonneg k
    have hdiv : 0 ≤ (velocity (V (k + 1)) - velocity (V k)) / (2 * a0) :=
      div_nonneg hjmp (by positivity)
    have hid1 : 1 + a0⁻¹ * ((velocity (V (k + 1)) + velocity (V k)) / 2 - velocity (V k)) =
        1 + (velocity (V (k + 1)) - velocity (V k)) / (2 * a0) := by
      field_simp [ha0_pos.ne']; ring
    have hid2 : 1 - a0⁻¹ * ((velocity (V (k + 1)) + velocity (V k)) / 2 - velocity (V (k + 1))) =
        1 + (velocity (V (k + 1)) - velocity (V k)) / (2 * a0) := by
      field_simp [ha0_pos.ne']; ring
    rw [hid1, hid2]
    exact ⟨by linarith, by linarith⟩
  have htau_pos : ∀ k,
      0 < rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) ∧
        0 < rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
          (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k) := fun k ↦
    ⟨lt_of_lt_of_le one_pos (htau_ge1 k).1, lt_of_lt_of_le one_pos (htau_ge1 k).2⟩
  have hdp_le : ∀ m : ℤ, ∀ {τ : ℝ}, 1 ≤ τ →
      -eos.dpdTau τ (stateEntropy eos (V m)) ≤ a0 ^ 2 := fun m {τ} hτ1 ↦ by
    have hexp_m : Real.exp (stateEntropy eos (V m)) = 3 / 200 := by
      have hs : stateEntropy eos (V m) = eos.sEOS 1 (3 / 200) := by
        rw [stateEntropy_def, hV1 m, hV_eq m, hH_e _, one_div, inv_one]
      have he := eos.eEOS_sEOS 1 (3 / 200) one_pos (by norm_num)
      rw [← hs, idealGasEOS_eEOS_apply] at he
      simpa using he
    have hdp : -eos.dpdTau τ (stateEntropy eos (V m)) =
        (1 / 60 : ℝ) * τ ^ (-8 / 3 : ℝ) := by
      change -((idealGasEOS (5 / 3) (by norm_num)).dpdTau τ (stateEntropy eos (V m))) = _
      rw [idealGasEOS_dpdTau_apply (5 / 3) (by norm_num), hexp_m,
        show -(5 / 3 : ℝ) - 1 = -8 / 3 by norm_num]
      ring
    have hrpow_le : τ ^ (-8 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by norm_num)
    rw [hdp, ha0_sq]
    linarith
  have hsubL : ∀ k, ∀ τ ∈ Set.uIcc (1 / (V k).1)
      (rpTauLStar (V k).1 (velocity (V k)) (q k) (ψ k)
        (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
      -eos.dpdTau τ (stateEntropy eos (V k)) ≤ aSub k ^ 2 := by
    intro k τ hτ_mem
    have h1 : (1 / (V k).1 : ℝ) = 1 := by rw [hV1 k]; norm_num
    rw [h1, Set.uIcc_of_le (htau_ge1 k).1] at hτ_mem
    rw [haSub_eq k]
    exact hdp_le k hτ_mem.1
  have hsubR : ∀ k, ∀ τ ∈ Set.uIcc (1 / (V (k + 1)).1)
      (rpTauRStar (V k).1 (velocity (V k)) (q k) (ψ k)
        (V (k + 1)).1 (velocity (V (k + 1))) (q (k + 1)) (ψ (k + 1)) (aSub k)),
      -eos.dpdTau τ (stateEntropy eos (V (k + 1))) ≤ aSub k ^ 2 := by
    intro k τ hτ_mem
    have h1 : (1 / (V (k + 1)).1 : ℝ) = 1 := by rw [hV1 (k + 1)]; norm_num
    rw [h1, Set.uIcc_of_le (htau_ge1 k).2] at hτ_mem
    rw [haSub_eq k]
    exact hdp_le (k + 1) hτ_mem.1
  have huStar_cell : ∀ j, interfaceVelAt U p φ aFace j =
      (u j + u (j + 1)) / 2 := fun j ↦ by
    have hv1 : velocity (U j) = u j := by
      dsimp [U, ρ, p]; rw [velocity_def, conservativeFromPrim_def]; norm_num
    have hv2 : velocity (U (j + 1)) = u (j + 1) := by
      dsimp [U, ρ, p]; rw [velocity_def, conservativeFromPrim_def]; norm_num
    rw [interfaceVelAt_def, interfaceVel_def, hv1, hv2]
    dsimp [p, φ]; ring
  have hcfl_printed : ∀ j, (dt / dx) *
      (2 * max (1 / (U j).1) (1 / (U (j + 1)).1) * aFace j +
        (uPos (interfaceVelAt U p φ aFace (j - 1)) -
          uNeg (interfaceVelAt U p φ aFace j))) < 1 / 2 := fun j ↦ by
    have hU1 : ∀ m, (U m).1 = 1 := fun _ ↦ rfl
    rw [hU1 j, hU1 (j + 1), haFace_eq j, huStar_cell (j - 1), huStar_cell j, sub_add_cancel]
    have hubd : uPos ((u (j - 1) + u j) / 2) - uNeg ((u j + u (j + 1)) / 2) ≤ 4 := by
      rw [uPos_def, uNeg_def]; dsimp [u]; split_ifs <;> (try omega) <;> norm_num
    dsimp [dt, dx]
    norm_num
    linarith
  have hcfl_cell_rep : ∀ j, (dt / dx) *
      (2 * max (max (1 / (U (j - 1)).1) (1 / (U j).1) * aFace (j - 1))
          (max (1 / (U j).1) (1 / (U (j + 1)).1) * aFace j) +
        (uPos (interfaceVelAt U p φ aFace j) -
          uNeg (interfaceVelAt U p φ aFace (j - 1)))) < 1 / 2 := fun j ↦ by
    have hU1 : ∀ m, (U m).1 = 1 := fun _ ↦ rfl
    rw [hU1 (j - 1), hU1 j, hU1 (j + 1), haFace_eq (j - 1), haFace_eq j,
      huStar_cell j, huStar_cell (j - 1), sub_add_cancel]
    have hubd : uPos ((u j + u (j + 1)) / 2) - uNeg ((u (j - 1) + u j) / 2) ≤ 4 := by
      rw [uPos_def, uNeg_def]; dsimp [u]; split_ifs <;> (try omega) <;> norm_num
    dsimp [dt, dx]
    norm_num
    linarith
  have huStar_sub : ∀ k, interfaceVelAt V q ψ aSub k =
      (velocity (V k) + velocity (V (k + 1))) / 2 := fun k ↦ by
    rw [interfaceVelAt_def, interfaceVel_def, hq_eq k, hq_eq (k + 1), hψ_eq k, hψ_eq (k + 1)]
    ring
  have hcfl_sub : ∀ k, (dt / dx) *
      (2 * max (max (1 / (V (k - 1)).1) (1 / (V k).1) * aSub (k - 1))
          (max (1 / (V k).1) (1 / (V (k + 1)).1) * aSub k) +
        (uPos (interfaceVelAt V q ψ aSub k) -
          uNeg (interfaceVelAt V q ψ aSub (k - 1)))) < 1 / 2 := fun k ↦ by
    rw [hV1 (k - 1), hV1 k, hV1 (k + 1), haSub_eq (k - 1), haSub_eq k,
      huStar_sub k, huStar_sub (k - 1), sub_add_cancel]
    have hubd : uPos ((velocity (V k) + velocity (V (k + 1))) / 2) -
        uNeg ((velocity (V (k - 1)) + velocity (V k)) / 2) ≤ 4 := by
      rw [uPos_def, uNeg_def, hvel_V (k - 1), hvel_V k, hvel_V (k + 1)]
      split_ifs <;> (try omega) <;> norm_num
    dsimp [dt, dx]
    norm_num
    linarith
  have hnegE : (musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0).2.2 < 0 := by
    rw [musclFslpStep_def]
    have hUp_m1 : Uplus (-1) = (1, -2, 403 / 200) := by
      rw [hUp_eq (-1)]; simp [conservativeFromPrim_def, eLaw]; norm_num
    have hUm_0 : Uminus 0 = (1, -1, 103 / 200) := by
      rw [hUm_eq 0]; simp [conservativeFromPrim_def, eLaw]; norm_num
    have hUp_0 : Uplus 0 = (1, 1, 103 / 200) := by
      rw [hUp_eq 0]; simp [conservativeFromPrim_def, eLaw]; norm_num
    have hUm_1 : Uminus 1 = (1, 2, 403 / 200) := by
      rw [hUm_eq 1]; simp [conservativeFromPrim_def, eLaw]; norm_num
    have hU_0 : U 0 = (1, 0, 3 / 200) := by
      dsimp [U, ρ, u, p]; simp [conservativeFromPrim_def, eLaw]; norm_num
    simp only [show (0 - 1 : ℤ) = -1 by norm_num, show (0 + 1 : ℤ) = 1 by norm_num,
      hUp_m1, hUm_0, hUp_0, hUm_1, hU_0, haFace_eq (-1), haFace_eq 0]
    dsimp [p, φ, θFace, dt, dx]
    simp only [interfaceVel_def, interfacePress_def, upwindSelect_def, interfaceGravityFlux_def]
    norm_num
    linarith
  have hnot_adm : musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0 ∉ admissibleSet := by
    intro hadm
    rw [mem_admissibleSet_iff, internalEnergyDensity_def] at hadm
    have hsq_nn : 0 ≤ (musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0).2.1 ^ 2 /
        (2 * (musclFslpStep dt dx U Uminus Uplus p p φ aFace θFace 0).1) :=
      div_nonneg (sq_nonneg _) (mul_pos two_pos hadm.1).le
    linarith [hadm.2]
  exact ⟨⟨by norm_num, by norm_num⟩, hadm_all, hp_all, hmid_fail, htau_pos, hsubL, hsubR,
    hcfl_printed, hcfl_cell_rep, hcfl_sub, hnegE, hnot_adm⟩



/-- Counterexample showing that componentwise conservative minmod reconstruction `musclStateLeft`
can exit `admissibleSet` even when every cell state $U_j$ is admissible: for
$U_{-1} = (1, -10, 50 + 3/200)$, $U_0 = (1, 0, 3/200)$, $U_1 = (1, 10, 50 + 3/200)$ ($e \equiv
3/200 > 0$), the left reconstructed state at $j = 0$ is $(1, -5, 3/200)$ with negative internal
energy density $-2497 / 200 < 0$. -/
theorem not_musclStateLeft_admissible_of_admissible :
    let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then -10 else if j = 0 then 0 else 10
    let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, 3 / 200 + u j ^ 2 / 2)
    (∀ j, U j ∈ admissibleSet) ∧ musclStateLeft U 0 ∉ admissibleSet := by
  dsimp only
  let u : ℤ → ℝ := fun j ↦ if j ≤ -1 then -10 else if j = 0 then 0 else 10
  let U : ℤ → ℝ × ℝ × ℝ := fun j ↦ (1, u j, 3 / 200 + u j ^ 2 / 2)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [mem_admissibleSet_iff, internalEnergyDensity_mk]
    dsimp [U]
    exact ⟨one_pos, by ring_nf; norm_num⟩
  · rw [musclStateLeft_def, mem_admissibleSet_iff, internalEnergyDensity_mk]
    dsimp [U, u]
    simp only [NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
      NumericalAnalysis.FiniteVolume.minmod_def]
    norm_num

end Papers.arxiv_2203_14596
