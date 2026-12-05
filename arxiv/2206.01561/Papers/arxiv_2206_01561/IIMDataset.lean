module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2206_01561.StagePriorityModels

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# IIM Dataset and Exact LP Efficiency Certifications (Section 3, Tables 1–3)

This module encodes the 2020--21 NIRF dataset for 13 Indian Institutes of Management (`Table 1`,
`Fig. 2`) from Section 3 (`\label{itm:appli}`) of `arXiv:2206.01561v1` and certifies exact rational
efficiency scores for `Model 6`, `Model 7`, `Model 8`, and conventional `Model 1` CCR DEA
(`Tables 2--3`) at $\varepsilon = 0$ (where linearized and fractional values coincide).

## Main declarations

- `Papers.«arxiv-2206.01561».iimNetwork`: the 13-DMU, 3-input, 1-intermediate, 1-output two-stage
  network from Table 1 and Fig. 2.
- `Papers.«arxiv-2206.01561».iimStage1Value`, `Papers.«arxiv-2206.01561».iimStage2Value`,
  `Papers.«arxiv-2206.01561».iimOverallRelValue`,
  `Papers.«arxiv-2206.01561».iimOverallCcrValue`: exact closed-form rational efficiency scores for
  $D_1, \dots, D_{13}$.
- `Papers.«arxiv-2206.01561».iim_relational_eq`, `Papers.«arxiv-2206.01561».iim_model7_eq`,
  `Papers.«arxiv-2206.01561».iim_model8_eq`, `Papers.«arxiv-2206.01561».iim_stage1_eq`,
  `Papers.«arxiv-2206.01561».iim_overallCcr_eq`: exact LP certifications at $\varepsilon = 0$.

## Source correspondence

- Section 3.1 & Fig. 2 (`\label{fig: Fig. 2.}`, `Network_DEA_Crisp.tex:313-324`):
  3 inputs ($x_1$: financial resources, $x_2$: Ph.D. students, $x_3$: faculty members),
  1 intermediate product ($z_1$: publications), 1 output ($y_1$: research grants).
- Table 1 (`\label{tab:Table-1}`, lines 329--387): `iimNetwork`.
- Table 2 (`\label{tab:Table-2}`, lines 390--437) and Table 3 (`\label{tab:Table-3}`,
  lines 450--497): exact efficiency scores for `Models 1, 2, 6, 7, 8`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

section Dataset

/-- Natural-number inputs `(x_1, x_2, x_3)` for the 13 IIMs from Table 1 (`arXiv:2206.01561v1`). -/
def iimInputNat : Fin 13 → Fin 3 → ℕ
  | 0 => ![2783060307, 100, 116]
  | 1 => ![2282349127, 128, 110]
  | 2 => ![1372017597, 97, 91]
  | 3 => ![1405523203, 178, 104]
  | 4 => ![1323781000, 120, 139]
  | 5 => ![1009040766, 91, 109]
  | 6 => ![675751470, 13, 42]
  | 7 => ![366034016, 22, 55]
  | 8 => ![724040010, 21, 36]
  | 9 => ![343393901, 53, 92]
  | 10 => ![373246687, 23, 32]
  | 11 => ![337690753, 54, 45]
  | 12 => ![287052918, 66, 42]

/-- Natural-number intermediate outputs `z_1` (number of publications) from Table 1. -/
def iimInterNat : Fin 13 → ℕ
  | 0 => 81
  | 1 => 43
  | 2 => 94
  | 3 => 89
  | 4 => 124
  | 5 => 47
  | 6 => 27
  | 7 => 25
  | 8 => 40
  | 9 => 47
  | 10 => 44
  | 11 => 31
  | 12 => 65

/-- Natural-number final outputs `y_1` (research grant index) from Table 1. -/
def iimOutputNat : Fin 13 → ℕ
  | 0 => 1302218468
  | 1 => 34953142
  | 2 => 261107000
  | 3 => 10643365
  | 4 => 165125234
  | 5 => 112206310
  | 6 => 1091766
  | 7 => 6119078
  | 8 => 9499507
  | 9 => 26337325
  | 10 => 5971808
  | 11 => 8121608
  | 12 => 696200

/-- Concrete `TwoStageNetwork 13 3 1 1` instance encoding Table 1 (`arXiv:2206.01561v1`). -/
def iimNetwork : TwoStageNetwork 13 3 1 1 where
  inputs j i := (iimInputNat j i : ℝ)
  intermediates j _ := (iimInterNat j : ℝ)
  outputs j _ := (iimOutputNat j : ℝ)

lemma iimNetwork_inputs_apply (j : Fin 13) (i : Fin 3) :
    iimNetwork.inputs j i = (iimInputNat j i : ℝ) := rfl

lemma iimNetwork_intermediates_apply (j : Fin 13) (d : Fin 1) :
    iimNetwork.intermediates j d = (iimInterNat j : ℝ) := rfl

lemma iimNetwork_outputs_apply (j : Fin 13) (r : Fin 1) :
    iimNetwork.outputs j r = (iimOutputNat j : ℝ) := rfl

theorem iimNetwork_inputs_pos (j : Fin 13) (i : Fin 3) : 0 < iimNetwork.inputs j i := by
  have hnat : ∀ j i, 0 < iimInputNat j i := by decide
  rw [iimNetwork_inputs_apply]
  exact_mod_cast hnat j i

theorem iimNetwork_intermediates_pos (j : Fin 13) (d : Fin 1) :
    0 < iimNetwork.intermediates j d := by
  have hnat : ∀ j, 0 < iimInterNat j := by decide
  rw [iimNetwork_intermediates_apply]
  exact_mod_cast hnat j

theorem iimNetwork_outputs_pos (j : Fin 13) (r : Fin 1) : 0 < iimNetwork.outputs j r := by
  have hnat : ∀ j, 0 < iimOutputNat j := by decide
  rw [iimNetwork_outputs_apply]
  exact_mod_cast hnat j

end Dataset

section ExactValues

/-- Reduced natural-number numerator and denominator pairs `(num, den)` for Stage 1 efficiencies
`E_k^1` across the 13 IIMs. -/
def iimStage1Pair : Fin 13 → ℕ × ℕ
  | 0 => (46413, 93322)
  | 1 => (8213, 30781)
  | 2 => (35908, 50241)
  | 3 => (1869, 3380)
  | 4 => (7355184093, 10726619015)
  | 5 => (847507018716, 2480132709227)
  | 6 => (1, 1)
  | 7 => (267251921975, 450354557666)
  | 8 => (5500, 5607)
  | 9 => (211876754679, 275067359612)
  | 10 => (1, 1)
  | 11 => (558993991068, 1103864409179)
  | 12 => (1, 1)

/-- Exact Stage 1 efficiency $E_k^1$ (`Model 2` / `Model 7`) for the 13 IIMs. -/
noncomputable def iimStage1Value (k : Fin 13) : ℝ :=
  ((iimStage1Pair k).1 : ℝ) / ((iimStage1Pair k).2 : ℝ)

/-- Exact Stage 2 efficiency $E_k^2$ (`Model 8`) for the 13 IIMs. -/
noncomputable def iimStage2Value (k : Fin 13) : ℝ :=
  (((iimOutputNat k : ℝ) * (iimInterNat 0 : ℝ)) /
    ((iimInterNat k : ℝ) * (iimOutputNat 0 : ℝ)))

/-- Exact overall relational efficiency $E_k$ (`Model 6`) for the 13 IIMs. -/
noncomputable def iimOverallRelValue (k : Fin 13) : ℝ :=
  iimStage1Value k * iimStage2Value k

/-- Active input coordinate achieving the conventional CCR dual bound against $D_1$. -/
def iimCcrPivotInput : Fin 13 → Fin 3
  | 6 => 1
  | 8 => 1
  | _ => 0

/-- Exact conventional CCR efficiency $E_k^{\mathrm{CCR}}$ (`Model 1`) for the 13 IIMs. -/
noncomputable def iimOverallCcrValue (k : Fin 13) : ℝ :=
  ((iimOutputNat k : ℝ) * (iimInputNat 0 (iimCcrPivotInput k) : ℝ)) /
    ((iimOutputNat 0 : ℝ) * (iimInputNat k (iimCcrPivotInput k) : ℝ))

/-- Exact Stage 1 rational numerator. -/
def natStage1Num (k : Fin 13) : ℕ := (iimStage1Pair k).1

lemma natStage1Num_def (k : Fin 13) : natStage1Num k = (iimStage1Pair k).1 := rfl

/-- Exact Stage 1 rational denominator. -/
def natStage1Den (k : Fin 13) : ℕ := (iimStage1Pair k).2

lemma natStage1Den_def (k : Fin 13) : natStage1Den k = (iimStage1Pair k).2 := rfl

/-- Exact Stage 2 rational numerator. -/
def natStage2Num (k : Fin 13) : ℕ := iimOutputNat k * iimInterNat 0

/-- Exact Stage 2 rational denominator. -/
def natStage2Den (k : Fin 13) : ℕ := iimInterNat k * iimOutputNat 0

/-- Exact overall relational rational numerator. -/
def natRelNum (k : Fin 13) : ℕ := natStage1Num k * natStage2Num k

/-- Exact overall relational rational denominator. -/
def natRelDen (k : Fin 13) : ℕ := natStage1Den k * natStage2Den k

/-- Exact conventional CCR rational numerator. -/
def natCcrNum (k : Fin 13) : ℕ := iimOutputNat k * iimInputNat 0 (iimCcrPivotInput k)

/-- Exact conventional CCR rational denominator. -/
def natCcrDen (k : Fin 13) : ℕ := iimOutputNat 0 * iimInputNat k (iimCcrPivotInput k)

theorem natStage1Den_pos (k : Fin 13) : 0 < natStage1Den k := by
  have h : ∀ k : Fin 13, 0 < natStage1Den k := by decide
  exact h k

theorem natStage2Den_pos (k : Fin 13) : 0 < natStage2Den k := by
  have h : ∀ k : Fin 13, 0 < natStage2Den k := by decide
  exact h k

theorem natRelDen_pos (k : Fin 13) : 0 < natRelDen k := by
  have h : ∀ k : Fin 13, 0 < natRelDen k := by decide
  exact h k

theorem natCcrDen_pos (k : Fin 13) : 0 < natCcrDen k := by
  have h : ∀ k : Fin 13, 0 < natCcrDen k := by decide
  exact h k

lemma iimStage1Value_eq (k : Fin 13) :
    iimStage1Value k = (natStage1Num k : ℝ) / (natStage1Den k : ℝ) := rfl

lemma iimStage2Value_eq (k : Fin 13) :
    iimStage2Value k = (natStage2Num k : ℝ) / (natStage2Den k : ℝ) := by
  simp only [iimStage2Value, natStage2Num, natStage2Den, Nat.cast_mul]

lemma iimOverallRelValue_def (k : Fin 13) :
    iimOverallRelValue k = iimStage1Value k * iimStage2Value k := rfl

lemma iimOverallRelValue_eq (k : Fin 13) :
    iimOverallRelValue k = (natRelNum k : ℝ) / (natRelDen k : ℝ) := by
  simp only [iimOverallRelValue, iimStage1Value_eq, iimStage2Value_eq, natRelNum, natRelDen,
    Nat.cast_mul]
  ring

lemma iimOverallCcrValue_eq (k : Fin 13) :
    iimOverallCcrValue k = (natCcrNum k : ℝ) / (natCcrDen k : ℝ) := by
  simp only [iimOverallCcrValue, natCcrNum, natCcrDen, Nat.cast_mul]

private lemma stage1_cert {n m : ℕ} (x : Fin n → Fin m → ℕ) (z : Fin n → ℕ)
    (k : Fin n) (nu : Fin m → ℕ) (nw Dp : ℕ) (j₀ j₁ : Fin n) (nl₀ nl₁ Dl nt dt : ℕ)
    (hDp : 0 < Dp) (hDl : 0 < Dl) (hdt : 0 < dt)
    (hxk : ∑ i, x k i * nu i = Dp)
    (hprimal : ∀ j, z j * nw ≤ ∑ i, x j i * nu i)
    (hdual_x : ∀ i, dt * (nl₀ * x j₀ i + nl₁ * x j₁ i) ≤ nt * (Dl * x k i))
    (hdual_z : Dl * z k ≤ nl₀ * z j₀ + nl₁ * z j₁)
    (hobj : z k * nw * dt = nt * Dp) :
    ccrLinearEfficiency (fun j i ↦ (x j i : ℝ)) (fun j (_ : Fin 1) ↦ (z j : ℝ)) k 0 =
      (nt : ℝ) / (dt : ℝ) := by
  classical
  have hDpR : (0 : ℝ) < Dp := by exact_mod_cast hDp
  have hDlR : (0 : ℝ) < Dl := by exact_mod_cast hDl
  have hdtR : (0 : ℝ) < dt := by exact_mod_cast hdt
  let uR : Fin m → ℝ := fun i ↦ (nu i : ℝ) / (Dp : ℝ)
  let wR : Fin 1 → ℝ := fun _ ↦ (nw : ℝ) / (Dp : ℝ)
  let lamR : Fin n → ℝ := fun j ↦
    (if j = j₀ then (nl₀ : ℝ) / (Dl : ℝ) else 0) +
    (if j = j₁ then (nl₁ : ℝ) / (Dl : ℝ) else 0)
  have hsum_u : ∀ j, (fun j i ↦ (x j i : ℝ)) j ⬝ᵥ uR =
      (∑ i, (x j i : ℝ) * (nu i : ℝ)) / (Dp : ℝ) := fun j ↦ by
    simp only [dotProduct, uR, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  have hfeas : IsCcrLinearFeasible (fun j i ↦ (x j i : ℝ)) (fun j (_ : Fin 1) ↦ (z j : ℝ))
      k 0 uR wR := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ div_nonneg (Nat.cast_nonneg _) hDpR.le,
      fun _ ↦ div_nonneg (Nat.cast_nonneg _) hDpR.le⟩
    · rw [hsum_u, div_eq_one_iff_eq hDpR.ne']
      exact_mod_cast hxk
    · have hnat : (z j : ℝ) * (nw : ℝ) ≤ ∑ i, (x j i : ℝ) * (nu i : ℝ) := by
        exact_mod_cast hprimal j
      have hdiv := div_le_div_of_nonneg_right hnat hDpR.le
      have hdot : (fun j (_ : Fin 1) ↦ (z j : ℝ)) j ⬝ᵥ wR = (z j : ℝ) * (nw : ℝ) / (Dp : ℝ) := by
        simp only [dotProduct, Fin.sum_univ_one, wR, mul_div_assoc']
      rw [hdot, hsum_u]
      linarith
  have hlam : ∀ j, 0 ≤ lamR j := fun j ↦ by
    dsimp only [lamR]
    refine add_nonneg ?_ ?_ <;> split_ifs <;> try exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) hDlR.le
    · exact div_nonneg (Nat.cast_nonneg _) hDlR.le
  have hx_cert : ∀ i, ∑ j, lamR j * (x j i : ℝ) ≤ ((nt : ℝ) / (dt : ℝ)) * (x k i : ℝ) := by
    intro i
    have hsum : ∑ j, lamR j * (x j i : ℝ) =
        ((nl₀ : ℝ) * (x j₀ i : ℝ) + (nl₁ : ℝ) * (x j₁ i : ℝ)) / (Dl : ℝ) := by
      simp only [lamR, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, div_le_iff₀ hDlR]
    have hnat : (dt : ℝ) * ((nl₀ : ℝ) * (x j₀ i : ℝ) + (nl₁ : ℝ) * (x j₁ i : ℝ)) ≤
        (nt : ℝ) * ((Dl : ℝ) * (x k i : ℝ)) := by exact_mod_cast hdual_x i
    have hdiv := div_le_div_of_nonneg_right hnat hdtR.le
    have hlhs : (dt : ℝ) * ((nl₀ : ℝ) * (x j₀ i : ℝ) + (nl₁ : ℝ) * (x j₁ i : ℝ)) / (dt : ℝ) =
        (nl₀ : ℝ) * (x j₀ i : ℝ) + (nl₁ : ℝ) * (x j₁ i : ℝ) := by field_simp [hdtR.ne']
    have hrhs : (nt : ℝ) * ((Dl : ℝ) * (x k i : ℝ)) / (dt : ℝ) =
        (nt : ℝ) / (dt : ℝ) * (x k i : ℝ) * (Dl : ℝ) := by ring
    linarith
  have hz_cert : ∀ r : Fin 1, (fun j (_ : Fin 1) ↦ (z j : ℝ)) k r ≤
      ∑ j, lamR j * (fun j (_ : Fin 1) ↦ (z j : ℝ)) j r := fun _ ↦ by
    have hsum : ∑ j, lamR j * (z j : ℝ) =
        ((nl₀ : ℝ) * (z j₀ : ℝ) + (nl₁ : ℝ) * (z j₁ : ℝ)) / (Dl : ℝ) := by
      simp only [lamR, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, le_div_iff₀ hDlR]
    have hnat : (Dl : ℝ) * (z k : ℝ) ≤ (nl₀ : ℝ) * (z j₀ : ℝ) + (nl₁ : ℝ) * (z j₁ : ℝ) := by
      exact_mod_cast hdual_z
    linarith
  refine le_antisymm
    (ccrLinearEfficiency_le_of_dualCertificate le_rfl hlam hx_cert hz_cert ⟨uR, wR, hfeas⟩) ?_
  have hval : ccrLinearObj (fun j (_ : Fin 1) ↦ (z j : ℝ)) k wR = (nt : ℝ) / (dt : ℝ) := by
    simp only [ccrLinearObj_def, dotProduct, Fin.sum_univ_one, wR]
    have hnat : (z k : ℝ) * (nw : ℝ) * (dt : ℝ) = (nt : ℝ) * (Dp : ℝ) := by exact_mod_cast hobj
    field_simp [hDpR.ne', hdtR.ne']
    linarith
  rw [← hval, ccrLinearEfficiency_def]
  exact le_csSup ⟨1, by rintro _ ⟨u', w', hf', rfl⟩; exact ccrLinearObj_le_one hf'⟩
    ⟨uR, wR, hfeas, rfl⟩

private lemma ccr_single_cert {n m : ℕ} (x : Fin n → Fin m → ℕ) (y : Fin n → ℕ)
    (k j₀ : Fin n) (ai : Fin m)
    (hxk : 0 < x k ai) (hy0 : 0 < y j₀) (hx0 : 0 < x j₀ ai)
    (hprimal : ∀ j, y j * x j₀ ai ≤ y j₀ * x j ai)
    (hdual : ∀ i, y k * x j₀ i * x k ai ≤ y k * x j₀ ai * x k i) :
    ccrLinearEfficiency (fun j i ↦ (x j i : ℝ)) (fun j (_ : Fin 1) ↦ (y j : ℝ)) k 0 =
      ((y k : ℝ) * (x j₀ ai : ℝ)) / ((y j₀ : ℝ) * (x k ai : ℝ)) := by
  classical
  have hxkR : (0 : ℝ) < x k ai := by exact_mod_cast hxk
  have hy0R : (0 : ℝ) < y j₀ := by exact_mod_cast hy0
  have hx0R : (0 : ℝ) < x j₀ ai := by exact_mod_cast hx0
  let uR : Fin m → ℝ := fun i ↦ if i = ai then 1 / (x k ai : ℝ) else 0
  let vR : Fin 1 → ℝ := fun _ ↦ (x j₀ ai : ℝ) / ((y j₀ : ℝ) * (x k ai : ℝ))
  let lamR : Fin n → ℝ := fun j ↦ if j = j₀ then (y k : ℝ) / (y j₀ : ℝ) else 0
  have hfeas : IsCcrLinearFeasible (fun j i ↦ (x j i : ℝ)) (fun j (_ : Fin 1) ↦ (y j : ℝ))
      k 0 uR vR := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun _ ↦ div_nonneg hx0R.le (mul_pos hy0R hxkR).le⟩
    · simp only [dotProduct, uR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_one_div, div_self hxkR.ne']
    · have hdot_x : (fun j i ↦ (x j i : ℝ)) j ⬝ᵥ uR = (x j ai : ℝ) / (x k ai : ℝ) := by
        simp only [dotProduct, uR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, mul_one_div]
      have hdot_y : (fun j (_ : Fin 1) ↦ (y j : ℝ)) j ⬝ᵥ vR =
          (y j : ℝ) * (x j₀ ai : ℝ) / ((y j₀ : ℝ) * (x k ai : ℝ)) := by
        simp only [dotProduct, Fin.sum_univ_one, vR, mul_div_assoc']
      have hnat : (y j : ℝ) * (x j₀ ai : ℝ) ≤ (y j₀ : ℝ) * (x j ai : ℝ) := by
        exact_mod_cast hprimal j
      have hdiv := div_le_div_of_nonneg_right hnat (mul_pos hy0R hxkR).le
      rw [hdot_y, hdot_x]
      have hrhs : (y j₀ : ℝ) * (x j ai : ℝ) / ((y j₀ : ℝ) * (x k ai : ℝ)) =
          (x j ai : ℝ) / (x k ai : ℝ) := by field_simp [hy0R.ne', hxkR.ne']
      linarith
    · dsimp only [uR]; split_ifs
      · exact div_nonneg zero_le_one hxkR.le
      · exact le_rfl
  have hlam : ∀ j, 0 ≤ lamR j := fun j ↦ by
    dsimp only [lamR]; split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) hy0R.le
    · exact le_rfl
  have hx_cert : ∀ i, ∑ j, lamR j * (x j i : ℝ) ≤
      (((y k : ℝ) * (x j₀ ai : ℝ)) / ((y j₀ : ℝ) * (x k ai : ℝ))) * (x k i : ℝ) := by
    intro i
    have hsum : ∑ j, lamR j * (x j i : ℝ) = ((y k : ℝ) / (y j₀ : ℝ)) * (x j₀ i : ℝ) := by
      simp only [lamR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hden_pos : 0 < (y j₀ : ℝ) * (x k ai : ℝ) := mul_pos hy0R hxkR
    have hnat : (y k : ℝ) * (x j₀ i : ℝ) * (x k ai : ℝ) ≤
        (y k : ℝ) * (x j₀ ai : ℝ) * (x k i : ℝ) := by exact_mod_cast hdual i
    have hlhs : ((y k : ℝ) / (y j₀ : ℝ)) * (x j₀ i : ℝ) =
        ((y k : ℝ) * (x j₀ i : ℝ) * (x k ai : ℝ)) / ((y j₀ : ℝ) * (x k ai : ℝ)) := by
      field_simp [hy0R.ne', hxkR.ne']
    have hrhs : ((y k : ℝ) * (x j₀ ai : ℝ) / ((y j₀ : ℝ) * (x k ai : ℝ))) * (x k i : ℝ) =
        ((y k : ℝ) * (x j₀ ai : ℝ) * (x k i : ℝ)) / ((y j₀ : ℝ) * (x k ai : ℝ)) := by ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hnat hden_pos.le
  have hy_cert : ∀ r : Fin 1, (fun j (_ : Fin 1) ↦ (y j : ℝ)) k r ≤
      ∑ j, lamR j * (fun j (_ : Fin 1) ↦ (y j : ℝ)) j r := fun _ ↦ by
    have hsum : ∑ j, lamR j * (y j : ℝ) = ((y k : ℝ) / (y j₀ : ℝ)) * (y j₀ : ℝ) := by
      simp only [lamR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, div_mul_cancel₀ _ hy0R.ne']
  refine le_antisymm
    (ccrLinearEfficiency_le_of_dualCertificate le_rfl hlam hx_cert hy_cert ⟨uR, vR, hfeas⟩) ?_
  have hval : ccrLinearObj (fun j (_ : Fin 1) ↦ (y j : ℝ)) k vR =
      ((y k : ℝ) * (x j₀ ai : ℝ)) / ((y j₀ : ℝ) * (x k ai : ℝ)) := by
    simp only [ccrLinearObj_def, dotProduct, Fin.sum_univ_one, vR]
    ring
  rw [← hval, ccrLinearEfficiency_def]
  exact le_csSup ⟨1, by rintro _ ⟨u', v', hf', rfl⟩; exact ccrLinearObj_le_one hf'⟩
    ⟨uR, vR, hfeas, rfl⟩

/-- Exact Stage 1 CCR efficiency `iimNetwork.stage1LinearEfficiency k 0 = iimStage1Value k`
(`Model 2`) for all 13 IIMs. -/
theorem iim_stage1_eq (k : Fin 13) : iimNetwork.stage1LinearEfficiency k 0 = iimStage1Value k := by
  rw [TwoStageNetwork.stage1LinearEfficiency_def, iimStage1Value_eq]
  change ccrLinearEfficiency (fun j i ↦ (iimInputNat j i : ℝ))
    (fun j (_ : Fin 1) ↦ (iimInterNat j : ℝ)) k 0 = (natStage1Num k : ℝ) / (natStage1Den k : ℝ)
  fin_cases k
  · exact stage1_cert iimInputNat iimInterNat 0 ![0, 232, 1409] 1146 186644 10 12 69984 10773
      46661 46413 93322 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact stage1_cert iimInputNat iimInterNat 1 ![0, 232, 1409] 1146 184686 10 12 13502 11223
      30781 8213 30781 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact stage1_cert iimInputNat iimInterNat 2 ![0, 232, 1409] 1146 150723 10 12 60536 31678
      50241 35908 50241 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact stage1_cert iimInputNat iimInterNat 3 ![0, 0, 65] 42 6760 12 12 89 0 65 1869 3380
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 4 ![1409, 11630706263, 0] 18032064228
      3260892180560 10 12 4317418608 1170057428 2145323803 7355184093 10726619015 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact stage1_cert iimInputNat iimInterNat 5 ![1409, 11630706263, 0] 18032064228
      2480132709227 10 12 1902319125846 505603012253 2480132709227 847507018716 2480132709227
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 6 ![0, 27, 0] 13 351 6 6 1 0 1 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 7 ![49, 19655404131, 0] 10690076879
      450354557666 6 10 2591940675 126351126650 225177278833 267251921975 450354557666 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact stage1_cert iimInputNat iimInterNat 8 ![0, 984, 49] 550 22428 6 10 520 1380 1869 5500
      5607 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 9 ![1409, 11630706263, 0] 18032064228
      1100269438448 10 12 87539765541 139637172584 275067359612 211876754679 275067359612
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 10 ![0, 984, 49] 550 24200 6 10 0 1 1 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 11 ![1409, 11630706263, 0] 18032064228
      1103864409179 10 12 210388695906 384041447149 1103864409179 558993991068 1103864409179
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact stage1_cert iimInputNat iimInterNat 12 ![0, 0, 65] 42 2730 12 12 1 0 1 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)

private lemma iim_d1_min_ratio (j : Fin 13) :
    iimNetwork.intermediates 0 0 / iimNetwork.outputs 0 0 ≤
      iimNetwork.intermediates j 0 / iimNetwork.outputs j 0 := by
  have hnat : ∀ j : Fin 13, iimInterNat 0 * iimOutputNat j ≤ iimInterNat j * iimOutputNat 0 := by
    decide
  have hy0 : (0 : ℝ) < (iimOutputNat 0 : ℝ) := by
    simpa [iimNetwork_outputs_apply] using iimNetwork_outputs_pos 0 0
  have hyj : (0 : ℝ) < (iimOutputNat j : ℝ) := by
    simpa [iimNetwork_outputs_apply] using iimNetwork_outputs_pos j 0
  rw [iimNetwork_intermediates_apply, iimNetwork_intermediates_apply,
    iimNetwork_outputs_apply, iimNetwork_outputs_apply, div_le_div_iff₀ hy0 hyj]
  exact_mod_cast hnat j

/-- Exact Model 6 overall relational efficiency, Model 7 Stage 1 efficiency, and Model 8 Stage 2
efficiency simultaneously for all 13 IIMs. -/
theorem iim_relational_model7_model8_eq (k : Fin 13) :
    iimNetwork.relationalLinearEfficiency k 0 = iimOverallRelValue k ∧
      iimNetwork.model7Stage1Efficiency k (iimNetwork.relationalLinearEfficiency k 0) 0 =
        iimStage1Value k ∧
      iimNetwork.model8Stage2Efficiency k (iimNetwork.relationalLinearEfficiency k 0) 0 =
        iimStage2Value k := by
  have hsingle := iimNetwork.relationalLinearEfficiency_singleIO_eq (k₀ := 0) k
    iimNetwork_inputs_pos (fun j ↦ iimNetwork_intermediates_pos j 0)
    (fun j ↦ iimNetwork_outputs_pos j 0) iim_d1_min_ratio
  dsimp only at hsingle
  have he2 :
      (iimNetwork.outputs k 0 / iimNetwork.intermediates k 0) *
        (iimNetwork.intermediates 0 0 / iimNetwork.outputs 0 0) = iimStage2Value k := by
    simp only [iimStage2Value, iimNetwork_outputs_apply, iimNetwork_intermediates_apply]
    ring
  rw [he2, iim_stage1_eq k] at hsingle
  simpa only [iimOverallRelValue] using hsingle

/-- Exact `Model 6` overall relational efficiency $E_k$ (`Table 2`) for each IIM. -/
theorem iim_relational_eq (k : Fin 13) :
    iimNetwork.relationalLinearEfficiency k 0 = iimOverallRelValue k :=
  (iim_relational_model7_model8_eq k).1

/-- Exact `Model 7` Stage 1 efficiency $E_k^1$ (`Table 2`) for each IIM. -/
theorem iim_model7_eq (k : Fin 13) :
    iimNetwork.model7Stage1Efficiency k (iimNetwork.relationalLinearEfficiency k 0) 0 =
      iimStage1Value k :=
  (iim_relational_model7_model8_eq k).2.1

/-- Exact `Model 8` Stage 2 efficiency $E_k^2$ (`Table 2`) for each IIM. -/
theorem iim_model8_eq (k : Fin 13) :
    iimNetwork.model8Stage2Efficiency k (iimNetwork.relationalLinearEfficiency k 0) 0 =
      iimStage2Value k :=
  (iim_relational_model7_model8_eq k).2.2

/-- Exact conventional CCR DEA efficiency $E_k^{\mathrm{CCR}}$ (`Model 1`, `Table 3`) for all
13 IIMs. -/
theorem iim_overallCcr_eq (k : Fin 13) :
    iimNetwork.overallCcrLinearEfficiency k 0 = iimOverallCcrValue k := by
  rw [TwoStageNetwork.overallCcrLinearEfficiency_def]
  change ccrLinearEfficiency (fun j i ↦ (iimInputNat j i : ℝ))
    (fun j (_ : Fin 1) ↦ (iimOutputNat j : ℝ)) k 0 = iimOverallCcrValue k
  have hprimal : ∀ k j : Fin 13,
      iimOutputNat j * iimInputNat 0 (iimCcrPivotInput k) ≤
        iimOutputNat 0 * iimInputNat j (iimCcrPivotInput k) := by decide
  have hdual : ∀ (k : Fin 13) (i : Fin 3),
      iimOutputNat k * iimInputNat 0 i * iimInputNat k (iimCcrPivotInput k) ≤
        iimOutputNat k * iimInputNat 0 (iimCcrPivotInput k) * iimInputNat k i := by decide
  have hxk : ∀ k : Fin 13, 0 < iimInputNat k (iimCcrPivotInput k) := by decide
  have hy0 : 0 < iimOutputNat 0 := by decide
  have hx0 : ∀ k : Fin 13, 0 < iimInputNat 0 (iimCcrPivotInput k) := by decide
  exact ccr_single_cert iimInputNat iimOutputNat k 0 (iimCcrPivotInput k)
    (hxk k) hy0 (hx0 k) (hprimal k) (hdual k)

end ExactValues

end Papers.arxiv_2206_01561
