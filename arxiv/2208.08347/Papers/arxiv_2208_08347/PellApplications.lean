module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v1),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_08347.PICFClassification
public import Papers.arxiv_2208_08347.PellFundamental
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic

/-!
# Regular PCF Expansions and Fundamental Solutions of Signed Pell Equations

Formalizes Section 4.3 of Kanamura and Yoshizaki (`arXiv:2208.08347v1`) under standard Lean
axioms: the six regular periodic continued fraction (RPCF) expansions for negative-parameter cases
of `m₂(s, t)`, `m₂'(s, t)`, and `m₃(s, t)`, explicit convergent formulas matching the `(l - 1)`-th
convergents of the `(1, l)`-type PICF expansions, the sharp characterizations of when those
convergents yield fundamental solutions of the signed Pell equation `x² - m y² = ±1`, and
genuine-carrier counterexample witnesses for four boundary parameter omissions in the compiled
source.

## Main declarations

- **RPCF expansions**: `rpcf_polyM2_ge_two`, `rpcf_polyM2_ge_two_neg_one`, `rpcf_polyM2_one`,
  `rpcf_polyM2Prime_ge_three`, `rpcf_polyM2Prime_two`, `rpcf_polyM2Prime_one`,
  `rpcf_polyM3_neg_pos`.
- **Explicit convergent coordinates and `(l - 1)`-th convergent identities**: `pellX2`, `pellY2`,
  `pellX2Prime`, `pellY2Prime`, `pellX3`, `pellY3`, `conv0_type11`, `conv1_type12_1`,
  `conv1_type12_2`, `conv2_type13`, `conv2_newPICF1_Q`, `conv2_newPICF1_R`, `conv2_newPICF2_O`,
  `conv2_newPICF2_L`.
- **Fundamental-solution characterizations**: `isFundamentalSignedPell_polyM1`,
  `isFundamentalSignedPell_polyM2_iff`, `isFundamentalSignedPell_polyM2`,
  `isFundamentalSignedPell_polyM2Prime_iff`, `isFundamentalSignedPell_polyM2Prime`,
  `isFundamentalSignedPell_polyM3`, `not_isFundamentalSignedPell_polyM3_t_zero`,
  `isFundamentalSignedPell_polyM3_iff`, `not_fundamental_conv1_polyM2_iff`,
  `fundamental_conv0_polyM2_of_t_neg_one`, `fundamental_conv1_polyM2Prime_iff`,
  `fundamental_conv2_polyM3_P`, `fundamental_conv2_polyM3_Q`, `fundamental_conv2_polyM3_R`,
  `fundamental_conv2_polyM3_O`, `fundamental_conv2_polyM3_L`,
  `not_fundamental_conv2_sqrt_two_O`, `not_fundamental_conv2_sqrt_two_L`.
- **Counterexample witnesses**: `counterexample_maintheorem2_polyM2_t_one`,
  `counterexample_maintheorem2_polyM2_one_neg_two`,
  `counterexample_maintheorem2_polyM2Prime_two_neg_one`,
  `counterexample_maintheorem2_polyM3_two_zero`.

## Source correspondence

In `contifrac_third_draft_ver2.tex` (`arXiv:2208.08347v1`):
- Section 4.3 (Lemma 4.1, Equations (4.1)–(4.3)):
  `rpcf_polyM2_ge_two`..`rpcf_polyM3_neg_pos`.
- Section 1 & Section 4.3 (Theorem 1.5 and the `0`-th convergent remark):
  `not_fundamental_conv1_polyM2_iff`, `fundamental_conv0_polyM2_of_t_neg_one`,
  `fundamental_conv1_polyM2Prime_iff`, `fundamental_conv2_polyM3_P`..`fundamental_conv2_polyM3_L`,
  `not_fundamental_conv2_sqrt_two_O`, `not_fundamental_conv2_sqrt_two_L`.
- Section 1 & Section 4.3 (Corollary 1.6): `pellX2`..`pellY3`,
  `isFundamentalSignedPell_polyM2_iff`..`isFundamentalSignedPell_polyM3_iff`.
-/

public section

open GenContFract (continuantMatrix continuantMatrix_nil continuantMatrix_cons
  continuantMatrix_singleton continuantMatrix_append simpStepMatrix simpStepMatrix_zero_zero
  simpStepMatrix_zero_one simpStepMatrix_one_zero simpStepMatrix_one_one)
open Pell

namespace Papers.arxiv_2208_08347

/-! ### Private Matrix and RPCF Bridges -/

private lemma pcfMatrixE_one_entries_int (y₁ : ℤ) (per : List ℤ) :
    let M := continuantMatrix per
    pcfMatrixE [y₁] per = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ * M 0 1 + M 1 1
      | 0, 1 => y₁ * M 0 0 + M 1 0 - y₁ ^ 2 * M 0 1 - y₁ * M 1 1
      | 1, 0 => M 0 1 | 1, 1 => M 0 0 - y₁ * M 0 1 := by
  dsimp only
  have hinv : continuantMatrix ([0, -y₁, 0] : List ℤ) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -y₁ := by
    ext i j; rw [continuantMatrix_cons, continuantMatrix_cons, continuantMatrix_singleton]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  rw [pcfMatrixE_eq_conj, continuantMatrix_singleton,
    show ([0] ++ [y₁].reverse.map (-·) ++ [0] : List ℤ) = [0, -y₁, 0] by simp, hinv]
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma pcfMatrixE_quad_symm (a b : ℤ) :
    pcfMatrixE [a] [1, b, 1, 2 * a] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a * (b + 2) + (b + 1)
      | 0, 1 => (b + 2) * a ^ 2 + 2 * (b + 1) * a + b
      | 1, 0 => b + 2
      | 1, 1 => a * (b + 2) + (b + 1) := by
  have hM : continuantMatrix ([1, b, 1, 2 * a] : List ℤ) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * a * b + 4 * a + b + 1 | 0, 1 => b + 2
      | 1, 0 => 2 * a * b + 2 * a + b | 1, 1 => b + 1 := by
    ext i j
    simp only [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [pcfMatrixE_one_entries_int, hM]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma pcfMatrixE_quint_symm (a b : ℤ) :
    pcfMatrixE [a] [1, b, b, 1, 2 * a] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a * ((b + 1) ^ 2 + 1) + b * (b + 1) + 1
      | 0, 1 => a ^ 2 * ((b + 1) ^ 2 + 1) + 2 * a * (b * (b + 1) + 1) + b ^ 2 + 1
      | 1, 0 => (b + 1) ^ 2 + 1
      | 1, 1 => a * ((b + 1) ^ 2 + 1) + b * (b + 1) + 1 := by
  have hM4 : continuantMatrix ([1, b, b, 1] : List ℤ) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (b + 1) ^ 2 + 1 | 0, 1 => b * (b + 1) + 1
      | 1, 0 => b * (b + 1) + 1 | 1, 1 => b ^ 2 + 1 := by
    ext i j
    simp only [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hM5 : continuantMatrix ([1, b, b, 1, 2 * a] : List ℤ) =
      continuantMatrix [1, b, b, 1] * simpStepMatrix (2 * a) := by
    rw [show ([1, b, b, 1, 2 * a] : List ℤ) = [1, b, b, 1] ++ [2 * a] from rfl,
      continuantMatrix_append, continuantMatrix_singleton]
  rw [pcfMatrixE_one_entries_int, hM5, hM4]
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma continuantMatrix_pair_fst (a b : ℤ) :
    continuantMatrix [a, b] 0 0 = a * b + 1 ∧ continuantMatrix [a, b] 1 0 = b := by
  have hm : continuantMatrix [a, b] = simpStepMatrix a * simpStepMatrix b := by
    rw [continuantMatrix_cons, continuantMatrix_singleton]
  rw [hm]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
    simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one]
  exact ⟨by ring, by ring⟩

private lemma continuantMatrix_quad_fst (a b c d : ℤ) :
    continuantMatrix [a, b, c, d] 0 0 =
        ((a * b + 1) * c + a) * d + (a * b + 1) ∧
      continuantMatrix [a, b, c, d] 1 0 = (b * c + 1) * d + b := by
  have hm : continuantMatrix [a, b, c, d] =
      (simpStepMatrix a * simpStepMatrix b) * (simpStepMatrix c * simpStepMatrix d) := by
    rw [continuantMatrix_cons, continuantMatrix_cons, continuantMatrix_cons,
      continuantMatrix_singleton, mul_assoc]
  rw [hm]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
    simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one]
  exact ⟨by ring, by ring⟩

private lemma isRegularCFSeq_periodicSeq_one (a0 : ℤ) {per : List ℤ} (hper : per ≠ [])
    (hpos : ∀ a ∈ per, 1 ≤ a) : IsRegularCFSeq (periodicSeq [a0] per hper) := by
  rw [isRegularCFSeq_def]
  intro n hn
  rw [periodicSeq_of_le [a0] per hper (show [a0].length ≤ n by simpa using hn)]
  exact hpos _ (List.getElem_mem _)

private lemma isFundamentalSignedPell_of_picf_regular_last_gt {m : ℤ} (hm : 2 ≤ m)
    (hsq : ¬ IsSquare m) {a0 : ℤ} {per : List ℤ} (hper : per ≠ [])
    (hpos : ∀ a ∈ per, 1 ≤ a)
    (hlast : ∀ i (hi : i < per.length - 1),
      per[i] < per[per.length - 1]'(by have := List.length_pos_of_ne_nil hper; omega))
    (hconv : PICFConvergesTo [a0] per hper (Real.sqrt (m : ℝ))) :
    let M := continuantMatrix (a0 :: per.dropLast)
    IsFundamentalSignedPell m (M 0 0) (M 1 0) := by
  have hL : 0 < per.length := List.length_pos_of_ne_nil hper
  have hmin : ∀ d (hd : 0 < d) (hdl : d < per.length),
      ¬ (∀ i (hi : i < per.length), per[i] = per[i % d]'((Nat.mod_lt i hd).trans hdl)) := by
    intro d hd hdl hrep
    have hk : per.length - 1 < per.length := by omega
    have hmod_lt : (per.length - 1) % d < per.length - 1 :=
      lt_of_lt_of_le (Nat.mod_lt _ hd) (by omega)
    have hlt := hlast ((per.length - 1) % d) hmod_lt
    have heq := hrep (per.length - 1) hk
    omega
  exact isFundamentalSignedPell_of_rpcf_sqrt hm hsq hper hpos hmin
    (infEvalInt_eq_of_picfConvergesTo_regular a0 hper hpos hconv)

/-! ### Regular PCF Expansions for Negative Parameters -/

section RPCFExpansions

/-- Regular PCF expansion of `√(m₂(s, t))` for `s ≥ 2` and `t < 0`:
`[-st - 1, \overline{1, 2s - 2, 1, 2(-st - 1)}]` (minimal period `4` iff `t ≠ -1`). -/
theorem rpcf_polyM2_ge_two {s t : ℤ} (hs : 2 ≤ s) (ht : t < 0) :
    PICFConvergesTo [-s * t - 1] [1, 2 * s - 2, 1, 2 * (-s * t - 1)] (by simp)
        (Real.sqrt (polyM2 s t : ℝ)) ∧
      IsRegularCFSeq
        (periodicSeq [-s * t - 1] [1, 2 * s - 2, 1, 2 * (-s * t - 1)] (by simp)) ∧
      (HasMinimalPeriod [1, 2 * s - 2, 1, 2 * (-s * t - 1)] ↔ t ≠ -1) := by
  have hm_pos : 0 < polyM2 s t := by
    rw [polyM2_def]
    have h4 : 4 ≤ s ^ 2 := by nlinarith
    have hm1 : 1 ≤ -t := by omega
    nlinarith [mul_le_mul_of_nonneg_left h4 (by omega : 0 ≤ -t),
      mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ s ^ 2 * (-t))]
  have hE := pcfMatrixE_quad_symm (-s * t - 1) (2 * s - 2)
  have hV : InPCFVariety (polyM2 s t) [-s * t - 1] [1, 2 * s - 2, 1, 2 * (-s * t - 1)] := by
    rw [inPCFVariety_def, hE, polyM2_def]; simp; ring
  have he_pos : 0 < pcfMatrixE [-s * t - 1] [1, 2 * s - 2, 1, 2 * (-s * t - 1)] 0 0 *
      pcfMatrixE [-s * t - 1] [1, 2 * s - 2, 1, 2 * (-s * t - 1)] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]
    have h00 : 0 < (-s * t - 1) * (2 * s - 2 + 2) + (2 * s - 2 + 1) := by
      have hst : 2 ≤ -s * t := by nlinarith
      nlinarith
    have h10 : 0 < 2 * s - 2 + 2 := by omega
    exact mul_pos h00 h10
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2 (by omega) ht.ne hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> nlinarith
  · rw [hasMinimalPeriod_quad_iff]
    constructor
    · intro h ht1; subst ht1; exact h ⟨rfl, by ring⟩
    · intro hne ⟨_, heq⟩
      have hfac : 2 * s * (t + 1) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with h2s | ht0 <;> omega

/-- Minimal-period-2 RPCF expansion of `√(m₂(s, -1))` for `s ≥ 2`:
`[s - 1, \overline{1, 2s - 2}]`. -/
theorem rpcf_polyM2_ge_two_neg_one {s : ℤ} (hs : 2 ≤ s) :
    PICFConvergesTo [s - 1] [1, 2 * s - 2] (by simp) (Real.sqrt (polyM2 s (-1) : ℝ)) ∧
      IsRegularCFSeq (periodicSeq [s - 1] [1, 2 * s - 2] (by simp)) ∧
      HasMinimalPeriod [1, 2 * s - 2] := by
  have hm_pos : 0 < polyM2 s (-1) := by rw [polyM2_def]; nlinarith
  have hE := pcfMatrixE_one_two (s - 1) 1 (2 * s - 2)
  have hV : InPCFVariety (polyM2 s (-1)) [s - 1] [1, 2 * s - 2] := by
    rw [inPCFVariety_one_two_iff, polyM2_def]; exact ⟨by ring, by ring⟩
  have he_pos : 0 < pcfMatrixE [s - 1] [1, 2 * s - 2] 0 0 *
      pcfMatrixE [s - 1] [1, 2 * s - 2] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]; nlinarith
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2 (by omega) (by norm_num) hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_,
    by rw [hasMinimalPeriod_pair_iff]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> omega

/-- Regular PCF expansion of `√(m₂(1, t))` for `t ≤ -2`:
`[-t - 1, \overline{2, -2t - 2}]` (minimal period `2` iff `t ≠ -2`). -/
theorem rpcf_polyM2_one {t : ℤ} (ht : t ≤ -2) :
    PICFConvergesTo [-t - 1] [2, -2 * t - 2] (by simp) (Real.sqrt (polyM2 1 t : ℝ)) ∧
      IsRegularCFSeq (periodicSeq [-t - 1] [2, -2 * t - 2] (by simp)) ∧
      (HasMinimalPeriod [2, -2 * t - 2] ↔ t ≠ -2) := by
  have hm_pos : 0 < polyM2 1 t := by rw [polyM2_def]; nlinarith
  have hE := pcfMatrixE_one_two (-t - 1) 2 (-2 * t - 2)
  have hV : InPCFVariety (polyM2 1 t) [-t - 1] [2, -2 * t - 2] := by
    rw [inPCFVariety_one_two_iff, polyM2_def]; exact ⟨by ring, by ring⟩
  have he_pos : 0 < pcfMatrixE [-t - 1] [2, -2 * t - 2] 0 0 *
      pcfMatrixE [-t - 1] [2, -2 * t - 2] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]; omega
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2 one_ne_zero (by omega) hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_,
    by rw [hasMinimalPeriod_pair_iff]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> omega

/-- Regular PCF expansion of `√(m₂'(s, t))` for `s ≥ 3` and `t < 0`:
`[-st - 1, \overline{1, s - 2, 1, 2(-st - 1)}]` (always minimal period `4`). -/
theorem rpcf_polyM2Prime_ge_three {s t : ℤ} (hs : 3 ≤ s) (ht : t < 0) :
    PICFConvergesTo [-s * t - 1] [1, s - 2, 1, 2 * (-s * t - 1)] (by simp)
        (Real.sqrt (polyM2Prime s t : ℝ)) ∧
      IsRegularCFSeq
        (periodicSeq [-s * t - 1] [1, s - 2, 1, 2 * (-s * t - 1)] (by simp)) ∧
      HasMinimalPeriod [1, s - 2, 1, 2 * (-s * t - 1)] := by
  have hm_pos : 0 < polyM2Prime s t := by
    rw [polyM2Prime_def]
    have h9 : 9 ≤ s ^ 2 := by nlinarith
    have hm1 : 1 ≤ -t := by omega
    nlinarith [mul_le_mul_of_nonneg_left h9 (by omega : 0 ≤ -t),
      mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ s ^ 2 * (-t))]
  have hE := pcfMatrixE_quad_symm (-s * t - 1) (s - 2)
  have hV : InPCFVariety (polyM2Prime s t) [-s * t - 1] [1, s - 2, 1, 2 * (-s * t - 1)] := by
    rw [inPCFVariety_def, hE, polyM2Prime_def]; simp; ring
  have he_pos : 0 < pcfMatrixE [-s * t - 1] [1, s - 2, 1, 2 * (-s * t - 1)] 0 0 *
      pcfMatrixE [-s * t - 1] [1, s - 2, 1, 2 * (-s * t - 1)] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]
    have h00 : 0 < (-s * t - 1) * (s - 2 + 2) + (s - 2 + 1) := by
      have hst : 3 ≤ -s * t := by nlinarith
      nlinarith
    have h10 : 0 < s - 2 + 2 := by omega
    exact mul_pos h00 h10
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2Prime (by omega) ht.ne hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> nlinarith
  · rw [hasMinimalPeriod_quad_iff]
    rintro ⟨_, heq⟩
    have hfac : s * (2 * t + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hs0 | ht0 <;> omega

/-- Regular PCF expansion of `√(m₂'(2, t))` for `t < 0`:
`[-2t - 1, \overline{2, 2(-2t - 1)}]` (minimal period `2` iff `t ≠ -1`). -/
theorem rpcf_polyM2Prime_two {t : ℤ} (ht : t < 0) :
    PICFConvergesTo [-2 * t - 1] [2, 2 * (-2 * t - 1)] (by simp)
        (Real.sqrt (polyM2Prime 2 t : ℝ)) ∧
      IsRegularCFSeq (periodicSeq [-2 * t - 1] [2, 2 * (-2 * t - 1)] (by simp)) ∧
      (HasMinimalPeriod [2, 2 * (-2 * t - 1)] ↔ t ≠ -1) := by
  have hm_pos : 0 < polyM2Prime 2 t := by rw [polyM2Prime_def]; nlinarith
  have hE := pcfMatrixE_one_two (-2 * t - 1) 2 (2 * (-2 * t - 1))
  have hV : InPCFVariety (polyM2Prime 2 t) [-2 * t - 1] [2, 2 * (-2 * t - 1)] := by
    rw [inPCFVariety_one_two_iff, polyM2Prime_def]; exact ⟨by ring, by ring⟩
  have he_pos : 0 < pcfMatrixE [-2 * t - 1] [2, 2 * (-2 * t - 1)] 0 0 *
      pcfMatrixE [-2 * t - 1] [2, 2 * (-2 * t - 1)] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]; omega
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2Prime (by norm_num) ht.ne hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_,
    by rw [hasMinimalPeriod_pair_iff]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> omega

/-- Regular PCF expansion of `√(m₂'(1, t))` for `t ≤ -3`:
`[-t - 2, \overline{1, 2(-t - 2)}]` (always minimal period `2`). -/
theorem rpcf_polyM2Prime_one {t : ℤ} (ht : t ≤ -3) :
    PICFConvergesTo [-t - 2] [1, 2 * (-t - 2)] (by simp) (Real.sqrt (polyM2Prime 1 t : ℝ)) ∧
      IsRegularCFSeq (periodicSeq [-t - 2] [1, 2 * (-t - 2)] (by simp)) ∧
      HasMinimalPeriod [1, 2 * (-t - 2)] := by
  have hm_pos : 0 < polyM2Prime 1 t := by rw [polyM2Prime_def]; nlinarith
  have hE := pcfMatrixE_one_two (-t - 2) 1 (2 * (-t - 2))
  have hV : InPCFVariety (polyM2Prime 1 t) [-t - 2] [1, 2 * (-t - 2)] := by
    rw [inPCFVariety_one_two_iff, polyM2Prime_def]; exact ⟨by ring, by ring⟩
  have he_pos : 0 < pcfMatrixE [-t - 2] [1, 2 * (-t - 2)] 0 0 *
      pcfMatrixE [-t - 2] [1, 2 * (-t - 2)] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]; omega
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM2Prime one_ne_zero (by omega) hm_pos) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun a ha ↦ ?_,
    by rw [hasMinimalPeriod_pair_iff]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> omega

/-- Regular PCF expansion of `√(m₃(s, t))` for `s < 0` and `t > 0`:
`[s + (4s² + 1)t - 1, \overline{1, -2s - 1, -2s - 1, 1, 2(s + (4s² + 1)t - 1)}]`
(always minimal period `5`). -/
theorem rpcf_polyM3_neg_pos {s t : ℤ} (hs : s < 0) (ht : 0 < t) :
    let a := s + (4 * s ^ 2 + 1) * t - 1
    let b := -2 * s - 1
    PICFConvergesTo [a] [1, b, b, 1, 2 * a] (by simp) (Real.sqrt (polyM3 s t : ℝ)) ∧
      IsRegularCFSeq (periodicSeq [a] [1, b, b, 1, 2 * a] (by simp)) ∧
      HasMinimalPeriod [1, b, b, 1, 2 * a] := by
  dsimp only
  set a : ℤ := s + (4 * s ^ 2 + 1) * t - 1
  set b : ℤ := -2 * s - 1
  have ha_ge3 : 3 ≤ a := by dsimp only [a]; nlinarith [sq_nonneg s]
  have hb_ge1 : 1 ≤ b := by dsimp only [b]; omega
  have hm_pos : 0 < polyM3 s t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl hs.ne))
  have hE := pcfMatrixE_quint_symm a b
  have hV : InPCFVariety (polyM3 s t) [a] [1, b, b, 1, 2 * a] := by
    rw [inPCFVariety_def, hE, polyM3_def]; dsimp only [a, b]; simp; ring
  have he_pos : 0 < pcfMatrixE [a] [1, b, b, 1, 2 * a] 0 0 *
      pcfMatrixE [a] [1, b, b, 1, 2 * a] 1 0 := by
    rw [hE]; simp only [Matrix.of_apply]
    have h1 : 0 < (b + 1) ^ 2 + 1 := by positivity
    have h2 : 0 < a * ((b + 1) ^ 2 + 1) + b * (b + 1) + 1 := by nlinarith
    exact mul_pos h2 h1
  refine ⟨picfConvergesTo_sqrt_of_inPCFVariety_pos hm_pos
      (not_isSquare_polyM3 (Or.inl hs.ne)) (by simp) hV he_pos,
    isRegularCFSeq_periodicSeq_one _ (by simp) fun c hc ↦ ?_,
    by rw [hasMinimalPeriod_quint_iff]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

end RPCFExpansions

/-! ### Explicit Convergent Coordinates and Convergent Identities -/

section ConvergentFormulas

/-- Explicit `x`-coordinate `x₂(s, t) = 2 s² t + 1` of the 1st convergent for `m₂(s, t)`. -/
def pellX2 (s t : ℤ) : ℤ := 2 * s ^ 2 * t + 1
theorem pellX2_def (s t : ℤ) : pellX2 s t = 2 * s ^ 2 * t + 1 := by rfl

/-- Explicit `y`-coordinate `y₂(s) = 2 s` of the 1st convergent for `m₂(s, t)`. -/
def pellY2 (s : ℤ) : ℤ := 2 * s
theorem pellY2_def (s : ℤ) : pellY2 s = 2 * s := by rfl

/-- Explicit `x`-coordinate `x₂'(s, t) = s² t + 1` of the 1st convergent for `m₂'(s, t)`. -/
def pellX2Prime (s t : ℤ) : ℤ := s ^ 2 * t + 1
theorem pellX2Prime_def (s t : ℤ) : pellX2Prime s t = s ^ 2 * t + 1 := by rfl

/-- Explicit `y`-coordinate `y₂'(s) = s` of the 1st convergent for `m₂'(s, t)`. -/
def pellY2Prime (s : ℤ) : ℤ := s
theorem pellY2Prime_def (s : ℤ) : pellY2Prime s = s := by rfl

/-- Explicit `x`-coordinate `x₃(s, t) = 16 t s⁴ + 4 s³ + 8 t s² + 3 s + t` of the 2nd convergent
for `m₃(s, t)`. -/
def pellX3 (s t : ℤ) : ℤ := 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t
theorem pellX3_def (s t : ℤ) :
    pellX3 s t = 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t := by rfl

/-- Explicit `y`-coordinate `y₃(s) = 4 s² + 1` of the 2nd convergent for `m₃(s, t)`. -/
def pellY3 (s : ℤ) : ℤ := 4 * s ^ 2 + 1
theorem pellY3_def (s : ℤ) : pellY3 s = 4 * s ^ 2 + 1 := by rfl

@[simp] theorem pellX2_neg_left (s t : ℤ) : pellX2 (-s) t = pellX2 s t := by
  simp only [pellX2_def]; ring
@[simp] theorem pellY2_neg (s : ℤ) : pellY2 (-s) = -pellY2 s := by
  simp only [pellY2_def]; ring
@[simp] theorem pellX2Prime_neg_left (s t : ℤ) : pellX2Prime (-s) t = pellX2Prime s t := by
  simp only [pellX2Prime_def]; ring
@[simp] theorem pellY2Prime_neg (s : ℤ) : pellY2Prime (-s) = -pellY2Prime s := by
  simp only [pellY2Prime_def]
@[simp] theorem pellX3_neg_neg (s t : ℤ) : pellX3 (-s) (-t) = -pellX3 s t := by
  simp only [pellX3_def]; ring
@[simp] theorem pellY3_neg (s : ℤ) : pellY3 (-s) = pellY3 s := by
  simp only [pellY3_def]; ring
@[simp] theorem pellX3_zero_left (t : ℤ) : pellX3 0 t = t := by
  simp only [pellX3_def]; ring
@[simp] theorem pellY3_zero : pellY3 0 = 1 := by
  simp only [pellY3_def]; norm_num

private lemma periodicSeq_one_zero {R : Type*} (a : R) (per : List R) (hper : per ≠ []) :
    periodicSeq [a] per hper 0 = a := by
  rw [periodicSeq_of_lt _ _ _ (by simp)]; rfl

private lemma periodicSeq_one_one {R : Type*} (a x : R) (rest : List R) :
    periodicSeq [a] (x :: rest) (List.cons_ne_nil x rest) 1 = x := by
  rw [periodicSeq_of_le _ _ _ (by simp)]; simp

private lemma periodicSeq_one_two {R : Type*} (a x y : R) (rest : List R) :
    periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _) 2 = y := by
  rw [periodicSeq_of_le _ _ _ (by simp)]; simp

private lemma conv2_periodicSeq_one (a x y : ℤ) (rest : List ℤ) :
    cfConvNum (periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _)) 2 =
        y * (a * x + 1) + a ∧
      cfConvDen (periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _)) 2 = y * x + 1 := by
  have h2 : (2 : ℕ) = 0 + 2 := rfl
  have h0 : periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _) 0 = a :=
    periodicSeq_one_zero _ _ _
  have h1 : periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _) 1 = x :=
    periodicSeq_one_one _ _ _
  have h2s : periodicSeq [a] (x :: y :: rest) (List.cons_ne_nil x _) 2 = y :=
    periodicSeq_one_two _ _ _ _
  constructor
  · rw [h2, cfConvNum_add_two, cfConvNum_one, cfConvNum_zero, h0, h1, h2s]
  · rw [h2, cfConvDen_add_two, cfConvDen_one, cfConvDen_zero, h1, h2s]

/-- The 0th convergent of `[t, \overline{2t}]` is `(t, 1)`. -/
theorem conv0_type11 (t : ℤ) :
    cfConvNum (periodicSeq [t] [2 * t] (by simp)) 0 = t ∧
      cfConvDen (periodicSeq [t] [2 * t] (by simp)) 0 = 1 := by
  simp [periodicSeq_one_zero]

/-- The 1st convergent of `[st, \overline{2s, 2st}]` is `(pellX2 s t, pellY2 s)`. -/
theorem conv1_type12_1 (s t : ℤ) :
    cfConvNum (periodicSeq [s * t] [2 * s, 2 * s * t] (by simp)) 1 = pellX2 s t ∧
      cfConvDen (periodicSeq [s * t] [2 * s, 2 * s * t] (by simp)) 1 = pellY2 s := by
  simp only [cfConvNum_one, cfConvDen_one, periodicSeq_one_zero, periodicSeq_one_one, pellX2_def,
    pellY2_def, and_true]
  ring

/-- The 1st convergent of `[st, \overline{s, 2st}]` is `(pellX2Prime s t, pellY2Prime s)`. -/
theorem conv1_type12_2 (s t : ℤ) :
    cfConvNum (periodicSeq [s * t] [s, 2 * s * t] (by simp)) 1 = pellX2Prime s t ∧
      cfConvDen (periodicSeq [s * t] [s, 2 * s * t] (by simp)) 1 = pellY2Prime s := by
  simp only [cfConvNum_one, cfConvDen_one, periodicSeq_one_zero, periodicSeq_one_one,
    pellX2Prime_def, pellY2Prime_def, and_true]
  ring

/-- The 2nd convergent of `[s + (4s² + 1)t, \overline{2s, 2s, 2(s + (4s² + 1)t)}]` is
`(pellX3 s t, pellY3 s)`. -/
theorem conv2_type13 (s t : ℤ) :
    cfConvNum (periodicSeq [s + (4 * s ^ 2 + 1) * t]
        [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] (by simp)) 2 = pellX3 s t ∧
      cfConvDen (periodicSeq [s + (4 * s ^ 2 + 1) * t]
        [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] (by simp)) 2 = pellY3 s := by
  obtain ⟨hn, hd⟩ := conv2_periodicSeq_one (s + (4 * s ^ 2 + 1) * t) (2 * s) (2 * s)
    [2 * (s + (4 * s ^ 2 + 1) * t)]
  rw [hn, hd, pellX3_def, pellY3_def]
  exact ⟨by ring, by ring⟩

/-- The 2nd convergent of `Q(t) = [-2 + t, \overline{1, -2, -1 + 2t}]` is `(-t, -1)`. -/
theorem conv2_newPICF1_Q (t : ℤ) :
    cfConvNum (periodicSeq [-2 + t] [1, -2, -1 + 2 * t] (by simp)) 2 = -t ∧
      cfConvDen (periodicSeq [-2 + t] [1, -2, -1 + 2 * t] (by simp)) 2 = -1 := by
  obtain ⟨hn, hd⟩ := conv2_periodicSeq_one (-2 + t) 1 (-2) [-1 + 2 * t]
  rw [hn, hd]
  exact ⟨by ring, by ring⟩

/-- The 2nd convergent of `R(t) = [-1 + t, \overline{2, -1, 1 + 2t}]` is `(-t, -1)`. -/
theorem conv2_newPICF1_R (t : ℤ) :
    cfConvNum (periodicSeq [-1 + t] [2, -1, 1 + 2 * t] (by simp)) 2 = -t ∧
      cfConvDen (periodicSeq [-1 + t] [2, -1, 1 + 2 * t] (by simp)) 2 = -1 := by
  obtain ⟨hn, hd⟩ := conv2_periodicSeq_one (-1 + t) 2 (-1) [1 + 2 * t]
  rw [hn, hd]
  exact ⟨by ring, by ring⟩

/-- The 2nd convergent of `O(t) = [2 + 5t, \overline{-2, 3, 3 + 10t}]` is
`(-pellX3 1 t, -pellY3 1) = (-25t - 7, -5)`. -/
theorem conv2_newPICF2_O (t : ℤ) :
    cfConvNum (periodicSeq [2 + 5 * t] [-2, 3, 3 + 10 * t] (by simp)) 2 = -pellX3 1 t ∧
      cfConvDen (periodicSeq [2 + 5 * t] [-2, 3, 3 + 10 * t] (by simp)) 2 = -pellY3 1 := by
  obtain ⟨hn, hd⟩ := conv2_periodicSeq_one (2 + 5 * t) (-2) 3 [3 + 10 * t]
  rw [hn, hd, pellX3_def, pellY3_def]
  exact ⟨by ring, by ring⟩

/-- The 2nd convergent of `L(t) = [1 + 5t, \overline{3, -2, 3 + 10t}]` is
`(-pellX3 1 t, -pellY3 1) = (-25t - 7, -5)`. -/
theorem conv2_newPICF2_L (t : ℤ) :
    cfConvNum (periodicSeq [1 + 5 * t] [3, -2, 3 + 10 * t] (by simp)) 2 = -pellX3 1 t ∧
      cfConvDen (periodicSeq [1 + 5 * t] [3, -2, 3 + 10 * t] (by simp)) 2 = -pellY3 1 := by
  obtain ⟨hn, hd⟩ := conv2_periodicSeq_one (1 + 5 * t) 3 (-2) [3 + 10 * t]
  rw [hn, hd, pellX3_def, pellY3_def]
  exact ⟨by ring, by ring⟩

end ConvergentFormulas

/-! ### Sharp Fundamental-Solution Characterizations -/

section FundamentalSolutions

/-- Classical `l = 1` case: `(t, 1)` is a fundamental solution of `x² - m₁(t) y² = ±1` for every
nonzero integer `t`. -/
theorem isFundamentalSignedPell_polyM1 {t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM1 t) t 1 :=
  isFundamentalSignedPell_of_y_eq_one (two_le_polyM1 ht) (not_isSquare_polyM1 ht)
    (Or.inr (by rw [polyM1_def]; ring))

private lemma isFundamentalSignedPell_polyM2_pos {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0)
    (hpos : 0 < polyM2 s t) (ht1 : t ≠ 1) (htn1 : t ≠ -1) (h12 : ¬ (s = 1 ∧ t = -2)) :
    IsFundamentalSignedPell (polyM2 s t) (pellX2 s t) (pellY2 s) := by
  have hm2 : 2 ≤ polyM2 s t := two_le_polyM2 hs.ne' ht hpos
  have hsq : ¬ IsSquare (polyM2 s t) := not_isSquare_polyM2 hs.ne' ht hpos
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · by_cases hs1 : s = 1
    · subst hs1
      have htle : t ≤ -3 := by
        rw [polyM2_def] at hpos
        have : t ≠ -2 := fun h ↦ h12 ⟨rfl, h⟩
        omega
      have hconv := (rpcf_polyM2_one (by omega : t ≤ -2)).1
      have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
        (fun a ha ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> omega)
        (fun i hi ↦ by
          change i < 1 at hi
          have : i = 0 := by omega
          subst this; simp; omega) hconv
      obtain ⟨h0, h1⟩ := continuantMatrix_pair_fst (-t - 1) 2
      have hM : continuantMatrix ([-t - 1, 2] : List ℤ) 0 0 = -pellX2 1 t ∧
          continuantMatrix ([-t - 1, 2] : List ℤ) 1 0 = pellY2 1 := by
        rw [h0, h1, pellX2_def, pellY2_def]; exact ⟨by ring, by ring⟩
      change IsFundamentalSignedPell (polyM2 1 t)
        (continuantMatrix ([-t - 1, 2] : List ℤ) 0 0)
        (continuantMatrix ([-t - 1, 2] : List ℤ) 1 0) at hfund
      rw [hM.1, hM.2] at hfund
      simpa using hfund.neg_left
    · have hs2 : 2 ≤ s := by omega
      have htle : t ≤ -2 := by omega
      have hconv := (rpcf_polyM2_ge_two hs2 ht_neg).1
      have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
        (fun a ha ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> nlinarith)
        (fun i hi ↦ by
          change i < 3 at hi
          interval_cases i <;> simp <;> nlinarith) hconv
      obtain ⟨h0, h1⟩ := continuantMatrix_quad_fst (-s * t - 1) 1 (2 * s - 2) 1
      have hM : continuantMatrix ([-s * t - 1, 1, 2 * s - 2, 1] : List ℤ) 0 0 = -pellX2 s t ∧
          continuantMatrix ([-s * t - 1, 1, 2 * s - 2, 1] : List ℤ) 1 0 = pellY2 s := by
        rw [h0, h1, pellX2_def, pellY2_def]; exact ⟨by ring, by ring⟩
      change IsFundamentalSignedPell (polyM2 s t)
        (continuantMatrix ([-s * t - 1, 1, 2 * s - 2, 1] : List ℤ) 0 0)
        (continuantMatrix ([-s * t - 1, 1, 2 * s - 2, 1] : List ℤ) 1 0) at hfund
      rw [hM.1, hM.2] at hfund
      simpa using hfund.neg_left
  · have ht2 : 2 ≤ t := by omega
    have hconv : PICFConvergesTo [s * t] [2 * s, 2 * s * t] (by simp)
        (Real.sqrt (polyM2 s t : ℝ)) := by
      have h := picfConvergesTo_type12_1 hs.ne' ht hpos
      rw [Int.sign_eq_one_of_pos (mul_pos hs ht_pos), Int.cast_one, one_mul] at h
      exact h
    have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
      (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> nlinarith)
      (fun i hi ↦ by
        change i < 1 at hi
        have : i = 0 := by omega
        subst this; simp; nlinarith) hconv
    obtain ⟨h0, h1⟩ := continuantMatrix_pair_fst (s * t) (2 * s)
    have hM : continuantMatrix ([s * t, 2 * s] : List ℤ) 0 0 = pellX2 s t ∧
        continuantMatrix ([s * t, 2 * s] : List ℤ) 1 0 = pellY2 s := by
      rw [h0, h1, pellX2_def, pellY2_def]; exact ⟨by ring, by ring⟩
    change IsFundamentalSignedPell (polyM2 s t)
      (continuantMatrix ([s * t, 2 * s] : List ℤ) 0 0)
      (continuantMatrix ([s * t, 2 * s] : List ℤ) 1 0) at hfund
    rwa [hM.1, hM.2] at hfund

/-- Sharp characterization of when `(pellX2 s t, pellY2 s) = (2s²t + 1, 2s)` is a fundamental
solution of `x² - m₂(s, t) y² = ±1` for nonzero integers `s, t` with `m₂(s, t) > 0`:
it holds if and only if `t ≠ 1`, `t ≠ -1`, and `¬ (|s| = 1 ∧ t = -2)`. -/
theorem isFundamentalSignedPell_polyM2_iff {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2 s t) :
    IsFundamentalSignedPell (polyM2 s t) (pellX2 s t) (pellY2 s) ↔
      t ≠ 1 ∧ t ≠ -1 ∧ ¬ (|s| = 1 ∧ t = -2) := by
  have hm2 : 2 ≤ polyM2 s t := two_le_polyM2 hs ht hpos
  have hsq : ¬ IsSquare (polyM2 s t) := not_isSquare_polyM2 hs ht hpos
  have habs_s : 1 ≤ |s| := Int.one_le_abs hs
  constructor
  · intro hfund
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      refine not_isFundamentalSignedPell_of_smaller_sol hm2 hsq
        ⟨|s|, 1, habs_s, le_rfl, ?_, ?_⟩ hfund
      · rw [pellY2_def, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; omega
      · rw [isSignedPellSolution_iff, polyM2_def, sq_abs]; right; ring
    · rintro rfl
      refine not_isFundamentalSignedPell_of_smaller_sol hm2 hsq
        ⟨|s|, 1, habs_s, le_rfl, ?_, ?_⟩ hfund
      · rw [pellY2_def, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; omega
      · rw [isSignedPellSolution_iff, polyM2_def, sq_abs]; left; ring
    · rintro ⟨hs1, rfl⟩
      refine not_isFundamentalSignedPell_of_smaller_sol hm2 hsq
        ⟨1, 1, le_rfl, le_rfl, ?_, ?_⟩ hfund
      · rw [pellY2_def, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), hs1]; norm_num
      · rw [isSignedPellSolution_iff, polyM2_def, ← sq_abs s, hs1]; right; norm_num
  · rintro ⟨ht1, htn1, h12⟩
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have h := isFundamentalSignedPell_polyM2_pos (s := -s) (by omega) ht
        (by rwa [polyM2_neg_left]) ht1 htn1
        (fun ⟨h1, h2⟩ ↦ h12 ⟨by rw [abs_of_neg hs_neg]; exact h1, h2⟩)
      rw [polyM2_neg_left, pellX2_neg_left, pellY2_neg] at h
      simpa using h.neg_right
    · exact isFundamentalSignedPell_polyM2_pos hs_pos ht hpos ht1 htn1
        (fun ⟨h1, h2⟩ ↦ h12 ⟨by rw [abs_of_pos hs_pos]; exact h1, h2⟩)

/-- Direct form of the fundamental-solution theorem for `(pellX2 s t, pellY2 s)`. -/
theorem isFundamentalSignedPell_polyM2 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2 s t) (ht1 : t ≠ 1) (htn1 : t ≠ -1) (h12 : ¬ (|s| = 1 ∧ t = -2)) :
    IsFundamentalSignedPell (polyM2 s t) (pellX2 s t) (pellY2 s) :=
  (isFundamentalSignedPell_polyM2_iff hs ht hpos).mpr ⟨ht1, htn1, h12⟩

/-- Sharp characterization of when the 1st convergent of `[st, \overline{2s, 2st}]` FAILS to be a
fundamental solution of `x² - m₂(s, t) y² = ±1`: it fails if and only if
`t = 1 ∨ (2 ≤ |s| ∧ t = -1) ∨ (|s| = 1 ∧ t = -2)`. -/
theorem not_fundamental_conv1_polyM2_iff {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2 s t) :
    ¬ IsFundamentalSignedPell (polyM2 s t)
        (cfConvNum (periodicSeq [s * t] [2 * s, 2 * s * t] (by simp)) 1)
        (cfConvDen (periodicSeq [s * t] [2 * s, 2 * s * t] (by simp)) 1) ↔
      t = 1 ∨ (2 ≤ |s| ∧ t = -1) ∨ (|s| = 1 ∧ t = -2) := by
  rw [(conv1_type12_1 s t).1, (conv1_type12_1 s t).2,
    isFundamentalSignedPell_polyM2_iff hs ht hpos]
  constructor
  · intro h
    by_cases ht1 : t = 1
    · exact Or.inl ht1
    · by_cases htn1 : t = -1
      · subst htn1
        rw [polyM2_def] at hpos
        have hs2 : 2 ≤ |s| := by
          have : 2 ≤ s ^ 2 := by linarith
          nlinarith [sq_abs s, abs_nonneg s]
        exact Or.inr (Or.inl ⟨hs2, rfl⟩)
      · by_cases h12 : |s| = 1 ∧ t = -2
        · exact Or.inr (Or.inr h12)
        · exact absurd ⟨ht1, htn1, h12⟩ h
  · rintro (rfl | ⟨_, rfl⟩ | h12) ⟨ht1, htn1, h12'⟩
    · exact ht1 rfl
    · exact htn1 rfl
    · exact h12' h12

/-- When `2 ≤ |s|` and `t = -1`, the 0th convergent `(-s, 1)` of `[s·(-1), \overline{2s, -2s}]`
gives a fundamental solution of `x² - m₂(s, -1) y² = ±1`. -/
theorem fundamental_conv0_polyM2_of_t_neg_one {s : ℤ} (hs : 2 ≤ |s|) :
    IsFundamentalSignedPell (polyM2 s (-1))
      (cfConvNum (periodicSeq [s * (-1)] [2 * s, 2 * s * (-1)] (by simp)) 0)
      (cfConvDen (periodicSeq [s * (-1)] [2 * s, 2 * s * (-1)] (by simp)) 0) := by
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
  have hm_pos : 0 < polyM2 s (-1) := by
    rw [polyM2_def]; nlinarith [sq_abs s, abs_nonneg s]
  simp only [cfConvNum_zero, cfConvDen_zero, periodicSeq_one_zero]
  exact isFundamentalSignedPell_of_y_eq_one (two_le_polyM2 hs0 (by norm_num) hm_pos)
    (not_isSquare_polyM2 hs0 (by norm_num) hm_pos) (Or.inl (by rw [polyM2_def]; ring))

private lemma isFundamentalSignedPell_polyM2Prime_pos {s t : ℤ} (hs : 0 < s) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) (h21 : ¬ (s = 2 ∧ t = -1)) :
    IsFundamentalSignedPell (polyM2Prime s t) (pellX2Prime s t) (pellY2Prime s) := by
  have hm2 : 2 ≤ polyM2Prime s t := two_le_polyM2Prime hs.ne' ht hpos
  have hsq : ¬ IsSquare (polyM2Prime s t) := not_isSquare_polyM2Prime hs.ne' ht hpos
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · by_cases hs1 : s = 1
    · subst hs1
      have htle : t ≤ -3 := by rw [polyM2Prime_def] at hpos; nlinarith
      have hconv := (rpcf_polyM2Prime_one htle).1
      have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
        (fun a ha ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> omega)
        (fun i hi ↦ by
          change i < 1 at hi
          have : i = 0 := by omega
          subst this; simp; omega) hconv
      obtain ⟨h0, h1⟩ := continuantMatrix_pair_fst (-t - 2) 1
      have hM : continuantMatrix ([-t - 2, 1] : List ℤ) 0 0 = -pellX2Prime 1 t ∧
          continuantMatrix ([-t - 2, 1] : List ℤ) 1 0 = pellY2Prime 1 := by
        rw [h0, h1, pellX2Prime_def, pellY2Prime_def]; exact ⟨by ring, by ring⟩
      change IsFundamentalSignedPell (polyM2Prime 1 t)
        (continuantMatrix ([-t - 2, 1] : List ℤ) 0 0)
        (continuantMatrix ([-t - 2, 1] : List ℤ) 1 0) at hfund
      rw [hM.1, hM.2] at hfund
      simpa using hfund.neg_left
    · by_cases hs2 : s = 2
      · subst hs2
        have htle : t ≤ -2 := by
          have : t ≠ -1 := fun h ↦ h21 ⟨rfl, h⟩
          omega
        have hconv := (rpcf_polyM2Prime_two ht_neg).1
        have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
          (fun a ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega)
          (fun i hi ↦ by
            change i < 1 at hi
            have : i = 0 := by omega
            subst this; simp; omega) hconv
        obtain ⟨h0, h1⟩ := continuantMatrix_pair_fst (-2 * t - 1) 2
        have hM : continuantMatrix ([-2 * t - 1, 2] : List ℤ) 0 0 = -pellX2Prime 2 t ∧
            continuantMatrix ([-2 * t - 1, 2] : List ℤ) 1 0 = pellY2Prime 2 := by
          rw [h0, h1, pellX2Prime_def, pellY2Prime_def]; exact ⟨by ring, by ring⟩
        change IsFundamentalSignedPell (polyM2Prime 2 t)
          (continuantMatrix ([-2 * t - 1, 2] : List ℤ) 0 0)
          (continuantMatrix ([-2 * t - 1, 2] : List ℤ) 1 0) at hfund
        rw [hM.1, hM.2] at hfund
        simpa using hfund.neg_left
      · have hs3 : 3 ≤ s := by omega
        have hconv := (rpcf_polyM2Prime_ge_three hs3 ht_neg).1
        have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
          (fun a ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> nlinarith)
          (fun i hi ↦ by
            change i < 3 at hi
            interval_cases i <;> simp <;> nlinarith) hconv
        obtain ⟨h0, h1⟩ := continuantMatrix_quad_fst (-s * t - 1) 1 (s - 2) 1
        have hM : continuantMatrix ([-s * t - 1, 1, s - 2, 1] : List ℤ) 0 0 = -pellX2Prime s t ∧
            continuantMatrix ([-s * t - 1, 1, s - 2, 1] : List ℤ) 1 0 = pellY2Prime s := by
          rw [h0, h1, pellX2Prime_def, pellY2Prime_def]; exact ⟨by ring, by ring⟩
        change IsFundamentalSignedPell (polyM2Prime s t)
          (continuantMatrix ([-s * t - 1, 1, s - 2, 1] : List ℤ) 0 0)
          (continuantMatrix ([-s * t - 1, 1, s - 2, 1] : List ℤ) 1 0) at hfund
        rw [hM.1, hM.2] at hfund
        simpa using hfund.neg_left
  · have hconv : PICFConvergesTo [s * t] [s, 2 * s * t] (by simp)
        (Real.sqrt (polyM2Prime s t : ℝ)) := by
      have h := picfConvergesTo_type12_2 hs.ne' ht hpos
      rw [Int.sign_eq_one_of_pos (mul_pos hs ht_pos), Int.cast_one, one_mul] at h
      exact h
    have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
      (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> nlinarith)
      (fun i hi ↦ by
        change i < 1 at hi
        have : i = 0 := by omega
        subst this; simp; nlinarith) hconv
    obtain ⟨h0, h1⟩ := continuantMatrix_pair_fst (s * t) s
    have hM : continuantMatrix ([s * t, s] : List ℤ) 0 0 = pellX2Prime s t ∧
        continuantMatrix ([s * t, s] : List ℤ) 1 0 = pellY2Prime s := by
      rw [h0, h1, pellX2Prime_def, pellY2Prime_def]; exact ⟨by ring, by ring⟩
    change IsFundamentalSignedPell (polyM2Prime s t)
      (continuantMatrix ([s * t, s] : List ℤ) 0 0)
      (continuantMatrix ([s * t, s] : List ℤ) 1 0) at hfund
    rwa [hM.1, hM.2] at hfund

/-- Sharp characterization of when `(pellX2Prime s t, pellY2Prime s) = (s²t + 1, s)` is a
fundamental solution of `x² - m₂'(s, t) y² = ±1` for nonzero integers `s, t` with `m₂'(s, t) > 0`:
it holds if and only if `¬ (|s| = 2 ∧ t = -1)`. -/
theorem isFundamentalSignedPell_polyM2Prime_iff {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) :
    IsFundamentalSignedPell (polyM2Prime s t) (pellX2Prime s t) (pellY2Prime s) ↔
      ¬ (|s| = 2 ∧ t = -1) := by
  have hm2 : 2 ≤ polyM2Prime s t := two_le_polyM2Prime hs ht hpos
  have hsq : ¬ IsSquare (polyM2Prime s t) := not_isSquare_polyM2Prime hs ht hpos
  constructor
  · rintro hfund ⟨hs2, rfl⟩
    refine not_isFundamentalSignedPell_of_smaller_sol hm2 hsq
      ⟨1, 1, le_rfl, le_rfl, ?_, ?_⟩ hfund
    · rw [pellY2Prime_def, hs2]; norm_num
    · rw [isSignedPellSolution_iff, polyM2Prime_def, ← sq_abs s, hs2]; right; ring
  · intro h21
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have h := isFundamentalSignedPell_polyM2Prime_pos (s := -s) (by omega) ht
        (by rwa [polyM2Prime_neg_left])
        (fun ⟨h1, h2⟩ ↦ h21 ⟨by rw [abs_of_neg hs_neg]; exact h1, h2⟩)
      rw [polyM2Prime_neg_left, pellX2Prime_neg_left, pellY2Prime_neg] at h
      simpa using h.neg_right
    · exact isFundamentalSignedPell_polyM2Prime_pos hs_pos ht hpos
        (fun ⟨h1, h2⟩ ↦ h21 ⟨by rw [abs_of_pos hs_pos]; exact h1, h2⟩)

/-- Direct form of the fundamental-solution theorem for `(pellX2Prime s t, pellY2Prime s)`. -/
theorem isFundamentalSignedPell_polyM2Prime {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) (h21 : ¬ (|s| = 2 ∧ t = -1)) :
    IsFundamentalSignedPell (polyM2Prime s t) (pellX2Prime s t) (pellY2Prime s) :=
  (isFundamentalSignedPell_polyM2Prime_iff hs ht hpos).mpr h21

/-- Sharp characterization for the 1st convergent of `[st, \overline{s, 2st}]`: it yields a
fundamental solution of `x² - m₂'(s, t) y² = ±1` if and only if `¬ (|s| = 2 ∧ t = -1)`. -/
theorem fundamental_conv1_polyM2Prime_iff {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) :
    IsFundamentalSignedPell (polyM2Prime s t)
        (cfConvNum (periodicSeq [s * t] [s, 2 * s * t] (by simp)) 1)
        (cfConvDen (periodicSeq [s * t] [s, 2 * s * t] (by simp)) 1) ↔
      ¬ (|s| = 2 ∧ t = -1) := by
  rw [(conv1_type12_2 s t).1, (conv1_type12_2 s t).2]
  exact isFundamentalSignedPell_polyM2Prime_iff hs ht hpos

private lemma isFundamentalSignedPell_polyM3_t_pos {s t : ℤ} (ht : 0 < t) :
    IsFundamentalSignedPell (polyM3 s t) (pellX3 s t) (pellY3 s) := by
  have hm2 : 2 ≤ polyM3 s t := two_le_polyM3 (Or.inr ht.ne')
  have hsq : ¬ IsSquare (polyM3 s t) := not_isSquare_polyM3 (Or.inr ht.ne')
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · set a : ℤ := s + (4 * s ^ 2 + 1) * t - 1
    set b : ℤ := -2 * s - 1
    have ha_ge3 : 3 ≤ a := by dsimp only [a]; nlinarith [sq_nonneg s]
    have hb_ge1 : 1 ≤ b := by dsimp only [b]; omega
    have hb_lt_2a : b < 2 * a := by dsimp only [a, b]; nlinarith [sq_nonneg s]
    have hconv := (rpcf_polyM3_neg_pos hs_neg ht).1
    have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega)
      (fun i hi ↦ by
        change i < 4 at hi
        interval_cases i <;> simp <;> omega) hconv
    have hM4 : continuantMatrix ([1, b, b, 1] : List ℤ) = Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (b + 1) ^ 2 + 1 | 0, 1 => b * (b + 1) + 1
        | 1, 0 => b * (b + 1) + 1 | 1, 1 => b ^ 2 + 1 := by
      ext i j
      simp only [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hM5 : continuantMatrix ([a, 1, b, b, 1] : List ℤ) =
        simpStepMatrix a * continuantMatrix [1, b, b, 1] := by
      rw [continuantMatrix_cons]
    have hM : continuantMatrix ([a, 1, b, b, 1] : List ℤ) 0 0 = pellX3 s t ∧
        continuantMatrix ([a, 1, b, b, 1] : List ℤ) 1 0 = pellY3 s := by
      rw [hM5, hM4]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, simpStepMatrix_zero_zero,
        simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one, pellX3_def,
        pellY3_def]
      dsimp only [a, b]
      exact ⟨by ring, by ring⟩
    change IsFundamentalSignedPell (polyM3 s t)
      (continuantMatrix ([a, 1, b, b, 1] : List ℤ) 0 0)
      (continuantMatrix ([a, 1, b, b, 1] : List ℤ) 1 0) at hfund
    rwa [hM.1, hM.2] at hfund
  · rw [pellX3_zero_left, pellY3_zero]
    exact isFundamentalSignedPell_of_y_eq_one hm2 hsq (Or.inr (by rw [polyM3_zero_left]; ring))
  · have hconv : PICFConvergesTo [s + (4 * s ^ 2 + 1) * t]
        [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] (by simp)
        (Real.sqrt (polyM3 s t : ℝ)) := by
      have h := picfConvergesTo_type13 hs_pos.ne' ht.ne'
      rw [Int.sign_eq_one_of_pos ht, Int.cast_one, one_mul] at h
      exact h
    have hfund := isFundamentalSignedPell_of_picf_regular_last_gt hm2 hsq (by simp)
      (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> nlinarith)
      (fun i hi ↦ by
        change i < 2 at hi
        interval_cases i <;> simp <;> nlinarith) hconv
    have hM3 : continuantMatrix ([s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s] : List ℤ) =
        simpStepMatrix (s + (4 * s ^ 2 + 1) * t) *
          (simpStepMatrix (2 * s) * simpStepMatrix (2 * s)) := by
      rw [continuantMatrix_cons, continuantMatrix_cons, continuantMatrix_singleton]
    have hM : continuantMatrix ([s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s] : List ℤ) 0 0 =
          pellX3 s t ∧
        continuantMatrix ([s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s] : List ℤ) 1 0 = pellY3 s := by
      rw [hM3]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pellX3_def, pellY3_def,
        simpStepMatrix_zero_zero, simpStepMatrix_zero_one, simpStepMatrix_one_zero,
        simpStepMatrix_one_one]
      exact ⟨by ring, by ring⟩
    change IsFundamentalSignedPell (polyM3 s t)
      (continuantMatrix ([s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s] : List ℤ) 0 0)
      (continuantMatrix ([s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s] : List ℤ) 1 0) at hfund
    rwa [hM.1, hM.2] at hfund

/-- For every integer `s` and every nonzero integer `t`, `(pellX3 s t, pellY3 s)` is a fundamental
solution of `x² - m₃(s, t) y² = ±1`. -/
theorem isFundamentalSignedPell_polyM3 {s t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 s t) (pellX3 s t) (pellY3 s) := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have h := isFundamentalSignedPell_polyM3_t_pos (s := -s) (t := -t) (by omega)
    rw [polyM3_neg_neg, pellX3_neg_neg, pellY3_neg] at h
    simpa using h.neg_left
  · exact isFundamentalSignedPell_polyM3_t_pos ht_pos

/-- For every nonzero integer `s` with `t = 0`, `(pellX3 s 0, pellY3 s) = (4s³ + 3s, 4s² + 1)` is
NEVER a fundamental solution of `x² - m₃(s, 0) y² = ±1` (since `(|s|, 1)` solves the equation with
`1 < 4s² + 1`). -/
theorem not_isFundamentalSignedPell_polyM3_t_zero {s : ℤ} (hs : s ≠ 0) :
    ¬ IsFundamentalSignedPell (polyM3 s 0) (pellX3 s 0) (pellY3 s) := by
  refine not_isFundamentalSignedPell_of_smaller_sol (two_le_polyM3 (Or.inl hs))
    (not_isSquare_polyM3 (Or.inl hs)) ⟨|s|, 1, Int.one_le_abs hs, le_rfl, ?_, ?_⟩
  · rw [pellY3_def, abs_of_pos (by positivity)]
    nlinarith [Int.one_le_abs hs, sq_abs s]
  · rw [isSignedPellSolution_iff, polyM3_zero_right, sq_abs]; right; ring

/-- Exact characterization of when `(pellX3 s t, pellY3 s)` is a fundamental solution of
`x² - m₃(s, t) y² = ±1` for `(s, t) ≠ (0, 0)`: it holds if and only if `t ≠ 0`. -/
theorem isFundamentalSignedPell_polyM3_iff {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    IsFundamentalSignedPell (polyM3 s t) (pellX3 s t) (pellY3 s) ↔ t ≠ 0 := by
  constructor
  · intro hfund ht0
    subst ht0
    exact not_isFundamentalSignedPell_polyM3_t_zero (hst.resolve_right (not_not.mpr rfl)) hfund
  · exact isFundamentalSignedPell_polyM3

/-- The 2nd convergent of `P₃(s, t)` gives a fundamental solution of `x² - m₃(s, t) y² = ±1` for
every integer `s` and every nonzero integer `t`. -/
theorem fundamental_conv2_polyM3_P {s t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 s t)
      (cfConvNum (periodicSeq [s + (4 * s ^ 2 + 1) * t]
        [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] (by simp)) 2)
      (cfConvDen (periodicSeq [s + (4 * s ^ 2 + 1) * t]
        [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] (by simp)) 2) := by
  rw [(conv2_type13 s t).1, (conv2_type13 s t).2]
  exact isFundamentalSignedPell_polyM3 ht

/-- The 2nd convergent of `Q(t)` gives a fundamental solution of `x² - m₃(0, t) y² = ±1` for every
nonzero integer `t`. -/
theorem fundamental_conv2_polyM3_Q {t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 0 t)
      (cfConvNum (periodicSeq [-2 + t] [1, -2, -1 + 2 * t] (by simp)) 2)
      (cfConvDen (periodicSeq [-2 + t] [1, -2, -1 + 2 * t] (by simp)) 2) := by
  rw [(conv2_newPICF1_Q t).1, (conv2_newPICF1_Q t).2]
  have h := isFundamentalSignedPell_polyM3 (s := 0) ht
  rw [pellX3_zero_left, pellY3_zero] at h
  exact h.neg_left.neg_right

/-- The 2nd convergent of `R(t)` gives a fundamental solution of `x² - m₃(0, t) y² = ±1` for every
nonzero integer `t`. -/
theorem fundamental_conv2_polyM3_R {t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 0 t)
      (cfConvNum (periodicSeq [-1 + t] [2, -1, 1 + 2 * t] (by simp)) 2)
      (cfConvDen (periodicSeq [-1 + t] [2, -1, 1 + 2 * t] (by simp)) 2) := by
  rw [(conv2_newPICF1_R t).1, (conv2_newPICF1_R t).2]
  have h := isFundamentalSignedPell_polyM3 (s := 0) ht
  rw [pellX3_zero_left, pellY3_zero] at h
  exact h.neg_left.neg_right

/-- The 2nd convergent of `O(t)` gives a fundamental solution of `x² - m₃(1, t) y² = ±1` for every
nonzero integer `t`. -/
theorem fundamental_conv2_polyM3_O {t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 1 t)
      (cfConvNum (periodicSeq [2 + 5 * t] [-2, 3, 3 + 10 * t] (by simp)) 2)
      (cfConvDen (periodicSeq [2 + 5 * t] [-2, 3, 3 + 10 * t] (by simp)) 2) := by
  rw [(conv2_newPICF2_O t).1, (conv2_newPICF2_O t).2]
  exact (isFundamentalSignedPell_polyM3 (s := 1) ht).neg_left.neg_right

/-- The 2nd convergent of `L(t)` gives a fundamental solution of `x² - m₃(1, t) y² = ±1` for every
nonzero integer `t`. -/
theorem fundamental_conv2_polyM3_L {t : ℤ} (ht : t ≠ 0) :
    IsFundamentalSignedPell (polyM3 1 t)
      (cfConvNum (periodicSeq [1 + 5 * t] [3, -2, 3 + 10 * t] (by simp)) 2)
      (cfConvDen (periodicSeq [1 + 5 * t] [3, -2, 3 + 10 * t] (by simp)) 2) := by
  rw [(conv2_newPICF2_L t).1, (conv2_newPICF2_L t).2]
  exact (isFundamentalSignedPell_polyM3 (s := 1) ht).neg_left.neg_right

/-- Non-fundamental boundary witness at `t = 0`: the 2nd convergent `(-7, -5)` of
`[2, \overline{-2, 3, 3}] = √2` is not a fundamental solution of `x² - 2 y² = ±1`. -/
theorem not_fundamental_conv2_sqrt_two_O :
    cfConvNum (periodicSeq [2] [-2, 3, 3] (by simp)) 2 = -7 ∧
      cfConvDen (periodicSeq [2] [-2, 3, 3] (by simp)) 2 = -5 ∧
      ¬ IsFundamentalSignedPell 2
        (cfConvNum (periodicSeq [2] [-2, 3, 3] (by simp)) 2)
        (cfConvDen (periodicSeq [2] [-2, 3, 3] (by simp)) 2) := by
  have hconv := conv2_newPICF2_O 0
  have hp : cfConvNum (periodicSeq [2] [-2, 3, 3] (by simp)) 2 = -7 := by
    simpa [pellX3_def] using hconv.1
  have hq : cfConvDen (periodicSeq [2] [-2, 3, 3] (by simp)) 2 = -5 := by
    simpa [pellY3_def] using hconv.2
  refine ⟨hp, hq, ?_⟩
  rw [hp, hq]
  exact isFundamentalSignedPell_two_witness.2.2.2

/-- Non-fundamental boundary witness at `t = 0`: the 2nd convergent `(-7, -5)` of
`[1, \overline{3, -2, 3}] = √2` is not a fundamental solution of `x² - 2 y² = ±1`. -/
theorem not_fundamental_conv2_sqrt_two_L :
    cfConvNum (periodicSeq [1] [3, -2, 3] (by simp)) 2 = -7 ∧
      cfConvDen (periodicSeq [1] [3, -2, 3] (by simp)) 2 = -5 ∧
      ¬ IsFundamentalSignedPell 2
        (cfConvNum (periodicSeq [1] [3, -2, 3] (by simp)) 2)
        (cfConvDen (periodicSeq [1] [3, -2, 3] (by simp)) 2) := by
  have hconv := conv2_newPICF2_L 0
  have hp : cfConvNum (periodicSeq [1] [3, -2, 3] (by simp)) 2 = -7 := by
    simpa [pellX3_def] using hconv.1
  have hq : cfConvDen (periodicSeq [1] [3, -2, 3] (by simp)) 2 = -5 := by
    simpa [pellY3_def] using hconv.2
  refine ⟨hp, hq, ?_⟩
  rw [hp, hq]
  exact isFundamentalSignedPell_two_witness.2.2.2

end FundamentalSolutions

/-! ### Compiled-Source Discrepancy Counterexample Witnesses -/

section ErrataWitnesses

/-- Counterexample for `m₂(s, t)` at `(s, t) = (1, 1)`: `m₂(1, 1) = 2` is positive and
square-free with `t ≠ -1` and `|s| < 2`, yet `(x₂(1, 1), y₂(1, 1)) = (3, 2)` is not a
fundamental solution of `x² - 2 y² = ±1`. -/
theorem counterexample_maintheorem2_polyM2_t_one :
    Squarefree (polyM2 1 1) ∧ polyM2 1 1 = 2 ∧ pellX2 1 1 = 3 ∧ pellY2 1 = 2 ∧
      ¬ IsFundamentalSignedPell (polyM2 1 1) (pellX2 1 1) (pellY2 1) := by
  have hm : polyM2 1 1 = 2 := by rw [polyM2_def]; norm_num
  have hx : pellX2 1 1 = 3 := by rw [pellX2_def]; norm_num
  have hy : pellY2 1 = 2 := by rw [pellY2_def]; norm_num
  refine ⟨hm ▸ Int.prime_two.squarefree, hm, hx, hy, ?_⟩
  rw [hm, hx, hy]
  exact isFundamentalSignedPell_two_witness.2.2.1

/-- Counterexample for `m₂(s, t)` at `(s, t) = (1, -2)`: `m₂(1, -2) = 2` is positive and
square-free with `t ≠ -1` and `|s| < 2`, yet `(x₂(1, -2), y₂(1, -2)) = (-3, 2)` is not a
fundamental solution of `x² - 2 y² = ±1`. -/
theorem counterexample_maintheorem2_polyM2_one_neg_two :
    Squarefree (polyM2 1 (-2)) ∧ polyM2 1 (-2) = 2 ∧ pellX2 1 (-2) = -3 ∧ pellY2 1 = 2 ∧
      ¬ IsFundamentalSignedPell (polyM2 1 (-2)) (pellX2 1 (-2)) (pellY2 1) := by
  have hm : polyM2 1 (-2) = 2 := by rw [polyM2_def]; norm_num
  have hx : pellX2 1 (-2) = -3 := by rw [pellX2_def]; norm_num
  have hy : pellY2 1 = 2 := by rw [pellY2_def]; norm_num
  refine ⟨by rw [hm]; exact Int.prime_two.squarefree, hm, hx, hy, ?_⟩
  rw [hm, hx, hy]
  intro h
  exact isFundamentalSignedPell_two_witness.2.2.1 (by simpa using h.neg_left)

/-- Counterexample for `m₂'(s, t)` at `(s, t) = (2, -1)`: `m₂'(2, -1) = 2` is positive and
square-free, yet `(x₂'(2, -1), y₂'(2, -1)) = (-3, 2)` is not a fundamental solution of
`x² - 2 y² = ±1`. -/
theorem counterexample_maintheorem2_polyM2Prime_two_neg_one :
    Squarefree (polyM2Prime 2 (-1)) ∧ polyM2Prime 2 (-1) = 2 ∧
      pellX2Prime 2 (-1) = -3 ∧ pellY2Prime 2 = 2 ∧
      ¬ IsFundamentalSignedPell (polyM2Prime 2 (-1)) (pellX2Prime 2 (-1)) (pellY2Prime 2) := by
  have hm : polyM2Prime 2 (-1) = 2 := by rw [polyM2Prime_def]; norm_num
  have hx : pellX2Prime 2 (-1) = -3 := by rw [pellX2Prime_def]; norm_num
  have hy : pellY2Prime 2 = 2 := by rw [pellY2Prime_def]
  refine ⟨by rw [hm]; exact Int.prime_two.squarefree, hm, hx, hy, ?_⟩
  rw [hm, hx, hy]
  intro h
  exact isFundamentalSignedPell_two_witness.2.2.1 (by simpa using h.neg_left)

/-- Counterexample for `m₃(s, t)` at `(s, t) = (2, 0)`: `(2, 0) ≠ (±1, 0), (0, 0)` and
`m₃(2, 0) = 5` is positive and square-free, yet `(x₃(2, 0), y₃(2, 0)) = (38, 17)` is not a
fundamental solution of `x² - 5 y² = ±1`. -/
theorem counterexample_maintheorem2_polyM3_two_zero :
    Squarefree (polyM3 2 0) ∧ polyM3 2 0 = 5 ∧ pellX3 2 0 = 38 ∧ pellY3 2 = 17 ∧
      ¬ IsFundamentalSignedPell (polyM3 2 0) (pellX3 2 0) (pellY3 2) := by
  have h5_sqf : Squarefree (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).squarefree
  have hm : polyM3 2 0 = 5 := by rw [polyM3_zero_right]; norm_num
  have hx : pellX3 2 0 = 38 := by rw [pellX3_def]; norm_num
  have hy : pellY3 2 = 17 := by rw [pellY3_def]; norm_num
  refine ⟨by rw [hm]; exact h5_sqf, hm, hx, hy, ?_⟩
  exact not_isFundamentalSignedPell_polyM3_t_zero (by norm_num)

end ErrataWitnesses

end Papers.arxiv_2208_08347
