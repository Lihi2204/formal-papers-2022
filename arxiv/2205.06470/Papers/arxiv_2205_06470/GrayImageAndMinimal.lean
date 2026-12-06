module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pramod Kumar Kewat, Nilay Kumar Mondal, "A
   class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
   codes via Gray map", arXiv:2205.06470 (v1), https://arxiv.org/abs/2205.06470. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MinimalCode
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_06470.WeightDistributionTable32

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Binary Gray Images, Self-Orthogonality, and Minimal Codes

This module formalizes Section 4 (Proposition 4.1, Examples 1–2, Lemma 4.1, and Theorem 4.2) of
Pramod Kumar Kewat and Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear
codes using simplicial complexes and minimal codes via Gray map* (`arXiv:2205.06470v1`). See
`Papers/arxiv_2205_06470/MinimalCodeExamples.lean` for Section 4 Examples 3–4 and the joint
intended-domain non-vacuity witness.

1. **Doubly-even self-orthogonality (Proposition 4.1 & Section 4 Example 1)**:
   * `four_dvd_leeWeight_of_mem_simplicialMixedCode`: when $|D|, |E|, |F| \neq 0$, every codeword
     of $C_L$ has Lee weight divisible by $4$.
   * `isSelfOrthogonal_grayImage_simplicialMixedCode`: $\Phi(C_L)$ is Euclidean self-orthogonal
     whenever $|D|, |E|, |F| \neq 0$.
   * `section4_example1_params` and `section4_example1_equal_EF_counterexample`: for
     $|D| = |E| = |F| = m - 1$ ($m > 1$), $\Phi(C_L)$ is self-orthogonal of length $2^{3m - 2}$ and
     dimension $3m - 1$, with minimum distance $2^{3m - 4}$ when $E \neq F$ and $2^{3m - 3}$ when
     $E = F$.
2. **Minimal codewords and the Ashikhmin–Barg condition (Lemma 4.1)**:
   * `IsMinimalCodeword` and `isMinimalCode_one_iff_forall_isMinimalCodeword`: equivalence between
     $1$-minimality (`TauCeti.LinearCode.IsMinimalCode C 1`) and every nonzero codeword having
     support-minimal property in $C$.
   * `maxNonzeroWeight` and `ashikhmin_barg_binary`: for any binary linear code $C$ with
     $w_0 / w_\infty > 1 / 2$, $C$ is minimal.
3. **Minimality and parameters of $\Phi(C_L)$ (Section 4 Example 2 & Theorem 4.2)**:
   * `section4_example2_params`: for $|D| = |E| = |F| = n$ with $n + 2 \le m$, $\Phi(C_L)$ has
     parameters $[2(2^m - 2^n)^3, 3m, (2^m - 2^n) 2^m (2^m - 2^{n+1})]$ and is self-orthogonal
     for $n \neq 0$.
   * `simplicialMixedCode_grayImage_isMinimalCode` and `thm4_2_case_two_weightRatio`: $\Phi(C_L)$ is
     minimal whenever $n \le m - 2$ ($n + 2 \le m$), whereas for $n = m - 1$ ($m > 1$) the weight
     ratio satisfies $w_0 / w_\infty = 1 / 4 \le 1 / 2$ when $E \neq F$ and $1 / 2 \le 1 / 2$ when
     $E = F$.

## Main declarations

* `four_dvd_leeWeight_of_mem_simplicialMixedCode`,
  `isSelfOrthogonal_grayImage_simplicialMixedCode`, `section4_example1_params`.
* `IsMinimalCodeword`, `isMinimalCode_one_iff_forall_isMinimalCodeword`, `maxNonzeroWeight`,
  `ashikhmin_barg_binary`, `ashikhmin_barg_binary_forall_isMinimalCodeword`.
* `grayImage_simplicialMixedCode_hammingMinDist`,
  `grayImage_simplicialMixedCode_maxNonzeroWeight`, `section4_example2_params`,
  `grayImage_simplicialMixedCode_weightRatio`, `simplicialMixedCode_grayImage_isMinimalCode`,
  `thm4_2_case_two_weightRatio`.

## Source correspondence

* Section 4, Proposition 4.1: `four_dvd_leeWeight_of_mem_simplicialMixedCode`,
  `isSelfOrthogonal_grayImage_simplicialMixedCode`.
* Section 4, Example 1: `section4_example1_params`, `section4_example1_equal_EF_counterexample`.
* Section 4, Example 2: `section4_example2_params`.
* Section 4, Lemma 4.1: `IsMinimalCodeword`,
  `isMinimalCode_one_iff_forall_isMinimalCodeword`, `ashikhmin_barg_binary`,
  `ashikhmin_barg_binary_forall_isMinimalCodeword`.
* Section 4, Theorem 4.2: `simplicialMixedCode_grayImage_isMinimalCode`,
  `simplicialMixedCode_grayImage_forall_isMinimalCodeword`, `thm4_2_case_two_weightRatio`,
  `thm4_2_case_two_equal_EF_counterexample`.

## Formalization Notes

* Section 4 Example 1 and Theorem 4.2 Case II inherit the missing $E \neq F$ hypothesis from
  Table 3.2: when $E = F$, the minimum distance is $2^{3m - 3}$ (not $2^{3m - 4}$) and
  $w_0 / w_\infty = 1 / 2$ (not $1 / 4$), witnessed by `section4_example1_equal_EF_counterexample`
  and `thm4_2_case_two_equal_EF_counterexample`.
-/

public section

namespace Papers.arxiv_2205_06470

open Finset TauCeti
open PaperLib.InformationTheory.Coding (wordSupport)

/-! ### 1. Doubly-Even Self-Orthogonality and Section 4 Example 1 -/

private lemma two_dvd_char_factor {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) (u v : ℤ) :
    (2 : ℤ) ∣ (2 : ℤ) ^ m * u - (2 : ℤ) ^ d * v := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  refine ⟨(2 : ℤ) ^ m' * u - (2 : ℤ) ^ d' * v, ?_⟩
  rw [pow_succ', pow_succ']
  ring

private lemma two_dvd_two_pow_sub_two_pow {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    (2 : ℤ) ∣ ((2 ^ m - 2 ^ d : ℕ) : ℤ) := by
  have hle : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hdm
  rw [Nat.cast_sub hle]
  simpa using two_dvd_char_factor hd1 hdm 1 1

/-- Proposition 4.1 (Lee-weight divisibility): if `|D|, |E|, |F| ≠ 0`, then every codeword `c` of
`simplicialMixedCode D E F` has Lee weight divisible by `4`. -/
theorem four_dvd_leeWeight_of_mem_simplicialMixedCode {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D.card ≠ 0) (hE : E.card ≠ 0) (hF : F.card ≠ 0)
    {c : {l // l ∈ definingSet D E F} → DualNumber (ZMod 2)}
    (hc : c ∈ simplicialMixedCode D E F) :
    4 ∣ leeWeight c := by
  rw [simplicialMixedCode_def, LinearMap.mem_range] at hc
  obtain ⟨a, rfl⟩ := hc
  have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD
  have hE1 : 1 ≤ E.card := Nat.pos_of_ne_zero hE
  have hF1 : 1 ≤ F.card := Nat.pos_of_ne_zero hF
  have hDm : D.card ≤ m := by simpa using Finset.card_le_univ D
  have hEm : E.card ≤ m := by simpa using Finset.card_le_univ E
  have hFm : F.card ≤ m := by simpa using Finset.card_le_univ F
  obtain ⟨l₁, hl₁⟩ := two_dvd_two_pow_sub_two_pow hD1 hDm
  obtain ⟨l₂, hl₂⟩ := two_dvd_two_pow_sub_two_pow hE1 hEm
  obtain ⟨l₃, hl₃⟩ := two_dvd_two_pow_sub_two_pow hF1 hFm
  obtain ⟨x, hx⟩ := two_dvd_char_factor hD1 hDm
    (kroneckerZero a.bin) (disjointChar (wordSupport a.bin) D)
  obtain ⟨y₁, hy₁⟩ := two_dvd_char_factor hE1 hEm
    (kroneckerZero a.dualSnd) (disjointChar (wordSupport a.dualSnd) E)
  obtain ⟨y₂, hy₂⟩ := two_dvd_char_factor hE1 hEm
    (kroneckerZero (a.dualFst + a.dualSnd))
    (disjointChar (wordSupport (a.dualFst + a.dualSnd)) E)
  obtain ⟨z, hz⟩ := two_dvd_char_factor hF1 hFm
    (kroneckerZero a.dualFst) (disjointChar (wordSupport a.dualFst) F)
  have h2wt := two_mul_leeWeight_codewordMap D E F a
  have hL : ((definingSet D E F).card : ℤ) =
      ((2 ^ m - 2 ^ D.card : ℕ) : ℤ) * ((2 ^ m - 2 ^ E.card : ℕ) : ℤ) *
        ((2 ^ m - 2 ^ F.card : ℕ) : ℤ) := by
    rw [card_definingSet]
    push_cast
    ring
  rw [hL, hl₁, hl₂, hl₃, hx, hy₁, hy₂, hz] at h2wt
  have hdvd4 : (leeWeight (codewordMap D E F a) : ℤ) =
      4 * (2 * (l₁ * l₂ * l₃) - x * y₁ * z - x * y₂ * z) := by
    linarith
  omega

/-- Proposition 4.1: if `|D|, |E|, |F| ≠ 0`, then the binary Gray image `grayImage C_L` is
doubly even and therefore Euclidean self-orthogonal. -/
theorem isSelfOrthogonal_grayImage_simplicialMixedCode {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D.card ≠ 0) (hE : E.card ≠ 0) (hF : F.card ≠ 0) :
    (grayImage (simplicialMixedCode D E F)).IsSelfOrthogonal :=
  isSelfOrthogonal_grayImage_of_four_dvd_leeWeight (simplicialMixedCode D E F)
    fun _ hc ↦ four_dvd_leeWeight_of_mem_simplicialMixedCode hD hE hF hc

/-- Binary block length of `grayImage (simplicialMixedCode D E F)`. -/
theorem grayImage_simplicialMixedCode_length {m : ℕ} (D E F : Finset (Fin m)) :
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) =
      2 * (2 ^ m - 2 ^ D.card) * (2 ^ m - 2 ^ E.card) * (2 ^ m - 2 ^ F.card) := by
  rw [Fintype.card_sum, Fintype.card_coe, card_definingSet]
  ring

/-- Binary dimension of `grayImage (simplicialMixedCode D E F)` when `Δ_D, Δ_E, Δ_F ≠ ℤ_2^m`. -/
theorem grayImage_simplicialMixedCode_finrank {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) :
    Module.finrank (ZMod 2) (grayImage (simplicialMixedCode D E F)) =
      if D.card = m - 1 ∧ E.card = m - 1 then 3 * m - 1 else 3 * m :=
  finrank_grayImage_eq_of_natCard_eq (simplicialMixedCode D E F)
    (by rw [card_simplicialMixedCode hD hE hF]; split_ifs <;> rfl)

private lemma ne_univ_of_card_lt {m : ℕ} {S : Finset (Fin m)} (h : S.card < m) :
    S ≠ Finset.univ := fun heq ↦ by
  have hc := congrArg Finset.card heq
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Exact minimum Hamming distance of `grayImage (simplicialMixedCode D E F)` when
`|D| = |E| = |F| = m - 1` (`1 < m`), separating `E = F` (`2^(3m - 3)`) from `E ≠ F`
(`2^(3m - 4)`). -/
theorem grayImage_simplicialMixedCode_hammingMinDist_of_card_eq_sub_one {m : ℕ}
    {D E F : Finset (Fin m)} (hm : 1 < m)
    (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    (grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist =
      if E = F then 2 ^ (3 * m - 3) else 2 ^ (3 * m - 4) := by
  rw [← Submodule.coe_toAddSubgroup,
    Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _),
    Submodule.coe_toAddSubgroup]
  simp_rw [weightDistribution_grayImage, leeWeightDistribution_of_card_eq_sub_one hm hD hE hF]
  have h2le : 2 ≤ 2 ^ (3 * m - 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6le : 6 ≤ 2 ^ (3 * m - 1) := by
    calc
      6 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos1 : 0 < 2 ^ (3 * m - 4) := Nat.one_le_two_pow
  have hpos2 : 0 < 2 ^ (3 * m - 3) := Nat.one_le_two_pow
  have hlt12 : 2 ^ (3 * m - 4) < 2 ^ (3 * m - 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt23 : 2 ^ (3 * m - 3) < 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) := by omega
  have hlt24 : 2 ^ (3 * m - 3) < 2 ^ (3 * m - 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  by_cases hEF : E = F
  · simp only [hEF, ↓reduceIte]
    refine le_antisymm (Nat.sInf_le ⟨hpos2, ?_⟩) (le_csInf ⟨_, ⟨hpos2, ?_⟩⟩ ?_)
    · simp [show 2 ^ (3 * m - 1) - 2 ≠ 0 by omega]
    · simp [show 2 ^ (3 * m - 1) - 2 ≠ 0 by omega]
    · intro w ⟨hw0, hwne⟩
      by_cases hw2 : w = 2 ^ (3 * m - 3)
      · exact hw2.ge
      · have hw4 : w = 2 ^ (3 * m - 2) := by
          by_contra hne4
          simp [hw0.ne', hw2, hne4] at hwne
        rw [hw4]
        exact hlt24.le
  · simp only [hEF, ↓reduceIte]
    refine le_antisymm (Nat.sInf_le ⟨hpos1, ?_⟩) (le_csInf ⟨_, ⟨hpos1, ?_⟩⟩ ?_)
    · rw [ite_eq_right hpos1.ne', ite_eq_right hlt12.ne,
        ite_eq_right (hlt12.trans hlt24).ne,
        ite_eq_right (hlt12.trans hlt23).ne, ite_eq_left rfl]
      decide
    · rw [ite_eq_right hpos1.ne', ite_eq_right hlt12.ne,
        ite_eq_right (hlt12.trans hlt24).ne,
        ite_eq_right (hlt12.trans hlt23).ne, ite_eq_left rfl]
      decide
    · intro w ⟨hw0, hwne⟩
      by_cases hw2 : w = 2 ^ (3 * m - 3)
      · exact hw2 ▸ hlt12.le
      · by_cases hw4 : w = 2 ^ (3 * m - 2)
        · exact hw4 ▸ (hlt12.trans hlt24).le
        · by_cases hw3 : w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)
          · exact hw3 ▸ (hlt12.trans hlt23).le
          · by_cases hw1 : w = 2 ^ (3 * m - 4)
            · exact hw1.ge
            · simp [hw0.ne', hw2, hw4, hw3, hw1] at hwne

/-- Section 4, Example 1: when `|D| = |E| = |F| = m - 1` (`1 < m`), the binary Gray image
`grayImage C_L` is self-orthogonal of length `2^(3m - 2)` and dimension `3m - 1`, with minimum
distance `2^(3m - 4)` when `E ≠ F` and `2^(3m - 3)` when `E = F`. -/
theorem section4_example1_params {m : ℕ} {D E F : Finset (Fin m)} (hm : 1 < m)
    (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) =
        2 ^ (3 * m - 2) ∧
      Module.finrank (ZMod 2) (grayImage (simplicialMixedCode D E F)) = 3 * m - 1 ∧
      (grayImage (simplicialMixedCode D E F)).IsSelfOrthogonal ∧
      (grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist =
        if E = F then 2 ^ (3 * m - 3) else 2 ^ (3 * m - 4) := by
  have hlen : Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) =
      2 ^ (3 * m - 2) := by
    rw [grayImage_simplicialMixedCode_length, hD, hE, hF]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by conv_lhs => rw [hm_eq, pow_succ]
    have hsub : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
      rw [hpow]
      have h : ∀ x : ℕ, x * 2 - x = x := fun x ↦ by omega
      exact h _
    rw [hsub]
    have hexp : 3 * m - 2 = 1 + (m - 1) + (m - 1) + (m - 1) := by omega
    rw [hexp, pow_add, pow_add, pow_add, pow_one]
  have hfin : Module.finrank (ZMod 2) (grayImage (simplicialMixedCode D E F)) = 3 * m - 1 := by
    rw [grayImage_simplicialMixedCode_finrank
      (ne_univ_of_card_lt (by omega)) (ne_univ_of_card_lt (by omega))
      (ne_univ_of_card_lt (by omega))]
    simp [hD, hE]
  have horth : (grayImage (simplicialMixedCode D E F)).IsSelfOrthogonal :=
    isSelfOrthogonal_grayImage_simplicialMixedCode (by omega) (by omega) (by omega)
  have hdist := grayImage_simplicialMixedCode_hammingMinDist_of_card_eq_sub_one hm hD hE hF
  exact ⟨hlen, hfin, horth, hdist⟩

/-- Counterexample to Section 4 Example 1 when `E = F`: for `m = 2` and `D = E = F = {0}`,
`|D| = |E| = |F| = m - 1` holds, yet `grayImage C_L` has parameters `[16, 5, 8]` rather than
`[16, 5, 4]`. -/
theorem section4_example1_equal_EF_counterexample :
    let D : Finset (Fin 2) := {0}
    1 < 2 ∧ D.card = 2 - 1 ∧
      (grayImage (simplicialMixedCode D D D) :
        Set ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D} → ZMod 2)).hammingMinDist =
        8 ∧
      2 ^ (3 * 2 - 4) = 4 := by
  intro D
  have hm : 1 < 2 := by decide
  have hcard : D.card = 2 - 1 := by decide
  have hdist := (section4_example1_params hm hcard hcard hcard).2.2.2
  refine ⟨hm, hcard, ?_, by decide⟩
  rw [hdist]
  decide

/-! ### 2. Minimal Codewords and the Ashikhmin–Barg Condition (Lemma 4.1) -/

section MinimalCodewords

variable {ι : Type*}

/-- A nonzero binary codeword `c ∈ C` is minimal if every codeword `c' ∈ C` with
`Function.support c' ⊆ Function.support c` satisfies `c' = 0` or `c' = c`. -/
@[nolint defsWithUnderscore]
def IsMinimalCodeword (C : LinearCode (ZMod 2) ι) (c : ι → ZMod 2) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ ∀ c' ∈ C, Function.support c' ⊆ Function.support c → c' = 0 ∨ c' = c

/-- Definitional unfolding of `IsMinimalCodeword`. -/
theorem isMinimalCodeword_def (C : LinearCode (ZMod 2) ι) (c : ι → ZMod 2) :
    IsMinimalCodeword C c =
      (c ∈ C ∧ c ≠ 0 ∧ ∀ c' ∈ C, Function.support c' ⊆ Function.support c → c' = 0 ∨ c' = c) := by
  rfl

/-- Characterization of `IsMinimalCodeword` via scalar multiples over `ZMod 2`. -/
theorem isMinimalCodeword_iff_exists_smul (C : LinearCode (ZMod 2) ι) (c : ι → ZMod 2) :
    IsMinimalCodeword C c ↔
      c ∈ C ∧ c ≠ 0 ∧ ∀ c' ∈ C, Function.support c' ⊆ Function.support c →
        ∃ a : ZMod 2, c' = a • c := by
  rw [isMinimalCodeword_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun c' _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, (zero_smul (ZMod 2) _).symm⟩
    · exact ⟨1, (one_smul (ZMod 2) _).symm⟩
  · rintro ⟨a, rfl⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)

private lemma coordSupport_span_singleton_zmod2 (c : ι → ZMod 2) :
    (Submodule.span (ZMod 2) {c}).coordSupport = Function.support c := by
  ext i
  simp only [Submodule.mem_coordSupport_iff, Submodule.mem_span_singleton,
    Function.mem_support, ne_eq]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, ha⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;> simp_all
  · intro hc
    exact ⟨c, ⟨1, one_smul _ _⟩, hc⟩

/-- Equivalence between `1`-minimality (`TauCeti.LinearCode.IsMinimalCode C 1`) and every nonzero
codeword of `C` being minimal. -/
theorem isMinimalCode_one_iff_forall_isMinimalCodeword (C : LinearCode (ZMod 2) ι) :
    C.IsMinimalCode 1 ↔ ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c := by
  rw [LinearCode.isMinimalCode_iff]
  constructor
  · intro h c hc hc0
    refine ⟨hc, hc0, fun c' hc' hsub ↦ ?_⟩
    by_cases hc'0 : c' = 0
    · exact Or.inl hc'0
    · right
      have hXle : Submodule.span (ZMod 2) {c'} ≤ C :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc')
      have hYle : Submodule.span (ZMod 2) {c} ≤ C :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc)
      have hXdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {c'}) = 1 :=
        finrank_span_singleton hc'0
      have hYdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {c}) = 1 :=
        finrank_span_singleton hc0
      have hcs : (Submodule.span (ZMod 2) {c'}).coordSupport ⊆
          (Submodule.span (ZMod 2) {c}).coordSupport := by
        simpa [coordSupport_span_singleton_zmod2] using hsub
      have heq := h hXle hYle hXdim hYdim hcs
      have hmem : c' ∈ Submodule.span (ZMod 2) {c} :=
        heq ▸ Submodule.mem_span_singleton_self c'
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
      · exfalso
        exact hc'0 (by simpa using ha.symm)
      · simpa using ha.symm
  · intro h X Y hXC hYC hX hY hsub
    have hXbot : X ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hX
      exact one_ne_zero hX.symm
    have hYbot : Y ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hY
      exact one_ne_zero hY.symm
    obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hXbot
    obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYbot
    have _ : Module.Finite (ZMod 2) X := Module.finite_of_finrank_eq_succ hX
    have _ : Module.Finite (ZMod 2) Y := Module.finite_of_finrank_eq_succ hY
    have hSX : Submodule.span (ZMod 2) {x} = X :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxX))
        (by rw [finrank_span_singleton hx0, hX])
    have hSY : Submodule.span (ZMod 2) {y} = Y :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyY))
        (by rw [finrank_span_singleton hy0, hY])
    have hsup : Function.support x ⊆ Function.support y := by
      simpa [← hSX, ← hSY, coordSupport_span_singleton_zmod2] using hsub
    have hxy := (h y (hYC hyY) hy0).2.2 x (hXC hxX) hsup
    rcases hxy with rfl | rfl
    · exact absurd rfl hx0
    · rw [← hSX, ← hSY]

end MinimalCodewords

section AshikhminBarg

variable {ι : Type*} [Fintype ι]

/-- Maximum Hamming weight `w_∞` among nonzero codewords of a binary linear code `C` (or `0` if
`C = ⊥`). -/
@[nolint defsWithUnderscore]
noncomputable def maxNonzeroWeight (C : LinearCode (ZMod 2) ι) : ℕ :=
  sSup {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w}

/-- Definitional unfolding of `maxNonzeroWeight`. -/
theorem maxNonzeroWeight_def (C : LinearCode (ZMod 2) ι) :
    maxNonzeroWeight C = sSup {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} := by
  rfl

private lemma bddAbove_nonzeroWeights (C : LinearCode (ZMod 2) ι) :
    BddAbove {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} :=
  ⟨Fintype.card ι, fun _ ⟨_, _, _, hw⟩ ↦ hw ▸ hammingNorm_le_card_fintype⟩

/-- The Hamming weight of every nonzero codeword of `C` is at most `maxNonzeroWeight C`. -/
theorem hammingNorm_le_maxNonzeroWeight {C : LinearCode (ZMod 2) ι} {c : ι → ZMod 2}
    (hc : c ∈ C) (hc0 : c ≠ 0) :
    hammingNorm c ≤ maxNonzeroWeight C :=
  le_csSup (bddAbove_nonzeroWeights C) ⟨c, hc, hc0, rfl⟩

/-- Every nonzero binary linear code attains `maxNonzeroWeight C` at some nonzero codeword. -/
theorem exists_hammingNorm_eq_maxNonzeroWeight {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = maxNonzeroWeight C := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hmem : hammingNorm c ∈ {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} := ⟨c, hc, hc0, rfl⟩
  exact Nat.sSup_mem ⟨hammingNorm c, hmem⟩ (bddAbove_nonzeroWeights C)

/-- `maxNonzeroWeight C` equals the supremum of positive weights occurring in the weight
distribution of `C`. -/
theorem maxNonzeroWeight_eq_sSup_weightDistribution (C : LinearCode (ZMod 2) ι) :
    maxNonzeroWeight C =
      sSup {w : ℕ | 0 < w ∧ (C : Set (ι → ZMod 2)).weightDistribution w ≠ 0} := by
  rw [maxNonzeroWeight_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.weightDistribution_ne_zero_iff (Set.toFinite _),
    SetLike.mem_coe]
  constructor
  · rintro ⟨c, hc, hc0, rfl⟩
    exact ⟨hammingNorm_pos_iff.mpr hc0, c, hc, rfl⟩
  · rintro ⟨hw, c, hc, rfl⟩
    exact ⟨c, hc, hammingNorm_pos_iff.mp hw, rfl⟩

private lemma hammingNorm_add_add_eq_of_support_subset {c c' : ι → ZMod 2}
    (hsub : Function.support c' ⊆ Function.support c) :
    hammingNorm (c + c') + hammingNorm c' = hammingNorm c := by
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : c' i ≠ 0 → c i ≠ 0 := fun h ↦ hsub h
  exact (by decide : ∀ x y : ZMod 2, (y ≠ 0 → x ≠ 0) →
    (if x + y ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) = if x ≠ 0 then 1 else 0)
    (c i) (c' i) hi

/-- Lemma 4.1 (Ashikhmin–Barg condition for `p = 2`): if a binary linear code `C` satisfies
`w_0 / w_∞ > 1 / 2`, then every nonzero codeword of `C` is minimal. -/
theorem ashikhmin_barg_binary_forall_isMinimalCodeword (C : LinearCode (ZMod 2) ι)
    (h : (1 / 2 : ℝ) <
      ((C : Set (ι → ZMod 2)).hammingMinDist : ℝ) / (maxNonzeroWeight C : ℝ)) :
    ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c := by
  have hmax_pos : (0 : ℝ) < (maxNonzeroWeight C : ℝ) := by
    by_contra hle
    have h0 : maxNonzeroWeight C = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp hle)
    rw [h0, Nat.cast_zero, div_zero] at h
    norm_num at h
  have hlt_real : (maxNonzeroWeight C : ℝ) < 2 * ((C : Set (ι → ZMod 2)).hammingMinDist : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h hmax_pos
    rw [div_mul_cancel₀ _ hmax_pos.ne'] at hmul
    linarith
  have hlt : maxNonzeroWeight C < 2 * (C : Set (ι → ZMod 2)).hammingMinDist := by
    exact_mod_cast hlt_real
  intro c hc hc0
  refine ⟨hc, hc0, fun c' hc' hsub ↦ ?_⟩
  by_cases hc'0 : c' = 0
  · exact Or.inl hc'0
  · refine Or.inr ?_
    by_contra hc'c
    have hsum_mem : c + c' ∈ C := C.add_mem hc hc'
    have hsum_ne : c + c' ≠ 0 := by
      intro heq
      apply hc'c
      have h1 := congrArg (c + ·) heq
      have hcc : c + c = 0 := by
        ext i
        exact (by decide : ∀ x : ZMod 2, x + x = 0) (c i)
      rw [← add_assoc, hcc, zero_add, add_zero] at h1
      exact h1
    have hd1 : (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm c' :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hc' hc'0
    have hd2 : (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (c + c') :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hsum_mem hsum_ne
    have hmax : hammingNorm c ≤ maxNonzeroWeight C := hammingNorm_le_maxNonzeroWeight hc hc0
    have hwt : hammingNorm (c + c') + hammingNorm c' = hammingNorm c :=
      hammingNorm_add_add_eq_of_support_subset hsub
    omega

/-- Lemma 4.1 (Ashikhmin–Barg condition for `p = 2`): if a binary linear code `C` satisfies
`w_0 / w_∞ > 1 / 2`, then `C` is a minimal linear code (`C.IsMinimalCode 1`). -/
theorem ashikhmin_barg_binary (C : LinearCode (ZMod 2) ι)
    (h : (1 / 2 : ℝ) <
      ((C : Set (ι → ZMod 2)).hammingMinDist : ℝ) / (maxNonzeroWeight C : ℝ)) :
    C.IsMinimalCode 1 :=
  (isMinimalCode_one_iff_forall_isMinimalCodeword C).mpr
    (ashikhmin_barg_binary_forall_isMinimalCodeword C h)

end AshikhminBarg

/-! ### 3. Section 4 Example 2 and Theorem 4.2 -/

private lemma tableLeeWeight_bounds_of_card_eq {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n)
    (k : Fin 13) (hk : k ≠ 0) :
    (((2 ^ m - 2 ^ n) * 2 ^ m * (2 ^ m - 2 ^ (n + 1)) : ℕ) : ℚ) ≤ tableLeeWeight m D E F k ∧
      tableLeeWeight m D E F k ≤ (((2 ^ m - 2 ^ n) ^ 2 * 2 ^ m : ℕ) : ℚ) := by
  have hle1 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle2 : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4le : 4 * 2 ^ n ≤ 2 ^ m := by
    calc
      4 * 2 ^ n = 2 ^ n * 2 ^ 2 := by ring
      _ = 2 ^ (n + 2) := (pow_add 2 n 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨K, hK⟩ : ∃ K : ℚ, (2 : ℚ) ^ n = K := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℚ, (2 : ℚ) ^ m = M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℚ, M - K = P := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n)
  have h4KM : 4 * K ≤ M := hK ▸ hM ▸ by exact_mod_cast h4le
  have hKP : 3 * K ≤ P := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hPK : 0 ≤ P - K := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℚ, P * K ^ 2 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℚ, P ^ 2 * K = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℚ, K ^ 3 = C := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  have hB0 : 0 ≤ B := hB ▸ by positivity
  have hC0 : 0 ≤ C := hC ▸ by positivity
  have hCA : C ≤ A := by
    have hdiff : A - C = K ^ 2 * (P - K) := by rw [← hA, ← hC]; ring
    have hpos : 0 ≤ K ^ 2 * (P - K) := by positivity
    linarith
  have hAB : A ≤ B := by
    have hdiff : B - A = K * P * (P - K) := by rw [← hA, ← hB]; ring
    have hpos : 0 ≤ K * P * (P - K) := by positivity
    linarith
  have hL : ((definingSet D E F).card : ℚ) = P ^ 3 := by
    rw [card_definingSet, hD, hE, hF]
    push_cast [hle1]
    rw [hM, hK, hP]
    ring
  have hlow : (((2 ^ m - 2 ^ n) * 2 ^ m * (2 ^ m - 2 ^ (n + 1)) : ℕ) : ℚ) = P ^ 3 - A := by
    push_cast [hle1, hle2]
    rw [pow_succ', hM, hK, show M = P + K by linarith, ← hA]
    ring
  have hhigh : (((2 ^ m - 2 ^ n) ^ 2 * 2 ^ m : ℕ) : ℚ) = P ^ 3 + B := by
    push_cast [hle1]
    rw [hM, hK, show M = P + K by linarith, ← hB]
    ring
  rw [hlow, hhigh]
  have hk_mem : tableLeeWeight m D E F k ∈
      ({P ^ 3, P ^ 3 + B, P ^ 3 + 1 / 2 * B, P ^ 3 + 1 / 2 * (B - A),
        P ^ 3 - 1 / 2 * A, P ^ 3 - A, P ^ 3 - 1 / 2 * (A - C),
        P ^ 3 + 1 / 2 * C, P ^ 3 + C} : Set ℚ) := by
    rw [tableLeeWeight_def, hL, hD, hE, hF, hM, hK]
    fin_cases k <;> dsimp only
    · exact absurd rfl hk
    · simp
    · right; left; rw [hP, ← hB]; ring
    · right; right; left; rw [hP, ← hB]; ring
    · right; right; right; left; rw [hP, ← hB, ← hA]; ring
    · right; right; right; right; left; rw [hP, ← hA]; ring
    · right; right; right; right; right; left; rw [hP, ← hA]; ring
    · right; left; rw [hP, ← hB]; ring
    · right; right; right; right; right; left; rw [hP, ← hA]; ring
    · right; right; right; right; left; rw [hP, ← hA]; ring
    · right; right; right; right; right; right; left; rw [hP, ← hA, ← hC]; ring
    · right; right; right; right; right; right; right; left; rw [← hC]; ring
    · right; right; right; right; right; right; right; right
      rw [← hC]; simp only [Set.mem_singleton_iff]; ring
  rcases hk_mem with h | h | h | h | h | h | h | h | h <;> rw [h] <;> constructor <;> linarith

private lemma exists_mem_piece_of_freq_pos {m : ℕ} (D E F : Finset (Fin m)) (k : Fin 13)
    (hpos : 0 < tablePreimageFreq m D E F k) :
    ∃ a : MixedWord m, a ∈ piece m D E F k := by
  have hcard := card_piece_eq_tablePreimageFreq m D E F k
  have hnat : 0 < (piece m D E F k).card := by omega
  exact Finset.card_pos.mp hnat

/-- Minimum nonzero Hamming distance `w_0` of `grayImage (simplicialMixedCode D E F)` when
`|D| = |E| = |F| = n` with `n + 2 ≤ m`. -/
theorem grayImage_simplicialMixedCode_hammingMinDist {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    (grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist =
      (2 ^ m - 2 ^ n) * 2 ^ m * (2 ^ m - 2 ^ (n + 1)) := by
  let G := grayImage (simplicialMixedCode D E F)
  let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
  let w0 : ℕ := (2 ^ m - 2 ^ n) * 2 ^ m * (2 ^ m - 2 ^ (n + 1))
  change GS.hammingMinDist = w0
  have hlt1 : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 2 ^ (n + 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hfreq8 : 0 < tablePreimageFreq m D E F 8 := by
    rw [tablePreimageFreq_def]
    rw [hD, hE]
    have hpow : (1 : ℤ) < (2 : ℤ) ^ (m - n) := by
      have : 2 ^ 1 ≤ 2 ^ (m - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (by omega : 1 < 2 ^ (m - n))
    nlinarith
  obtain ⟨a0, ha0⟩ := exists_mem_piece_of_freq_pos D E F 8 hfreq8
  have hwt8 : leeWeight (codewordMap D E F a0) = w0 := by
    have hq := leeWeight_codewordMap_of_mem_piece ha0
    have h8' : tableLeeWeight m D E F 8 = (w0 : ℚ) := by
      rw [tableLeeWeight_def, card_definingSet, hD, hE, hF]
      have hle1 : 2 ^ n ≤ 2 ^ m := hlt1.le
      have hle2 : 2 ^ (n + 1) ≤ 2 ^ m := hlt2.le
      dsimp [w0]
      push_cast [hle1, hle2]
      rw [pow_succ']
      ring
    exact_mod_cast hq.trans h8'
  have hc0_mem : codewordMap D E F a0 ∈ simplicialMixedCode D E F :=
    mem_simplicialMixedCode_iff.mpr ⟨a0, rfl⟩
  have hw0_pos : 0 < w0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hlt1) Nat.one_le_two_pow) (Nat.sub_pos_of_lt hlt2)
  have hc0_ne : codewordMap D E F a0 ≠ 0 := fun heq ↦ by
    rw [heq, leeWeight_zero] at hwt8
    omega
  let v0 := grayMap {l // l ∈ definingSet D E F} (codewordMap D E F a0)
  have hv0_mem : v0 ∈ G := (mem_grayImage_iff _ _).mpr (by simp [v0, hc0_mem])
  have hv0_ne : v0 ≠ 0 := fun heq ↦ hc0_ne ((grayMap _).map_eq_zero_iff.mp heq)
  have hv0_wt : hammingNorm v0 = w0 := (hammingNorm_grayMap _).trans hwt8
  have hGne : G ≠ ⊥ := fun hbot ↦ hv0_ne (by simpa [hbot] using hv0_mem)
  have hGne_add : G.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hGne (Submodule.toAddSubgroup_injective hbot)
  refine le_antisymm ?_ ?_
  · exact hv0_wt ▸ Set.hammingMinDist_le_hammingNorm G.zero_mem hv0_mem hv0_ne
  · dsimp [GS]
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hGne_add]
    intro v hv hvne
    change v ∈ G at hv
    rw [mem_grayImage_iff] at hv
    set c := (grayMap {l // l ∈ definingSet D E F}).symm v
    have hc_ne : c ≠ 0 := fun heq ↦ hvne (by simpa [c] using (LinearEquiv.symm_apply_eq _).mp heq)
    obtain ⟨a, ha⟩ := mem_simplicialMixedCode_iff.mp hv
    obtain ⟨k, hk_eq⟩ : ∃ k, classifyPiece D E F a = k := ⟨_, rfl⟩
    have hak : a ∈ piece m D E F k := by simp [piece_def, hk_eq]
    have hwt_k : (leeWeight c : ℚ) = tableLeeWeight m D E F k := by
      rw [← ha]
      exact leeWeight_codewordMap_of_mem_piece hak
    have hk0 : k ≠ 0 := by
      rintro rfl
      have hzero : tableLeeWeight m D E F 0 = 0 := by rw [tableLeeWeight_def]
      rw [hzero, Nat.cast_eq_zero, leeWeight_eq_zero_iff] at hwt_k
      exact hc_ne hwt_k
    have hle := (tableLeeWeight_bounds_of_card_eq hn hD hE hF k hk0).1
    rw [← hwt_k, ← hammingNorm_grayMap c, LinearEquiv.apply_symm_apply] at hle
    exact_mod_cast hle

/-- Maximum nonzero Hamming weight `w_∞` of `grayImage (simplicialMixedCode D E F)` when
`|D| = |E| = |F| = n` with `n + 2 ≤ m`. -/
theorem grayImage_simplicialMixedCode_maxNonzeroWeight {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) = (2 ^ m - 2 ^ n) ^ 2 * 2 ^ m := by
  let G := grayImage (simplicialMixedCode D E F)
  let w1 : ℕ := (2 ^ m - 2 ^ n) ^ 2 * 2 ^ m
  change maxNonzeroWeight G = w1
  have hlt1 : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hle1 : 2 ^ n ≤ 2 ^ m := hlt1.le
  have hfreq2 : 0 < tablePreimageFreq m D E F 2 := by
    rw [tablePreimageFreq_def]
    rw [hE]
    have : 2 ^ 1 ≤ 2 ^ (m - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : (1 : ℤ) < (2 : ℤ) ^ (m - n) := by exact_mod_cast (by omega : 1 < 2 ^ (m - n))
    linarith
  obtain ⟨a1, ha1⟩ := exists_mem_piece_of_freq_pos D E F 2 hfreq2
  have hwt2 : leeWeight (codewordMap D E F a1) = w1 := by
    have hq := leeWeight_codewordMap_of_mem_piece ha1
    have h2' : tableLeeWeight m D E F 2 = (w1 : ℚ) := by
      rw [tableLeeWeight_def, card_definingSet, hD, hE, hF]
      dsimp [w1]
      push_cast [hle1]
      ring
    exact_mod_cast hq.trans h2'
  have hc1_mem : codewordMap D E F a1 ∈ simplicialMixedCode D E F :=
    mem_simplicialMixedCode_iff.mpr ⟨a1, rfl⟩
  have hw1_pos : 0 < w1 := Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt hlt1) 2) Nat.one_le_two_pow
  have hc1_ne : codewordMap D E F a1 ≠ 0 := fun heq ↦ by
    rw [heq, leeWeight_zero] at hwt2
    omega
  let v1 := grayMap {l // l ∈ definingSet D E F} (codewordMap D E F a1)
  have hv1_mem : v1 ∈ G := (mem_grayImage_iff _ _).mpr (by simp [v1, hc1_mem])
  have hv1_ne : v1 ≠ 0 := fun heq ↦ hc1_ne ((grayMap _).map_eq_zero_iff.mp heq)
  have hv1_wt : hammingNorm v1 = w1 := (hammingNorm_grayMap _).trans hwt2
  refine le_antisymm ?_ (hv1_wt ▸ hammingNorm_le_maxNonzeroWeight hv1_mem hv1_ne)
  refine csSup_le ⟨w1, v1, hv1_mem, hv1_ne, hv1_wt⟩ ?_
  rintro w ⟨v, hv, hvne, rfl⟩
  rw [mem_grayImage_iff] at hv
  set c := (grayMap {l // l ∈ definingSet D E F}).symm v
  have hc_ne : c ≠ 0 := fun heq ↦ hvne (by simpa [c] using (LinearEquiv.symm_apply_eq _).mp heq)
  obtain ⟨a, ha⟩ := mem_simplicialMixedCode_iff.mp hv
  obtain ⟨k, hk_eq⟩ : ∃ k, classifyPiece D E F a = k := ⟨_, rfl⟩
  have hak : a ∈ piece m D E F k := by simp [piece_def, hk_eq]
  have hwt_k : (leeWeight c : ℚ) = tableLeeWeight m D E F k := by
    rw [← ha]
    exact leeWeight_codewordMap_of_mem_piece hak
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hzero : tableLeeWeight m D E F 0 = 0 := by rw [tableLeeWeight_def]
    rw [hzero, Nat.cast_eq_zero, leeWeight_eq_zero_iff] at hwt_k
    exact hc_ne hwt_k
  have hle := (tableLeeWeight_bounds_of_card_eq hn hD hE hF k hk0).2
  rw [← hwt_k, ← hammingNorm_grayMap c, LinearEquiv.apply_symm_apply] at hle
  exact_mod_cast hle

/-- Section 4, Example 2: when `|D| = |E| = |F| = n` with `n + 2 ≤ m` (`n < m - 1`), the binary
Gray image `grayImage C_L` has parameters `[2(2^m - 2^n)^3, 3m, (2^m - 2^n) 2^m (2^m - 2^(n+1))]`,
and is self-orthogonal whenever `n ≠ 0`. -/
theorem section4_example2_params {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) =
        2 * (2 ^ m - 2 ^ n) ^ 3 ∧
      Module.finrank (ZMod 2) (grayImage (simplicialMixedCode D E F)) = 3 * m ∧
      (grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist =
        (2 ^ m - 2 ^ n) * 2 ^ m * (2 ^ m - 2 ^ (n + 1)) ∧
      (n ≠ 0 → (grayImage (simplicialMixedCode D E F)).IsSelfOrthogonal) := by
  have hlen : Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) =
      2 * (2 ^ m - 2 ^ n) ^ 3 := by
    rw [grayImage_simplicialMixedCode_length, hD, hE, hF]
    ring
  have hfin : Module.finrank (ZMod 2) (grayImage (simplicialMixedCode D E F)) = 3 * m := by
    rw [grayImage_simplicialMixedCode_finrank
      (ne_univ_of_card_lt (by omega)) (ne_univ_of_card_lt (by omega))
      (ne_univ_of_card_lt (by omega)), hD, hE]
    simp [show n ≠ m - 1 by omega]
  have hdist := grayImage_simplicialMixedCode_hammingMinDist hn hD hE hF
  refine ⟨hlen, hfin, hdist, fun hn0 ↦ ?_⟩
  exact isSelfOrthogonal_grayImage_simplicialMixedCode (hD ▸ hn0) (hE ▸ hn0) (hF ▸ hn0)

/-- Weight ratio `w_0 / w_∞` of `grayImage (simplicialMixedCode D E F)` when
`|D| = |E| = |F| = n` with `n + 2 ≤ m`, giving `(2^m - 2^(n+1)) / (2^m - 2^n) > 1 / 2`. -/
theorem grayImage_simplicialMixedCode_weightRatio {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    ((grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist :
        ℝ) /
      (maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) : ℝ) =
      ((2 : ℝ) ^ m - (2 : ℝ) ^ (n + 1)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ n) ∧
      (1 / 2 : ℝ) <
        ((grayImage (simplicialMixedCode D E F) :
          Set ({l // l ∈ definingSet D E F} ⊕
            {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist : ℝ) /
        (maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) : ℝ) := by
  rw [grayImage_simplicialMixedCode_hammingMinDist hn hD hE hF,
    grayImage_simplicialMixedCode_maxNonzeroWeight hn hD hE hF]
  have hle1 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle2 : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt1 : (2 : ℝ) ^ n < (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ n < 2 ^ m)
  have h4le : 4 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by
    have hnat : 2 ^ (n + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hn
    have hreal : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat
    rw [pow_add] at hreal
    linarith
  have hsub_ne : (2 : ℝ) ^ m - (2 : ℝ) ^ n ≠ 0 := sub_ne_zero.mpr hlt1.ne'
  have hMne : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast [hle1, hle2]
  have hratio :
      (((2 : ℝ) ^ m - (2 : ℝ) ^ n) * (2 : ℝ) ^ m * ((2 : ℝ) ^ m - (2 : ℝ) ^ (n + 1))) /
        (((2 : ℝ) ^ m - (2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ m) =
      ((2 : ℝ) ^ m - (2 : ℝ) ^ (n + 1)) / ((2 : ℝ) ^ m - (2 : ℝ) ^ n) := by
    field_simp
  refine ⟨hratio, ?_⟩
  rw [hratio, pow_succ']
  have hnum : (2 : ℝ) ^ m - (2 : ℝ) ^ n < 2 * ((2 : ℝ) ^ m - 2 * (2 : ℝ) ^ n) := by linarith
  have hden : 0 < (2 : ℝ) ^ m - (2 : ℝ) ^ n := sub_pos.mpr hlt1
  rw [lt_div_iff₀ hden]
  linarith

/-- Theorem 4.2: when `|D| = |E| = |F| = n` with `n + 2 ≤ m` (`n ≤ m - 2`), the binary Gray
image `grayImage C_L` is a minimal linear code (`IsMinimalCode 1`). -/
theorem simplicialMixedCode_grayImage_isMinimalCode {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    (grayImage (simplicialMixedCode D E F)).IsMinimalCode 1 :=
  ashikhmin_barg_binary (grayImage (simplicialMixedCode D E F))
    (grayImage_simplicialMixedCode_weightRatio hn hD hE hF).2

/-- Theorem 4.2 (elementwise form): when `|D| = |E| = |F| = n` with `n + 2 ≤ m`, every nonzero
codeword of `grayImage C_L` is minimal. -/
theorem simplicialMixedCode_grayImage_forall_isMinimalCodeword {m n : ℕ} {D E F : Finset (Fin m)}
    (hn : n + 2 ≤ m) (hD : D.card = n) (hE : E.card = n) (hF : F.card = n) :
    ∀ c ∈ grayImage (simplicialMixedCode D E F), c ≠ 0 →
      IsMinimalCodeword (grayImage (simplicialMixedCode D E F)) c :=
  (isMinimalCode_one_iff_forall_isMinimalCodeword _).mp
    (simplicialMixedCode_grayImage_isMinimalCode hn hD hE hF)

/-- Maximum nonzero Hamming weight `w_∞` of `grayImage (simplicialMixedCode D E F)` in Case II
(`|D| = |E| = |F| = m - 1`, `1 < m`). -/
theorem grayImage_simplicialMixedCode_maxNonzeroWeight_of_card_eq_sub_one {m : ℕ}
    {D E F : Finset (Fin m)} (hm : 1 < m)
    (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) = 2 ^ (3 * m - 2) := by
  rw [maxNonzeroWeight_eq_sSup_weightDistribution]
  simp_rw [weightDistribution_grayImage, leeWeightDistribution_of_card_eq_sub_one hm hD hE hF]
  have hpos4 : 0 < 2 ^ (3 * m - 2) := Nat.one_le_two_pow
  have hlt14 : 2 ^ (3 * m - 4) < 2 ^ (3 * m - 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt24 : 2 ^ (3 * m - 3) < 2 ^ (3 * m - 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h34 : 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) < 2 ^ (3 * m - 2) := by
    have h2 : 2 ^ (3 * m - 3) = 2 * 2 ^ (3 * m - 4) := by
      have : 3 * m - 3 = (3 * m - 4) + 1 := by omega
      rw [this, pow_succ']
    have h4 : 2 ^ (3 * m - 2) = 4 * 2 ^ (3 * m - 4) := by
      have : 3 * m - 2 = (3 * m - 4) + 2 := by omega
      rw [this, pow_add]
      ring
    omega
  have hmem4 : 0 < 2 ^ (3 * m - 2) ∧
      (if 2 ^ (3 * m - 2) = 0 then 1
      else if 2 ^ (3 * m - 2) = 2 ^ (3 * m - 3) then
        if E = F then 2 ^ (3 * m - 1) - 2 else 2 ^ (3 * m - 1) - 6
      else if 2 ^ (3 * m - 2) = 2 ^ (3 * m - 2) then 1
      else if 2 ^ (3 * m - 2) = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else if 2 ^ (3 * m - 2) = 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else 0) ≠ 0 := ⟨hpos4, by simp [hlt24.ne']⟩
  have hle : ∀ w : ℕ, (0 < w ∧
      (if w = 0 then 1
      else if w = 2 ^ (3 * m - 3) then
        if E = F then 2 ^ (3 * m - 1) - 2 else 2 ^ (3 * m - 1) - 6
      else if w = 2 ^ (3 * m - 2) then 1
      else if w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else if w = 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else 0) ≠ 0) → w ≤ 2 ^ (3 * m - 2) := by
    intro w ⟨hw0, hwne⟩
    by_cases hw2 : w = 2 ^ (3 * m - 3)
    · exact hw2 ▸ hlt24.le
    · by_cases hw4 : w = 2 ^ (3 * m - 2)
      · exact hw4.le
      · by_cases hw3 : w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)
        · exact hw3 ▸ h34.le
        · by_cases hw1 : w = 2 ^ (3 * m - 4)
          · exact hw1 ▸ hlt14.le
          · simp [hw0.ne', hw2, hw4, hw3, hw1] at hwne
  exact le_antisymm (csSup_le ⟨_, hmem4⟩ hle) (le_csSup ⟨2 ^ (3 * m - 2), hle⟩ hmem4)

/-- Theorem 4.2, Case II: when `|D| = |E| = |F| = m - 1` (`1 < m`), the weight ratio `w_0 / w_∞`
equals `1 / 4` when `E ≠ F` and `1 / 2` when `E = F`, so `w_0 / w_∞ ≤ 1 / 2` in all cases. -/
theorem thm4_2_case_two_weightRatio {m : ℕ} {D E F : Finset (Fin m)} (hm : 1 < m)
    (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    ((grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist :
        ℝ) /
      (maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) : ℝ) =
      (if E = F then 1 / 2 else 1 / 4) ∧
      ((grayImage (simplicialMixedCode D E F) :
        Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2)).hammingMinDist :
        ℝ) /
      (maxNonzeroWeight (grayImage (simplicialMixedCode D E F)) : ℝ) ≤ 1 / 2 := by
  rw [grayImage_simplicialMixedCode_hammingMinDist_of_card_eq_sub_one hm hD hE hF,
    grayImage_simplicialMixedCode_maxNonzeroWeight_of_card_eq_sub_one hm hD hE hF]
  have h2 : (2 : ℝ) ^ (3 * m - 2) = 2 * (2 : ℝ) ^ (3 * m - 3) := by
    have : 3 * m - 2 = (3 * m - 3) + 1 := by omega
    rw [this, pow_succ']
  have h4 : (2 : ℝ) ^ (3 * m - 2) = 4 * (2 : ℝ) ^ (3 * m - 4) := by
    have : 3 * m - 2 = (3 * m - 4) + 2 := by omega
    rw [this, pow_add]
    ring
  by_cases hEF : E = F
  · simp only [hEF, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * m - 3) := by positivity
    rw [h2]
    have hr : (2 : ℝ) ^ (3 * m - 3) / (2 * (2 : ℝ) ^ (3 * m - 3)) = 1 / 2 := by field_simp
    exact ⟨hr, hr.le⟩
  · simp only [hEF, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 * m - 4) := by positivity
    rw [h4]
    have hr : (2 : ℝ) ^ (3 * m - 4) / (4 * (2 : ℝ) ^ (3 * m - 4)) = 1 / 4 := by field_simp
    refine ⟨hr, ?_⟩
    linarith

/-- Counterexample to Theorem 4.2 Case II when `E = F`: for `m = 2` and `D = E = F = {0}`,
`w_0 / w_∞ = 1 / 2 ≠ 1 / 4`. -/
theorem thm4_2_case_two_equal_EF_counterexample :
    let D : Finset (Fin 2) := {0}
    ((grayImage (simplicialMixedCode D D D) :
        Set ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D} → ZMod 2)).hammingMinDist :
        ℝ) /
      (maxNonzeroWeight (grayImage (simplicialMixedCode D D D)) : ℝ) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ 1 / 4 := by
  intro D
  have h := (thm4_2_case_two_weightRatio (by decide : 1 < 2)
    (by decide : D.card = 2 - 1) (by decide : D.card = 2 - 1) (by decide : D.card = 2 - 1)).1
  simp only [↓reduceIte] at h
  exact ⟨h, by norm_num⟩

end Papers.arxiv_2205_06470
