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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2205_06470.GrayImageAndMinimal
public import Papers.arxiv_2205_06470.WeightExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4 Concrete Binary Gray-Image Examples, Counterexamples, and Non-Vacuity

This module formalizes Examples 3 and 4 in Section 4 of Pramod Kumar Kewat and Nilay Kumar Mondal,
*A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
codes via Gray map* (`arXiv:2205.06470v1`), together with compiling counterexamples to the $n = 0$
weight-count claims and a joint intended-domain non-vacuity witness:

1. **Section 4 Example 3 ($m = 3$, $n = 2, 1, 0$)**:
   * `section4_example3_part1`: $n = 2$, $D = \{0, 1\}$, $E = \{0, 2\}$, $F = \{1, 2\}$, yielding a
     self-orthogonal four-weight binary code $[128, 8, 32]$.
   * `section4_example3_part2`: $n = 1$, $D = \{0\}$, $E = \{1\}$, $F = \{2\}$, yielding a minimal
     self-orthogonal nine-weight binary code $[432, 9, 192]$.
   * `section4_example3_part3_five_weights_counterexample`: $n = 0$, $D = E = F = \emptyset$,
     yielding a minimal binary code $[686, 9, 336]$ with **five** distinct nonzero weights
     $\{336, 340, 344, 364, 392\}$ rather than seven (since $|L| = 343$ has multiplicity $0$).
2. **Section 4 Example 4 ($m = 4$, $n = 3, 2, 1, 0$)**:
   * `section4_example4_part1`: $n = 3$, $D = \{0, 1, 2\}$, $E = \{0, 1, 3\}$, $F = \{0, 2, 3\}$,
     yielding a self-orthogonal four-weight binary code $[1024, 11, 256]$.
   * `section4_example4_part2`: $n = 2$, $D = \{0, 1\}$, $E = \{1, 2\}$, $F = \{2, 3\}$, yielding a
     minimal self-orthogonal nine-weight binary code $[3456, 12, 1536]$.
   * `section4_example4_part3`: $n = 1$, $D = \{0\}$, $E = \{1\}$, $F = \{2\}$, yielding a minimal
     self-orthogonal nine-weight binary code $[5488, 12, 2688]$ with nonzero weights
     $\{2688, 2716, 2720, 2744, 2748, 2752, 2912, 2940, 3136\}$.
   * `section4_example4_part4_five_weights_counterexample`: $n = 0$, $D = E = F = \emptyset$,
     yielding a minimal binary code $[6750, 12, 3360]$ with **five** distinct nonzero weights
     $\{3360, 3368, 3376, 3480, 3600\}$ rather than seven (since $|L| = 3375$ has multiplicity $0$).
3. **Joint Intended-Domain Non-Vacuity Witness**:
   * `joint_intended_domain_nonvacuity_witness`: simultaneous inhabitation of all standing and main
     theorem hypotheses and conclusions on $m = 3, n = 1, D = \{0\}, E = \{1\}, F = \{2\}$.

## Main declarations

* `section4_example3_part1`, `section4_example3_part2`,
  `section4_example3_part3_five_weights_counterexample`.
* `section4_example4_part1`, `section4_example4_part2`, `section4_example4_part3`,
  `section4_example4_part4_five_weights_counterexample`.
* `joint_intended_domain_nonvacuity_witness`.

## Source correspondence

* Section 4, Example 3: `section4_example3_part1`, `section4_example3_part2`,
  `section4_example3_part3_five_weights_counterexample`.
* Section 4, Example 4: `section4_example4_part1`, `section4_example4_part2`,
  `section4_example4_part3`, `section4_example4_part4_five_weights_counterexample`.

## Formalization Notes

In Section 4 Example 3(3) ($m = 3, n = 0$) and Example 4(4) ($m = 4, n = 0$), $\Phi(C_L)$ is a
five-weight minimal binary linear code rather than a seven-weight code because the central Lee
weight $|L|$ ($343$ for $m = 3$; $3375$ for $m = 4$) and half-integer entries $k \in \{3, 5, 9,
11\}$
have multiplicity $0$ while $k \in \{2, 7\}$ and $k \in \{6, 8\}$ coincide, witnessed by
`section4_example3_part3_five_weights_counterexample` and
`section4_example4_part4_five_weights_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2205_06470

open Finset MvPolynomial Set TauCeti

private lemma mvCoeff_add (p q : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

private lemma coeff_C_mul_X_pow_mul_X_pow (c : ℤ) (a b N : ℕ) {w : ℕ}
    (ha : a + b = N) (hw : w ≤ N) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℤ).coeff
      (Finsupp.single 0 (N - w) + Finsupp.single 1 w) = if w = b then c else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
    mul_one, mul_one, coeff_monomial]
  have hiff : (Finsupp.single 0 a + Finsupp.single 1 b : Fin 2 →₀ ℕ) =
      Finsupp.single 0 (N - w) + Finsupp.single 1 w ↔ w = b := by
    constructor
    · intro h
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1
      change 0 + b = 0 + w at h1
      omega
    · rintro rfl
      have hab : a = N - w := by omega
      rw [hab]
  exact if_congr hiff rfl rfl

private lemma coeff_X_pow (N : ℕ) {w : ℕ} (hw : w ≤ N) :
    (MvPolynomial.X 0 ^ N : MvPolynomial (Fin 2) ℤ).coeff
      (Finsupp.single 0 (N - w) + Finsupp.single 1 w) = if w = 0 then 1 else 0 := by
  simpa using coeff_C_mul_X_pow_mul_X_pow 1 N 0 N (add_zero N) hw

private lemma coeff_X1_pow (N : ℕ) {w : ℕ} (hw : w ≤ N) :
    (MvPolynomial.X 1 ^ N : MvPolynomial (Fin 2) ℤ).coeff
      (Finsupp.single 0 (N - w) + Finsupp.single 1 w) = if w = N then 1 else 0 := by
  simpa using coeff_C_mul_X_pow_mul_X_pow 1 0 N N (zero_add N) hw

private lemma leeWeightEnumerator_of_not_both_sub_one {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ)
    (hne : ¬ (D.card = m - 1 ∧ E.card = m - 1)) :
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      ∑ k : Fin 13,
        MvPolynomial.C (tablePreimageFreq m D E F k) *
          MvPolynomial.X 0 ^ (2 * (definingSet D E F).card - tableLeeWeightNat m D E F k) *
          MvPolynomial.X 1 ^ tableLeeWeightNat m D E F k := by
  have h := card_ker_mul_leeWeightEnumerator hD hE hF
  simpa [hne] using h

private lemma tableLeeWeightNat_eq_of_card' {m d e f : ℕ} {D E F : Finset (Fin m)}
    (hD : D.card = d) (hE : E.card = e) (hF : F.card = f) (k : Fin 13) :
    tableLeeWeightNat m D E F k =
      let L : ℚ := ((2 ^ m - 2 ^ d) * (2 ^ m - 2 ^ e) * (2 ^ m - 2 ^ f) : ℕ)
      let d2 : ℚ := (2 : ℚ) ^ d
      let e2 : ℚ := (2 : ℚ) ^ e
      let f2 : ℚ := (2 : ℚ) ^ f
      let md : ℚ := (2 : ℚ) ^ m - d2
      let me : ℚ := (2 : ℚ) ^ m - e2
      let mf : ℚ := (2 : ℚ) ^ m - f2
      (match k with
      | 0 => (0 : ℚ)
      | 1 => L
      | 2 => L + md * e2 * mf
      | 3 => L + (1 / 2 : ℚ) * (md * me * f2)
      | 4 => L + (1 / 2 : ℚ) * (md * me * f2 - md * e2 * f2)
      | 5 => L - (1 / 2 : ℚ) * (md * e2 * f2)
      | 6 => L - md * e2 * f2
      | 7 => L + d2 * me * mf
      | 8 => L - d2 * e2 * mf
      | 9 => L - (1 / 2 : ℚ) * (d2 * me * f2)
      | 10 => L - (1 / 2 : ℚ) * (d2 * me * f2 - d2 * e2 * f2)
      | 11 => L + (1 / 2 : ℚ) * (d2 * e2 * f2)
      | 12 => L + d2 * e2 * f2).num.toNat := by
  rw [tableLeeWeightNat_def, tableLeeWeight_def, card_definingSet, hD, hE, hF]
  rfl

private lemma nonzeroWeights_eq_of_weightEnumerator {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (S : Finset ℕ) (f : ℕ → ℤ) {N : ℕ}
    (hN : Fintype.card ι = N)
    (hW : ∀ w ≤ N,
      ((C : Set (ι → ZMod 2)).weightEnumerator.coeff
        (Finsupp.single 0 (N - w) + Finsupp.single 1 w)) = f w)
    (hS : ∀ w : ℕ, (0 < w ∧ w ≤ N ∧ f w ≠ 0) ↔ w ∈ S) :
    {w : ℕ | 0 < w ∧ (C : Set (ι → ZMod 2)).weightDistribution w ≠ 0} = (S : Set ℕ) := by
  have hcoeff_eq : ∀ w ≤ N,
      ((C : Set (ι → ZMod 2)).weightDistribution w : ℤ) = f w := by
    intro w hwN
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 (N - w) + Finsupp.single 1 w
    have hcoeff := Set.coeff_weightEnumerator (C : Set (ι → ZMod 2)) e
    have hsum : e 0 + e 1 = Fintype.card ι := by
      simp only [e, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      change (N - w + 0) + (0 + w) = Fintype.card ι
      omega
    have hw1 : e 1 = w := by
      simp only [e, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      change 0 + w = w
      omega
    rw [ite_eq_left hsum, hw1] at hcoeff
    rw [← hW w hwN, hcoeff]
  ext w
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, ← hS w]
  constructor
  · rintro ⟨hw0, hwne⟩
    have hwN : w ≤ N := by
      by_contra hlt
      rw [← hN] at hlt
      exact hwne (Set.weightDistribution_eq_zero_of_card_lt (not_le.mp hlt))
    refine ⟨hw0, hwN, ?_⟩
    rw [← hcoeff_eq w hwN]
    exact_mod_cast hwne
  · rintro ⟨hw0, hwN, hfw⟩
    refine ⟨hw0, ?_⟩
    rw [← hcoeff_eq w hwN] at hfw
    exact_mod_cast hfw

/-- Section 4, Example 3(1) (`m = 3, n = 2`): for `D = {0, 1}`, `E = {0, 2}`, `F = {1, 2}`,
`grayImage C_L` is a self-orthogonal four-weight binary linear code with parameters
`[128, 8, 32]`. -/
theorem section4_example3_part1 :
    let D : Finset (Fin 3) := {0, 1}
    let E : Finset (Fin 3) := {0, 2}
    let F : Finset (Fin 3) := {1, 2}
    let G := grayImage (simplicialMixedCode D E F)
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 128 ∧
      Module.finrank (ZMod 2) G = 8 ∧
      GS.hammingMinDist = 32 ∧
      G.IsSelfOrthogonal ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} = ({32, 64, 96, 128} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 4 := by
  intro D E F G GS
  have h1 := section4_example1_params (by decide : 1 < 3)
    (by decide : D.card = 3 - 1) (by decide : E.card = 3 - 1) (by decide : F.card = 3 - 1)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 128 := by
    rw [h1.1]; norm_num
  have hdist : GS.hammingMinDist = 32 := by
    rw [h1.2.2.2]
    simp [show E ≠ F by decide]
  have hW : GS.weightEnumerator =
      X 0 ^ 128 + C 2 * X 0 ^ 96 * X 1 ^ 32 + C 250 * X 0 ^ 64 * X 1 ^ 64 +
        C 2 * X 0 ^ 32 * X 1 ^ 96 + X 1 ^ 128 := by
    rw [weightEnumerator_grayImage]
    exact section3_example1
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({32, 64, 96, 128} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G {32, 64, 96, 128}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 32 then 2 else 0) +
        (if w = 64 then 250 else 0) + (if w = 96 then 2 else 0) +
        (if w = 128 then 1 else 0)) hlen (fun w hw ↦ ?_) (fun w ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 128 hw, coeff_C_mul_X_pow_mul_X_pow 2 96 32 128 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 250 64 64 128 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 2 32 96 128 rfl hw, coeff_X1_pow 128 hw]
  refine ⟨hlen, h1.2.1, hdist, h1.2.2.1, hset, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Section 4, Example 3(2) (`m = 3, n = 1`): for `D = {0}`, `E = {1}`, `F = {2}`, `grayImage C_L`
is a minimal self-orthogonal nine-weight binary linear code with parameters `[432, 9, 192]`. -/
theorem section4_example3_part2 :
    let D : Finset (Fin 3) := {0}
    let E : Finset (Fin 3) := {1}
    let F : Finset (Fin 3) := {2}
    let G := grayImage (simplicialMixedCode D E F)
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 432 ∧
      Module.finrank (ZMod 2) G = 9 ∧
      GS.hammingMinDist = 192 ∧
      G.IsMinimalCode 1 ∧
      G.IsSelfOrthogonal ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
        ({192, 204, 208, 216, 220, 224, 240, 252, 288} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 9 := by
  intro D E F G GS
  have h2 := section4_example2_params (by decide : 1 + 2 ≤ 3)
    (by decide : D.card = 1) (by decide : E.card = 1) (by decide : F.card = 1)
  have hmin := simplicialMixedCode_grayImage_isMinimalCode (by decide : 1 + 2 ≤ 3)
    (by decide : D.card = 1) (by decide : E.card = 1) (by decide : F.card = 1)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 432 := by
    rw [h2.1]; norm_num
  have hdist : GS.hammingMinDist = 192 := by
    rw [h2.2.2.1]; norm_num
  have hW : GS.weightEnumerator =
      X 0 ^ 432 + C 11 * X 0 ^ 240 * X 1 ^ 192 + C 24 * X 0 ^ 228 * X 1 ^ 204 +
        C 6 * X 0 ^ 224 * X 1 ^ 208 + C 416 * X 0 ^ 216 * X 1 ^ 216 +
        C 36 * X 0 ^ 212 * X 1 ^ 220 + C 6 * X 0 ^ 208 * X 1 ^ 224 +
        C 2 * X 0 ^ 192 * X 1 ^ 240 + C 4 * X 0 ^ 180 * X 1 ^ 252 +
        C 6 * X 0 ^ 144 * X 1 ^ 288 := by
    rw [weightEnumerator_grayImage]
    exact section3_example2
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({192, 204, 208, 216, 220, 224, 240, 252, 288} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G
      {192, 204, 208, 216, 220, 224, 240, 252, 288}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 192 then 11 else 0) +
        (if w = 204 then 24 else 0) + (if w = 208 then 6 else 0) +
        (if w = 216 then 416 else 0) + (if w = 220 then 36 else 0) +
        (if w = 224 then 6 else 0) + (if w = 240 then 2 else 0) +
        (if w = 252 then 4 else 0) + (if w = 288 then 6 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 432 hw,
      coeff_C_mul_X_pow_mul_X_pow 11 240 192 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 24 228 204 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 224 208 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 416 216 216 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 36 212 220 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 208 224 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 2 192 240 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 4 180 252 432 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 144 288 432 rfl hw]
  refine ⟨hlen, h2.2.1, hdist, hmin, h2.2.2.2 (by decide), hset, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Section 4, Example 3(3) (`m = 3, n = 0`): for `D = E = F = ∅`, `grayImage C_L` is a minimal
binary linear code with parameters `[686, 9, 336]`, and has **five** distinct nonzero weights
`{336, 340, 344, 364, 392}` rather than seven (as the central weight `|L| = 343` has
multiplicity `0`). -/
theorem section4_example3_part3_five_weights_counterexample :
    let D : Finset (Fin 3) := ∅
    let G := grayImage (simplicialMixedCode D D D)
    let GS : Set ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D}) = 686 ∧
      Module.finrank (ZMod 2) G = 9 ∧
      GS.hammingMinDist = 336 ∧
      G.IsMinimalCode 1 ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} = ({336, 340, 344, 364, 392} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 5 ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard ≠ 7 := by
  intro D G GS
  have h2 := section4_example2_params (by decide : 0 + 2 ≤ 3)
    (by decide : D.card = 0) (by decide : D.card = 0) (by decide : D.card = 0)
  have hmin := simplicialMixedCode_grayImage_isMinimalCode (by decide : 0 + 2 ≤ 3)
    (by decide : D.card = 0) (by decide : D.card = 0) (by decide : D.card = 0)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D}) = 686 := by
    rw [h2.1]; norm_num
  have hdist : GS.hammingMinDist = 336 := by
    rw [h2.2.2.1]; norm_num
  have hD0 : D.card = 0 := by decide
  have hU : (D ∪ D).card = 0 := by decide
  have hI : (D ∩ D).card = 0 := by decide
  have hL : (definingSet D D D).card = 343 := by rw [card_definingSet, hD0]; norm_num
  have hW : GS.weightEnumerator =
      X 0 ^ 686 + C 91 * X 0 ^ 350 * X 1 ^ 336 + C 98 * X 0 ^ 346 * X 1 ^ 340 +
        C 294 * X 0 ^ 342 * X 1 ^ 344 + C 14 * X 0 ^ 322 * X 1 ^ 364 +
        C 14 * X 0 ^ 294 * X 1 ^ 392 := by
    rw [weightEnumerator_grayImage,
      leeWeightEnumerator_of_not_both_sub_one (by decide) (by decide) (by decide) (by decide)]
    repeat rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero]
    simp only [tableLeeWeightNat_eq_of_card' hD0 hD0 hD0, tablePreimageFreq_def,
      hD0, hU, hI, hL]
    norm_num
    ring
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({336, 340, 344, 364, 392} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G {336, 340, 344, 364, 392}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 336 then 91 else 0) +
        (if w = 340 then 98 else 0) + (if w = 344 then 294 else 0) +
        (if w = 364 then 14 else 0) + (if w = 392 then 14 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 686 hw,
      coeff_C_mul_X_pow_mul_X_pow 91 350 336 686 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 98 346 340 686 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 294 342 344 686 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 14 322 364 686 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 14 294 392 686 rfl hw]
  refine ⟨hlen, h2.2.1, hdist, hmin, hset, ?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset]; decide
  · rw [hset, Set.ncard_coe_finset]; decide

/-- Section 4, Example 4(1) (`m = 4, n = 3`): for `D = {0, 1, 2}`, `E = {0, 1, 3}`,
`F = {0, 2, 3}`, `grayImage C_L` is a self-orthogonal four-weight binary linear code with
parameters `[1024, 11, 256]`. -/
theorem section4_example4_part1 :
    let D : Finset (Fin 4) := {0, 1, 2}
    let E : Finset (Fin 4) := {0, 1, 3}
    let F : Finset (Fin 4) := {0, 2, 3}
    let G := grayImage (simplicialMixedCode D E F)
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 1024 ∧
      Module.finrank (ZMod 2) G = 11 ∧
      GS.hammingMinDist = 256 ∧
      G.IsSelfOrthogonal ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} = ({256, 512, 768, 1024} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 4 := by
  intro D E F G GS
  have h1 := section4_example1_params (by decide : 1 < 4)
    (by decide : D.card = 4 - 1) (by decide : E.card = 4 - 1) (by decide : F.card = 4 - 1)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 1024 := by
    rw [h1.1]; norm_num
  have hdist : GS.hammingMinDist = 256 := by
    rw [h1.2.2.2]
    simp [show E ≠ F by decide]
  have hW : GS.weightEnumerator =
      X 0 ^ 1024 + C 2 * X 0 ^ 768 * X 1 ^ 256 + C 2042 * X 0 ^ 512 * X 1 ^ 512 +
        C 2 * X 0 ^ 256 * X 1 ^ 768 + X 1 ^ 1024 := by
    rw [weightEnumerator_grayImage]
    exact section3_example3
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({256, 512, 768, 1024} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G {256, 512, 768, 1024}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 256 then 2 else 0) +
        (if w = 512 then 2042 else 0) + (if w = 768 then 2 else 0) +
        (if w = 1024 then 1 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 1024 hw, coeff_C_mul_X_pow_mul_X_pow 2 768 256 1024 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 2042 512 512 1024 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 2 256 768 1024 rfl hw, coeff_X1_pow 1024 hw]
  refine ⟨hlen, h1.2.1, hdist, h1.2.2.1, hset, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Section 4, Example 4(2) (`m = 4, n = 2`): for `D = {0, 1}`, `E = {1, 2}`, `F = {2, 3}`,
`grayImage C_L` is a minimal self-orthogonal nine-weight binary linear code with parameters
`[3456, 12, 1536]`. -/
theorem section4_example4_part2 :
    let D : Finset (Fin 4) := {0, 1}
    let E : Finset (Fin 4) := {1, 2}
    let F : Finset (Fin 4) := {2, 3}
    let G := grayImage (simplicialMixedCode D E F)
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 3456 ∧
      Module.finrank (ZMod 2) G = 12 ∧
      GS.hammingMinDist = 1536 ∧
      G.IsMinimalCode 1 ∧
      G.IsSelfOrthogonal ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
        ({1536, 1632, 1664, 1728, 1760, 1792, 1920, 2016, 2304} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 9 := by
  intro D E F G GS
  have h2 := section4_example2_params (by decide : 2 + 2 ≤ 4)
    (by decide : D.card = 2) (by decide : E.card = 2) (by decide : F.card = 2)
  have hmin := simplicialMixedCode_grayImage_isMinimalCode (by decide : 2 + 2 ≤ 4)
    (by decide : D.card = 2) (by decide : E.card = 2) (by decide : F.card = 2)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 3456 := by
    rw [h2.1]; norm_num
  have hdist : GS.hammingMinDist = 1536 := by
    rw [h2.2.2.1]; norm_num
  have hW : GS.weightEnumerator =
      X 0 ^ 3456 + C 11 * X 0 ^ 1920 * X 1 ^ 1536 + C 24 * X 0 ^ 1824 * X 1 ^ 1632 +
        C 6 * X 0 ^ 1792 * X 1 ^ 1664 + C 4000 * X 0 ^ 1728 * X 1 ^ 1728 +
        C 36 * X 0 ^ 1696 * X 1 ^ 1760 + C 6 * X 0 ^ 1664 * X 1 ^ 1792 +
        C 2 * X 0 ^ 1536 * X 1 ^ 1920 + C 4 * X 0 ^ 1440 * X 1 ^ 2016 +
        C 6 * X 0 ^ 1152 * X 1 ^ 2304 := by
    rw [weightEnumerator_grayImage]
    exact section3_example4
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({1536, 1632, 1664, 1728, 1760, 1792, 1920, 2016, 2304} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G
      {1536, 1632, 1664, 1728, 1760, 1792, 1920, 2016, 2304}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 1536 then 11 else 0) +
        (if w = 1632 then 24 else 0) + (if w = 1664 then 6 else 0) +
        (if w = 1728 then 4000 else 0) + (if w = 1760 then 36 else 0) +
        (if w = 1792 then 6 else 0) + (if w = 1920 then 2 else 0) +
        (if w = 2016 then 4 else 0) + (if w = 2304 then 6 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 3456 hw,
      coeff_C_mul_X_pow_mul_X_pow 11 1920 1536 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 24 1824 1632 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 1792 1664 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 4000 1728 1728 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 36 1696 1760 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 1664 1792 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 2 1536 1920 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 4 1440 2016 3456 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 1152 2304 3456 rfl hw]
  refine ⟨hlen, h2.2.1, hdist, hmin, h2.2.2.2 (by decide), hset, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Section 4, Example 4(3) (`m = 4, n = 1`): for `D = {0}`, `E = {1}`, `F = {2}`, `grayImage C_L`
is a minimal self-orthogonal nine-weight binary linear code with parameters `[5488, 12, 2688]`. -/
theorem section4_example4_part3 :
    let D : Finset (Fin 4) := {0}
    let E : Finset (Fin 4) := {1}
    let F : Finset (Fin 4) := {2}
    let G := grayImage (simplicialMixedCode D E F)
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 5488 ∧
      Module.finrank (ZMod 2) G = 12 ∧
      GS.hammingMinDist = 2688 ∧
      G.IsMinimalCode 1 ∧
      G.IsSelfOrthogonal ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
        ({2688, 2716, 2720, 2744, 2748, 2752, 2912, 2940, 3136} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 9 := by
  intro D E F G GS
  have h2 := section4_example2_params (by decide : 1 + 2 ≤ 4)
    (by decide : D.card = 1) (by decide : E.card = 1) (by decide : F.card = 1)
  have hmin := simplicialMixedCode_grayImage_isMinimalCode (by decide : 1 + 2 ≤ 4)
    (by decide : D.card = 1) (by decide : E.card = 1) (by decide : F.card = 1)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 5488 := by
    rw [h2.1]; norm_num
  have hdist : GS.hammingMinDist = 2688 := by
    rw [h2.2.2.1]; norm_num
  have hD : D.card = 1 := by decide
  have hE : E.card = 1 := by decide
  have hF : F.card = 1 := by decide
  have hU : (E ∪ F).card = 2 := by decide
  have hI : (E ∩ F).card = 0 := by decide
  have hL : (definingSet D E F).card = 2744 := by rw [card_definingSet, hD, hE, hF]; norm_num
  have hW : GS.weightEnumerator =
      X 0 ^ 5488 + C 67 * X 0 ^ 2800 * X 1 ^ 2688 + C 112 * X 0 ^ 2772 * X 1 ^ 2716 +
        C 42 * X 0 ^ 2768 * X 1 ^ 2720 + C 3328 * X 0 ^ 2744 * X 1 ^ 2744 +
        C 392 * X 0 ^ 2740 * X 1 ^ 2748 + C 126 * X 0 ^ 2736 * X 1 ^ 2752 +
        C 6 * X 0 ^ 2576 * X 1 ^ 2912 + C 8 * X 0 ^ 2548 * X 1 ^ 2940 +
        C 14 * X 0 ^ 2352 * X 1 ^ 3136 := by
    rw [weightEnumerator_grayImage,
      leeWeightEnumerator_of_not_both_sub_one (by decide) (by decide) (by decide) (by decide)]
    repeat rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero]
    simp only [tableLeeWeightNat_eq_of_card' hD hE hF, tablePreimageFreq_def,
      hD, hE, hF, hU, hI, hL]
    norm_num
    ring
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({2688, 2716, 2720, 2744, 2748, 2752, 2912, 2940, 3136} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G
      {2688, 2716, 2720, 2744, 2748, 2752, 2912, 2940, 3136}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 2688 then 67 else 0) +
        (if w = 2716 then 112 else 0) + (if w = 2720 then 42 else 0) +
        (if w = 2744 then 3328 else 0) + (if w = 2748 then 392 else 0) +
        (if w = 2752 then 126 else 0) + (if w = 2912 then 6 else 0) +
        (if w = 2940 then 8 else 0) + (if w = 3136 then 14 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 5488 hw,
      coeff_C_mul_X_pow_mul_X_pow 67 2800 2688 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 112 2772 2716 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 42 2768 2720 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 3328 2744 2744 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 392 2740 2748 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 126 2736 2752 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 6 2576 2912 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 8 2548 2940 5488 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 14 2352 3136 5488 rfl hw]
  refine ⟨hlen, h2.2.1, hdist, hmin, h2.2.2.2 (by decide), hset, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  decide

/-- Section 4, Example 4(4) (`m = 4, n = 0`): for `D = E = F = ∅`, `grayImage C_L` is a minimal
binary linear code with parameters `[6750, 12, 3360]`, and has **five** distinct nonzero weights
`{3360, 3368, 3376, 3480, 3600}` rather than seven (as the central weight `|L| = 3375` has
multiplicity `0`). -/
theorem section4_example4_part4_five_weights_counterexample :
    let D : Finset (Fin 4) := ∅
    let G := grayImage (simplicialMixedCode D D D)
    let GS : Set ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D} → ZMod 2) := G
    Fintype.card ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D}) = 6750 ∧
      Module.finrank (ZMod 2) G = 12 ∧
      GS.hammingMinDist = 3360 ∧
      G.IsMinimalCode 1 ∧
      {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} = ({3360, 3368, 3376, 3480, 3600} : Finset ℕ) ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard = 5 ∧
      ({w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} : Set ℕ).ncard ≠ 7 := by
  intro D G GS
  have h2 := section4_example2_params (by decide : 0 + 2 ≤ 4)
    (by decide : D.card = 0) (by decide : D.card = 0) (by decide : D.card = 0)
  have hmin := simplicialMixedCode_grayImage_isMinimalCode (by decide : 0 + 2 ≤ 4)
    (by decide : D.card = 0) (by decide : D.card = 0) (by decide : D.card = 0)
  have hlen :
      Fintype.card ({l // l ∈ definingSet D D D} ⊕ {l // l ∈ definingSet D D D}) = 6750 := by
    rw [h2.1]; norm_num
  have hdist : GS.hammingMinDist = 3360 := by
    rw [h2.2.2.1]; norm_num
  have hD0 : D.card = 0 := by decide
  have hU : (D ∪ D).card = 0 := by decide
  have hI : (D ∩ D).card = 0 := by decide
  have hL : (definingSet D D D).card = 3375 := by rw [card_definingSet, hD0]; norm_num
  have hW : GS.weightEnumerator =
      X 0 ^ 6750 + C 435 * X 0 ^ 3390 * X 1 ^ 3360 + C 450 * X 0 ^ 3382 * X 1 ^ 3368 +
        C 3150 * X 0 ^ 3374 * X 1 ^ 3376 + C 30 * X 0 ^ 3270 * X 1 ^ 3480 +
        C 30 * X 0 ^ 3150 * X 1 ^ 3600 := by
    rw [weightEnumerator_grayImage,
      leeWeightEnumerator_of_not_both_sub_one (by decide) (by decide) (by decide) (by decide)]
    repeat rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero]
    simp only [tableLeeWeightNat_eq_of_card' hD0 hD0 hD0, tablePreimageFreq_def,
      hD0, hU, hI, hL]
    norm_num
    ring
  have hset : {w : ℕ | 0 < w ∧ GS.weightDistribution w ≠ 0} =
      ({3360, 3368, 3376, 3480, 3600} : Finset ℕ) := by
    refine nonzeroWeights_eq_of_weightEnumerator G {3360, 3368, 3376, 3480, 3600}
      (fun w ↦ (if w = 0 then 1 else 0) + (if w = 3360 then 435 else 0) +
        (if w = 3368 then 450 else 0) + (if w = 3376 then 3150 else 0) +
        (if w = 3480 then 30 else 0) + (if w = 3600 then 30 else 0)) hlen (fun w hw ↦ ?_)
      (fun w ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [hW]
    simp only [mvCoeff_add, coeff_X_pow 6750 hw,
      coeff_C_mul_X_pow_mul_X_pow 435 3390 3360 6750 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 450 3382 3368 6750 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 3150 3374 3376 6750 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 30 3270 3480 6750 rfl hw,
      coeff_C_mul_X_pow_mul_X_pow 30 3150 3600 6750 rfl hw]
  refine ⟨hlen, h2.2.1, hdist, hmin, hset, ?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset]; decide
  · rw [hset, Set.ncard_coe_finset]; decide

/-- Joint intended-domain non-vacuity witness: on `m = 3, n = 1, D = {0}, E = {1}, F = {2}`, all
standing and main theorem hypotheses hold simultaneously and yield a non-degenerate `[432, 9, 192]`
doubly-even self-orthogonal minimal binary linear code with Ashikhmin–Barg ratio `2 / 3 > 1 / 2`. -/
theorem joint_intended_domain_nonvacuity_witness :
    let D : Finset (Fin 3) := {0}
    let E : Finset (Fin 3) := {1}
    let F : Finset (Fin 3) := {2}
    let C := simplicialMixedCode D E F
    let G := grayImage C
    let GS : Set ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F} → ZMod 2) := G
    (1 < 3 ∧ D ≠ Finset.univ ∧ E ≠ Finset.univ ∧ F ≠ Finset.univ ∧
      D.card = 1 ∧ E.card = 1 ∧ F.card = 1 ∧ 1 + 2 ≤ 3 ∧
      D.card ≠ 0 ∧ E.card ≠ 0 ∧ F.card ≠ 0) ∧
    (Nat.card C = 512 ∧ C ≠ ⊥ ∧ C ≠ ⊤) ∧
    (Fintype.card ({l // l ∈ definingSet D E F} ⊕ {l // l ∈ definingSet D E F}) = 432 ∧
      Module.finrank (ZMod 2) G = 9 ∧
      GS.hammingMinDist = 192 ∧
      maxNonzeroWeight G = 288 ∧
      (GS.hammingMinDist : ℝ) / (maxNonzeroWeight G : ℝ) = 2 / 3 ∧
      G.IsSelfOrthogonal ∧
      G.IsMinimalCode 1) := by
  intro D E F C G GS
  have hex := section4_example3_part2
  have hcard : Nat.card C = 512 := by
    rw [card_simplicialMixedCode (by decide) (by decide) (by decide)]
    decide
  have hCne_bot : C ≠ ⊥ := fun hbot ↦ by
    have h1 : Nat.card (⊥ : LinearCode (DualNumber (ZMod 2)) {l // l ∈ definingSet D E F}) = 1 :=
      Nat.card_unique
    rw [hbot, h1] at hcard
    omega
  have hCne_top : C ≠ ⊤ := fun htop ↦ by
    have hL : (definingSet D E F).card = 216 := by
      rw [card_definingSet, (by decide : D.card = 1), (by decide : E.card = 1),
        (by decide : F.card = 1)]
      norm_num
    have htop_card :
        Nat.card (⊤ : LinearCode (DualNumber (ZMod 2)) {l // l ∈ definingSet D E F}) = 4 ^ 216 := by
      rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_fun,
        Nat.card_eq_fintype_card (α := {l // l ∈ definingSet D E F}), Fintype.card_coe, hL,
        Nat.card_congr
          { toFun := fun a : DualNumber (ZMod 2) ↦ (a.fst, a.snd)
            invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
            left_inv := fun a ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq a
            right_inv := fun p ↦ Prod.ext (by simp) (by simp) },
        Nat.card_prod, Nat.card_zmod]
    rw [htop, htop_card] at hcard
    have h512 : 512 = 4 ^ 4 + 4 ^ 4 := by norm_num
    have hlt : 4 ^ 4 < 4 ^ 216 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hmax : maxNonzeroWeight G = 288 := by
    rw [grayImage_simplicialMixedCode_maxNonzeroWeight (by decide : 1 + 2 ≤ 3)
      (by decide : D.card = 1) (by decide : E.card = 1) (by decide : F.card = 1)]
    norm_num
  have hratio : (GS.hammingMinDist : ℝ) / (maxNonzeroWeight G : ℝ) = 2 / 3 := by
    rw [hex.2.2.1, hmax]
    norm_num
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩,
    ⟨hcard, hCne_bot, hCne_top⟩,
    ⟨hex.1, hex.2.1, hex.2.2.1, hmax, hratio, hex.2.2.2.2.1, hex.2.2.2.1⟩⟩

end Papers.arxiv_2205_06470
