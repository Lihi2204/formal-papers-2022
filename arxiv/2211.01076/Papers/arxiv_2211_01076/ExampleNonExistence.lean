module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Papers.arxiv_2211_01076.Factorizations

import Papers.arxiv_2211_01076.RabinCertificates

/-!
# Special Wilson Prime Non-Existence in Subsection 7.4 Examples

Over finite fields `ZMod 2` and `ZMod 3`, this module formalizes the computational non-existence
results for special Wilson primes in Subsection 7.4 (`Examples`), Example (0) and Example (1), of
Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic derivatives and strange
factorizations*, Journal de Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076` (v1):

1. **Degree `8` over `ZMod 2` (`c ≠ 0`)**:
   `no_specialWilson_zmod_two_eight_derivative` and `no_specialWilson_zmod_two_eight`.
2. **Degree `9` over `ZMod 3` (`c = -1`)**:
   `no_specialWilson_zmod_three_nine_neg_one_derivative` and
   `no_specialWilson_zmod_three_nine_neg_one`.
3. **Degree `12` over `ZMod 3` (`c ≠ 0`)**:
   `no_specialWilson_zmod_three_twelve_derivative` and `no_specialWilson_zmod_three_twelve`.
4. **Joint non-vacuity benchmark**: `exampleNonExistence_nonvacuity`.

## Main declarations

* `no_specialWilson_zmod_two_eight_derivative`, `no_specialWilson_zmod_two_eight`.
* `no_specialWilson_zmod_three_nine_neg_one_derivative`,
  `no_specialWilson_zmod_three_nine_neg_one`.
* `no_specialWilson_zmod_three_twelve_derivative`, `no_specialWilson_zmod_three_twelve`.
* `exampleNonExistence_nonvacuity`.

## Source correspondence

* `main.tex`, Subsection 7.4 (`Examples`), `arXiv:2211.01076v1`:
  * Example (0): `no_specialWilson_zmod_two_eight_derivative`, `no_specialWilson_zmod_two_eight`.
  * Example (1): `no_specialWilson_zmod_three_nine_neg_one_derivative`,
    `no_specialWilson_zmod_three_nine_neg_one`, `no_specialWilson_zmod_three_twelve_derivative`,
    `no_specialWilson_zmod_three_twelve`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Coefficient Extraction Helpers -/

section Helpers

private lemma coeff_one_eq_of_derivative_eq_C {p : ℕ} {f : (ZMod p)[X]} {c : ZMod p}
    (hder : derivative f = C c) : f.coeff 1 = c := by
  have hc := congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) hder
  simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one, coeff_C_zero] using hc

private lemma coeff_succ_eq_zero_of_derivative_eq_C {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} {c : ZMod p} (hder : derivative f = C c) {k : ℕ}
    (hk : 1 ≤ k) (hndvd : ¬ p ∣ k + 1) : f.coeff (k + 1) = 0 := by
  have hc := congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) hder
  rw [coeff_derivative, coeff_C_of_ne_zero (by omega)] at hc
  have hne : ((k : ZMod p) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact (ZMod.natCast_eq_zero_iff (k + 1) p).not.mpr hndvd
  exact (mul_eq_zero.mp hc).resolve_right hne

private lemma coeff_toNatPoly {p : ℕ} :
    ∀ (l : List ℕ) (i : ℕ), (toNatPoly p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, i + 1 => by simp [coeff_toNatPoly l i]

private lemma getD_eq_zero_of_length_le :
    ∀ (l : List ℕ) (k : ℕ), l.length ≤ k → l.getD k 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, hk => by simp at hk
  | _ :: l, k + 1, hk => getD_eq_zero_of_length_le l k (by simpa using hk)

private lemma polyToNatList_eq_of_coeffs {p d : ℕ} [NeZero p] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = d) {l : List ℕ} (hlen : l.length = d + 1)
    (hlt : ∀ x ∈ l, x < p) (hcoeff : ∀ i ≤ d, f.coeff i = ((l.getD i 0 : ℕ) : ZMod p)) :
    polyToNatList d f = l := by
  have hpoly : f = toNatPoly p l := by
    ext k
    rw [coeff_toNatPoly]
    rcases le_or_gt k d with hk | hk
    · exact hcoeff k hk
    · rw [getD_eq_zero_of_length_le l k (by omega), Nat.cast_zero,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hpoly, polyToNatList_toNatPoly hlen hlt]

end Helpers

/-! ### 2. Reducibility Certificate Tables and `decide` Verification -/

section CertificateTables

private def redCertsTwoEight : List (List ℕ × List ℕ) := [
  ([1, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1]),
  ([1, 1, 1, 0, 1, 0, 0, 0, 1], [1, 0, 0, 1, 1]),
  ([1, 1, 1, 0, 0, 0, 1, 0, 1], [1, 1, 0, 1]),
  ([1, 1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 1])
]

private def redCertsThreeNineNegOne : List (List ℕ × List ℕ) := [
  ([1, 2, 0, 0, 0, 0, 0, 0, 0, 1], [2, 2, 0, 1]),
  ([2, 2, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 0, 1]),
  ([1, 2, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1]),
  ([2, 2, 0, 1, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 1, 0, 0, 1], [2, 2, 1]),
  ([2, 2, 0, 0, 0, 0, 2, 0, 0, 1], [1, 0, 1]),
  ([1, 2, 0, 1, 0, 0, 2, 0, 0, 1], [2, 2, 1]),
  ([1, 2, 0, 2, 0, 0, 2, 0, 0, 1], [2, 1, 1])
]

private def redCertsThreeTwelve : List (List ℕ × List ℕ) := [
  ([1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], [1, 0, 0, 0, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 2, 0, 1, 1]),
  ([1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1], [2, 0, 0, 2, 1]),
  ([1, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1], [1, 0, 1]),
  ([1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1], [1, 1, 1, 1, 1]),
  ([1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1], [2, 2, 1, 2, 2, 1, 1]),
  ([1, 1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1], [1, 0, 0, 2, 0, 1, 1]),
  ([1, 1, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1], [2, 1, 1]),
  ([1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 1, 1]),
  ([1, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1], [2, 2, 2, 1]),
  ([1, 1, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 1], [1, 0, 2, 1]),
  ([1, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1], [2, 2, 1]),
  ([2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 0, 1]),
  ([2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 1, 2, 0, 1]),
  ([2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1], [2, 1, 0, 0, 1]),
  ([2, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1], [2, 1, 1, 2, 0, 1]),
  ([2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 1, 0, 1, 1]),
  ([2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], [2, 1, 2, 0, 2, 1]),
  ([2, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1], [2, 2, 2, 1, 1, 1, 1]),
  ([2, 1, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1], [2, 1, 0, 0, 1, 1]),
  ([2, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1], [2, 2, 0, 2, 1]),
  ([2, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1], [2, 1, 1, 2, 1]),
  ([2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 1, 2, 1]),
  ([2, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1], [1, 2, 2, 0, 2, 1]),
  ([1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], [1, 0, 0, 0, 1]),
  ([1, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [1, 1, 0, 2, 1]),
  ([1, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1], [2, 0, 0, 1, 1]),
  ([1, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1], [1, 0, 1]),
  ([1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 2, 1]),
  ([1, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1], [2, 0, 1, 1]),
  ([1, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1], [1, 2, 1, 1]),
  ([1, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1], [2, 1, 1]),
  ([1, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1], [1, 2, 1, 2, 1]),
  ([1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1], [2, 1, 1, 1, 2, 2, 1]),
  ([1, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 2, 1]),
  ([1, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 1], [2, 2, 1]),
  ([2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 2, 1, 0, 1]),
  ([2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], [2, 0, 2, 2, 0, 1]),
  ([2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1], [2, 2, 0, 0, 1]),
  ([2, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1], [1, 1, 2, 2, 0, 1]),
  ([2, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1], [2, 2, 1, 1, 1]),
  ([2, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], [2, 1, 0, 1, 1]),
  ([2, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1], [2, 1, 1, 1]),
  ([2, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1], [2, 2, 1, 0, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], [2, 2, 0, 2, 1]),
  ([2, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 1], [1, 2, 1, 2, 0, 1, 1]),
  ([2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 1], [1, 1, 0, 0, 2, 1])
]

private lemma redCertsTwoEight_all_ok :
    redCertsTwoEight.all (fun e ↦ natFactorCertValid 2 8 e.1 e.2) = true := by
  decide

private def twoEightCoverBool : Bool :=
  [0, 1].all fun c0 ↦ [0, 1].all fun c2 ↦ [0, 1].all fun c4 ↦ [0, 1].all fun c6 ↦
    let f : List ℕ := [c0, 1, c2, 0, c4, 0, c6, 0, 1]
    natPolyEval 2 f 0 == 0 || natPolyEval 2 f 1 == 0 ||
      redCertsTwoEight.any (fun e ↦ e.1 == f)

private lemma twoEightCoverBool_ok : twoEightCoverBool = true := by decide

private lemma redCertsTwoEight_cover :
    ∀ c0 c2 c4 c6 : Fin 2,
      let f : List ℕ := [c0.val, 1, c2.val, 0, c4.val, 0, c6.val, 0, 1]
      (natPolyEval 2 f 0 == 0 || natPolyEval 2 f 1 == 0 ||
        redCertsTwoEight.any (fun e ↦ e.1 == f)) = true := by
  have hmem : ∀ x : Fin 2, x.val ∈ ([0, 1] : List ℕ) := fun x ↦ by fin_cases x <;> simp
  have h := twoEightCoverBool_ok
  simp only [twoEightCoverBool, List.all_eq_true] at h
  intro c0 c2 c4 c6
  exact (((h _ (hmem c0)) _ (hmem c2)) _ (hmem c4)) _ (hmem c6)

private lemma redCertsThreeNineNegOne_all_ok :
    redCertsThreeNineNegOne.all (fun e ↦ natFactorCertValid 3 9 e.1 e.2) = true := by
  decide

private def threeNineNegOneCoverBool : Bool :=
  [0, 1, 2].all fun a0 ↦ [0, 1, 2].all fun a1 ↦ [0, 1, 2].all fun a2 ↦
    let f : List ℕ := [a0, 2, 0, a1, 0, 0, a2, 0, 0, 1]
    natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
      redCertsThreeNineNegOne.any (fun e ↦ e.1 == f)

private lemma threeNineNegOneCoverBool_ok : threeNineNegOneCoverBool = true := by decide

private lemma redCertsThreeNineNegOne_cover :
    ∀ a0 a1 a2 : Fin 3,
      let f : List ℕ := [a0.val, 2, 0, a1.val, 0, 0, a2.val, 0, 0, 1]
      (natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
        redCertsThreeNineNegOne.any (fun e ↦ e.1 == f)) = true := by
  have hmem : ∀ x : Fin 3, x.val ∈ ([0, 1, 2] : List ℕ) := fun x ↦ by fin_cases x <;> simp
  have h := threeNineNegOneCoverBool_ok
  simp only [threeNineNegOneCoverBool, List.all_eq_true] at h
  intro a0 a1 a2
  exact ((h _ (hmem a0)) _ (hmem a1)) _ (hmem a2)

private lemma redCertsThreeTwelve_first_ok :
    (redCertsThreeTwelve.take 24).all (fun e ↦ natFactorCertValid 3 12 e.1 e.2) = true := by
  decide

private lemma redCertsThreeTwelve_second_ok :
    (redCertsThreeTwelve.drop 24).all (fun e ↦ natFactorCertValid 3 12 e.1 e.2) = true := by
  decide

private lemma redCertsThreeTwelve_all_ok :
    redCertsThreeTwelve.all (fun e ↦ natFactorCertValid 3 12 e.1 e.2) = true := by
  rw [← List.take_append_drop 24 redCertsThreeTwelve, List.all_append,
    redCertsThreeTwelve_first_ok, redCertsThreeTwelve_second_ok, Bool.and_self]

private def threeTwelveCoverBool (b0 c : ℕ) : Bool :=
  [0, 1, 2].all fun b1 ↦ [0, 1, 2].all fun b2 ↦ [0, 1, 2].all fun b3 ↦
    let f : List ℕ := [b0, c, 0, b1, 0, 0, b2, 0, 0, b3, 0, 0, 1]
    natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
      redCertsThreeTwelve.any (fun e ↦ e.1 == f)

private lemma threeTwelve01_ok : threeTwelveCoverBool 0 1 = true := by decide
private lemma threeTwelve02_ok : threeTwelveCoverBool 0 2 = true := by decide
private lemma threeTwelve11_ok : threeTwelveCoverBool 1 1 = true := by decide
private lemma threeTwelve21_ok : threeTwelveCoverBool 2 1 = true := by decide
private lemma threeTwelve12_ok : threeTwelveCoverBool 1 2 = true := by decide
private lemma threeTwelve22_ok : threeTwelveCoverBool 2 2 = true := by decide

private lemma redCertsThreeTwelve_cover :
    ∀ c b0 b1 b2 b3 : Fin 3, c.val ≠ 0 →
      let f : List ℕ := [b0.val, c.val, 0, b1.val, 0, 0, b2.val, 0, 0, b3.val, 0, 0, 1]
      (natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
        redCertsThreeTwelve.any (fun e ↦ e.1 == f)) = true := by
  have hmem : ∀ x : Fin 3, x.val ∈ ([0, 1, 2] : List ℕ) := fun x ↦ by fin_cases x <;> simp
  have huse : ∀ {b0 c : ℕ}, threeTwelveCoverBool b0 c = true → ∀ b1 b2 b3 : Fin 3,
      let f : List ℕ := [b0, c, 0, b1.val, 0, 0, b2.val, 0, 0, b3.val, 0, 0, 1]
      (natPolyEval 3 f 0 == 0 || natPolyEval 3 f 1 == 0 || natPolyEval 3 f 2 == 0 ||
        redCertsThreeTwelve.any (fun e ↦ e.1 == f)) = true := by
    intro b0 c hcov b1 b2 b3
    simp only [threeTwelveCoverBool, List.all_eq_true] at hcov
    exact ((hcov _ (hmem b1)) _ (hmem b2)) _ (hmem b3)
  intro c b0 b1 b2 b3 hc
  fin_cases b0 <;> fin_cases c
  · exact absurd rfl hc
  · exact huse threeTwelve01_ok b1 b2 b3
  · exact huse threeTwelve02_ok b1 b2 b3
  · exact absurd rfl hc
  · exact huse threeTwelve11_ok b1 b2 b3
  · exact huse threeTwelve12_ok b1 b2 b3
  · exact absurd rfl hc
  · exact huse threeTwelve21_ok b1 b2 b3
  · exact huse threeTwelve22_ok b1 b2 b3

end CertificateTables

/-! ### 3. Non-Existence of Special Wilson Primes in Subsection 7.4 -/

section NonExistence

private lemma polyToNatList_two_eight {℘ : (ZMod 2)[X]} (hmon : ℘.Monic) (hdeg : ℘.natDegree = 8)
    {c : ZMod 2} (hc : c ≠ 0) (hder : derivative ℘ = C c) :
    polyToNatList 8 ℘ = [(℘.coeff 0).val, 1, (℘.coeff 2).val, 0, (℘.coeff 4).val, 0,
      (℘.coeff 6).val, 0, 1] := by
  have hc1 : c = 1 := by
    fin_cases c
    · exact absurd rfl hc
    · rfl
  have h1 : ℘.coeff 1 = 1 := hc1 ▸ coeff_one_eq_of_derivative_eq_C hder
  have h3 : ℘.coeff 3 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h5 : ℘.coeff 5 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h7 : ℘.coeff 7 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h8 : ℘.coeff 8 = 1 := hdeg ▸ hmon.coeff_natDegree
  refine polyToNatList_eq_of_coeffs hdeg rfl ?_ fun i hi ↦ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨ZMod.val_lt _, by decide, ZMod.val_lt _, by decide, ZMod.val_lt _, by decide,
      ZMod.val_lt _, by decide, by decide⟩
  · match i with
    | 0 => exact (ZMod.natCast_zmod_val _).symm
    | 1 => exact h1.trans Nat.cast_one.symm
    | 2 => exact (ZMod.natCast_zmod_val _).symm
    | 3 => exact h3.trans Nat.cast_zero.symm
    | 4 => exact (ZMod.natCast_zmod_val _).symm
    | 5 => exact h5.trans Nat.cast_zero.symm
    | 6 => exact (ZMod.natCast_zmod_val _).symm
    | 7 => exact h7.trans Nat.cast_zero.symm
    | 8 => exact h8.trans Nat.cast_one.symm
    | _ + 9 => exact absurd hi (by omega)

/-- **Example 7.4(0) (`q = 2, d = 8`)**: over `ZMod 2`, no monic irreducible polynomial `℘` of
degree `8` has formal derivative `C c` with `c ≠ 0`. -/
theorem no_specialWilson_zmod_two_eight_derivative :
    ∀ ℘ : (ZMod 2)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 8 →
      ∀ c : ZMod 2, c ≠ 0 → derivative ℘ ≠ C c := by
  classical
  intro ℘ hmon hirr hdeg c hc hder
  have hcover : ∀ g : (ZMod 2)[X], g.Monic → g.natDegree = 8 → derivative g = C c →
      (∃ x : Fin 2, natPolyEval 2 (polyToNatList 8 g) x.val = 0) ∨
      redCertsTwoEight.any (fun e ↦ e.1 == polyToNatList 8 g) = true ∨
      ([] : List (List ℕ × List (ℕ × List ℕ × List ℕ))).any (fun e ↦ e.1 == polyToNatList 8 g) =
        true := by
    intro g hg_mon hg_deg hg_der
    have hlist := polyToNatList_two_eight hg_mon hg_deg hc hg_der
    have hcov := redCertsTwoEight_cover ⟨(g.coeff 0).val, ZMod.val_lt _⟩
      ⟨(g.coeff 2).val, ZMod.val_lt _⟩ ⟨(g.coeff 4).val, ZMod.val_lt _⟩
      ⟨(g.coeff 6).val, ZMod.val_lt _⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hcov
    rw [← hlist] at hcov
    rcases hcov with (h0 | h1) | hred
    · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
    · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
    · exact Or.inr (Or.inl hred)
  obtain ⟨e, he, _⟩ := forall_mem_filter_monicIrreduciblesFinset_of_certs 2 8 (by decide)
    (fun g ↦ derivative g = C c) [] redCertsTwoEight redCertsTwoEight_all_ok hcover ℘
    (Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hmon, hirr, hdeg⟩, hder⟩)
  exact List.not_mem_nil he

/-- **Example 7.4(0) (`q = 2, d = 8`)**: over `ZMod 2`, no monic irreducible polynomial `℘` of
degree `8` divides `carlitzL (ZMod 2) 7 - C c` for `c ≠ 0`. -/
theorem no_specialWilson_zmod_two_eight :
    ∀ ℘ : (ZMod 2)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 8 →
      ∀ c : ZMod 2, c ≠ 0 → ¬ (℘ ∣ carlitzL (ZMod 2) 7 - C c) := by
  intro ℘ hmon hirr hdeg c hc hdvd
  have hder : derivative ℘ = (-1 : (ZMod 2)[X]) ^ (8 - 1) * C c :=
    ((specialWilson_tfae (by decide : 1 < 8) hc hmon hirr hdeg).out 1 3).mp hdvd
  have hneg : (-1 : (ZMod 2)[X]) ^ (8 - 1) = 1 := by
    have h2 : (-1 : (ZMod 2)[X]) = 1 := by
      rw [← C_1, ← C_neg]
      exact congrArg C (by decide)
    rw [h2, one_pow]
  rw [hneg, one_mul] at hder
  exact no_specialWilson_zmod_two_eight_derivative ℘ hmon hirr hdeg c hc hder

private lemma polyToNatList_three_nine_neg_one {℘ : (ZMod 3)[X]} (hmon : ℘.Monic)
    (hdeg : ℘.natDegree = 9) (hder : derivative ℘ = C (-1)) :
    polyToNatList 9 ℘ = [(℘.coeff 0).val, 2, 0, (℘.coeff 3).val, 0, 0, (℘.coeff 6).val, 0, 0,
      1] := by
  have h1 : ℘.coeff 1 = -1 := coeff_one_eq_of_derivative_eq_C hder
  have h2 : ℘.coeff 2 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h4 : ℘.coeff 4 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h5 : ℘.coeff 5 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h7 : ℘.coeff 7 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h8 : ℘.coeff 8 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h9 : ℘.coeff 9 = 1 := hdeg ▸ hmon.coeff_natDegree
  refine polyToNatList_eq_of_coeffs hdeg rfl ?_ fun i hi ↦ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨ZMod.val_lt _, by decide, by decide, ZMod.val_lt _, by decide, by decide,
      ZMod.val_lt _, by decide, by decide, by decide⟩
  · match i with
    | 0 => exact (ZMod.natCast_zmod_val _).symm
    | 1 => exact h1.trans (by decide : (-1 : ZMod 3) = ((2 : ℕ) : ZMod 3))
    | 2 => exact h2.trans Nat.cast_zero.symm
    | 3 => exact (ZMod.natCast_zmod_val _).symm
    | 4 => exact h4.trans Nat.cast_zero.symm
    | 5 => exact h5.trans Nat.cast_zero.symm
    | 6 => exact (ZMod.natCast_zmod_val _).symm
    | 7 => exact h7.trans Nat.cast_zero.symm
    | 8 => exact h8.trans Nat.cast_zero.symm
    | 9 => exact h9.trans Nat.cast_one.symm
    | _ + 10 => exact absurd hi (by omega)

/-- **Example 7.4(1) (`q = 3, d = 9, c = -1`)**: over `ZMod 3`, no monic irreducible polynomial `℘`
of degree `9` has formal derivative `C (-1)`. -/
theorem no_specialWilson_zmod_three_nine_neg_one_derivative :
    ∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 9 → derivative ℘ ≠ C (-1) := by
  classical
  intro ℘ hmon hirr hdeg hder
  have hcover : ∀ g : (ZMod 3)[X], g.Monic → g.natDegree = 9 → derivative g = C (-1) →
      (∃ x : Fin 3, natPolyEval 3 (polyToNatList 9 g) x.val = 0) ∨
      redCertsThreeNineNegOne.any (fun e ↦ e.1 == polyToNatList 9 g) = true ∨
      ([] : List (List ℕ × List (ℕ × List ℕ × List ℕ))).any (fun e ↦ e.1 == polyToNatList 9 g) =
        true := by
    intro g hg_mon hg_deg hg_der
    have hlist := polyToNatList_three_nine_neg_one hg_mon hg_deg hg_der
    have hcov := redCertsThreeNineNegOne_cover ⟨(g.coeff 0).val, ZMod.val_lt _⟩
      ⟨(g.coeff 3).val, ZMod.val_lt _⟩ ⟨(g.coeff 6).val, ZMod.val_lt _⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hcov
    rw [← hlist] at hcov
    rcases hcov with ((h0 | h1) | h2) | hred
    · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
    · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
    · exact Or.inl ⟨⟨2, by decide⟩, h2⟩
    · exact Or.inr (Or.inl hred)
  obtain ⟨e, he, _⟩ := forall_mem_filter_monicIrreduciblesFinset_of_certs 3 9 (by decide)
    (fun g ↦ derivative g = C (-1)) [] redCertsThreeNineNegOne redCertsThreeNineNegOne_all_ok
    hcover ℘ (Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hmon, hirr, hdeg⟩, hder⟩)
  exact List.not_mem_nil he

/-- **Example 7.4(1) (`q = 3, d = 9, c = -1`)**: over `ZMod 3`, no monic irreducible polynomial `℘`
of degree `9` divides `carlitzL (ZMod 3) 8 - C (-1)`. -/
theorem no_specialWilson_zmod_three_nine_neg_one :
    ∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 9 →
      ¬ (℘ ∣ carlitzL (ZMod 3) 8 - C (-1)) := by
  intro ℘ hmon hirr hdeg hdvd
  have hder : derivative ℘ = (-1 : (ZMod 3)[X]) ^ (9 - 1) * C (-1) :=
    ((specialWilson_tfae (by decide : 1 < 9) (by decide : (-1 : ZMod 3) ≠ 0)
      hmon hirr hdeg).out 1 3).mp hdvd
  have hneg : (-1 : (ZMod 3)[X]) ^ (9 - 1) = 1 := by
    rw [show (9 - 1 : ℕ) = 2 * 4 from rfl, pow_mul, neg_one_sq, one_pow]
  rw [hneg, one_mul] at hder
  exact no_specialWilson_zmod_three_nine_neg_one_derivative ℘ hmon hirr hdeg hder

private lemma polyToNatList_three_twelve {℘ : (ZMod 3)[X]} (hmon : ℘.Monic)
    (hdeg : ℘.natDegree = 12) {c : ZMod 3} (hder : derivative ℘ = C c) :
    polyToNatList 12 ℘ = [(℘.coeff 0).val, c.val, 0, (℘.coeff 3).val, 0, 0, (℘.coeff 6).val,
      0, 0, (℘.coeff 9).val, 0, 0, 1] := by
  have h1 : ℘.coeff 1 = c := coeff_one_eq_of_derivative_eq_C hder
  have h2 : ℘.coeff 2 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h4 : ℘.coeff 4 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h5 : ℘.coeff 5 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h7 : ℘.coeff 7 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h8 : ℘.coeff 8 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h10 : ℘.coeff 10 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h11 : ℘.coeff 11 = 0 := coeff_succ_eq_zero_of_derivative_eq_C hder (by decide) (by decide)
  have h12 : ℘.coeff 12 = 1 := hdeg ▸ hmon.coeff_natDegree
  refine polyToNatList_eq_of_coeffs hdeg rfl ?_ fun i hi ↦ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by decide, ZMod.val_lt _, by decide, by decide,
      ZMod.val_lt _, by decide, by decide, ZMod.val_lt _, by decide, by decide, by decide⟩
  · match i with
    | 0 => exact (ZMod.natCast_zmod_val _).symm
    | 1 => exact h1.trans (ZMod.natCast_zmod_val _).symm
    | 2 => exact h2.trans Nat.cast_zero.symm
    | 3 => exact (ZMod.natCast_zmod_val _).symm
    | 4 => exact h4.trans Nat.cast_zero.symm
    | 5 => exact h5.trans Nat.cast_zero.symm
    | 6 => exact (ZMod.natCast_zmod_val _).symm
    | 7 => exact h7.trans Nat.cast_zero.symm
    | 8 => exact h8.trans Nat.cast_zero.symm
    | 9 => exact (ZMod.natCast_zmod_val _).symm
    | 10 => exact h10.trans Nat.cast_zero.symm
    | 11 => exact h11.trans Nat.cast_zero.symm
    | 12 => exact h12.trans Nat.cast_one.symm
    | _ + 13 => exact absurd hi (by omega)

/-- **Example 7.4(1) (`q = 3, d = 12`)**: over `ZMod 3`, no monic irreducible polynomial `℘` of
degree `12` has formal derivative `C c` with `c ≠ 0`. -/
theorem no_specialWilson_zmod_three_twelve_derivative :
    ∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 12 →
      ∀ c : ZMod 3, c ≠ 0 → derivative ℘ ≠ C c := by
  classical
  intro ℘ hmon hirr hdeg c hc hder
  have hcover : ∀ g : (ZMod 3)[X], g.Monic → g.natDegree = 12 → derivative g = C c →
      (∃ x : Fin 3, natPolyEval 3 (polyToNatList 12 g) x.val = 0) ∨
      redCertsThreeTwelve.any (fun e ↦ e.1 == polyToNatList 12 g) = true ∨
      ([] : List (List ℕ × List (ℕ × List ℕ × List ℕ))).any (fun e ↦ e.1 == polyToNatList 12 g) =
        true := by
    intro g hg_mon hg_deg hg_der
    have hlist := polyToNatList_three_twelve hg_mon hg_deg hg_der
    have hc_val : c.val ≠ 0 := fun h0 ↦
      hc (by rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
    have hcov := redCertsThreeTwelve_cover ⟨c.val, ZMod.val_lt _⟩
      ⟨(g.coeff 0).val, ZMod.val_lt _⟩ ⟨(g.coeff 3).val, ZMod.val_lt _⟩
      ⟨(g.coeff 6).val, ZMod.val_lt _⟩ ⟨(g.coeff 9).val, ZMod.val_lt _⟩ hc_val
    simp only [Bool.or_eq_true, beq_iff_eq] at hcov
    rw [← hlist] at hcov
    rcases hcov with ((h0 | h1) | h2) | hred
    · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
    · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
    · exact Or.inl ⟨⟨2, by decide⟩, h2⟩
    · exact Or.inr (Or.inl hred)
  obtain ⟨e, he, _⟩ := forall_mem_filter_monicIrreduciblesFinset_of_certs 3 12 (by decide)
    (fun g ↦ derivative g = C c) [] redCertsThreeTwelve redCertsThreeTwelve_all_ok hcover ℘
    (Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hmon, hirr, hdeg⟩, hder⟩)
  exact List.not_mem_nil he

/-- **Example 7.4(1) (`q = 3, d = 12`)**: over `ZMod 3`, no monic irreducible polynomial `℘` of
degree `12` divides `carlitzL (ZMod 3) 11 - C c` for `c ≠ 0`. -/
theorem no_specialWilson_zmod_three_twelve :
    ∀ ℘ : (ZMod 3)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = 12 →
      ∀ c : ZMod 3, c ≠ 0 → ¬ (℘ ∣ carlitzL (ZMod 3) 11 - C c) := by
  intro ℘ hmon hirr hdeg c hc hdvd
  have hder : derivative ℘ = (-1 : (ZMod 3)[X]) ^ (12 - 1) * C c :=
    ((specialWilson_tfae (by decide : 1 < 12) hc hmon hirr hdeg).out 1 3).mp hdvd
  have hneg : (-1 : (ZMod 3)[X]) ^ (12 - 1) * C c = C (-c) := by
    rw [show (12 - 1 : ℕ) = 2 * 5 + 1 from rfl, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul, C_neg]
  rw [hneg] at hder
  exact no_specialWilson_zmod_three_twelve_derivative ℘ hmon hirr hdeg (-c)
    (neg_ne_zero.mpr hc) hder

end NonExistence

/-! ### 4. Joint Non-Vacuity Benchmark -/

section Benchmarks

/-- Joint non-vacuity benchmark for Subsection 7.4 non-existence examples, witnessing inhabited
monic irreducible polynomials of degrees `8` over `ZMod 2`, `9` over `ZMod 3`, and `12` over
`ZMod 3`, together with the failure of the corresponding special Wilson divisibility conditions. -/
theorem exampleNonExistence_nonvacuity :
    (∃ ℘₈ : (ZMod 2)[X], ℘₈.Monic ∧ Irreducible ℘₈ ∧ ℘₈.natDegree = 8 ∧
      ¬ (℘₈ ∣ carlitzL (ZMod 2) 7 - C 1)) ∧
    (∃ ℘₉ : (ZMod 3)[X], ℘₉.Monic ∧ Irreducible ℘₉ ∧ ℘₉.natDegree = 9 ∧
      ¬ (℘₉ ∣ carlitzL (ZMod 3) 8 - C (-1))) ∧
    (∃ ℘₁₂ : (ZMod 3)[X], ℘₁₂.Monic ∧ Irreducible ℘₁₂ ∧ ℘₁₂.natDegree = 12 ∧
      ∀ c : ZMod 3, c ≠ 0 → ¬ (℘₁₂ ∣ carlitzL (ZMod 3) 11 - C c)) := by
  obtain ⟨℘₈, h℘₈_mem⟩ := Finset.card_pos.mp (by
    rw [card_monicIrreduciblesFinset (ZMod 2) 8]
    exact monicIrreducibleCount_pos (ZMod 2) (by decide : 0 < 8))
  obtain ⟨h℘₈_mon, h℘₈_irr, h℘₈_deg⟩ := mem_monicIrreduciblesFinset.mp h℘₈_mem
  obtain ⟨℘₉, h℘₉_mem⟩ := Finset.card_pos.mp (by
    rw [card_monicIrreduciblesFinset (ZMod 3) 9]
    exact monicIrreducibleCount_pos (ZMod 3) (by decide : 0 < 9))
  obtain ⟨h℘₉_mon, h℘₉_irr, h℘₉_deg⟩ := mem_monicIrreduciblesFinset.mp h℘₉_mem
  obtain ⟨℘₁₂, h℘₁₂_mem⟩ := Finset.card_pos.mp (by
    rw [card_monicIrreduciblesFinset (ZMod 3) 12]
    exact monicIrreducibleCount_pos (ZMod 3) (by decide : 0 < 12))
  obtain ⟨h℘₁₂_mon, h℘₁₂_irr, h℘₁₂_deg⟩ := mem_monicIrreduciblesFinset.mp h℘₁₂_mem
  exact ⟨⟨℘₈, h℘₈_mon, h℘₈_irr, h℘₈_deg,
      no_specialWilson_zmod_two_eight ℘₈ h℘₈_mon h℘₈_irr h℘₈_deg 1 one_ne_zero⟩,
    ⟨℘₉, h℘₉_mon, h℘₉_irr, h℘₉_deg,
      no_specialWilson_zmod_three_nine_neg_one ℘₉ h℘₉_mon h℘₉_irr h℘₉_deg⟩,
    ⟨℘₁₂, h℘₁₂_mon, h℘₁₂_irr, h℘₁₂_deg,
      no_specialWilson_zmod_three_twelve ℘₁₂ h℘₁₂_mon h℘₁₂_irr h℘₁₂_deg⟩⟩

end Benchmarks

end Papers.arxiv_2211_01076

end
