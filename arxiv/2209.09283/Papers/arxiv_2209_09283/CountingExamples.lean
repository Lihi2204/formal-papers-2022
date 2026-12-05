module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09283.CountingFunctions
public import Papers.arxiv_2209_09283.GenusLemmas
public import Papers.arxiv_2209_09283.TableWitnesses
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete counting evaluations, genus obstructions, and separability costs at `[3, 5, 7]`

This module formalizes the concrete ramification specializations of Section 2.2 (lines 308, 323,
334, 355) and all concrete counting, genus-impossibility, pure-bubble, and separability-cost
results at `[3, 5, 7]` in Sections 3.1, 3.3, and 3.5 (`\label{ex.a2a5a7}`, `\label{gh357}`,
`\label{tab:g123}`, `\eqref{eq.g1g2357}`, `\label{exg12g13}`, `\eqref{eq.g12}`, line 695) of Amir,
He, Lee, Oliver, and Sultanow, *Machine learning class numbers of real quadratic fields*
(`arXiv:2209.09283v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».ramifiedPrimeCount_229`,
  `Papers.«arxiv-2209.09283».ramifiedPrimeCount_7`:
  `n_{229} = 1` with `h_{229} = 3` and `n_7 = 2` with `h_7 = 1` (Section 2.2, lines 308, 355).
* `Papers.«arxiv-2209.09283».countingFSet_one_zero_one_zero_3_5_7`,
  `Papers.«arxiv-2209.09283».countingF_one_zero_one_zero_3_5_7`,
  `Papers.«arxiv-2209.09283».countingF_one_mid_one_eq_zero_of_ne`:
  `f_1^{(0, 1, 0)}(3, 5, 7) = 1` for `X > 5` and `f_1^{(a, 1, c)}(3, 5, 7) = 0` for `(a, c) ≠
  (0, 0)` (`\label{ex.a2a5a7}`).
* `eq_five_of_odd_classNumberQuad_of_zetaCoeffQuad_five_eq_one`,
  `eq_twenty_one_of_odd_classNumberQuad_of_zetaCoeffQuad_three_seven_eq_one`,
  `table1ImpossibleH1`, `table1ImpossibleH3`,
  `countingF_one_eq_zero_of_mem_table1ImpossibleH1`,
  `countingF_three_eq_zero_of_mem_table1ImpossibleH3`:
  genus-theory obstructions accounting for all `20` impossible (`×`) cells of `\label{tab:g123}`.
* `Papers.«arxiv-2209.09283».realizedTriples_one_3_5_7`,
  `Papers.«arxiv-2209.09283».realizedTriples_two_3_5_7`,
  `Papers.«arxiv-2209.09283».realizedTriples_three_3_5_7`,
  `Papers.«arxiv-2209.09283».countingG_one_3_5_7`,
  `Papers.«arxiv-2209.09283».countingG_two_3_5_7`,
  `Papers.«arxiv-2209.09283».countingG_three_3_5_7`:
  exact realized-triple sets and `g_1(3, 5, 7) = 18`, `g_2(3, 5, 7) = 27`, `g_3(3, 5, 7) = 16`
  (`\eqref{eq.g1g2357}`).
* `Papers.«arxiv-2209.09283».countingGInter_one_two_3_5_7`,
  `Papers.«arxiv-2209.09283».countingGInter_one_three_3_5_7`,
  `Papers.«arxiv-2209.09283».pureBubbles_one_two_3_5_7`,
  `Papers.«arxiv-2209.09283».card_pureBubbles_two_one_3_5_7`,
  `Papers.«arxiv-2209.09283».pureBubbles_three_one_3_5_7`,
  `Papers.«arxiv-2209.09283».card_pureBubbles_one_three_3_5_7`,
  `Papers.«arxiv-2209.09283».separabilityCost_one_two_3_5_7`,
  `Papers.«arxiv-2209.09283».separabilityCost_one_three_3_5_7`,
  `Papers.«arxiv-2209.09283».separabilityCost_one_two_lt_one_three_3_5_7`:
  joint counts `g_{1,2}(3, 5, 7) = 18` and `g_{1,3}(3, 5, 7) = 16`, pure bubbles, and
  `C_{1,2}(3, 5, 7) = 2 < 8 = C_{1,3}(3, 5, 7)` (`\label{exg12g13}`, `\eqref{eq.g12}`, line 695).

## Source correspondence

* `MLCN.tex`, Section 2.2 (lines 308, 323, 334, 355), Section 3.1
  (`\label{ex.a2a5a7}`, `\label{gh357}`, `\label{tab:g123}`, `\eqref{eq.g1g2357}`,
  `\label{exg12g13}`, lines 412–473), Section 3.3 (`\eqref{eq.g12}`, line 549), and Section 3.5
  (line 695).

## Formalization notes

* In Section 3.1, Example 3.6 (`\label{exg12g13}`, line 471, `arXiv:2209.09283v1`), the `j = 3`
  branch is printed as `g_{1,3}(3, 5, 7) = 27` for `X > 7273`. Because `g_{1,3}(3, 5, 7) ≤
  g_3(3, 5, 7) ≤ 16` for every `X : ℝ` (`countingGInter_one_three_3_5_7_le`) and every triple
  realized by `h = 3` is also realized by `h = 1` once `X > 301`, the true value for `X > 7273` is
  `g_{1,3}(3, 5, 7) = 16` (`countingGInter_one_three_3_5_7`).
* In Section 3.1, Table 1 (`\label{tab:g123}`, lines 439, 449, `arXiv:2209.09283v1`), cell
  `(h_d, v) = (1, (0, 0, 2))` lists `19` (which has `(a_3, a_5, a_7) = (2, 2, 0)`, while the
  smallest witness at `(0, 0, 2)` is `d = 2`) and cell `(3, (2, 2, 2))` lists `316 = 4 × 79` (whose
  square-free radicand is `d = 79 < 7273`); neither affects the realized-triple sets or the
  threshold `X > 7273` in `\eqref{eq.g1g2357}`.
-/

public section

namespace Papers.arxiv_2209_09283

/-! ### Section 2.2 inline ramified-prime specializations (`d = 229`, `d = 7`, `d = 14`) -/

/-- The real quadratic field `ℚ(√229)` has `n_{229} = 1` ramified prime. -/
theorem ramifiedPrimeCount_229 : ramifiedPrimeCount 229 = 1 := by
  rw [ramifiedPrimeCount_def]
  exact card_primeFactors_quadDisc_229

/-- Combined witness `n_{229} = 1` and `h_{229} = 3` for `ℚ(√229)`. -/
theorem ramifiedPrimeCount_229_and_classNumberQuad_229 :
    ramifiedPrimeCount 229 = 1 ∧ classNumberQuad 229 = 3 :=
  ⟨ramifiedPrimeCount_229, classNumberQuad_229⟩

/-- The real quadratic field `ℚ(√7)` has `n_7 = 2` ramified primes. -/
theorem ramifiedPrimeCount_7 : ramifiedPrimeCount 7 = 2 := by
  rw [ramifiedPrimeCount_def]
  exact card_primeFactors_quadDisc_7

/-- Combined witness `n_7 = 2` and `h_7 = 1` for `ℚ(√7)`. -/
theorem ramifiedPrimeCount_7_and_classNumberQuad_7 :
    ramifiedPrimeCount 7 = 2 ∧ classNumberQuad 7 = 1 :=
  ⟨ramifiedPrimeCount_7, classNumberQuad_7⟩

/-- In `ℚ(√14)`, `h_{14} = 1` and `a_7(14) = 1` (`7 ≡ 3 (mod 4)`). -/
theorem classNumberQuad_14_and_zetaCoeffQuad_14_7 :
    classNumberQuad 14 = 1 ∧ zetaCoeffQuad 14 7 = 1 :=
  ⟨classNumberQuad_14, zetaCoeffQuad_14_7⟩

/-! ### Example 3.2: Class-number-one fields with `a_5 = 1` (`\label{ex.a2a5a7}`) -/

private lemma zetaTriple_five_3_5_7 : zetaTriple 5 3 5 7 = (0, 1, 0) :=
  (table1_h1_witnesses (5, (0, 1, 0)) (by rw [table1H1Entries_def]; decide)).2.2

private lemma zetaTriple_twenty_one_3_5_7 : zetaTriple 21 3 5 7 = (1, 2, 1) :=
  (table1_h1_witnesses (21, (1, 2, 1)) (by rw [table1H1Entries_def]; decide)).2.2

/-- For every `X > 5`, `d = 5` is the unique square-free radicand `1 < d < X` with `h_d = 1` and
`(a_3, a_5, a_7) = (0, 1, 0)`. -/
theorem countingFSet_one_zero_one_zero_3_5_7 {X : ℝ} (hX : 5 < X) :
    countingFSet X 1 (0, 1, 0) 3 5 7 = {5} := by
  ext d
  rw [mem_countingFSet, Finset.mem_singleton]
  refine ⟨fun ⟨hd1, hsf, _, hh1, ht⟩ ↦ ?_, ?_⟩
  · have ha5 : zetaCoeffQuad (d : ℤ) 5 = 1 := (zetaTriple_eq_iff.mp ht).2.1
    have hd5 : (d : ℤ) = 5 :=
      eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one hsf (by exact_mod_cast hd1)
        (by norm_num : (5 : ℕ).Prime) (by decide) hh1 ha5
    exact_mod_cast hd5
  · rintro rfl
    exact ⟨by decide, squarefree_5, by exact_mod_cast hX, classNumberQuad_5, zetaTriple_five_3_5_7⟩

/-- For every `X > 5`, `f_1^{(0, 1, 0)}(3, 5, 7) = 1`. -/
theorem countingF_one_zero_one_zero_3_5_7 {X : ℝ} (hX : 5 < X) :
    countingF X 1 (0, 1, 0) 3 5 7 = 1 := by
  rw [countingF_def, countingFSet_one_zero_one_zero_3_5_7 hX, Finset.card_singleton]

/-- When `X ≤ 5`, `f_1^{(0, 1, 0)}(3, 5, 7) = 0`. -/
theorem countingF_one_zero_one_zero_3_5_7_of_le {X : ℝ} (hX : X ≤ 5) :
    countingF X 1 (0, 1, 0) 3 5 7 = 0 := by
  rw [countingF_eq_zero_iff]
  intro d hd1 hsf hdX hh1 ht
  have ha5 : zetaCoeffQuad (d : ℤ) 5 = 1 := (zetaTriple_eq_iff.mp ht).2.1
  have hd5 : (d : ℤ) = 5 :=
    eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one hsf (by exact_mod_cast hd1)
      (by norm_num : (5 : ℕ).Prime) (by decide) hh1 ha5
  have hd5R : (d : ℝ) = 5 := by exact_mod_cast hd5
  linarith

/-- For every `X : ℝ` and every `(a, c) ≠ (0, 0)`, `f_1^{(a, 1, c)}(3, 5, 7) = 0`. -/
theorem countingF_one_mid_one_eq_zero_of_ne (X : ℝ) {a c : ℤ} (hne : (a, c) ≠ (0, 0)) :
    countingF X 1 (a, 1, c) 3 5 7 = 0 := by
  rw [countingF_eq_zero_iff]
  intro d hd1 hsf _ hh1 ht
  have ha5 : zetaCoeffQuad (d : ℤ) 5 = 1 := (zetaTriple_eq_iff.mp ht).2.1
  have hd5 : (d : ℤ) = 5 :=
    eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one hsf (by exact_mod_cast hd1)
      (by norm_num : (5 : ℕ).Prime) (by decide) hh1 ha5
  rw [hd5, zetaTriple_five_3_5_7] at ht
  injection ht with ha h2
  injection h2 with _ hc
  exact hne (Prod.ext ha.symm hc.symm)

/-! ### Genus obstructions and the `20` impossible (`×`) cells of Table 1 (`\label{tab:g123}`) -/

private lemma odd_prime_dvd_natAbs_of_zetaCoeffQuad_eq_one {d : ℤ} (hd : 1 < d) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : zetaCoeffQuad d p = 1) : p ∣ d.natAbs := by
  have hmem : p ∈ (quadDisc d).natAbs.primeFactors :=
    (mem_primeFactors_quadDisc_iff_zetaCoeffQuad_eq_one (by omega)).mpr ⟨hp, ha⟩
  rw [primeFactors_quadDisc_of_pos (by omega)] at hmem
  have hp_mem : p ∈ d.natAbs.primeFactors := by
    split_ifs at hmem
    · exact hmem
    · rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact absurd rfl hp2
      · exact hmem'
  exact Nat.dvd_of_mem_primeFactors hp_mem

/-- For square-free `d > 1` and a prime `p ≡ 1 (mod 4)`, if `h_d` is odd and `a_p(d) = 1`, then
`d = p`. -/
theorem eq_prime_of_odd_classNumberQuad_of_zetaCoeffQuad_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hodd : Odd (classNumberQuad d))
    (ha : zetaCoeffQuad d p = 1) : d = p := by
  have hp2 := hp.two_le
  have hdvd : p ∣ d.natAbs :=
    odd_prime_dvd_natAbs_of_zetaCoeffQuad_eq_one hd hp (by omega) ha
  rcases (odd_classNumberQuad_iff_radicand hsf hd).mp hodd with
      rfl | ⟨q, hq, _, rfl⟩ | ⟨q, hq, hq3, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, _, hq₁3, hq₂3, rfl⟩
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · rw [Int.natAbs_natCast] at hdvd
    exact congrArg Nat.cast ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm
  · have hdvd' : p ∣ 2 * q := by simpa only [show (2 * (q : ℤ)).natAbs = 2 * q by omega] using hdvd
    rcases hp.dvd_mul.mp hdvd' with hp2' | hpq
    · have := Nat.le_of_dvd (by decide) hp2'; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq; omega
  · have hdvd' : p ∣ q₁ * q₂ := by
      simpa only [show ((q₁ : ℤ) * q₂).natAbs = q₁ * q₂ by omega] using hdvd
    rcases hp.dvd_mul.mp hdvd' with hpq₁ | hpq₂
    · have := (Nat.prime_dvd_prime_iff_eq hp hq₁).mp hpq₁; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq₂).mp hpq₂; omega

/-- For square-free `d > 1`, if `h_d` is odd and `a_5(d) = 1`, then `d = 5`. -/
theorem eq_five_of_odd_classNumberQuad_of_zetaCoeffQuad_five_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hodd : Odd (classNumberQuad d)) (ha5 : zetaCoeffQuad d 5 = 1) : d = 5 :=
  eq_prime_of_odd_classNumberQuad_of_zetaCoeffQuad_eq_one hsf hd (by norm_num) (by decide) hodd ha5

/-- For square-free `d > 1`, if `h_d` is odd and `a_5(d) = 1`, then `h_d = 1` and
`(a_3, a_5, a_7) = (0, 1, 0)`. -/
theorem classNumberQuad_and_zetaTriple_of_odd_of_zetaCoeffQuad_five_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hodd : Odd (classNumberQuad d))
    (ha5 : zetaCoeffQuad d 5 = 1) :
    classNumberQuad d = 1 ∧ zetaTriple d 3 5 7 = (0, 1, 0) := by
  rw [eq_five_of_odd_classNumberQuad_of_zetaCoeffQuad_five_eq_one hsf hd hodd ha5]
  exact ⟨classNumberQuad_5, zetaTriple_five_3_5_7⟩

/-- For square-free `d > 1`, if `h_d` is odd, `a_3(d) = 1`, and `a_7(d) = 1`, then `d = 21`. -/
theorem eq_twenty_one_of_odd_classNumberQuad_of_zetaCoeffQuad_three_seven_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hodd : Odd (classNumberQuad d))
    (ha3 : zetaCoeffQuad d 3 = 1) (ha7 : zetaCoeffQuad d 7 = 1) : d = 21 := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hdvd3 : 3 ∣ d.natAbs := odd_prime_dvd_natAbs_of_zetaCoeffQuad_eq_one hd hp3 (by decide) ha3
  have hdvd7 : 7 ∣ d.natAbs := odd_prime_dvd_natAbs_of_zetaCoeffQuad_eq_one hd hp7 (by decide) ha7
  rcases (odd_classNumberQuad_iff_radicand hsf hd).mp hodd with
      rfl | ⟨q, hq, _, rfl⟩ | ⟨q, hq, _, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
  · have := Nat.le_of_dvd (by decide) hdvd3; omega
  · rw [Int.natAbs_natCast] at hdvd3 hdvd7
    have h3q := (Nat.prime_dvd_prime_iff_eq hp3 hq).mp hdvd3
    have h7q := (Nat.prime_dvd_prime_iff_eq hp7 hq).mp hdvd7
    omega
  · have hdvd3' : 3 ∣ 2 * q := by
      simpa only [show (2 * (q : ℤ)).natAbs = 2 * q by omega] using hdvd3
    have hdvd7' : 7 ∣ 2 * q := by
      simpa only [show (2 * (q : ℤ)).natAbs = 2 * q by omega] using hdvd7
    rcases hp3.dvd_mul.mp hdvd3' with h32 | h3q
    · have := Nat.le_of_dvd (by decide) h32; omega
    · rcases hp7.dvd_mul.mp hdvd7' with h72 | h7q
      · have := Nat.le_of_dvd (by decide) h72; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3 hq).mp h3q
        have := (Nat.prime_dvd_prime_iff_eq hp7 hq).mp h7q
        omega
  · have hdvd3' : 3 ∣ q₁ * q₂ := by
      simpa only [show ((q₁ : ℤ) * q₂).natAbs = q₁ * q₂ by omega] using hdvd3
    have hdvd7' : 7 ∣ q₁ * q₂ := by
      simpa only [show ((q₁ : ℤ) * q₂).natAbs = q₁ * q₂ by omega] using hdvd7
    rcases hp3.dvd_mul.mp hdvd3' with h31 | h32 <;> rcases hp7.dvd_mul.mp hdvd7' with h71 | h72
    · have := (Nat.prime_dvd_prime_iff_eq hp3 hq₁).mp h31
      have := (Nat.prime_dvd_prime_iff_eq hp7 hq₁).mp h71
      omega
    · have hq₁3 := (Nat.prime_dvd_prime_iff_eq hp3 hq₁).mp h31
      have hq₂7 := (Nat.prime_dvd_prime_iff_eq hp7 hq₂).mp h72
      subst hq₁3; subst hq₂7; norm_num
    · have hq₂3 := (Nat.prime_dvd_prime_iff_eq hp3 hq₂).mp h32
      have hq₁7 := (Nat.prime_dvd_prime_iff_eq hp7 hq₁).mp h71
      subst hq₂3; subst hq₁7; norm_num
    · have := (Nat.prime_dvd_prime_iff_eq hp3 hq₂).mp h32
      have := (Nat.prime_dvd_prime_iff_eq hp7 hq₂).mp h72
      omega

/-- For square-free `d > 1`, if `h_d` is odd, `a_3(d) = 1`, and `a_7(d) = 1`, then `h_d = 1` and
`(a_3, a_5, a_7) = (1, 2, 1)`. -/
theorem classNumberQuad_and_zetaTriple_of_odd_of_zetaCoeffQuad_three_seven_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hodd : Odd (classNumberQuad d))
    (ha3 : zetaCoeffQuad d 3 = 1) (ha7 : zetaCoeffQuad d 7 = 1) :
    classNumberQuad d = 1 ∧ zetaTriple d 3 5 7 = (1, 2, 1) := by
  rw [eq_twenty_one_of_odd_classNumberQuad_of_zetaCoeffQuad_three_seven_eq_one hsf hd hodd ha3 ha7]
  exact ⟨classNumberQuad_21, zetaTriple_twenty_one_3_5_7⟩

/-- For every `X > 21`, `d = 21` is the unique square-free radicand `1 < d < X` with `h_d = 1` and
`(a_3, a_5, a_7) = (1, 2, 1)`. -/
theorem countingFSet_one_one_two_one_3_5_7 {X : ℝ} (hX : 21 < X) :
    countingFSet X 1 (1, 2, 1) 3 5 7 = {21} := by
  ext d
  rw [mem_countingFSet, Finset.mem_singleton]
  refine ⟨fun ⟨hd1, hsf, _, hh1, ht⟩ ↦ ?_, ?_⟩
  · obtain ⟨ha3, _, ha7⟩ := zetaTriple_eq_iff.mp ht
    have hd21 : (d : ℤ) = 21 :=
      eq_twenty_one_of_odd_classNumberQuad_of_zetaCoeffQuad_three_seven_eq_one hsf
        (by exact_mod_cast hd1) (hh1 ▸ odd_one) ha3 ha7
    exact_mod_cast hd21
  · rintro rfl
    exact ⟨by decide, squarefree_21, by exact_mod_cast hX, classNumberQuad_21,
      zetaTriple_twenty_one_3_5_7⟩

/-- For every `X > 21`, `f_1^{(1, 2, 1)}(3, 5, 7) = 1`. -/
theorem countingF_one_one_two_one_3_5_7 {X : ℝ} (hX : 21 < X) :
    countingF X 1 (1, 2, 1) 3 5 7 = 1 := by
  rw [countingF_def, countingFSet_one_one_two_one_3_5_7 hX, Finset.card_singleton]

/-- The nine triples in `{0, 1, 2}³` that are never realized as `(a_3, a_5, a_7)` by a real
quadratic field of class number `1`. -/
def table1ImpossibleH1 : Finset (ℤ × ℤ × ℤ) :=
  {(0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 1, 0), (2, 1, 1),
   (2, 1, 2)}

/-- Unfolding equation for `table1ImpossibleH1`. -/
theorem table1ImpossibleH1_def :
    table1ImpossibleH1 =
      {(0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 1, 0), (2, 1, 1),
       (2, 1, 2)} := by rw [table1ImpossibleH1]

/-- `table1ImpossibleH1` has cardinality `9`. -/
@[simp] theorem card_table1ImpossibleH1 : table1ImpossibleH1.card = 9 := by decide

/-- The eleven triples in `{0, 1, 2}³` that are never realized as `(a_3, a_5, a_7)` by a real
quadratic field of odd class number greater than `1` (in particular class number `3`). -/
def table1ImpossibleH3 : Finset (ℤ × ℤ × ℤ) :=
  {(0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 1),
   (2, 1, 0), (2, 1, 1), (2, 1, 2)}

/-- Unfolding equation for `table1ImpossibleH3`. -/
theorem table1ImpossibleH3_def :
    table1ImpossibleH3 =
      {(0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 1),
       (2, 1, 0), (2, 1, 1), (2, 1, 2)} := by rw [table1ImpossibleH3]

/-- `table1ImpossibleH3` has cardinality `11`. -/
@[simp] theorem card_table1ImpossibleH3 : table1ImpossibleH3.card = 11 := by decide

/-- For every `X : ℝ` and every `v ∈ table1ImpossibleH1`, `f_1^v(3, 5, 7) = 0`. -/
theorem countingF_one_eq_zero_of_mem_table1ImpossibleH1 (X : ℝ) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ table1ImpossibleH1) : countingF X 1 v 3 5 7 = 0 := by
  simp only [table1ImpossibleH1_def, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · rw [countingF_eq_zero_iff]
    intro d hd1 hsf _ hh1 ht
    obtain ⟨ha3, _, ha7⟩ := zetaTriple_eq_iff.mp ht
    have h21 := (classNumberQuad_and_zetaTriple_of_odd_of_zetaCoeffQuad_three_seven_eq_one hsf
      (by exact_mod_cast hd1) (hh1 ▸ odd_one) ha3 ha7).2
    rw [h21] at ht
    exact absurd ht (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)
  · exact countingF_one_mid_one_eq_zero_of_ne X (by decide)

/-- For every odd `h ≠ 1`, every `X : ℝ`, and every `v ∈ table1ImpossibleH3`, `f_h^v(3, 5, 7) = 0`.
-/
theorem countingF_odd_ne_one_eq_zero_of_mem_table1ImpossibleH3 (X : ℝ) {h : ℕ} (hodd : Odd h)
    (hne1 : h ≠ 1) {v : ℤ × ℤ × ℤ} (hv : v ∈ table1ImpossibleH3) :
    countingF X h v 3 5 7 = 0 := by
  have hv_cases : ∀ w ∈ table1ImpossibleH3, w.2.1 = 1 ∨ (w.1 = 1 ∧ w.2.2 = 1) := by decide
  rw [countingF_eq_zero_iff]
  intro d hd1 hsf _ hh ht
  have hodd_d : Odd (classNumberQuad d) := hh ▸ hodd
  obtain ⟨ha3, ha5, ha7⟩ := zetaTriple_eq_iff.mp ht
  rcases hv_cases v hv with hv5 | ⟨hv3, hv7⟩
  · have hd5 : (d : ℤ) = 5 :=
      eq_five_of_odd_classNumberQuad_of_zetaCoeffQuad_five_eq_one hsf (by exact_mod_cast hd1)
        hodd_d (ha5.trans hv5)
    rw [hd5, classNumberQuad_5] at hh
    exact hne1 hh.symm
  · have hd21 : (d : ℤ) = 21 :=
      eq_twenty_one_of_odd_classNumberQuad_of_zetaCoeffQuad_three_seven_eq_one hsf
        (by exact_mod_cast hd1) hodd_d (ha3.trans hv3) (ha7.trans hv7)
    rw [hd21, classNumberQuad_21] at hh
    exact hne1 hh.symm

/-- For every `X : ℝ` and every `v ∈ table1ImpossibleH3`, `f_3^v(3, 5, 7) = 0`. -/
theorem countingF_three_eq_zero_of_mem_table1ImpossibleH3 (X : ℝ) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ table1ImpossibleH3) : countingF X 3 v 3 5 7 = 0 :=
  countingF_odd_ne_one_eq_zero_of_mem_table1ImpossibleH3 X (by decide) (by decide) hv

/-! ### Exact realized-triple sets and Example 3.4 (`\eqref{eq.g1g2357}`) -/

private lemma witnesses_subset_realizedTriples {X : ℝ} {h B : ℕ} {L : List (ℕ × ℤ × ℤ × ℤ)}
    (hX : (B : ℝ) < X) (hB : ∀ e ∈ L, 1 < e.1 ∧ e.1 ≤ B)
    (hwit : ∀ e ∈ L, Squarefree (e.1 : ℤ) ∧ classNumberQuad e.1 = h ∧
      (zetaCoeffQuad e.1 3, zetaCoeffQuad e.1 5, zetaCoeffQuad e.1 7) = e.2) :
    (L.map Prod.snd).toFinset ⊆ realizedTriples X h 3 5 7 := by
  intro v hv
  rw [List.mem_toFinset, List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ := hv
  obtain ⟨he1, heB⟩ := hB e he
  obtain ⟨hsf, hh, ht⟩ := hwit e he
  rw [mem_realizedTriples_iff, countingF_pos_iff]
  have heX : (e.1 : ℝ) < X := lt_of_le_of_lt (by exact_mod_cast heB) hX
  exact ⟨e.1, he1, hsf, heX, hh, ht⟩

/-- For every `X : ℝ`, `realizedTriples X 1 3 5 7` is contained in `{0, 1, 2}³ \
table1ImpossibleH1`. -/
theorem realizedTriples_one_3_5_7_subset (X : ℝ) :
    realizedTriples X 1 3 5 7 ⊆
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH1 := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨realizedTriples_prime_subset X 1 (by norm_num) (by norm_num)
    (by norm_num) hv, fun himp ↦ ?_⟩
  exact (mem_realizedTriples_iff.mp hv).ne' (countingF_one_eq_zero_of_mem_table1ImpossibleH1 X himp)

/-- For every `X > 301`, the triples `(a_3, a_5, a_7)` realized by class-number-`1` real quadratic
fields `d < X` are precisely `{0, 1, 2}³ \ table1ImpossibleH1`. -/
theorem realizedTriples_one_3_5_7 {X : ℝ} (hX : 301 < X) :
    realizedTriples X 1 3 5 7 =
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH1 := by
  refine Finset.Subset.antisymm (realizedTriples_one_3_5_7_subset X) ?_
  have hmap : (table1H1Entries.map Prod.snd).toFinset =
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH1 := by rw [table1H1Entries_def]; decide
  rw [← hmap]
  exact witnesses_subset_realizedTriples (B := 301) (by exact_mod_cast hX)
    (by rw [table1H1Entries_def]; decide) table1_h1_witnesses

/-- Unconditional upper bound `g_1(3, 5, 7) ≤ 18` for all `X : ℝ`. -/
theorem countingG_one_3_5_7_le (X : ℝ) : countingG X 1 3 5 7 ≤ 18 := by
  rw [countingG_def]
  exact (Finset.card_le_card (realizedTriples_one_3_5_7_subset X)).trans_eq (by decide)

/-- For every `X > 301`, `g_1(3, 5, 7) = 18`. -/
theorem countingG_one_3_5_7 {X : ℝ} (hX : 301 < X) : countingG X 1 3 5 7 = 18 := by
  rw [countingG_def, realizedTriples_one_3_5_7 hX]
  decide

/-- For every `X > 609`, real quadratic fields `d < X` of class number `2` realize all `27`
combinations of ramification/splitting/inertness `(a_3, a_5, a_7) ∈ {0, 1, 2}³`. -/
theorem realizedTriples_two_3_5_7 {X : ℝ} (hX : 609 < X) :
    realizedTriples X 2 3 5 7 =
      ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) := by
  refine Finset.Subset.antisymm
    (realizedTriples_prime_subset X 2 (by norm_num) (by norm_num) (by norm_num)) ?_
  have hmap : (table1H2Entries.map Prod.snd).toFinset =
      ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) := by
    rw [table1H2Entries_def]; decide
  rw [← hmap]
  exact witnesses_subset_realizedTriples (B := 609) (by exact_mod_cast hX)
    (by rw [table1H2Entries_def]; decide) table1_h2_witnesses

/-- For every `X > 609`, `g_2(3, 5, 7) = 27`. -/
theorem countingG_two_3_5_7 {X : ℝ} (hX : 609 < X) : countingG X 2 3 5 7 = 27 := by
  rw [countingG_def, realizedTriples_two_3_5_7 hX]
  decide

/-- For every `X : ℝ`, `realizedTriples X 3 3 5 7` is contained in `{0, 1, 2}³ \
table1ImpossibleH3`. -/
theorem realizedTriples_three_3_5_7_subset (X : ℝ) :
    realizedTriples X 3 3 5 7 ⊆
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH3 := by
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨realizedTriples_prime_subset X 3 (by norm_num) (by norm_num)
    (by norm_num) hv, fun himp ↦ ?_⟩
  exact (mem_realizedTriples_iff.mp hv).ne'
    (countingF_three_eq_zero_of_mem_table1ImpossibleH3 X himp)

/-- For every `X > 7273`, the triples `(a_3, a_5, a_7)` realized by class-number-`3` real quadratic
fields `d < X` are precisely `{0, 1, 2}³ \ table1ImpossibleH3`. -/
theorem realizedTriples_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    realizedTriples X 3 3 5 7 =
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH3 := by
  refine Finset.Subset.antisymm (realizedTriples_three_3_5_7_subset X) ?_
  have hmap : (table1H3Entries.map Prod.snd).toFinset =
      (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)) \
        table1ImpossibleH3 := by rw [table1H3Entries_def]; decide
  rw [← hmap]
  exact witnesses_subset_realizedTriples (B := 7273) (by exact_mod_cast hX)
    (by rw [table1H3Entries_def]; decide) table1_h3_witnesses

/-- Unconditional upper bound `g_3(3, 5, 7) ≤ 16` for all `X : ℝ`. -/
theorem countingG_three_3_5_7_le (X : ℝ) : countingG X 3 3 5 7 ≤ 16 := by
  rw [countingG_def]
  exact (Finset.card_le_card (realizedTriples_three_3_5_7_subset X)).trans_eq (by decide)

/-- For every `X > 7273`, `g_3(3, 5, 7) = 16`. -/
theorem countingG_three_3_5_7 {X : ℝ} (hX : 7273 < X) : countingG X 3 3 5 7 = 16 := by
  rw [countingG_def, realizedTriples_three_3_5_7 hX]
  decide

/-! ### Example 3.6, pure bubbles, and separability cost at `[3, 5, 7]` (`\label{exg12g13}`) -/

/-- For every `X > 609`, the common realized triples for class numbers `1` and `2` at `[3, 5, 7]`
coincide with `realizedTriples X 1 3 5 7`. -/
theorem commonRealizedTriples_one_two_3_5_7 {X : ℝ} (hX : 609 < X) :
    commonRealizedTriples X 1 2 3 5 7 = realizedTriples X 1 3 5 7 := by
  rw [commonRealizedTriples_def, Finset.inter_eq_left, realizedTriples_two_3_5_7 hX]
  exact realizedTriples_prime_subset X 1 (by norm_num) (by norm_num) (by norm_num)

/-- For every `X > 609`, `g_{1,2}(3, 5, 7) = 18`. -/
theorem countingGInter_one_two_3_5_7 {X : ℝ} (hX : 609 < X) :
    countingGInter X 1 2 3 5 7 = 18 := by
  rw [countingGInter_def, commonRealizedTriples_one_two_3_5_7 hX, ← countingG_def]
  exact countingG_one_3_5_7 (by linarith)

/-- For every `X > 609`, there are no pure class-`1` bubbles relative to class `2` at `[3, 5, 7]`.
-/
theorem pureBubbles_one_two_3_5_7 {X : ℝ} (hX : 609 < X) :
    pureBubbles X 1 2 3 5 7 = ∅ := by
  rw [pureBubbles_eq_empty_iff, countingG_one_3_5_7 (by linarith), countingGInter_one_two_3_5_7 hX]

/-- For every `X > 609`, the pure class-`2` (green) bubbles relative to class `1` at `[3, 5, 7]`
are precisely the `9` triples in `table1ImpossibleH1`. -/
theorem pureBubbles_two_one_3_5_7 {X : ℝ} (hX : 609 < X) :
    pureBubbles X 2 1 3 5 7 = table1ImpossibleH1 := by
  rw [pureBubbles_def, realizedTriples_two_3_5_7 hX, realizedTriples_one_3_5_7 (by linarith)]
  decide

/-- For every `X > 609`, there are `9` pure class-`2` bubbles relative to class `1` at `[3, 5, 7]`.
-/
theorem card_pureBubbles_two_one_3_5_7 {X : ℝ} (hX : 609 < X) :
    (pureBubbles X 2 1 3 5 7).card = 9 := by
  rw [pureBubbles_two_one_3_5_7 hX, card_table1ImpossibleH1]

/-- For every `X > 609`, the separability cost between class numbers `1` and `2` at `[3, 5, 7]` is
`C_{1,2}(3, 5, 7) = 2`. -/
theorem separabilityCost_one_two_3_5_7 {X : ℝ} (hX : 609 < X) :
    separabilityCost X 1 2 3 5 7 = 2 := by
  rw [separabilityCost_def, countingG_one_3_5_7 (by linarith), countingG_two_3_5_7 hX,
    countingGInter_one_two_3_5_7 hX]
  norm_num

/-- Unconditional upper bound `g_{1,3}(3, 5, 7) ≤ 16` for all `X : ℝ`. -/
theorem countingGInter_one_three_3_5_7_le (X : ℝ) :
    countingGInter X 1 3 3 5 7 ≤ 16 :=
  (countingGInter_le_min X 1 3 3 5 7).trans
    ((min_le_right _ _).trans (countingG_three_3_5_7_le X))

/-- For every `X : ℝ`, `g_{1,3}(3, 5, 7) ≠ 27`. -/
theorem countingGInter_one_three_3_5_7_ne_twenty_seven (X : ℝ) :
    countingGInter X 1 3 3 5 7 ≠ 27 := by
  have hle := countingGInter_one_three_3_5_7_le X
  omega

/-- For every `X > 7273`, the common realized triples for class numbers `1` and `3` at `[3, 5, 7]`
coincide with `realizedTriples X 3 3 5 7`. -/
theorem commonRealizedTriples_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    commonRealizedTriples X 1 3 3 5 7 = realizedTriples X 3 3 5 7 := by
  rw [commonRealizedTriples_def, realizedTriples_one_3_5_7 (by linarith),
    realizedTriples_three_3_5_7 hX]
  decide

/-- For every `X > 7273`, `g_{1,3}(3, 5, 7) = 16`. -/
theorem countingGInter_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    countingGInter X 1 3 3 5 7 = 16 := by
  rw [countingGInter_def, commonRealizedTriples_one_three_3_5_7 hX, ← countingG_def]
  exact countingG_three_3_5_7 hX

/-- For every `X > 7273`, there are no pure class-`3` bubbles relative to class `1` at `[3, 5, 7]`.
-/
theorem pureBubbles_three_one_3_5_7 {X : ℝ} (hX : 7273 < X) :
    pureBubbles X 3 1 3 5 7 = ∅ := by
  rw [pureBubbles_eq_empty_iff, countingG_three_3_5_7 hX, countingGInter_comm,
    countingGInter_one_three_3_5_7 hX]

/-- For every `X > 7273`, the pure class-`1` bubbles relative to class `3` at `[3, 5, 7]` are
precisely `{(0, 1, 0), (1, 2, 1)}` (coming from `d = 5` and `d = 21`). -/
theorem pureBubbles_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    pureBubbles X 1 3 3 5 7 = {(0, 1, 0), (1, 2, 1)} := by
  rw [pureBubbles_def, realizedTriples_one_3_5_7 (by linarith), realizedTriples_three_3_5_7 hX]
  decide

/-- For every `X > 7273`, there are `2` pure class-`1` bubbles relative to class `3` at `[3, 5, 7]`.
-/
theorem card_pureBubbles_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    (pureBubbles X 1 3 3 5 7).card = 2 := by
  rw [pureBubbles_one_three_3_5_7 hX]
  decide

/-- For every `X > 7273`, the separability cost between class numbers `1` and `3` at `[3, 5, 7]` is
`C_{1,3}(3, 5, 7) = 8`. -/
theorem separabilityCost_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    separabilityCost X 1 3 3 5 7 = 8 := by
  rw [separabilityCost_def, countingG_one_3_5_7 (by linarith), countingG_three_3_5_7 hX,
    countingGInter_one_three_3_5_7 hX]
  norm_num

/-- For every `X > 7273`, separating class numbers `1` and `2` at `[3, 5, 7]` has strictly lower
separability cost than separating class numbers `1` and `3`:
`C_{1,2}(3, 5, 7) = 2 < 8 = C_{1,3}(3, 5, 7)`. -/
theorem separabilityCost_one_two_lt_one_three_3_5_7 {X : ℝ} (hX : 7273 < X) :
    separabilityCost X 1 2 3 5 7 < separabilityCost X 1 3 3 5 7 := by
  rw [separabilityCost_one_two_3_5_7 (by linarith), separabilityCost_one_three_3_5_7 hX]
  norm_num

end Papers.arxiv_2209_09283
