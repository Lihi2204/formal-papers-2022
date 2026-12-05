module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2203_11567.GaussianPeriods
import Papers.arxiv_2203_11567.WeightEnumerator
import Papers.arxiv_2203_11567.WeightEnumeratorLemSix
import Papers.arxiv_2203_11567.WeightHierarchyN1Two

/-!
# Example `C(3^{10}, 2)` (`q = 3, m = 10, b = 2`) and Primitive-Element Dependence

Formalization of Section 4.2 Example 25 (`main.tex:1011–1013`) for the irreducible cyclic code
`C(3^{10}, 2)` with `q = 3`, `m = 10`, `b = 2`, `N = 2`, and `N₁ = 2` from `arXiv:2203.11567v1`,
proved unconditionally under standard Lean axioms.

While `dd_2(C(3^{10}, 2)) = 26136` independently of the primitive element `α`, the count
`#U(2, 0, 2)` and hence the minimum symbol-pair distance `d_2(C(3^{10}, 2))` depend on `α`:
in `𝔽_{3^{10}} ≅ 𝔽_3[X] / (X^{10} + X^3 + X + 2)`, `α₀ = x^7` yields `#U(2, 0, 2) = 8` and
`d_2 = dd_2 = 26136`, whereas `α' = x` yields `#U(2, 0, 2) = 6` and `d_2 = 26190 ≠ 26136`.

## Main declarations

* `Papers.arxiv_2203_11567.example_3pow10_bridge`:
  universal bridge for any fields `Fq ⊆ FQ` of cards `3` and `3^{10}` and any primitive
  `α : FQˣ`, giving `n1Param = 2`, `qOrderMod = 10`, `dd_2 = 26136`, and `d_2 = 26136`
  (resp. `26190`) when `#U(2, 0, 2) = 8` (resp. `6`).
* `Papers.arxiv_2203_11567.example_3pow10_exists`:
  realizes `#U(2, 0, 2) = 8` and `d_2 = dd_2 = 26136` in `GaloisField 3 10`.
* `Papers.arxiv_2203_11567.example_3pow10_primitive_dependence_erratum`:
  realizes `#U(2, 0, 2) = 6` and `d_2 = 26190 ≠ 26136` in `GaloisField 3 10`, witnessing that
  Example 25 (`L1011–1013`) requires a suitable choice of primitive element.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 4.2):
  * Example 25 (`L1011–1013`): `example_3pow10_bridge`, `example_3pow10_exists`,
    `example_3pow10_primitive_dependence_erratum`.

## Formalization Notes

* Example 25 (`L1011–1013`) claims `#U(2, 0, 2) = 8` and `d_2(C(3^{10}, 2)) = 26136` without
  specifying the primitive element `α`; for the root `x` of `X^{10} + X^3 + X + 2`,
  `#U(2, 0, 2) = 6` and `d_2 = 26190 ≠ 26136` (`example_3pow10_primitive_dependence_erratum`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Universal Bridge for `C(3^{10}, 2)` (Example 25, `L1011–1013`) -/

section Bridge

private lemma charP_three_of_card_three_pow {FQ : Type*} [Field FQ] [Fintype FQ]
    (hQ : Fintype.card FQ = 3 ^ 10) : CharP FQ 3 := by
  obtain ⟨p, hp_char⟩ := CharP.exists FQ
  have _ : CharP FQ p := hp_char
  have hp_prime : Nat.Prime p := CharP.char_is_prime FQ p
  obtain ⟨e, -, hcard_pe⟩ := FiniteField.card FQ p
  have hp3 : p = 3 := by
    have hdvd : p ∣ 3 ^ 10 := by
      rw [← hQ, hcard_pe]
      exact dvd_pow_self p e.ne_zero
    exact ((Nat.dvd_prime Nat.prime_three).mp
      (hp_prime.dvd_of_dvd_pow hdvd)).resolve_left hp_prime.ne_one
  exact hp3 ▸ hp_char

private lemma bSymbolMinDist_irrCyclicCode_eq_of_weights {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : 2 ∣ Fintype.card FQ - 1)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 2) = Module.finrank Fq FQ)
    {d : ℕ} (hw1 : TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α (1 : FQ)) = d)
    (hlow : ∀ β : FQ, β ≠ 0 → d ≤ TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α β)) :
    TauCeti.bSymbolMinDist 2
      (irrCyclicCode Fq FQ 2 α : Set (Fin ((Fintype.card FQ - 1) / 2) → Fq)) = d := by
  set C := irrCyclicCode Fq FQ 2 α
  have hc1_mem : irrCyclicWord Fq FQ 2 α (1 : FQ) ∈ (C : Set _) :=
    mem_irrCyclicCode_iff.mpr ⟨1, rfl⟩
  have h0_mem : (0 : Fin ((Fintype.card FQ - 1) / 2) → Fq) ∈ (C : Set _) := C.zero_mem
  have hinj := irrCyclicWord_injective_of_qOrderMod_eq_finrank (Fq := Fq) hα hN hk0
  have hc1_ne : irrCyclicWord Fq FQ 2 α (1 : FQ) ≠ 0 := by
    intro h0
    apply one_ne_zero (α := FQ)
    apply hinj
    simpa only [map_zero] using h0
  have hnt : (C : Set _).Nontrivial := ⟨_, hc1_mem, _, h0_mem, hc1_ne⟩
  refine le_antisymm ?_ ((TauCeti.le_bSymbolMinDist_iff hnt).mpr ?_)
  · calc TauCeti.bSymbolMinDist 2 (C : Set _)
        ≤ TauCeti.bSymbolDist 2 (irrCyclicWord Fq FQ 2 α 1) 0 :=
          TauCeti.bSymbolMinDist_le hc1_mem h0_mem hc1_ne
      _ = TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α 1) := TauCeti.bSymbolDist_zero_right 2 _
      _ = d := hw1
  · intro x hx y hy hxy
    have hsub_mem : x - y ∈ C := C.sub_mem hx hy
    obtain ⟨β, hβ_eq⟩ := mem_irrCyclicCode_iff.mp hsub_mem
    have hβ_ne : β ≠ 0 := by
      rintro rfl
      rw [map_zero] at hβ_eq
      exact hxy (sub_eq_zero.mp hβ_eq.symm)
    rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub, ← hβ_eq]
    exact hlow β hβ_ne

private lemma bSymbolWeight_3pow10_classes {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 3) (hQ : Fintype.card FQ = 3 ^ 10)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hN : 2 ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ 2 = 2)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 2) = 10)
    {u0 w0 w1 : ℕ} (hu0 : (uSet Fq FQ 2 α 2 0 2).card = u0)
    (h0_eq : ((8 * 59048 : ℕ) : ℂ) / 18 -
        (2 : ℂ) / 18 * ((u0 : ℂ) * 121 + ((8 - u0 : ℕ) : ℂ) * (-122)) = (w0 : ℂ))
    (h1_eq : ((8 * 59048 : ℕ) : ℂ) / 18 -
        (2 : ℂ) / 18 * ((u0 : ℂ) * (-122) + ((8 - u0 : ℕ) : ℂ) * 121) = (w1 : ℂ)) :
    (∀ β ∈ cyclotomicClass FQ 2 α 0,
        TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α β) = w0) ∧
      (∀ β ∈ cyclotomicClass FQ 2 α 1,
        TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α β) = w1) := by
  have _ : CharP FQ 3 := charP_three_of_card_three_pow hQ
  have hgp := gaussianPeriod_two 3 hQ hα hN
  have hsqrt : (Real.sqrt (Fintype.card FQ : ℝ) : ℂ) = 243 := by
    rw [hQ, Nat.cast_pow, show ((3 : ℕ) : ℝ) ^ 10 = (243 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hη0 : gaussianPeriod 3 FQ 2 α 0 = 121 := by
    have h0 := hgp.2.1 (by norm_num)
    rw [hsqrt, show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Complex.I_sq] at h0
    rw [h0]
    norm_num
  have hη1 : gaussianPeriod 3 FQ 2 α 1 = -122 := by
    rw [hgp.2.2, hη0]
    norm_num
  have hη2 : gaussianPeriod 3 FQ 2 α 2 = 121 := by
    rw [← gaussianPeriod_mod 3 hα hN 2, Nat.mod_self, hη0]
  have hsum := sum_card_uSet_eq (Fq := Fq) (FQ := FQ) hN hα (by rw [hk0]; norm_num : 2 ≤ _)
  rw [hN1, hq, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hu0] at hsum
  have hu1 : (uSet Fq FQ 2 α 2 1 2).card = 8 - u0 := by omega
  have hwt_eval : ∀ i : ℕ, ∀ β ∈ cyclotomicClass FQ 2 α i,
      ((TauCeti.bSymbolWeight 2 (irrCyclicWord Fq FQ 2 α β) : ℕ) : ℂ) =
        ((8 * 59048 : ℕ) : ℂ) / 18 -
          (2 : ℂ) / 18 * ((u0 : ℂ) * gaussianPeriod 3 FQ 2 α (i + 0) +
            ((8 - u0 : ℕ) : ℂ) * gaussianPeriod 3 FQ 2 α (i + 1)) := by
    intro i β hβ
    have hβ' : β ∈ cyclotomicClass FQ (n1Param Fq FQ 2) α i := by rwa [hN1]
    have hw := bSymbolWeight_irrCyclicWord_eq_sum_card_uSet 3 hN hα (by norm_num : 1 ≤ 2)
      (by rw [hk0]; norm_num) hβ'
    rw [hN1, hq, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hu0, hu1] at hw
    rw [show (3 ^ 2 - 1) * (Fintype.card FQ - 1) = 8 * 59048 by rw [hQ]; norm_num] at hw
    simpa [show (3 ^ 2 * 2 : ℕ) = 18 by decide] using hw
  constructor
  · intro β hβ
    have hw := hwt_eval 0 β hβ
    rw [zero_add, zero_add, hη0, hη1, h0_eq] at hw
    exact Nat.cast_injective hw
  · intro β hβ
    have hw := hwt_eval 1 β hβ
    rw [show 1 + 0 = 1 by rfl, show 1 + 1 = 2 by rfl, hη1, hη2, h1_eq] at hw
    exact Nat.cast_injective hw

/-- **Universal `C(3^{10}, 2)` bridge (`main.tex:1011–1013`)**: for any finite fields `Fq ⊆ FQ` of
cardinalities `3` and `3^{10}` and any primitive element `α : FQˣ`, `N₁ = 2`, `k₀ = 10`,
`dd_2(C(3^{10}, 2)) = 26136`, and `d_2(C(3^{10}, 2))` equals `26136` when `#U(2, 0, 2) = 8` and
`26190` when `#U(2, 0, 2) = 6`. -/
theorem example_3pow10_bridge {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 3) (hQ : Fintype.card FQ = 3 ^ 10)
    {α : FQˣ} (hα : IsPrimitiveElem α) :
    n1Param Fq FQ 2 = 2 ∧
      qOrderMod 3 ((3 ^ 10 - 1) / 2) = 10 ∧
      TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ 2 α) 2 = 26136 ∧
      ((uSet Fq FQ 2 α 2 0 2).card = 8 →
        TauCeti.bSymbolMinDist 2
          (irrCyclicCode Fq FQ 2 α : Set (Fin ((Fintype.card FQ - 1) / 2) → Fq)) = 26136) ∧
      ((uSet Fq FQ 2 α 2 0 2).card = 6 →
        TauCeti.bSymbolMinDist 2
          (irrCyclicCode Fq FQ 2 α : Set (Fin ((Fintype.card FQ - 1) / 2) → Fq)) = 26190) := by
  have hN : 2 ∣ Fintype.card FQ - 1 := by rw [hQ]; norm_num
  have hN1 : n1Param Fq FQ 2 = 2 := by rw [n1Param_def, hq, hQ]; decide
  have hm : Module.finrank Fq FQ = 10 := by
    obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
    rw [hq, hQ] at hcard
    exact (Nat.pow_right_injective (by norm_num) hcard).symm
  have hk0_m : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 2) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by rw [hN1])
  have hk0_10 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 2) = 10 := hk0_m.trans hm
  have hk0_num : qOrderMod 3 ((3 ^ 10 - 1) / 2) = 10 := by
    simpa only [hq, hQ] using hk0_10
  have hghw : TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ 2 α) 2 = 26136 := by
    have hthm := generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two
      (Fq := Fq) (b := 2) hα hN hN1 (by norm_num) (by rw [hm]; norm_num)
    have hbranch := hthm.2.1 (by rw [hm]; norm_num)
    rw [hbranch.2, hq, hQ, hm]
    norm_num
  have h1_mem0 : (1 : FQ) ∈ cyclotomicClass FQ 2 α 0 := by
    rw [mem_cyclotomicClass_iff hα hN]
    exact ⟨0, by simp⟩
  have hparts : ∀ β : FQ, β ≠ 0 →
      β ∈ cyclotomicClass FQ 2 α 0 ∨ β ∈ cyclotomicClass FQ 2 α 1 := by
    intro β hβ
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα hN
    have hmem : β ∈ (Finset.range 2).biUnion (cyclotomicClass FQ 2 α) := by
      rw [hbi]
      exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨i, hi, hβi⟩
    rw [Finset.mem_range] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl hβi
    · exact Or.inr hβi
  refine ⟨hN1, hk0_num, hghw, fun hu8 ↦ ?_, fun hu6 ↦ ?_⟩
  · obtain ⟨hw0, hw1⟩ := bSymbolWeight_3pow10_classes hq hQ hα hN hN1 hk0_10 hu8
      (w0 := 26136) (w1 := 26352) (by norm_num) (by norm_num)
    refine bSymbolMinDist_irrCyclicCode_eq_of_weights hα hN hk0_m (hw0 1 h1_mem0) fun β hβ ↦ ?_
    rcases hparts β hβ with h0 | h1
    · rw [hw0 β h0]
    · rw [hw1 β h1]; norm_num
  · obtain ⟨hw0, hw1⟩ := bSymbolWeight_3pow10_classes hq hQ hα hN hN1 hk0_10 hu6
      (w0 := 26190) (w1 := 26298) (by norm_num) (by norm_num)
    refine bSymbolMinDist_irrCyclicCode_eq_of_weights hα hN hk0_m (hw0 1 h1_mem0) fun β hβ ↦ ?_
    rcases hparts β hβ with h0 | h1
    · rw [hw0 β h0]
    · rw [hw1 β h1]; norm_num

end Bridge

/-! ### Explicit `𝔽_3[X] / (X^{10} + X^3 + X + 2)` Realization and Transport -/

section ConcreteField

private noncomputable def fPoly : (ZMod 3)[X] :=
  X ^ 10 + X ^ 3 + X + C 2

private lemma fPoly_monic_and_deg : fPoly.Monic ∧ fPoly.natDegree = 10 := by
  have htail_deg : (X ^ 3 + (X + C (2 : ZMod 3)) : (ZMod 3)[X]).degree <
      (X ^ 10 : (ZMod 3)[X]).degree := by
    have h3 : (X ^ 3 + (X + C (2 : ZMod 3)) : (ZMod 3)[X]).degree ≤ (3 : ℕ) := by
      refine (degree_add_le _ _).trans (max_le (degree_X_pow_le (R := ZMod 3) 3) ?_)
      refine (degree_add_le _ _).trans (max_le ?_ ?_)
      · exact (degree_X_le (R := ZMod 3)).trans (by decide)
      · exact (degree_C_le (a := (2 : ZMod 3))).trans (by decide)
    have h10 : (X ^ 10 : (ZMod 3)[X]).degree = (10 : ℕ) := degree_X_pow 10
    rw [h10]
    exact lt_of_le_of_lt h3 (by decide)
  have hmon : fPoly.Monic := by
    rw [fPoly, add_assoc, add_assoc]
    exact (monic_X_pow 10).add_of_left htail_deg
  have hdeg : fPoly.natDegree = 10 := by
    rw [fPoly, add_assoc, add_assoc]
    rw [natDegree_add_eq_left_of_degree_lt htail_deg, natDegree_X_pow]
  exact ⟨hmon, hdeg⟩

private lemma fPoly_monic : fPoly.Monic := fPoly_monic_and_deg.1
private lemma fPoly_natDegree : fPoly.natDegree = 10 := fPoly_monic_and_deg.2
private lemma fPoly_ne_zero : fPoly ≠ 0 := fPoly_monic.ne_zero

private structure P10 where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  c3 : ZMod 3
  c4 : ZMod 3
  c5 : ZMod 3
  c6 : ZMod 3
  c7 : ZMod 3
  c8 : ZMod 3
  c9 : ZMod 3
  deriving DecidableEq

private def P10.zero : P10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def P10.one : P10 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def P10.px : P10 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def P10.add (a b : P10) : P10 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4,
   a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7, a.c8 + b.c8, a.c9 + b.c9⟩

private def P10.smul (s : ZMod 3) (a : P10) : P10 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4,
   s * a.c5, s * a.c6, s * a.c7, s * a.c8, s * a.c9⟩

private def P10.neg (a : P10) : P10 := P10.smul 2 a
private def P10.sub (a b : P10) : P10 := P10.add a (P10.neg b)

private def P10.mulX (a : P10) : P10 :=
  ⟨a.c9, a.c0 + 2 * a.c9, a.c1, a.c2 + 2 * a.c9, a.c3, a.c4, a.c5, a.c6, a.c7, a.c8⟩

private def P10.mul (a b : P10) : P10 :=
  let r := P10.smul a.c9 b
  let r := P10.add (P10.mulX r) (P10.smul a.c8 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c7 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c6 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c5 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c4 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c3 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c2 b)
  let r := P10.add (P10.mulX r) (P10.smul a.c1 b)
  P10.add (P10.mulX r) (P10.smul a.c0 b)

private def P10.pow3 (a : P10) : P10 := P10.mul (P10.mul a a) a

private noncomputable def listToPoly : List (ZMod 3) → (ZMod 3)[X]
  | [] => 0
  | a :: as => C a + X * listToPoly as

private lemma listToPoly_eq_zero : ∀ l : List (ZMod 3), listToPoly l = 0 → ∀ x ∈ l, x = 0
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    have ha : a = 0 := by
      have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) h
      simpa [listToPoly] using hc
    have hX : X * listToPoly as = 0 := by
      simpa [listToPoly, ha] using h
    have has : listToPoly as = 0 := (mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact listToPoly_eq_zero as has x hx'

private lemma listToPoly_degree_lt :
    ∀ l : List (ZMod 3), l ≠ [] → (listToPoly l).degree < (l.length : WithBot ℕ)
  | [], h => absurd rfl h
  | [a], _ => by
    simp only [listToPoly, mul_zero, add_zero, List.length_singleton, Nat.cast_one]
    exact lt_of_le_of_lt degree_C_le (by decide)
  | a :: b :: bs, _ => by
    have ih := listToPoly_degree_lt (b :: bs) (List.cons_ne_nil _ _)
    simp only [listToPoly, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by simp))
    · rw [add_comm _ (1 : WithBot ℕ)]
      refine lt_of_le_of_lt (degree_mul_le X _) ?_
      refine lt_of_le_of_lt (add_le_add (degree_X_le (R := ZMod 3)) le_rfl) ?_
      exact WithBot.add_lt_add_left (by simp) ih

private noncomputable def P10.toList (a : P10) : List (ZMod 3) :=
  [a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7, a.c8, a.c9]

private noncomputable def P10.toPoly (a : P10) : (ZMod 3)[X] :=
  listToPoly a.toList

private noncomputable def P10.toAdjoin (a : P10) : AdjoinRoot fPoly :=
  AdjoinRoot.mk fPoly a.toPoly

private lemma P10.toPoly_zero : P10.zero.toPoly = 0 := by
  simp [P10.toPoly, P10.toList, P10.zero, listToPoly]

private lemma P10.toPoly_one : P10.one.toPoly = 1 := by
  simp [P10.toPoly, P10.toList, P10.one, listToPoly]

private lemma P10.toPoly_px : P10.px.toPoly = X := by
  simp [P10.toPoly, P10.toList, P10.px, listToPoly]

private lemma P10.toPoly_add (a b : P10) : (P10.add a b).toPoly = a.toPoly + b.toPoly := by
  simp only [P10.toPoly, P10.toList, P10.add, listToPoly, map_add]
  ring

private lemma P10.toPoly_smul (s : ZMod 3) (a : P10) :
    (P10.smul s a).toPoly = C s * a.toPoly := by
  simp only [P10.toPoly, P10.toList, P10.smul, listToPoly, map_mul]
  ring

private lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide

private lemma P10.toPoly_neg (a : P10) : (P10.neg a).toPoly = -a.toPoly := by
  rw [P10.neg, P10.toPoly_smul, zmod3_two_eq_neg_one, map_neg, map_one, neg_one_mul]

private lemma P10.toPoly_sub (a b : P10) : (P10.sub a b).toPoly = a.toPoly - b.toPoly := by
  rw [P10.sub, P10.toPoly_add, P10.toPoly_neg, sub_eq_add_neg]

private lemma P10.toAdjoin_zero : P10.zero.toAdjoin = 0 := by
  rw [P10.toAdjoin, P10.toPoly_zero, map_zero]

private lemma P10.toAdjoin_one : P10.one.toAdjoin = 1 := by
  rw [P10.toAdjoin, P10.toPoly_one, map_one]

private lemma P10.toAdjoin_px : P10.px.toAdjoin = AdjoinRoot.root fPoly := by
  rw [P10.toAdjoin, P10.toPoly_px, AdjoinRoot.mk_X]

private lemma P10.toAdjoin_add (a b : P10) :
    (P10.add a b).toAdjoin = a.toAdjoin + b.toAdjoin := by
  rw [P10.toAdjoin, P10.toPoly_add, map_add]
  rfl

private lemma P10.toAdjoin_neg (a : P10) : (P10.neg a).toAdjoin = -a.toAdjoin := by
  rw [P10.toAdjoin, P10.toPoly_neg, map_neg]
  rfl

private lemma P10.toAdjoin_sub (a b : P10) :
    (P10.sub a b).toAdjoin = a.toAdjoin - b.toAdjoin := by
  rw [P10.toAdjoin, P10.toPoly_sub, map_sub]
  rfl

private lemma P10.toAdjoin_smul (s : ZMod 3) (a : P10) :
    (P10.smul s a).toAdjoin = AdjoinRoot.of fPoly s * a.toAdjoin := by
  rw [P10.toAdjoin, P10.toPoly_smul, map_mul, AdjoinRoot.of]
  rfl

private lemma P10.toAdjoin_mulX (a : P10) :
    (P10.mulX a).toAdjoin = AdjoinRoot.root fPoly * a.toAdjoin := by
  rw [P10.toAdjoin, P10.toAdjoin, ← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.mk_eq_mk]
  refine ⟨-C a.c9, ?_⟩
  simp only [P10.toPoly, P10.toList, P10.mulX, listToPoly, fPoly, map_add, map_mul,
    zmod3_two_eq_neg_one, map_neg, map_one]
  ring

private lemma P10.toAdjoin_mul (a b : P10) :
    (P10.mul a b).toAdjoin = a.toAdjoin * b.toAdjoin := by
  simp only [P10.mul, P10.toAdjoin_add, P10.toAdjoin_mulX, P10.toAdjoin_smul]
  have h1 : ∀ s : ZMod 3, AdjoinRoot.of fPoly s = AdjoinRoot.mk fPoly (C s) := fun _ ↦ rfl
  simp_rw [h1]
  conv_rhs =>
    lhs
    rw [P10.toAdjoin, P10.toPoly, P10.toList]
    simp only [listToPoly, map_add, map_mul, map_zero, mul_zero, zero_mul, add_zero,
      AdjoinRoot.mk_X]
  ring

private lemma P10.toPoly_degree_lt (a : P10) : a.toPoly.degree < fPoly.degree := by
  have h1 : a.toPoly.degree < (10 : WithBot ℕ) := by
    simpa [P10.toPoly, P10.toList] using
      listToPoly_degree_lt a.toList (by simp [P10.toList])
  have h2 : fPoly.degree = (10 : ℕ) := by
    rw [degree_eq_natDegree fPoly_ne_zero, fPoly_natDegree]
  rwa [h2]

private lemma P10.toPoly_eq_zero_iff (a : P10) : a.toPoly = 0 ↔ a = P10.zero := by
  constructor
  · intro h
    have hmem := listToPoly_eq_zero a.toList h
    cases a
    simp only [P10.toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    exact P10.toPoly_zero

private lemma P10.toAdjoin_injective : Function.Injective P10.toAdjoin := by
  intro a b hab
  have hsub : (P10.sub a b).toAdjoin = 0 := by rw [P10.toAdjoin_sub, hab, sub_self]
  have hp : (P10.sub a b).toPoly = 0 := by
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_degree_lt fPoly_monic hne (P10.toPoly_degree_lt _) hsub
  have hzero := (P10.toPoly_eq_zero_iff (P10.sub a b)).mp hp
  have hdiff := congrArg P10.toPoly hzero
  rw [P10.toPoly_sub, P10.toPoly_zero, sub_eq_zero] at hdiff
  have hab0 : (P10.sub a b).toPoly = 0 := by
    rw [P10.toPoly_sub, hdiff, sub_self]
  have hmem := listToPoly_eq_zero (P10.sub a b).toList hab0
  cases a; cases b
  simp only [P10.sub, P10.add, P10.neg, P10.smul, P10.toList, zmod3_two_eq_neg_one, neg_one_mul,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
  rcases hmem with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hsub_eq : ∀ u v : ZMod 3, u + -v = 0 → u = v := fun u v h ↦ sub_eq_zero.mp (by
    simpa [sub_eq_add_neg] using h)
  congr 1 <;> exact hsub_eq _ _ (by assumption)

private lemma pow_cube_step {y : AdjoinRoot fPoly} {k : ℕ} {a c : P10}
    (ha : y ^ 3 ^ k = a.toAdjoin) (hc : P10.pow3 a = c) :
    y ^ 3 ^ (k + 1) = c.toAdjoin := by
  rw [pow_succ, pow_mul, ha]
  have h3 : a.toAdjoin ^ 3 = (P10.pow3 a).toAdjoin := by
    rw [P10.pow3, P10.toAdjoin_mul, P10.toAdjoin_mul]
    ring
  rw [h3, hc]

private lemma adjoin_px_pow_3_2 :
    AdjoinRoot.root fPoly ^ 3 ^ 2 = (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ : P10).toAdjoin := by
  have h0 : AdjoinRoot.root fPoly ^ 3 ^ 0 = P10.px.toAdjoin := by
    rw [pow_zero, pow_one, P10.toAdjoin_px]
  have h1 := pow_cube_step h0 (by decide : P10.pow3 P10.px = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩)
  exact pow_cube_step h1 (by decide)

private lemma adjoin_px_pow_3_5 :
    AdjoinRoot.root fPoly ^ 3 ^ 5 = (⟨1, 2, 1, 2, 0, 1, 1, 1, 1, 2⟩ : P10).toAdjoin := by
  have h3 := pow_cube_step adjoin_px_pow_3_2
    (by decide : P10.pow3 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ = ⟨1, 1, 1, 0, 0, 0, 2, 1, 1, 1⟩)
  have h4 := pow_cube_step h3
    (by decide : P10.pow3 ⟨1, 1, 1, 0, 0, 0, 2, 1, 1, 1⟩ = ⟨0, 2, 1, 1, 1, 0, 1, 0, 2, 2⟩)
  exact pow_cube_step h4 (by decide)

private lemma adjoin_px_pow_3_10 :
    AdjoinRoot.root fPoly ^ 3 ^ 10 = P10.px.toAdjoin := by
  have h6 := pow_cube_step adjoin_px_pow_3_5
    (by decide : P10.pow3 ⟨1, 2, 1, 2, 0, 1, 1, 1, 1, 2⟩ = ⟨1, 1, 1, 2, 0, 1, 2, 1, 1, 0⟩)
  have h7 := pow_cube_step h6
    (by decide : P10.pow3 ⟨1, 1, 1, 2, 0, 1, 2, 1, 1, 0⟩ = ⟨2, 1, 0, 1, 1, 1, 1, 2, 0, 0⟩)
  have h8 := pow_cube_step h7
    (by decide : P10.pow3 ⟨2, 1, 0, 1, 1, 1, 1, 2, 0, 0⟩ = ⟨2, 1, 1, 2, 0, 1, 2, 2, 0, 0⟩)
  have h9 := pow_cube_step h8
    (by decide : P10.pow3 ⟨2, 1, 1, 2, 0, 1, 2, 2, 0, 0⟩ = ⟨2, 0, 1, 0, 1, 2, 0, 2, 1, 0⟩)
  exact pow_cube_step h9 (by decide)

private lemma fPoly_dvd_X_pow_3pow10 : fPoly ∣ X ^ 3 ^ 10 - X := by
  have hadj := adjoin_px_pow_3_10
  rw [P10.toAdjoin_px, ← AdjoinRoot.mk_X, ← map_pow, ← sub_eq_zero, ← map_sub] at hadj
  exact AdjoinRoot.mk_eq_zero.mp hadj

private lemma isCoprime_fPoly_of_pow3 (e : ℕ) (w v : P10)
    (hw : AdjoinRoot.root fPoly ^ 3 ^ e = w.toAdjoin)
    (hv : P10.mul (P10.sub w P10.px) v = P10.one) :
    IsCoprime fPoly (X ^ 3 ^ e - X) := by
  have hadj := congrArg P10.toAdjoin hv
  rw [P10.toAdjoin_mul, P10.toAdjoin_sub, ← hw, P10.toAdjoin_px,
    P10.toAdjoin_one, ← AdjoinRoot.mk_X, ← map_pow, ← map_sub, P10.toAdjoin,
    ← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk fPoly), ← map_sub] at hadj
  obtain ⟨u, hu⟩ := AdjoinRoot.mk_eq_zero.mp hadj
  have hu' : (X ^ 3 ^ e - X) * v.toPoly = fPoly * u + 1 := sub_eq_iff_eq_add.mp hu
  refine ⟨-u, v.toPoly, ?_⟩
  rw [mul_comm v.toPoly, hu']
  ring

private lemma irreducible_fPoly : Irreducible fPoly := by
  have hcop2 : IsCoprime fPoly (X ^ 3 ^ 2 - X) :=
    isCoprime_fPoly_of_pow3 2 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
      ⟨0, 0, 0, 1, 2, 1, 1, 1, 0, 2⟩ adjoin_px_pow_3_2 (by decide)
  have hcop5 : IsCoprime fPoly (X ^ 3 ^ 5 - X) :=
    isCoprime_fPoly_of_pow3 5 ⟨1, 2, 1, 2, 0, 1, 1, 1, 1, 2⟩
      ⟨1, 0, 2, 2, 0, 1, 2, 1, 1, 0⟩ adjoin_px_pow_3_5 (by decide)
  have hf_ne_one : fPoly ≠ 1 := fun h1 ↦ by
    have hdeg := congrArg Polynomial.natDegree h1
    rw [fPoly_natDegree, natDegree_one] at hdeg
    omega
  rw [Polynomial.irreducible_of_monic fPoly_monic hf_ne_one]
  intro a b ha hb hab
  by_contra hnot
  push Not at hnot
  have ha_deg : 0 < a.natDegree := by
    by_contra h0
    have ha0 : a.natDegree = 0 := by omega
    exact hnot.1 (Polynomial.eq_one_of_monic_natDegree_zero ha ha0)
  have hb_deg : 0 < b.natDegree := by
    by_contra h0
    have hb0 : b.natDegree = 0 := by omega
    exact hnot.2 (Polynomial.eq_one_of_monic_natDegree_zero hb hb0)
  have hsum_deg : a.natDegree + b.natDegree = 10 := by
    rw [← natDegree_mul ha.ne_zero hb.ne_zero, hab, fPoly_natDegree]
  have hex_small : ∃ p₀ : (ZMod 3)[X], p₀ ∣ fPoly ∧ 0 < p₀.natDegree ∧ p₀.natDegree ≤ 5 := by
    by_cases hle : a.natDegree ≤ 5
    · exact ⟨a, ⟨b, hab.symm⟩, ha_deg, hle⟩
    · exact ⟨b, ⟨a, by rw [mul_comm, hab]⟩, hb_deg, by omega⟩
  obtain ⟨p₀, hp₀_dvd, hp₀_pos, hp₀_le⟩ := hex_small
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hp₀_pos
  have hg_dvd_f : g ∣ fPoly := dvd_trans hg_dvd hp₀_dvd
  have hg_pos : 0 < g.natDegree := hg_irr.natDegree_pos
  have hg_le : g.natDegree ≤ 5 :=
    (Polynomial.natDegree_le_of_dvd hg_dvd (Polynomial.ne_zero_of_natDegree_gt hp₀_pos)).trans
      hp₀_le
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  let Kg := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
  have _ : Finite Kg := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let _ := Fintype.ofFinite Kg
  have hfin_deg : Module.finrank (ZMod 3) Kg = g.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have hcard_Kg : Fintype.card Kg = 3 ^ g.natDegree := by
    obtain ⟨hc, _⟩ := card_eq_pow_finrank (ZMod 3) Kg
    rwa [ZMod.card, hfin_deg] at hc
  let y : Kg := AdjoinRoot.root g
  have hy_d : y ^ 3 ^ g.natDegree = y := by
    simpa only [hcard_Kg] using FiniteField.pow_card y
  have hy_10 : y ^ 3 ^ 10 = y := by
    have hgdvd : g ∣ X ^ 3 ^ 10 - X := dvd_trans hg_dvd_f fPoly_dvd_X_pow_3pow10
    have hz : AdjoinRoot.mk g (X ^ 3 ^ 10 - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hgdvd
    simpa [y, sub_eq_zero] using hz
  have hunit_of_dvd2 : g ∣ X ^ 3 ^ 2 - X → IsUnit g := fun hdvd ↦ by
    rcases hcop2 with ⟨u, v, huv⟩
    exact isUnit_iff_dvd_one.mpr (huv ▸ dvd_add (dvd_mul_of_dvd_right hg_dvd_f u)
      (dvd_mul_of_dvd_right hdvd v))
  have hunit_of_dvd5 : g ∣ X ^ 3 ^ 5 - X → IsUnit g := fun hdvd ↦ by
    rcases hcop5 with ⟨u, v, huv⟩
    exact isUnit_iff_dvd_one.mpr (huv ▸ dvd_add (dvd_mul_of_dvd_right hg_dvd_f u)
      (dvd_mul_of_dvd_right hdvd v))
  have hd_cases : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 ∨
      g.natDegree = 4 ∨ g.natDegree = 5 := by omega
  rcases hd_cases with hd | hd | hd | hd | hd
  · rw [hd, pow_one] at hy_d
    have hy9 : y ^ 3 ^ 2 = y := by
      calc y ^ 3 ^ 2 = (y ^ 3) ^ 3 := by rw [show (3 ^ 2 : ℕ) = 3 * 3 by norm_num, pow_mul]
        _ = y := by rw [hy_d, hy_d]
    have hdvd : g ∣ X ^ 3 ^ 2 - X := AdjoinRoot.mk_eq_zero.mp (by simpa [y, sub_eq_zero] using hy9)
    exact hg_irr.not_isUnit (hunit_of_dvd2 hdvd)
  · rw [hd] at hy_d
    have hdvd : g ∣ X ^ 3 ^ 2 - X := AdjoinRoot.mk_eq_zero.mp (by simpa [y, sub_eq_zero] using hy_d)
    exact hg_irr.not_isUnit (hunit_of_dvd2 hdvd)
  · rw [hd] at hy_d
    have hy6 : y ^ 3 ^ 6 = y := by
      calc y ^ 3 ^ 6 = (y ^ 3 ^ 3) ^ (3 ^ 3) := by rw [← pow_mul, ← pow_add]
        _ = y := by rw [hy_d, hy_d]
    have hy9 : y ^ 3 ^ 9 = y := by
      calc y ^ 3 ^ 9 = (y ^ 3 ^ 6) ^ (3 ^ 3) := by rw [← pow_mul, ← pow_add]
        _ = y := by rw [hy6, hy_d]
    have hy3 : y ^ 3 = y := by
      calc y ^ 3 = (y ^ 3 ^ 9) ^ 3 := by rw [hy9]
        _ = y ^ 3 ^ 10 := by rw [← pow_mul, ← pow_succ]
        _ = y := hy_10
    have hy9' : y ^ 3 ^ 2 = y := by
      calc y ^ 3 ^ 2 = (y ^ 3) ^ 3 := by rw [show (3 ^ 2 : ℕ) = 3 * 3 by norm_num, pow_mul]
        _ = y := by rw [hy3, hy3]
    have hdvd : g ∣ X ^ 3 ^ 2 - X := AdjoinRoot.mk_eq_zero.mp (by simpa [y, sub_eq_zero] using hy9')
    exact hg_irr.not_isUnit (hunit_of_dvd2 hdvd)
  · rw [hd] at hy_d
    have hy8 : y ^ 3 ^ 8 = y := by
      calc y ^ 3 ^ 8 = (y ^ 3 ^ 4) ^ (3 ^ 4) := by rw [← pow_mul, ← pow_add]
        _ = y := by rw [hy_d, hy_d]
    have hy9 : y ^ 3 ^ 2 = y := by
      calc y ^ 3 ^ 2 = (y ^ 3 ^ 8) ^ (3 ^ 2) := by rw [hy8]
        _ = y ^ 3 ^ 10 := by rw [← pow_mul, ← pow_add]
        _ = y := hy_10
    have hdvd : g ∣ X ^ 3 ^ 2 - X := AdjoinRoot.mk_eq_zero.mp (by simpa [y, sub_eq_zero] using hy9)
    exact hg_irr.not_isUnit (hunit_of_dvd2 hdvd)
  · rw [hd] at hy_d
    have hdvd : g ∣ X ^ 3 ^ 5 - X := AdjoinRoot.mk_eq_zero.mp (by simpa [y, sub_eq_zero] using hy_d)
    exact hg_irr.not_isUnit (hunit_of_dvd5 hdvd)

private lemma isPrimitiveElem_of_card_three_pow_ten {K : Type*} [Field K] [Fintype K]
    (hK : Fintype.card K = 3 ^ 10) {u : Kˣ}
    (h59048 : u ^ 59048 = 1) (h29524 : u ^ 29524 ≠ 1) (h5368 : u ^ 5368 ≠ 1)
    (h968 : u ^ 968 ≠ 1) :
    IsPrimitiveElem u := by
  classical
  have hdvd : orderOf u ∣ 59048 := orderOf_dvd_of_pow_eq_one h59048
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_eq : orderOf u = 59048 := by
    by_contra hne
    have hlt : orderOf u < 59048 := lt_of_le_of_ne (Nat.le_of_dvd (by norm_num) hdvd) hne
    set q := 59048 / orderOf u
    have hq_gt : 1 < q := by
      rw [Nat.lt_div_iff_mul_lt' hdvd]
      simpa only [mul_one] using hlt
    let p := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
    have hmul_dvd : orderOf u * p ∣ 59048 := by
      have hmul : orderOf u * q = 59048 := Nat.mul_div_cancel' hdvd
      rw [← hmul]
      exact mul_dvd_mul_left (orderOf u) hp_dvd_q
    have hp_dvd_59048 : p ∣ 2 ^ 3 * 11 ^ 2 * 61 := by
      simpa only [show 2 ^ 3 * 11 ^ 2 * 61 = 59048 by norm_num] using
        dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hdvd)
    have hcases : p = 2 ∨ p = 11 ∨ p = 61 := by
      rcases hp_prime.dvd_mul.mp hp_dvd_59048 with h211 | h61
      · rcases hp_prime.dvd_mul.mp h211 with h2 | h11
        · left
          exact ((Nat.dvd_prime Nat.prime_two).mp
            (hp_prime.dvd_of_dvd_pow h2)).resolve_left hp_prime.ne_one
        · right; left
          exact ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp
            (hp_prime.dvd_of_dvd_pow h11)).resolve_left hp_prime.ne_one
      · right; right
        exact ((Nat.dvd_prime (by decide : Nat.Prime 61)).mp h61).resolve_left hp_prime.ne_one
    rcases hcases with hp | hp | hp
    · rw [hp, mul_comm] at hmul_dvd
      exact h29524 (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_div_of_mul_dvd hmul_dvd))
    · rw [hp, mul_comm] at hmul_dvd
      exact h5368 (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_div_of_mul_dvd hmul_dvd))
    · rw [hp, mul_comm] at hmul_dvd
      exact h968 (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_div_of_mul_dvd hmul_dvd))
  rw [isPrimitiveElem_iff]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hord_eq, Nat.card_eq_fintype_card, Fintype.card_units, hK]
  norm_num

private lemma algEquiv_preserves_isPrimitiveElem {F K L : Type*} [CommRing F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (e : K ≃ₐ[F] L) {α : Kˣ} (hα : IsPrimitiveElem α) :
    IsPrimitiveElem (Units.map e.toRingEquiv.toMonoidHom α) := by
  rw [isPrimitiveElem_iff, Subgroup.eq_top_iff'] at hα ⊢
  intro y
  let eU : Kˣ ≃* Lˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hα (eU.symm y))
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  have hmap := congrArg eU hk
  rw [map_zpow, eU.apply_symm_apply] at hmap
  exact hmap

private lemma algEquiv_uSet_eq {Fq K L : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L]
    [Algebra Fq K] [Algebra Fq L] (e : K ≃ₐ[Fq] L) (N : ℕ) (α : Kˣ) (b i k : ℕ) :
    uSet Fq K N α b i k =
      uSet Fq L N (Units.map e.toRingEquiv.toMonoidHom α) b i k := by
  have hcard : Fintype.card K = Fintype.card L := Fintype.card_congr e.toEquiv
  have hcyc : ∀ x : K,
      x ∈ cyclotomicClass K k α i ↔
        e x ∈ cyclotomicClass L k (Units.map e.toRingEquiv.toMonoidHom α) i := by
    intro x
    simp only [cyclotomicClass_def, Finset.mem_image, Finset.mem_range, ← hcard]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp⟩
    · rintro ⟨t, ht, heq⟩
      refine ⟨t, ht, e.injective ?_⟩
      simpa using heq
  ext u
  simp only [mem_uSet_iff]
  refine and_congr Iff.rfl ?_
  have hsum : e (∑ r : Fin b, algebraMap Fq K (u r) * ((α : K) ^ N) ^ r.1) =
      ∑ r : Fin b, algebraMap Fq L (u r) *
        (((Units.map e.toRingEquiv.toMonoidHom α : Lˣ) : L) ^ N) ^ r.1 := by
    simp [map_sum, e.commutes]
  rw [← hsum]
  exact hcyc _

private lemma p10_toAdjoin_ne_zero {p : P10} (hp : p ≠ P10.zero) : p.toAdjoin ≠ 0 := fun h0 ↦
  hp (P10.toAdjoin_injective (h0.trans P10.toAdjoin_zero.symm))

private lemma pow_add_step {x : AdjoinRoot fPoly} {m n : ℕ} {a b c : P10}
    (ha : x ^ m = a.toAdjoin) (hb : x ^ n = b.toAdjoin) (hc : P10.mul a b = c) :
    x ^ (m + n) = c.toAdjoin := by
  rw [pow_add, ha, hb, ← P10.toAdjoin_mul, hc]

private lemma pow_mul2_step {x : AdjoinRoot fPoly} {m : ℕ} {a c : P10}
    (ha : x ^ m = a.toAdjoin) (hc : P10.mul a a = c) :
    x ^ (2 * m) = c.toAdjoin := by
  rw [two_mul, pow_add, ha, ← P10.toAdjoin_mul, hc]

private lemma xval_pow_3pow10 : AdjoinRoot.root fPoly ^ 3 ^ 10 = AdjoinRoot.root fPoly := by
  simpa only [P10.toAdjoin_px] using adjoin_px_pow_3_10

private lemma xval_pow_3_k :
    let x := AdjoinRoot.root fPoly
    x ^ 3 ^ 0 = P10.px.toAdjoin ∧
    x ^ 3 ^ 1 = (P10.pow3 P10.px).toAdjoin ∧
    x ^ 3 ^ 2 = (P10.pow3^[2] P10.px).toAdjoin ∧
    x ^ 3 ^ 3 = (P10.pow3^[3] P10.px).toAdjoin ∧
    x ^ 3 ^ 4 = (P10.pow3^[4] P10.px).toAdjoin ∧
    x ^ 3 ^ 5 = (P10.pow3^[5] P10.px).toAdjoin ∧
    x ^ 3 ^ 6 = (P10.pow3^[6] P10.px).toAdjoin ∧
    x ^ 3 ^ 7 = (P10.pow3^[7] P10.px).toAdjoin ∧
    x ^ 3 ^ 8 = (P10.pow3^[8] P10.px).toAdjoin ∧
    x ^ 3 ^ 9 = (P10.pow3^[9] P10.px).toAdjoin := by
  have h0 : AdjoinRoot.root fPoly ^ 3 ^ 0 = P10.px.toAdjoin := by
    rw [pow_zero, pow_one, P10.toAdjoin_px]
  have h1 : AdjoinRoot.root fPoly ^ 3 ^ 1 = (P10.pow3 P10.px).toAdjoin :=
    pow_cube_step h0 rfl
  have h2 : AdjoinRoot.root fPoly ^ 3 ^ 2 = (P10.pow3^[2] P10.px).toAdjoin :=
    pow_cube_step h1 rfl
  have h3 : AdjoinRoot.root fPoly ^ 3 ^ 3 = (P10.pow3^[3] P10.px).toAdjoin :=
    pow_cube_step h2 rfl
  have h4 : AdjoinRoot.root fPoly ^ 3 ^ 4 = (P10.pow3^[4] P10.px).toAdjoin :=
    pow_cube_step h3 rfl
  have h5 : AdjoinRoot.root fPoly ^ 3 ^ 5 = (P10.pow3^[5] P10.px).toAdjoin :=
    pow_cube_step h4 rfl
  have h6 : AdjoinRoot.root fPoly ^ 3 ^ 6 = (P10.pow3^[6] P10.px).toAdjoin :=
    pow_cube_step h5 rfl
  have h7 : AdjoinRoot.root fPoly ^ 3 ^ 7 = (P10.pow3^[7] P10.px).toAdjoin :=
    pow_cube_step h6 rfl
  have h8 : AdjoinRoot.root fPoly ^ 3 ^ 8 = (P10.pow3^[8] P10.px).toAdjoin :=
    pow_cube_step h7 rfl
  have h9 : AdjoinRoot.root fPoly ^ 3 ^ 9 = (P10.pow3^[9] P10.px).toAdjoin :=
    pow_cube_step h8 rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma sq_mem_cyclotomicClass_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {α : Kˣ} (hα : IsPrimitiveElem α) (h2 : 2 ∣ Fintype.card K - 1) {z : K} (hz : z ≠ 0) :
    z ^ 2 ∈ cyclotomicClass K 2 α 0 := by
  obtain ⟨t, -, ht⟩ := hα.exists_pow_eq (Units.mk0 z hz)
  rw [mem_cyclotomicClass_iff hα h2]
  refine ⟨t, ?_⟩
  have htz : (α : K) ^ t = z := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht
  rw [zero_add, pow_mul', htz]

private lemma not_mem_cyclotomicClass_zero_of_pow_ne_one {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : Fintype.card K = 3 ^ 10) {α : Kˣ} (hα : IsPrimitiveElem α)
    {y : K} (hy : y ^ 29524 ≠ 1) : y ∉ cyclotomicClass K 2 α 0 := by
  have h2 : 2 ∣ Fintype.card K - 1 := by rw [hK]; norm_num
  rw [mem_cyclotomicClass_iff hα h2]
  rintro ⟨j, _, rfl⟩
  apply hy
  rw [zero_add, ← pow_mul,
    show 2 * j * 29524 = (Fintype.card K - 1) * j by rw [hK]; omega, pow_mul]
  have hpow : (α : K) ^ (Fintype.card K - 1) = 1 := by
    rw [← hα.orderOf_eq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [hpow, one_pow]

private lemma exists_3pow10_uSet_card_witnesses :
    let _ := Fintype.ofFinite (GaloisField 3 10)
    let _ := Classical.decEq (GaloisField 3 10)
    (∃ α : (GaloisField 3 10)ˣ, IsPrimitiveElem α ∧
        (uSet (ZMod 3) (GaloisField 3 10) 2 α 2 0 2).card = 8) ∧
      (∃ α' : (GaloisField 3 10)ˣ, IsPrimitiveElem α' ∧
        (uSet (ZMod 3) (GaloisField 3 10) 2 α' 2 0 2).card = 6) := by
  intro _ _
  classical
  have _ : Fact (Irreducible fPoly) := ⟨irreducible_fPoly⟩
  let K := AdjoinRoot fPoly
  let pb := AdjoinRoot.powerBasis fPoly_ne_zero
  have _ : Finite K := Finite.of_equiv _ pb.basis.equivFun.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  have hfin_K : Module.finrank (ZMod 3) K = 10 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, fPoly_natDegree]
  have hcard_K : Fintype.card K = 3 ^ 10 := by
    obtain ⟨hc, _⟩ := card_eq_pow_finrank (ZMod 3) K
    rwa [ZMod.card, hfin_K] at hc
  let xval : K := AdjoinRoot.root fPoly
  have hx0_eq : xval ^ 1 = P10.px.toAdjoin := by rw [pow_one, P10.toAdjoin_px]
  have hx_ne : xval ≠ 0 := by
    simpa only [pow_one] using
      (hx0_eq ▸ p10_toAdjoin_ne_zero (by decide : P10.px ≠ P10.zero) : xval ^ 1 ≠ 0)
  let xU : Kˣ := Units.mk0 xval hx_ne
  have hneg1_ne_1 : (-1 : K) ≠ 1 := fun h ↦ by
    have hinj : (P10.neg P10.one).toAdjoin = P10.one.toAdjoin := by
      simpa only [P10.toAdjoin_neg, P10.toAdjoin_one] using h
    exact (by decide : P10.neg P10.one ≠ P10.one) (P10.toAdjoin_injective hinj)
  have hx_59048 : xU ^ 59048 = 1 := by
    have hx59049 : xU ^ 59049 = xU := by
      apply Units.ext
      simpa only [xU, Units.val_pow_eq_pow_val, Units.val_mk0,
        show (59049 : ℕ) = 3 ^ 10 by decide] using xval_pow_3pow10
    have hmul : xU ^ 59048 * xU = 1 * xU := by
      rw [← pow_succ, one_mul]
      exact hx59049
    exact mul_right_cancel hmul
  have hx_29524 : xU ^ 29524 ≠ 1 := by
    have hp := xval_pow_3_k
    have h1 : xval ^ 4 = (⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step hp.1 hp.2.1 (by decide)
    have h2 : xval ^ 13 = (⟨0, 0, 0, 1, 2, 0, 2, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step h1 hp.2.2.1 (by decide)
    have h3 : xval ^ 40 = (⟨2, 1, 1, 2, 1, 2, 1, 0, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step h2 hp.2.2.2.1 (by decide)
    have h4 : xval ^ 121 = (⟨0, 1, 1, 1, 0, 1, 1, 0, 2, 1⟩ : P10).toAdjoin :=
      pow_add_step h3 hp.2.2.2.2.1 (by decide)
    have h5 : xval ^ 364 = (⟨1, 2, 1, 1, 2, 0, 0, 1, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step h4 hp.2.2.2.2.2.1 (by decide)
    have h6 : xval ^ 1093 = (⟨0, 0, 0, 2, 1, 1, 0, 2, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step h5 hp.2.2.2.2.2.2.1 (by decide)
    have h7 : xval ^ 3280 = (⟨1, 1, 1, 1, 1, 2, 1, 0, 1, 1⟩ : P10).toAdjoin :=
      pow_add_step h6 hp.2.2.2.2.2.2.2.1 (by decide)
    have h8 : xval ^ 9841 = (⟨1, 2, 2, 2, 2, 2, 2, 2, 2, 2⟩ : P10).toAdjoin :=
      pow_add_step h7 hp.2.2.2.2.2.2.2.2.1 (by decide)
    have h9 : xval ^ 29524 = (P10.neg P10.one).toAdjoin :=
      pow_add_step h8 hp.2.2.2.2.2.2.2.2.2 (by decide)
    intro h1'
    have hv : xval ^ 29524 = 1 := by
      simpa only [xU, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        congrArg Units.val h1'
    rw [h9, P10.toAdjoin_neg, P10.toAdjoin_one] at hv
    exact hneg1_ne_1 hv
  have hx2 : xval ^ 2 = (⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ : P10).toAdjoin :=
    pow_mul2_step hx0_eq (by decide)
  have hx_5368 : xU ^ 5368 ≠ 1 := by
    have h4 : xval ^ 4 = (⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step hx2 (by decide)
    have h5 : xval ^ 5 = (⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step h4 hx0_eq (by decide)
    have h10 : xval ^ 10 = (⟨1, 2, 0, 2, 0, 0, 0, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h5 (by decide)
    have h20 : xval ^ 20 = (⟨1, 1, 1, 1, 2, 0, 1, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h10 (by decide)
    have h40 : xval ^ 40 = (⟨2, 1, 1, 2, 1, 2, 1, 0, 0, 2⟩ : P10).toAdjoin :=
      pow_mul2_step h20 (by decide)
    have h41 : xval ^ 41 = (⟨2, 0, 1, 2, 2, 1, 2, 1, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step h40 hx0_eq (by decide)
    have h82 : xval ^ 82 = (⟨2, 1, 2, 2, 1, 1, 0, 1, 0, 2⟩ : P10).toAdjoin :=
      pow_mul2_step h41 (by decide)
    have h83 : xval ^ 83 = (⟨2, 0, 1, 0, 2, 1, 1, 0, 1, 0⟩ : P10).toAdjoin :=
      pow_add_step h82 hx0_eq (by decide)
    have h166 : xval ^ 166 = (⟨2, 1, 1, 2, 1, 0, 1, 2, 1, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h83 (by decide)
    have h167 : xval ^ 167 = (⟨0, 2, 1, 1, 2, 1, 0, 1, 2, 1⟩ : P10).toAdjoin :=
      pow_add_step h166 hx0_eq (by decide)
    have h334 : xval ^ 334 = (⟨1, 2, 1, 2, 0, 2, 0, 1, 0, 1⟩ : P10).toAdjoin :=
      pow_mul2_step h167 (by decide)
    have h335 : xval ^ 335 = (⟨1, 0, 2, 0, 2, 0, 2, 0, 1, 0⟩ : P10).toAdjoin :=
      pow_add_step h334 hx0_eq (by decide)
    have h670 : xval ^ 670 = (⟨1, 0, 0, 1, 0, 0, 1, 1, 2, 2⟩ : P10).toAdjoin :=
      pow_mul2_step h335 (by decide)
    have h671 : xval ^ 671 = (⟨2, 2, 0, 1, 1, 0, 0, 1, 1, 2⟩ : P10).toAdjoin :=
      pow_add_step h670 hx0_eq (by decide)
    have h1342 : xval ^ 1342 = (⟨1, 2, 1, 2, 2, 2, 0, 1, 1, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h671 (by decide)
    have h2684 : xval ^ 2684 = (⟨2, 2, 0, 0, 2, 0, 2, 0, 1, 1⟩ : P10).toAdjoin :=
      pow_mul2_step h1342 (by decide)
    have h5368 : xval ^ 5368 = (⟨2, 0, 1, 1, 0, 0, 1, 2, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h2684 (by decide)
    intro h1'
    have hv : xval ^ 5368 = P10.one.toAdjoin := by
      rw [P10.toAdjoin_one]
      simpa only [xU, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        congrArg Units.val h1'
    exact (by decide : (⟨2, 0, 1, 1, 0, 0, 1, 2, 0, 0⟩ : P10) ≠ P10.one)
      (P10.toAdjoin_injective (h5368.symm.trans hv))
  have hx14_and_968 :
      xval ^ 14 = (⟨0, 0, 0, 0, 1, 2, 0, 2, 0, 0⟩ : P10).toAdjoin ∧ xU ^ 968 ≠ 1 := by
    have h3 : xval ^ 3 = (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step hx2 hx0_eq (by decide)
    have h6 : xval ^ 6 = (⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h3 (by decide)
    have h7 : xval ^ 7 = (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step h6 hx0_eq (by decide)
    have h14 : xval ^ 14 = (⟨0, 0, 0, 0, 1, 2, 0, 2, 0, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h7 (by decide)
    have h15 : xval ^ 15 = (⟨0, 0, 0, 0, 0, 1, 2, 0, 2, 0⟩ : P10).toAdjoin :=
      pow_add_step h14 hx0_eq (by decide)
    have h30 : xval ^ 30 = (⟨1, 0, 0, 2, 0, 0, 0, 0, 0, 2⟩ : P10).toAdjoin :=
      pow_mul2_step h15 (by decide)
    have h60 : xval ^ 60 = (⟨1, 2, 0, 2, 1, 1, 1, 0, 1, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h30 (by decide)
    have h120 : xval ^ 120 = (⟨1, 1, 1, 0, 1, 1, 0, 2, 1, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h60 (by decide)
    have h121 : xval ^ 121 = (⟨0, 1, 1, 1, 0, 1, 1, 0, 2, 1⟩ : P10).toAdjoin :=
      pow_add_step h120 hx0_eq (by decide)
    have h242 : xval ^ 242 = (⟨0, 1, 0, 0, 1, 1, 1, 1, 2, 1⟩ : P10).toAdjoin :=
      pow_mul2_step h121 (by decide)
    have h484 : xval ^ 484 = (⟨1, 2, 2, 0, 2, 0, 0, 2, 0, 2⟩ : P10).toAdjoin :=
      pow_mul2_step h242 (by decide)
    have h968 : xval ^ 968 = (⟨0, 2, 2, 2, 1, 1, 2, 1, 1, 0⟩ : P10).toAdjoin :=
      pow_mul2_step h484 (by decide)
    refine ⟨h14, fun h1' ↦ ?_⟩
    have hv : xval ^ 968 = P10.one.toAdjoin := by
      rw [P10.toAdjoin_one]
      simpa only [xU, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        congrArg Units.val h1'
    exact (by decide : (⟨0, 2, 2, 2, 1, 1, 2, 1, 1, 0⟩ : P10) ≠ P10.one)
      (P10.toAdjoin_injective (h968.symm.trans hv))
  have hx14 := hx14_and_968.1
  have hx_prim : IsPrimitiveElem xU :=
    isPrimitiveElem_of_card_three_pow_ten hcard_K hx_59048 hx_29524 hx_5368 hx14_and_968.2
  have hα0_prim : IsPrimitiveElem (xU ^ 7) := by
    rw [isPrimitiveElem_iff]
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, orderOf_pow, hx_prim.orderOf_eq, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard_K]
    norm_num
  have h2_K : 2 ∣ Fintype.card K - 1 := by rw [hcard_K]; norm_num
  let iRoot : P10 := ⟨0, 1, 0, 1, 2, 1, 1, 0, 0, 0⟩
  let s1 : P10 := ⟨1, 1, 2, 0, 2, 0, 0, 1, 2, 1⟩
  let s2 : P10 := ⟨0, 0, 2, 0, 1, 1, 0, 0, 2, 2⟩
  let s3 : P10 := ⟨1, 1, 0, 1, 0, 2, 0, 1, 2, 0⟩
  have hiRoot_ne : iRoot.toAdjoin ≠ 0 := p10_toAdjoin_ne_zero (by decide)
  have hs1_ne : s1.toAdjoin ≠ 0 := p10_toAdjoin_ne_zero (by decide)
  have hs2_ne : s2.toAdjoin ≠ 0 := p10_toAdjoin_ne_zero (by decide)
  have hs3_ne : s3.toAdjoin ≠ 0 := p10_toAdjoin_ne_zero (by decide)
  have hiRoot_sq : iRoot.toAdjoin ^ 2 = -1 := by
    have hm : P10.mul iRoot iRoot = P10.neg P10.one := by decide
    have hadj := congrArg P10.toAdjoin hm
    simpa only [P10.toAdjoin_mul, ← sq, P10.toAdjoin_neg, P10.toAdjoin_one] using hadj
  have hneg_sq : ∀ a : K, -(a ^ 2) = (iRoot.toAdjoin * a) ^ 2 := fun a ↦ by
    rw [mul_pow, hiRoot_sq]
    ring
  let x14P : P10 := ⟨0, 0, 0, 0, 1, 2, 0, 2, 0, 0⟩
  let x2P : P10 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  have hs1_sq : s1.toAdjoin ^ 2 = 1 + xval ^ 14 := by
    have hm : P10.mul s1 s1 = P10.add P10.one x14P := by decide
    have hadj := congrArg P10.toAdjoin hm
    dsimp only [x14P] at hadj
    simpa only [P10.toAdjoin_mul, ← sq, P10.toAdjoin_add, P10.toAdjoin_one, ← hx14] using hadj
  have hs2_sq : s2.toAdjoin ^ 2 = 1 - xval ^ 14 := by
    have hm : P10.mul s2 s2 = P10.sub P10.one x14P := by decide
    have hadj := congrArg P10.toAdjoin hm
    dsimp only [x14P] at hadj
    simpa only [P10.toAdjoin_mul, ← sq, P10.toAdjoin_sub, P10.toAdjoin_one, ← hx14] using hadj
  have hs3_sq : s3.toAdjoin ^ 2 = 1 + xval ^ 2 := by
    have hm : P10.mul s3 s3 = P10.add P10.one x2P := by decide
    have hadj := congrArg P10.toAdjoin hm
    dsimp only [x2P] at hadj
    simpa only [P10.toAdjoin_mul, ← sq, P10.toAdjoin_add, P10.toAdjoin_one, ← hx2] using hadj
  have hz3 : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  have h2_alg : algebraMap (ZMod 3) K 2 = -1 := by
    rw [zmod3_two_eq_neg_one, map_neg, map_one]
  have hsum_eval : ∀ (α : Kˣ) (u : Fin 2 → ZMod 3),
      (∑ r : Fin 2, algebraMap (ZMod 3) K (u r) * ((α : K) ^ 2) ^ r.1) =
        algebraMap (ZMod 3) K (u 0) + algebraMap (ZMod 3) K (u 1) * (α : K) ^ 2 := by
    intro α u
    rw [Fin.sum_univ_two]
    simp
  have hu8_K : (uSet (ZMod 3) K 2 (xU ^ 7) 2 0 2).card = 8 := by
    have hset : uSet (ZMod 3) K 2 (xU ^ 7) 2 0 2 = Finset.univ.erase (0 : Fin 2 → ZMod 3) := by
      ext u
      simp only [mem_uSet_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨hu0, _⟩ ↦ hu0, fun hu0 ↦ ⟨hu0, ?_⟩⟩
      rw [hsum_eval]
      have hpow14 : ((xU ^ 7 : Kˣ) : K) ^ 2 = xval ^ 14 := by
        simp [xU, Units.val_pow_eq_pow_val, ← pow_mul]
      rw [hpow14]
      rcases hz3 (u 0) with h0 | h0 | h0 <;> rcases hz3 (u 1) with h1 | h1 | h1
      · exact absurd (_root_.funext fun r ↦ by fin_cases r <;> assumption) hu0
      · simp only [h0, h1, map_zero, map_one, zero_add, one_mul]
        simpa [← pow_mul] using sq_mem_cyclotomicClass_zero hα0_prim h2_K (pow_ne_zero 7 hx_ne)
      · simp only [h0, h1, map_zero, h2_alg, zero_add, neg_mul, one_mul]
        rw [show xval ^ 14 = (xval ^ 7) ^ 2 by ring, hneg_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K
          (mul_ne_zero hiRoot_ne (pow_ne_zero 7 hx_ne))
      · simp only [h0, h1, map_one, map_zero, zero_mul, add_zero]
        simpa using sq_mem_cyclotomicClass_zero hα0_prim h2_K (one_ne_zero (α := K))
      · simp only [h0, h1, map_one, one_mul, ← hs1_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K hs1_ne
      · simp only [h0, h1, map_one, h2_alg, neg_mul, one_mul, ← sub_eq_add_neg, ← hs2_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K hs2_ne
      · simp only [h0, h1, h2_alg, map_zero, zero_mul, add_zero]
        rw [← one_pow 2, hneg_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K (mul_ne_zero hiRoot_ne one_ne_zero)
      · simp only [h0, h1, h2_alg, map_one, one_mul]
        rw [show (-1 : K) + xval ^ 14 = -(1 - xval ^ 14) by ring, ← hs2_sq, hneg_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K (mul_ne_zero hiRoot_ne hs2_ne)
      · simp only [h0, h1, h2_alg, neg_mul, one_mul]
        rw [show (-1 : K) + -xval ^ 14 = -(1 + xval ^ 14) by ring, ← hs1_sq, hneg_sq]
        exact sq_mem_cyclotomicClass_zero hα0_prim h2_K (mul_ne_zero hiRoot_ne hs1_ne)
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hu6_K : (uSet (ZMod 3) K 2 xU 2 0 2).card = 6 := by
    let y0 : P10 := ⟨1, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩
    have hy0_eq : y0.toAdjoin = 1 - xval ^ 2 := by
      have hm : P10.sub P10.one x2P = y0 := by decide
      have hadj := congrArg P10.toAdjoin hm
      dsimp only [y0, x2P] at hadj
      simpa only [P10.toAdjoin_sub, P10.toAdjoin_one, ← hx2] using hadj.symm
    let y := 1 - xval ^ 2
    have hy0_pow : y ^ 3 ^ 0 = y0.toAdjoin := by rw [pow_zero, pow_one, hy0_eq]
    have hy1_pow : y ^ 3 ^ 1 = (⟨1, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩ : P10).toAdjoin :=
      pow_cube_step hy0_pow (by decide)
    have hy2_pow : y ^ 3 ^ 2 = (⟨1, 1, 2, 0, 2, 0, 0, 0, 2, 1⟩ : P10).toAdjoin :=
      pow_cube_step hy1_pow (by decide)
    have hy3_pow : y ^ 3 ^ 3 = (⟨1, 2, 0, 0, 2, 0, 0, 0, 2, 1⟩ : P10).toAdjoin :=
      pow_cube_step hy2_pow (by decide)
    have hy4_pow : y ^ 3 ^ 4 = (⟨1, 2, 0, 1, 2, 0, 1, 0, 2, 1⟩ : P10).toAdjoin :=
      pow_cube_step hy3_pow (by decide)
    have hy5_pow : y ^ 3 ^ 5 = (⟨1, 1, 1, 1, 0, 0, 1, 0, 0, 1⟩ : P10).toAdjoin :=
      pow_cube_step hy4_pow (by decide)
    have hy6_pow : y ^ 3 ^ 6 = (⟨2, 0, 2, 1, 1, 0, 0, 1, 2, 1⟩ : P10).toAdjoin :=
      pow_cube_step hy5_pow (by decide)
    have hy7_pow : y ^ 3 ^ 7 = (⟨2, 0, 0, 1, 0, 0, 0, 1, 2, 2⟩ : P10).toAdjoin :=
      pow_cube_step hy6_pow (by decide)
    have hy8_pow : y ^ 3 ^ 8 = (⟨0, 1, 0, 2, 0, 1, 0, 2, 0, 0⟩ : P10).toAdjoin :=
      pow_cube_step hy7_pow (by decide)
    have hy9_pow : y ^ 3 ^ 9 = (⟨0, 2, 2, 0, 2, 2, 2, 2, 2, 2⟩ : P10).toAdjoin :=
      pow_cube_step hy8_pow (by decide)
    have yp1 : y ^ 4 = (⟨1, 0, 2, 0, 0, 0, 2, 0, 1, 0⟩ : P10).toAdjoin :=
      pow_add_step hy0_pow hy1_pow (by decide)
    have yp2 : y ^ 13 = (⟨1, 0, 1, 0, 2, 2, 0, 0, 1, 0⟩ : P10).toAdjoin :=
      pow_add_step yp1 hy2_pow (by decide)
    have yp3 : y ^ 40 = (⟨2, 2, 0, 1, 2, 1, 2, 0, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step yp2 hy3_pow (by decide)
    have yp4 : y ^ 121 = (⟨1, 2, 0, 0, 0, 2, 1, 0, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step yp3 hy4_pow (by decide)
    have yp5 : y ^ 364 = (⟨2, 1, 1, 2, 2, 0, 1, 0, 2, 2⟩ : P10).toAdjoin :=
      pow_add_step yp4 hy5_pow (by decide)
    have yp6 : y ^ 1093 = (⟨2, 0, 2, 2, 1, 0, 1, 1, 0, 2⟩ : P10).toAdjoin :=
      pow_add_step yp5 hy6_pow (by decide)
    have yp7 : y ^ 3280 = (⟨1, 2, 1, 1, 0, 1, 1, 2, 0, 0⟩ : P10).toAdjoin :=
      pow_add_step yp6 hy7_pow (by decide)
    have yp8 : y ^ 9841 = (⟨1, 1, 2, 0, 0, 1, 0, 0, 0, 1⟩ : P10).toAdjoin :=
      pow_add_step yp7 hy8_pow (by decide)
    have yp9 : y ^ 29524 = (P10.neg P10.one).toAdjoin :=
      pow_add_step yp8 hy9_pow (by decide)
    have hy_pow_neg1 : y ^ 29524 = -1 := by
      rw [yp9, P10.toAdjoin_neg, P10.toAdjoin_one]
    have hnot_y : y ∉ cyclotomicClass K 2 xU 0 :=
      not_mem_cyclotomicClass_zero_of_pow_ne_one hcard_K hx_prim
        (by rw [hy_pow_neg1]; exact hneg1_ne_1)
    have hnot_negy : -y ∉ cyclotomicClass K 2 xU 0 := by
      refine not_mem_cyclotomicClass_zero_of_pow_ne_one hcard_K hx_prim ?_
      rw [neg_pow, show (-1 : K) ^ 29524 = 1 by norm_num, one_mul, hy_pow_neg1]
      exact hneg1_ne_1
    let S6 : Finset (Fin 2 → ZMod 3) :=
      {![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1], ![2, 2]}
    have hset : uSet (ZMod 3) K 2 xU 2 0 2 = S6 := by
      ext u
      rw [mem_uSet_iff, hsum_eval]
      have hxsq : ((xU : K) ^ 2) = xval ^ 2 := rfl
      rw [hxsq]
      constructor
      · rintro ⟨hu0, hmem⟩
        rcases hz3 (u 0) with h0 | h0 | h0 <;> rcases hz3 (u 1) with h1 | h1 | h1
        · exact absurd (_root_.funext fun r ↦ by fin_cases r <;> assumption) hu0
        · have : u = ![0, 1] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
        · have : u = ![0, 2] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
        · have : u = ![1, 0] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
        · have : u = ![1, 1] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
        · simp only [h0, h1, map_one, h2_alg, neg_mul, one_mul, ← sub_eq_add_neg] at hmem
          exact absurd hmem hnot_y
        · have : u = ![2, 0] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
        · simp only [h0, h1, h2_alg, map_one, one_mul] at hmem
          rw [show (-1 : K) + xval ^ 2 = -y by dsimp [y]; ring] at hmem
          exact absurd hmem hnot_negy
        · have : u = ![2, 2] := funext fun r ↦ by fin_cases r <;> assumption
          subst this; simp [S6]
      · intro huS
        have hu0 : u ≠ 0 := by
          intro h0
          subst h0
          revert huS
          decide
        refine ⟨hu0, ?_⟩
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at huS
        rcases huS with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, zero_mul,
            add_zero]
          simpa using sq_mem_cyclotomicClass_zero hx_prim h2_K (one_ne_zero (α := K))
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2_alg, map_zero, zero_mul,
            add_zero]
          rw [← one_pow 2, hneg_sq]
          exact sq_mem_cyclotomicClass_zero hx_prim h2_K (mul_ne_zero hiRoot_ne one_ne_zero)
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_one, zero_add,
            one_mul]
          exact sq_mem_cyclotomicClass_zero hx_prim h2_K hx_ne
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, h2_alg, zero_add,
            neg_mul, one_mul, hneg_sq]
          exact sq_mem_cyclotomicClass_zero hx_prim h2_K (mul_ne_zero hiRoot_ne hx_ne)
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul, ← hs3_sq]
          exact sq_mem_cyclotomicClass_zero hx_prim h2_K hs3_ne
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2_alg, neg_mul, one_mul]
          rw [show (-1 : K) + -xval ^ 2 = -(1 + xval ^ 2) by ring, ← hs3_sq, hneg_sq]
          exact sq_mem_cyclotomicClass_zero hx_prim h2_K (mul_ne_zero hiRoot_ne hs3_ne)
    rw [hset]
    decide
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard_GF : Fintype.card (GaloisField 3 10) = 3 ^ 10 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 10 (by norm_num)]
  let e : K ≃ₐ[ZMod 3] GaloisField 3 10 :=
    FiniteField.algEquivOfCardEq 3 (hcard_K.trans hcard_GF.symm)
  let eU : Kˣ →* (GaloisField 3 10)ˣ := Units.map e.toRingEquiv.toMonoidHom
  refine ⟨⟨eU (xU ^ 7), algEquiv_preserves_isPrimitiveElem e hα0_prim, ?_⟩,
    ⟨eU xU, algEquiv_preserves_isPrimitiveElem e hx_prim, ?_⟩⟩
  · rw [← algEquiv_uSet_eq e, hu8_K]
  · rw [← algEquiv_uSet_eq e, hu6_K]

end ConcreteField

/-- **Example 25 (`main.tex:1011–1013`)**: in `𝔽_{3^{10}} = GaloisField 3 10` over `𝔽_3 = ZMod 3`,
there exists a primitive element `α` for which `#U(2, 0, 2) = 8`, yielding
`d_2(C(3^{10}, 2)) = dd_2(C(3^{10}, 2)) = 26136`. -/
theorem example_3pow10_exists :
    let _ := Fintype.ofFinite (GaloisField 3 10)
    let _ := Classical.decEq (GaloisField 3 10)
    ∃ α : (GaloisField 3 10)ˣ, IsPrimitiveElem α ∧
      (uSet (ZMod 3) (GaloisField 3 10) 2 α 2 0 2).card = 8 ∧
      TauCeti.bSymbolMinDist 2 (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α :
        Set (Fin ((Fintype.card (GaloisField 3 10) - 1) / 2) → ZMod 3)) = 26136 ∧
      TauCeti.generalizedHammingWeight (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α) 2 =
        26136 := by
  intro _ _
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hQ : Fintype.card (GaloisField 3 10) = 3 ^ 10 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 10 (by norm_num)]
  obtain ⟨⟨α, hα, hu8⟩, _⟩ := exists_3pow10_uSet_card_witnesses
  have hbr := example_3pow10_bridge hq hQ hα
  exact ⟨α, hα, hu8, hbr.2.2.2.1 hu8, hbr.2.2.1⟩

/-- **Primitive-choice dependence erratum (`main.tex:1011–1013`)**: Example 25 (`L1011–1013`)
states `#U(2, 0, 2) = 8` and `d_2(C(3^{10}, 2)) = 26136` without specifying the primitive element
`α`; for the root of `X^{10} + X^3 + X + 2`, `#U(2, 0, 2) = 6` and `d_2(C(3^{10}, 2)) = 26190
≠ 26136`, while `dd_2(C(3^{10}, 2)) = 26136`. -/
theorem example_3pow10_primitive_dependence_erratum :
    let _ := Fintype.ofFinite (GaloisField 3 10)
    let _ := Classical.decEq (GaloisField 3 10)
    ∃ α' : (GaloisField 3 10)ˣ, IsPrimitiveElem α' ∧
      (uSet (ZMod 3) (GaloisField 3 10) 2 α' 2 0 2).card = 6 ∧
      TauCeti.bSymbolMinDist 2 (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α' :
        Set (Fin ((Fintype.card (GaloisField 3 10) - 1) / 2) → ZMod 3)) = 26190 ∧
      TauCeti.bSymbolMinDist 2 (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α' :
        Set (Fin ((Fintype.card (GaloisField 3 10) - 1) / 2) → ZMod 3)) ≠ 26136 ∧
      TauCeti.generalizedHammingWeight (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α') 2 =
        26136 := by
  intro _ _
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hQ : Fintype.card (GaloisField 3 10) = 3 ^ 10 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 10 (by norm_num)]
  obtain ⟨_, ⟨α', hα', hu6⟩⟩ := exists_3pow10_uSet_card_witnesses
  have hbr := example_3pow10_bridge hq hQ hα'
  have hd2 : TauCeti.bSymbolMinDist 2 (irrCyclicCode (ZMod 3) (GaloisField 3 10) 2 α' :
      Set (Fin ((Fintype.card (GaloisField 3 10) - 1) / 2) → ZMod 3)) = 26190 :=
    hbr.2.2.2.2 hu6
  exact ⟨α', hα', hu6, hd2, by omega, hbr.2.2.1⟩

end Papers.arxiv_2203_11567
