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

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs

import Mathlib.Tactic.FinCases
import Papers.arxiv_2203_11567.GaussianPeriods
import Papers.arxiv_2203_11567.WeightEnumerator

/-!
# Properties of $U(b, i, N_1)$ (Lemma 10) and Example 11 / Table 1

Formalization of Lemma 10 ( (1)–(6)) and Example 11 / Table 1 (`L496–525`) from
Section 3 of `arXiv:2203.11567v1`, together with sharp repairs and counterexamples.

## Main declarations

* `Papers.arxiv_2203_11567.disjoint_uSet`,
  `Papers.arxiv_2203_11567.biUnion_uSet_eq_erase_zero`,
  `Papers.arxiv_2203_11567.sum_card_uSet_eq`,
  `Papers.arxiv_2203_11567.lem7_one_two_counterexample`:
  disjoint union decomposition of `Fq^b \ {0}` into `U(b, i, N₁)` (`b ≤ k₀`), plus
  counterexample to unconditioned Lemma 10(1)–(2) at `Q = 16, q = 2, N = 5, b = 3`.
* `Papers.arxiv_2203_11567.uSet_one_zero`, `Papers.arxiv_2203_11567.uSet_one_ne_zero`:
  exact description of `U(1, j, N₁)`.
* `Papers.arxiv_2203_11567.card_uSet_qOrderMod_general`,
  `Papers.arxiv_2203_11567.card_uSet_qOrderMod`,
  `Papers.arxiv_2203_11567.lem7_four_counterexample`:
  sharp general and repaired `k₀ = m` formulas for `#U(k₀, i, N₁)` plus counterexample at
  `Q = 16, q = 2, N = 5` (`k₀ = 2 < 4`).
* `Papers.arxiv_2203_11567.card_uSet_zero_ge`, `Papers.arxiv_2203_11567.card_uSet_le`,
  `Papers.arxiv_2203_11567.card_uSet_zero_eq_of_n1Param`:
  bounds and exact value `#U(b, 0, N₁) = b(q - 1)` when `N₁ = (Q - 1)/((q - 1)b)`.
* `Papers.arxiv_2203_11567.uSet_embed_subset`,
  `Papers.arxiv_2203_11567.uSet_qOrderMod_bij_cyclotomicClass`,
  `Papers.arxiv_2203_11567.uSet_embed_strict_counterexample`,
  `Papers.arxiv_2203_11567.uSet_embed_strict_counterexample_of_qOrderMod_eq_finrank`:
  non-strict embedding `U(b, j, N₁) ↪ U(b + 1, j, N₁)`, bijection at `b = k₀ = m`, and
  strictness counterexamples (even when `k₀ = m`).
* `Papers.arxiv_2203_11567.table1_valid_rows`,
  `Papers.arxiv_2203_11567.table1_invalid_row_sixteen_counterexample`,
  `Papers.arxiv_2203_11567.table1_invalid_rows_qOrderMod_lt`:
  the 4 valid rows and 8 invalid rows (`b > k₀`) of Table 1.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 3):
  * Lemma 10 (, L461–476): `biUnion_uSet_eq_erase_zero`, `sum_card_uSet_eq`,
    `lem7_one_two_counterexample`, `uSet_one_zero`, `uSet_one_ne_zero`, `card_uSet_qOrderMod`,
    `card_uSet_zero_ge`, `card_uSet_le`, `card_uSet_zero_eq_of_n1Param`, `uSet_embed_subset`,
    `uSet_qOrderMod_bij_cyclotomicClass`.
  * Example 11 / Table 1 (L496–525): `table1_valid_rows`,
    `table1_invalid_row_sixteen_counterexample`, `table1_invalid_rows_qOrderMod_lt`.

## Formalization Notes

* Lemma 10(1)–(2) (`L465–466`) omit the bound `b ≤ k₀`, failing whenever a nonzero tuple has
  `∑ u_r θ^{r-1} = 0`; e.g., at `(ZMod 2, GaloisField 2 4, N = 5, b = 3)`, `k₀ = 2 < 3`,
  `![1, 1, 1] ∉ ⋃_{i < 5} U(3, i, 5)`, and `∑ i < 5, #U(3, i, 5) = 6 ≠ 7`
  (`lem7_one_two_counterexample`).
* Lemma 10(4) (`L468`) and the equality `U(k₀, j, N₁) = C_j^{(N₁, q^{k₀})}` in Lemma 10(6)
  (`L472–473`) omit `k₀ = m` (when `k₀ < m`, `(Q - 1) / (q^{k₀} - 1)` divides `N₁` and exceeds
  `q^{k₀} - 1`, so `N₁ ∤ q^{k₀} - 1` and `#U(k₀, 0, N₁) = (Q - 1) / N₁ ≠ (q^{k₀} - 1) / N₁`,
  witnessed by `lem7_four_counterexample`).
* Lemma 10(6) (`L471–473`) writes `N₂` instead of `N₁` and strict `⊂` for `j ∈ {1, ..., N₁ - 1}`:
  both `U(1, j, N₁)` and `U(2, j, N₁)` can be empty (`uSet_embed_strict_counterexample`, and
  `uSet_embed_strict_counterexample_of_qOrderMod_eq_finrank` even under `k₀ = m`).
* Example 11 / Table 1 (`L497–524`) writes the typo `N₁ = (Q - 1) / (q - 1)` in `L497` instead of
  `N₁ = (Q - 1) / ((q - 1) b)` and lists 8 parameter rows violating `b ≤ k₀`, e.g.
  `(Q = 16, q = 2, b = 3, N = 5)` has `k₀ = 2` and `#U(3, 0, 5) = 6 ≠ 3`
  (`table1_invalid_row_sixteen_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset

private lemma sub_one_dvd_pow_sub_one' (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow a 1 k

/-! ### Lemma 10 (, `L461–476`): Properties of `U(b, i, N₁)` and Counterexamples -/

section LemmaTen

/-- Two `uSet` classes `U(b, i, k)` and `U(b, j, k)` with distinct `i, j < k` are disjoint
whenever `α` is primitive and `k ∣ Fintype.card FQ - 1`. -/
theorem disjoint_uSet {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {k N b i j : ℕ}
    (hk : k ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) (hi : i < k)
    (hj : j < k) (hne : i ≠ j) :
    Disjoint (uSet Fq FQ N α b i k) (uSet Fq FQ N α b j k) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  exact Finset.disjoint_left.mp (disjoint_cyclotomicClass hα hk hi hj hne)
    (mem_uSet_iff.mp hui).2 (mem_uSet_iff.mp huj).2

/-- **Lemma 10(1) ( (1))**: for `b ≤ k₀`, the `N₁` sets `U(b, i, N₁)` (`i < N₁`)
partition `(Fin b → Fq) \ {0}`. -/
theorem biUnion_uSet_eq_erase_zero {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    (Finset.range (n1Param Fq FQ N)).biUnion (fun i ↦ uSet Fq FQ N α b i (n1Param Fq FQ N)) =
      Finset.univ.erase (0 : Fin b → Fq) := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_uSet_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨_, _, hu0, _⟩
    exact hu0
  · intro hu0
    have hsum0 : ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1 ≠ 0 :=
      fun h0 ↦ hu0 ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk u).mp h0)
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα hN1.2.2.1
    have hmem : ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1 ∈
        (Finset.range (n1Param Fq FQ N)).biUnion (cyclotomicClass FQ (n1Param Fq FQ N) α) := by
      rw [hbi]; exact Finset.mem_erase.mpr ⟨hsum0, Finset.mem_univ _⟩
    obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨i, Finset.mem_range.mp hi, hu0, hci⟩

/-- **Lemma 10(2) ( (2))**: for `b ≤ k₀`, `∑ i < N₁, #U(b, i, N₁) = q^b - 1`. -/
theorem sum_card_uSet_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    ∑ i ∈ Finset.range (n1Param Fq FQ N), (uSet Fq FQ N α b i (n1Param Fq FQ N)).card =
      Fintype.card Fq ^ b - 1 := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hdisj : Set.Pairwise (Finset.range (n1Param Fq FQ N) : Set ℕ)
      (fun i j ↦ Disjoint (uSet Fq FQ N α b i (n1Param Fq FQ N))
        (uSet Fq FQ N α b j (n1Param Fq FQ N))) :=
    fun _ hi _ hj hne ↦
      disjoint_uSet hN1.2.2.1 hα (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
  rw [← Finset.card_biUnion hdisj, biUnion_uSet_eq_erase_zero hN hα hbk,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

private lemma gf2_4_N5_b3_uSet_zero
    (_ : Fintype (GaloisField 2 4)) (_ : DecidableEq (GaloisField 2 4))
    (hQ : Fintype.card (GaloisField 2 4) = 16) {α : (GaloisField 2 4)ˣ}
    (hα : IsPrimitiveElem α) :
    (∑ r : Fin 3, algebraMap (ZMod 2) (GaloisField 2 4) ((![1, 1, 1] : Fin 3 → ZMod 2) r) *
        ((α : GaloisField 2 4) ^ 5) ^ r.1) = 0 ∧
      uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5 =
        Finset.univ \ ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) ∧
      (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5).card = 6 := by
  have hN : 5 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hQ]; norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  set θ : GaloisField 2 4 := (α : GaloisField 2 4) ^ 5
  have hθ_prim : IsPrimitiveRoot θ 3 := by simpa [hQ] using hα.isPrimitiveRoot_pow hN
  have hθ3 : θ ^ 3 = 1 := hθ_prim.pow_eq_one
  have hθ1 : θ ≠ 1 := fun h1 ↦ by
    have hdvd := hθ_prim.dvd_of_pow_eq_one 1 (by simpa using h1)
    omega
  have hpoly : θ ^ 2 + θ + 1 = 0 := by
    have hfac : (θ - 1) * (θ ^ 2 + θ + 1) = 0 := by
      calc (θ - 1) * (θ ^ 2 + θ + 1) = θ ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hθ3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hθ1)
  have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
  have hadd_self : ∀ x : GaloisField 2 4, x + x = 0 := fun x ↦ by
    calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hC0 : ∀ t : ℕ, θ ^ t ∈ cyclotomicClass (GaloisField 2 4) 5 α 0 := fun t ↦ by
    rw [mem_cyclotomicClass_iff hα hN]
    exact ⟨t, by simp [θ, pow_mul]⟩
  have hzero_111 : (∑ r : Fin 3, algebraMap (ZMod 2) (GaloisField 2 4)
      ((![1, 1, 1] : Fin 3 → ZMod 2) r) * θ ^ r.1) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_one, one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one]
    linear_combination hpoly
  have hset : uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5 =
      Finset.univ \ ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)) := by
    ext u
    simp only [mem_uSet_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hu0, hmem⟩
      refine ⟨hu0, fun h111 ↦ ?_⟩
      rw [h111, hzero_111, mem_cyclotomicClass_iff hα hN] at hmem
      rcases hmem with ⟨t, ht⟩
      exact pow_ne_zero _ α.ne_zero ht.symm
    · rintro ⟨hu0, hu111⟩
      refine ⟨hu0, ?_⟩
      have hsum_nz : (∑ r : Fin 3, algebraMap (ZMod 2) (GaloisField 2 4) (u r) * θ ^ r.1) ∈
          ({1, θ, θ ^ 2} : Set (GaloisField 2 4)) := by
        have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases h01 (u 0) with hu_0 | hu_0 <;> rcases h01 (u 1) with hu_1 | hu_1 <;>
          rcases h01 (u 2) with hu_2 | hu_2
        · exact absurd (funext fun r ↦ by fin_cases r <;> assumption) hu0
        · simp [Fin.sum_univ_three, hu_0, hu_1, hu_2]
        · simp [Fin.sum_univ_three, hu_0, hu_1, hu_2]
        · left
          simp only [Fin.sum_univ_three, hu_0, hu_1, hu_2, map_zero, zero_mul, map_one,
            one_mul, Fin.val_one, Fin.val_two, zero_add, pow_one]
          linear_combination hpoly - hadd_self 1
        · simp [Fin.sum_univ_three, hu_0, hu_1, hu_2]
        · right; left
          simp only [Fin.sum_univ_three, hu_0, hu_1, hu_2, map_zero, zero_mul, map_one,
            one_mul, Fin.val_zero, Fin.val_two, pow_zero, add_zero]
          linear_combination hpoly - hadd_self θ
        · right; right
          rw [Set.mem_singleton_iff]
          simp only [Fin.sum_univ_three, hu_0, hu_1, hu_2, map_zero, zero_mul, map_one,
            one_mul, Fin.val_zero, Fin.val_one, pow_zero, pow_one, add_zero]
          linear_combination hpoly - hadd_self (θ ^ 2)
        · exact absurd (funext fun r ↦ by fin_cases r <;> assumption) hu111
      rcases hsum_nz with h | h | h
      · rw [h]; simpa only [pow_zero] using hC0 0
      · rw [h]; simpa only [pow_one] using hC0 1
      · rw [Set.mem_singleton_iff.mp h]; exact hC0 2
  have hne : (0 : Fin 3 → ZMod 2) ≠ ![1, 1, 1] := by decide
  have hpair : ({0, ![1, 1, 1]} : Finset (Fin 3 → ZMod 2)).card = 2 := Finset.card_pair hne
  have hcard6 : (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5).card = 6 := by
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hq, hpair]
    norm_num
  exact ⟨hzero_111, hset, hcard6⟩

private lemma gf2_4_N5_params (_ : Fintype (GaloisField 2 4)) :
    Fintype.card (GaloisField 2 4) = 16 ∧
      5 ∣ Fintype.card (GaloisField 2 4) - 1 ∧
      n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 ∧
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 := by
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hN : 5 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hQ]; norm_num
  have hN1 : n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 := by rw [n1Param_def, hQ, hq]; decide
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 := by
    rw [hQ, hq, qOrderMod_eq_orderOf (by decide : Nat.Coprime 2 ((16 - 1) / 5)), orderOf_eq_iff
      (by norm_num)]
    refine ⟨Units.ext (by decide), fun m hm hpos heq ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    exact absurd (congrArg (fun u : (ZMod 3)ˣ ↦ (u : ZMod 3)) heq) (by decide)
  exact ⟨hQ, hN, hN1, hk0⟩

/-- **Counterexample to unconditioned Lemma 10(1)–(2) ( (1)–(2),
`main.tex:465–466`)**: over `ZMod 2` and `GaloisField 2 4` with `N = 5` and `b = 3`, we have
`5 ∣ 15`, `N₁ = 5`, `k₀ = 2 < 3 = b`, `![1, 1, 1] ≠ 0` is omitted from
`⋃_{i < 5} U(3, i, 5)`, and `∑ i < 5, #U(3, i, 5) = 6 ≠ 7 = 2^3 - 1`. -/
theorem lem7_one_two_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    5 ∣ Fintype.card (GaloisField 2 4) - 1 ∧
      n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 ∧
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 ∧
      (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
        (![1, 1, 1] : Fin 3 → ZMod 2) ≠ 0 ∧
        (![1, 1, 1] : Fin 3 → ZMod 2) ∉ (Finset.range 5).biUnion
          (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5) ∧
        (Finset.range 5).biUnion (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5) ≠
          Finset.univ.erase (0 : Fin 3 → ZMod 2) ∧
        insert (0 : Fin 3 → ZMod 2) ((Finset.range 5).biUnion
          (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5)) ≠ Finset.univ ∧
        ∑ i ∈ Finset.range 5, (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5).card = 6 ∧
        ∑ i ∈ Finset.range 5, (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5).card ≠
          Fintype.card (ZMod 2) ^ 3 - 1 := by
  intro _ _
  obtain ⟨hQ, hN, hN1, hk0⟩ := gf2_4_N5_params _
  refine ⟨hN, hN1, hk0, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · obtain ⟨hzero_111, hset, hcard6⟩ := gf2_4_N5_b3_uSet_zero _ _ hQ hα
    have hne111 : (![1, 1, 1] : Fin 3 → ZMod 2) ≠ 0 := by decide
    have hnot_i : ∀ i : ℕ, (![1, 1, 1] : Fin 3 → ZMod 2) ∉
        uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5 := fun i hmem ↦ by
      have hcl := (mem_uSet_iff.mp hmem).2
      rw [hzero_111, mem_cyclotomicClass_iff hα hN] at hcl
      rcases hcl with ⟨t, ht⟩
      exact pow_ne_zero _ α.ne_zero ht.symm
    have hnot_bi : (![1, 1, 1] : Fin 3 → ZMod 2) ∉ (Finset.range 5).biUnion
        (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5) := fun hmem ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
      exact hnot_i i hi
    have hne_erase : (Finset.range 5).biUnion
        (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5) ≠
        Finset.univ.erase (0 : Fin 3 → ZMod 2) := fun heq ↦
      hnot_bi (heq ▸ Finset.mem_erase.mpr ⟨hne111, Finset.mem_univ _⟩)
    have hne_univ : insert (0 : Fin 3 → ZMod 2) ((Finset.range 5).biUnion
        (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5)) ≠ Finset.univ := fun heq ↦ by
      have hmem : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ insert (0 : Fin 3 → ZMod 2)
          ((Finset.range 5).biUnion (fun i ↦ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5)) := by
        rw [heq]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h0 | hbi
      · exact hne111 h0
      · exact hnot_bi hbi
    have hempty : ∀ i ∈ Finset.range 5, i ≠ 0 →
        uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5 = ∅ := fun i hi hi0 ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hu0 : u ≠ 0 := (mem_uSet_iff.mp hu).1
      have hu111 : u ≠ ![1, 1, 1] := fun heq ↦ hnot_i i (heq ▸ hu)
      have hu_in_0 : u ∈ uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5 := by
        rw [hset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Finset.mem_univ _, hu0, hu111⟩
      exact Finset.disjoint_left.mp
        (disjoint_uSet hN hα (by omega : 0 < 5) (Finset.mem_range.mp hi) hi0.symm) hu_in_0 hu
    have hsum6 : ∑ i ∈ Finset.range 5, (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5).card = 6 := by
      rw [Finset.sum_eq_single 0]
      · exact hcard6
      · intro i hi hi0; rw [hempty i hi hi0, Finset.card_empty]
      · intro h0; exact absurd (Finset.mem_range.mpr (by norm_num)) h0
    have hne7 : ∑ i ∈ Finset.range 5, (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 i 5).card ≠
        Fintype.card (ZMod 2) ^ 3 - 1 := by
      rw [hsum6, ZMod.card]; norm_num
    exact ⟨hne111, hnot_bi, hne_erase, hne_univ, hsum6, hne7⟩

/-- **Lemma 10(3) ( (3), part 1)**: `U(1, 0, N₁) = (Fin 1 → Fq) \ {0}`. -/
theorem uSet_one_zero {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α) :
    uSet Fq FQ N α 1 0 (n1Param Fq FQ N) = Finset.univ.erase (0 : Fin 1 → Fq) := by
  ext u
  simp only [mem_uSet_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · exact fun ⟨hu, _⟩ ↦ hu
  · intro hu
    refine ⟨hu, ?_⟩
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (funext fun r ↦ by fin_cases r; exact h0)
    simpa using algebraMap_mem_cyclotomicClass_zero (Fq := Fq) (FQ := FQ) hN hα hu0

/-- **Lemma 10(3) ( (3), part 2)**: `U(1, j, N₁) = ∅` for all `0 < j < N₁`. -/
theorem uSet_one_ne_zero {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N j : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hj0 : 0 < j) (hjN : j < n1Param Fq FQ N) :
    uSet Fq FQ N α 1 j (n1Param Fq FQ N) = ∅ := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hu0 : u ∈ uSet Fq FQ N α 1 0 (n1Param Fq FQ N) := by
    rw [uSet_one_zero hN hα, Finset.mem_erase]
    exact ⟨(mem_uSet_iff.mp hu).1, Finset.mem_univ _⟩
  exact Finset.disjoint_left.mp (disjoint_uSet hN1.2.2.1 hα hN1.2.2.2 hjN hj0.ne) hu0 hu

/-- **Sharp general Lemma 10(4)**: `#U(k₀, i, N₁) = (Q - 1) / N₁` when
`(Q - 1) / (q ^ k₀ - 1) ∣ i`, and `0` otherwise. -/
theorem card_uSet_qOrderMod_general {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N i : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let k0 := qOrderMod q ((Q - 1) / N)
    let N₁ := n1Param Fq FQ N
    (uSet Fq FQ N α k0 i N₁).card =
      if (Q - 1) / (q ^ k0 - 1) ∣ i then (Q - 1) / N₁ else 0 := by
  classical
  intro q Q k0 N₁
  set θ : FQ := (α : FQ) ^ N
  set d := (Q - 1) / (q ^ k0 - 1)
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hk0_pos : 0 < k0 := qOrderMod_pos Fq FQ hN
  have hk0_dvd_m : k0 ∣ Module.finrank Fq FQ := qOrderMod_dvd_finrank Fq FQ hN
  obtain ⟨hcardQ, _⟩ := card_eq_pow_finrank Fq FQ
  have hqk0_gt : 1 < q ^ k0 := Nat.one_lt_pow hk0_pos.ne' Fintype.one_lt_card
  have hqk0_dvd : q ^ k0 - 1 ∣ Q - 1 := by
    change q ^ k0 - 1 ∣ Fintype.card FQ - 1
    rw [hcardQ]
    obtain ⟨t, ht⟩ := hk0_dvd_m
    rw [ht, pow_mul]
    exact sub_one_dvd_pow_sub_one' (q ^ k0) t
  have hQ1_eq : d * (q ^ k0 - 1) = Q - 1 := Nat.div_mul_cancel hqk0_dvd
  have hd_dvd_N1 : d ∣ N₁ := geom_div_dvd_n1Param Fq FQ hN
  have hd_dvd_Q1 : d ∣ Q - 1 := dvd_trans hd_dvd_N1 hN1.2.2.1
  have hd_pos : 0 < d := (pos_of_dvd_card_sub_one hd_dvd_Q1).1
  let K := IntermediateField.adjoin Fq ({θ} : Set FQ)
  have hθK : θ ∈ K := IntermediateField.subset_adjoin Fq _ rfl
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ k0 := by
    obtain ⟨hK, _⟩ := card_eq_pow_finrank Fq K
    rw [hK, finrank_adjoin_pow_eq_qOrderMod hα hN]
  let f : (Fin k0 → Fq) → FQ := fun u ↦ ∑ r : Fin k0, algebraMap Fq FQ (u r) * θ ^ r.1
  have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦ by
    have hsub : f (u₁ - u₂) = 0 := by
      simp only [f, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hu
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα le_rfl (u₁ - u₂)).mp hsub)
  have hf_memK : ∀ u : Fin k0 → Fq, f u ∈ K := fun u ↦
    K.sum_mem fun r _ ↦ K.mul_mem (K.algebraMap_mem _) (pow_mem hθK (r : ℕ))
  have hK_mem : ∀ x : FQ, x ∈ (K : Set FQ) ↔ ∃ u : Fin k0 → Fq, f u = x := by
    intro x
    constructor
    · intro hxK
      have hcard_img : ((Finset.univ : Finset (Fin k0 → Fq)).image
          (fun u ↦ (⟨f u, hf_memK u⟩ : K))).card = Fintype.card K := by
        rw [Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ hf_inj (congrArg Subtype.val h)),
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardK]
      have himg_univ : (Finset.univ : Finset (Fin k0 → Fq)).image
          (fun u ↦ (⟨f u, hf_memK u⟩ : K)) = Finset.univ :=
        Finset.eq_univ_of_card _ hcard_img
      have hx_img : (⟨x, hxK⟩ : K) ∈ (Finset.univ : Finset (Fin k0 → Fq)).image
          (fun u ↦ (⟨f u, hf_memK u⟩ : K)) := by
        rw [himg_univ]; exact Finset.mem_univ _
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx_img
      exact ⟨u, congrArg Subtype.val hu⟩
    · rintro ⟨u, rfl⟩; exact hf_memK u
  have hK_pow : ∀ x : FQ, x ≠ 0 → (x ∈ (K : Set FQ) ↔ ∃ s : ℕ, x = (α : FQ) ^ (d * s)) := by
    intro x hx0
    constructor
    · intro hxK
      let ux : Kˣ := Units.mk0 ⟨x, hxK⟩ (Subtype.coe_ne_coe.mp hx0)
      have hpow_ux : ux ^ (q ^ k0 - 1) = 1 := by
        rw [show q ^ k0 - 1 = Fintype.card Kˣ by rw [Fintype.card_units, hcardK]]
        exact pow_card_eq_one
      have hpow_x : x ^ (q ^ k0 - 1) = 1 := by
        simpa [ux, Units.val_pow_eq_pow_val] using congrArg (fun u : Kˣ ↦ (u : K).1) hpow_ux
      obtain ⟨t, _, ht⟩ := hα.exists_pow_eq (Units.mk0 x hx0)
      have ht_x : (α : FQ) ^ t = x := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht
      have hdvd_t : Q - 1 ∣ t * (q ^ k0 - 1) := by
        rw [← hα.orderOf_eq]
        exact orderOf_dvd_of_pow_eq_one (Units.ext (by
          simpa [Units.val_pow_eq_pow_val, pow_mul, ht_x] using hpow_x))
      rw [← hQ1_eq] at hdvd_t
      obtain ⟨s, hs⟩ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < q ^ k0 - 1) hdvd_t
      exact ⟨s, by rw [← ht_x, hs]⟩
    · rintro ⟨s, rfl⟩
      have hord_d : orderOf (α ^ d) = q ^ k0 - 1 := by
        rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hd_dvd_Q1, ← hQ1_eq,
          Nat.mul_div_cancel_left _ hd_pos]
      have hK_units_card : Fintype.card (Subgroup.zpowers (α ^ d)) = q ^ k0 - 1 := by
        rw [Fintype.card_eq_nat_card, Nat.card_zpowers, hord_d]
      have hK_sub : ∀ y : FQˣ, (y : FQ) ∈ K → y ∈ Subgroup.zpowers (α ^ d) := by
        intro y hyK
        let uy : Kˣ := Units.mk0 ⟨(y : FQ), hyK⟩ (Subtype.coe_ne_coe.mp y.ne_zero)
        have hpow_uy : uy ^ (q ^ k0 - 1) = 1 := by
          rw [show q ^ k0 - 1 = Fintype.card Kˣ by rw [Fintype.card_units, hcardK]]
          exact pow_card_eq_one
        obtain ⟨t, _, ht⟩ := hα.exists_pow_eq y
        have hpow_y : (α : FQ) ^ (t * (q ^ k0 - 1)) = 1 := by
          rw [pow_mul, ← Units.val_pow_eq_pow_val, ht]
          simpa [uy, Units.val_pow_eq_pow_val] using congrArg (fun u : Kˣ ↦ (u : K).1) hpow_uy
        have hdvd_t : d * (q ^ k0 - 1) ∣ t * (q ^ k0 - 1) := by
          rw [hQ1_eq, ← hα.orderOf_eq]
          exact orderOf_dvd_of_pow_eq_one
            (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hpow_y))
        obtain ⟨s', hs'⟩ := Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < q ^ k0 - 1) hdvd_t
        refine ⟨(s' : ℤ), ?_⟩
        dsimp only
        rw [zpow_natCast, ← pow_mul, ← hs', ht]
      let Ksub : Subgroup FQˣ :=
        { carrier := {y : FQˣ | (y : FQ) ∈ K}
          mul_mem' := fun ha hb ↦ K.mul_mem ha hb
          one_mem' := K.one_mem
          inv_mem' := fun ha ↦ by simpa using K.inv_mem ha }
      have hle_K : (Ksub : Set FQˣ) ⊆ Subgroup.zpowers (α ^ d) := fun y hy ↦ hK_sub y hy
      have hcard_Ksub : Fintype.card Ksub = q ^ k0 - 1 := by
        have hbij : Kˣ ≃ Ksub :=
          { toFun := fun u ↦ ⟨Units.map K.subtype.toMonoidHom u, u.1.2⟩
            invFun := fun u ↦ Units.mk0 ⟨(u.1 : FQ), u.2⟩ (Subtype.coe_ne_coe.mp u.1.ne_zero)
            left_inv := fun _ ↦ Units.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
        rw [← Fintype.card_congr hbij, Fintype.card_units, hcardK]
      have h_eq : Ksub = Subgroup.zpowers (α ^ d) := by
        refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle_K ?_ (Set.toFinite _))
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        change Nat.card (Subgroup.zpowers (α ^ d)) ≤ Nat.card Ksub
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hK_units_card, hcard_Ksub]
      have hpow_in : α ^ (d * s) ∈ Ksub := by
        rw [h_eq, pow_mul]
        exact ⟨(s : ℤ), by simp⟩
      exact hpow_in
  have hu_card : (uSet Fq FQ N α k0 i N₁).card =
      ((cyclotomicClass FQ N₁ α i).filter (fun x ↦ x ∈ K)).card := by
    refine Finset.card_bij (fun u _ ↦ f u) ?_ (fun _ _ _ _ h ↦ hf_inj h) ?_
    · intro u hu
      rw [mem_uSet_iff] at hu
      exact Finset.mem_filter.mpr ⟨hu.2, hf_memK u⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨u, rfl⟩ := (hK_mem x).mp hx.2
      have hu0 : u ≠ 0 := by
        rintro rfl
        have h0 : (0 : FQ) ∈ cyclotomicClass FQ N₁ α i := by simpa [f] using hx.1
        rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at h0
        rcases h0 with ⟨t, ht⟩
        exact pow_ne_zero _ α.ne_zero ht.symm
      exact ⟨u, mem_uSet_iff.mpr ⟨hu0, hx.1⟩, rfl⟩
  rw [hu_card]
  split_ifs with hdi
  · have hfilt : (cyclotomicClass FQ N₁ α i).filter (fun x ↦ x ∈ K) =
        cyclotomicClass FQ N₁ α i := by
      rw [Finset.filter_eq_self]
      intro x hx
      rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hx
      rcases hx with ⟨t, rfl⟩
      have hx0 : (α : FQ) ^ (i + N₁ * t) ≠ 0 := pow_ne_zero _ α.ne_zero
      refine (hK_pow _ hx0).mpr ?_
      obtain ⟨a, ha⟩ := hdi
      obtain ⟨b', hb'⟩ := hd_dvd_N1
      refine ⟨a + b' * t, ?_⟩
      congr 1
      rw [ha, hb']
      ring
    rw [hfilt, card_cyclotomicClass hα hN1.2.2.1]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxK
    rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hx
    rcases hx with ⟨t, rfl⟩
    have hx0 : (α : FQ) ^ (i + N₁ * t) ≠ 0 := pow_ne_zero _ α.ne_zero
    obtain ⟨s, hs⟩ := (hK_pow _ hx0).mp hxK
    have hmod : i + N₁ * t ≡ d * s [MOD orderOf α] :=
      pow_eq_pow_iff_modEq.mp (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hs))
    rw [hα.orderOf_eq] at hmod
    have hmod_d : i + N₁ * t ≡ d * s [MOD d] := hmod.of_dvd hd_dvd_Q1
    have hd_i : d ∣ i := by
      have hrem := hmod_d
      rw [Nat.ModEq, Nat.mul_mod_right] at hrem
      have hi_mod : (i + N₁ * t) % d = i % d := by
        obtain ⟨b', hb'⟩ := hd_dvd_N1
        rw [hb', mul_assoc, Nat.add_mul_mod_self_left]
      rw [hi_mod] at hrem
      exact Nat.dvd_of_mod_eq_zero hrem
    exact hdi hd_i

/-- **Repaired Lemma 10(4) ( (4))**: when `k₀ = m`, `N₁ ∣ q ^ k₀ - 1` and
`#U(k₀, i, N₁) = (q ^ k₀ - 1) / N₁` for every `i`. -/
theorem card_uSet_qOrderMod {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    {α : FQˣ} (hα : IsPrimitiveElem α) (i : ℕ) :
    let q := Fintype.card Fq
    let k0 := qOrderMod q ((Fintype.card FQ - 1) / N)
    let N₁ := n1Param Fq FQ N
    N₁ ∣ q ^ k0 - 1 ∧ (uSet Fq FQ N α k0 i N₁).card = (q ^ k0 - 1) / N₁ := by
  intro q k0 N₁
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hQ_eq : Fintype.card FQ = q ^ k0 := by rw [hcard, ← hk0]
  have hN1_dvd : N₁ ∣ q ^ k0 - 1 := by
    rw [← hQ_eq]
    exact (n1Param_dvd_and_pos Fq FQ hN).2.2.1
  refine ⟨hN1_dvd, ?_⟩
  have hgen := card_uSet_qOrderMod_general (Fq := Fq) (FQ := FQ) hN hα (i := i)
  dsimp at hgen
  rw [← hQ_eq, Nat.div_self (Nat.sub_pos_of_lt Fintype.one_lt_card),
    ite_eq_left_iff.mpr (fun h ↦ absurd (one_dvd i) h)] at hgen
  dsimp only [q, k0, N₁]
  rw [← hQ_eq]
  exact hgen

/-- **Counterexample to unconditioned Lemma 10(4) ( (4), `main.tex:468`)**: over
`ZMod 2` and `GaloisField 2 4` with `N = 5`, `k₀ = 2 < 4 = m`, `N₁ = 5`, `¬ 5 ∣ 2^2 - 1`, and
`#U(2, 0, 5) = 3 ≠ 0 = (2^2 - 1) / 5` (and `(3 : ℚ) ≠ (2^2 - 1 : ℚ) / 5`). -/
theorem lem7_four_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 ∧
      n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 ∧
      ¬ (5 ∣ 2 ^ 2 - 1) ∧
      (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
        (uSet (ZMod 2) (GaloisField 2 4) 5 α 2 0 5).card = 3 ∧
        ((uSet (ZMod 2) (GaloisField 2 4) 5 α 2 0 5).card : ℚ) ≠ ((2 ^ 2 - 1 : ℚ) / 5) := by
  intro _ _
  obtain ⟨hQ, hN, hN1, hk0⟩ := gf2_4_N5_params _
  refine ⟨hk0, hN1, by decide, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have hgen := card_uSet_qOrderMod_general (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα (i := 0)
    dsimp at hgen
    rw [hk0, hN1, hQ] at hgen
    norm_num at hgen
    exact ⟨hgen, by rw [hgen]; norm_num⟩

/-- **Lemma 10(5), lower bound ( (5))**: `b * (q - 1) ≤ #U(b, 0, N₁)`
unconditionally for all `b`. -/
theorem card_uSet_zero_ge {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α) :
    b * (Fintype.card Fq - 1) ≤ (uSet Fq FQ N α b 0 (n1Param Fq FQ N)).card := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  let f : Fin b × Fqˣ → (Fin b → Fq) := fun p ↦ Pi.single p.1 (p.2 : Fq)
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h
    have hval := congrFun h j₁
    dsimp [f] at hval
    rw [Pi.single_eq_same] at hval
    have hj : j₁ = j₂ := by
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hval
      exact a₁.ne_zero hval
    subst hj
    rw [Pi.single_eq_same] at hval
    exact Prod.ext rfl (Units.ext hval)
  have hf_mem : ∀ p : Fin b × Fqˣ, f p ∈ uSet Fq FQ N α b 0 (n1Param Fq FQ N) := by
    rintro ⟨j, a⟩
    rw [mem_uSet_iff]
    refine ⟨fun h0 ↦ a.ne_zero (by simpa [f] using congrFun h0 j), ?_⟩
    have hsum : ∑ r : Fin b, algebraMap Fq FQ (f (j, a) r) * ((α : FQ) ^ N) ^ r.1 =
        algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ j.1 := by
      rw [Finset.sum_eq_single j]
      · simp [f]
      · intro r _ hr; simp [f, Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum]
    simpa only [zero_add] using cyclotomicClass_mul_mem hα hN1.2.2.1
      (algebraMap_mem_cyclotomicClass_zero hN hα a.ne_zero)
      (pow_mem_cyclotomicClass_zero hN hα j.1)
  calc b * (Fintype.card Fq - 1)
      = Fintype.card (Fin b × Fqˣ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
    _ = ((Finset.univ : Finset (Fin b × Fqˣ)).image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    _ ≤ (uSet Fq FQ N α b 0 (n1Param Fq FQ N)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun p _ ↦ hf_mem p)

/-- **Lemma 10(5), upper bound ( (5))**: when `b ≤ k₀`,
`#U(b, i, N₁) ≤ (Q - 1) / N₁`. -/
theorem card_uSet_le {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b i : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    (uSet Fq FQ N α b i (n1Param Fq FQ N)).card ≤ (Fintype.card FQ - 1) / n1Param Fq FQ N := by
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  let g : (Fin b → Fq) → FQ := fun u ↦ ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1
  have hg_inj : Function.Injective g := fun u₁ u₂ h ↦ by
    have h0 : g (u₁ - u₂) = 0 := by
      simp only [g, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact h
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk (u₁ - u₂)).mp h0)
  calc (uSet Fq FQ N α b i (n1Param Fq FQ N)).card
      = ((uSet Fq FQ N α b i (n1Param Fq FQ N)).image g).card :=
        (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ (cyclotomicClass FQ (n1Param Fq FQ N) α i).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun u hu ↦ (mem_uSet_iff.mp hu).2)
    _ = (Fintype.card FQ - 1) / n1Param Fq FQ N := card_cyclotomicClass hα hN1.2.2.1 i

/-- **Lemma 10(5), exact equality ( (5))**: when `b ≤ k₀`,
`b ∣ (Q - 1) / (q - 1)`, and `N₁ = (Q - 1) / ((q - 1) * b)`, `#U(b, 0, N₁) = b * (q - 1)`. -/
theorem card_uSet_zero_eq_of_n1Param {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N))
    (hb_dvd : b ∣ (Fintype.card FQ - 1) / (Fintype.card Fq - 1))
    (hN1 : n1Param Fq FQ N = (Fintype.card FQ - 1) / ((Fintype.card Fq - 1) * b)) :
    (uSet Fq FQ N α b 0 (n1Param Fq FQ N)).card = b * (Fintype.card Fq - 1) := by
  have hdvd_q : Fintype.card Fq - 1 ∣ Fintype.card FQ - 1 := by
    obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
    rw [hcard]
    exact sub_one_dvd_pow_sub_one' _ _
  have hdvd_qb : (Fintype.card Fq - 1) * b ∣ Fintype.card FQ - 1 := by
    obtain ⟨c, hc⟩ := hb_dvd
    have hmul : Fintype.card FQ - 1 = (Fintype.card Fq - 1) * (b * c) := by
      calc Fintype.card FQ - 1
          = (Fintype.card Fq - 1) * ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) :=
            (Nat.mul_div_cancel' hdvd_q).symm
        _ = (Fintype.card Fq - 1) * (b * c) := by rw [hc]
    exact ⟨c, by rw [hmul]; ring⟩
  have hN1_pos : 0 < n1Param Fq FQ N := (n1Param_dvd_and_pos Fq FQ hN).2.2.2
  have hdiv : (Fintype.card FQ - 1) / n1Param Fq FQ N = b * (Fintype.card Fq - 1) := by
    have hmul : n1Param Fq FQ N * ((Fintype.card Fq - 1) * b) = Fintype.card FQ - 1 := by
      rw [hN1]
      exact Nat.div_mul_cancel hdvd_qb
    rw [← hmul, Nat.mul_div_cancel_left _ hN1_pos, mul_comm]
  exact le_antisymm (hdiv ▸ card_uSet_le hN hα hbk) (card_uSet_zero_ge hN hα)

/-- **Repaired Lemma 10(6), inclusion ( (6))**: embedding `u ↦ Fin.snoc u 0` maps
`U(b, j, N₁)` injectively into `U(b + 1, j, N₁)` (replacing `N₂` by `N₁` and strict `⊂` by `⊆`).
-/
theorem uSet_embed_subset {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ} (α : FQˣ) (b j k : ℕ) :
    (uSet Fq FQ N α b j k).image (fun u : Fin b → Fq ↦ (Fin.snoc u (0 : Fq) : Fin (b + 1) → Fq))
        ⊆ uSet Fq FQ N α (b + 1) j k ∧
      Function.Injective (fun u : Fin b → Fq ↦ (Fin.snoc u (0 : Fq) : Fin (b + 1) → Fq)) ∧
      (uSet Fq FQ N α b j k).card ≤ (uSet Fq FQ N α (b + 1) j k).card := by
  have hinj :
      Function.Injective (fun u : Fin b → Fq ↦ (Fin.snoc u (0 : Fq) : Fin (b + 1) → Fq)) := by
    intro u₁ u₂ h
    ext r
    have hr := congrFun h r.castSucc
    simpa only [Fin.snoc_castSucc] using hr
  have hsub :
      (uSet Fq FQ N α b j k).image
          (fun u : Fin b → Fq ↦ (Fin.snoc u (0 : Fq) : Fin (b + 1) → Fq)) ⊆
        uSet Fq FQ N α (b + 1) j k := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_uSet_iff] at hu ⊢
    refine ⟨fun h0 ↦ hu.1 (funext fun r ↦ by
      simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun h0 r.castSucc), ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_mul, add_zero]
    exact hu.2
  refine ⟨hsub, hinj, ?_⟩
  rw [← Finset.card_image_of_injective (uSet Fq FQ N α b j k) hinj]
  exact Finset.card_le_card hsub

/-- **Repaired Lemma 10(6), bijection ( (6))**: when `k₀ = m`,
`u ↦ ∑ r, u_r θ^r` restricts to a bijection from `U(k₀, j, N₁)` onto `C_j^{(N₁, Q)}`. -/
theorem uSet_qOrderMod_bij_cyclotomicClass {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ}
    (hN : N ∣ Fintype.card FQ - 1)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    {α : FQˣ} (hα : IsPrimitiveElem α) (j : ℕ) :
    Set.BijOn
      (fun u : Fin (qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) → Fq ↦
        ∑ r, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1)
      (uSet Fq FQ N α (qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) j
        (n1Param Fq FQ N) : Set _)
      (cyclotomicClass FQ (n1Param Fq FQ N) α j : Set FQ) := by
  set k0 := qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)
  set N₁ := n1Param Fq FQ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  let f : (Fin k0 → Fq) → FQ :=
    fun u ↦ ∑ r : Fin k0, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1
  have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦ by
    have hsub : f (u₁ - u₂) = 0 := by
      simp only [f, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hu
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα le_rfl (u₁ - u₂)).mp hsub)
  have hf_surj : Function.Surjective f := by
    have hcard_eq : Fintype.card (Fin k0 → Fq) = Fintype.card FQ := by
      obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
      rw [Fintype.card_fun, Fintype.card_fin, hcard, ← hk0]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  refine ⟨fun u hu ↦ ?_, fun u₁ _ u₂ _ h ↦ hf_inj h, fun x hx ↦ ?_⟩
  · exact (mem_uSet_iff.mp hu).2
  · obtain ⟨u, rfl⟩ := hf_surj x
    have hu0 : u ≠ 0 := by
      rintro rfl
      have h0 : (0 : FQ) ∈ cyclotomicClass FQ N₁ α j := by simpa [f] using hx
      rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at h0
      rcases h0 with ⟨t, ht⟩
      exact pow_ne_zero _ α.ne_zero ht.symm
    exact ⟨u, Finset.mem_coe.mpr (mem_uSet_iff.mpr ⟨hu0, hx⟩), rfl⟩

/-- **Counterexample to strict inclusion `⊂` in Lemma 10(6) ( (6), `L472–473`)**:
over `ZMod 2` and `GaloisField 2 4` with `N = 5` (`N₁ = 5`), for `j = 1`, both `U(1, 1, 5)` and
`U(2, 1, 5)` are empty, so the embedding image equals `U(2, 1, 5)`. -/
theorem uSet_embed_strict_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 ∧
      (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
        uSet (ZMod 2) (GaloisField 2 4) 5 α 1 1 5 = ∅ ∧
        uSet (ZMod 2) (GaloisField 2 4) 5 α 2 1 5 = ∅ ∧
        (uSet (ZMod 2) (GaloisField 2 4) 5 α 1 1 5).image
          (fun u ↦ Fin.snoc u (0 : ZMod 2)) = uSet (ZMod 2) (GaloisField 2 4) 5 α 2 1 5 := by
  intro _ _
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨hQ, hN, hN1, hk0⟩ := gf2_4_N5_params _
  refine ⟨hN1, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have h1 := uSet_one_ne_zero (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα
      (by norm_num : 0 < 1) (by rw [hN1]; norm_num)
    rw [hN1] at h1
    have h2_card :=
      card_uSet_qOrderMod_general (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα (i := 1)
    dsimp at h2_card
    rw [hk0, hN1, hQ, hq] at h2_card
    norm_num at h2_card
    have h2 : uSet (ZMod 2) (GaloisField 2 4) 5 α 2 1 5 = ∅ := h2_card
    exact ⟨h1, h2, by simp [h1, h2]⟩

/-- **Counterexample to strict inclusion `⊂` in Lemma 10(6) even when `k₀ = m`**: over `ZMod 2`
and `GaloisField 2 4` with `N = 3`, we have `k₀ = 4 = m` and `N₁ = 3`, yet `#U(2, 0, 3) ≥ 2` and
`∑ j < 3, #U(2, j, 3) = 3`, so some `j ∈ {1, 2}` has `U(1, j, 3) = U(2, j, 3) = ∅`. -/
theorem uSet_embed_strict_counterexample_of_qOrderMod_eq_finrank :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 3) =
        Module.finrank (ZMod 2) (GaloisField 2 4) ∧
      n1Param (ZMod 2) (GaloisField 2 4) 3 = 3 ∧
      (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
        ∃ j : ℕ, 0 < j ∧ j < 3 ∧
          uSet (ZMod 2) (GaloisField 2 4) 3 α 1 j 3 = ∅ ∧
          uSet (ZMod 2) (GaloisField 2 4) 3 α 2 j 3 = ∅ ∧
          (uSet (ZMod 2) (GaloisField 2 4) 3 α 1 j 3).image
            (fun u ↦ Fin.snoc u (0 : ZMod 2)) = uSet (ZMod 2) (GaloisField 2 4) 3 α 2 j 3 := by
  intro _ _
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by norm_num)
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 3) = 4 := by
    rw [hQ, hq, qOrderMod_eq_orderOf (by decide : Nat.Coprime 2 ((16 - 1) / 3)), orderOf_eq_iff
      (by norm_num)]
    refine ⟨Units.ext (by decide), fun m hm_lt hpos heq ↦ ?_⟩
    have hval := congrArg (fun u : (ZMod 5)ˣ ↦ (u : ZMod 5)) heq
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl <;> exact absurd hval (by decide)
  have hN : 3 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hQ]; norm_num
  have hN1 : n1Param (ZMod 2) (GaloisField 2 4) 3 = 3 := by rw [n1Param_def, hQ, hq]; decide
  refine ⟨hk0.trans hm.symm, hN1, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have hsum := sum_card_uSet_eq (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα
      (by rw [hk0]; norm_num : 2 ≤ _)
    have hge0 := card_uSet_zero_ge (Fq := ZMod 2) (FQ := GaloisField 2 4) (b := 2) hN hα
    rw [hN1, hq] at hsum hge0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      at hsum
    have h0_or : (uSet (ZMod 2) (GaloisField 2 4) 3 α 2 1 3).card = 0 ∨
        (uSet (ZMod 2) (GaloisField 2 4) 3 α 2 2 3).card = 0 := by omega
    rcases h0_or with h1 | h2
    · have h1' := uSet_one_ne_zero (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα
        (by norm_num : 0 < 1) (by rw [hN1]; norm_num)
      rw [hN1] at h1'
      have h2' := Finset.card_eq_zero.mp h1
      exact ⟨1, by norm_num, by norm_num, h1', h2', by simp [h1', h2']⟩
    · have h1' := uSet_one_ne_zero (Fq := ZMod 2) (FQ := GaloisField 2 4) hN hα
        (by norm_num : 0 < 2) (by rw [hN1]; norm_num)
      rw [hN1] at h1'
      have h2' := Finset.card_eq_zero.mp h2
      exact ⟨2, by norm_num, by norm_num, h1', h2', by simp [h1', h2']⟩

end LemmaTen

/-! ### Example 11 / Table 1 (`main.tex:496–525`): Valid Rows, Typo Note, and Invalid Rows -/

section TableOne

private lemma qOrderMod_eq_of_spec {q n k : ℕ} (hcop : Nat.Coprime q n) (hk : 0 < k)
    (h1 : q ^ k % n = 1 % n) (hlt : ∀ m : ℕ, 0 < m → m < k → q ^ m % n ≠ 1 % n) :
    qOrderMod q n = k := by
  rw [qOrderMod_eq_orderOf hcop, orderOf_eq_iff hk]
  refine ⟨Units.ext ?_, fun m hm hpos heq ↦ hlt m hpos hm ?_⟩
  · simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    exact h1
  · have hv := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) heq
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hv
    exact hv

private lemma table1_valid_row_spec {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {q Q b N k0 val : ℕ}
    (hq : Fintype.card Fq = q) (hQ : Fintype.card FQ = Q) (hN : N ∣ Q - 1)
    (hb_dvd : b ∣ (Q - 1) / (q - 1)) (hN1_val : N = (Q - 1) / ((q - 1) * b))
    (hk0 : qOrderMod q ((Q - 1) / N) = k0) (hbk : b ≤ k0) (hval : b * (q - 1) = val)
    {α : FQˣ} (hα : IsPrimitiveElem α) :
    b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) ∧
      n1Param Fq FQ N = N ∧
      (uSet Fq FQ N α b 0 (n1Param Fq FQ N)).card = val := by
  have hN_FQ : N ∣ Fintype.card FQ - 1 := by rwa [hQ]
  have hbk' : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by
    rwa [hq, hQ, hk0]
  have hdiv_sub : (Fintype.card FQ - 1) / (Fintype.card Fq - 1) = N * b := by
    rw [hQ, hq]
    have hq_gt : 1 < q := by rw [← hq]; exact Fintype.one_lt_card
    have hdvd_q : q - 1 ∣ Q - 1 := by
      obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
      rw [← hQ, ← hq, hcard]
      exact sub_one_dvd_pow_sub_one' _ _
    have hdvd_qb : (q - 1) * b ∣ Q - 1 := by
      obtain ⟨c, hc⟩ := hb_dvd
      have hmul : Q - 1 = (q - 1) * (b * c) := by
        rw [← hc, Nat.mul_div_cancel' hdvd_q]
      exact ⟨c, by rw [hmul]; ring⟩
    have hNb : N * b = (Q - 1) / (q - 1) := by
      have h1 : (q - 1) * (N * b) = Q - 1 := by
        rw [show (q - 1) * (N * b) = N * ((q - 1) * b) by ring, hN1_val]
        exact Nat.div_mul_cancel hdvd_qb
      rw [← h1, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hq_gt)]
    exact hNb.symm
  have hN1 : n1Param Fq FQ N = N := by
    rw [n1Param_def, hdiv_sub]
    exact Nat.gcd_eq_right (dvd_mul_right N b)
  have hN1_eq : n1Param Fq FQ N = (Fintype.card FQ - 1) / ((Fintype.card Fq - 1) * b) := by
    rwa [hN1, hQ, hq]
  have hcard := card_uSet_zero_eq_of_n1Param hN_FQ hα hbk' (by rwa [hQ, hq]) hN1_eq
  rw [hq, hval] at hcard
  exact ⟨hbk', hN1, hcard⟩

/-- **Example 11 / Table 1 (`main.tex:496–525`), the 4 valid rows (`b ≤ k₀`)**: verifies
`(4^6, 4, 3, 455) ↦ 9`, `(3^4, 3, 2, 20) ↦ 4`, `(3^6, 3, 2, 182) ↦ 4`, and
`(3^8, 3, 2, 1640) ↦ 4` (noting `L497` contains the typo `N₁ = (Q - 1)/(q - 1)` in place of
`(Q - 1)/((q - 1) b)`). -/
theorem table1_valid_rows :
    let _ := Fintype.ofFinite (GaloisField 2 12)
    let _ := Classical.decEq (GaloisField 2 12)
    let Fq4 := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 12) 2
    let _ := Fintype.ofFinite Fq4
    let _ := Classical.decEq Fq4
    let _ := Fintype.ofFinite (GaloisField 3 4)
    let _ := Classical.decEq (GaloisField 3 4)
    let _ := Fintype.ofFinite (GaloisField 3 6)
    let _ := Classical.decEq (GaloisField 3 6)
    let _ := Fintype.ofFinite (GaloisField 3 8)
    let _ := Classical.decEq (GaloisField 3 8)
    (Fintype.card Fq4 = 4 ∧ Fintype.card (GaloisField 2 12) = 4 ^ 6 ∧
      (∃ α : (GaloisField 2 12)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 12)ˣ, IsPrimitiveElem α →
        3 ≤ qOrderMod (Fintype.card Fq4) ((Fintype.card (GaloisField 2 12) - 1) / 455) ∧
        n1Param Fq4 (GaloisField 2 12) 455 = 455 ∧
        (uSet Fq4 (GaloisField 2 12) 455 α 3 0 (n1Param Fq4 (GaloisField 2 12) 455)).card = 9) ∧
    (Fintype.card (ZMod 3) = 3 ∧ Fintype.card (GaloisField 3 4) = 3 ^ 4 ∧
      (∃ α : (GaloisField 3 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 4)ˣ, IsPrimitiveElem α →
        2 ≤ qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 4) - 1) / 20) ∧
        n1Param (ZMod 3) (GaloisField 3 4) 20 = 20 ∧
        (uSet (ZMod 3) (GaloisField 3 4) 20 α 2 0
          (n1Param (ZMod 3) (GaloisField 3 4) 20)).card = 4) ∧
    (Fintype.card (ZMod 3) = 3 ∧ Fintype.card (GaloisField 3 6) = 3 ^ 6 ∧
      (∃ α : (GaloisField 3 6)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 6)ˣ, IsPrimitiveElem α →
        2 ≤ qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 6) - 1) / 182) ∧
        n1Param (ZMod 3) (GaloisField 3 6) 182 = 182 ∧
        (uSet (ZMod 3) (GaloisField 3 6) 182 α 2 0
          (n1Param (ZMod 3) (GaloisField 3 6) 182)).card = 4) ∧
    (Fintype.card (ZMod 3) = 3 ∧ Fintype.card (GaloisField 3 8) = 3 ^ 8 ∧
      (∃ α : (GaloisField 3 8)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 8)ˣ, IsPrimitiveElem α →
        2 ≤ qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 8) - 1) / 1640) ∧
        n1Param (ZMod 3) (GaloisField 3 8) 1640 = 1640 ∧
        (uSet (ZMod 3) (GaloisField 3 8) 1640 α 2 0
          (n1Param (ZMod 3) (GaloisField 3 8) 1640)).card = 4) := by
  intro _ _ Fq4 _ _ _ _ _ _ _ _
  have hq4 : Fintype.card Fq4 = 4 := by
    have hfin : Module.finrank (ZMod 2) (GaloisField 2 12) = 12 :=
      GaloisField.finrank 2 (by norm_num)
    rw [← Nat.card_eq_fintype_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (by rw [hfin]; decide), Nat.card_zmod]
    norm_num
  have hQ4 : Fintype.card (GaloisField 2 12) = 4 ^ 6 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 12 (by norm_num)]
    norm_num
  have hQ34 : Fintype.card (GaloisField 3 4) = 3 ^ 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 4 (by norm_num)]
  have hQ36 : Fintype.card (GaloisField 3 6) = 3 ^ 6 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 6 (by norm_num)]
  have hQ38 : Fintype.card (GaloisField 3 8) = 3 ^ 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 8 (by norm_num)]
  have hq3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hk_4_9 : qOrderMod 4 ((4 ^ 6 - 1) / 455) = 3 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 ∨ m = 2 := by omega
      rcases hm_eq with rfl | rfl <;> decide)
  have hk_3_4 : qOrderMod 3 ((3 ^ 4 - 1) / 20) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_3_4' : qOrderMod 3 ((3 ^ 6 - 1) / 182) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_3_4'' : qOrderMod 3 ((3 ^ 8 - 1) / 1640) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  refine ⟨⟨hq4, hQ4, ?_, fun α hα ↦ ?_⟩, ⟨hq3, hQ34, ?_, fun α hα ↦ ?_⟩,
      ⟨hq3, hQ36, ?_, fun α hα ↦ ?_⟩, ⟨hq3, hQ38, ?_, fun α hα ↦ ?_⟩⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 12)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · exact table1_valid_row_spec hq4 hQ4 (by norm_num) (by norm_num) (by norm_num) hk_4_9 le_rfl
      (by norm_num) hα
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · exact table1_valid_row_spec hq3 hQ34 (by norm_num) (by norm_num) (by norm_num) hk_3_4 le_rfl
      (by norm_num) hα
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 6)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · exact table1_valid_row_spec hq3 hQ36 (by norm_num) (by norm_num) (by norm_num) hk_3_4' le_rfl
      (by norm_num) hα
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 8)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · exact table1_valid_row_spec hq3 hQ38 (by norm_num) (by norm_num) (by norm_num) hk_3_4'' le_rfl
      (by norm_num) hα

/-- **Example 11 / Table 1 row 1 counterexample (`main.tex:509`)**: `(Q = 16, q = 2, b = 3, N = 5)`
has `k₀ = 2 < 3`, `N₁ = 5`, and `#U(3, 0, 5) = 6 ≠ 3` (refuting the listed value `3`). -/
theorem table1_invalid_row_sixteen_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 ∧
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) < 3 ∧
      n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 ∧
      (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
        (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5).card = 6 ∧
        (uSet (ZMod 2) (GaloisField 2 4) 5 α 3 0 5).card ≠ 3 := by
  intro _ _
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 5) = 2 := by
    rw [hQ, hq]
    exact qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hN1 : n1Param (ZMod 2) (GaloisField 2 4) 5 = 5 := by rw [n1Param_def, hQ, hq]; decide
  refine ⟨hk0, by omega, hN1, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · obtain ⟨_, _, hcard6⟩ := gf2_4_N5_b3_uSet_zero _ _ hQ hα
    exact ⟨hcard6, by omega⟩

/-- **Table 1 invalid rows (`main.tex:509–520`)**: all 8 rows `(2^4, 2, 3, 5)`, `(2^6, 2, 3, 21)`,
`(2^8, 2, 5, 51)`, `(2^{10}, 2, 3, 341)`, `(4^6, 4, 5, 273)`, `(4^8, 4, 5, 4369)`,
`(3^8, 3, 4, 820)`, and `(3^8, 3, 5, 656)` violate `b ≤ k₀`. -/
theorem table1_invalid_rows_qOrderMod_lt :
    qOrderMod 2 ((2 ^ 4 - 1) / 5) < 3 ∧
      qOrderMod 2 ((2 ^ 6 - 1) / 21) < 3 ∧
      qOrderMod 2 ((2 ^ 8 - 1) / 51) < 5 ∧
      qOrderMod 2 ((2 ^ 10 - 1) / 341) < 3 ∧
      qOrderMod 4 ((4 ^ 6 - 1) / 273) < 5 ∧
      qOrderMod 4 ((4 ^ 8 - 1) / 4369) < 5 ∧
      qOrderMod 3 ((3 ^ 8 - 1) / 820) < 4 ∧
      qOrderMod 3 ((3 ^ 8 - 1) / 656) < 5 := by
  have hk_2_3 : qOrderMod 2 ((2 ^ 4 - 1) / 5) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_2_3' : qOrderMod 2 ((2 ^ 6 - 1) / 21) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_2_5 : qOrderMod 2 ((2 ^ 8 - 1) / 51) = 4 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_eq with rfl | rfl | rfl <;> decide)
  have hk_2_3'' : qOrderMod 2 ((2 ^ 10 - 1) / 341) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_4_15 : qOrderMod 4 ((4 ^ 6 - 1) / 273) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_4_15' : qOrderMod 4 ((4 ^ 8 - 1) / 4369) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_3_8 : qOrderMod 3 ((3 ^ 8 - 1) / 820) = 2 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 := by omega
      subst hm_eq; decide)
  have hk_3_10 : qOrderMod 3 ((3 ^ 8 - 1) / 656) = 4 :=
    qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) (fun m hm1 hm2 ↦ by
      have hm_eq : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_eq with rfl | rfl | rfl <;> decide)
  omega

end TableOne

end Papers.arxiv_2203_11567
