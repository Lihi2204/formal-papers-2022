module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DisjointDiffSets
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Counterexamples for Disjoint Difference Sets

This module constructs explicit Lean counterexamples documenting two inaccuracies in the compiled
source text `main.tex`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_11357.errata_choose_two_counterexample_finite`,
  `Papers.arxiv_2208_11357.errata_choose_two_counterexample_infinite`: finite and infinite
  disjoint difference sets refuting the inequality `\binom{A(x)}{2} + \binom{B(x)}{2} \le x`
  asserted in Section 1 (`main.tex`, line 297).
- `Papers.arxiv_2208_11357.errata_proposition2_counterexample`: interleaved bit-slice
  disjoint sets along a mixed prefix sequence `x` satisfying `A(x n) * B(x n) / x n → 2` for
  which neither alternative of Proposition 2 (`main.tex`, lines 322–326) holds without passing to
  a subsequence.

## Source correspondence

Corresponds to the Section 1 counting inequality (`line 297`) and Section 2 (`Proposition 2`,
lines 322–326) of `main.tex`; see `README.md` (`## Formalization Notes`) for full discussion.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

section Errata

private def bitSet (P : ℕ → Bool) : Set ℕ :=
  {a : ℕ | ∀ k : ℕ, a.testBit k = true → P k = true}

private lemma add_eq_xor_of_disjoint_bits :
    ∀ a b : ℕ, (∀ k : ℕ, ¬ (a.testBit k = true ∧ b.testBit k = true)) → a + b = a ^^^ b := by
  intro a
  induction a using Nat.binaryRec with
  | zero => intro b _; simp
  | bit ba a ih =>
    intro b hb
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b _ =>
      have h0 : ¬ (ba = true ∧ bb = true) := by simpa [Nat.testBit_bit_zero] using hb 0
      have ih' := ih b (fun k ↦ by simpa [Nat.testBit_bit_succ] using hb (k + 1))
      rw [Nat.xor_bit, ← ih']
      cases ba <;> cases bb
      · change Nat.bit false a + Nat.bit false b = Nat.bit false (a + b)
        simp only [Nat.bit_val, Bool.toNat_false]; omega
      · change Nat.bit false a + Nat.bit true b = Nat.bit true (a + b)
        simp only [Nat.bit_val, Bool.toNat_false, Bool.toNat_true]; omega
      · change Nat.bit true a + Nat.bit false b = Nat.bit true (a + b)
        simp only [Nat.bit_val, Bool.toNat_true, Bool.toNat_false]; omega
      · exact False.elim (h0 ⟨rfl, rfl⟩)

private lemma add_two_pow_testBit {a M : ℕ} (ha : a < 2 ^ M) (k : ℕ) :
    (a + 2 ^ M).testBit k = if k = M then true else a.testBit k := by
  have hdis : ∀ j : ℕ, ¬ (a.testBit j = true ∧ (2 ^ M).testBit j = true) := by
    intro j ⟨haj, hMj⟩
    have hjM : j = M := by
      by_contra hne; rw [Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hMj; contradiction
    subst hjM; rw [Nat.testBit_eq_false_of_lt ha] at haj; contradiction
  rw [add_eq_xor_of_disjoint_bits a (2 ^ M) hdis, Nat.testBit_xor]
  by_cases hkm : k = M
  · subst hkm; simp [Nat.testBit_eq_false_of_lt ha]
  · simp [hkm, Nat.testBit_two_pow_of_ne (Ne.symm hkm)]

private lemma sub_two_pow_testBit {b M k : ℕ} (hlo : 2 ^ M ≤ b) (hhi : b < 2 ^ (M + 1))
    (hk : k < M) : (b - 2 ^ M).testBit k = b.testBit k := by
  have hlt : b - 2 ^ M < 2 ^ M := by rw [pow_succ'] at hhi; omega
  have h := add_two_pow_testBit hlt k
  rw [Nat.sub_add_cancel hlo, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hk.ne heq))] at h
  exact h.symm

private lemma bitSet_lt_pow_of_const_false {P : ℕ → Bool} {S₀ S₁ a : ℕ} (hS : S₀ ≤ S₁)
    (ha : a ∈ bitSet P) (hlt : a < 2 ^ S₁) (hconst : ∀ k, S₀ ≤ k → k < S₁ → P k = false) :
    a < 2 ^ S₀ := by
  induction S₁, hS using Nat.le_induction with
  | base => exact hlt
  | succ m hm ih =>
    by_cases ham : a < 2 ^ m
    · exact ih ham fun k hk0 hkm ↦ hconst k hk0 (hkm.trans (Nat.lt_succ_self m))
    · have hge : 2 ^ m ≤ a := Nat.le_of_not_lt ham
      have hsub : a - 2 ^ m < 2 ^ m := by rw [pow_succ'] at hlt; omega
      have hbit : a.testBit m = true := by
        have h := add_two_pow_testBit hsub m
        rw [Nat.sub_add_cancel hge] at h
        simpa using h.symm
      have hmP := ha m hbit
      rw [hconst m hm (Nat.lt_succ_self m)] at hmP
      contradiction

private lemma bitSet_disjoint (P : ℕ → Bool) :
    (bitSet P).AreDisjointDiffSets (bitSet (fun k ↦ !P k)) := by
  rw [Set.areDisjointDiffSets_iff]
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  have hdisj : ∀ a ∈ bitSet P, ∀ b ∈ bitSet (fun k ↦ !P k),
      ∀ k, ¬ (a.testBit k = true ∧ b.testBit k = true) := by
    intro a ha b hb k ⟨hka, hkb⟩
    have h1 := ha k hka; have h2 := hb k hkb; simp [h1] at h2
  have hxor : a₁ ^^^ b₁ = a₂ ^^^ b₂ := by
    rw [← add_eq_xor_of_disjoint_bits a₁ b₁ (hdisj a₁ ha₁ b₁ hb₁),
      ← add_eq_xor_of_disjoint_bits a₂ b₂ (hdisj a₂ ha₂ b₂ hb₂), heq]
  have hbit : ∀ k : ℕ, a₁.testBit k = a₂.testBit k ∧ b₁.testBit k = b₂.testBit k := by
    intro k
    have hx := congrArg (fun n ↦ n.testBit k) hxor
    simp only [Nat.testBit_xor] at hx
    cases hPk : P k with
    | false =>
      have ha1 : a₁.testBit k = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := ha₁ k h; simp [hPk] at this
      have ha2 : a₂.testBit k = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := ha₂ k h; simp [hPk] at this
      simp only [ha1, ha2, Bool.false_bne] at hx
      exact ⟨ha1.trans ha2.symm, hx⟩
    | true =>
      have hb1 : b₁.testBit k = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := hb₁ k h; simp [hPk] at this
      have hb2 : b₂.testBit k = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := hb₂ k h; simp [hPk] at this
      simp only [hb1, hb2, Bool.bne_false] at hx
      exact ⟨hx, hb1.trans hb2.symm⟩
  exact ⟨Nat.eq_of_testBit_eq fun k ↦ (hbit k).1, Nat.eq_of_testBit_eq fun k ↦ (hbit k).2⟩

private def bitMaskCard (P : ℕ → Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k ↦ P k = true).card

private lemma bitMaskCard_add (P : ℕ → Bool) (N : ℕ) :
    bitMaskCard P N + bitMaskCard (fun k ↦ !P k) N = N := by
  have hdisj : Disjoint ((Finset.range N).filter fun k ↦ P k = true)
      ((Finset.range N).filter fun k ↦ (!P k) = true) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_filter, Bool.not_eq_true'] at hk1 hk2
    exact Bool.false_ne_true (hk2.2.symm.trans hk1.2)
  have hun : ((Finset.range N).filter fun k ↦ P k = true) ∪
      ((Finset.range N).filter fun k ↦ (!P k) = true) = Finset.range N := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
    refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
    cases h : P k with
    | false => exact Or.inr ⟨hk, rfl⟩
    | true => exact Or.inl ⟨hk, rfl⟩
  rw [bitMaskCard, bitMaskCard, ← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]

private lemma bitSet_natCount_pow_sub_one (P : ℕ → Bool) :
    ∀ N : ℕ, (bitSet P).natCount (2 ^ N - 1) = 2 ^ bitMaskCard P N := by
  classical
  have hcard : ∀ N : ℕ,
      ((Finset.range (2 ^ N)).filter fun a ↦ a ∈ bitSet P).card = 2 ^ bitMaskCard P N := by
    intro N
    induction N with
    | zero =>
      have h0 : 0 ∈ bitSet P := fun k hk ↦ by simp at hk
      rw [pow_zero, Finset.range_one]
      have hf : ({0} : Finset ℕ).filter (fun a ↦ a ∈ bitSet P) = {0} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact h0
      rw [hf, Finset.card_singleton]; simp [bitMaskCard]
    | succ N ih =>
      let S := (Finset.range (2 ^ N)).filter fun a ↦ a ∈ bitSet P
      let T := (Finset.range (2 ^ (N + 1))).filter fun a ↦ a ∈ bitSet P
      let hi := T.filter fun a ↦ 2 ^ N ≤ a
      have hpart : T = S ∪ hi := by
        ext a; simp only [Finset.mem_union, hi, S, T, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ha, hA⟩
          by_cases h : a < 2 ^ N
          · exact Or.inl ⟨h, hA⟩
          · exact Or.inr ⟨⟨ha, hA⟩, Nat.le_of_not_lt h⟩
        · rintro (⟨h, hA⟩ | ⟨⟨ha, hA⟩, _⟩)
          · exact ⟨h.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N)), hA⟩
          · exact ⟨ha, hA⟩
      have hdisj : Disjoint S hi := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [S, hi, Finset.mem_filter, Finset.mem_range] at ha1 ha2; omega
      have hT_eq : T.card = S.card + hi.card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hP : bitMaskCard P (N + 1) = bitMaskCard P N + if P N = true then 1 else 0 := by
        dsimp only [bitMaskCard]
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hPN : P N = true <;> simp [hPN]
      by_cases hPN : P N = true
      · have hhi_card : hi.card = S.card := by
          refine Finset.card_bij (fun a _ ↦ a - 2 ^ N) ?_ ?_ ?_
          · intro a ha
            simp only [hi, T, S, Finset.mem_filter, Finset.mem_range] at ha ⊢
            have hlt : a - 2 ^ N < 2 ^ N := by have := ha.1.1; rw [pow_succ'] at this; omega
            refine ⟨hlt, fun k hk ↦ ?_⟩
            have hkN : k < N := by
              by_contra hge
              have : a - 2 ^ N < 2 ^ k := hlt.trans_le
                (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
              rw [Nat.testBit_eq_false_of_lt this] at hk; contradiction
            rw [sub_two_pow_testBit ha.2 ha.1.1 hkN] at hk
            exact ha.1.2 k hk
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [hi, Finset.mem_filter] at ha₁ ha₂; omega
          · intro b hb
            simp only [S, hi, T, Finset.mem_filter, Finset.mem_range] at hb ⊢
            refine ⟨b + 2 ^ N, ⟨⟨by rw [pow_succ']; omega, fun k hk ↦ ?_⟩,
              Nat.le_add_left _ _⟩, Nat.add_sub_cancel _ _⟩
            rw [add_two_pow_testBit hb.1 k] at hk
            split_ifs at hk with hkn
            · subst hkn; exact hPN
            · exact hb.2 k hk
        rw [hT_eq, hhi_card, ih, hP, ite_eq_left_iff.mpr (fun h ↦ absurd hPN h),
          ← mul_two, pow_add, pow_one]
      · have hhi_empty : hi = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
          simp only [hi, T, Finset.mem_filter, Finset.mem_range] at ha
          have hlt : a - 2 ^ N < 2 ^ N := by have := ha.1.1; rw [pow_succ'] at this; omega
          have hbit := add_two_pow_testBit hlt N
          rw [Nat.sub_add_cancel ha.2] at hbit
          have haN : a.testBit N = true := by simpa using hbit.symm
          exact hPN (ha.1.2 N haN)
        rw [hT_eq, hhi_empty, Finset.card_empty, add_zero, ih, hP,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hPN), add_zero]
  intro N
  rw [Set.natCount_def]
  have hcoe : (bitSet P ∩ Set.Iic (2 ^ N - 1) : Set ℕ) =
      (((Finset.range (2 ^ N)).filter fun a ↦ a ∈ bitSet P : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hpow : 0 < 2 ^ N := Nat.two_pow_pos N
    exact ⟨fun ⟨ha, hle⟩ ↦ ⟨by omega, ha⟩, fun ⟨hlt, ha⟩ ↦ ⟨ha, by omega⟩⟩
  rw [hcoe, Set.ncard_coe_finset]
  exact hcard N

private def blockStart : ℕ → ℕ
  | 0 => 0
  | r + 1 => blockStart r + (r + 2)

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun r ↦ by simp only [blockStart]; omega

private lemma blockStart_ge (r : ℕ) : r ≤ blockStart r := by
  induction r with | zero => exact le_rfl | succ r ih => simp only [blockStart]; omega

private def blockEven (k : ℕ) : Bool :=
  decide (Even ((Finset.range (k + 1)).filter fun r ↦ blockStart (r + 1) ≤ k).card)

private lemma blockEven_eq {k r : ℕ} (hlo : blockStart r ≤ k) (hhi : k < blockStart (r + 1)) :
    blockEven k = decide (Even r) := by
  have hfilt : ((Finset.range (k + 1)).filter fun j ↦ blockStart (j + 1) ≤ k) =
      Finset.range r := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hj ↦ ⟨hj.trans_le ((blockStart_ge r).trans hlo |>.trans
      (Nat.le_succ k)), (blockStart_strictMono.monotone hj).trans hlo⟩⟩
    by_contra hge
    have := blockStart_strictMono.monotone (show r + 1 ≤ j + 1 by omega)
    omega
  simp only [blockEven, hfilt, Finset.card_range]

private lemma bitSet_natCount_block_step (P : ℕ → Bool) {S₀ S₁ : ℕ} (hS : S₀ < S₁)
    (hconst : ∀ k, S₀ ≤ k → k < S₁ → P k = false) (hS₁ : P S₁ = true) :
    (bitSet P).natCount (2 ^ S₁ + 2 ^ S₀ - 1) = 2 * 2 ^ bitMaskCard P S₁ ∧
    (bitSet (fun k ↦ !P k)).natCount (2 ^ S₁ + 2 ^ S₀ - 1) =
      2 ^ bitMaskCard (fun k ↦ !P k) S₁ := by
  have hpow0 : 0 < 2 ^ S₀ := Nat.two_pow_pos S₀
  have hpow01 : 2 ^ S₀ < 2 ^ S₁ := Nat.pow_lt_pow_right (by decide) hS
  have hcard_eq : bitMaskCard P S₁ = bitMaskCard P S₀ := by
    dsimp only [bitMaskCard]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hk, hPk⟩ ↦ ⟨?_, hPk⟩, fun ⟨hk, hPk⟩ ↦ ⟨hk.trans hS, hPk⟩⟩
    by_contra hlt; rw [hconst k (Nat.le_of_not_lt hlt) hk] at hPk; contradiction
  have hA_eq : (bitSet P ∩ Set.Iic (2 ^ S₁ + 2 ^ S₀ - 1)) =
      (bitSet P ∩ Set.Iic (2 ^ S₀ - 1)) ∪
        ((fun a ↦ a + 2 ^ S₁) '' (bitSet P ∩ Set.Iic (2 ^ S₀ - 1))) := by
    ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_image]
    constructor
    · rintro ⟨ha, hle⟩
      by_cases hlt : a < 2 ^ S₁
      · exact Or.inl ⟨ha, by have := bitSet_lt_pow_of_const_false hS.le ha hlt hconst; omega⟩
      · right
        have hge : 2 ^ S₁ ≤ a := Nat.le_of_not_lt hlt
        refine ⟨a - 2 ^ S₁, ⟨fun k hk ↦ ?_, by omega⟩, Nat.sub_add_cancel hge⟩
        have hk_lt : k < S₁ := by
          by_contra hge1
          have : a - 2 ^ S₁ < 2 ^ k := (show a - 2 ^ S₁ < 2 ^ S₀ by omega).trans_le
            (Nat.pow_le_pow_right (by decide) (hS.le.trans (Nat.le_of_not_lt hge1)))
          rw [Nat.testBit_eq_false_of_lt this] at hk; contradiction
        rw [sub_two_pow_testBit hge (by rw [pow_succ']; omega) hk_lt] at hk
        exact ha k hk
    · rintro (⟨ha, hle⟩ | ⟨a', ⟨ha', hle'⟩, rfl⟩)
      · exact ⟨ha, hle.trans (by omega)⟩
      · refine ⟨fun k hk ↦ ?_, by omega⟩
        rw [add_two_pow_testBit (by omega : a' < 2 ^ S₁) k] at hk
        split_ifs at hk with hkS
        · subst hkS; exact hS₁
        · exact ha' k hk
  have hdisj_A : Disjoint (bitSet P ∩ Set.Iic (2 ^ S₀ - 1))
      ((fun a ↦ a + 2 ^ S₁) '' (bitSet P ∩ Set.Iic (2 ^ S₀ - 1))) := by
    rw [Set.disjoint_left]; rintro a ha1 ⟨a', _, rfl⟩
    simp only [Set.mem_inter_iff, Set.mem_Iic] at ha1
    omega
  have hfin_A : (bitSet P ∩ Set.Iic (2 ^ S₀ - 1)).Finite :=
    (Set.finite_Iic (2 ^ S₀ - 1)).inter_of_right _
  have hnc_A : (bitSet P).natCount (2 ^ S₁ + 2 ^ S₀ - 1) = 2 * 2 ^ bitMaskCard P S₁ := by
    rw [Set.natCount_def, hA_eq, Set.ncard_union_eq hdisj_A hfin_A (hfin_A.image _),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h), ← Set.natCount_def,
      bitSet_natCount_pow_sub_one, hcard_eq, two_mul]
  have hB_eq : (bitSet (fun k ↦ !P k) ∩ Set.Iic (2 ^ S₁ + 2 ^ S₀ - 1)) =
      (bitSet (fun k ↦ !P k) ∩ Set.Iic (2 ^ S₁ - 1)) := by
    ext b; simp only [Set.mem_inter_iff, Set.mem_Iic]
    refine ⟨fun ⟨hb, hle⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, hle⟩ ↦ ⟨hb, hle.trans (by omega)⟩⟩
    by_contra hlt
    have hge : 2 ^ S₁ ≤ b := Nat.le_of_not_lt (by omega : ¬ b < 2 ^ S₁)
    have hbit := add_two_pow_testBit (by omega : b - 2 ^ S₁ < 2 ^ S₁) S₁
    rw [Nat.sub_add_cancel hge] at hbit
    have hbS : b.testBit S₁ = true := by simpa using hbit.symm
    have := hb S₁ hbS; simp [hS₁] at this
  have hnc_B : (bitSet (fun k ↦ !P k)).natCount (2 ^ S₁ + 2 ^ S₀ - 1) =
      2 ^ bitMaskCard (fun k ↦ !P k) S₁ := by
    rw [Set.natCount_def, hB_eq, ← Set.natCount_def, bitSet_natCount_pow_sub_one]
  exact ⟨hnc_A, hnc_B⟩

private lemma bitSet_natCount_block_quarter_le (P : ℕ → Bool) {S₀ S₁ : ℕ}
    (hS0 : 2 ≤ S₀) (hS : S₀ + 3 ≤ S₁)
    (hconst : ∀ k, S₀ ≤ k → k < S₁ → (!P k) = true) :
    ((bitSet (fun k ↦ !P k)).natCount ((2 ^ S₁ + 2 ^ S₀ - 1) / 4) : ℝ) /
      ((bitSet (fun k ↦ !P k)).natCount (2 ^ S₁ + 2 ^ S₀ - 1) : ℝ) ≤
      1 / 4 + (1 / 2 : ℝ) ^ (S₁ - S₀) := by
  let Q := fun k ↦ !P k
  have hS_lt : S₀ < S₁ := by omega
  have hcard_S : bitMaskCard Q S₁ = bitMaskCard Q S₀ + (S₁ - S₀) := by
    dsimp only [bitMaskCard]
    have hpart : ((Finset.range S₁).filter fun k ↦ Q k = true) =
        ((Finset.range S₀).filter fun k ↦ Q k = true) ∪ Finset.Ico S₀ S₁ := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro ⟨hk, hQ⟩
        by_cases h : k < S₀
        · exact Or.inl ⟨h, hQ⟩
        · exact Or.inr ⟨Nat.le_of_not_lt h, hk⟩
      · rintro (⟨hk, hQ⟩ | ⟨hlo, hhi⟩)
        · exact ⟨hk.trans hS_lt, hQ⟩
        · exact ⟨hhi, hconst k hlo hhi⟩
    rw [hpart, Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega), Nat.card_Ico]
  have hcard_S2 : bitMaskCard Q (S₁ - 2) + 2 = bitMaskCard Q S₁ := by
    have h2 : bitMaskCard Q S₁ = bitMaskCard Q (S₁ - 2) +
        ((Finset.Ico (S₁ - 2) S₁).filter fun k ↦ Q k = true).card := by
      dsimp only [bitMaskCard]
      have hun : ((Finset.range S₁).filter fun k ↦ Q k = true) =
          ((Finset.range (S₁ - 2)).filter fun k ↦ Q k = true) ∪
            ((Finset.Ico (S₁ - 2) S₁).filter fun k ↦ Q k = true) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · intro ⟨hk, hQ⟩
          by_cases h : k < S₁ - 2
          · exact Or.inl ⟨h, hQ⟩
          · exact Or.inr ⟨⟨Nat.le_of_not_lt h, hk⟩, hQ⟩
        · rintro (⟨hk, hQ⟩ | ⟨⟨_, hk⟩, hQ⟩) <;> exact ⟨by omega, hQ⟩
      rw [hun, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hico : ((Finset.Ico (S₁ - 2) S₁).filter fun k ↦ Q k = true) = Finset.Ico (S₁ - 2) S₁ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro ⟨hlo, hhi⟩; exact hconst k (by omega) hhi
    rw [hico, Nat.card_Ico] at h2
    omega
  have hpos0 : 0 < 2 ^ S₀ := Nat.two_pow_pos S₀
  have hpos2 : 0 < 2 ^ (S₁ - 2) := Nat.two_pow_pos (S₁ - 2)
  have hpos1 : 0 < 2 ^ S₁ := Nat.two_pow_pos S₁
  have hpow0 : 4 ≤ 2 ^ S₀ := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS0
  have hpow2 : 2 ^ S₁ = 4 * 2 ^ (S₁ - 2) := by
    conv_lhs =>
      rw [show S₁ = (S₁ - 2) + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]
  have hq_lt : (2 ^ S₁ + 2 ^ S₀ - 1) / 4 < 2 ^ (S₁ - 2) + 2 ^ S₀ := by omega
  have hsub_le : (bitSet Q).natCount ((2 ^ S₁ + 2 ^ S₀ - 1) / 4) ≤
      (bitSet Q).natCount (2 ^ (S₁ - 2) - 1) + (bitSet Q).natCount (2 ^ S₀ - 1) := by
    let U := bitSet Q ∩ Set.Iic (2 ^ (S₁ - 2) - 1)
    let V := (fun b ↦ b + 2 ^ (S₁ - 2)) '' (bitSet Q ∩ Set.Iic (2 ^ S₀ - 1))
    have hsub : bitSet Q ∩ Set.Iic ((2 ^ S₁ + 2 ^ S₀ - 1) / 4) ⊆ U ∪ V := by
      rintro b ⟨hb, (hle : b ≤ (2 ^ S₁ + 2 ^ S₀ - 1) / 4)⟩
      have hblt : b < 2 ^ (S₁ - 2) + 2 ^ S₀ := hle.trans_lt hq_lt
      by_cases hlt : b < 2 ^ (S₁ - 2)
      · exact Or.inl ⟨hb, by change b ≤ 2 ^ (S₁ - 2) - 1; omega⟩
      · right
        have hge : 2 ^ (S₁ - 2) ≤ b := Nat.le_of_not_lt hlt
        refine ⟨b - 2 ^ (S₁ - 2), ⟨fun k hk ↦ ?_, by change b - 2 ^ (S₁ - 2) ≤ 2 ^ S₀ - 1; omega⟩,
          Nat.sub_add_cancel hge⟩
        have hlt2 : b - 2 ^ (S₁ - 2) < 2 ^ (S₁ - 2) :=
          (show b - 2 ^ (S₁ - 2) < 2 ^ S₀ by omega).trans
            (Nat.pow_lt_pow_right (by decide) (by omega : S₀ < S₁ - 2))
        have hk_lt : k < S₁ - 2 := by
          by_contra hge1
          have : b - 2 ^ (S₁ - 2) < 2 ^ k := hlt2.trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge1))
          rw [Nat.testBit_eq_false_of_lt this] at hk; contradiction
        have hpow02 : 2 ^ S₀ ≤ 2 ^ (S₁ - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hhi2 : b < 2 ^ (S₁ - 2 + 1) := by rw [pow_succ']; omega
        rw [sub_two_pow_testBit hge hhi2 hk_lt] at hk
        exact hb k hk
    have hfinU : U.Finite := (Set.finite_Iic _).inter_of_right _
    have hfinV : V.Finite := ((Set.finite_Iic _).inter_of_right _).image _
    rw [Set.natCount_def, Set.natCount_def, Set.natCount_def]
    exact (Set.ncard_le_ncard hsub (hfinU.union hfinV)).trans
      ((Set.ncard_union_le U V).trans
        (Nat.add_le_add_left (Set.ncard_image_le ((Set.finite_Iic _).inter_of_right _)) _))
  have hden : (bitSet Q).natCount (2 ^ S₁ + 2 ^ S₀ - 1) ≥ 2 ^ bitMaskCard Q S₁ := by
    rw [Set.natCount_def]
    have h1 := Set.ncard_le_ncard (fun b ⟨hb, (hle : b ≤ 2 ^ S₁ - 1)⟩ ↦
      ⟨hb, (by omega : b ≤ 2 ^ S₁ + 2 ^ S₀ - 1)⟩ :
      bitSet Q ∩ Set.Iic (2 ^ S₁ - 1) ⊆ bitSet Q ∩ Set.Iic (2 ^ S₁ + 2 ^ S₀ - 1))
      ((Set.finite_Iic _).inter_of_right _)
    rwa [← Set.natCount_def, bitSet_natCount_pow_sub_one] at h1
  rw [bitSet_natCount_pow_sub_one, bitSet_natCount_pow_sub_one] at hsub_le
  have hnum_R : ((bitSet Q).natCount ((2 ^ S₁ + 2 ^ S₀ - 1) / 4) : ℝ) ≤
      (2 : ℝ) ^ bitMaskCard Q (S₁ - 2) + (2 : ℝ) ^ bitMaskCard Q S₀ := by
    exact_mod_cast hsub_le
  have hden_R : (2 : ℝ) ^ bitMaskCard Q S₁ ≤
      ((bitSet Q).natCount (2 ^ S₁ + 2 ^ S₀ - 1) : ℝ) := by exact_mod_cast hden
  calc ((bitSet Q).natCount ((2 ^ S₁ + 2 ^ S₀ - 1) / 4) : ℝ) /
        ((bitSet Q).natCount (2 ^ S₁ + 2 ^ S₀ - 1) : ℝ)
      ≤ ((2 : ℝ) ^ bitMaskCard Q (S₁ - 2) + (2 : ℝ) ^ bitMaskCard Q S₀) /
          (2 : ℝ) ^ bitMaskCard Q S₁ :=
        div_le_div₀ (by positivity) hnum_R (by positivity) hden_R
    _ = (2 : ℝ) ^ bitMaskCard Q (S₁ - 2) / (2 : ℝ) ^ bitMaskCard Q S₁ +
          (2 : ℝ) ^ bitMaskCard Q S₀ / (2 : ℝ) ^ bitMaskCard Q S₁ := add_div _ _ _
    _ = 1 / 4 + (1 / 2 : ℝ) ^ (S₁ - S₀) := by
        have h1 : (2 : ℝ) ^ bitMaskCard Q S₁ = 4 * (2 : ℝ) ^ bitMaskCard Q (S₁ - 2) := by
          rw [← hcard_S2, pow_add]; ring
        have h2 : (2 : ℝ) ^ bitMaskCard Q S₁ =
            (2 : ℝ) ^ bitMaskCard Q S₀ * (2 : ℝ) ^ (S₁ - S₀) := by rw [hcard_S, pow_add]
        conv_lhs => lhs; rw [h1]
        conv_lhs => rhs; rw [h2]
        have hp1 : (2 : ℝ) ^ bitMaskCard Q (S₁ - 2) ≠ 0 := by positivity
        have hp0 : (2 : ℝ) ^ bitMaskCard Q S₀ ≠ 0 := by positivity
        rw [one_div (2 : ℝ), inv_pow]
        field_simp

private lemma errata_quarter_half_contradiction {S : Set ℕ} {x : ℕ → ℕ}
    (hx_pos : ∀ n, 0 < x n) {y : ℕ → ℝ}
    (hy_o : Filter.Tendsto (fun n ↦ y n / (x n : ℝ)) Filter.atTop (nhds 0))
    (hy_half : Filter.Tendsto (fun n ↦ (S.realCount (y n) : ℝ) / (S.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)))
    (φ : ℕ → ℕ) (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    (hle : ∀ k, (S.realCount ((x (φ k) : ℝ) / 4) : ℝ) / (S.realCount (x (φ k)) : ℝ) ≤ 3 / 8) :
    False := by
  have hy_ev : ∀ᶠ k in Filter.atTop, y (φ k) / (x (φ k) : ℝ) < 1 / 4 :=
    (hy_o.comp hφ) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hS_ev : ∀ᶠ k in Filter.atTop,
      3 / 8 < (S.realCount (y (φ k)) : ℝ) / (S.realCount (x (φ k)) : ℝ) :=
    (hy_half.comp hφ) (Ioi_mem_nhds (by norm_num : (3 / 8 : ℝ) < 1 / 2))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hy_ev.and hS_ev)
  obtain ⟨hyn, hSn⟩ := hK K le_rfl
  have hxR : (0 : ℝ) < (x (φ K) : ℝ) := by exact_mod_cast hx_pos (φ K)
  have hy4 : y (φ K) ≤ (x (φ K) : ℝ) / 4 := by
    have := (div_lt_iff₀ hxR).mp hyn; linarith
  have hleS : (S.realCount (y (φ K)) : ℝ) / (S.realCount (x (φ K)) : ℝ) ≤
      (S.realCount ((x (φ K) : ℝ) / 4) : ℝ) / (S.realCount (x (φ K)) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (S.realCount_mono hy4)) (Nat.cast_nonneg _)
  linarith [hle K]

/-- **Erratum 2 counterexample (`main.tex`, Proposition 2, lines 322–326)**:
using the interleaved bit-slice disjoint sets `A = bitSet blockEven` and
`B = bitSet (fun k ↦ !blockEven k)` along
`x n = 2 ^ blockStart (n + 2) + 2 ^ blockStart (n + 1) - 1`,
every hypothesis of Proposition 2 holds (`A.AreDisjointDiffSets B`, `StrictMono x`, `0 < x n`, and
`A(x n) * B(x n) / x n → 2`), yet neither conclusion (i) nor conclusion (ii) of Proposition 2
holds along the full sequence `x` without passing to a subsequence (even with `o(x n)` in the
middle interval). -/
theorem errata_proposition2_counterexample :
    ∃ (A B : Set ℕ) (x : ℕ → ℕ),
      A.AreDisjointDiffSets B ∧ StrictMono x ∧ (∀ n, 0 < x n) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
        Filter.atTop (nhds 2) ∧
      ¬ ∃ y z : ℕ → ℝ,
        (∀ᶠ n in Filter.atTop, 0 < y n ∧ y n < z n ∧ z n < (x n : ℝ) ∧ z n = (x n : ℝ) - y n) ∧
        Filter.Tendsto y Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ y n / (x n : ℝ)) Filter.atTop (nhds 0) ∧
        ((Filter.Tendsto (fun n ↦ (A.realCount (y n) : ℝ) / (A.realCount (x n) : ℝ))
            Filter.atTop (nhds (1 / 2)) ∧
          Filter.Tendsto
            (fun n ↦ ((A.realCount (z n) : ℝ) - (A.realCount (y n) : ℝ)) / (x n : ℝ))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto
            (fun n ↦ ((A.realCount (x n) : ℝ) - (A.realCount (z n) : ℝ)) / (A.realCount (x n) : ℝ))
            Filter.atTop (nhds (1 / 2)) ∧
          (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ r : ℝ, y n < r → r < z n →
            |(B.realCount r : ℝ) / (B.realCount (x n) : ℝ) - r / (x n : ℝ)| < ε)) ∨
         (Filter.Tendsto (fun n ↦ (B.realCount (y n) : ℝ) / (B.realCount (x n) : ℝ))
            Filter.atTop (nhds (1 / 2)) ∧
          Filter.Tendsto
            (fun n ↦ ((B.realCount (z n) : ℝ) - (B.realCount (y n) : ℝ)) / (x n : ℝ))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto
            (fun n ↦ ((B.realCount (x n) : ℝ) - (B.realCount (z n) : ℝ)) / (B.realCount (x n) : ℝ))
            Filter.atTop (nhds (1 / 2)) ∧
          (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ r : ℝ, y n < r → r < z n →
            |(A.realCount r : ℝ) / (A.realCount (x n) : ℝ) - r / (x n : ℝ)| < ε))) := by
  let A : Set ℕ := bitSet blockEven
  let B : Set ℕ := bitSet (fun k ↦ !blockEven k)
  let x : ℕ → ℕ := fun n ↦ 2 ^ blockStart (n + 2) + 2 ^ blockStart (n + 1) - 1
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [x]
    have hp1 : 2 ^ blockStart (n + 1) ≤ 2 ^ blockStart (n + 2) :=
      Nat.pow_le_pow_right (by decide) (blockStart_strictMono (Nat.lt_succ_self _)).le
    have hp2 : 2 * 2 ^ blockStart (n + 2) < 2 ^ blockStart (n + 3) := by
      rw [← pow_succ']
      exact Nat.pow_lt_pow_right (by decide) (by simp only [blockStart]; omega)
    have hpow1 : 1 ≤ 2 ^ blockStart (n + 1) := Nat.one_le_two_pow
    have hpow2 : 1 ≤ 2 ^ blockStart (n + 2) := Nat.one_le_two_pow
    change 2 ^ blockStart (n + 2) + 2 ^ blockStart (n + 1) - 1 <
      2 ^ blockStart (n + 3) + 2 ^ blockStart (n + 2) - 1
    omega
  have hx_pos : ∀ n, 0 < x n := fun n ↦ by
    have hge1 : 1 ≤ blockStart (n + 2) := (by omega : 1 ≤ n + 2).trans (blockStart_ge _)
    have h2 : 2 ≤ 2 ^ blockStart (n + 2) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hge1)
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (h2.trans (Nat.le_add_right _ _)))
  have hprod : ∀ n : ℕ, A.natCount (x n) * B.natCount (x n) = 2 * 2 ^ blockStart (n + 2) := by
    intro n
    let S₀ := blockStart (n + 1); let S₁ := blockStart (n + 2)
    have hS : S₀ < S₁ := blockStart_strictMono (Nat.lt_succ_self _)
    have hpar_S₁ : blockEven S₁ = decide (Even (n + 2)) :=
      blockEven_eq le_rfl (blockStart_strictMono (Nat.lt_succ_self _))
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · have hodd2 : ¬ Even (n + 2) := Nat.not_even_iff_odd.mpr (hev.add_one)
      have hc := bitSet_natCount_block_step (fun k ↦ !blockEven k) hS
        (fun k hk0 hk1 ↦ by simp [blockEven_eq hk0 hk1, hev])
        (by simp [hpar_S₁, hodd2])
      have hA : A.natCount (x n) = 2 ^ bitMaskCard blockEven S₁ := by
        simpa [A, Bool.not_not] using hc.2
      rw [hA, hc.1, mul_left_comm, ← pow_add, bitMaskCard_add]
    · have hev2 : Even (n + 2) := hodd.add_one
      have hc := bitSet_natCount_block_step blockEven hS
        (fun k hk0 hk1 ↦ by
          rw [blockEven_eq hk0 hk1, decide_eq_false_iff_not]
          exact Nat.not_even_iff_odd.mpr hodd)
        (by rw [hpar_S₁, decide_eq_true_eq]; exact hev2)
      rw [hc.1, hc.2, mul_assoc, ← pow_add, bitMaskCard_add]
  have hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 3)
    have hinv : Filter.Tendsto (fun n ↦ (2 : ℝ) / (1 + (1 / 2 : ℝ) ^ (n + 3)))
        Filter.atTop (nhds 2) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hpow) (by norm_num) using 1
      simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [Set.realCount_natCast, Set.realCount_natCast, ← Nat.cast_mul, hprod n]
      have hS_ge : blockStart (n + 1) + (n + 3) = blockStart (n + 2) := by
        simp only [blockStart]
      have hx_le : (x n : ℝ) ≤
          (2 : ℝ) ^ blockStart (n + 2) * (1 + (1 / 2 : ℝ) ^ (n + 3)) := by
        have h1 : (x n : ℝ) ≤ (2 : ℝ) ^ blockStart (n + 2) + (2 : ℝ) ^ blockStart (n + 1) := by
          exact_mod_cast Nat.sub_le (2 ^ blockStart (n + 2) + 2 ^ blockStart (n + 1)) 1
        refine h1.trans_eq ?_
        rw [← hS_ge, pow_add, one_div, inv_pow, mul_add, mul_one]
        have hp : (2 : ℝ) ^ (n + 3) ≠ 0 := by positivity
        field_simp
      have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
      have hden_pos : (0 : ℝ) < 1 + (1 / 2 : ℝ) ^ (n + 3) := by positivity
      rw [div_le_div_iff₀ hden_pos hxR]
      push_cast; nlinarith
    · rw [Set.realCount_natCast, Set.realCount_natCast, ← Nat.cast_mul, hprod n]
      have hx_ge : (2 : ℝ) ^ blockStart (n + 2) ≤ (x n : ℝ) := by
        have : 2 ^ blockStart (n + 2) ≤ x n := by
          dsimp only [x]; have : 1 ≤ 2 ^ blockStart (n + 1) := Nat.one_le_two_pow; omega
        exact_mod_cast this
      have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
      rw [div_le_iff₀ hxR]
      push_cast; linarith
  refine ⟨A, B, x, bitSet_disjoint blockEven, hx_mono, hx_pos, hlim, ?_⟩
  rintro ⟨y, z, _, _, hy_o, hcases⟩
  rcases hcases with ⟨hyA, _, _, _⟩ | ⟨hyB, _, _, _⟩
  · refine errata_quarter_half_contradiction hx_pos hy_o hyA (fun k ↦ 2 * k + 1)
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩) fun k ↦ ?_
    let r := 2 * k + 1
    have hc := bitSet_natCount_block_quarter_le (fun j ↦ !blockEven j)
      (S₀ := blockStart (r + 1)) (S₁ := blockStart (r + 2))
      ((show 2 ≤ r + 1 by omega).trans (blockStart_ge (r + 1)))
      (by simp only [blockStart]; omega)
      fun j hj0 hj1 ↦ by
        rw [Bool.not_not, blockEven_eq hj0 hj1, decide_eq_true_eq]; exact ⟨k + 1, by omega⟩
    have hA_eq : A = bitSet (fun j ↦ !(!blockEven j)) := by simp [A, Bool.not_not]
    rw [← hA_eq] at hc
    have hgap : (1 / 2 : ℝ) ^ (blockStart (r + 2) - blockStart (r + 1)) ≤ 1 / 8 := by
      have : (1 / 2 : ℝ) ^ (blockStart (r + 2) - blockStart (r + 1)) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [blockStart]; omega)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    rw [Set.realCount_natCast]
    have hfl : A.realCount ((x r : ℝ) / 4) = A.natCount (x r / 4) := by
      rw [Set.realCount_eq_natCount_floor A (by positivity)]
      congr 1; rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : x r / 4 * 4 ≤ x r)),
        (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : x r < (x r / 4 + 1) * 4))⟩
    rw [hfl]
    exact hc.trans (by linarith)
  · refine errata_quarter_half_contradiction hx_pos hy_o hyB (fun k ↦ 2 * k)
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩) fun k ↦ ?_
    let r := 2 * k
    have hS0 : 2 ≤ blockStart (r + 1) := by
      cases k with
      | zero => simp [r, blockStart]
      | succ k => exact (show 2 ≤ 2 * (k + 1) + 1 by omega).trans (blockStart_ge _)
    have hc := bitSet_natCount_block_quarter_le blockEven
      (S₀ := blockStart (r + 1)) (S₁ := blockStart (r + 2))
      hS0 (by simp only [blockStart]; omega)
      fun j hj0 hj1 ↦ by
        rw [blockEven_eq hj0 hj1, decide_eq_false_iff_not.mpr (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
        rfl
    have hgap : (1 / 2 : ℝ) ^ (blockStart (r + 2) - blockStart (r + 1)) ≤ 1 / 8 := by
      have : (1 / 2 : ℝ) ^ (blockStart (r + 2) - blockStart (r + 1)) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp only [blockStart]; omega)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    rw [Set.realCount_natCast]
    have hfl : B.realCount ((x r : ℝ) / 4) = B.natCount (x r / 4) := by
      rw [Set.realCount_eq_natCount_floor B (by positivity)]
      congr 1; rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : x r / 4 * 4 ≤ x r)),
        (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : x r < (x r / 4 + 1) * 4))⟩
    rw [hfl]
    exact hc.trans (by linarith)

/-- **Erratum 1 counterexample (finite sets, `main.tex`, line 297)**:
`A = {0, 1, 2}` and `B = {0}` have disjoint differences, yet
`choose (A(2)) 2 + choose (B(2)) 2 = 3 > 2`. -/
theorem errata_choose_two_counterexample_finite :
    ∃ (A B : Set ℕ) (X : ℕ), A.AreDisjointDiffSets B ∧
      X < Nat.choose (A.natCount X) 2 + Nat.choose (B.natCount X) 2 := by
  refine ⟨{0, 1, 2}, {0}, 2, ?_, ?_⟩
  · rw [Set.areDisjointDiffSets_iff]
    rintro a₁ _ a₂ _ b₁ hb₁ b₂ hb₂ heq
    simp only [Set.mem_singleton_iff] at hb₁ hb₂; subst hb₁ hb₂; omega
  · have hA : ({0, 1, 2} : Set ℕ).natCount 2 = 3 := by
      rw [Set.natCount_def]
      have hcoe : (({0, 1, 2} : Set ℕ) ∩ Set.Iic 2 : Set ℕ) = (({0, 1, 2} : Finset ℕ) : Set ℕ) := by
        ext n; simp; omega
      rw [hcoe, Set.ncard_coe_finset]; decide
    have hB : ({0} : Set ℕ).natCount 2 = 1 := by
      rw [Set.natCount_def]
      have hcoe : (({0} : Set ℕ) ∩ Set.Iic 2 : Set ℕ) = (({0} : Finset ℕ) : Set ℕ) := by
        ext n; simp
      rw [hcoe, Set.ncard_coe_finset]; decide
    rw [hA, hB]; decide

/-- **Erratum 1 counterexample (infinite sets, `main.tex`, line 297)**:
taking `A` supported on bits `k % 3 ≠ 0` and `B` supported on bits `k % 3 = 0` yields infinite
disjoint difference sets with `x < choose (A(x)) 2 + choose (B(x)) 2` for all large `x`. -/
theorem errata_choose_two_counterexample_infinite :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        X < Nat.choose (A.natCount X) 2 + Nat.choose (B.natCount X) 2 := by
  let P : ℕ → Bool := fun k ↦ decide (k % 3 ≠ 0)
  let A : Set ℕ := bitSet P
  let B : Set ℕ := bitSet (fun k ↦ !P k)
  have hcard_P : ∀ k : ℕ, 2 * k ≤ bitMaskCard P (3 * k) := by
    intro k
    have hsub : ((Finset.range k).image (fun i ↦ 3 * i + 1) ∪
        (Finset.range k).image (fun i ↦ 3 * i + 2)) ⊆
        (Finset.range (3 * k)).filter fun j ↦ P j = true := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range, P, decide_eq_true_eq]
      rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact ⟨by omega, by omega⟩
    have hdis : Disjoint ((Finset.range k).image fun i ↦ 3 * i + 1)
        ((Finset.range k).image fun i ↦ 3 * i + 2) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨i1, _, rfl⟩ := h1; obtain ⟨i2, _, h⟩ := h2; omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range] at h1
    dsimp only [bitMaskCard]; omega
  have hA_inf : A.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro M
    refine ⟨2 ^ (3 * (M + 1) + 1), fun j hj ↦ ?_, ?_⟩
    · have hj_eq : j = 3 * (M + 1) + 1 := by
        by_contra hne; rw [Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hj; contradiction
      subst hj_eq; simp [P]
    · exact Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : M ≤ 3 * (M + 1) + 1))
  have hB_inf : B.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro M
    refine ⟨2 ^ (3 * (M + 1)), fun j hj ↦ ?_, ?_⟩
    · have hj_eq : j = 3 * (M + 1) := by
        by_contra hne; rw [Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hj; contradiction
      subst hj_eq; simp [P]
    · exact Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : M ≤ 3 * (M + 1)))
  refine ⟨A, B, bitSet_disjoint P, hA_inf, hB_inf, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ 18, fun X hX ↦ ?_⟩
  let S := (Finset.range (X + 1)).filter fun k ↦ 2 ^ (3 * k) ≤ X
  have h6 : 6 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have : 18 ≤ 2 ^ 18 := by decide
    omega), hX⟩
  obtain ⟨k, hk_mem, hk_max⟩ := S.exists_mem_eq_sup ⟨6, h6⟩ id
  change S.sup id = k at hk_max
  have hk6 : 6 ≤ k := by rw [← hk_max]; exact Finset.le_sup (f := id) h6
  have hk_le : 2 ^ (3 * k) - 1 ≤ X := by
    have := (Finset.mem_filter.mp hk_mem).2; omega
  have hX_lt : X < 2 ^ (3 * k + 3) := by
    by_contra hge
    have hge' : 2 ^ (3 * (k + 1)) ≤ X := by simpa [Nat.mul_add] using Nat.le_of_not_lt hge
    have hk1_lt : k + 1 < X + 1 := by
      have : k + 1 < 2 ^ (3 * (k + 1)) := Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hk1_mem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hge'⟩
    have : k + 1 ≤ S.sup id := Finset.le_sup (f := id) hk1_mem
    omega
  have hA_ge : 2 ^ (2 * k) ≤ A.natCount X := by
    have h1 := A.natCount_mono hk_le
    rw [bitSet_natCount_pow_sub_one] at h1
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hcard_P k)).trans h1
  have hch : 2 ^ (4 * k - 2) ≤ Nat.choose (2 ^ (2 * k)) 2 := by
    rw [Nat.choose_two_right]
    have hp : 16 ≤ 2 ^ (2 * k) :=
      (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ 2 * k))
    have h4 : 4 * 2 ^ (4 * k - 2) = 2 ^ (2 * k) * 2 ^ (2 * k) := by
      calc 4 * 2 ^ (4 * k - 2) = 2 ^ 2 * 2 ^ (4 * k - 2) := by norm_num
        _ = 2 ^ (2 + (4 * k - 2)) := (pow_add 2 2 (4 * k - 2)).symm
        _ = 2 ^ (2 * k + 2 * k) := by rw [show 2 + (4 * k - 2) = 2 * k + 2 * k by omega]
        _ = 2 ^ (2 * k) * 2 ^ (2 * k) := pow_add 2 (2 * k) (2 * k)
    have hsub : 2 ^ (2 * k) - 1 + 1 = 2 ^ (2 * k) := by omega
    have hmul : 2 * 2 ^ (4 * k - 2) ≤ 2 ^ (2 * k) * (2 ^ (2 * k) - 1) := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
  have h4k : 2 ^ (3 * k + 3) ≤ 2 ^ (4 * k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h_all : X < Nat.choose (A.natCount X) 2 :=
    hX_lt.trans_le (h4k.trans (hch.trans (Nat.choose_le_choose 2 hA_ge)))
  omega

end Errata

end Papers.arxiv_2208_11357
