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

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods

import PaperLib.InformationTheory.Coding.IrreducibleCyclic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2203_11567.WeightEnumerator
import Papers.arxiv_2203_11567.WeightEnumeratorLemSix

/-!
# Circulant Invertibility Conjecture and Constant $b$-Symbol Weight Characterization

Formalization of the end of Section 3 of `arXiv:2203.11567v1`:
* proof of the paper's circulant invertibility conjecture (`main.tex:641–645`) via multiplicative
  characters and Gauss-sum norm `‖g(ψ^r, χ₁)‖² = Q`;
* `Theorem 14` (, `main.tex:554–558`), characterizing constant $b$-symbol weight
  irreducible cyclic codes `C(Q, N)` of dimension `m` (`k₀ = m`) by equality of the counts
  `#U(b, i, N₁)` across all `i < N₁`, together with the constant weight `(q^b - 1) Q / (q^b N)`;
* the `N₁ = 1` specialization (`main.tex:639`) for `1 ≤ b ≤ m`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2203_11567.isUnit_gaussianPeriodCirculant`: unconditional invertibility of
  `gaussianPeriodCirculant p FQ k α` for every `k ∣ Q - 1` and primitive `α : FQˣ`.
* `Papers.arxiv_2203_11567.circulantInvertibilityConjecture`,
  `Papers.arxiv_2203_11567.circulantInvertibilityConjecture_def`,
  `Papers.arxiv_2203_11567.circulantInvertibilityConjecture_holds`: statement and proof of
  Conjecture 15 (`main.tex:643–645`).
* `Papers.arxiv_2203_11567.bSymbolWeight_eq_of_card_uSet_const`,
  `Papers.arxiv_2203_11567.isConstantBSymbolWeight_irrCyclicCode_iff`,
  `Papers.arxiv_2203_11567.bSymbolWeight_eq_of_isConstantBSymbolWeight_irrCyclicCode`:
  Theorem 14 (, `main.tex:554–558`) and its constant-weight formula.
* `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_eq_of_n1Param_eq_one`:
  `N₁ = 1` specialization (`main.tex:639`) for `1 ≤ b ≤ m`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 3):
  * Theorem 14 (, L554–558): `isConstantBSymbolWeight_irrCyclicCode_iff`,
    `bSymbolWeight_eq_of_isConstantBSymbolWeight_irrCyclicCode`.
  * `N₁ = 1` remark (L639): `bSymbolWeight_irrCyclicWord_eq_of_n1Param_eq_one`.
  * Conjecture 15 (L641–645): `isUnit_gaussianPeriodCirculant`,
    `circulantInvertibilityConjecture`, `circulantInvertibilityConjecture_holds`.
-/

public section

namespace Papers.arxiv_2203_11567

open Finset

/-! ### Proof of the Circulant Invertibility Conjecture (`main.tex:641–645`) -/

section CirculantInvertibility

private lemma isPrimitiveRoot_mulChar_eval {FQ : Type*} [Field FQ] [Finite FQ]
    {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α) {ψ : MulChar FQ ℂ} (hψ : orderOf ψ = k) :
    IsPrimitiveRoot (ψ (α : FQ)) k := by
  have hk_pos : 0 < k := by rw [← hψ]; exact MulChar.orderOf_pos ψ
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [← ψ.pow_apply' hk_pos.ne', ← hψ, pow_orderOf_eq_one, MulChar.one_apply (Units.isUnit α)]
  · rw [← hψ]
    refine orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff (g := α) (fun x ↦ ?_) (ψ ^ m) 1).mpr ?_)
    · rw [isPrimitiveElem_iff] at hα
      rw [hα]
      exact Subgroup.mem_top x
    · rw [MulChar.one_apply (Units.isUnit α)]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rwa [ψ.pow_apply' hm_pos.ne']

/-- **Invertibility of the Gaussian period circulant (`main.tex:643–645`)**: for every prime-power
finite field `FQ` of characteristic `p`, divisor `k ∣ Q - 1`, and primitive `α : FQˣ`,
`gaussianPeriodCirculant p FQ k α` is a unit in `Matrix (Fin k) (Fin k) ℂ`. -/
theorem isUnit_gaussianPeriodCirculant (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} (hk : k ∣ Fintype.card FQ - 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) :
    IsUnit (gaussianPeriodCirculant p FQ k α) := by
  have _ : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  have hk_pos : 0 < k := (pos_of_dvd_card_sub_one hk).1
  have _ : NeZero k := ⟨hk_pos.ne'⟩
  obtain ⟨ψ, hψ⟩ :=
    MulChar.exists_mulChar_orderOf FQ hk (Complex.isPrimitiveRoot_exp k hk_pos.ne')
  let ω : ℂ := ψ (α : FQ)
  have hω : IsPrimitiveRoot ω k := isPrimitiveRoot_mulChar_eval hα hψ
  rw [isUnit_matrix_gaussianPeriodCirculant_iff p FQ k α hω]
  intro i
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · have hsum : ∑ r : Fin k, gaussianPeriod p FQ k α r.1 * (ω ^ i.1) ^ r.1 = -1 := by
      simp only [hi0, pow_zero, one_pow, mul_one, Fin.sum_univ_eq_sum_range]
      exact sum_gaussianPeriod p hα hk
    rw [hsum]
    norm_num
  · have hχ_ne : ψ ^ i.1 ≠ 1 := fun h1 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hψ] at hdvd
      have hle := Nat.le_of_dvd hi_pos hdvd
      omega
    have hgs : ∑ r : Fin k, gaussianPeriod p FQ k α r.1 * (ω ^ i.1) ^ r.1 =
        gaussSum (ψ ^ i.1) (FiniteField.traceAddChar p FQ) := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ gaussianPeriod p FQ k α r * (ω ^ i.1) ^ r)]
      have hterm : ∀ r ∈ Finset.range k,
          gaussianPeriod p FQ k α r * (ω ^ i.1) ^ r =
            ∑ x ∈ cyclotomicClass FQ k α r,
              (ψ ^ i.1) x * FiniteField.traceAddChar p FQ x := by
        intro r _
        rw [gaussianPeriod_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [mem_cyclotomicClass_iff hα hk] at hx
        rcases hx with ⟨t, rfl⟩
        have hψx : (ψ ^ i.1) ((α : FQ) ^ (r + k * t)) = (ω ^ i.1) ^ r := by
          rw [map_pow, ψ.pow_apply' hi_pos.ne', show ψ (α : FQ) = ω from rfl, pow_add,
            pow_mul (ω ^ i.1) k t, pow_right_comm ω i.1 k, hω.pow_eq_one, one_pow, one_pow,
            mul_one]
        rw [hψx, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      have hdisj : Set.Pairwise (Finset.range k : Set ℕ)
          (fun a b ↦ Disjoint (cyclotomicClass FQ k α a) (cyclotomicClass FQ k α b)) :=
        fun _ ha _ hb hne ↦
          disjoint_cyclotomicClass hα hk (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne
      rw [← Finset.sum_biUnion hdisj, biUnion_cyclotomicClass_eq_erase_zero hα hk, gaussSum]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset FQ)
        (fun x ↦ (ψ ^ i.1) x * FiniteField.traceAddChar p FQ x) (Finset.mem_univ (0 : FQ))
      have h0 : (ψ ^ i.1) (0 : FQ) * FiniteField.traceAddChar p FQ 0 = 0 := by
        simp [MulChar.map_zero]
      rw [h0, zero_add] at hadd
      exact hadd
    rw [hgs]
    intro h0
    have hsq := TauCeti.norm_gaussSum_sq hχ_ne (FiniteField.isPrimitive_traceAddChar p FQ)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp hsq.symm)

/-- **Circulant invertibility conjecture (`main.tex:643–645`)**: for every finite field `FQ` of
characteristic `p`, divisor `k ∣ Q - 1`, and primitive element `α : FQˣ`, the circulant matrix
`gaussianPeriodCirculant p FQ k α` is invertible. -/
def circulantInvertibilityConjecture.{u} : Prop :=
  ∀ (p : ℕ) [NeZero p] (FQ : Type u) [Field FQ] [Fintype FQ] [DecidableEq FQ] [CharP FQ p]
    (k : ℕ), k ∣ Fintype.card FQ - 1 → ∀ α : FQˣ, IsPrimitiveElem α →
      IsUnit (gaussianPeriodCirculant p FQ k α)

/-- Definitional expansion of `circulantInvertibilityConjecture`. -/
theorem circulantInvertibilityConjecture_def.{u} :
    circulantInvertibilityConjecture.{u} =
      ∀ (p : ℕ) [NeZero p] (FQ : Type u) [Field FQ] [Fintype FQ] [DecidableEq FQ] [CharP FQ p]
        (k : ℕ), k ∣ Fintype.card FQ - 1 → ∀ α : FQˣ, IsPrimitiveElem α →
          IsUnit (gaussianPeriodCirculant p FQ k α) := by
  rfl

/-- Proof of `circulantInvertibilityConjecture` (`main.tex:643–645`). -/
theorem circulantInvertibilityConjecture_holds.{u} : circulantInvertibilityConjecture.{u} :=
  fun p _ _ _ _ _ _ _ hk _ hα ↦ isUnit_gaussianPeriodCirculant p hk hα

end CirculantInvertibility

/-! ### Theorem 14 (, `L554–558`) and `N₁ = 1` (`L639`) -/

section ConstantWeight

private lemma sum_gaussianPeriod_add_left (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} (hk : k ∣ Fintype.card FQ - 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) (i : ℕ) :
    ∑ j ∈ Finset.range k, gaussianPeriod p FQ k α (i + j) = -1 := by
  have hk_pos : 0 < k := (pos_of_dvd_card_sub_one hk).1
  have _ : NeZero k := ⟨hk_pos.ne'⟩
  let i₀ : Fin k := ⟨i % k, Nat.mod_lt i hk_pos⟩
  rw [← Fin.sum_univ_eq_sum_range]
  have hcongr : ∑ j : Fin k, gaussianPeriod p FQ k α (i + j.1) =
      ∑ j : Fin k, gaussianPeriod p FQ k α (i₀ + j).1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← gaussianPeriod_mod p hα hk (i + j.1), ← gaussianPeriod_mod p hα hk (i₀ + j).1]
    congr 1
    change (i + j.1) % k = ((i % k + j.1) % k) % k
    rw [Nat.mod_mod, Nat.mod_add_mod]
  rw [hcongr, Fintype.sum_equiv (Equiv.addLeft i₀)
    (fun j : Fin k ↦ gaussianPeriod p FQ k α (i₀ + j).1)
    (fun r : Fin k ↦ gaussianPeriod p FQ k α r.1) (fun _ ↦ rfl), Fin.sum_univ_eq_sum_range]
  exact sum_gaussianPeriod p hα hk

private lemma bSymbolWeight_irrCyclicWord_eq_of_card_uSet_const {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ]
    {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hb1 : 1 ≤ b) (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N))
    (hconst : ∀ i < n1Param Fq FQ N, ∀ j < n1Param Fq FQ N,
      (uSet Fq FQ N α b i (n1Param Fq FQ N)).card =
        (uSet Fq FQ N α b j (n1Param Fq FQ N)).card)
    {β : FQ} (hβ : β ≠ 0) :
    Fintype.card Fq ^ b * N * TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) =
      (Fintype.card Fq ^ b - 1) * Fintype.card FQ := by
  classical
  obtain ⟨p, _⟩ := CharP.exists FQ
  have _ : NeZero p := ⟨(CharP.char_is_prime FQ p).ne_zero⟩
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set N₁ := n1Param Fq FQ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hq_pos : 0 < q := Fintype.card_pos
  have hQ_pos : 0 < Q := Fintype.card_pos
  have hqb_pos : 0 < q ^ b := pow_pos hq_pos b
  have hmem_erase : β ∈ (Finset.range N₁).biUnion (cyclotomicClass FQ N₁ α) := by
    rw [biUnion_cyclotomicClass_eq_erase_zero hα hN1.2.2.1]
    exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
  obtain ⟨i, _, hβi⟩ := Finset.mem_biUnion.mp hmem_erase
  have hw := bSymbolWeight_irrCyclicWord_eq_sum_card_uSet p hN hα hb1 hbk hβi
  have hsum_u : N₁ * (uSet Fq FQ N α b 0 N₁).card = q ^ b - 1 := by
    have hsum := sum_card_uSet_eq hN hα hbk
    have hcongr : ∑ j ∈ Finset.range N₁, (uSet Fq FQ N α b j N₁).card =
        ∑ _ ∈ Finset.range N₁, (uSet Fq FQ N α b 0 N₁).card :=
      Finset.sum_congr rfl fun j hj ↦ hconst j (Finset.mem_range.mp hj) 0 hN1.2.2.2
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    exact hsum
  have hsum_gp : ∑ j ∈ Finset.range N₁,
      ((uSet Fq FQ N α b j N₁).card : ℂ) * gaussianPeriod p FQ N₁ α (i + j) =
      -((uSet Fq FQ N α b 0 N₁).card : ℂ) := by
    have hcongr : ∑ j ∈ Finset.range N₁,
        ((uSet Fq FQ N α b j N₁).card : ℂ) * gaussianPeriod p FQ N₁ α (i + j) =
        ∑ j ∈ Finset.range N₁,
          ((uSet Fq FQ N α b 0 N₁).card : ℂ) * gaussianPeriod p FQ N₁ α (i + j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hconst j (Finset.mem_range.mp hj) 0 hN1.2.2.2]
    rw [hcongr, ← Finset.mul_sum, sum_gaussianPeriod_add_left p hN1.2.2.1 hα i, mul_neg_one]
  rw [hsum_gp] at hw
  dsimp only [q, Q, N₁] at hw hqb_pos hN_pos hQ_pos hsum_u ⊢
  have hden_ne : ((Fintype.card Fq ^ b * N : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hqb_pos hN_pos).ne'
  have hmul := congrArg (· * ((Fintype.card Fq ^ b * N : ℕ) : ℂ)) hw
  rw [sub_mul, div_mul_cancel₀ _ hden_ne,
    mul_right_comm _ _ ((Fintype.card Fq ^ b * N : ℕ) : ℂ), div_mul_cancel₀ _ hden_ne] at hmul
  have hN1_u : (n1Param Fq FQ N : ℂ) * ((uSet Fq FQ N α b 0 (n1Param Fq FQ N)).card : ℂ) =
      ((Fintype.card Fq ^ b - 1 : ℕ) : ℂ) := by
    exact_mod_cast hsum_u
  have hQ_c : ((Fintype.card FQ - 1 : ℕ) : ℂ) + 1 = (Fintype.card FQ : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hQ_pos
  have hC : ((Fintype.card Fq ^ b * N *
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (((Fintype.card Fq ^ b - 1) * Fintype.card FQ : ℕ) : ℂ) := by
    push_cast at hmul ⊢
    linear_combination hmul + ((Fintype.card Fq ^ b - 1 : ℕ) : ℂ) * hQ_c + hN1_u
  exact Nat.cast_injective hC

/-- Sufficiency half and constant-weight formula for Theorem 14: whenever `#U(b, i, N₁)` is
constant across `i < N₁` (for `1 ≤ b ≤ k₀`), `q^b * N ∣ (q^b - 1) * Q` and every nonzero
codeword `c ∈ C(Q, N)` has $b$-symbol weight `(q^b - 1) * Q / (q^b * N)`. -/
theorem bSymbolWeight_eq_of_card_uSet_const {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hb1 : 1 ≤ b) (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N))
    (hconst : ∀ i < n1Param Fq FQ N, ∀ j < n1Param Fq FQ N,
      (uSet Fq FQ N α b i (n1Param Fq FQ N)).card =
        (uSet Fq FQ N α b j (n1Param Fq FQ N)).card) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      ∀ c ∈ irrCyclicCode Fq FQ N α, c ≠ 0 →
        TauCeti.bSymbolWeight b c =
          (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hden_pos : 0 < Fintype.card Fq ^ b * N :=
    Nat.mul_pos (pow_pos Fintype.card_pos b) hN_pos
  have hne_bot : irrCyclicCode Fq FQ N α ≠ ⊥ := by
    intro hbot
    have hfin := finrank_irrCyclicCode (Fq := Fq) hα hN
    rw [hbot, finrank_bot] at hfin
    exact (qOrderMod_pos Fq FQ hN).ne' hfin.symm
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨β₀, hβ₀_eq⟩ := mem_irrCyclicCode_iff.mp hc₀_mem
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ hc₀_ne (by rw [← hβ₀_eq, h0, map_zero])
  have hmul₀ := bSymbolWeight_irrCyclicWord_eq_of_card_uSet_const hN hα hb1 hbk hconst hβ₀_ne
  refine ⟨⟨TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β₀), hmul₀.symm⟩, ?_⟩
  intro c hc_mem hc_ne
  obtain ⟨β, rfl⟩ := mem_irrCyclicCode_iff.mp hc_mem
  have hβ_ne : β ≠ 0 := fun h0 ↦ hc_ne (by rw [h0, map_zero])
  have hmul := bSymbolWeight_irrCyclicWord_eq_of_card_uSet_const hN hα hb1 hbk hconst hβ_ne
  rw [← hmul, Nat.mul_div_cancel_left _ hden_pos]

/-- **Theorem 14 (, `main.tex:554–558`)**: when `C(Q, N)` has full dimension
`k₀ = m`, for any `1 ≤ b ≤ m`, `C(Q, N)` is a constant $b$-symbol weight code if and only if
`#U(b, i, N₁) = #U(b, j, N₁)` for all `i, j < N₁`. -/
theorem isConstantBSymbolWeight_irrCyclicCode_iff {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    (∃ w : ℕ, ∀ c ∈ irrCyclicCode Fq FQ N α, c ≠ 0 → TauCeti.bSymbolWeight b c = w) ↔
      ∀ i < n1Param Fq FQ N, ∀ j < n1Param Fq FQ N,
        (uSet Fq FQ N α b i (n1Param Fq FQ N)).card =
          (uSet Fq FQ N α b j (n1Param Fq FQ N)).card := by
  have hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by rwa [hk0]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, _⟩ := CharP.exists FQ
    have _ : NeZero p := ⟨(CharP.char_is_prime FQ p).ne_zero⟩
    set q := Fintype.card Fq
    set Q := Fintype.card FQ
    set N₁ := n1Param Fq FQ N
    have hN1 := n1Param_dvd_and_pos Fq FQ hN
    have _ : NeZero N₁ := ⟨hN1.2.2.2.ne'⟩
    have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
    let A : Matrix (Fin N₁) (Fin N₁) ℂ := gaussianPeriodCirculant p FQ N₁ α
    let u : Fin N₁ → ℂ := fun j ↦ ((uSet Fq FQ N α b j.1 N₁).card : ℂ)
    have hmulVec_eq : ∀ i : Fin N₁, A.mulVec u (-i) =
        ∑ j ∈ Finset.range N₁, ((uSet Fq FQ N α b j N₁).card : ℂ) *
          gaussianPeriod p FQ N₁ α (i.1 + j) := by
      intro i
      rw [Matrix.mulVec_apply, dotProduct, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [A, u]
      rw [Matrix.row_apply, gaussianPeriodCirculant_apply, mul_comm,
        ← gaussianPeriod_mod p hα hN1.2.2.1 (i.1 + j.1),
        show (j - -i : Fin N₁).1 = (i.1 + j.1) % N₁ by rw [sub_neg_eq_add, add_comm j i]; rfl]
    have hconst_vec : ∀ i : Fin N₁, A.mulVec u (-i) = A.mulVec u 0 := by
      have hval : ∀ i : Fin N₁,
          ((w : ℂ) = (((q ^ b - 1) * (Q - 1) : ℕ) : ℂ) / ((q ^ b * N : ℕ) : ℂ) -
            (N₁ : ℂ) / ((q ^ b * N : ℕ) : ℂ) * A.mulVec u (-i)) := by
        intro i
        have hcard_pos : 0 < (cyclotomicClass FQ N₁ α i.1).card := by
          rw [card_cyclotomicClass hα hN1.2.2.1]
          exact (pos_of_dvd_card_sub_one hN1.2.2.1).2
        obtain ⟨β, hβi⟩ := Finset.card_pos.mp hcard_pos
        have hβ_ne : β ≠ 0 := by
          rw [mem_cyclotomicClass_iff hα hN1.2.2.1] at hβi
          rcases hβi with ⟨t, rfl⟩
          exact pow_ne_zero _ α.ne_zero
        have hc_ne : irrCyclicWord Fq FQ N α β ≠ 0 := fun h0 ↦
          hβ_ne (irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0 (by rwa [map_zero]))
        have hwc := hw _ (mem_irrCyclicCode_iff.mpr ⟨β, rfl⟩) hc_ne
        have hformula := bSymbolWeight_irrCyclicWord_eq_sum_card_uSet p hN hα hb1 hbk hβi
        rw [hwc, ← hmulVec_eq i] at hformula
        exact hformula
      have hcoef_ne : (N₁ : ℂ) / ((q ^ b * N : ℕ) : ℂ) ≠ 0 := by
        refine div_ne_zero (Nat.cast_ne_zero.mpr hN1.2.2.2.ne') ?_
        exact Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos Fintype.card_pos b) hN_pos).ne'
      intro i
      have h0 := hval 0
      have hi := hval i
      rw [neg_zero] at h0
      have hmul_eq : (N₁ : ℂ) / ((q ^ b * N : ℕ) : ℂ) * A.mulVec u (-i) =
          (N₁ : ℂ) / ((q ^ b * N : ℕ) : ℂ) * A.mulVec u 0 := by
        linear_combination hi - h0
      exact mul_left_cancel₀ hcoef_ne hmul_eq
    let c₀ : ℂ := A.mulVec u 0
    have hAu : A.mulVec u = fun _ ↦ c₀ := funext fun r ↦ by
      simpa only [neg_neg] using hconst_vec (-r)
    let v₀ : Fin N₁ → ℂ := fun _ ↦ -c₀
    have hAv₀ : A.mulVec v₀ = fun _ ↦ c₀ := by
      ext r
      rw [Matrix.mulVec_apply, dotProduct]
      have hsum_row : ∑ j : Fin N₁, A r j = -1 := by
        have hcongr : ∑ j : Fin N₁, A r j =
            ∑ k : Fin N₁, gaussianPeriod p FQ N₁ α k.1 := by
          refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun j ↦ ?_
          dsimp only [A]
          rw [gaussianPeriodCirculant_apply, Equiv.subRight_apply]
        rw [hcongr, Fin.sum_univ_eq_sum_range]
        exact sum_gaussianPeriod p hα hN1.2.2.1
      calc ∑ j : Fin N₁, A.row r j * (-c₀) = (-c₀) * ∑ j : Fin N₁, A r j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.row_apply, mul_comm]
        _ = (-c₀) * (-1) := by rw [hsum_row]
        _ = c₀ := by ring
    have hdiff : A.mulVec (u - v₀) = 0 := by rw [Matrix.mulVec_sub, hAu, hAv₀, sub_self]
    have hunit : IsUnit A := isUnit_gaussianPeriodCirculant p hN1.2.2.1 hα
    obtain ⟨B, hBA⟩ := hunit.exists_left_inv
    have huv : u - v₀ = 0 := by
      calc u - v₀ = (1 : Matrix (Fin N₁) (Fin N₁) ℂ).mulVec (u - v₀) := (Matrix.one_mulVec _).symm
        _ = (B * A).mulVec (u - v₀) := by rw [hBA]
        _ = B.mulVec (A.mulVec (u - v₀)) := (Matrix.mulVec_mulVec _ B A).symm
        _ = B.mulVec 0 := by rw [hdiff]
        _ = 0 := Matrix.mulVec_zero B
    have hu_eq : ∀ i j : Fin N₁, u i = u j := fun i j ↦ by
      have hi := sub_eq_zero.mp (congrFun huv i)
      have hj := sub_eq_zero.mp (congrFun huv j)
      exact hi.trans hj.symm
    intro i hi j hj
    exact Nat.cast_injective (hu_eq ⟨i, hi⟩ ⟨j, hj⟩)
  · intro hconst
    obtain ⟨_, hw⟩ := bSymbolWeight_eq_of_card_uSet_const hN hα hb1 hbk hconst
    exact ⟨_, hw⟩

/-- Constant $b$-symbol weight evaluation for Theorem 14 (`main.tex:557`): under `k₀ = m` and
`1 ≤ b ≤ m`, if `C(Q, N)` is a constant $b$-symbol weight code of weight `w`, then
`q^b * N ∣ (q^b - 1) * Q` and `w = (q^b - 1) * Q / (q^b * N)`. -/
theorem bSymbolWeight_eq_of_isConstantBSymbolWeight_irrCyclicCode {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    {N b w : ℕ} (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ)
    (hw : ∀ c ∈ irrCyclicCode Fq FQ N α, c ≠ 0 → TauCeti.bSymbolWeight b c = w) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      w = (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  classical
  have hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by rwa [hk0]
  have hconst :=
    (isConstantBSymbolWeight_irrCyclicCode_iff hN hα hk0 hb1 hbm).mp ⟨w, hw⟩
  obtain ⟨hdvd, hval⟩ := bSymbolWeight_eq_of_card_uSet_const hN hα hb1 hbk hconst
  refine ⟨hdvd, ?_⟩
  have h1_ne : irrCyclicWord Fq FQ N α 1 ≠ 0 := fun h0 ↦
    one_ne_zero (irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0 (by rwa [map_zero]))
  have hc1_mem : irrCyclicWord Fq FQ N α 1 ∈ irrCyclicCode Fq FQ N α :=
    mem_irrCyclicCode_iff.mpr ⟨1, rfl⟩
  exact (hw _ hc1_mem h1_ne).symm.trans (hval _ hc1_mem h1_ne)

/-- **The `N₁ = 1` constant $b$-symbol weight formula (`main.tex:639`)**: when
`n1Param Fq FQ N = 1`, for every `1 ≤ b ≤ m` and `β ≠ 0`, `q^b * N ∣ (q^b - 1) * Q` and
`w_b(c(β)) = (q^b - 1) * Q / (q^b * N)`. -/
theorem bSymbolWeight_irrCyclicWord_eq_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) {β : FQ}
    (hβ : β ≠ 0) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) =
        (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  classical
  have hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) := by rwa [hk0]
  have hconst : ∀ i < n1Param Fq FQ N, ∀ j < n1Param Fq FQ N,
      (uSet Fq FQ N α b i (n1Param Fq FQ N)).card =
        (uSet Fq FQ N α b j (n1Param Fq FQ N)).card := fun i hi j hj ↦ by
    rw [hN1] at hi hj
    rw [show i = 0 by omega, show j = 0 by omega]
  obtain ⟨hdvd, hval⟩ := bSymbolWeight_eq_of_card_uSet_const hN hα hb1 hbk hconst
  refine ⟨hdvd, hval _ (mem_irrCyclicCode_iff.mpr ⟨β, rfl⟩) ?_⟩
  exact fun h0 ↦
    hβ (irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0 (by rwa [map_zero]))

end ConstantWeight

end Papers.arxiv_2203_11567
