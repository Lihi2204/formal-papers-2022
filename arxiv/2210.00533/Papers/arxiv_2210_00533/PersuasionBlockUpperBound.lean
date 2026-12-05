module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs
public import Papers.arxiv_2210_00533.PersuasionSingleLetterBound
public import Papers.arxiv_2210_00533.PersuasionBlockCoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Blocklength Upper Bound (`≤ 1 / 4 + (n % 2) / (4 * n)`) for Binary Persuasion

This module proves the pair-code marginal identities (`sum_pairCodeMsgProb`,
`pair_alpha_sum_le_one`), shows that `blockDecoderWitness n` is a decoder best response to
`(blockEncoder n, blockRelayWitness n)` (`blockWitness_decoderBestResponse`), establishes uniform
lower and upper bounds across all relay-decoder best responses to `blockEncoder n`
(`blockEncoder_any_costs`), and deduces `encoderBlockCost n ... 1 1 ≤ 1 / 4 + (n % 2) / (4 * n)`
for all `n ≥ 1` (`encoderBlockCost_persuasion_le` and `encoderBlockCost_persuasion_two_le`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

private lemma persuasionC1_apply (u v : Fin 2) :
    persuasionC1 u v = if u = v then 0 else 1 := rfl

private lemma persuasionC2_apply (u v : Fin 2) :
    persuasionC2 u v = if u = 1 ∧ v = 1 then 0 else 1 := rfl

private lemma persuasionC3_apply (u v : Fin 2) :
    persuasionC3 u v = if u = 0 then (if v = 0 then 0 else 3) else (if v = 0 then 2 else 0) := rfl

private lemma sum_pmf_toReal_ub {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ ↦ PMF.apply_ne_top p x
  have hsum : ∑ x : X, p x = 1 := by
    have ht : ∑' x : X, p x = 1 := PMF.tsum_coe p
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Marginal probabilities `(1/4, 1/4, 1/2)` of pair symbols `{0, 1, 2}` summed over `m₂`. -/
lemma sum_pairCodeMsgProb (n : ℕ) (j : Fin (n / 2)) (μ : RelayStrategy n 1 1) :
    (∑ m₂ : Fin (msgCard n 1), pairCodeMsgProb n j μ 0 m₂ = 1 / 4) ∧
    (∑ m₂ : Fin (msgCard n 1), pairCodeMsgProb n j μ 1 m₂ = 1 / 4) ∧
    (∑ m₂ : Fin (msgCard n 1), pairCodeMsgProb n j μ 2 m₂ = 1 / 2) := by
  classical
  have hsum_u : ∀ c : Fin 3,
      (∑ m₂ : Fin (msgCard n 1), pairCodeMsgProb n j μ c m₂) =
      ∑ u : Fin n → Fin 2,
        if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = c then
          (1 / 2 : ℝ) ^ n
        else 0 := by
    intro c
    simp_rw [pairCodeMsgProb_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hc
    · rw [Finset.sum_comm]
      have h1 : ∀ m₁ : Fin (msgCard n 1),
          (∑ m₂ : Fin (msgCard n 1),
            (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal) =
          (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal := by
        intro m₁
        rw [← Finset.mul_sum, sum_pmf_toReal_ub, mul_one]
      simp_rw [h1, ← Finset.mul_sum, sum_pmf_toReal_ub, mul_one]
    · simp
  let t₀ : Fin n := ⟨2 * j.val, by omega⟩
  let t₁ : Fin n := ⟨2 * j.val + 1, by omega⟩
  have hne_t : t₀ ≠ t₁ := by
    intro h
    have : t₀.val = t₁.val := congrArg Fin.val h
    dsimp [t₀, t₁] at this
    omega
  have hcount : ∀ a b : Fin 2,
      (∑ u : Fin n → Fin 2, if u t₀ = a ∧ u t₁ = b then (1 / 2 : ℝ) ^ n else 0) = 1 / 4 := by
    intro a b
    let e : (Fin (n / 2) → (Fin 2 × Fin 2)) × (Fin (n % 2) → Fin 2) ≃ (Fin n → Fin 2) :=
      (sumFinSplitEquiv n).symm
    rw [← Fintype.sum_equiv e
      (fun x ↦ if e x t₀ = a ∧ e x t₁ = b then (1 / 2 : ℝ) ^ n else 0)
      (fun u ↦ if u t₀ = a ∧ u t₁ = b then (1 / 2 : ℝ) ^ n else 0)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have ht0 : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
        e (p, tail) t₀ = (p j).1 := fun p tail ↦ by
      have hlt : 2 * j.val < 2 * (n / 2) := by omega
      have hmod : (2 * j.val) % 2 = 0 := by omega
      have hq : (⟨(2 * j.val) / 2, by omega⟩ : Fin (n / 2)) = j := by ext; simp
      dsimp [e, t₀]
      rw [sumFinSplitEquiv_symm_apply, dite_eq_left hlt, ite_eq_left hmod, hq]
    have ht1 : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
        e (p, tail) t₁ = (p j).2 := fun p tail ↦ by
      have hlt : 2 * j.val + 1 < 2 * (n / 2) := by omega
      have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hq : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin (n / 2)) = j := by ext; simp; omega
      dsimp [e, t₁]
      rw [sumFinSplitEquiv_symm_apply, dite_eq_left hlt, ite_eq_right hmod, hq]
    simp_rw [ht0, ht1]
    have hinner : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2),
        (∑ _tail : Fin (n % 2) → Fin 2,
          if (p j).1 = a ∧ (p j).2 = b then (1 / 2 : ℝ) ^ n else 0) =
        if p j = (a, b) then (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0 := by
      intro p
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      split_ifs with h1 h2 h2
      · simp [nsmul_eq_mul]
      · exfalso
        exact h2 (Prod.ext h1.1 h1.2)
      · exfalso
        exact h1 ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
      · simp
    simp_rw [hinner]
    let eqP : (Fin (n / 2) → (Fin 2 × Fin 2)) ≃
        ((Fin 2 × Fin 2) × ({ i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2))) :=
      { toFun := fun p ↦ (p j, fun i ↦ p i.1)
        invFun := fun ⟨ab, rest⟩ i ↦ if h : i = j then ab else rest ⟨i, h⟩
        left_inv := fun p ↦ by
          ext i
          · by_cases h : i = j
            · subst h; simp
            · simp [h]
          · by_cases h : i = j
            · subst h; simp
            · simp [h]
        right_inv := fun ⟨ab, rest⟩ ↦ by
          refine Prod.ext (by simp) (funext fun x ↦ ?_)
          have hx : (x : Fin (n / 2)) ≠ j := x.2
          simp [hx] }
    rw [Fintype.sum_equiv eqP
      (fun p ↦ if p j = (a, b) then (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0)
      (fun x ↦ if x.1 = (a, b) then (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hconst_r : ∀ x : Fin 2 × Fin 2,
        (∑ _rest : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2),
          if x = (a, b) then (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0) =
        if x = (a, b) then
          (4 : ℝ) ^ (n / 2 - 1) * ((2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n)
        else 0 := by
      intro x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
      split_ifs
      · simp [nsmul_eq_mul]
      · simp
    simp only [hconst_r, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
    have hn2 : 2 ≤ n := by omega
    have h4 : (4 : ℝ) ^ (n / 2 - 1) = (2 : ℝ) ^ (2 * (n / 2 - 1)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hn_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * (n / 2 - 1)) * (2 : ℝ) ^ (n % 2) * (2 : ℝ) ^ 2 := by
      rw [← pow_add, ← pow_add, show 2 * (n / 2 - 1) + n % 2 + 2 = n by omega]
    rw [h4, one_div, inv_pow, hn_eq, mul_inv, mul_inv]
    field_simp
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_u 0]
    have heq : ∀ u : Fin n → Fin 2,
        (if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = 0 then
          (1 / 2 : ℝ) ^ n else 0) =
        if u t₀ = 0 ∧ u t₁ = 1 then (1 / 2 : ℝ) ^ n else 0 := by
      intro u
      change (if pairCode (u t₀) (u t₁) = 0 then (1 / 2 : ℝ) ^ n else 0) =
        if u t₀ = 0 ∧ u t₁ = 1 then (1 / 2 : ℝ) ^ n else 0
      rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with hu0 | hu0 <;>
        rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with hu1 | hu1 <;>
        simp [pairCode_apply, hu0, hu1]
    simp_rw [heq]
    exact hcount 0 1
  · rw [hsum_u 1]
    have heq : ∀ u : Fin n → Fin 2,
        (if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = 1 then
          (1 / 2 : ℝ) ^ n else 0) =
        if u t₀ = 1 ∧ u t₁ = 0 then (1 / 2 : ℝ) ^ n else 0 := by
      intro u
      change (if pairCode (u t₀) (u t₁) = 1 then (1 / 2 : ℝ) ^ n else 0) =
        if u t₀ = 1 ∧ u t₁ = 0 then (1 / 2 : ℝ) ^ n else 0
      rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with hu0 | hu0 <;>
        rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with hu1 | hu1 <;>
        simp [pairCode_apply, hu0, hu1]
    simp_rw [heq]
    exact hcount 1 0
  · rw [hsum_u 2]
    have heq : ∀ u : Fin n → Fin 2,
        (if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = 2 then
          (1 / 2 : ℝ) ^ n else 0) =
        (if u t₀ = 0 ∧ u t₁ = 0 then (1 / 2 : ℝ) ^ n else 0) +
        (if u t₀ = 1 ∧ u t₁ = 1 then (1 / 2 : ℝ) ^ n else 0) := by
      intro u
      change (if pairCode (u t₀) (u t₁) = 2 then (1 / 2 : ℝ) ^ n else 0) =
        (if u t₀ = 0 ∧ u t₁ = 0 then (1 / 2 : ℝ) ^ n else 0) +
        (if u t₀ = 1 ∧ u t₁ = 1 then (1 / 2 : ℝ) ^ n else 0)
      rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with hu0 | hu0 <;>
        rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with hu1 | hu1 <;>
        simp [pairCode_apply, hu0, hu1]
    simp_rw [heq, Finset.sum_add_distrib]
    rw [hcount 0 0, hcount 1 1]
    norm_num

/-- For any decoder best response `τ` to `(blockEncoder n, μ)`, on any message `m₂` with positive
probability for pair `j`, the sum of decoder marginal `1`-probabilities `α₀ + α₁` is at most `1`. -/
lemma pair_alpha_sum_le_one (n : ℕ) (hn : 1 ≤ n) (j : Fin (n / 2))
    (μ : RelayStrategy n 1 1) (τ : DecoderStrategy (Fin 2) n 1)
    (hτ : τ ∈ decoderBestResponse n persuasionPU persuasionC3 (blockEncoder n) μ)
    (m₂ : Fin (msgCard n 1))
    (hm_pos : 0 < pairCodeMsgProb n j μ 0 m₂ + pairCodeMsgProb n j μ 1 m₂ +
      pairCodeMsgProb n j μ 2 m₂) :
    coordMargAlpha n τ ⟨2 * j.val, by omega⟩ m₂ +
      coordMargAlpha n τ ⟨2 * j.val + 1, by omega⟩ m₂ ≤ 1 := by
  let t₀ : Fin n := ⟨2 * j.val, by omega⟩
  let t₁ : Fin n := ⟨2 * j.val + 1, by omega⟩
  have hic0 := decoderBestResponse_persuasion_ic n hn (blockEncoder n) μ τ hτ t₀ m₂
  have hic1 := decoderBestResponse_persuasion_ic n hn (blockEncoder n) μ τ hτ t₁ m₂
  obtain ⟨hjt01, hjt00, hjt11, hjt10⟩ :=
    jointBitMsgProb_in_terms_of_pairCodeMsgProb n j μ m₂
  set r₀ := pairCodeMsgProb n j μ 0 m₂
  set r₁ := pairCodeMsgProb n j μ 1 m₂
  set r₂ := pairCodeMsgProb n j μ 2 m₂
  set α₀ := coordMargAlpha n τ t₀ m₂
  set α₁ := coordMargAlpha n τ t₁ m₂
  have hα₀_le : α₀ ≤ 1 := (coordMargAlpha_mem_Icc n τ t₀ m₂).2
  have hα₁_le : α₁ ≤ 1 := (coordMargAlpha_mem_Icc n τ t₁ m₂).2
  rw [hjt00, hjt01] at hic0
  rw [hjt10, hjt11] at hic1
  by_contra hgt
  push Not at hgt
  have hα₀_pos : 0 < α₀ := by linarith
  have hα₁_pos : 0 < α₁ := by linarith
  have hle0 : 3 * (r₀ + (1 / 2 : ℝ) * r₂) ≤ 2 * (r₁ + (1 / 2 : ℝ) * r₂) :=
    le_of_mul_le_mul_right hic0 hα₀_pos
  have hle1 : 3 * (r₁ + (1 / 2 : ℝ) * r₂) ≤ 2 * (r₀ + (1 / 2 : ℝ) * r₂) :=
    le_of_mul_le_mul_right hic1 hα₁_pos
  linarith

private lemma leftover_alpha_eq_zero (n : ℕ) (hn : 1 ≤ n) (hn_odd : n % 2 = 1)
    (μ : RelayStrategy n 1 1) (τ : DecoderStrategy (Fin 2) n 1)
    (hτ : τ ∈ decoderBestResponse n persuasionPU persuasionC3 (blockEncoder n) μ)
    (m₂ : Fin (msgCard n 1))
    (hm_pos : 0 < jointBitMsgProb n (blockEncoder n) μ ⟨2 * (n / 2), by omega⟩ 1 m₂) :
    coordMargAlpha n τ ⟨2 * (n / 2), by omega⟩ m₂ = 0 := by
  let t_last : Fin n := ⟨2 * (n / 2), by omega⟩
  have hic := decoderBestResponse_persuasion_ic n hn (blockEncoder n) μ τ hτ t_last m₂
  have heq := leftoverBitMsgProb_eq n hn_odd μ m₂
  dsimp only at heq
  rw [heq] at hic
  have hα_nn : 0 ≤ coordMargAlpha n τ t_last m₂ := (coordMargAlpha_mem_Icc n τ t_last m₂).1
  nlinarith

/-- The witness decoder strategy `blockDecoderWitness n` is a best response to
`(blockEncoder n, blockRelayWitness n)`. -/
lemma blockWitness_decoderBestResponse (n : ℕ) (hn : 1 ≤ n) :
    blockDecoderWitness n ∈ decoderBestResponse n persuasionPU persuasionC3
      (blockEncoder n) (blockRelayWitness n) := by
  classical
  rw [mem_decoderBestResponse_iff]
  intro τ'
  rw [longRunCost_persuasion_eq n, longRunCost_persuasion_eq n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm_le : ∀ t : Fin n, ∀ m₂ : Fin (msgCard n 1),
      (∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n 1),
        ((1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal) *
          (if u t = 0 then (1 - coordMargAlpha n (blockDecoderWitness n) t m₂) * persuasionC3 0 0 +
            coordMargAlpha n (blockDecoderWitness n) t m₂ * persuasionC3 0 1
          else (1 - coordMargAlpha n (blockDecoderWitness n) t m₂) * persuasionC3 1 0 +
            coordMargAlpha n (blockDecoderWitness n) t m₂ * persuasionC3 1 1)) ≤
      (∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n 1),
        ((1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal) *
          (if u t = 0 then (1 - coordMargAlpha n τ' t m₂) * persuasionC3 0 0 +
            coordMargAlpha n τ' t m₂ * persuasionC3 0 1
          else (1 - coordMargAlpha n τ' t m₂) * persuasionC3 1 0 +
            coordMargAlpha n τ' t m₂ * persuasionC3 1 1)) := by
    intro t m₂
    let p₀ := jointBitMsgProb n (blockEncoder n) (blockRelayWitness n) t 0 m₂
    let p₁ := jointBitMsgProb n (blockEncoder n) (blockRelayWitness n) t 1 m₂
    have hrewrite : ∀ α : ℝ,
        (∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n 1),
          ((1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal) *
            (if u t = 0 then (1 - α) * persuasionC3 0 0 + α * persuasionC3 0 1
            else (1 - α) * persuasionC3 1 0 + α * persuasionC3 1 1)) =
        2 * p₁ + (3 * p₀ - 2 * p₁) * α := by
      intro α
      dsimp only [p₀, p₁]
      simp_rw [jointBitMsgProb_def]
      have hs : ∀ u : Fin n → Fin 2,
          (∑ m₁ : Fin (msgCard n 1),
            ((1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal) *
              (if u t = 0 then (1 - α) * persuasionC3 0 0 + α * persuasionC3 0 1
              else (1 - α) * persuasionC3 1 0 + α * persuasionC3 1 1)) =
          3 * α * (if u t = 0 then
            ∑ m₁, (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal *
              (blockRelayWitness n m₁ m₂).toReal else 0) +
          (2 - 2 * α) * (if u t = 1 then
            ∑ m₁, (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal *
              (blockRelayWitness n m₁ m₂).toReal else 0) := by
        intro u
        rcases (by omega : u t = 0 ∨ u t = 1) with hut | hut
        · simp [hut, persuasionC3_apply, ← Finset.sum_mul]
          ring
        · simp [hut, persuasionC3_apply, ← Finset.sum_mul]
          ring
      simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hrewrite, hrewrite]
    by_cases hm₂ : ∃ b : Fin (n / 2) → Fin 2,
        Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b) = m₂
    · obtain ⟨b, hb⟩ := hm₂
      have hinj2 : ∀ b₁ b₂ : Fin (n / 2) → Fin 2,
          Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin2Pow (n / 2) b₁) =
          Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin2Pow (n / 2) b₂) → b₁ = b₂ := fun b₁ b₂ h ↦
        (equivFin2Pow (n / 2)).injective (Fin.castLE_injective _ h)
      have hinj3 : ∀ s₁ s₂ : Fin (n / 2) → Fin 3,
          Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin3Pow (n / 2) s₁) =
          Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin3Pow (n / 2) s₂) → s₁ = s₂ := fun s₁ s₂ h ↦
        (equivFin3Pow (n / 2)).injective (Fin.castLE_injective _ h)
      have hm₂_eq : m₂ = Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b) := hb.symm
      have hch2_any : ∀ (h : ∃ b' : Fin (n / 2) → Fin 2,
          Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin2Pow (n / 2) b') = m₂), Classical.choose h = b := fun h ↦
        hinj2 _ _ ((Classical.choose_spec h).trans hb.symm)
      have hαw : coordMargAlpha n (blockDecoderWitness n) t m₂ =
          if decodeVecOfBits n b t = 1 then 1 else 0 := by
        rw [coordMargAlpha_def, blockDecoderWitness_apply, dite_eq_left ⟨b, hb⟩, hch2_any]
        split_ifs with hvt
        · have heq1 : ∀ v : Fin n → Fin 2,
              (if v t = 1 then ((PMF.pure (decodeVecOfBits n b)) v).toReal else 0) =
              if v = decodeVecOfBits n b then 1 else 0 := by
            intro v
            by_cases hv : v = decodeVecOfBits n b
            · subst hv
              simp [hvt]
            · simp [hv]
          simp_rw [heq1]
          simp
        · refine Finset.sum_eq_zero fun v _ ↦ ?_
          split_ifs with hv1
          · have hvne : v ≠ decodeVecOfBits n b := by
              intro h
              rw [h] at hv1
              exact hvt hv1
            simp [hvne]
          · rfl
      have hrel_u : ∀ u : Fin n → Fin 2,
          (∑ m₁ : Fin (msgCard n 1),
            (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal) =
          if (∀ j : Fin (n / 2), (if encVec n u j = 0 then (0 : Fin 2) else 1) = b j) then
            (1 / 2 : ℝ) ^ n
          else 0 := by
        intro u
        set s := encVec n u
        set m₁₀ := Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) s)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₁₀)]
        have hzero : ∑ m₁ ∈ Finset.univ.erase m₁₀,
            (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal =
              0 := by
          refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_
          have hne : m₁ ≠ m₁₀ := (Finset.mem_erase.mp hm₁).1
          have henc0 : blockEncoder n u m₁ = 0 := by
            change (PMF.pure m₁₀) m₁ = 0
            simp [hne]
          rw [henc0]
          simp
        rw [hzero, add_zero]
        have henc1 : (blockEncoder n u m₁₀).toReal = 1 := by
          have he1 : blockEncoder n u = PMF.pure m₁₀ := rfl
          rw [he1]
          simp
        rw [henc1, mul_one]
        have hex3 : ∃ s' : Fin (n / 2) → Fin 3,
            Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
              (equivFin3Pow (n / 2) s') = m₁₀ := ⟨s, rfl⟩
        have hch3_any : ∀ (h : ∃ s' : Fin (n / 2) → Fin 3,
            Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
              (equivFin3Pow (n / 2) s') = m₁₀), Classical.choose h = s := fun h ↦
          hinj3 _ _ (Classical.choose_spec h)
        have hrel : blockRelayWitness n m₁₀ =
            PMF.pure (Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
              (equivFin2Pow (n / 2) (fun j ↦ if s j = 0 then 0 else 1))) := by
          rw [blockRelayWitness_apply, dite_eq_left hex3, hch3_any]
        rw [hrel, hm₂_eq]
        split_ifs with hb_eq
        · have hfn : (fun j : Fin (n / 2) ↦ if s j = 0 then (0 : Fin 2) else 1) = b :=
            funext hb_eq
          rw [hfn]
          simp
        · have hne_b : b ≠ (fun j : Fin (n / 2) ↦ if s j = 0 then (0 : Fin 2) else 1) :=
            fun h ↦ hb_eq fun j ↦ (congrFun h j).symm
          simp [hne_b]
      have hα'_bounds : 0 ≤ coordMargAlpha n τ' t m₂ ∧ coordMargAlpha n τ' t m₂ ≤ 1 :=
        coordMargAlpha_mem_Icc n τ' t m₂
      by_cases ht_pair : t.val / 2 < n / 2
      · let j : Fin (n / 2) := ⟨t.val / 2, ht_pair⟩
        have hj_val : j.val = t.val / 2 := rfl
        have hsum_01 : ∀ u₀ : Fin 2,
            jointBitMsgProb n (blockEncoder n) (blockRelayWitness n) t u₀ m₂ =
            ∑ u : Fin n → Fin 2,
              if u t = u₀ ∧
                (∀ j' : Fin (n / 2), (if encVec n u j' = 0 then (0 : Fin 2) else 1) = b j') then
                (1 / 2 : ℝ) ^ n else 0 := by
          intro u₀
          rw [jointBitMsgProb_def]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hrel_u u]
          by_cases h1 : u t = u₀ <;>
            by_cases h2 : (∀ j' : Fin (n / 2),
              (if encVec n u j' = 0 then (0 : Fin 2) else 1) = b j') <;>
            simp [h1, h2]
        let e : (Fin (n / 2) → (Fin 2 × Fin 2)) × (Fin (n % 2) → Fin 2) ≃ (Fin n → Fin 2) :=
          (sumFinSplitEquiv n).symm
        have henc_e : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
            ∀ j' : Fin (n / 2), encVec n (e (p, tail)) j' = pairCode (p j').1 (p j').2 := by
          intro p tail j'
          have hlt0 : 2 * j'.val < 2 * (n / 2) := by omega
          have hmod0 : (2 * j'.val) % 2 = 0 := by omega
          have hq0 : (⟨(2 * j'.val) / 2, by omega⟩ : Fin (n / 2)) = j' := by ext; simp
          have hlt1 : 2 * j'.val + 1 < 2 * (n / 2) := by omega
          have hmod1 : (2 * j'.val + 1) % 2 ≠ 0 := by omega
          have hq1 : (⟨(2 * j'.val + 1) / 2, by omega⟩ : Fin (n / 2)) = j' := by ext; simp; omega
          dsimp only [e]
          rw [encVec_apply, sumFinSplitEquiv_symm_apply, sumFinSplitEquiv_symm_apply,
            dite_eq_left hlt0, ite_eq_left hmod0, dite_eq_left hlt1, ite_eq_right hmod1,
            hq0, hq1]
        have het : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
            e (p, tail) t = if t.val % 2 = 0 then (p j).1 else (p j).2 := by
          intro p tail
          have hlt : t.val < 2 * (n / 2) := by omega
          dsimp only [e]
          rw [sumFinSplitEquiv_symm_apply, dite_eq_left hlt]
        let R_rest : ℝ :=
          ∑ rest : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2),
            if (∀ i : { i : Fin (n / 2) // i ≠ j },
              (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
              (1 : ℝ) else 0
        have hR_pos : 0 < R_rest := by
          let rest₀ : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2) := fun i ↦ pairDecode (b i.1)
          have hrest₀ : ∀ i : { i : Fin (n / 2) // i ≠ j },
              (if pairCode (rest₀ i).1 (rest₀ i).2 = 0 then (0 : Fin 2) else 1) = b i.1 := by
            intro i
            rcases (by omega : b i.1 = 0 ∨ b i.1 = 1) with hbi | hbi <;>
              simp [rest₀, hbi, pairDecode_apply, pairCode_apply]
          have hle : (1 : ℝ) ≤ R_rest := by
            calc
              (1 : ℝ) = if (∀ i : { i : Fin (n / 2) // i ≠ j },
                  (if pairCode (rest₀ i).1 (rest₀ i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
                  (1 : ℝ) else 0 := by simp [hrest₀]
              _ ≤ R_rest := by
                refine Finset.single_le_sum (f := fun rest : { i : Fin (n / 2) // i ≠ j } →
                  Fin 2 × Fin 2 ↦ if (∀ i : { i : Fin (n / 2) // i ≠ j },
                    (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
                    (1 : ℝ) else 0) (fun rest _ ↦ by split_ifs <;> norm_num)
                  (Finset.mem_univ rest₀)
          linarith
        have hp_eval : ∀ u₀ : Fin 2,
            jointBitMsgProb n (blockEncoder n) (blockRelayWitness n) t u₀ m₂ =
            (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n * R_rest *
              (∑ ab : Fin 2 × Fin 2,
                if (if t.val % 2 = 0 then ab.1 else ab.2) = u₀ ∧
                  (if pairCode ab.1 ab.2 = 0 then (0 : Fin 2) else 1) = b j then
                  (1 : ℝ) else 0) := by
          intro u₀
          rw [hsum_01 u₀]
          rw [← Fintype.sum_equiv e
            (fun x ↦ if e x t = u₀ ∧
              (∀ j' : Fin (n / 2), (if encVec n (e x) j' = 0 then (0 : Fin 2) else 1) = b j') then
              (1 / 2 : ℝ) ^ n else 0)
            (fun u ↦ if u t = u₀ ∧
              (∀ j' : Fin (n / 2), (if encVec n u j' = 0 then (0 : Fin 2) else 1) = b j') then
              (1 / 2 : ℝ) ^ n else 0)
            (fun _ ↦ rfl)]
          rw [Fintype.sum_prod_type]
          simp_rw [het, henc_e]
          have hinner : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2),
              (∑ _tail : Fin (n % 2) → Fin 2,
                if (if t.val % 2 = 0 then (p j).1 else (p j).2) = u₀ ∧
                  (∀ j' : Fin (n / 2),
                    (if pairCode (p j').1 (p j').2 = 0 then (0 : Fin 2) else 1) = b j') then
                  (1 / 2 : ℝ) ^ n else 0) =
              if (if t.val % 2 = 0 then (p j).1 else (p j).2) = u₀ ∧
                (∀ j' : Fin (n / 2),
                  (if pairCode (p j').1 (p j').2 = 0 then (0 : Fin 2) else 1) = b j') then
                (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0 := by
            intro p
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
            simp_rw [Fintype.card_fin]
            split_ifs <;> simp [nsmul_eq_mul]
          rw [Finset.sum_congr rfl fun p _ ↦ hinner p]
          let eqP : (Fin (n / 2) → (Fin 2 × Fin 2)) ≃
              ((Fin 2 × Fin 2) × ({ i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2))) :=
            { toFun := fun p ↦ (p j, fun i ↦ p i.1)
              invFun := fun ⟨ab, rest⟩ i ↦ if h : i = j then ab else rest ⟨i, h⟩
              left_inv := fun p ↦ by
                ext i
                · by_cases h : i = j
                  · subst h; simp
                  · simp [h]
                · by_cases h : i = j
                  · subst h; simp
                  · simp [h]
              right_inv := fun ⟨ab, rest⟩ ↦ by
                refine Prod.ext (by simp) (funext fun x ↦ ?_)
                have hx : (x : Fin (n / 2)) ≠ j := x.2
                simp [hx] }
          rw [Fintype.sum_equiv eqP
            (fun p ↦ if (if t.val % 2 = 0 then (p j).1 else (p j).2) = u₀ ∧
              (∀ j' : Fin (n / 2),
                (if pairCode (p j').1 (p j').2 = 0 then (0 : Fin 2) else 1) = b j') then
              (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0)
            (fun x ↦ if (if t.val % 2 = 0 then x.1.1 else x.1.2) = u₀ ∧
              ((if pairCode x.1.1 x.1.2 = 0 then (0 : Fin 2) else 1) = b j ∧
              ∀ i : { i : Fin (n / 2) // i ≠ j },
                (if pairCode (x.2 i).1 (x.2 i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
              (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0)
            (fun p ↦ by
              dsimp [eqP]
              have hiff : (∀ j' : Fin (n / 2),
                  (if pairCode (p j').1 (p j').2 = 0 then (0 : Fin 2) else 1) = b j') ↔
                ((if pairCode (p j).1 (p j).2 = 0 then (0 : Fin 2) else 1) = b j ∧
                ∀ i : { i : Fin (n / 2) // i ≠ j },
                  (if pairCode (p i.1).1 (p i.1).2 = 0 then (0 : Fin 2) else 1) = b i.1) := by
                constructor
                · intro h
                  exact ⟨h j, fun i ↦ h i.1⟩
                · rintro ⟨h1, h2⟩ j'
                  by_cases hj' : j' = j
                  · subst hj'
                    exact h1
                  · exact h2 ⟨j', hj'⟩
              simp_rw [hiff])]
          rw [Fintype.sum_prod_type]
          have hfactor : ∀ ab : Fin 2 × Fin 2,
              (∑ rest : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2),
                if (if t.val % 2 = 0 then ab.1 else ab.2) = u₀ ∧
                  ((if pairCode ab.1 ab.2 = 0 then (0 : Fin 2) else 1) = b j ∧
                  ∀ i : { i : Fin (n / 2) // i ≠ j },
                    (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
                  (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0) =
              ((2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n * R_rest) *
                (if (if t.val % 2 = 0 then ab.1 else ab.2) = u₀ ∧
                  (if pairCode ab.1 ab.2 = 0 then (0 : Fin 2) else 1) = b j then
                  (1 : ℝ) else 0) := by
            intro ab
            by_cases hab : (if t.val % 2 = 0 then ab.1 else ab.2) = u₀ ∧
                (if pairCode ab.1 ab.2 = 0 then (0 : Fin 2) else 1) = b j
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h), mul_one]
              have hterm_r : ∀ rest : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2),
                  (if (if t.val % 2 = 0 then ab.1 else ab.2) = u₀ ∧
                    ((if pairCode ab.1 ab.2 = 0 then (0 : Fin 2) else 1) = b j ∧
                    ∀ i : { i : Fin (n / 2) // i ≠ j },
                      (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1) then
                    (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n else 0) =
                  ((2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n) *
                    (if ∀ i : { i : Fin (n / 2) // i ≠ j },
                      (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1 then
                      (1 : ℝ) else 0) := by
                intro rest
                by_cases h : ∀ i : { i : Fin (n / 2) // i ≠ j },
                    (if pairCode (rest i).1 (rest i).2 = 0 then (0 : Fin 2) else 1) = b i.1
                · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hab.1, hab.2, h⟩ hn),
                    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one]
                · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2.2 h),
                    ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
              simp_rw [hterm_r, ← Finset.mul_sum]
              rfl
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), mul_zero]
              refine Finset.sum_eq_zero fun rest _ ↦ ?_
              exact ite_eq_right_iff.mpr fun h1 ↦ absurd ⟨h1.1, h1.2.1⟩ hab
          simp_rw [hfactor, ← Finset.mul_sum]
        have hp0_eq := hp_eval 0
        have hp1_eq := hp_eval 1
        set C : ℝ := (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n * R_rest
        have hC_pos : 0 < C := by positivity
        have hdec_t : decodeVecOfBits n b t =
            if t.val % 2 = 0 then (pairDecode (b j)).1 else (pairDecode (b j)).2 := by
          rw [decodeVecOfBits_apply, dite_eq_left ht_pair]
        rw [hdec_t] at hαw
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two] at hp0_eq hp1_eq
        by_cases hmod : t.val % 2 = 0 <;>
          rcases (by omega : b j = 0 ∨ b j = 1) with hbj | hbj
        · have h0 : p₀ = C := by
            dsimp only [p₀]; rw [hp0_eq]; simp [hmod, hbj, pairCode_apply]
          have h1 : p₁ = 0 := by
            dsimp only [p₁]; rw [hp1_eq]; simp [hmod, hbj, pairCode_apply]
          have ha : coordMargAlpha n (blockDecoderWitness n) t m₂ = 0 := by
            simpa [hmod, hbj, pairDecode_apply] using hαw
          rw [h0, h1, ha]; nlinarith
        · have h0 : p₀ = C := by
            dsimp only [p₀]; rw [hp0_eq]; simp [hmod, hbj, pairCode_apply]
          have h1 : p₁ = 2 * C := by
            dsimp only [p₁]; rw [hp1_eq]; simp [hmod, hbj, pairCode_apply]; ring
          have ha : coordMargAlpha n (blockDecoderWitness n) t m₂ = 1 := by
            simpa [hmod, hbj, pairDecode_apply] using hαw
          rw [h0, h1, ha]; nlinarith
        · have h0 : p₀ = 0 := by
            dsimp only [p₀]; rw [hp0_eq]; simp [hmod, hbj, pairCode_apply]
          have h1 : p₁ = C := by
            dsimp only [p₁]; rw [hp1_eq]; simp [hmod, hbj, pairCode_apply]
          have ha : coordMargAlpha n (blockDecoderWitness n) t m₂ = 1 := by
            simpa [hmod, hbj, pairDecode_apply] using hαw
          rw [h0, h1, ha]; nlinarith
        · have h0 : p₀ = 2 * C := by
            dsimp only [p₀]; rw [hp0_eq]; simp [hmod, hbj, pairCode_apply]; ring
          have h1 : p₁ = C := by
            dsimp only [p₁]; rw [hp1_eq]; simp [hmod, hbj, pairCode_apply]
          have ha : coordMargAlpha n (blockDecoderWitness n) t m₂ = 0 := by
            simpa [hmod, hbj, pairDecode_apply] using hαw
          rw [h0, h1, ha]; nlinarith
      · have hr_odd : n % 2 = 1 := by omega
        have heq_p := leftoverBitMsgProb_eq n hr_odd (blockRelayWitness n) m₂
        have ht_last : t = ⟨2 * (n / 2), by omega⟩ := by
          ext
          have := t.isLt
          simp
          omega
        have hp01 : p₀ = p₁ := by
          dsimp [p₀, p₁]
          rw [ht_last]
          exact heq_p
        have hdec_t : decodeVecOfBits n b t = 0 := by
          rw [decodeVecOfBits_apply, dite_eq_right ht_pair]
        have hαw0 : coordMargAlpha n (blockDecoderWitness n) t m₂ = 0 := by
          simpa [hdec_t] using hαw
        have hp1_nn : 0 ≤ p₁ :=
          jointBitMsgProb_nonneg n (blockEncoder n) (blockRelayWitness n) t 1 m₂
        rw [hp01, hαw0]
        nlinarith
    · have hp₀0 : p₀ = 0 := by
        dsimp only [p₀]
        rw [jointBitMsgProb_def]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        split_ifs
        · refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
          by_cases hex3 : ∃ s : Fin (n / 2) → Fin 3,
              Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
                (equivFin3Pow (n / 2) s) = m₁
          · obtain ⟨s, hs⟩ := hex3
            have hch3_any : ∀ (h : ∃ s' : Fin (n / 2) → Fin 3,
                Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
                  (equivFin3Pow (n / 2) s') = m₁), Classical.choose h = s := fun h ↦
              (equivFin3Pow (n / 2)).injective
                (Fin.castLE_injective _ ((Classical.choose_spec h).trans hs.symm))
            have hrel : blockRelayWitness n m₁ =
                PMF.pure (Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                  (equivFin2Pow (n / 2) (fun j ↦ if s j = 0 then 0 else 1))) := by
              rw [blockRelayWitness_apply, dite_eq_left ⟨s, hs⟩, hch3_any]
            have hne_m2 : Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                (equivFin2Pow (n / 2) (fun j ↦ if s j = 0 then 0 else 1)) ≠ m₂ := by
              intro h
              exact hm₂ ⟨fun j ↦ if s j = 0 then 0 else 1, h⟩
            simp [hrel, hne_m2.symm]
          · have hrel : blockRelayWitness n m₁ = PMF.pure ⟨0, msgCard_pos n 1⟩ := by
              rw [blockRelayWitness_apply, dite_eq_right hex3]
            have hne_m2 : (0 : Fin (msgCard n 1)) ≠ m₂ := by
              intro h
              have hz_eq : (0 : Fin (msgCard n 1)) =
                  Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                    (equivFin2Pow (n / 2)
                      ((equivFin2Pow (n / 2)).symm ⟨0, Nat.two_pow_pos (n / 2)⟩)) := by
                ext
                simp
              rw [hz_eq] at h
              exact hm₂ ⟨_, h⟩
            simp [hrel, hne_m2.symm]
        · rfl
      have hp₁0 : p₁ = 0 := by
        dsimp only [p₁]
        rw [jointBitMsgProb_def]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        split_ifs
        · refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
          by_cases hex3 : ∃ s : Fin (n / 2) → Fin 3,
              Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
                (equivFin3Pow (n / 2) s) = m₁
          · obtain ⟨s, hs⟩ := hex3
            have hch3_any : ∀ (h : ∃ s' : Fin (n / 2) → Fin 3,
                Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
                  (equivFin3Pow (n / 2) s') = m₁), Classical.choose h = s := fun h ↦
              (equivFin3Pow (n / 2)).injective
                (Fin.castLE_injective _ ((Classical.choose_spec h).trans hs.symm))
            have hrel : blockRelayWitness n m₁ =
                PMF.pure (Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                  (equivFin2Pow (n / 2) (fun j ↦ if s j = 0 then 0 else 1))) := by
              rw [blockRelayWitness_apply, dite_eq_left ⟨s, hs⟩, hch3_any]
            have hne_m2 : Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                (equivFin2Pow (n / 2) (fun j ↦ if s j = 0 then 0 else 1)) ≠ m₂ := by
              intro h
              exact hm₂ ⟨fun j ↦ if s j = 0 then 0 else 1, h⟩
            simp [hrel, hne_m2.symm]
          · have hrel : blockRelayWitness n m₁ = PMF.pure ⟨0, msgCard_pos n 1⟩ := by
              rw [blockRelayWitness_apply, dite_eq_right hex3]
            have hne_m2 : (0 : Fin (msgCard n 1)) ≠ m₂ := by
              intro h
              have hz_eq : (0 : Fin (msgCard n 1)) =
                  Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
                    (equivFin2Pow (n / 2)
                      ((equivFin2Pow (n / 2)).symm ⟨0, Nat.two_pow_pos (n / 2)⟩)) := by
                ext
                simp
              rw [hz_eq] at h
              exact hm₂ ⟨_, h⟩
            simp [hrel, hne_m2.symm]
        · rfl
      rw [hp₀0, hp₁0]
      norm_num
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hterm_le t m₂

/-- Uniform lower bound on relay cost and upper bound on encoder cost for any `(μ, τ)` with `τ` a
decoder best response to `(blockEncoder n, μ)`. -/
lemma blockEncoder_any_costs (n : ℕ) (hn : 1 ≤ n)
    (μ : RelayStrategy n 1 1) (τ : DecoderStrategy (Fin 2) n 1)
    (hτ : τ ∈ decoderBestResponse n persuasionPU persuasionC3 (blockEncoder n) μ) :
    (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)) / (n : ℝ) ≤
      longRunCost n persuasionPU persuasionC2 (blockEncoder n) μ τ ∧
    longRunCost n persuasionPU persuasionC1 (blockEncoder n) μ τ ≤
      (((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) + ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) / (n : ℝ) +
      2 * (longRunCost n persuasionPU persuasionC2 (blockEncoder n) μ τ -
        (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)) / (n : ℝ)) := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let term : (Fin 2 → Fin 2 → ℝ) → Fin n → ℝ := fun c t ↦
    ∑ m₂ : Fin (msgCard n 1),
      (jointBitMsgProb n (blockEncoder n) μ t 0 m₂ *
        ((1 - coordMargAlpha n τ t m₂) * c 0 0 + coordMargAlpha n τ t m₂ * c 0 1) +
      jointBitMsgProb n (blockEncoder n) μ t 1 m₂ *
        ((1 - coordMargAlpha n τ t m₂) * c 1 0 + coordMargAlpha n τ t m₂ * c 1 1))
  have hcost_eq : ∀ c : Fin 2 → Fin 2 → ℝ,
      longRunCost n persuasionPU c (blockEncoder n) μ τ =
      (1 / (n : ℝ)) * ∑ t : Fin n, term c t := by
    intro c
    rw [longRunCost_persuasion_eq n]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [jointBitMsgProb_def, jointBitMsgProb_def]
    have hs : ∀ u : Fin n → Fin 2,
        (∑ m₁ : Fin (msgCard n 1),
          ((1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal) *
            (if u t = 0 then (1 - coordMargAlpha n τ t m₂) * c 0 0 +
              coordMargAlpha n τ t m₂ * c 0 1
            else (1 - coordMargAlpha n τ t m₂) * c 1 0 +
              coordMargAlpha n τ t m₂ * c 1 1)) =
        (if u t = 0 then
          ∑ m₁, (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal else 0) *
          ((1 - coordMargAlpha n τ t m₂) * c 0 0 + coordMargAlpha n τ t m₂ * c 0 1) +
        (if u t = 1 then
          ∑ m₁, (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal else 0) *
          ((1 - coordMargAlpha n τ t m₂) * c 1 0 + coordMargAlpha n τ t m₂ * c 1 1) := by
      intro u
      rcases (by omega : u t = 0 ∨ u t = 1) with hut | hut <;> simp [hut, ← Finset.sum_mul]
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hpair_ineq : ∀ j : Fin (n / 2),
      2 * (5 / 8 : ℝ) ≤
        term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val + 1, by omega⟩ ∧
      term persuasionC1 ⟨2 * j.val, by omega⟩ + term persuasionC1 ⟨2 * j.val + 1, by omega⟩ ≤
        2 * (1 / 4 : ℝ) +
          2 * ((term persuasionC2 ⟨2 * j.val, by omega⟩ +
            term persuasionC2 ⟨2 * j.val + 1, by omega⟩) - 2 * (5 / 8 : ℝ)) := by
    intro j
    let t₀ : Fin n := ⟨2 * j.val, by omega⟩
    let t₁ : Fin n := ⟨2 * j.val + 1, by omega⟩
    obtain ⟨hs0, hs1, hs2⟩ := sum_pairCodeMsgProb n j μ
    have hterm_m2 : ∀ m₂ : Fin (msgCard n 1),
        let r₀ := pairCodeMsgProb n j μ 0 m₂
        let r₁ := pairCodeMsgProb n j μ 1 m₂
        let r₂ := pairCodeMsgProb n j μ 2 m₂
        let α₀ := coordMargAlpha n τ t₀ m₂
        let α₁ := coordMargAlpha n τ t₁ m₂
        (2 * (r₀ + r₁ + r₂) - (α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂)) =
        (jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - α₀) * persuasionC2 0 0 + α₀ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - α₀) * persuasionC2 1 0 + α₀ * persuasionC2 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - α₁) * persuasionC2 0 0 + α₁ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - α₁) * persuasionC2 1 0 + α₁ * persuasionC2 1 1)) ∧
        (r₀ + r₁ + r₂ + (α₀ - α₁) * (r₀ - r₁)) =
        (jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - α₀) * persuasionC1 0 0 + α₀ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - α₀) * persuasionC1 1 0 + α₀ * persuasionC1 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - α₁) * persuasionC1 0 0 + α₁ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - α₁) * persuasionC1 1 0 + α₁ * persuasionC1 1 1)) := by
      intro m₂
      obtain ⟨h01, h00, h11, h10⟩ := jointBitMsgProb_in_terms_of_pairCodeMsgProb n j μ m₂
      dsimp only at h01 h00 h11 h10 ⊢
      rw [h01, h00, h11, h10]
      simp [persuasionC2_apply, persuasionC1_apply]
      constructor <;> ring
    have hpointwise : ∀ m₂ : Fin (msgCard n 1),
        let r₀ := pairCodeMsgProb n j μ 0 m₂
        let r₁ := pairCodeMsgProb n j μ 1 m₂
        let r₂ := pairCodeMsgProb n j μ 2 m₂
        let α₀ := coordMargAlpha n τ t₀ m₂
        let α₁ := coordMargAlpha n τ t₁ m₂
        (α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂ ≤ r₀ + r₁ + (1 / 2 : ℝ) * r₂) ∧
        (r₀ + r₁ + r₂ + (α₀ - α₁) * (r₀ - r₁) ≤
          2 * r₀ + 2 * r₁ + 2 * r₂ - 2 * (α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂)) := by
      intro m₂
      dsimp only
      set r₀ := pairCodeMsgProb n j μ 0 m₂
      set r₁ := pairCodeMsgProb n j μ 1 m₂
      set r₂ := pairCodeMsgProb n j μ 2 m₂
      set α₀ := coordMargAlpha n τ t₀ m₂
      set α₁ := coordMargAlpha n τ t₁ m₂
      have hr₀ : 0 ≤ r₀ := pairCodeMsgProb_nonneg n j μ 0 m₂
      have hr₁ : 0 ≤ r₁ := pairCodeMsgProb_nonneg n j μ 1 m₂
      have hr₂ : 0 ≤ r₂ := pairCodeMsgProb_nonneg n j μ 2 m₂
      have hα₀ : 0 ≤ α₀ ∧ α₀ ≤ 1 := coordMargAlpha_mem_Icc n τ t₀ m₂
      have hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1 := coordMargAlpha_mem_Icc n τ t₁ m₂
      by_cases hm : 0 < r₀ + r₁ + r₂
      · have hsum_le : α₀ + α₁ ≤ 1 := pair_alpha_sum_le_one n hn j μ τ hτ m₂ hm
        have h1 : α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂ ≤
            r₀ + r₁ + (1 / 2 : ℝ) * r₂ := by
          nlinarith
        have h2 : r₀ + r₁ + r₂ + (α₀ - α₁) * (r₀ - r₁) ≤
            2 * r₀ + 2 * r₁ + 2 * r₂ - 2 * (α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂) := by
          have hdiff : (2 * r₀ + 2 * r₁ + 2 * r₂ -
              2 * (α₀ * r₁ + α₁ * r₀ + ((α₀ + α₁) / 2) * r₂)) -
              (r₀ + r₁ + r₂ + (α₀ - α₁) * (r₀ - r₁)) =
              (1 - (α₀ + α₁)) * (r₀ + r₁ + r₂) := by ring
          nlinarith
        exact ⟨h1, h2⟩
      · have hr00 : r₀ = 0 := by linarith
        have hr10 : r₁ = 0 := by linarith
        have hr20 : r₂ = 0 := by linarith
        rw [hr00, hr10, hr20]
        norm_num
    dsimp [term]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hc2_sum : (∑ m₂ : Fin (msgCard n 1),
        ((jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC2 0 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC2 1 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC2 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC2 0 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC2 1 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC2 1 1)))) =
        2 - (∑ m₂ : Fin (msgCard n 1),
          (coordMargAlpha n τ t₀ m₂ * pairCodeMsgProb n j μ 1 m₂ +
           coordMargAlpha n τ t₁ m₂ * pairCodeMsgProb n j μ 0 m₂ +
           ((coordMargAlpha n τ t₀ m₂ + coordMargAlpha n τ t₁ m₂) / 2) *
             pairCodeMsgProb n j μ 2 m₂)) := by
      have h1 : ∀ m₂, (jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC2 0 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC2 1 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC2 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC2 0 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC2 1 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC2 1 1)) =
        2 * (pairCodeMsgProb n j μ 0 m₂ + pairCodeMsgProb n j μ 1 m₂ +
          pairCodeMsgProb n j μ 2 m₂) -
        (coordMargAlpha n τ t₀ m₂ * pairCodeMsgProb n j μ 1 m₂ +
          coordMargAlpha n τ t₁ m₂ * pairCodeMsgProb n j μ 0 m₂ +
          ((coordMargAlpha n τ t₀ m₂ + coordMargAlpha n τ t₁ m₂) / 2) *
            pairCodeMsgProb n j μ 2 m₂) := fun m₂ ↦ (hterm_m2 m₂).1.symm
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        hs0, hs1, hs2]
      norm_num
    have hc1_sum : (∑ m₂ : Fin (msgCard n 1),
        ((jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC1 0 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC1 1 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC1 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC1 0 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC1 1 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC1 1 1)))) =
        1 + (∑ m₂ : Fin (msgCard n 1),
          (coordMargAlpha n τ t₀ m₂ - coordMargAlpha n τ t₁ m₂) *
            (pairCodeMsgProb n j μ 0 m₂ - pairCodeMsgProb n j μ 1 m₂)) := by
      have h1 : ∀ m₂, (jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC1 0 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ *
          ((1 - coordMargAlpha n τ t₀ m₂) * persuasionC1 1 0 +
            coordMargAlpha n τ t₀ m₂ * persuasionC1 1 1)) +
        (jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC1 0 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ *
          ((1 - coordMargAlpha n τ t₁ m₂) * persuasionC1 1 0 +
            coordMargAlpha n τ t₁ m₂ * persuasionC1 1 1)) =
        (pairCodeMsgProb n j μ 0 m₂ + pairCodeMsgProb n j μ 1 m₂ +
          pairCodeMsgProb n j μ 2 m₂) +
        (coordMargAlpha n τ t₀ m₂ - coordMargAlpha n τ t₁ m₂) *
          (pairCodeMsgProb n j μ 0 m₂ - pairCodeMsgProb n j μ 1 m₂) := fun m₂ ↦ (hterm_m2 m₂).2.symm
      simp_rw [h1, Finset.sum_add_distrib, hs0, hs1, hs2]
      norm_num
    have hupper_alpha : (∑ m₂ : Fin (msgCard n 1),
        (coordMargAlpha n τ t₀ m₂ * pairCodeMsgProb n j μ 1 m₂ +
          coordMargAlpha n τ t₁ m₂ * pairCodeMsgProb n j μ 0 m₂ +
          ((coordMargAlpha n τ t₀ m₂ + coordMargAlpha n τ t₁ m₂) / 2) *
            pairCodeMsgProb n j μ 2 m₂)) ≤ 3 / 4 := by
      calc
        _ ≤ ∑ m₂ : Fin (msgCard n 1),
            (pairCodeMsgProb n j μ 0 m₂ + pairCodeMsgProb n j μ 1 m₂ +
              (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂) :=
          Finset.sum_le_sum fun m₂ _ ↦ (hpointwise m₂).1
        _ = 3 / 4 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs0, hs1, hs2]
          norm_num
    have hupper_c1 : (∑ m₂ : Fin (msgCard n 1),
        (coordMargAlpha n τ t₀ m₂ - coordMargAlpha n τ t₁ m₂) *
          (pairCodeMsgProb n j μ 0 m₂ - pairCodeMsgProb n j μ 1 m₂)) ≤
        1 - 2 * (∑ m₂ : Fin (msgCard n 1),
          (coordMargAlpha n τ t₀ m₂ * pairCodeMsgProb n j μ 1 m₂ +
            coordMargAlpha n τ t₁ m₂ * pairCodeMsgProb n j μ 0 m₂ +
            ((coordMargAlpha n τ t₀ m₂ + coordMargAlpha n τ t₁ m₂) / 2) *
              pairCodeMsgProb n j μ 2 m₂)) := by
      have hle_sum : (∑ m₂ : Fin (msgCard n 1),
          (pairCodeMsgProb n j μ 0 m₂ + pairCodeMsgProb n j μ 1 m₂ +
            pairCodeMsgProb n j μ 2 m₂ +
            (coordMargAlpha n τ t₀ m₂ - coordMargAlpha n τ t₁ m₂) *
              (pairCodeMsgProb n j μ 0 m₂ - pairCodeMsgProb n j μ 1 m₂))) ≤
          ∑ m₂ : Fin (msgCard n 1),
            (2 * pairCodeMsgProb n j μ 0 m₂ + 2 * pairCodeMsgProb n j μ 1 m₂ +
              2 * pairCodeMsgProb n j μ 2 m₂ -
              2 * (coordMargAlpha n τ t₀ m₂ * pairCodeMsgProb n j μ 1 m₂ +
                coordMargAlpha n τ t₁ m₂ * pairCodeMsgProb n j μ 0 m₂ +
                ((coordMargAlpha n τ t₀ m₂ + coordMargAlpha n τ t₁ m₂) / 2) *
                  pairCodeMsgProb n j μ 2 m₂)) :=
        Finset.sum_le_sum fun m₂ _ ↦ (hpointwise m₂).2
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hs0, hs1, hs2] at hle_sum
      linarith
    rw [hc2_sum, hc1_sum]
    constructor <;> linarith
  have hodd_ineq : ∀ hr : n % 2 = 1,
      term persuasionC2 ⟨2 * (n / 2), by omega⟩ = 1 ∧
      term persuasionC1 ⟨2 * (n / 2), by omega⟩ = 1 / 2 := by
    intro hr
    let t_last : Fin n := ⟨2 * (n / 2), by omega⟩
    have heq := leftoverBitMsgProb_eq n hr μ
    have hsum_last : ∑ m₂ : Fin (msgCard n 1),
        jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ = 1 / 2 := by
      simp_rw [jointBitMsgProb_def]
      rw [Finset.sum_comm]
      have h1 : ∀ u : Fin n → Fin 2,
          (∑ m₂ : Fin (msgCard n 1),
            if u t_last = 1 then
              ∑ m₁ : Fin (msgCard n 1),
                (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
            else 0) =
          if u t_last = 1 then (1 / 2 : ℝ) ^ n else 0 := by
        intro u
        split_ifs with hu
        · rw [Finset.sum_comm]
          have h2 : ∀ m₁ : Fin (msgCard n 1),
              (∑ m₂ : Fin (msgCard n 1),
                (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal) =
              (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal := fun m₁ ↦ by
            rw [← Finset.mul_sum, sum_pmf_toReal_ub, mul_one]
          simp_rw [h2, ← Finset.mul_sum, sum_pmf_toReal_ub, mul_one]
        · simp
      rw [Finset.sum_congr rfl fun u _ ↦ h1 u]
      let e : (Fin (n / 2) → (Fin 2 × Fin 2)) × (Fin (n % 2) → Fin 2) ≃ (Fin n → Fin 2) :=
        (sumFinSplitEquiv n).symm
      rw [← Fintype.sum_equiv e
        (fun x ↦ if e x t_last = 1 then (1 / 2 : ℝ) ^ n else 0)
        (fun u ↦ if u t_last = 1 then (1 / 2 : ℝ) ^ n else 0)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      have hlast_e : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
          e (p, tail) t_last = tail ⟨0, by omega⟩ := by
        intro p tail
        have hlt : ¬ (2 * (n / 2) < 2 * (n / 2)) := by omega
        have hsub : (⟨2 * (n / 2) - 2 * (n / 2), by
            have := Nat.div_add_mod n 2; omega⟩ : Fin (n % 2)) = ⟨0, by omega⟩ := by
          ext; simp
        dsimp only [e, t_last]
        rw [sumFinSplitEquiv_symm_apply, dite_eq_right hlt, hsub]
      simp_rw [hlast_e]
      have hinner : ∀ _p : Fin (n / 2) → (Fin 2 × Fin 2),
          (∑ tail : Fin (n % 2) → Fin 2,
            if tail ⟨0, by omega⟩ = 1 then (1 / 2 : ℝ) ^ n else 0) = (1 / 2 : ℝ) ^ n := by
        intro _
        let eqT : (Fin (n % 2) → Fin 2) ≃ Fin 2 :=
          { toFun := fun f ↦ f ⟨0, by omega⟩
            invFun := fun b _ ↦ b
            left_inv := fun f ↦ by
              ext i
              have hi : i = ⟨0, by omega⟩ := by
                ext
                omega
              rw [hi]
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv eqT
          (fun tail ↦ if tail ⟨0, by omega⟩ = 1 then (1 / 2 : ℝ) ^ n else 0)
          (fun b ↦ if b = 1 then (1 / 2 : ℝ) ^ n else 0)
          (fun _ ↦ rfl)]
        rw [Fin.sum_univ_two]
        simp
      rw [Finset.sum_congr rfl fun p _ ↦ hinner p]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod]
      simp_rw [Fintype.card_fin]
      rw [nsmul_eq_mul]
      have hpow1 : ((4 : ℝ) ^ (n / 2)) * (1 / 2 : ℝ) ^ n = 1 / 2 := by
        have h4 : (4 : ℝ) ^ (n / 2) = (2 : ℝ) ^ (2 * (n / 2)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        have hn_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * (n / 2)) * 2 := by
          rw [← pow_succ, show 2 * (n / 2) + 1 = n by omega]
        rw [h4, one_div, inv_pow, hn_eq, mul_inv]
        field_simp
      push_cast
      exact hpow1
    have hterm_m2_c2 : ∀ m₂ : Fin (msgCard n 1),
        (jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ *
          ((1 - coordMargAlpha n τ t_last m₂) * persuasionC2 0 0 +
            coordMargAlpha n τ t_last m₂ * persuasionC2 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ *
          ((1 - coordMargAlpha n τ t_last m₂) * persuasionC2 1 0 +
            coordMargAlpha n τ t_last m₂ * persuasionC2 1 1)) =
        2 * jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ := by
      intro m₂
      have hm_eq : jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ =
          jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ := heq m₂
      rw [hm_eq]
      by_cases hpos : 0 < jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂
      · have hα0 := leftover_alpha_eq_zero n hn hr μ τ hτ m₂ hpos
        rw [hα0]
        simp [persuasionC2_apply]
        ring
      · have h0 : jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ = 0 :=
          le_antisymm (not_lt.mp hpos)
            (jointBitMsgProb_nonneg n (blockEncoder n) μ t_last 1 m₂)
        rw [h0]
        simp
    have hterm_m2_c1 : ∀ m₂ : Fin (msgCard n 1),
        (jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ *
          ((1 - coordMargAlpha n τ t_last m₂) * persuasionC1 0 0 +
            coordMargAlpha n τ t_last m₂ * persuasionC1 0 1) +
        jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ *
          ((1 - coordMargAlpha n τ t_last m₂) * persuasionC1 1 0 +
            coordMargAlpha n τ t_last m₂ * persuasionC1 1 1)) =
        jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ := by
      intro m₂
      have hm_eq : jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ =
          jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ := heq m₂
      rw [hm_eq]
      by_cases hpos : 0 < jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂
      · have hα0 := leftover_alpha_eq_zero n hn hr μ τ hτ m₂ hpos
        rw [hα0]
        simp [persuasionC1_apply]
      · have h0 : jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ = 0 :=
          le_antisymm (not_lt.mp hpos)
            (jointBitMsgProb_nonneg n (blockEncoder n) μ t_last 1 m₂)
        rw [h0]
        simp
    constructor
    · dsimp [term]
      change ∑ m₂, (jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ * _ + _) = 1
      rw [Finset.sum_congr rfl fun m₂ _ ↦ hterm_m2_c2 m₂, ← Finset.mul_sum, hsum_last]
      norm_num
    · dsimp [term]
      change ∑ m₂, (jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ * _ + _) = 1 / 2
      rw [Finset.sum_congr rfl fun m₂ _ ↦ hterm_m2_c1 m₂, hsum_last]
  rw [hcost_eq persuasionC2, hcost_eq persuasionC1]
  rw [sum_fin_split n (term persuasionC2), sum_fin_split n (term persuasionC1)]
  have hc2_sum : ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ) ≤
      (∑ j : Fin (n / 2),
        (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val + 1, by omega⟩)) +
      (if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0) := by
    have h1 : ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) ≤
        ∑ j : Fin (n / 2),
          (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val +
            1, by omega⟩) := by
      calc
        ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ)
          = ∑ _j : Fin (n / 2), (2 * (5 / 8 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              push_cast
              ring
        _ ≤ ∑ j : Fin (n / 2),
            (term persuasionC2 ⟨2 * j.val, by omega⟩ +
              term persuasionC2 ⟨2 * j.val + 1, by omega⟩) :=
            Finset.sum_le_sum fun j _ ↦ (hpair_ineq j).1
    have h2 : ((n % 2 : ℕ) : ℝ) =
        if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0 := by
      by_cases hr : n % 2 = 1
      · rw [dite_eq_left hr, hr, (hodd_ineq hr).1]
        norm_num
      · have hr0 : n % 2 = 0 := by omega
        rw [dite_eq_right hr, hr0]
        norm_num
    linarith
  have hc1_sum : (∑ j : Fin (n / 2),
        (term persuasionC1 ⟨2 * j.val, by omega⟩ + term persuasionC1 ⟨2 * j.val + 1, by omega⟩)) +
      (if _ : n % 2 = 1 then term persuasionC1 ⟨2 * (n / 2), by omega⟩ else 0) ≤
      (((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) + ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) +
      2 * (((∑ j : Fin (n / 2),
        (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val + 1, by omega⟩)) +
        (if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0)) -
        (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ))) := by
    have h1 : (∑ j : Fin (n / 2),
        (term persuasionC1 ⟨2 * j.val, by omega⟩ + term persuasionC1 ⟨2 * j.val + 1, by omega⟩)) ≤
        ((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) +
        2 * ((∑ j : Fin (n / 2),
          (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val + 1, by omega⟩)) -
          ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ)) := by
      calc
        (∑ j : Fin (n / 2),
            (term persuasionC1 ⟨2 * j.val, by omega⟩ + term persuasionC1 ⟨2 * j.val + 1, by omega⟩))
          ≤ ∑ j : Fin (n / 2),
              (2 * (1 / 4 : ℝ) +
                2 * ((term persuasionC2 ⟨2 * j.val, by omega⟩ +
                  term persuasionC2 ⟨2 * j.val + 1, by omega⟩) - 2 * (5 / 8 : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ (hpair_ineq j).2
        _ = ((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) +
            2 * ((∑ j : Fin (n / 2),
              (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val +
                1, by omega⟩)) -
              ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have h2 : (if _ : n % 2 = 1 then term persuasionC1 ⟨2 * (n / 2), by omega⟩ else 0) =
        ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      by_cases hr : n % 2 = 1
      · rw [dite_eq_left hr, hr, (hodd_ineq hr).2]
        norm_num
      · have hr0 : n % 2 = 0 := by omega
        rw [dite_eq_right hr, hr0]
        norm_num
    have h3 : (if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0) =
        ((n % 2 : ℕ) : ℝ) := by
      by_cases hr : n % 2 = 1
      · rw [dite_eq_left hr, hr, (hodd_ineq hr).1]
        norm_num
      · have hr0 : n % 2 = 0 := by omega
        rw [dite_eq_right hr, hr0]
        norm_num
    linarith
  constructor
  · rw [div_le_iff₀ hn_pos]
    calc
      ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)
        ≤ _ := hc2_sum
      _ = ((1 / (n : ℝ)) * _) * (n : ℝ) := by
            rw [mul_comm (1 / (n : ℝ)), mul_assoc, one_div_mul_cancel hn_pos.ne', mul_one]
  · have hmul : (1 / (n : ℝ)) *
        ((∑ j : Fin (n / 2),
          (term persuasionC1 ⟨2 * j.val, by omega⟩ + term persuasionC1 ⟨2 * j.val + 1, by omega⟩)) +
          (if _ : n % 2 = 1 then term persuasionC1 ⟨2 * (n / 2), by omega⟩ else 0)) ≤
        (1 / (n : ℝ)) *
        ((((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) + ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) +
          2 * (((∑ j : Fin (n / 2),
            (term persuasionC2 ⟨2 * j.val, by omega⟩ + term persuasionC2 ⟨2 * j.val +
              1, by omega⟩)) +
            (if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0)) -
            (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hc1_sum (by positivity)
    calc
      _ ≤ _ := hmul
      _ = (((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) + ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) / (n : ℝ) +
          2 * ((1 / (n : ℝ)) *
            ((∑ j : Fin (n / 2),
              (term persuasionC2 ⟨2 * j.val, by omega⟩ +
                term persuasionC2 ⟨2 * j.val + 1, by omega⟩)) +
              (if _ : n % 2 = 1 then term persuasionC2 ⟨2 * (n / 2), by omega⟩ else 0)) -
            (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)) / (n : ℝ)) := by
          ring

/-- Blocklength upper bound `Γ_e^n(1, 1) ≤ 1 / 4 + (n % 2) / (4 * n)` for all `n ≥ 1`. -/
theorem encoderBlockCost_persuasion_le (n : ℕ) (hn : 1 ≤ n) :
    encoderBlockCost n persuasionPU persuasionC1 persuasionC2 persuasionC3 1 1 ≤
      1 / 4 + ((n % 2 : ℕ) : ℝ) / (4 * (n : ℝ)) := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htarget_eq : (((2 * (n / 2) : ℕ) : ℝ) * (1 / 4 : ℝ) +
      ((n % 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) / (n : ℝ) =
      1 / 4 + ((n % 2 : ℕ) : ℝ) / (4 * (n : ℝ)) := by
    have hnat : ((2 * (n / 2) : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hdiv
    field_simp
    linarith
  have hbdd : BddBelow (Set.range fun σ : EncoderStrategy (Fin 2) n 1 ↦
      sSup ((fun p : RelayStrategy n 1 1 × DecoderStrategy (Fin 2) n 1 ↦
        longRunCost n persuasionPU persuasionC1 σ p.1 p.2) ''
          relayBestResponse n persuasionPU persuasionC2 persuasionC3 σ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨σ, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro _ ⟨⟨μ, τ⟩, _, rfl⟩
    dsimp only
    rw [longRunCost_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ ↦ ?_))
    rcases (by omega : u t = 0 ∨ u t = 1) with hut | hut <;>
      rcases (by omega : v t = 0 ∨ v t = 1) with hvt | hvt <;>
      simp [persuasionC1_apply, hut, hvt]
  rw [encoderBlockCost_def]
  refine (csInf_le hbdd ⟨blockEncoder n, rfl⟩).trans ?_
  have hw_br : (blockRelayWitness n, blockDecoderWitness n) ∈
      relayBestResponse n persuasionPU persuasionC2 persuasionC3 (blockEncoder n) := by
    rw [mem_relayBestResponse_iff]
    refine ⟨blockWitness_decoderBestResponse n hn, ?_⟩
    rintro ⟨μ, τ⟩ hτ
    rw [blockWitness_longRunCost n]
    exact (blockEncoder_any_costs n hn μ τ hτ).1
  have hne_br : ((fun p : RelayStrategy n 1 1 × DecoderStrategy (Fin 2) n 1 ↦
      longRunCost n persuasionPU persuasionC1 (blockEncoder n) p.1 p.2) ''
        relayBestResponse n persuasionPU persuasionC2 persuasionC3 (blockEncoder n)).Nonempty :=
    ⟨_, ⟨(blockRelayWitness n, blockDecoderWitness n), hw_br, rfl⟩⟩
  refine csSup_le hne_br ?_
  rintro _ ⟨⟨μ, τ⟩, hbr, rfl⟩
  rw [mem_relayBestResponse_iff] at hbr
  obtain ⟨hτ, hmin⟩ := hbr
  have hle_w := hmin (blockRelayWitness n, blockDecoderWitness n)
    (blockWitness_decoderBestResponse n hn)
  rw [blockWitness_longRunCost n] at hle_w
  have hc1 := (blockEncoder_any_costs n hn μ τ hτ).2
  rw [htarget_eq] at hc1
  linarith

/-- At blocklength `n = 2`, `Γ_e^2(1, 1) ≤ 1 / 4`. -/
theorem encoderBlockCost_persuasion_two_le :
    encoderBlockCost 2 persuasionPU persuasionC1 persuasionC2 persuasionC3 1 1 ≤ 1 / 4 := by
  have h := encoderBlockCost_persuasion_le 2 (by decide)
  norm_num at h
  exact h

end Papers.arxiv_2210_00533

end
