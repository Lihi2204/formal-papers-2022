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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Blocklength Coding Construction and Pair Incentive-Compatibility Analysis

This module constructs the blocklength-`n` coding strategies (`blockEncoder`, `blockRelayWitness`,
`blockDecoderWitness`) at rates `R₁ = R₂ = 1` (using `card_fin2_le_two_pow` and
`card_fin3_le_two_pow`) for the binary persuasion counterexample of Bou Rouphael and Le Treust
(`arXiv:2210.00533v1`), establishes coordinate-wise decoder best-response incentive compatibility
(`decoderBestResponse_persuasion_ic` and `pair_alpha_sum_le_one`), and evaluates the witness
relay cost (`blockWitness_longRunCost`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

private lemma msgCard_eq (n : ℕ) (R : ℝ) : msgCard n R = 2 ^ Nat.floor ((n : ℝ) * R) := rfl

private lemma persuasionC2_apply (u v : Fin 2) :
    persuasionC2 u v = if u = 1 ∧ v = 1 then 0 else 1 := rfl

private lemma persuasionC3_apply (u v : Fin 2) :
    persuasionC3 u v = if u = 0 then (if v = 0 then 0 else 3) else (if v = 0 then 2 else 0) := rfl

private lemma sum_pmf_toReal_block {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ ↦ PMF.apply_ne_top p x
  have hsum : ∑ x : X, p x = 1 := by
    have ht : ∑' x : X, p x = 1 := PMF.tsum_coe p
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-! ## Blocklength Pair-Coding Strategies -/

/-- Pair symbol encoding: `(0, 1) ↦ 0`, `(1, 0) ↦ 1`, and `(0, 0), (1, 1) ↦ 2`. -/
@[expose] def pairCode (a b : Fin 2) : Fin 3 :=
  if a = 0 ∧ b = 1 then 0 else if a = 1 ∧ b = 0 then 1 else 2

/-- Unfolding lemma for `pairCode`. -/
theorem pairCode_apply (a b : Fin 2) :
    pairCode a b = if a = 0 ∧ b = 1 then 0 else if a = 1 ∧ b = 0 then 1 else 2 := rfl

/-- Pair symbol decoding: `0 ↦ (0, 1)` and `1 ↦ (1, 0)`. -/
@[expose] def pairDecode (b : Fin 2) : Fin 2 × Fin 2 :=
  if b = 0 then (0, 1) else (1, 0)

/-- Unfolding lemma for `pairDecode`. -/
theorem pairDecode_apply (b : Fin 2) :
    pairDecode b = if b = 0 then (0, 1) else (1, 0) := rfl

/-- At rate `R = 1`, the message alphabet cardinality is `2 ^ n`. -/
lemma msgCard_one (n : ℕ) : msgCard n 1 = 2 ^ n := by
  rw [msgCard_eq]
  simp

/-- Cardinality bound `3 ^ (n / 2) ≤ 2 ^ n` embedding `n / 2` ternary symbols into `n` bits. -/
lemma card_fin3_le_two_pow (n : ℕ) : 3 ^ (n / 2) ≤ 2 ^ n := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  calc
    3 ^ (n / 2) ≤ 4 ^ (n / 2) := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ 2) ^ (n / 2) := by norm_num
    _ = 2 ^ (2 * (n / 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)

/-- Cardinality bound `2 ^ (n / 2) ≤ 2 ^ n` embedding `n / 2` bits into `n` bits. -/
lemma card_fin2_le_two_pow (n : ℕ) : 2 ^ (n / 2) ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 2)

/-- Enumeration equivalence `(Fin k → Fin 3) ≃ Fin (3 ^ k)`. -/
@[expose] noncomputable def equivFin3Pow (k : ℕ) : (Fin k → Fin 3) ≃ Fin (3 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Enumeration equivalence `(Fin k → Fin 2) ≃ Fin (2 ^ k)`. -/
@[expose] noncomputable def equivFin2Pow (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Pair-wise ternary encoding vector `encVec n u : Fin (n / 2) → Fin 3`. -/
@[expose] def encVec (n : ℕ) (u : Fin n → Fin 2) : Fin (n / 2) → Fin 3 :=
  fun j ↦
    pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩)

/-- Unfolding lemma for `encVec`. -/
theorem encVec_apply (n : ℕ) (u : Fin n → Fin 2) (j : Fin (n / 2)) :
    encVec n u j = pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) := rfl

/-- Deterministic blocklength-`n` encoder strategy at rate `R₁ = 1` transmitting `encVec n u`. -/
@[expose] noncomputable def blockEncoder (n : ℕ) : EncoderStrategy (Fin 2) n 1 :=
  fun u ↦
    PMF.pure (Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
      (equivFin3Pow (n / 2) (encVec n u)))

/-- Witness relay strategy collapsing ternary symbols `{1, 2}` to `1` and preserving `0`. -/
@[expose] noncomputable def blockRelayWitness (n : ℕ) : RelayStrategy n 1 1 :=
  fun m₁ ↦
    if h : ∃ s : Fin (n / 2) → Fin 3,
        Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) s) = m₁ then
      let s := Classical.choose h
      let b : Fin (n / 2) → Fin 2 := fun j ↦ if s j = 0 then 0 else 1
      PMF.pure (Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
        (equivFin2Pow (n / 2) b))
    else
      PMF.pure ⟨0, msgCard_pos n 1⟩

/-- Unfolding lemma for `blockRelayWitness`. -/
theorem blockRelayWitness_apply (n : ℕ) (m₁ : Fin (msgCard n 1)) :
    blockRelayWitness n m₁ =
      if h : ∃ s : Fin (n / 2) → Fin 3,
          Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin3Pow (n / 2) s) = m₁ then
        let s := Classical.choose h
        let b : Fin (n / 2) → Fin 2 := fun j ↦ if s j = 0 then 0 else 1
        PMF.pure (Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b))
      else
        PMF.pure ⟨0, msgCard_pos n 1⟩ := rfl

/-- Decode `n / 2` binary symbols into an `n`-bit action vector (with trailing `0` if `n` is odd).
-/
@[expose] def decodeVecOfBits (n : ℕ) (b : Fin (n / 2) → Fin 2) : Fin n → Fin 2 :=
  fun t ↦
    if h : t.val / 2 < n / 2 then
      let p := pairDecode (b ⟨t.val / 2, h⟩)
      if t.val % 2 = 0 then p.1 else p.2
    else
      0

/-- Unfolding lemma for `decodeVecOfBits`. -/
theorem decodeVecOfBits_apply (n : ℕ) (b : Fin (n / 2) → Fin 2) (t : Fin n) :
    decodeVecOfBits n b t =
      if h : t.val / 2 < n / 2 then
        let p := pairDecode (b ⟨t.val / 2, h⟩)
        if t.val % 2 = 0 then p.1 else p.2
      else
        0 := rfl

/-- Witness decoder strategy inverting the `n / 2`-bit relay message via `decodeVecOfBits`. -/
@[expose] noncomputable def blockDecoderWitness (n : ℕ) : DecoderStrategy (Fin 2) n 1 :=
  fun m₂ ↦
    if h : ∃ b : Fin (n / 2) → Fin 2,
        Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b) = m₂ then
      PMF.pure (decodeVecOfBits n (Classical.choose h))
    else
      PMF.pure (fun _ ↦ 0)

/-- Unfolding lemma for `blockDecoderWitness`. -/
theorem blockDecoderWitness_apply (n : ℕ) (m₂ : Fin (msgCard n 1)) :
    blockDecoderWitness n m₂ =
      if h : ∃ b : Fin (n / 2) → Fin 2,
          Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin2Pow (n / 2) b) = m₂ then
        PMF.pure (decodeVecOfBits n (Classical.choose h))
      else
        PMF.pure (fun _ ↦ 0) := rfl

/-! ## Coordinate Pair Splitting and Marginals -/

/-- Split a sum over `Fin n` into `n / 2` adjacent pairs plus an optional odd trailing coordinate.
-/
lemma sum_fin_split (n : ℕ) (g : Fin n → ℝ) :
    ∑ t : Fin n, g t =
      (∑ j : Fin (n / 2), (g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩)) +
      (if _ : n % 2 = 1 then g ⟨2 * (n / 2), by omega⟩ else 0) := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  let e : (Fin (n / 2) × Fin 2) ⊕ Fin (n % 2) ≃ Fin n :=
    { toFun := fun x ↦ match x with
        | Sum.inl (j, b) => ⟨2 * j.val + b.val, by omega⟩
        | Sum.inr r => ⟨2 * (n / 2) + r.val, by omega⟩
      invFun := fun t ↦
        if ht : t.val < 2 * (n / 2) then
          Sum.inl (⟨t.val / 2, by omega⟩, ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩)
        else
          Sum.inr ⟨t.val - 2 * (n / 2), by omega⟩
      left_inv := fun x ↦ by
        rcases x with ⟨j, b⟩ | r
        · have hb : b.val < 2 := b.isLt
          have hlt : 2 * j.val + b.val < 2 * (n / 2) := by omega
          dsimp only
          rw [dite_eq_left hlt]
          congr 1
          exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        · have hlt : ¬ (2 * (n / 2) + r.val < 2 * (n / 2)) := by omega
          dsimp only
          rw [dite_eq_right hlt]
          congr 1
          ext
          simp
      right_inv := fun t ↦ by
        by_cases ht : t.val < 2 * (n / 2)
        · dsimp only
          rw [dite_eq_left ht]
          ext
          simp
          omega
        · dsimp only
          rw [dite_eq_right ht]
          ext
          simp
          omega }
  rw [← Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    rfl
  · by_cases hr : n % 2 = 1
    · rw [dite_eq_left hr]
      have h1 : Fintype.card (Fin 1) = n % 2 := by simp [hr]
      let e1 : Fin 1 ≃ Fin (n % 2) := Fintype.equivFinOfCardEq h1
      rw [← Fintype.sum_equiv e1 (fun x ↦ g (e (Sum.inr (e1 x)))) (fun x ↦ g (e (Sum.inr x)))
        (fun _ ↦ rfl)]
      rw [Fin.sum_univ_one]
      have hz : (e1 0).val = 0 := by omega
      congr 1
      ext
      simp [e, hz]
    · have hr0 : n % 2 = 0 := by omega
      rw [dite_eq_right hr]
      have hemp : IsEmpty (Fin (n % 2)) := by
        rw [hr0]
        infer_instance
      exact Fintype.sum_empty _

/-- Decomposition equivalence
`(Fin n → Fin 2) ≃ ((Fin (n / 2) → Fin 2 × Fin 2) × (Fin (n % 2) → Fin 2))`. -/
@[expose] noncomputable def sumFinSplitEquiv (n : ℕ) :
    (Fin n → Fin 2) ≃ ((Fin (n / 2) → (Fin 2 × Fin 2)) × (Fin (n % 2) → Fin 2)) :=
  { toFun := fun u ↦
      (fun j ↦ (u ⟨2 * j.val, by omega⟩, u ⟨2 * j.val + 1, by omega⟩),
       fun r ↦ u ⟨2 * (n / 2) + r.val, by have := Nat.div_add_mod n 2; omega⟩)
    invFun := fun ⟨p, tail⟩ t ↦
      if ht : t.val < 2 * (n / 2) then
        if t.val % 2 = 0 then (p ⟨t.val / 2, by omega⟩).1 else (p ⟨t.val / 2, by omega⟩).2
      else
        tail ⟨t.val - 2 * (n / 2), by have := Nat.div_add_mod n 2; omega⟩
    left_inv := fun u ↦ by
      ext t
      by_cases ht : t.val < 2 * (n / 2)
      · dsimp only
        rw [dite_eq_left ht]
        split_ifs with hmod
        · have hidx : (⟨t.val / 2, by omega⟩ : Fin (n / 2)) = ⟨t.val / 2, by omega⟩ := rfl
          have h0 : 2 * (t.val / 2) = t.val := by omega
          simp [h0]
        · have h1 : 2 * (t.val / 2) + 1 = t.val := by omega
          simp [h1]
      · dsimp only
        rw [dite_eq_right ht]
        have h2 : 2 * (n / 2) + (t.val - 2 * (n / 2)) = t.val := by omega
        simp [h2]
    right_inv := fun ⟨p, tail⟩ ↦ by
      ext j
      · have hlt : 2 * j.val < 2 * (n / 2) := by omega
        have hmod : (2 * j.val) % 2 = 0 := by omega
        dsimp only
        rw [dite_eq_left hlt, ite_eq_left hmod]
        have hdiv : (⟨(2 * j.val) / 2, by omega⟩ : Fin (n / 2)) = j := by
          ext; simp
        rw [hdiv]
      · have hlt : 2 * j.val + 1 < 2 * (n / 2) := by omega
        have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
        dsimp only
        rw [dite_eq_left hlt, ite_eq_right hmod]
        have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin (n / 2)) = j := by
          ext; simp; omega
        rw [hdiv]
      · have hlt : ¬ (2 * (n / 2) + j.val < 2 * (n / 2)) := by omega
        dsimp only
        rw [dite_eq_right hlt]
        have hsub : (⟨2 * (n / 2) + j.val - 2 * (n / 2), by
            have := Nat.div_add_mod n 2; omega⟩ : Fin (n % 2)) = j := by
          ext; simp
        rw [hsub] }

/-- Unfolding lemma for `(sumFinSplitEquiv n).symm`. -/
theorem sumFinSplitEquiv_symm_apply (n : ℕ)
    (p : Fin (n / 2) → (Fin 2 × Fin 2)) (tail : Fin (n % 2) → Fin 2) (t : Fin n) :
    (sumFinSplitEquiv n).symm (p, tail) t =
      if ht : t.val < 2 * (n / 2) then
        if t.val % 2 = 0 then (p ⟨t.val / 2, by omega⟩).1 else (p ⟨t.val / 2, by omega⟩).2
      else
        tail ⟨t.val - 2 * (n / 2), by have := Nat.div_add_mod n 2; omega⟩ := rfl

/-- Coordinate marginal probability `P(V_t = 1 | M₂ = m₂)` under decoder strategy `τ`. -/
@[expose] noncomputable def coordMargAlpha (n : ℕ) {R₂ : ℝ}
    (τ : DecoderStrategy (Fin 2) n R₂) (t : Fin n) (m₂ : Fin (msgCard n R₂)) : ℝ :=
  ∑ v : Fin n → Fin 2, if v t = 1 then (τ m₂ v).toReal else 0

/-- Unfolding lemma for `coordMargAlpha`. -/
theorem coordMargAlpha_def (n : ℕ) {R₂ : ℝ}
    (τ : DecoderStrategy (Fin 2) n R₂) (t : Fin n) (m₂ : Fin (msgCard n R₂)) :
    coordMargAlpha n τ t m₂ = ∑ v : Fin n → Fin 2, if v t = 1 then (τ m₂ v).toReal else 0 := rfl

/-- Bounds `0 ≤ coordMargAlpha n τ t m₂ ≤ 1`. -/
lemma coordMargAlpha_mem_Icc (n : ℕ) {R₂ : ℝ}
    (τ : DecoderStrategy (Fin 2) n R₂) (t : Fin n) (m₂ : Fin (msgCard n R₂)) :
    coordMargAlpha n τ t m₂ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl],
    ?_⟩
  calc
    coordMargAlpha n τ t m₂
      ≤ ∑ v : Fin n → Fin 2, (τ m₂ v).toReal := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    _ = 1 := sum_pmf_toReal_block (τ m₂)

/-- Coordinate-wise decomposition of `longRunCost` under `persuasionPU` in terms of
`coordMargAlpha`. -/
lemma longRunCost_persuasion_eq (n : ℕ)
    (c : Fin 2 → Fin 2 → ℝ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy (Fin 2) n R₂) :
    longRunCost n persuasionPU c σ μ τ =
      (1 / (n : ℝ)) * ∑ t : Fin n, ∑ m₂ : Fin (msgCard n R₂),
        ((∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n R₁),
            ((1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal) *
              (if u t = 0 then (1 - coordMargAlpha n τ t m₂) * c 0 0 +
                coordMargAlpha n τ t m₂ * c 0 1
              else (1 - coordMargAlpha n τ t m₂) * c 1 0 +
                coordMargAlpha n τ t m₂ * c 1 1))) := by
  classical
  rw [longRunCost_def]
  have hprod : ∀ u : Fin n → Fin 2,
      (∏ t : Fin n, persuasionPU (u t)).toReal = (1 / 2 : ℝ) ^ n := fun u ↦ by
    rw [ENNReal.toReal_prod]
    simp [persuasionPU_toReal]
  have hterm : ∀ u : Fin n → Fin 2, ∀ v : Fin n → Fin 2,
      (jointSourceActionPMF persuasionPU σ μ τ (u, v)).toReal *
        ((1 / (n : ℝ)) * ∑ t : Fin n, c (u t) (v t)) =
      (1 / (n : ℝ)) * ∑ t : Fin n, ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
        (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
          c (u t) (v t) := by
    intro u v
    rw [jointSourceActionPMF_apply]
    have hne1 : ∀ m₁ ∈ (Finset.univ : Finset (Fin (msgCard n R₁))),
        (∑ m₂ : Fin (msgCard n R₂),
          (∏ t : Fin n, persuasionPU (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v) ≠ ⊤ := by
      intro m₁ _
      rw [ENNReal.sum_ne_top]
      intro m₂ _
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.prod_ne_top fun t _ ↦ PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_sum hne1]
    have h1 : ∀ m₁ : Fin (msgCard n R₁),
        (∑ m₂ : Fin (msgCard n R₂),
          (∏ t : Fin n, persuasionPU (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v).toReal =
        ∑ m₂ : Fin (msgCard n R₂),
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal := by
      intro m₁
      have hne2 : ∀ m₂ ∈ (Finset.univ : Finset (Fin (msgCard n R₂))),
          (∏ t : Fin n, persuasionPU (u t)) * σ u m₁ * μ m₁ m₂ * τ m₂ v ≠ ⊤ := by
        intro m₂ _
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (ENNReal.prod_ne_top fun t _ ↦ PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)
      rw [ENNReal.toReal_sum hne2]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, hprod u]
    simp_rw [h1]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hswap_t : (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2, ∑ t : Fin n,
      ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
        (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
          c (u t) (v t)) =
    ∑ t : Fin n, ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2,
      ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
        (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
          c (u t) (v t) := by
    calc
      _ = ∑ u, ∑ t, ∑ v, ∑ m₁, ∑ m₂,
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t) := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ t, ∑ u, ∑ v, ∑ m₁, ∑ m₂,
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t) := Finset.sum_comm
  rw [hswap_t]
  have hswap1 : ∀ t : Fin n,
      (∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2,
        ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t)) =
      ∑ m₂ : Fin (msgCard n R₂), ∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n R₁),
        ((1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal) *
          (∑ v : Fin n → Fin 2, (τ m₂ v).toReal * c (u t) (v t)) := by
    intro t
    rw [Finset.sum_comm]
    have hs1 : (∑ v : Fin n → Fin 2, ∑ u : Fin n → Fin 2,
        ∑ m₁ : Fin (msgCard n R₁), ∑ m₂ : Fin (msgCard n R₂),
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t)) =
      ∑ v : Fin n → Fin 2, ∑ m₂ : Fin (msgCard n R₂), ∑ u : Fin n → Fin 2,
        ∑ m₁ : Fin (msgCard n R₁),
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      calc
        _ = ∑ u, ∑ m₂, ∑ m₁,
            (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
              c (u t) (v t) := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hs2 : (∑ v : Fin n → Fin 2, ∑ m₂ : Fin (msgCard n R₂), ∑ u : Fin n → Fin 2,
        ∑ m₁ : Fin (msgCard n R₁),
          (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal * (τ m₂ v).toReal *
            c (u t) (v t)) =
      ∑ m₂ : Fin (msgCard n R₂), ∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n R₁),
        ((1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal) *
          (∑ v : Fin n → Fin 2, (τ m₂ v).toReal * c (u t) (v t)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    exact hs1.trans hs2
  simp_rw [hswap1]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
  congr 1
  have hsumτ : ∑ v : Fin n → Fin 2, (τ m₂ v).toReal = 1 := sum_pmf_toReal_block (τ m₂)
  have h0 : ∑ v : Fin n → Fin 2, (τ m₂ v).toReal * c 0 (v t) =
      (1 - coordMargAlpha n τ t m₂) * c 0 0 + coordMargAlpha n τ t m₂ * c 0 1 := by
    have hsplit : ∀ v : Fin n → Fin 2,
        (τ m₂ v).toReal * c 0 (v t) =
        (τ m₂ v).toReal * c 0 0 +
          (if v t = 1 then (τ m₂ v).toReal else 0) * (c 0 1 - c 0 0) := by
      intro v
      rcases (by omega : v t = 0 ∨ v t = 1) with hvt | hvt <;> simp [hvt]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsumτ]
    dsimp [coordMargAlpha]
    ring
  have h1 : ∑ v : Fin n → Fin 2, (τ m₂ v).toReal * c 1 (v t) =
      (1 - coordMargAlpha n τ t m₂) * c 1 0 + coordMargAlpha n τ t m₂ * c 1 1 := by
    have hsplit : ∀ v : Fin n → Fin 2,
        (τ m₂ v).toReal * c 1 (v t) =
        (τ m₂ v).toReal * c 1 0 +
          (if v t = 1 then (τ m₂ v).toReal else 0) * (c 1 1 - c 1 0) := by
      intro v
      rcases (by omega : v t = 0 ∨ v t = 1) with hvt | hvt <;> simp [hvt]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsumτ]
    dsimp [coordMargAlpha]
    ring
  rcases (by omega : u t = 0 ∨ u t = 1) with hut | hut
  · simp [hut, h0]
  · simp [hut, h1]

/-- Joint probability `P(U_t = u₀, M₂ = m₂)` under encoder `σ` and relay `μ`. -/
@[expose] noncomputable def jointBitMsgProb (n : ℕ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (t : Fin n) (u₀ : Fin 2) (m₂ : Fin (msgCard n R₂)) : ℝ :=
  ∑ u : Fin n → Fin 2, if u t = u₀ then
    ∑ m₁ : Fin (msgCard n R₁), (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal
  else 0

/-- Unfolding lemma for `jointBitMsgProb`. -/
theorem jointBitMsgProb_def (n : ℕ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (t : Fin n) (u₀ : Fin 2) (m₂ : Fin (msgCard n R₂)) :
    jointBitMsgProb n σ μ t u₀ m₂ =
      ∑ u : Fin n → Fin 2, if u t = u₀ then
        ∑ m₁ : Fin (msgCard n R₁), (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m₂).toReal
      else 0 := rfl

/-- Nonnegativity of `jointBitMsgProb`. -/
lemma jointBitMsgProb_nonneg (n : ℕ) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (t : Fin n) (u₀ : Fin 2) (m₂ : Fin (msgCard n R₂)) :
    0 ≤ jointBitMsgProb n σ μ t u₀ m₂ := by
  refine Finset.sum_nonneg fun u _ ↦ ?_
  split_ifs
  · exact Finset.sum_nonneg fun m₁ _ ↦
      mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · exact le_rfl

private lemma coordMargAlpha_map_update_other {n : ℕ} (p : PMF (Fin n → Fin 2))
    (t t' : Fin n) (ht' : t' ≠ t) (b : Fin 2) :
    (∑ v : Fin n → Fin 2,
      if v t' = 1 then ((p.map (fun w ↦ Function.update w t b)) v).toReal else 0) =
    ∑ w : Fin n → Fin 2, if w t' = 1 then (p w).toReal else 0 := by
  classical
  have hmap : ∀ v : Fin n → Fin 2,
      ((p.map (fun w ↦ Function.update w t b)) v).toReal =
      ∑ w : Fin n → Fin 2, if Function.update w t b = v then (p w).toReal else 0 := by
    intro v
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
      (fun w _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : Function.update w t b = v
    · simp [hw]
    · simp [hw, Ne.symm hw]
  have h1 : ∀ v : Fin n → Fin 2,
      (if v t' = 1 then ((p.map (fun w ↦ Function.update w t b)) v).toReal else 0) =
      ∑ w : Fin n → Fin 2,
        if Function.update w t b = v ∧ w t' = 1 then (p w).toReal else 0 := by
    intro v
    rw [hmap v]
    split_ifs with hvt
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : Function.update w t b = v
      · have hv_eq := congrFun hw t'
        rw [Function.update_of_ne ht'] at hv_eq
        have hwt : w t' = 1 := hv_eq.trans hvt
        simp [hw, hwt]
      · simp [hw]
    · symm
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : Function.update w t b = v
      · have hv_eq := congrFun hw t'
        rw [Function.update_of_ne ht'] at hv_eq
        have hwt : w t' ≠ 1 := fun h ↦ hvt (hv_eq.symm.trans h)
        simp [hw, hwt]
      · simp [hw]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hwt
  · have hcond : ∀ v : Fin n → Fin 2,
        (if Function.update w t b = v ∧ w t' = 1 then (p w).toReal else 0) =
        if v = Function.update w t b then (p w).toReal else 0 := by
      intro v
      by_cases hw : Function.update w t b = v
      · simp [hw, hwt]
      · simp [hw, Ne.symm hw]
    simp_rw [hcond]
    simp
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [hwt]

/-- Coordinate-wise incentive compatibility for any decoder best response `τ` to `(σ, μ)`. -/
lemma decoderBestResponse_persuasion_ic (n : ℕ) (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy (Fin 2) n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy (Fin 2) n R₂)
    (hτ : τ ∈ decoderBestResponse n persuasionPU persuasionC3 σ μ)
    (t : Fin n) (m₂ : Fin (msgCard n R₂)) :
    3 * jointBitMsgProb n σ μ t 0 m₂ * coordMargAlpha n τ t m₂ ≤
      2 * jointBitMsgProb n σ μ t 1 m₂ * coordMargAlpha n τ t m₂ := by
  classical
  rw [mem_decoderBestResponse_iff] at hτ
  let τ' : DecoderStrategy (Fin 2) n R₂ := fun m ↦
    if m = m₂ then (τ m₂).map (fun v ↦ Function.update v t 0) else τ m
  have htest := hτ τ'
  rw [longRunCost_persuasion_eq n, longRunCost_persuasion_eq n] at htest
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le := le_of_mul_le_mul_left htest (by positivity : 0 < (1 / (n : ℝ)))
  have hα_other_m : ∀ t' : Fin n, ∀ m : Fin (msgCard n R₂), m ≠ m₂ →
      coordMargAlpha n τ' t' m = coordMargAlpha n τ t' m := fun t' m hm ↦ by
    simp [coordMargAlpha, τ', hm]
  have hα_other_t : ∀ t' : Fin n, t' ≠ t →
      coordMargAlpha n τ' t' m₂ = coordMargAlpha n τ t' m₂ := fun t' ht' ↦ by
    dsimp [coordMargAlpha, τ']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact coordMargAlpha_map_update_other (τ m₂) t t' ht' 0
  have hα_zero : coordMargAlpha n τ' t m₂ = 0 := by
    dsimp [coordMargAlpha, τ']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hvt
    · have h0 : ((τ m₂).map (fun w ↦ Function.update w t 0)) v = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
        intro w
        have hne : v ≠ Function.update w t 0 := by
          intro heq
          have : v t = 0 := by simp [heq]
          rw [this] at hvt
          exact absurd hvt (by decide)
        simp [hne]
      simp [h0]
    · rfl
  let F : (Fin n → Fin (msgCard n R₂) → ℝ) → Fin n → Fin (msgCard n R₂) → ℝ :=
    fun α t' m ↦
      ∑ u : Fin n → Fin 2, ∑ m₁ : Fin (msgCard n R₁),
        ((1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal) *
          (if u t' = 0 then (1 - α t' m) * persuasionC3 0 0 + α t' m * persuasionC3 0 1
          else (1 - α t' m) * persuasionC3 1 0 + α t' m * persuasionC3 1 1)
  have hF_eq : ∀ α t' m, F α t' m =
      2 * jointBitMsgProb n σ μ t' 1 m +
        (3 * jointBitMsgProb n σ μ t' 0 m - 2 * jointBitMsgProb n σ μ t' 1 m) * α t' m := by
    intro α t' m
    dsimp [F, jointBitMsgProb]
    have hsplit : ∀ u : Fin n → Fin 2,
        (∑ m₁ : Fin (msgCard n R₁),
          ((1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal) *
            (if u t' = 0 then (1 - α t' m) * persuasionC3 0 0 + α t' m * persuasionC3 0 1
            else (1 - α t' m) * persuasionC3 1 0 + α t' m * persuasionC3 1 1)) =
        (if u t' = 0 then
          3 * α t' m * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal
        else
          (2 - 2 * α t' m) * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal) := by
      intro u
      rcases (by omega : u t' = 0 ∨ u t' = 1) with hut | hut
      · simp [hut, persuasionC3_apply, ← Finset.sum_mul]
        ring
      · simp [hut, persuasionC3_apply, ← Finset.sum_mul]
        ring
    simp_rw [hsplit]
    have h0 : ∑ u : Fin n → Fin 2,
        (if u t' = 0 then 3 * α t' m * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal
        else (2 - 2 * α t' m) * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal) =
      3 * α t' m * (∑ u, if u t' = 0 then
        ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal else 0) +
      (2 - 2 * α t' m) * (∑ u, if u t' = 1 then
        ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal else 0) := by
      have hterm2 : ∀ u : Fin n → Fin 2,
          (if u t' = 0 then 3 * α t' m * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal
          else (2 - 2 * α t' m) * ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal) =
          3 * α t' m * (if u t' = 0 then
            ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal else 0) +
          (2 - 2 * α t' m) * (if u t' = 1 then
            ∑ m₁, (1 / 2 : ℝ) ^ n * (σ u m₁).toReal * (μ m₁ m).toReal else 0) := by
        intro u
        rcases (by omega : u t' = 0 ∨ u t' = 1) with hut | hut <;> simp [hut]
      simp_rw [hterm2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0]
    ring
  change ∑ t' : Fin n, ∑ m : Fin (msgCard n R₂), F (coordMargAlpha n τ) t' m ≤
    ∑ t' : Fin n, ∑ m : Fin (msgCard n R₂), F (coordMargAlpha n τ') t' m at hsum_le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hsum_le
  have hrest_t : ∑ t' ∈ Finset.univ.erase t, ∑ m : Fin (msgCard n R₂),
      F (coordMargAlpha n τ) t' m =
    ∑ t' ∈ Finset.univ.erase t, ∑ m : Fin (msgCard n R₂),
      F (coordMargAlpha n τ') t' m := by
    refine Finset.sum_congr rfl fun t' ht' ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = m₂
    · subst hm
      rw [hF_eq, hF_eq, hα_other_t t' (Finset.mem_erase.mp ht').1]
    · rw [hF_eq, hF_eq, hα_other_m t' m hm]
  rw [hrest_t] at hsum_le
  have ht_le : ∑ m : Fin (msgCard n R₂), F (coordMargAlpha n τ) t m ≤
      ∑ m : Fin (msgCard n R₂), F (coordMargAlpha n τ') t m := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₂),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m₂)] at ht_le
  have hrest_m : ∑ m ∈ Finset.univ.erase m₂, F (coordMargAlpha n τ) t m =
      ∑ m ∈ Finset.univ.erase m₂, F (coordMargAlpha n τ') t m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hF_eq, hF_eq, hα_other_m t m (Finset.mem_erase.mp hm).1]
  rw [hrest_m] at ht_le
  have hm_le : F (coordMargAlpha n τ) t m₂ ≤ F (coordMargAlpha n τ') t m₂ := by linarith
  rw [hF_eq, hF_eq, hα_zero] at hm_le
  linarith

/-! ## Pair-Code Message Probabilities and Witness Cost Evaluation -/

/-- Joint probability `P(pairCode U_{2j} U_{2j+1} = c, M₂ = m₂)` under `blockEncoder n`. -/
@[expose] noncomputable def pairCodeMsgProb (n : ℕ) (j : Fin (n / 2))
    (μ : RelayStrategy n 1 1) (c : Fin 3) (m₂ : Fin (msgCard n 1)) : ℝ :=
  ∑ u : Fin n → Fin 2,
    if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = c then
      ∑ m₁ : Fin (msgCard n 1), (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
    else 0

/-- Unfolding lemma for `pairCodeMsgProb`. -/
theorem pairCodeMsgProb_def (n : ℕ) (j : Fin (n / 2))
    (μ : RelayStrategy n 1 1) (c : Fin 3) (m₂ : Fin (msgCard n 1)) :
    pairCodeMsgProb n j μ c m₂ =
      ∑ u : Fin n → Fin 2,
        if pairCode (u ⟨2 * j.val, by omega⟩) (u ⟨2 * j.val + 1, by omega⟩) = c then
          ∑ m₁ : Fin (msgCard n 1),
            (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
        else 0 := rfl

/-- Nonnegativity of `pairCodeMsgProb`. -/
lemma pairCodeMsgProb_nonneg (n : ℕ) (j : Fin (n / 2))
    (μ : RelayStrategy n 1 1) (c : Fin 3) (m₂ : Fin (msgCard n 1)) :
    0 ≤ pairCodeMsgProb n j μ c m₂ := by
  refine Finset.sum_nonneg fun u _ ↦ ?_
  split_ifs
  · exact Finset.sum_nonneg fun m₁ _ ↦
      mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · exact le_rfl

/-- Express single-bit joint probabilities `jointBitMsgProb` for pair `j` in terms of
`pairCodeMsgProb`. -/
lemma jointBitMsgProb_in_terms_of_pairCodeMsgProb (n : ℕ) (j : Fin (n / 2))
    (μ : RelayStrategy n 1 1) (m₂ : Fin (msgCard n 1)) :
    let t₀ : Fin n := ⟨2 * j.val, by omega⟩
    let t₁ : Fin n := ⟨2 * j.val + 1, by omega⟩
    let r₀ := pairCodeMsgProb n j μ 0 m₂
    let r₁ := pairCodeMsgProb n j μ 1 m₂
    let r₂ := pairCodeMsgProb n j μ 2 m₂
    jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ = r₁ + (1 / 2 : ℝ) * r₂ ∧
    jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ = r₀ + (1 / 2 : ℝ) * r₂ ∧
    jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ = r₀ + (1 / 2 : ℝ) * r₂ ∧
    jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ = r₁ + (1 / 2 : ℝ) * r₂ := by
  classical
  dsimp only
  let t₀ : Fin n := ⟨2 * j.val, by omega⟩
  let t₁ : Fin n := ⟨2 * j.val + 1, by omega⟩
  have hne_t : t₀ ≠ t₁ := by
    intro h
    have : t₀.val = t₁.val := congrArg Fin.val h
    dsimp [t₀, t₁] at this
    omega
  let flip : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun u t ↦ if t = t₀ ∨ t = t₁ then 1 - u t else u t
      invFun := fun u t ↦ if t = t₀ ∨ t = t₁ then 1 - u t else u t
      left_inv := fun u ↦ by
        ext t
        by_cases h : t = t₀ ∨ t = t₁
        · simp only [h, ↓reduceIte]
          rcases (by omega : u t = 0 ∨ u t = 1) with hu | hu <;> simp [hu]
        · simp [h]
      right_inv := fun u ↦ by
        ext t
        by_cases h : t = t₀ ∨ t = t₁
        · simp only [h, ↓reduceIte]
          rcases (by omega : u t = 0 ∨ u t = 1) with hu | hu <;> simp [hu]
        · simp [h] }
  have henc_flip : ∀ u : Fin n → Fin 2,
      pairCode (u t₀) (u t₁) = 2 → encVec n (flip u) = encVec n u := by
    intro u hpc
    ext j'
    dsimp [encVec]
    by_cases hj : j' = j
    · subst hj
      have ht0' : flip u t₀ = 1 - u t₀ := by simp [flip]
      have ht1' : flip u t₁ = 1 - u t₁ := by simp [flip]
      have hpair : pairCode (flip u t₀) (flip u t₁) = pairCode (u t₀) (u t₁) := by
        rw [ht0', ht1']
        rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
          rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
          simp [pairCode, h0, h1] at hpc ⊢
      simpa [t₀, t₁] using congrArg Fin.val hpair
    · have hneq0 : (⟨2 * j'.val, by omega⟩ : Fin n) ≠ t₀ := by
        intro h
        apply hj
        ext
        have : (⟨2 * j'.val, by omega⟩ : Fin n).val = t₀.val := congrArg Fin.val h
        dsimp [t₀] at this
        omega
      have hneq1 : (⟨2 * j'.val, by omega⟩ : Fin n) ≠ t₁ := by
        intro h
        have : (⟨2 * j'.val, by omega⟩ : Fin n).val = t₁.val := congrArg Fin.val h
        dsimp [t₁] at this
        omega
      have hneq2 : (⟨2 * j'.val + 1, by omega⟩ : Fin n) ≠ t₀ := by
        intro h
        have : (⟨2 * j'.val + 1, by omega⟩ : Fin n).val = t₀.val := congrArg Fin.val h
        dsimp [t₀] at this
        omega
      have hneq3 : (⟨2 * j'.val + 1, by omega⟩ : Fin n) ≠ t₁ := by
        intro h
        apply hj
        ext
        have : (⟨2 * j'.val + 1, by omega⟩ : Fin n).val = t₁.val := congrArg Fin.val h
        dsimp [t₁] at this
        omega
      simp [flip, hneq0, hneq1, hneq2, hneq3]
  have hwt_flip : ∀ u : Fin n → Fin 2,
      pairCode (u t₀) (u t₁) = 2 →
      (∑ m₁ : Fin (msgCard n 1),
        (1 / 2 : ℝ) ^ n * (blockEncoder n (flip u) m₁).toReal * (μ m₁ m₂).toReal) =
      (∑ m₁ : Fin (msgCard n 1),
        (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal) := by
    intro u hpc
    have heq : blockEncoder n (flip u) = blockEncoder n u := by
      simp [blockEncoder, henc_flip u hpc]
    rw [heq]
  let w : (Fin n → Fin 2) → ℝ := fun u ↦
    ∑ m₁ : Fin (msgCard n 1), (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
  have hr2_eq : pairCodeMsgProb n j μ 2 m₂ =
      (∑ u : Fin n → Fin 2, if u t₀ = 0 ∧ u t₁ = 0 then w u else 0) +
      (∑ u : Fin n → Fin 2, if u t₀ = 1 ∧ u t₁ = 1 then w u else 0) := by
    dsimp [pairCodeMsgProb, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if pairCode (u t₀) (u t₁) = 2 then w u else 0) =
      (if u t₀ = 0 ∧ u t₁ = 0 then w u else 0) + (if u t₀ = 1 ∧ u t₁ = 1 then w u else 0)
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [pairCode, h0, h1]
  have h00_11 : (∑ u : Fin n → Fin 2, if u t₀ = 0 ∧ u t₁ = 0 then w u else 0) =
      (∑ u : Fin n → Fin 2, if u t₀ = 1 ∧ u t₁ = 1 then w u else 0) := by
    rw [← Fintype.sum_equiv flip
      (fun u ↦ if flip u t₀ = 0 ∧ flip u t₁ = 0 then w (flip u) else 0)
      (fun u ↦ if u t₀ = 0 ∧ u t₁ = 0 then w u else 0)
      (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have ht0' : flip u t₀ = 1 - u t₀ := by simp [flip]
    have ht1' : flip u t₁ = 1 - u t₁ := by simp [flip]
    rw [ht0', ht1']
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · have hw : w (flip u) = w u := hwt_flip u (by simp [pairCode, h0, h1])
      simp [h0, h1, hw]
  have h00_half : (∑ u : Fin n → Fin 2, if u t₀ = 0 ∧ u t₁ = 0 then w u else 0) =
      (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [hr2_eq, h00_11]
    ring
  have h11_half : (∑ u : Fin n → Fin 2, if u t₀ = 1 ∧ u t₁ = 1 then w u else 0) =
      (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [← h00_11]
    exact h00_half
  have hr0_eq : pairCodeMsgProb n j μ 0 m₂ =
      ∑ u : Fin n → Fin 2, if u t₀ = 0 ∧ u t₁ = 1 then w u else 0 := by
    dsimp [pairCodeMsgProb, w]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if pairCode (u t₀) (u t₁) = 0 then w u else 0) =
      if u t₀ = 0 ∧ u t₁ = 1 then w u else 0
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [pairCode, h0, h1]
  have hr1_eq : pairCodeMsgProb n j μ 1 m₂ =
      ∑ u : Fin n → Fin 2, if u t₀ = 1 ∧ u t₁ = 0 then w u else 0 := by
    dsimp [pairCodeMsgProb, w]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if pairCode (u t₀) (u t₁) = 1 then w u else 0) =
      if u t₀ = 1 ∧ u t₁ = 0 then w u else 0
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [pairCode, h0, h1]
  have hjt01 : jointBitMsgProb n (blockEncoder n) μ t₀ 1 m₂ =
      pairCodeMsgProb n j μ 1 m₂ + (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [hr1_eq, ← h11_half]
    dsimp [jointBitMsgProb, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [h0, h1]
  have hjt00 : jointBitMsgProb n (blockEncoder n) μ t₀ 0 m₂ =
      pairCodeMsgProb n j μ 0 m₂ + (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [hr0_eq, ← h00_half]
    dsimp [jointBitMsgProb, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [h0, h1]
  have hjt11 : jointBitMsgProb n (blockEncoder n) μ t₁ 1 m₂ =
      pairCodeMsgProb n j μ 0 m₂ + (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [hr0_eq, ← h11_half]
    dsimp [jointBitMsgProb, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [h0, h1]
  have hjt10 : jointBitMsgProb n (blockEncoder n) μ t₁ 0 m₂ =
      pairCodeMsgProb n j μ 1 m₂ + (1 / 2 : ℝ) * pairCodeMsgProb n j μ 2 m₂ := by
    rw [hr1_eq, ← h00_half]
    dsimp [jointBitMsgProb, w]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases (by omega : u t₀ = 0 ∨ u t₀ = 1) with h0 | h0 <;>
      rcases (by omega : u t₁ = 0 ∨ u t₁ = 1) with h1 | h1 <;>
      simp [h0, h1]
  exact ⟨hjt01, hjt00, hjt11, hjt10⟩

/-- Symmetry of the leftover bit `t_last = 2 * (n / 2)` for odd `n` under `blockEncoder n`. -/
lemma leftoverBitMsgProb_eq (n : ℕ) (hn_odd : n % 2 = 1)
    (μ : RelayStrategy n 1 1) (m₂ : Fin (msgCard n 1)) :
    let t_last : Fin n := ⟨2 * (n / 2), by omega⟩
    jointBitMsgProb n (blockEncoder n) μ t_last 0 m₂ =
      jointBitMsgProb n (blockEncoder n) μ t_last 1 m₂ := by
  classical
  dsimp only
  let t_last : Fin n := ⟨2 * (n / 2), by omega⟩
  let flip : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun u t ↦ if t = t_last then 1 - u t_last else u t
      invFun := fun u t ↦ if t = t_last then 1 - u t_last else u t
      left_inv := fun u ↦ by
        ext t
        by_cases h : t = t_last
        · subst h
          rcases (by omega : u t_last = 0 ∨ u t_last = 1) with hu | hu <;> simp [hu]
        · simp [h]
      right_inv := fun u ↦ by
        ext t
        by_cases h : t = t_last
        · subst h
          rcases (by omega : u t_last = 0 ∨ u t_last = 1) with hu | hu <;> simp [hu]
        · simp [h] }
  have henc : ∀ u : Fin n → Fin 2, encVec n (flip u) = encVec n u := by
    intro u
    ext j
    dsimp [encVec]
    have hneq0 : (⟨2 * j.val, by omega⟩ : Fin n) ≠ t_last := by
      intro h
      have : (⟨2 * j.val, by omega⟩ : Fin n).val = t_last.val := congrArg Fin.val h
      dsimp [t_last] at this
      omega
    have hneq1 : (⟨2 * j.val + 1, by omega⟩ : Fin n) ≠ t_last := by
      intro h
      have : (⟨2 * j.val + 1, by omega⟩ : Fin n).val = t_last.val := congrArg Fin.val h
      dsimp [t_last] at this
      omega
    simp [flip, hneq0, hneq1]
  dsimp [jointBitMsgProb]
  rw [← Fintype.sum_equiv flip
    (fun u ↦ if flip u t_last = 0 then
      ∑ m₁ : Fin (msgCard n 1),
        (1 / 2 : ℝ) ^ n * (blockEncoder n (flip u) m₁).toReal * (μ m₁ m₂).toReal
    else 0)
    (fun u ↦ if u t_last = 0 then
      ∑ m₁ : Fin (msgCard n 1), (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
    else 0)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hbl : blockEncoder n (flip u) = blockEncoder n u := by
    simp [blockEncoder, henc u]
  rw [hbl]
  have hflip_val : flip u t_last = 1 - u t_last := by simp [flip]
  change (if flip u t_last = 0 then
      ∑ m₁ : Fin (msgCard n 1), (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
    else 0) =
    if u t_last = 1 then
      ∑ m₁ : Fin (msgCard n 1), (1 / 2 : ℝ) ^ n * (blockEncoder n u m₁).toReal * (μ m₁ m₂).toReal
    else 0
  rw [hflip_val]
  rcases (by omega : u t_last = 0 ∨ u t_last = 1) with hu | hu <;> simp [hu]

/-- Relay long-run cost achieved by the witness triple
`(blockEncoder n, blockRelayWitness n, blockDecoderWitness n)`. -/
lemma blockWitness_longRunCost (n : ℕ) :
    longRunCost n persuasionPU persuasionC2 (blockEncoder n)
      (blockRelayWitness n) (blockDecoderWitness n) =
      (((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ)) / (n : ℝ) := by
  classical
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hwitness_m2 : ∀ u : Fin n → Fin 2,
      let b : Fin (n / 2) → Fin 2 := fun j ↦ if encVec n u j = 0 then 0 else 1
      let m₂ := Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
        (equivFin2Pow (n / 2) b)
      (∀ m₁, (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂).toReal =
        if m₁ = Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) (encVec n u)) then 1 else 0) ∧
      (∀ m₂', m₂' ≠ m₂ → ∀ m₁,
        (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂').toReal = 0) ∧
      blockDecoderWitness n m₂ = PMF.pure (decodeVecOfBits n b) := by
    intro u
    dsimp only
    set s := encVec n u
    set m₁₀ := Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
      (equivFin3Pow (n / 2) s)
    set b : Fin (n / 2) → Fin 2 := fun j ↦ if s j = 0 then 0 else 1
    set m₂ := Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
      (equivFin2Pow (n / 2) b)
    have hinj3 : ∀ s₁ s₂ : Fin (n / 2) → Fin 3,
        Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) s₁) =
        Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) s₂) → s₁ = s₂ := by
      intro s₁ s₂ h
      exact (equivFin3Pow (n / 2)).injective (Fin.castLE_injective _ h)
    have hinj2 : ∀ b₁ b₂ : Fin (n / 2) → Fin 2,
        Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b₁) =
        Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b₂) → b₁ = b₂ := by
      intro b₁ b₂ h
      exact (equivFin2Pow (n / 2)).injective (Fin.castLE_injective _ h)
    have hex3 : ∃ s' : Fin (n / 2) → Fin 3,
        Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin3Pow (n / 2) s') = m₁₀ := ⟨s, rfl⟩
    have hch3 : Classical.choose hex3 = s := hinj3 _ _ (Classical.choose_spec hex3)
    have hrel_m10 : blockRelayWitness n m₁₀ = PMF.pure m₂ := by
      dsimp [blockRelayWitness]
      rw [dite_eq_left hex3, hch3]
    have hex2 : ∃ b' : Fin (n / 2) → Fin 2,
        Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
          (equivFin2Pow (n / 2) b') = m₂ := ⟨b, rfl⟩
    have hch2 : Classical.choose hex2 = b := hinj2 _ _ (Classical.choose_spec hex2)
    have hdec_m2 : blockDecoderWitness n m₂ = PMF.pure (decodeVecOfBits n b) := by
      dsimp [blockDecoderWitness]
      rw [dite_eq_left hex2, hch2]
    refine ⟨?_, ?_, hdec_m2⟩
    · intro m₁
      by_cases hm : m₁ = m₁₀
      · subst hm
        have henc1 : blockEncoder n u = PMF.pure m₁₀ := rfl
        rw [henc1, hrel_m10]
        simp [m₁₀, s]
      · have henc0 : blockEncoder n u m₁ = 0 := by
          change (PMF.pure m₁₀) m₁ = 0
          simp [hm]
        rw [henc0]
        simp [m₁₀, s, hm]
    · intro m₂' hm₂' m₁
      by_cases hm : m₁ = m₁₀
      · subst hm
        have henc1 : blockEncoder n u = PMF.pure m₁₀ := rfl
        rw [henc1, hrel_m10]
        simp [hm₂']
      · have henc0 : blockEncoder n u m₁ = 0 := by
          change (PMF.pure m₁₀) m₁ = 0
          simp [hm]
        rw [henc0]
        simp
  rw [longRunCost_def]
  have hterm_u : ∀ u : Fin n → Fin 2,
      (∑ v : Fin n → Fin 2,
        (jointSourceActionPMF persuasionPU (blockEncoder n)
          (blockRelayWitness n) (blockDecoderWitness n) (u, v)).toReal *
          ((1 / (n : ℝ)) * ∑ t : Fin n, persuasionC2 (u t) (v t))) =
      (1 / 2 : ℝ) ^ n * ((1 / (n : ℝ)) *
        ((∑ j : Fin (n / 2),
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) +
          ((n % 2 : ℕ) : ℝ))) := by
    intro u
    obtain ⟨hm1, hm2, hdec⟩ := hwitness_m2 u
    set b : Fin (n / 2) → Fin 2 := fun j ↦ if encVec n u j = 0 then 0 else 1
    set m₂ := Fin.castLE ((card_fin2_le_two_pow n).trans_eq (msgCard_one n).symm)
      (equivFin2Pow (n / 2) b)
    set v₀ := decodeVecOfBits n b
    have hjnt : ∀ v : Fin n → Fin 2,
        (jointSourceActionPMF persuasionPU (blockEncoder n)
          (blockRelayWitness n) (blockDecoderWitness n) (u, v)).toReal =
        if v = v₀ then (1 / 2 : ℝ) ^ n else 0 := by
      intro v
      rw [jointSourceActionPMF_apply]
      have hprod_u : (∏ t : Fin n, persuasionPU (u t)) = ((1 / 2 : ℝ≥0∞) ^ n) := by
        have h1 : ∀ t : Fin n, persuasionPU (u t) = 1 / 2 := fun t ↦ by
          change PMF.uniformFintype (Fin 2) (u t) = 1 / 2
          simp [PMF.uniformFintype_apply]
        simp [h1]
      rw [hprod_u]
      by_cases hv : v = v₀
      · subst hv
        have hsum_m2 : ∑ m₁ : Fin (msgCard n 1), ∑ m₂' : Fin (msgCard n 1),
            ((1 / 2 : ℝ≥0∞) ^ n * blockEncoder n u m₁ * blockRelayWitness n m₁ m₂' *
              blockDecoderWitness n m₂' v₀) = (1 / 2 : ℝ≥0∞) ^ n := by
          set m₁₀ := Fin.castLE ((card_fin3_le_two_pow n).trans_eq (msgCard_one n).symm)
            (equivFin3Pow (n / 2) (encVec n u))
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₁₀)]
          have hzero1 : ∑ m₁ ∈ Finset.univ.erase m₁₀, ∑ m₂' : Fin (msgCard n 1),
              ((1 / 2 : ℝ≥0∞) ^ n * blockEncoder n u m₁ * blockRelayWitness n m₁ m₂' *
                blockDecoderWitness n m₂' v₀) = 0 := by
            refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂' _ ↦ ?_
            have hne : m₁ ≠ m₁₀ := (Finset.mem_erase.mp hm₁).1
            have h0 : blockEncoder n u m₁ = 0 := by simp [blockEncoder, m₁₀, hne]
            simp [h0]
          rw [hzero1, add_zero]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₂)]
          have hzero2 : ∑ m₂' ∈ Finset.univ.erase m₂,
              ((1 / 2 : ℝ≥0∞) ^ n * blockEncoder n u m₁₀ * blockRelayWitness n m₁₀ m₂' *
                blockDecoderWitness n m₂' v₀) = 0 := by
            refine Finset.sum_eq_zero fun m₂' hm₂' ↦ ?_
            have hne : m₂' ≠ m₂ := (Finset.mem_erase.mp hm₂').1
            have h0 : (blockEncoder n u m₁₀).toReal * (blockRelayWitness n m₁₀ m₂').toReal = 0 :=
              hm2 m₂' hne m₁₀
            have h0' : blockEncoder n u m₁₀ * blockRelayWitness n m₁₀ m₂' = 0 := by
              rcases mul_eq_zero.mp h0 with ha | hb
              · rw [((ENNReal.toReal_eq_zero_iff _).mp ha).resolve_right (PMF.apply_ne_top _ _),
                  zero_mul]
              · rw [((ENNReal.toReal_eq_zero_iff _).mp hb).resolve_right (PMF.apply_ne_top _ _),
                  mul_zero]
            rw [mul_assoc ((1 / 2 : ℝ≥0∞) ^ n), h0', mul_zero, zero_mul]
          rw [hzero2, add_zero]
          have h1' : (blockEncoder n u m₁₀).toReal * (blockRelayWitness n m₁₀ m₂).toReal = 1 := by
            rw [hm1 m₁₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have h1'' : blockEncoder n u m₁₀ * blockRelayWitness n m₁₀ m₂ = 1 := by
            rw [← ENNReal.toReal_eq_one_iff]
            simp [ENNReal.toReal_mul, h1']
          rw [mul_assoc ((1 / 2 : ℝ≥0∞) ^ n), h1'', mul_one, hdec]
          simp
        rw [hsum_m2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        simp
      · have hzero : ∑ m₁ : Fin (msgCard n 1), ∑ m₂' : Fin (msgCard n 1),
            ((1 / 2 : ℝ≥0∞) ^ n * blockEncoder n u m₁ * blockRelayWitness n m₁ m₂' *
              blockDecoderWitness n m₂' v) = 0 := by
          refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂' _ ↦ ?_
          by_cases hm2' : m₂' = m₂
          · subst hm2'
            rw [hdec]
            simp [hv]
          · have h0 : (blockEncoder n u m₁).toReal * (blockRelayWitness n m₁ m₂').toReal = 0 :=
              hm2 m₂' hm2' m₁
            have h0' : blockEncoder n u m₁ * blockRelayWitness n m₁ m₂' = 0 := by
              rcases mul_eq_zero.mp h0 with ha | hb
              · rw [((ENNReal.toReal_eq_zero_iff _).mp ha).resolve_right (PMF.apply_ne_top _ _),
                  zero_mul]
              · rw [((ENNReal.toReal_eq_zero_iff _).mp hb).resolve_right (PMF.apply_ne_top _ _),
                  mul_zero]
            rw [mul_assoc ((1 / 2 : ℝ≥0∞) ^ n), h0', mul_zero, zero_mul]
        rw [hzero, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
        simp
    simp_rw [hjnt]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    congr 1
    rw [sum_fin_split n (fun t ↦ persuasionC2 (u t) (v₀ t))]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt0 : (2 * j.val) / 2 < n / 2 := by omega
      have hmod0 : (2 * j.val) % 2 = 0 := by omega
      have hq0 : (⟨(2 * j.val) / 2, hlt0⟩ : Fin (n / 2)) = j := by ext; simp
      have hlt1 : (2 * j.val + 1) / 2 < n / 2 := by omega
      have hmod1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hq1 : (⟨(2 * j.val + 1) / 2, hlt1⟩ : Fin (n / 2)) = j := by ext; simp; omega
      have hv0 : v₀ ⟨2 * j.val, by omega⟩ = (pairDecode (b j)).1 := by
        dsimp [v₀, decodeVecOfBits]
        rw [dite_eq_left hlt0, ite_eq_left hmod0, hq0]
      have hv1 : v₀ ⟨2 * j.val + 1, by omega⟩ = (pairDecode (b j)).2 := by
        dsimp [v₀, decodeVecOfBits]
        rw [dite_eq_left hlt1, ite_eq_right hmod1, hq1]
      rw [hv0, hv1]
      rcases (by omega : u ⟨2 * j.val, by omega⟩ = 0 ∨ u ⟨2 * j.val, by omega⟩ = 1) with ha | ha <;>
        rcases (by omega : u ⟨2 * j.val + 1, by omega⟩ = 0 ∨
          u ⟨2 * j.val + 1, by omega⟩ = 1) with hb | hb <;>
        simp [encVec, b, pairCode, pairDecode, persuasionC2_apply, ha, hb]; norm_num
    · by_cases hr : n % 2 = 1
      · rw [dite_eq_left hr]
        have hlt : ¬ ((2 * (n / 2)) / 2 < n / 2) := by omega
        have hvlast : v₀ ⟨2 * (n / 2), by omega⟩ = 0 := by
          dsimp [v₀, decodeVecOfBits]
          rw [dite_eq_right hlt]
        rw [hvlast, hr]
        simp [persuasionC2_apply]
      · have hr0 : n % 2 = 0 := by omega
        rw [dite_eq_right hr, hr0]
        simp
  simp_rw [hterm_u]
  have hsum_pairs : (∑ u : Fin n → Fin 2,
      (1 / 2 : ℝ) ^ n * ((∑ j : Fin (n / 2),
        (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
          then (2 : ℝ) else 1)) +
        ((n % 2 : ℕ) : ℝ))) =
      ((2 * (n / 2) : ℕ) : ℝ) * (5 / 8 : ℝ) + ((n % 2 : ℕ) : ℝ) := by
    have hsplit_u : (∑ u : Fin n → Fin 2,
        (1 / 2 : ℝ) ^ n * ((∑ j : Fin (n / 2),
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) +
          ((n % 2 : ℕ) : ℝ))) =
      (∑ j : Fin (n / 2), ∑ u : Fin n → Fin 2,
        (1 / 2 : ℝ) ^ n *
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) +
      (∑ u : Fin n → Fin 2, (1 / 2 : ℝ) ^ n * ((n % 2 : ℕ) : ℝ)) := by
      have hterm1 : ∀ u : Fin n → Fin 2,
          (1 / 2 : ℝ) ^ n * ((∑ j : Fin (n / 2),
            (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
              then (2 : ℝ) else 1)) +
            ((n % 2 : ℕ) : ℝ)) =
          (∑ j : Fin (n / 2), (1 / 2 : ℝ) ^ n *
            (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
              then (2 : ℝ) else 1)) +
          (1 / 2 : ℝ) ^ n * ((n % 2 : ℕ) : ℝ) := fun u ↦ by
        rw [mul_add, Finset.mul_sum]
      simp_rw [hterm1, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    rw [hsplit_u]
    have hconst : ∑ _u : Fin n → Fin 2, (1 / 2 : ℝ) ^ n * ((n % 2 : ℕ) : ℝ) =
        ((n % 2 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      simp
    have hj_val : ∀ j : Fin (n / 2),
        (∑ u : Fin n → Fin 2, (1 / 2 : ℝ) ^ n *
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) = 5 / 4 := by
      intro j
      let e : (Fin (n / 2) → (Fin 2 × Fin 2)) × (Fin (n % 2) → Fin 2) ≃ (Fin n → Fin 2) :=
        (sumFinSplitEquiv n).symm
      rw [← Fintype.sum_equiv e
        (fun x ↦ (1 / 2 : ℝ) ^ n *
          (if e x ⟨2 * j.val, by omega⟩ = 0 ∧ e x ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1))
        (fun u ↦ (1 / 2 : ℝ) ^ n *
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1))
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      have henc_j0 : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
          e (p, tail) ⟨2 * j.val, by omega⟩ = (p j).1 := fun p tail ↦ by
        have hlt0 : 2 * j.val < 2 * (n / 2) := by omega
        have hmod0 : (2 * j.val) % 2 = 0 := by omega
        have hq0 : (⟨(2 * j.val) / 2, by omega⟩ : Fin (n / 2)) = j := by ext; simp
        dsimp [e, sumFinSplitEquiv]
        rw [dite_eq_left hlt0, ite_eq_left hmod0, hq0]
      have henc_j1 : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2), ∀ tail : Fin (n % 2) → Fin 2,
          e (p, tail) ⟨2 * j.val + 1, by omega⟩ = (p j).2 := fun p tail ↦ by
        have hlt1 : 2 * j.val + 1 < 2 * (n / 2) := by omega
        have hmod1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hq1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin (n / 2)) = j := by ext; simp; omega
        dsimp [e, sumFinSplitEquiv]
        rw [dite_eq_left hlt1, ite_eq_right hmod1, hq1]
      simp_rw [henc_j0, henc_j1]
      have hinner : ∀ p : Fin (n / 2) → (Fin 2 × Fin 2),
          (∑ _tail : Fin (n % 2) → Fin 2, (1 / 2 : ℝ) ^ n *
            (if (p j).1 = 0 ∧ (p j).2 = 0 then (2 : ℝ) else 1)) =
          (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n *
            (if (p j).1 = 0 ∧ (p j).2 = 0 then (2 : ℝ) else 1) := by
        intro p
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        simp [mul_assoc]
      simp_rw [hinner, ← Finset.mul_sum]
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
      have hsum_ab : (∑ p : Fin (n / 2) → (Fin 2 × Fin 2),
          if (p j).1 = 0 ∧ (p j).2 = 0 then (2 : ℝ) else 1) =
          (4 : ℝ) ^ (n / 2 - 1) * 5 := by
        rw [Fintype.sum_equiv eqP
          (fun p ↦ if (p j).1 = 0 ∧ (p j).2 = 0 then (2 : ℝ) else 1)
          (fun x ↦ if x.1.1 = 0 ∧ x.1.2 = 0 then (2 : ℝ) else 1)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        have hconst_r : ∀ x : Fin 2 × Fin 2,
            (∑ _rest : { i : Fin (n / 2) // i ≠ j } → (Fin 2 × Fin 2),
              if x.1 = 0 ∧ x.2 = 0 then (2 : ℝ) else 1) =
            (4 : ℝ) ^ (n / 2 - 1) * (if x.1 = 0 ∧ x.2 = 0 then (2 : ℝ) else 1) := by
          intro x
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        simp_rw [hconst_r, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num
      rw [hsum_ab]
      have hpow1 : (2 : ℝ) ^ (n % 2) * (1 / 2 : ℝ) ^ n * ((4 : ℝ) ^ (n / 2 - 1) * 5) = 5 / 4 := by
        have hj_lt : j.val < n / 2 := j.isLt
        have h4 : (4 : ℝ) ^ (n / 2 - 1) = (2 : ℝ) ^ (2 * (n / 2 - 1)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        have hn_eq : (2 : ℝ) ^ n =
            (2 : ℝ) ^ (n % 2) * (2 : ℝ) ^ (2 * (n / 2 - 1)) * (2 : ℝ) ^ 2 := by
          rw [← pow_add, ← pow_add, show n % 2 + 2 * (n / 2 - 1) + 2 = n by omega]
        rw [h4, one_div, inv_pow, hn_eq, mul_inv, mul_inv]
        field_simp
        ring
      exact hpow1
    simp_rw [hj_val]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hconst]
    push_cast
    ring
  have hrearr : (∑ u : Fin n → Fin 2,
      (1 / 2 : ℝ) ^ n * (1 / (n : ℝ) *
        ((∑ j : Fin (n / 2),
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) +
          ((n % 2 : ℕ) : ℝ)))) =
      (1 / (n : ℝ)) * ∑ u : Fin n → Fin 2,
        (1 / 2 : ℝ) ^ n * ((∑ j : Fin (n / 2),
          (if u ⟨2 * j.val, by omega⟩ = 0 ∧ u ⟨2 * j.val + 1, by omega⟩ = 0
            then (2 : ℝ) else 1)) +
          ((n % 2 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hrearr, hsum_pairs]
  ring

end Papers.arxiv_2210_00533

end
