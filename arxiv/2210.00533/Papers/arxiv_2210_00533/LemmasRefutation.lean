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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutation of Lemmas 1 and 2 (`arXiv:2210.00533v1`)

This module provides explicit, `sorry`-free counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) refuting both converse lemmas in Rony Bou Rouphael and Maël Le
Treust, "Strategic Communication via Cascade Multiple-Description Network" (`arXiv:2210.00533v1`):

- `not_lemma1_markov_W1_W2_V` and `not_lemma1_factorization` refute Lemma 1 (`lemma:decomposition`,
  `main.tex:678-692`), showing that $W_1 = (M_1, T)$ and $V = V_T$ remain correlated through the
  time-sharing index $T$ conditioned on $W_2 = M_2$.
- `not_lemma2_cost_factorization`, `not_lemma2_decoder_br_set`, and `not_lemma2_relay_br_set`
  refute Lemma 2 (`lemma:singlelettercost`, equations (12)–(14), `main.tex:739-753`), showing that
  single-letterizing via induced channels destroys the block-coordinate coupling between $U_T$,
  $(M_1, T)$, and $V_T$, and that induced relay channels cannot depend on $T$.
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Binary Counterexample Infrastructure (`n = 2`, `R₁ = R₂ = 1`, `U = V = Fin 2`) -/

private lemma msgCard_two_one : msgCard 2 1 = 4 := by
  change 2 ^ Nat.floor ((2 : ℝ) * 1) = 4
  norm_num

private def mkMsg (k : Fin 4) : Fin (msgCard 2 1) :=
  ⟨k.val, by rw [msgCard_two_one]; exact k.isLt⟩

@[simp] private lemma val_mkMsg (k : Fin 4) : (mkMsg k).val = k.val := rfl

private lemma mkMsg_injective : Function.Injective mkMsg :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (msgCard 2 1) → ℕ) h)

@[simp] private lemma mkMsg_inj {a b : Fin 4} : mkMsg a = mkMsg b ↔ a = b :=
  mkMsg_injective.eq_iff

private def msgEquiv : Fin 4 ≃ Fin (msgCard 2 1) where
  toFun := mkMsg
  invFun m := ⟨m.val, Eq.mp (congrArg (fun k ↦ m.val < k) msgCard_two_one) m.isLt⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma sum_msg {M : Type*} [AddCommMonoid M] (f : Fin (msgCard 2 1) → M) :
    (∑ m : Fin (msgCard 2 1), f m) =
      f (mkMsg 0) + f (mkMsg 1) + f (mkMsg 2) + f (mkMsg 3) := by
  rw [← Fintype.sum_equiv msgEquiv (fun k ↦ f (mkMsg k)) f (fun _ ↦ rfl), Fin.sum_univ_four]

private def fin2Pair (a b : Fin 2) : Fin 2 → Fin 2 := fun t ↦ if t = 0 then a else b

@[simp] private lemma fin2Pair_zero (a b : Fin 2) : fin2Pair a b 0 = a := rfl
@[simp] private lemma fin2Pair_one (a b : Fin 2) : fin2Pair a b 1 = b := rfl

private lemma sum_fin2_fun {M : Type*} [AddCommMonoid M] (F : (Fin 2 → Fin 2) → M) :
    (∑ u : Fin 2 → Fin 2, F u) =
      F (fin2Pair 0 0) + F (fin2Pair 1 0) + F (fin2Pair 0 1) + F (fin2Pair 1 1) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun u ↦ (u 0, u 1), invFun := fun p ↦ fin2Pair p.1 p.2,
      left_inv := fun u ↦ by ext t; fin_cases t <;> rfl, right_inv := fun _ ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e F (fun p ↦ F (fin2Pair p.1 p.2))
    (fun u ↦ congrArg F (e.left_inv u).symm)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ac_rfl

private def encodePair (u : Fin 2 → Fin 2) : Fin (msgCard 2 1) :=
  ⟨(u 0).val + 2 * (u 1).val, by rw [msgCard_two_one]; omega⟩

private def decodePair (m : Fin (msgCard 2 1)) : Fin 2 → Fin 2 :=
  fun t ↦ if t = 0 then ⟨m.val % 2, by omega⟩ else ⟨m.val / 2, by
    have hm : m.val < 4 := msgCard_two_one ▸ m.isLt; omega⟩

@[simp] private lemma decodePair_encodePair (u : Fin 2 →
  Fin 2) : decodePair (encodePair u) = u := by
  ext t; fin_cases t <;> simp [decodePair, encodePair] <;> omega

@[simp] private lemma encodePair_decodePair (m : Fin (msgCard 2 1)) : encodePair (decodePair m) =
  m := by
  ext; simp [encodePair, decodePair]; omega

private def pairMsgEquiv : (Fin 2 → Fin 2) ≃ Fin (msgCard 2 1) where
  toFun := encodePair
  invFun := decodePair
  left_inv := decodePair_encodePair
  right_inv := encodePair_decodePair

@[simp] private lemma encodePair_fin2Pair_01 : encodePair (fin2Pair 0 1) = mkMsg 2 := by ext; rfl
@[simp] private lemma decodePair_mkMsg_0 : decodePair (mkMsg 0) = fin2Pair 0 0 := by
  ext t; fin_cases t <;> rfl
@[simp] private lemma decodePair_mkMsg_1 : decodePair (mkMsg 1) = fin2Pair 1 0 := by
  ext t; fin_cases t <;> rfl
@[simp] private lemma decodePair_mkMsg_2 : decodePair (mkMsg 2) = fin2Pair 0 1 := by
  ext t; fin_cases t <;> rfl
@[simp] private lemma decodePair_mkMsg_3 : decodePair (mkMsg 3) = fin2Pair 1 1 := by
  ext t; fin_cases t <;> rfl

private def hammingCost (u v : Fin 2) : ℝ := if u = v then 0 else 1

private lemma hammingCost_nonneg (u v : Fin 2) : 0 ≤ hammingCost u v := by
  unfold hammingCost; split_ifs <;> norm_num

private lemma ennreal_inv_two_mul_inv_two : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by simp))]; norm_num

private lemma ennreal_inv_four_mul_inv_two : (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by simp))]; norm_num

private lemma ennreal_inv_four_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

private lemma ennreal_inv_eight_mul_two : (8 : ℝ≥0∞)⁻¹ * 2 = (4 : ℝ≥0∞)⁻¹ := by
  rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

private lemma ennreal_four_sum_inv_eight :
    (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ =
    4 * (8 : ℝ≥0∞)⁻¹ by ring, show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

private lemma ennreal_eight_sum_inv_eight :
    (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ +
      (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ = 1 := by
  rw [show (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ +
    (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ =
    8 * (8 : ℝ≥0∞)⁻¹ by ring, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

private lemma pmf_fin2_toReal_sum (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  have h := (tsum_fintype p).symm.trans p.tsum_coe
  rw [Fin.sum_univ_two] at h
  have hReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top p 0) (PMF.apply_ne_top p 1)] at hReal
  simpa using hReal

/-! ## Conditional Channels and Converse Pushforward Formulas -/

private lemma condChannelOfJoint_fst_eq {A B : Type*} [Finite A] [Fintype B]
    (π : PMF (A × B)) (a : A) : π.map Prod.fst a = ∑ b : B, π (a, b) := by
  have : Fintype A := Fintype.ofFinite A
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha'.symm]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private lemma condChannelOfJoint_apply_of_ne_zero {A B : Type*} [Fintype B]
    [Nonempty B] (π : PMF (A × B)) (a : A) (ha : π.map Prod.fst a ≠ 0) (b : B) :
    condChannelOfJoint π a b = π (a, b) * (π.map Prod.fst a)⁻¹ := by
  rw [condChannelOfJoint_def]; dsimp only; split_ifs
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp [PMF.fiberCond_apply]
  · intro x hx
    by_cases hx1 : x.1 = a
    · exact by simp [show b ≠ x.2 from fun h2 ↦ hx (Prod.ext hx1 h2.symm)]
    · simp [PMF.fiberCond_apply, hx1]

private lemma map_converseJointPMF_pure_enc_apply {U V Y : Type*} [Fintype U] [Fintype V]
    [DecidableEq Y] (P_U : PMF U) {n : ℕ} [NeZero n] {R₁ R₂ : ℝ}
    (f : (Fin n → U) → Fin (msgCard n R₁)) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂)
    (φ : U × (Fin (msgCard n R₁) × Fin n) × Fin (msgCard n R₂) × V → Y) (y : Y) :
    ((converseJointPMF P_U (fun s ↦ PMF.pure (f s)) μ τ).map φ) y =
      ∑ uSeq : Fin n → U, (∏ i : Fin n, P_U (uSeq i)) *
        ∑ m₂ : Fin (msgCard n R₂), μ (f uSeq) m₂ *
          ∑ vSeq : Fin n → V, τ m₂ vSeq *
            ∑ t : Fin n, (n : ℝ≥0∞)⁻¹ *
              (if y = φ (uSeq t, (f uSeq, t), m₂, vSeq t) then 1 else 0) := by
  have hJoint : converseJointPMF P_U (fun s ↦ PMF.pure (f s)) μ τ =
      (PMF.pi (fun _ : Fin n ↦ P_U)).bind fun uSeq ↦ (μ (f uSeq)).bind fun m₂ ↦
        (τ m₂).bind fun vSeq ↦ (PMF.uniformFintype (Fin n)).map fun t ↦
          (uSeq t, (f uSeq, t), m₂, vSeq t) := by
    rw [converseJointPMF_def, jointBlockPMF_def]
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_map]; rfl
  rw [hJoint, PMF.map_bind, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun uSeq _ ↦ ?_
  rw [PMF.pi_apply]; congr 1
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_; congr 1
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun vSeq _ ↦ ?_; congr 1
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [PMF.uniformFintype_apply]

private lemma map_converseJointPMF_fin2_pure_apply {Y : Type*} [DecidableEq Y]
    (f : (Fin 2 → Fin 2) → Fin (msgCard 2 1))
    (g : Fin (msgCard 2 1) → Fin (msgCard 2 1))
    (h : Fin (msgCard 2 1) → Fin 2 → Fin 2)
    (φ : Fin 2 × (Fin (msgCard 2 1) × Fin 2) × Fin (msgCard 2 1) × Fin 2 → Y) (y : Y) :
    ((converseJointPMF (PMF.uniformFintype (Fin 2))
        (fun s ↦ PMF.pure (f s)) (fun m₁ ↦ PMF.pure (g m₁))
        (fun m₂ ↦ PMF.pure (h m₂))).map φ) y =
      ∑ uSeq : Fin 2 → Fin 2, ∑ t : Fin 2, (8 : ℝ≥0∞)⁻¹ *
        (if y = φ (uSeq t, (f uSeq, t), g (f uSeq), h (g (f uSeq)) t) then 1 else 0) := by
  rw [map_converseJointPMF_pure_enc_apply]
  refine Finset.sum_congr rfl fun uSeq _ ↦ ?_
  rw [Fin.prod_univ_two, PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin,
    Nat.cast_ofNat, ennreal_inv_two_mul_inv_two, Finset.sum_eq_single (g (f uSeq))]
  · simp only [PMF.pure_apply, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (h (g (f uSeq)))]
    · simp only [↓reduceIte, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, ennreal_inv_four_mul_inv_two]
    · intro vSeq _ hvSeq; simp [hvSeq]
    · intro hvSeq; exact absurd (Finset.mem_univ _) hvSeq
  · intro m₂ _ hm₂; simp [hm₂]
  · intro hm₂; exact absurd (Finset.mem_univ _) hm₂

/-! ## Part 1: Refutation of Lemma 1 (`lemma:decomposition`) -/

private noncomputable abbrev sigmaConst : EncoderStrategy (Fin 2) 2 1 := fun _ ↦ PMF.pure (mkMsg 0)
private noncomputable abbrev muConst : RelayStrategy 2 1 1 := fun _ ↦ PMF.pure (mkMsg 0)
private noncomputable abbrev tauAlt : DecoderStrategy (Fin 2) 2 1 :=
  fun _ ↦ PMF.pure (fun t : Fin 2 ↦ t)

private lemma lemma1_cond {A B : Type*} [Fintype B] [Nonempty B]
    (φ : Fin 2 × (Fin (msgCard 2 1) × Fin 2) × Fin (msgCard 2 1) × Fin 2 → A × B)
    (a : A) (b : B)
    (hFst : ((converseJointPMF (PMF.uniformFintype (Fin 2))
      sigmaConst muConst tauAlt).map (Prod.fst ∘ φ)) a ≠ 0) :
    condChannelOfJoint ((converseJointPMF (PMF.uniformFintype (Fin 2))
      sigmaConst muConst tauAlt).map φ) a b =
      ((converseJointPMF (PMF.uniformFintype (Fin 2))
        sigmaConst muConst tauAlt).map φ) (a, b) *
        (((converseJointPMF (PMF.uniformFintype (Fin 2))
          sigmaConst muConst tauAlt).map (Prod.fst ∘ φ)) a)⁻¹ := by
  rw [← PMF.map_comp]
  exact condChannelOfJoint_apply_of_ne_zero _ a (by rwa [PMF.map_comp]) b

/-- Refutation of the Markov chain $W_1 \multimap W_2 \multimap V$ in Lemma 1
(`lemma:decomposition`, `main.tex:678-684`). -/
theorem not_lemma1_markov_W1_W2_V :
    ¬ ∀ (n : ℕ) [NeZero n] (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
      ∀ (U V : Type) [Fintype U] [Fintype V] (P_U : PMF U), (∀ u, P_U u ≠ 0) →
      ∀ (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂) (τ : DecoderStrategy V n R₂),
        IsPMFMarkovChain ((converseJointPMF P_U σ μ τ).map fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)) := by
  intro hAll
  have hMC := hAll 2 1 1 zero_lt_one zero_lt_one (Fin 2) (Fin 2)
    (PMF.uniformFintype (Fin 2)) (fun u ↦ by simp [PMF.uniformFintype_apply])
    sigmaConst muConst tauAlt
  have hEq := hMC (mkMsg 0, 0) (mkMsg 0) 0
  have h1 : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)) ((mkMsg 0, 0), mkMsg 0, 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Fin.sum_univ_two, Prod.mk.injEq, and_true, ↓reduceIte, mul_one,
      zero_ne_one, and_false, mul_zero, add_zero]
    exact ennreal_four_sum_inv_eight
  have h2 : (((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)).map fun t ↦ t.2.1) (mkMsg 0) = 1 := by
    rw [PMF.map_comp, map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, ↓reduceIte, mul_one, ← add_assoc]
    exact ennreal_eight_sum_inv_eight
  have h3 : (((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)).map fun t ↦ (t.1, t.2.1))
      ((mkMsg 0, 0), mkMsg 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_comp, map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, Prod.mk.injEq, and_true, ↓reduceIte,
      mul_one, zero_ne_one, and_false, mul_zero, add_zero]
    exact ennreal_four_sum_inv_eight
  have h4 : (((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      fun x ↦ (x.2.1, x.2.2.1, x.2.2.2)).map fun t ↦ (t.2.1, t.2.2))
      (mkMsg 0, 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_comp, map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, Prod.mk.injEq, true_and, ↓reduceIte,
      mul_one, zero_ne_one, mul_zero, add_zero]
    exact ennreal_four_sum_inv_eight
  rw [h1, h2, h3, h4, mul_one, ennreal_inv_two_mul_inv_two] at hEq
  have hReal := congrArg ENNReal.toReal hEq
  norm_num at hReal

/-- Refutation of the three-step distribution factorization in Lemma 1 (`main.tex:692`). -/
theorem not_lemma1_factorization :
    ¬ ∀ (n : ℕ) [NeZero n] (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
      ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (P_U : PMF U), (∀ u, P_U u ≠ 0) →
      ∀ (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂) (τ : DecoderStrategy V n R₂),
        converseJointPMF P_U σ μ τ =
          threeStepJointPMF P_U
            (inducedEncoderChannel P_U σ μ τ)
            (inducedRelayChannel P_U σ μ τ)
            (inducedDecoderChannel P_U σ μ τ) := by
  intro hAll
  have hEq := DFunLike.congr_fun
    (hAll 2 1 1 zero_lt_one zero_lt_one (Fin 2) (Fin 2)
      (PMF.uniformFintype (Fin 2)) (fun u ↦ by simp [PMF.uniformFintype_apply])
      sigmaConst muConst tauAlt)
    (0, (mkMsg 0, 0), mkMsg 0, 0)
  have hJoint : converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt
      (0, (mkMsg 0, 0), mkMsg 0, 0) = (4 : ℝ≥0∞)⁻¹ := by
    rw [← PMF.map_id (converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt),
      map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [id_eq, Fin.sum_univ_two, fin2Pair_zero, fin2Pair_one, Prod.mk.injEq, and_true,
      true_and, zero_ne_one, and_false, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [← two_mul, mul_comm, ennreal_inv_eight_mul_two]
  have hU0 : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      (Prod.fst ∘ fun x ↦ (x.1, x.2.1))) 0 = (2 : ℝ≥0∞)⁻¹ := by
    rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, fin2Pair_zero, fin2Pair_one,
      ↓reduceIte, mul_one, zero_ne_one, mul_zero, add_zero, zero_add]
    exact ennreal_four_sum_inv_eight
  have hW10 : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      (Prod.fst ∘ fun x ↦ (x.2.1, x.2.2.1))) (mkMsg 0, 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, Prod.mk.injEq, true_and, ↓reduceIte,
      mul_one, zero_ne_one, mul_zero, add_zero]
    exact ennreal_four_sum_inv_eight
  have hW20 : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
      (Prod.fst ∘ fun x ↦ (x.2.2.1, x.2.2.2))) (mkMsg 0) = 1 := by
    rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Function.comp_apply, Fin.sum_univ_two, ↓reduceIte, mul_one, ← add_assoc]
    exact ennreal_eight_sum_inv_eight
  have hEnc : inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt
      0 (mkMsg 0, 0) = (2 : ℝ≥0∞)⁻¹ := by
    rw [inducedEncoderChannel_def, lemma1_cond _ 0 (mkMsg 0, 0) (by rw [hU0]; simp), hU0]
    have hPair : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
        fun x ↦ (x.1, x.2.1)) (0, (mkMsg 0, 0)) = (4 : ℝ≥0∞)⁻¹ := by
      rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
      simp only [Fin.sum_univ_two, fin2Pair_zero, fin2Pair_one, Prod.mk.injEq, and_true,
        true_and, zero_ne_one, and_false, ↓reduceIte, mul_one, mul_zero, add_zero]
      rw [← two_mul, mul_comm, ennreal_inv_eight_mul_two]
    rw [hPair, inv_inv, ennreal_inv_four_mul_two]
  have hRelay : inducedRelayChannel (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt
      (mkMsg 0, 0) (mkMsg 0) = 1 := by
    rw [inducedRelayChannel_def, lemma1_cond _ (mkMsg 0, 0) (mkMsg 0) (by rw [hW10]; simp), hW10]
    have hPair : ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt).map
        fun x ↦ (x.2.1, x.2.2.1)) ((mkMsg 0, 0), mkMsg 0) = (2 : ℝ≥0∞)⁻¹ := by
      rw [map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
      simp only [Fin.sum_univ_two, Prod.mk.injEq, and_true, ↓reduceIte, mul_one,
        zero_ne_one, and_false, mul_zero, add_zero]
      exact ennreal_four_sum_inv_eight
    rw [hPair]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hDec : inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaConst muConst tauAlt
      (mkMsg 0) 0 = (2 : ℝ≥0∞)⁻¹ := by
    rw [inducedDecoderChannel_def, lemma1_cond _ (mkMsg 0) 0 (by rw [hW20]; simp), hW20,
      inv_one, mul_one, map_converseJointPMF_fin2_pure_apply, sum_fin2_fun]
    simp only [Fin.sum_univ_two, Prod.mk.injEq, true_and, ↓reduceIte, mul_one,
      zero_ne_one, mul_zero, add_zero]
    exact ennreal_four_sum_inv_eight
  rw [threeStepJointPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
    hJoint, hEnc, hRelay, hDec] at hEq
  have hReal := congrArg ENNReal.toReal hEq
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_one] at hReal
  norm_num at hReal

/-! ## Part 2: Refutation of Lemma 2 (`lemma:singlelettercost`, equations (12)–(14)) -/

private noncomputable abbrev sigmaId : EncoderStrategy (Fin 2) 2 1 :=
    fun u ↦ PMF.pure (encodePair u)
private noncomputable abbrev muId : RelayStrategy 2 1 1 := fun m ↦ PMF.pure m
private noncomputable abbrev tauId : DecoderStrategy (Fin 2) 2 1 := fun m ↦ PMF.pure (decodePair m)

private lemma map_converseJointPMF_sigmaId_apply {Y : Type*} [DecidableEq Y]
    (μ : RelayStrategy 2 1 1) (τ : DecoderStrategy (Fin 2) 2 1)
    (φ : Fin 2 × (Fin (msgCard 2 1) × Fin 2) × Fin (msgCard 2 1) × Fin 2 → Y) (y : Y) :
    ((converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaId μ τ).map φ) y =
      ∑ m₁ : Fin (msgCard 2 1), ∑ m₂ : Fin (msgCard 2 1),
        (4 : ℝ≥0∞)⁻¹ * μ m₁ m₂ * ∑ vSeq : Fin 2 → Fin 2, τ m₂ vSeq *
          ∑ t : Fin 2, (2 : ℝ≥0∞)⁻¹ *
            (if y = φ (decodePair m₁ t, (m₁, t), m₂, vSeq t) then 1 else 0) := by
  rw [map_converseJointPMF_pure_enc_apply, Fintype.sum_equiv pairMsgEquiv _ (fun m₁ ↦
    ∑ m₂ : Fin (msgCard 2 1), (4 : ℝ≥0∞)⁻¹ * μ m₁ m₂ * ∑ vSeq : Fin 2 → Fin 2, τ m₂ vSeq *
      ∑ t : Fin 2, (2 : ℝ≥0∞)⁻¹ *
        (if y = φ (decodePair m₁ t, (m₁, t), m₂, vSeq t) then 1 else 0))]
  intro uSeq
  simp only [pairMsgEquiv, Equiv.coe_fn_mk, decodePair_encodePair, Fin.prod_univ_two,
    PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ennreal_inv_two_mul_inv_two,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m₂ _ ↦ by simp_rw [← mul_assoc]

private lemma jointSourceActionPMF_sigmaId_muId (τ : DecoderStrategy (Fin 2) 2 1)
    (u v : Fin 2 → Fin 2) :
    jointSourceActionPMF (PMF.uniformFintype (Fin 2)) sigmaId muId τ (u, v) =
      (4 : ℝ≥0∞)⁻¹ * τ (encodePair u) v := by
  rw [jointSourceActionPMF_apply, Finset.sum_eq_single (encodePair u)]
  · rw [Finset.sum_eq_single (encodePair u)]
    · simp only [PMF.pure_apply, ↓reduceIte, mul_one]
      rw [Fin.prod_univ_two, PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin,
        Nat.cast_ofNat, ennreal_inv_two_mul_inv_two]
    · intro m₂ _ hm₂; simp [hm₂]
    · intro hm₂; exact absurd (Finset.mem_univ _) hm₂
  · intro m₁ _ hm₁; exact Finset.sum_eq_zero fun m₂ _ ↦ by simp [hm₁]
  · intro hm₁; exact absurd (Finset.mem_univ _) hm₁

private lemma longRunCost_sigmaId_muId_tauId :
    longRunCost 2 (PMF.uniformFintype (Fin 2)) hammingCost sigmaId muId tauId = 0 := by
  rw [longRunCost_def]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases huv : v = u
  · subst huv; simp [hammingCost]
  · have hP : jointSourceActionPMF (PMF.uniformFintype (Fin 2)) sigmaId muId tauId (u, v) = 0 := by
      rw [jointSourceActionPMF_sigmaId_muId]; simp [huv]
    simp [hP]

private lemma longRunCost_nonneg {U V : Type*} [Fintype U] [Fintype V] (n : ℕ)
    (P_U : PMF U) (c : U → V → ℝ) (hc : ∀ u v, 0 ≤ c u v) {R₁ R₂ : ℝ}
    (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
    (τ : DecoderStrategy V n R₂) : 0 ≤ longRunCost n P_U c σ μ τ := by
  rw [longRunCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hc (u t) (v t)))

private lemma inducedEncoderChannel_sigmaId (μ : RelayStrategy 2 1 1)
    (τ : DecoderStrategy (Fin 2) 2 1) (u : Fin 2) (m₁ : Fin (msgCard 2 1)) (t : Fin 2) :
    inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId μ τ u (m₁, t) =
      if decodePair m₁ t = u then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [inducedEncoderChannel_def]
  let π := (converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaId μ τ).map fun x ↦ (x.1, x.2.1)
  have hPair : ∀ (u' : Fin 2) (m₁' : Fin (msgCard 2 1)) (t' : Fin 2),
      π (u', (m₁', t')) = if decodePair m₁' t' = u' then (8 : ℝ≥0∞)⁻¹ else 0 := by
    intro u' m₁' t'; dsimp only [π]
    rw [map_converseJointPMF_sigmaId_apply, Finset.sum_eq_single m₁']
    · have hSumS : (∑ s : Fin 2, (2 : ℝ≥0∞)⁻¹ *
          (if (u', (m₁', t')) = (decodePair m₁' s, (m₁', s)) then 1 else 0)) =
          (2 : ℝ≥0∞)⁻¹ * (if decodePair m₁' t' = u' then 1 else 0) := by
        simp only [Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single t']
        · split_ifs with h1 h2 h2
          · rfl
          · exact absurd h1.1.symm h2
          · exact absurd ⟨h2.symm, rfl⟩ h1
          · rfl
        · intro s _ hs; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hs), mul_zero]
        · intro ht'; exact absurd (Finset.mem_univ _) ht'
      simp_rw [hSumS]
      have hTau : ∀ m₂, (∑ vSeq : Fin 2 → Fin 2, τ m₂ vSeq *
          ((2 : ℝ≥0∞)⁻¹ * (if decodePair m₁' t' = u' then 1 else 0))) =
          (2 : ℝ≥0∞)⁻¹ * (if decodePair m₁' t' = u' then 1 else 0) :=
        fun m₂ ↦ by rw [← Finset.sum_mul, (tsum_fintype _).symm.trans (τ m₂).tsum_coe, one_mul]
      simp_rw [hTau, ← Finset.sum_mul, ← Finset.mul_sum,
        (tsum_fintype _).symm.trans (μ m₁').tsum_coe, mul_one]
      split_ifs <;> simp [ennreal_inv_four_mul_inv_two]
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hFst : π.map Prod.fst u = (2 : ℝ≥0∞)⁻¹ := by
    rw [condChannelOfJoint_fst_eq, Fintype.sum_prod_type, sum_msg]
    simp only [Fin.sum_univ_two, hPair, decodePair_mkMsg_0, decodePair_mkMsg_1,
      decodePair_mkMsg_2, decodePair_mkMsg_3, fin2Pair_zero, fin2Pair_one]
    fin_cases u
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, one_ne_zero, zero_add, add_zero]
      exact ennreal_four_sum_inv_eight
    · simp only [Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte, add_zero, zero_add, ← add_assoc]
      exact ennreal_four_sum_inv_eight
  rw [condChannelOfJoint_apply_of_ne_zero π u (by rw [hFst]; simp) (m₁, t), hPair, hFst, inv_inv]
  split_ifs
  · exact ennreal_inv_eight_mul_two
  · simp

private lemma inducedRelayChannel_sigmaId (μ : RelayStrategy 2 1 1)
    (τ : DecoderStrategy (Fin 2) 2 1) (m₁ : Fin (msgCard 2 1)) (t : Fin 2)
    (m₂ : Fin (msgCard 2 1)) :
    inducedRelayChannel (PMF.uniformFintype (Fin 2)) sigmaId μ τ (m₁, t) m₂ = μ m₁ m₂ := by
  rw [inducedRelayChannel_def]
  let π := (converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaId μ τ).map
    fun x ↦ (x.2.1, x.2.2.1)
  have hPair : ∀ (m₁' : Fin (msgCard 2 1)) (t' : Fin 2) (m₂' : Fin (msgCard 2 1)),
      π ((m₁', t'), m₂') = (8 : ℝ≥0∞)⁻¹ * μ m₁' m₂' := by
    intro m₁' t' m₂'; dsimp only [π]
    rw [map_converseJointPMF_sigmaId_apply, Finset.sum_eq_single m₁']
    · rw [Finset.sum_eq_single m₂']
      · have hSumS : (∑ s : Fin 2, (2 : ℝ≥0∞)⁻¹ *
            (if ((m₁', t'), m₂') = ((m₁', s), m₂') then 1 else 0)) = (2 : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_eq_single t']
          · split_ifs with h
            · exact mul_one _
            · exact absurd rfl h
          · intro s _ hs
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).1).2 hs.symm),
              mul_zero]
          · intro ht'; exact absurd (Finset.mem_univ _) ht'
        simp_rw [hSumS]
        rw [← Finset.sum_mul, (tsum_fintype _).symm.trans (τ m₂').tsum_coe, one_mul,
          mul_right_comm, ennreal_inv_four_mul_inv_two]
      · intro k _ hk; simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hFst : π.map Prod.fst (m₁, t) = (8 : ℝ≥0∞)⁻¹ := by
    rw [condChannelOfJoint_fst_eq]
    simp_rw [hPair, ← Finset.mul_sum, (tsum_fintype _).symm.trans (μ m₁).tsum_coe, mul_one]
  rw [condChannelOfJoint_apply_of_ne_zero π (m₁, t) (by rw [hFst]; simp) m₂, hPair, hFst,
    mul_comm ((8 : ℝ≥0∞)⁻¹) (μ m₁ m₂), mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private lemma inducedDecoderChannel_sigmaId_muId (τ : DecoderStrategy (Fin 2) 2 1)
    (m₂ : Fin (msgCard 2 1)) (v : Fin 2) :
    inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId τ m₂ v =
      (2 : ℝ≥0∞)⁻¹ * ∑ t : Fin 2, ∑ vSeq : Fin 2 → Fin 2,
        if vSeq t = v then τ m₂ vSeq else 0 := by
  rw [inducedDecoderChannel_def]
  let π := (converseJointPMF (PMF.uniformFintype (Fin 2)) sigmaId muId τ).map
    fun x ↦ (x.2.2.1, x.2.2.2)
  have hPair : ∀ (m₂' : Fin (msgCard 2 1)) (v' : Fin 2),
      π (m₂', v') = (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ∑ t : Fin 2, ∑ vSeq : Fin 2 → Fin 2,
        if vSeq t = v' then τ m₂' vSeq else 0) := by
    intro m₂' v'; dsimp only [π]
    rw [map_converseJointPMF_sigmaId_apply]
    have hInnerM2 : ∀ m₁ : Fin (msgCard 2 1),
        (∑ m₂'' : Fin (msgCard 2 1), (4 : ℝ≥0∞)⁻¹ * muId m₁ m₂'' *
          ∑ vSeq : Fin 2 → Fin 2, τ m₂'' vSeq * ∑ t : Fin 2, (2 : ℝ≥0∞)⁻¹ *
            (if (m₂', v') = (m₂'', vSeq t) then 1 else 0)) =
        (4 : ℝ≥0∞)⁻¹ * ∑ vSeq : Fin 2 → Fin 2, τ m₁ vSeq * ∑ t : Fin 2, (2 : ℝ≥0∞)⁻¹ *
          (if (m₂', v') = (m₁, vSeq t) then 1 else 0) :=
      fun m₁ ↦ by rw [Finset.sum_eq_single m₁] <;> simp +contextual
    simp_rw [hInnerM2]
    rw [Finset.sum_eq_single m₂']
    · congr 1
      have hFactor : ∀ vSeq : Fin 2 → Fin 2,
          τ m₂' vSeq * (∑ t : Fin 2, (2 : ℝ≥0∞)⁻¹ * (if (m₂', v') = (m₂', vSeq t) then 1 else 0)) =
          (2 : ℝ≥0∞)⁻¹ * ∑ t : Fin 2, if vSeq t = v' then τ m₂' vSeq else 0 := by
        intro vSeq; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hv : vSeq t = v'
        · subst hv; simp [mul_comm]
        · have hNe : (m₂', v') ≠ (m₂', vSeq t) := fun h ↦ hv (Prod.mk.inj h).2.symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hNe),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hv), mul_zero, mul_zero]
      simp_rw [hFactor, ← Finset.mul_sum]; rw [Finset.sum_comm]
    · intro k _ hk; simp [hk.symm]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hFst : π.map Prod.fst m₂ = (4 : ℝ≥0∞)⁻¹ := by
    rw [condChannelOfJoint_fst_eq]; simp_rw [hPair, ← Finset.mul_sum]
    have hSumV : (∑ b : Fin 2, ∑ t : Fin 2, ∑ vSeq : Fin 2 → Fin 2,
        if vSeq t = b then τ m₂ vSeq else 0) = 2 := by
      rw [Finset.sum_comm]
      have hInner : ∀ t : Fin 2,
          (∑ b : Fin 2, ∑ vSeq : Fin 2 → Fin 2, if vSeq t = b then τ m₂ vSeq else 0) = 1 := by
        intro t; rw [Finset.sum_comm]
        have h1 : ∀ vSeq : Fin 2 → Fin 2,
            (∑ b : Fin 2, if vSeq t = b then τ m₂ vSeq else 0) = τ m₂ vSeq := fun vSeq ↦ by
          rw [Finset.sum_eq_single (vSeq t)] <;> simp +contextual [eq_comm]
        simp_rw [h1]; exact (tsum_fintype _).symm.trans (τ m₂).tsum_coe
      simp_rw [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]; norm_num
    rw [hSumV, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  rw [condChannelOfJoint_apply_of_ne_zero π m₂ (by rw [hFst]; simp) v, hPair, hFst,
    mul_comm ((4 : ℝ≥0∞)⁻¹) _, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private lemma threeStepExpectedCost_sigmaId (c : Fin 2 → Fin 2 → ℝ)
    (μ₀ : RelayStrategy 2 1 1) (τ₀ : DecoderStrategy (Fin 2) 2 1)
    (Q_W2 : DiscreteChannel (Fin (msgCard 2 1) × Fin 2) (Fin (msgCard 2 1)))
    (Q_V : DiscreteChannel (Fin (msgCard 2 1)) (Fin 2)) :
    threeStepExpectedCost (PMF.uniformFintype (Fin 2)) c
      (inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId μ₀ τ₀) Q_W2 Q_V =
      ∑ m₁ : Fin (msgCard 2 1), ∑ t : Fin 2, ∑ m₂ : Fin (msgCard 2 1), ∑ v : Fin 2,
        (1 / 8 : ℝ) * (Q_W2 (m₁, t) m₂).toReal * (Q_V m₂ v).toReal * c (decodePair m₁ t) v := by
  rw [threeStepExpectedCost_def, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (decodePair m₁ t)]
  · simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      inducedEncoderChannel_sigmaId, ↓reduceIte]
    have hOneEighth : ((2 : ℝ≥0∞)⁻¹).toReal * ((4 : ℝ≥0∞)⁻¹).toReal = (1 / 8 : ℝ) := by norm_num
    exact Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hOneEighth]
  · intro u _ hu; simp [inducedEncoderChannel_sigmaId, hu.symm]
  · intro hu; exact absurd (Finset.mem_univ _) hu

private lemma threeStepExpectedCost_sigmaId_muId (Q_V : DiscreteChannel (Fin (msgCard 2 1)) (Fin 2))
    :
    threeStepExpectedCost (PMF.uniformFintype (Fin 2)) hammingCost
      (inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId)
      (inducedRelayChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId) Q_V =
      (1 / 4 : ℝ) + (1 / 4 : ℝ) * (Q_V (mkMsg 0) 1).toReal +
        (1 / 4 : ℝ) * (Q_V (mkMsg 3) 0).toReal := by
  rw [threeStepExpectedCost_sigmaId]
  have hStep : ∀ m₁ : Fin (msgCard 2 1),
      (∑ t : Fin 2, ∑ m₂ : Fin (msgCard 2 1), ∑ v : Fin 2,
        (1 / 8 : ℝ) *
          (inducedRelayChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId (m₁, t) m₂).toReal *
          (Q_V m₂ v).toReal * hammingCost (decodePair m₁ t) v) =
      ∑ t : Fin 2, ∑ v : Fin 2,
        (1 / 8 : ℝ) * (Q_V m₁ v).toReal * hammingCost (decodePair m₁ t) v := fun m₁ ↦
    Finset.sum_congr rfl fun t _ ↦ by
      rw [Finset.sum_eq_single m₁] <;> simp +contextual [inducedRelayChannel_sigmaId]
  simp_rw [hStep]
  rw [sum_msg]
  simp only [Fin.sum_univ_two, decodePair_mkMsg_0, decodePair_mkMsg_1, decodePair_mkMsg_2,
    decodePair_mkMsg_3, fin2Pair_zero, fin2Pair_one, hammingCost, ↓reduceIte, zero_ne_one,
    one_ne_zero, mul_zero, mul_one, add_zero, zero_add]
  have hSum1 := pmf_fin2_toReal_sum (Q_V (mkMsg 1))
  have hSum2 := pmf_fin2_toReal_sum (Q_V (mkMsg 2))
  linarith

private lemma inducedDecoderChannel_tauId_apply (m₂ : Fin (msgCard 2 1)) (v : Fin 2) :
    inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId m₂ v =
      (2 : ℝ≥0∞)⁻¹ *
        ((if decodePair m₂ 0 = v then 1 else 0) + (if decodePair m₂ 1 = v then 1 else 0)) := by
  rw [inducedDecoderChannel_sigmaId_muId]
  congr 1; rw [Fin.sum_univ_two]
  congr 1 <;> · rw [Finset.sum_eq_single (decodePair m₂)] <;> simp +contextual

/-- Refutation of equation (12) in Lemma 2 (`lemma:singlelettercost`, `main.tex:743-746`). -/
theorem not_lemma2_cost_factorization :
    ¬ ∀ (n : ℕ) [NeZero n] (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
      ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (P_U : PMF U), (∀ u, P_U u ≠ 0) →
      ∀ (c : U → V → ℝ) (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
        (τ : DecoderStrategy V n R₂),
        longRunCost n P_U c σ μ τ =
          threeStepExpectedCost P_U c
            (inducedEncoderChannel P_U σ μ τ)
            (inducedRelayChannel P_U σ μ τ)
            (inducedDecoderChannel P_U σ μ τ) := by
  intro hAll
  have hEq := hAll 2 1 1 zero_lt_one zero_lt_one (Fin 2) (Fin 2)
    (PMF.uniformFintype (Fin 2)) (fun u ↦ by simp [PMF.uniformFintype_apply])
    hammingCost sigmaId muId tauId
  rw [longRunCost_sigmaId_muId_tauId, threeStepExpectedCost_sigmaId_muId] at hEq
  have h0 : inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId (mkMsg 0) 1 =
    0 := by
    rw [inducedDecoderChannel_tauId_apply]; simp
  have h3 : inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId (mkMsg 3) 0 =
    0 := by
    rw [inducedDecoderChannel_tauId_apply]; simp
  rw [h0, h3] at hEq; norm_num at hEq

private noncomputable def qV0 : DiscreteChannel (Fin (msgCard 2 1)) (Fin 2) :=
  fun m ↦ if m = mkMsg 3 then PMF.pure 1 else PMF.pure 0

private lemma decoderBR_tau_mkMsg_2 (τ : DecoderStrategy (Fin 2) 2 1)
    (hτ : τ ∈ decoderBestResponse 2 (PMF.uniformFintype (Fin 2)) hammingCost sigmaId muId) :
    τ (mkMsg 2) (fin2Pair 0 1) = 1 ∧
      ∀ v : Fin 2 → Fin 2, v ≠ fin2Pair 0 1 → τ (mkMsg 2) v = 0 := by
  rw [mem_decoderBestResponse_iff] at hτ
  have hZero : longRunCost 2 (PMF.uniformFintype (Fin 2)) hammingCost sigmaId muId τ = 0 :=
    le_antisymm (by simpa [longRunCost_sigmaId_muId_tauId] using hτ tauId)
      (longRunCost_nonneg 2 (PMF.uniformFintype (Fin 2)) hammingCost hammingCost_nonneg
        sigmaId muId τ)
  rw [longRunCost_def] at hZero
  have hVNonneg : ∀ u v : Fin 2 → Fin 2,
      0 ≤ (jointSourceActionPMF (PMF.uniformFintype (Fin 2)) sigmaId muId τ (u, v)).toReal *
        ((1 / (2 : ℝ)) * ∑ t : Fin 2, hammingCost (u t) (v t)) := fun u v ↦
    mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hammingCost_nonneg _ _))
  have hU := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ hVNonneg u v).mp hZero (fin2Pair 0 1) (Finset.mem_univ _)
  have hV := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hVNonneg (fin2Pair 0 1) v).mp hU
  have hOtherZero : ∀ v : Fin 2 → Fin 2, v ≠ fin2Pair 0 1 → τ (mkMsg 2) v = 0 := by
    intro v hv
    have hCostPos : 0 < (1 / (2 : ℝ)) * ∑ t : Fin 2, hammingCost (fin2Pair 0 1 t) (v t) := by
      have hNe : ∃ t : Fin 2, fin2Pair 0 1 t ≠ v t := by
        by_contra hAllEq; push Not at hAllEq; exact hv (funext fun t ↦ (hAllEq t).symm)
      rcases hNe with ⟨t₀, ht₀⟩
      have hSumPos : 0 < ∑ t : Fin 2, hammingCost (fin2Pair 0 1 t) (v t) :=
        Finset.sum_pos' (fun t _ ↦ hammingCost_nonneg _ _)
          ⟨t₀, Finset.mem_univ t₀, by simp [hammingCost, ht₀]⟩
      linarith
    have hToRealZero : (jointSourceActionPMF (PMF.uniformFintype (Fin 2)) sigmaId muId τ
        (fin2Pair 0 1, v)).toReal = 0 :=
      (mul_eq_zero.mp (hV v (Finset.mem_univ v))).resolve_right (ne_of_gt hCostPos)
    have hJointZero : jointSourceActionPMF (PMF.uniformFintype (Fin 2)) sigmaId muId τ
        (fin2Pair 0 1, v) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hToRealZero |>.resolve_right (PMF.apply_ne_top _ _)
    rw [jointSourceActionPMF_sigmaId_muId, encodePair_fin2Pair_01] at hJointZero
    exact (mul_eq_zero.mp hJointZero).resolve_left (by simp)
  have hSumOne : (∑ v : Fin 2 → Fin 2, τ (mkMsg 2) v) = 1 :=
    (tsum_fintype _).symm.trans (τ (mkMsg 2)).tsum_coe
  rw [Finset.sum_eq_single (fin2Pair 0 1) (fun v _ hv ↦ hOtherZero v hv)
    (fun hMem ↦ absurd (Finset.mem_univ _) hMem)] at hSumOne
  exact ⟨hSumOne, hOtherZero⟩

/-- Refutation of equation (13) in Lemma 2 (`eq:lemmaBRsets`, `main.tex:748-749`). -/
theorem not_lemma2_decoder_br_set :
    ¬ ∀ (n : ℕ) [NeZero n] (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
      ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (P_U : PMF U), (∀ u, P_U u ≠ 0) →
      ∀ (c₃ : U → V → ℝ) (σ : EncoderStrategy U n R₁) (μ : RelayStrategy n R₁ R₂)
        (τ₀ : DecoderStrategy V n R₂),
        unconstrainedDecoderBR P_U c₃
          (inducedEncoderChannel P_U σ μ τ₀)
          (inducedRelayChannel P_U σ μ τ₀) =
        { Q_V | ∃ τ ∈ decoderBestResponse n P_U c₃ σ μ,
          Q_V = inducedDecoderChannel P_U σ μ τ } := by
  intro hAll
  have hSet := hAll 2 1 1 zero_lt_one zero_lt_one (Fin 2) (Fin 2)
    (PMF.uniformFintype (Fin 2)) (fun u ↦ by simp [PMF.uniformFintype_apply])
    hammingCost sigmaId muId tauId
  have hMem : qV0 ∈ unconstrainedDecoderBR (PMF.uniformFintype (Fin 2)) hammingCost
      (inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId)
      (inducedRelayChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId) := by
    rw [mem_unconstrainedDecoderBR_iff]
    intro Q_V'
    rw [threeStepExpectedCost_sigmaId_muId, threeStepExpectedCost_sigmaId_muId]
    have h0 : qV0 (mkMsg 0) 1 = 0 := by simp [qV0]
    have h3 : qV0 (mkMsg 3) 0 = 0 := by simp [qV0]
    rw [h0, h3]; simp only [ENNReal.toReal_zero]
    linarith [ENNReal.toReal_nonneg (a := Q_V' (mkMsg 0) 1),
      ENNReal.toReal_nonneg (a := Q_V' (mkMsg 3) 0)]
  rw [hSet] at hMem
  rcases hMem with ⟨τ, hτ, hEq⟩
  rcases decoderBR_tau_mkMsg_2 τ hτ with ⟨hTau1, hTauOther⟩
  have hInd : inducedDecoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId τ (mkMsg 2) 1 =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [inducedDecoderChannel_sigmaId_muId]
    have hInner : ∀ t : Fin 2,
        (∑ vSeq : Fin 2 → Fin 2, if vSeq t = 1 then τ (mkMsg 2) vSeq else 0) =
          if fin2Pair 0 1 t = 1 then 1 else 0 := by
      intro t
      rw [Finset.sum_eq_single (fin2Pair 0 1)]
      · simp [hTau1]
      · intro vSeq _ hvSeq; simp [hTauOther vSeq hvSeq]
      · intro hMem2; exact absurd (Finset.mem_univ _) hMem2
    simp_rw [hInner, Fin.sum_univ_two, fin2Pair_zero, fin2Pair_one]; simp
  have hVal := congrArg ENNReal.toReal (DFunLike.congr_fun (congrFun hEq (mkMsg 2)) 1)
  have hQV0 : qV0 (mkMsg 2) 1 = 0 := by simp [qV0]
  rw [hQV0, hInd] at hVal
  norm_num at hVal

private noncomputable def qW2Coord :
    DiscreteChannel (Fin (msgCard 2 1) × Fin 2) (Fin (msgCard 2 1)) :=
  fun (m₁, t) ↦ PMF.pure ⟨(decodePair m₁ t).val, by rw [msgCard_two_one]; omega⟩

private noncomputable def qVCoord : DiscreteChannel (Fin (msgCard 2 1)) (Fin 2) :=
  fun m₂ ↦ PMF.pure ⟨m₂.val % 2, by omega⟩

private lemma threeStepExpectedCost_nonneg {U W₁ W₂ V : Type*}
    [Fintype U] [Fintype W₁] [Fintype W₂] [Fintype V]
    (P_U : PMF U) (c : U → V → ℝ) (hc : ∀ u v, 0 ≤ c u v)
    (Q_W1 : DiscreteChannel U W₁) (Q_W2 : DiscreteChannel W₁ W₂)
    (Q_V : DiscreteChannel W₂ V) : 0 ≤ threeStepExpectedCost P_U c Q_W1 Q_W2 Q_V := by
  rw [threeStepExpectedCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w₁ _ ↦
    Finset.sum_nonneg fun w₂ _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (hc u v)

/-- Refutation of equation (14) in Lemma 2 (`eq:lemmaBRsets1`, `main.tex:750-751`). -/
theorem not_lemma2_relay_br_set :
    ¬ ∀ (n : ℕ) [NeZero n] (R₁ R₂ : ℝ), 0 < R₁ → 0 < R₂ →
      ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (P_U : PMF U), (∀ u, P_U u ≠ 0) →
      ∀ (c₂ c₃ : U → V → ℝ) (σ : EncoderStrategy U n R₁)
        (μ₀ : RelayStrategy n R₁ R₂) (τ₀ : DecoderStrategy V n R₂),
        unconstrainedRelayBR P_U c₂ c₃ (inducedEncoderChannel P_U σ μ₀ τ₀) =
        { p | ∃ q ∈ (relayBestResponse n P_U c₂ c₃ σ :
            Set (RelayStrategy n R₁ R₂ × DecoderStrategy V n R₂)),
          p.1 = inducedRelayChannel P_U σ q.1 q.2 ∧
          p.2 = inducedDecoderChannel P_U σ q.1 q.2 } := by
  intro hAll
  have hSet := hAll 2 1 1 zero_lt_one zero_lt_one (Fin 2) (Fin 2)
    (PMF.uniformFintype (Fin 2)) (fun u ↦ by simp [PMF.uniformFintype_apply])
    hammingCost hammingCost sigmaId muId tauId
  have hCostZero : threeStepExpectedCost (PMF.uniformFintype (Fin 2)) hammingCost
      (inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId)
      qW2Coord qVCoord = 0 := by
    rw [threeStepExpectedCost_sigmaId]
    refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    let m₂Star : Fin (msgCard 2 1) := ⟨(decodePair m₁ t).val, by rw [msgCard_two_one]; omega⟩
    have hMod : (⟨m₂Star.val % 2, by omega⟩ : Fin 2) = decodePair m₁ t := by
      ext; simp [m₂Star]; omega
    rw [Finset.sum_eq_single m₂Star
      (fun m₂ _ hm₂ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [qW2Coord, m₂Star, hm₂])
      (fun hMem ↦ absurd (Finset.mem_univ _) hMem),
      Finset.sum_eq_single (decodePair m₁ t)
        (fun v _ hv ↦ by simp [qVCoord, hMod, hv])
        (fun hMem ↦ absurd (Finset.mem_univ _) hMem)]
    simp [hammingCost]
  have hMem : (qW2Coord, qVCoord) ∈ unconstrainedRelayBR (PMF.uniformFintype (Fin 2))
      hammingCost hammingCost
      (inducedEncoderChannel (PMF.uniformFintype (Fin 2)) sigmaId muId tauId) := by
    rw [mem_unconstrainedRelayBR_iff, mem_unconstrainedDecoderBR_iff]
    exact ⟨fun _ ↦ hCostZero ▸ threeStepExpectedCost_nonneg _ _ hammingCost_nonneg _ _ _,
      fun _ _ ↦ hCostZero ▸ threeStepExpectedCost_nonneg _ _ hammingCost_nonneg _ _ _⟩
  rw [hSet] at hMem
  rcases hMem with ⟨⟨μ, τ⟩, _, hEq1, _⟩
  have h0 := DFunLike.congr_fun (congrFun hEq1 (mkMsg 2, 0)) (mkMsg 0)
  have h1 := DFunLike.congr_fun (congrFun hEq1 (mkMsg 2, 1)) (mkMsg 0)
  rw [inducedRelayChannel_sigmaId] at h0 h1
  have hL0 : qW2Coord (mkMsg 2, 0) (mkMsg 0) = 1 := by
    rw [qW2Coord, PMF.pure_apply]; split_ifs with h
    · rfl
    · exact absurd (Fin.ext (by simp)) h
  have hL1 : qW2Coord (mkMsg 2, 1) (mkMsg 0) = 0 := by
    rw [qW2Coord, PMF.pure_apply]; split_ifs with h
    · exact absurd (congrArg (Fin.val : Fin (msgCard 2 1) → ℕ) h) (by simp)
    · rfl
  rw [hL0] at h0; rw [hL1] at h1
  exact one_ne_zero (h0.trans h1.symm)

end Papers.arxiv_2210_00533

end
