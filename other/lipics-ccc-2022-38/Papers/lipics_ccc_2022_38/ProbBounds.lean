module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_38.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.FourierGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Probabilistic Lemmas for Low-Depth Set-Multilinear Lower Bounds

This module proves the probabilistic bounds on random `{-k, k}`-valued words from Kush and
Saraf (LIPIcs CCC 2022): central binomial anti-concentration and balance bounds for `signSum`,
block independence under disjoint partitions, the clubbing lemma (`exists_clubbed_partition`),
Claim 11 (`claim11_prob_bound`), Claim 15 (`claim15_prob_bound`), and the quantitative regime
threshold bounds used in Theorems 9 and 12.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section ProbabilityHelpers

private theorem unifProb_congr {α : Type*} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : unifProb P = unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  have hf : Finset.univ.filter P = Finset.univ.filter Q := by ext x; simp [h x]
  rw [hf]

private theorem unifProb_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    unifProb P = unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div, Fintype.card_congr e]
  congr 1
  have hcard : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ hx => e.injective hx) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (h x).mp hx
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨e.symm y, (h (e.symm y)).mpr ?_, e.apply_symm_apply y⟩
      simpa using hy
  rw [hcard]

private theorem unifProb_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    unifProb (fun p : α × β => P p.1 ∧ Q p.2) = unifProb P * unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div P, unifProb_eq_card_div Q]
  have hfilt : (Finset.univ.filter fun p : α × β => P p.1 ∧ Q p.2) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext ⟨a, b⟩; simp
  rw [hfilt, Finset.card_product, Fintype.card_prod]
  push_cast; ring

private theorem unifProb_true {α : Type*} [Fintype α] [Nonempty α] :
    unifProb (fun _ : α => True) = 1 := by
  classical
  rw [unifProb_eq_card_div]
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private noncomputable def embSplitEquiv {d m : ℕ} (e : Fin m ↪ Fin d) :
    (Fin d → Bool) ≃ (Fin m → Bool) × ({x : Fin d // x ∉ Set.range e} → Bool) where
  toFun σ := (fun j => σ (e j), fun x => σ x.1)
  invFun p x := by
    classical
    exact if h : x ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨x, h⟩
  left_inv σ := by
    classical
    funext x
    by_cases h : x ∈ Set.range e
    · simp only [h, ↓reduceDIte]; rw [Classical.choose_spec h]
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    classical
    ext x
    · simp only [Set.mem_range, exists_apply_eq_apply, ↓reduceDIte]
      exact congrArg p.1 (e.injective (Classical.choose_spec (exists_apply_eq_apply e x)))
    · simp only [x.2, ↓reduceDIte]

theorem unifProb_comp_emb {d m : ℕ} (e : Fin m ↪ Fin d) (P : (Fin m → Bool) → Prop) :
    unifProb (fun σ : Fin d → Bool => P (fun j => σ (e j))) = unifProb P := by
  have heq : unifProb (fun σ : Fin d → Bool => P (fun j => σ (e j))) =
      unifProb (fun p : (Fin m → Bool) × ({x : Fin d // x ∉ Set.range e} → Bool) =>
        P p.1 ∧ (fun _ => True) p.2) := by
    refine unifProb_equiv (embSplitEquiv e) _ _ fun σ => ?_
    simp [embSplitEquiv]
  rw [heq, unifProb_prod P (fun _ => True), unifProb_true, mul_one]

private def finsetSplitEquiv {d : ℕ} (A : Finset (Fin d)) :
    (Fin d → Bool) ≃ (A → Bool) × ({x : Fin d // x ∉ A} → Bool) where
  toFun σ := (fun x => σ x.1, fun x => σ x.1)
  invFun p x := if h : x ∈ A then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
  left_inv σ := by funext x; by_cases h : x ∈ A <;> simp [h]
  right_inv p := by ext x <;> simp [x.2]

private theorem unifProb_and_of_finset_indep {d : ℕ} (A : Finset (Fin d))
    (P Q : (Fin d → Bool) → Prop)
    (hP : ∀ σ₁ σ₂, (∀ x ∈ A, σ₁ x = σ₂ x) → (P σ₁ ↔ P σ₂))
    (hQ : ∀ σ₁ σ₂, (∀ x, x ∉ A → σ₁ x = σ₂ x) → (Q σ₁ ↔ Q σ₂)) :
    unifProb (fun σ => P σ ∧ Q σ) = unifProb P * unifProb Q := by
  let P' : (A → Bool) → Prop := fun u => P (fun x => if h : x ∈ A then u ⟨x, h⟩ else false)
  let Q' : ({x : Fin d // x ∉ A} → Bool) → Prop :=
    fun v => Q (fun x => if h : x ∈ A then false else v ⟨x, h⟩)
  have hPQ : unifProb (fun σ => P σ ∧ Q σ) =
      unifProb (fun p : (A → Bool) × ({x : Fin d // x ∉ A} → Bool) => P' p.1 ∧ Q' p.2) := by
    refine unifProb_equiv (finsetSplitEquiv A) _ _ fun σ => ?_
    refine and_congr (hP _ _ fun x hx => ?_) (hQ _ _ fun x hx => ?_)
    · simp [finsetSplitEquiv, hx]
    · simp [finsetSplitEquiv, hx]
  have hPeq : unifProb P = unifProb P' := by
    have h1 : unifProb P =
        unifProb (fun p : (A → Bool) × ({x : Fin d // x ∉ A} → Bool) =>
          P' p.1 ∧ (fun _ => True) p.2) := by
      refine unifProb_equiv (finsetSplitEquiv A) _ _ fun σ => ?_
      simp only [and_true]; exact hP _ _ fun x hx => by simp [finsetSplitEquiv, hx]
    rw [h1, unifProb_prod P' (fun _ => True), unifProb_true, mul_one]
  have hQeq : unifProb Q = unifProb Q' := by
    have h2 : unifProb Q =
        unifProb (fun p : (A → Bool) × ({x : Fin d // x ∉ A} → Bool) =>
          (fun _ => True) p.1 ∧ Q' p.2) := by
      refine unifProb_equiv (finsetSplitEquiv A) _ _ fun σ => ?_
      simp only [true_and]; exact hQ _ _ fun x hx => by simp [finsetSplitEquiv, hx]
    rw [h2, unifProb_prod (fun _ => True) Q', unifProb_true, one_mul]
  rw [hPQ, unifProb_prod, hPeq, hQeq]

theorem unifProb_forall_signSum_eq_zero {d : ℕ} {ι : Type*} (J : Finset ι)
    (S : ι → Finset (Fin d)) (hdisj : (J : Set ι).PairwiseDisjoint S) :
    unifProb (fun σ : Fin d → Bool => ∀ j ∈ J, signSum σ (S j) = 0) =
      ∏ j ∈ J, unifProb (fun σ : Fin d → Bool => signSum σ (S j) = 0) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    Finset.prod_empty]; exact unifProb_true
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hsdisj : (s : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have heq : unifProb (fun σ : Fin d → Bool => ∀ j ∈ insert a s, signSum σ (S j) = 0) =
        unifProb (fun σ : Fin d → Bool =>
          signSum σ (S a) = 0 ∧ ∀ j ∈ s, signSum σ (S j) = 0) :=
      unifProb_congr fun σ => by simp
    rw [heq, unifProb_and_of_finset_indep (S a)]
    · rw [ih hsdisj]
    · intro σ₁ σ₂ hσ
      have hsum : signSum σ₁ (S a) = signSum σ₂ (S a) := by
        change (∑ x ∈ S a, signVal (σ₁ x)) = ∑ x ∈ S a, signVal (σ₂ x)
        exact Finset.sum_congr rfl fun x hx => by rw [hσ x hx]
      rw [hsum]
    · intro σ₁ σ₂ hσ
      refine forall₂_congr fun j hj => ?_
      have hja : a ≠ j := Ne.symm fun h : j = a => ha (h ▸ hj)
      have hdj : Disjoint (S a) (S j) :=
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) hja
      have hsum : signSum σ₁ (S j) = signSum σ₂ (S j) := by
        change (∑ x ∈ S j, signVal (σ₁ x)) = ∑ x ∈ S j, signVal (σ₂ x)
        exact Finset.sum_congr rfl fun x hx => by rw [hσ x (Finset.disjoint_right.mp hdj hx)]
      rw [hsum]

private theorem prod_le_pow_of_nonneg {ι : Type*} (J : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hf0 : ∀ i ∈ J, 0 ≤ f i) (hfc : ∀ i ∈ J, f i ≤ c) :
    ∏ i ∈ J, f i ≤ c ^ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hac := hfc a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsc : ∀ i ∈ s, f i ≤ c := fun i hi => hfc i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hac (ih hs0 hsc) (Finset.prod_nonneg hs0) (ha0.trans hac)

private def boolFunEquivFinset (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun τ := Finset.univ.filter fun j => τ j = true
  invFun A j := decide (j ∈ A)
  left_inv τ := by funext j; simp
  right_inv A := by ext j; simp

private theorem signSum_univ_eq_two_mul_card_sub {m : ℕ} (τ : Fin m → Bool) :
    signSum τ Finset.univ =
      2 * ((Finset.univ.filter fun j => τ j = true).card : ℤ) - (m : ℤ) := by
  classical
  let A := Finset.univ.filter fun j : Fin m => τ j = true
  have hsplit : (∑ j : Fin m, signVal (τ j)) =
      (∑ j ∈ A, signVal (τ j)) + (∑ j ∈ Finset.univ.filter (fun j => ¬ τ j = true),
        signVal (τ j)) := by
    simpa [A] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun j => τ j = true) (fun j => signVal (τ j))).symm
  have h1 : (∑ j ∈ A, signVal (τ j)) = (A.card : ℤ) := by
    calc
      ∑ j ∈ A, signVal (τ j) = ∑ _j ∈ A, (1 : ℤ) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      _ = (A.card : ℤ) := by simp
  have h2 : (∑ j ∈ Finset.univ.filter (fun j => ¬ τ j = true), signVal (τ j)) =
      -((m - A.card : ℕ) : ℤ) := by
    have hcard : (Finset.univ.filter (fun j : Fin m => ¬ τ j = true)).card = m - A.card := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun j => τ j = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      change A.card + (Finset.univ.filter (fun j => ¬ τ j = true)).card = m at hadd
      omega
    calc
      ∑ j ∈ Finset.univ.filter (fun j => ¬ τ j = true), signVal (τ j)
          = ∑ _j ∈ Finset.univ.filter (fun j => ¬ τ j = true), (-1 : ℤ) :=
              Finset.sum_congr rfl fun j hj => by
                simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2]
      _ = -((Finset.univ.filter (fun j => ¬ τ j = true)).card : ℤ) := by simp
      _ = -((m - A.card : ℕ) : ℤ) := by rw [hcard]
  have hle : A.card ≤ m := by simpa using Finset.card_le_univ A
  change signSum τ Finset.univ = 2 * (A.card : ℤ) - (m : ℤ)
  rw [show signSum τ Finset.univ = ∑ j : Fin m, signVal (τ j) from rfl, hsplit, h1, h2]
  omega

private theorem signSum_univ_eq_zero_iff_even {m k : ℕ} (hm : m = 2 * k) (τ : Fin m → Bool) :
    signSum τ Finset.univ = 0 ↔ (Finset.univ.filter fun j => τ j = true).card = k := by
  have h := signSum_univ_eq_two_mul_card_sub τ; omega

private theorem signSum_univ_ne_zero_of_odd {m k : ℕ} (hm : m = 2 * k + 1) (τ : Fin m → Bool) :
    signSum τ Finset.univ ≠ 0 := by
  have h := signSum_univ_eq_two_mul_card_sub τ; omega

private theorem signSum_univ_eq_one_iff_odd {m k : ℕ} (hm : m = 2 * k + 1) (τ : Fin m → Bool) :
    signSum τ Finset.univ = 1 ↔ (Finset.univ.filter fun j => τ j = true).card = k + 1 := by
  have h := signSum_univ_eq_two_mul_card_sub τ; omega

private theorem unifProb_signSum_univ_eq_choose (m k : ℕ) :
    unifProb (fun τ : Fin m → Bool => (Finset.univ.filter fun j => τ j = true).card = k) =
      (m.choose k : ℝ) / (2 : ℝ) ^ m := by
  classical
  rw [unifProb_eq_card_div]
  have hcard : (Finset.univ.filter fun τ : Fin m → Bool =>
      (Finset.univ.filter fun j => τ j = true).card = k).card = m.choose k := by
    have hbij : (Finset.univ.filter fun τ : Fin m → Bool =>
        (Finset.univ.filter fun j => τ j = true).card = k).card =
        ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
      refine Finset.card_bij (fun τ _ => boolFunEquivFinset m τ) ?_
        (fun _ _ _ _ h => (boolFunEquivFinset m).injective h) ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        simp [Finset.mem_powersetCard, boolFunEquivFinset, hτ]
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        refine ⟨(boolFunEquivFinset m).symm A, ?_, (boolFunEquivFinset m).apply_symm_apply A⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (congrArg Finset.card ((boolFunEquivFinset m).apply_symm_apply A)).trans hA.2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have htot : Fintype.card (Fin m → Bool) = 2 ^ m := by simp [Fintype.card_bool]
  rw [hcard, htot]; norm_cast

theorem unifProb_signSum_eq_zero_le_inv_sqrt {d : ℕ} {S : Finset (Fin d)} (hS : S.Nonempty) :
    unifProb (fun σ : Fin d → Bool => signSum σ S = 0) ≤ 1 / Real.sqrt (S.card : ℝ) := by
  let e : Fin S.card ↪ Fin d := (S.orderEmbOfFin rfl).toEmbedding
  have hrange : Finset.univ.map e = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ a, (S.orderEmbOfFin rfl) a = x) ↔ x ∈ S
    rw [← Set.mem_range, Finset.range_orderEmbOfFin S rfl, Finset.mem_coe]
  have hcomp : unifProb (fun σ : Fin d → Bool => signSum σ S = 0) =
      unifProb (fun τ : Fin S.card → Bool => signSum τ Finset.univ = 0) := by
    rw [← unifProb_comp_emb e (fun τ => signSum τ Finset.univ = 0)]
    refine unifProb_congr fun σ => ?_
    have hsum : signSum (fun j => σ (e j)) Finset.univ = signSum σ S := by
      change (∑ j : Fin S.card, signVal (σ (e j))) = ∑ x ∈ S, signVal (σ x)
      rw [← Finset.sum_map Finset.univ e (fun x => signVal (σ x)), hrange]
    rw [hsum]
  rw [hcomp]
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : S.card = 2 * k := by omega
    have hk1 : 1 ≤ k := by have := hS.card_pos; omega
    have heq : unifProb (fun τ : Fin S.card → Bool => signSum τ Finset.univ = 0) =
        unifProb (fun τ : Fin S.card → Bool =>
          (Finset.univ.filter fun j => τ j = true).card = k) :=
      unifProb_congr (signSum_univ_eq_zero_iff_even hk2)
    rw [heq, unifProb_signSum_univ_eq_choose, hk2, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by
      rw [pow_mul]; norm_num]
    have hsqrt : Real.sqrt ((2 * k : ℕ) : ℝ) ≤ Real.sqrt (2 * (k : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt; push_cast; linarith
    have hpos : 0 < Real.sqrt ((2 * k : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * k))
    exact (BooleanFunction.centralBinom_div_four_pow_le_inv_sqrt k).trans
      (one_div_le_one_div_of_le hpos hsqrt)
  · have heq : unifProb (fun τ : Fin S.card → Bool => signSum τ Finset.univ = 0) =
        unifProb (fun _ : Fin S.card → Bool => False) :=
      unifProb_congr fun τ => by simpa using signSum_univ_ne_zero_of_odd hk τ
    rw [heq, unifProb_eq_card_div]
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

theorem inv_sqrt_le_unifProb_signSum_eq_zero_even {d : ℕ} (heven : Even d) :
    1 / Real.sqrt (2 * (d : ℝ) + 1) ≤
      unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = 0) := by
  rcases heven with ⟨k, hk⟩
  have hk2 : d = 2 * k := by omega
  have heq : unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = 0) =
      unifProb (fun σ : Fin d → Bool =>
        (Finset.univ.filter fun j => σ j = true).card = k) :=
    unifProb_congr (signSum_univ_eq_zero_iff_even hk2)
  rw [heq, unifProb_signSum_univ_eq_choose, hk2, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by
    rw [pow_mul]; norm_num]
  have h4 : 2 * ((2 * k : ℕ) : ℝ) + 1 = 4 * (k : ℝ) + 1 := by push_cast; ring
  rw [h4]
  exact BooleanFunction.inv_sqrt_le_centralBinom_div_four_pow k

theorem inv_sqrt_le_unifProb_signSum_eq_one_odd {d : ℕ} (hodd : Odd d) :
    1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ≤
      unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = 1) := by
  rcases hodd with ⟨k, hk⟩
  have heq : unifProb (fun σ : Fin d → Bool => signSum σ Finset.univ = 1) =
      unifProb (fun σ : Fin d → Bool =>
        (Finset.univ.filter fun j => σ j = true).card = k + 1) :=
    unifProb_congr (signSum_univ_eq_one_iff_odd hk)
  rw [heq, unifProb_signSum_univ_eq_choose, hk]
  have hchooseR : ((2 * k).choose k : ℝ) ≤ ((2 * k + 1).choose (k + 1) : ℝ) := by
    exact_mod_cast (by rw [Nat.choose_succ_succ]; omega :
      (2 * k).choose k ≤ (2 * k + 1).choose (k + 1))
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by rw [pow_succ', pow_mul]; norm_num
  have hcb := BooleanFunction.inv_sqrt_le_centralBinom_div_four_pow k
  have hsqrt : Real.sqrt (4 * (k : ℝ) + 1) ≤ Real.sqrt (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt; push_cast; linarith
  have hpos : 0 < 2 * Real.sqrt (4 * (k : ℝ) + 1) := by positivity
  calc
    1 / (2 * Real.sqrt (2 * ((2 * k + 1 : ℕ) : ℝ) + 1))
        ≤ 1 / (2 * Real.sqrt (4 * (k : ℝ) + 1)) := one_div_le_one_div_of_le hpos (by linarith)
    _ = (1 / 2 : ℝ) * (1 / Real.sqrt (4 * (k : ℝ) + 1)) := by ring
    _ ≤ (1 / 2 : ℝ) * (((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) := by gcongr
    _ = ((2 * k).choose k : ℝ) / (2 * (4 : ℝ) ^ k) := by ring
    _ ≤ ((2 * k + 1).choose (k + 1) : ℝ) / (2 * (4 : ℝ) ^ k) := by gcongr
    _ = ((2 * k + 1).choose (k + 1) : ℝ) / (2 : ℝ) ^ (2 * k + 1) := by rw [hpow]

end ProbabilityHelpers

section Clubbing

private theorem merge_pair_disjoint {d : ℕ} {P : Finset (Finset (Fin d))}
    (hdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id)
    {A B : Finset (Fin d)} (hA : A ∈ P) (hB : B ∈ P) :
    ((insert (A ∪ B) ((P.erase A).erase B) : Finset (Finset (Fin d))) :
      Set (Finset (Fin d))).PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ h12
  rcases Finset.mem_insert.mp hS₁ with rfl | hS₁' <;>
    rcases Finset.mem_insert.mp hS₂ with rfl | hS₂'
  · exact absurd rfl h12
  · have hS₂P : S₂ ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hS₂')
    have d₁ : Disjoint A S₂ :=
      hdisj hA hS₂P (Finset.mem_erase.mp (Finset.erase_subset _ _ hS₂')).1.symm
    have d₂ : Disjoint B S₂ := hdisj hB hS₂P (Finset.mem_erase.mp hS₂').1.symm
    change Disjoint (A ∪ B) S₂
    exact Finset.disjoint_union_left.mpr ⟨d₁, d₂⟩
  · have hS₁P : S₁ ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hS₁')
    have d₁ : Disjoint S₁ A :=
      hdisj hS₁P hA (Finset.mem_erase.mp (Finset.erase_subset _ _ hS₁')).1
    have d₂ : Disjoint S₁ B := hdisj hS₁P hB (Finset.mem_erase.mp hS₁').1
    change Disjoint S₁ (A ∪ B)
    exact Finset.disjoint_union_right.mpr ⟨d₁, d₂⟩
  · exact hdisj (Finset.erase_subset _ _ (Finset.erase_subset _ _ hS₁'))
      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hS₂')) h12

private theorem merge_pair_biUnion {d : ℕ} {P : Finset (Finset (Fin d))}
    {A B : Finset (Fin d)} (hA : A ∈ P) (hB : B ∈ P) :
    (insert (A ∪ B) ((P.erase A).erase B)).biUnion id = P.biUnion id := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨S, rfl | ⟨_, _, hSP⟩, hx⟩
    · rcases Finset.mem_union.mp hx with hx | hx <;> [exact ⟨A, hA, hx⟩; exact ⟨B, hB, hx⟩]
    · exact ⟨S, hSP, hx⟩
  · rintro ⟨S, hSP, hx⟩
    by_cases hSA : S = A
    · rw [hSA] at hx; exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_left B hx⟩
    · by_cases hSB : S = B
      · rw [hSB] at hx; exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_right A hx⟩
      · exact ⟨S, Or.inr ⟨hSB, hSA, hSP⟩, hx⟩

private theorem merge_pair_not_mem {d : ℕ} {P : Finset (Finset (Fin d))}
    (hne : ∀ S ∈ P, S.Nonempty) (hdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id)
    {A B : Finset (Fin d)} (hA : A ∈ P) :
    A ∪ B ∉ (P.erase A).erase B := by
  intro hm
  have hmP : A ∪ B ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hm)
  have hmA : A ∪ B ≠ A := (Finset.mem_erase.mp (Finset.erase_subset _ _ hm)).1
  obtain ⟨x, hxA⟩ := hne A hA
  exact Finset.disjoint_left.mp (hdisj hA hmP hmA.symm) hxA (Finset.mem_union_left B hxA)

private theorem merge_pair_sum_le {d : ℕ} {P : Finset (Finset (Fin d))}
    (hne : ∀ S ∈ P, S.Nonempty) (hdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id)
    {A B : Finset (Fin d)} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) (σ : Fin d → Bool) :
    ∑ S ∈ insert (A ∪ B) ((P.erase A).erase B), |signSum σ S| ≤ ∑ S ∈ P, |signSum σ S| := by
  have hnotmem := merge_pair_not_mem hne hdisj hA (B := B)
  have hB_erase : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  rw [Finset.sum_insert hnotmem,
    ← Finset.add_sum_erase P (fun S => |signSum σ S|) hA,
    ← Finset.add_sum_erase (P.erase A) (fun S => |signSum σ S|) hB_erase]
  have hABd : Disjoint A B := hdisj hA hB hAB
  have htri : |signSum σ (A ∪ B)| ≤ |signSum σ A| + |signSum σ B| := by
    rw [signSum_union σ hABd]; exact abs_add_le _ _
  omega

private theorem exists_clubbed_partition_nonempty {d : ℕ} {T : ℝ} (hT0 : 0 < T) (hTd : T < (d : ℝ))
    (n : ℕ) :
    ∀ (P : Finset (Finset (Fin d))), P.card = n →
      (∀ S ∈ P, S.Nonempty) →
      (P : Set (Finset (Fin d))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ →
      (∀ S ∈ P, (S.card : ℝ) < T) →
      ∃ Q : Finset (Finset (Fin d)),
        (Q : Set (Finset (Fin d))).PairwiseDisjoint id ∧
        Q.biUnion id = Finset.univ ∧
        (∀ S ∈ Q, T / 2 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ 3 * T / 2) ∧
        (∀ σ : Fin d → Bool, ∑ S ∈ Q, |signSum σ S| ≤ ∑ S ∈ P, |signSum σ S|) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hn hne hdisj hcover hsmall
    by_cases htwo : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ (A.card : ℝ) < T / 2 ∧ (B.card : ℝ) < T / 2
    · rcases htwo with ⟨A, hA, B, hB, hAB, hAT, hBT⟩
      let P' := insert (A ∪ B) ((P.erase A).erase B)
      have hcard_lt : P'.card < n := by
        have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
        have h2 := Finset.card_erase_add_one hA
        have h3 : P'.card = ((P.erase A).erase B).card + 1 :=
          Finset.card_insert_of_notMem (merge_pair_not_mem hne hdisj hA (B := B))
        omega
      have hne' : ∀ S ∈ P', S.Nonempty := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact (hne A hA).mono Finset.subset_union_left
        · exact hne S (Finset.erase_subset _ _ (Finset.erase_subset _ _ hS'))
      have hsmall' : ∀ S ∈ P', (S.card : ℝ) < T := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · rw [Finset.card_union_of_disjoint (show Disjoint A B from hdisj hA hB hAB)]
          push_cast; linarith
        · exact hsmall S (Finset.erase_subset _ _ (Finset.erase_subset _ _ hS'))
      obtain ⟨Q, hQdisj, hQcover, hQsize, hQsum⟩ :=
        ih P'.card hcard_lt P' rfl hne' (merge_pair_disjoint hdisj hA hB)
          ((merge_pair_biUnion hA hB).trans hcover) hsmall'
      exact ⟨Q, hQdisj, hQcover, hQsize,
        fun σ => (hQsum σ).trans (merge_pair_sum_le hne hdisj hA hB hAB σ)⟩
    · push Not at htwo
      by_cases hone : ∃ A ∈ P, (A.card : ℝ) < T / 2
      · rcases hone with ⟨A, hA, hAT⟩
        have hEraseNe : (P.erase A).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hsub : Finset.univ ⊆ A := by
            rw [← hcover]
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨S, hSP, hxS⟩
            by_cases hSA : S = A
            · exact hSA ▸ hxS
            · have hmem : S ∈ P.erase A := Finset.mem_erase.mpr ⟨hSA, hSP⟩
              rw [hEmpty] at hmem; simp at hmem
          have hcardR : (d : ℝ) ≤ (A.card : ℝ) :=
            by exact_mod_cast (by simpa using Finset.card_le_card hsub : d ≤ A.card)
          linarith
        obtain ⟨B, hB_erase⟩ := hEraseNe
        have hAB : A ≠ B := (Finset.mem_erase.mp hB_erase).1.symm
        have hB : B ∈ P := (Finset.mem_erase.mp hB_erase).2
        refine ⟨insert (A ∪ B) ((P.erase A).erase B), merge_pair_disjoint hdisj hA hB,
          (merge_pair_biUnion hA hB).trans hcover, ?_,
          fun σ => merge_pair_sum_le hne hdisj hA hB hAB σ⟩
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · rw [Finset.card_union_of_disjoint (show Disjoint A B from hdisj hA hB hAB)]
          have hBT_lo : T / 2 ≤ (B.card : ℝ) := htwo A hA B hB hAB hAT
          have hBT_hi : (B.card : ℝ) < T := hsmall B hB
          push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) A.card]
        · have hSP : S ∈ P := Finset.erase_subset _ _ (Finset.erase_subset _ _ hS')
          have hSA : S ≠ A := (Finset.mem_erase.mp (Finset.erase_subset _ _ hS')).1
          exact ⟨htwo A hA S hSP hSA.symm hAT, by linarith [hsmall S hSP]⟩
      · push Not at hone
        exact ⟨P, hdisj, hcover, fun S hS => ⟨hone S hS, by linarith [hsmall S hS]⟩,
          fun _ => le_rfl⟩

theorem exists_clubbed_partition {d : ℕ} {T : ℝ} (hT0 : 0 < T) (hTd : T < (d : ℝ))
    (P : Finset (Finset (Fin d)))
    (hdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id)
    (hcover : P.biUnion id = Finset.univ)
    (hsmall : ∀ S ∈ P, (S.card : ℝ) < T) :
    ∃ Q : Finset (Finset (Fin d)),
      (Q : Set (Finset (Fin d))).PairwiseDisjoint id ∧
      Q.biUnion id = Finset.univ ∧
      (∀ S ∈ Q, T / 2 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ 3 * T / 2) ∧
      (∀ σ : Fin d → Bool, ∑ S ∈ Q, |signSum σ S| ≤ ∑ S ∈ P, |signSum σ S|) := by
  let P₀ := P.erase ∅
  have hne₀ : ∀ S ∈ P₀, S.Nonempty := fun S hS =>
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hdisj₀ : (P₀ : Set (Finset (Fin d))).PairwiseDisjoint id :=
    hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset ∅ P))
  have hcover₀ : P₀.biUnion id = Finset.univ := by
    rw [← hcover]; ext x
    simp only [P₀, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro ⟨S, ⟨_, hSP⟩, hx⟩; exact ⟨S, hSP, hx⟩
    · rintro ⟨S, hSP, hx⟩; refine ⟨S, ⟨?_, hSP⟩, hx⟩; rintro rfl; simp at hx
  obtain ⟨Q, hQdisj, hQcover, hQsize, hQsum⟩ :=
    exists_clubbed_partition_nonempty hT0 hTd P₀.card P₀ rfl hne₀ hdisj₀ hcover₀
      fun S hS => hsmall S (Finset.erase_subset ∅ P hS)
  refine ⟨Q, hQdisj, hQcover, hQsize, fun σ => (hQsum σ).trans ?_⟩
  by_cases h0 : (∅ : Finset (Fin d)) ∈ P
  · rw [← Finset.add_sum_erase P (fun S => |signSum σ S|) h0, signSum_empty]; simp [P₀]
  · dsimp [P₀]; rw [Finset.erase_eq_of_notMem h0]

end Clubbing

section Claims11And15

private theorem unifProb_powersetCard_signSum_bound {d : ℕ} {ι : Type*}
    (I : Finset ι) (S : ι → Finset (Fin d)) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i ∈ I, unifProb (fun σ => signSum σ (S i) = 0) ≤ p)
    {E : (Fin d → Bool) → Prop}
    (hE : ∀ σ, E σ → ∃ K ∈ I.powersetCard m, ∀ i ∈ K, signSum σ (S i) = 0) :
    unifProb E ≤ (2 : ℝ) ^ I.card * p ^ m := by
  have hunion : unifProb E ≤
      ∑ K ∈ I.powersetCard m, unifProb (fun σ => ∀ i ∈ K, signSum σ (S i) = 0) :=
    (unifProb_mono hE).trans (unifProb_exists_le _ _)
  have hterm : ∀ K ∈ I.powersetCard m,
      unifProb (fun σ => ∀ i ∈ K, signSum σ (S i) = 0) ≤ p ^ m := by
    intro K hK
    rw [Finset.mem_powersetCard] at hK
    rw [unifProb_forall_signSum_eq_zero K S (hdisj.subset (Finset.coe_subset.mpr hK.1)), ← hK.2]
    exact prod_le_pow_of_nonneg K _ (fun _ _ => unifProb_nonneg _)
      fun i hi => hp i (hK.1 hi)
  have hcard_le : ((I.powersetCard m).card : ℝ) ≤ (2 : ℝ) ^ I.card := by
    rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_le_two_pow I.card m
  have hpow0 : 0 ≤ p ^ m := pow_nonneg hp0 m
  calc
    unifProb E ≤ ∑ K ∈ I.powersetCard m, unifProb (fun σ => ∀ i ∈ K, signSum σ (S i) = 0) :=
      hunion
    _ ≤ ∑ _K ∈ I.powersetCard m, p ^ m := Finset.sum_le_sum hterm
    _ = ((I.powersetCard m).card : ℝ) * p ^ m := by simp
    _ ≤ (2 : ℝ) ^ I.card * p ^ m := by gcongr

private theorem claim11_base_ineq {d : ℕ} (hd : 2 ^ 18 ≤ d) :
    (2 : ℝ) * (Real.sqrt 2 * (d : ℝ) ^ (-1 / 4 : ℝ)) ^ (17 / 20 : ℝ) ≤ (d : ℝ) ^ (-1 / 8 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpow : (2 : ℝ) ^ 18 ≤ (d : ℝ) := by exact_mod_cast hd
  have hrewrite :
      (2 : ℝ) * (Real.sqrt 2 * (d : ℝ) ^ (-1 / 4 : ℝ)) ^ (17 / 20 : ℝ) =
        (2 : ℝ) ^ (57 / 40 : ℝ) * (d : ℝ) ^ (-17 / 80 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hd_pos.le]
    have h1 : (2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (17 / 20 : ℝ)) = (2 : ℝ) ^ (57 / 40 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [← mul_assoc, h1]; norm_num
  rw [hrewrite]
  have hstep : (2 : ℝ) ^ (57 / 40 : ℝ) ≤ (d : ℝ) ^ (7 / 80 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 80),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hd_pos.le,
      show (57 / 40 : ℝ) * 80 = (114 : ℕ) by norm_num,
      show (7 / 80 : ℝ) * 80 = (7 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    calc
      (2 : ℝ) ^ 114 ≤ (2 : ℝ) ^ 126 := by norm_num
      _ = ((2 : ℝ) ^ 18) ^ 7 := by rw [← pow_mul]
      _ ≤ (d : ℝ) ^ 7 := by gcongr
  calc
    (2 : ℝ) ^ (57 / 40 : ℝ) * (d : ℝ) ^ (-17 / 80 : ℝ)
        ≤ (d : ℝ) ^ (7 / 80 : ℝ) * (d : ℝ) ^ (-17 / 80 : ℝ) := by gcongr
    _ = (d : ℝ) ^ (-1 / 8 : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num

theorem claim11_prob_bound {d Δ : ℕ} (hd : 2 ^ 18 ≤ d) (hΔ : 1 ≤ Δ)
    (hL : 2 ≤ (d : ℝ) ^ (1 / ((Δ : ℝ) + 1)))
    {ι : Type*} (I : Finset ι) (S : ι → Finset (Fin d))
    (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hcover : I.biUnion S = Finset.univ)
    (hsmall : ∀ i ∈ I, ((S i).card : ℝ) < (d : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))) :
    unifProb (fun σ : Fin d → Bool =>
      (∑ i ∈ I, (|signSum σ (S i)| : ℝ)) < (d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10) ≤
    (d : ℝ) ^ (-((d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  let L : ℝ := (d : ℝ) ^ (1 / ((Δ : ℝ) + 1))
  let T : ℝ := (d : ℝ) ^ ((Δ : ℝ) / ((Δ : ℝ) + 1))
  have hLT : L * T = (d : ℝ) := by
    dsimp [L, T]; rw [← Real.rpow_add hd_pos]
    have hΔpos : (Δ : ℝ) + 1 ≠ 0 := by positivity
    rw [show 1 / ((Δ : ℝ) + 1) + (Δ : ℝ) / ((Δ : ℝ) + 1) = 1 by field_simp [hΔpos]; ring,
      Real.rpow_one]
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hd_pos _
  let I₀ := I.filter fun i => (S i).Nonempty
  let P := I₀.image S
  have hS_inj : Set.InjOn S (I₀ : Set ι) := by
    intro i hi j hj hij; by_contra hne
    have hdj : Disjoint (S i) (S j) :=
      hdisj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.disjoint_left.mp (hij ▸ hdj) hx hx
  have hPdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
    exact hdisj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      fun h => hAB (congrArg S h)
  have hPcover : P.biUnion id = Finset.univ := by
    rw [← hcover]; ext x
    simp only [P, I₀, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨A, ⟨i, ⟨hiI, _⟩, rfl⟩, hx⟩; exact ⟨i, hiI, hx⟩
    · rintro ⟨i, hiI, hx⟩; exact ⟨S i, ⟨i, ⟨hiI, ⟨x, hx⟩⟩, rfl⟩, hx⟩
  obtain ⟨Q, hQdisj, hQcover, hQsize, hQsum⟩ :=
    exists_clubbed_partition hT_pos (by nlinarith) P hPdisj hPcover fun A hA => by
      rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩; exact hsmall i (Finset.mem_filter.mp hi).1
  have hsum_eq : ∀ σ : Fin d → Bool, ∑ A ∈ P, |signSum σ A| = ∑ i ∈ I, |signSum σ (S i)| := by
    intro σ
    rw [Finset.sum_image (fun i hi j hj hij => hS_inj hi hj hij),
      ← Finset.sum_filter_add_sum_filter_not I (fun i => (S i).Nonempty)
        (fun i => |signSum σ (S i)|)]
    have hzero : ∑ i ∈ I.filter (fun i => ¬ (S i).Nonempty), |signSum σ (S i)| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2]
    rw [hzero, add_zero]
  let ℓ : ℕ := Q.card
  have hℓ_lo : (2 / 3 : ℝ) * L ≤ (ℓ : ℝ) := by
    have hcard_univ : d = (Q.biUnion id).card := by
      rw [hQcover, Finset.card_univ, Fintype.card_fin]
    have hle_R : (d : ℝ) ≤ ∑ A ∈ Q, (A.card : ℝ) := by
      exact_mod_cast hcard_univ.le.trans Finset.card_biUnion_le
    have hd_le : (d : ℝ) ≤ (ℓ : ℝ) * (3 * T / 2) :=
      hle_R.trans ((Finset.sum_le_sum fun A hA => (hQsize A hA).2).trans_eq (by simp [ℓ]))
    nlinarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  let m : ℕ := Nat.ceil ((17 / 20 : ℝ) * (ℓ : ℝ))
  have hm_ge : (17 / 20 : ℝ) * (ℓ : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hEvent_sub : ∀ σ : Fin d → Bool,
      (∑ i ∈ I, (|signSum σ (S i)| : ℝ)) < L / 10 →
      ∃ J ∈ Q.powersetCard m, ∀ A ∈ J, signSum σ A = 0 := by
    intro σ hσ
    have hQσ : (∑ A ∈ Q, (|signSum σ A| : ℝ)) < L / 10 := by
      have h1 : ((∑ A ∈ Q, |signSum σ A| : ℤ) : ℝ) ≤
          ((∑ i ∈ I, |signSum σ (S i)| : ℤ) : ℝ) :=
        Int.cast_le.mpr ((hQsum σ).trans_eq (hsum_eq σ))
      push_cast at h1; linarith
    let Qnz := Q.filter fun A => signSum σ A ≠ 0
    let Qz := Q.filter fun A => signSum σ A = 0
    have hnz_le : (Qnz.card : ℝ) < L / 10 := by
      have h1 : (Qnz.card : ℝ) ≤ ∑ A ∈ Qnz, (|signSum σ A| : ℝ) := by
        calc
          (Qnz.card : ℝ) = ∑ _A ∈ Qnz, (1 : ℝ) := by simp
          _ ≤ ∑ A ∈ Qnz, (|signSum σ A| : ℝ) := Finset.sum_le_sum fun A hA =>
              by exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp hA).2
      have h2 : ∑ A ∈ Qnz, (|signSum σ A| : ℝ) ≤ ∑ A ∈ Q, (|signSum σ A| : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      linarith
    have hpart : (Qz.card : ℝ) + (Qnz.card : ℝ) = (ℓ : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := Q) (fun A => signSum σ A = 0)
    have hm_le_Qz : m ≤ Qz.card := Nat.ceil_le.mpr (by linarith)
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hm_le_Qz
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨hJsub.trans (Finset.filter_subset _ _), hJcard⟩, ?_⟩
    exact fun A hA => (Finset.mem_filter.mp (hJsub hA)).2
  let p : ℝ := Real.sqrt 2 * (d : ℝ) ^ (-1 / 4 : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_le_one : p ≤ 1 := by
    have h1 : (2 : ℝ) ^ 18 ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (d : ℝ) ^ (-1 / 4 : ℝ) ≤ ((2 : ℝ) ^ 18) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have h3 : ((2 : ℝ) ^ 18) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (-9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h4 : Real.sqrt 2 * (2 : ℝ) ^ (-9 / 2 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h5 : (2 : ℝ) ^ (-4 : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc
      p ≤ Real.sqrt 2 * ((2 : ℝ) ^ 18) ^ (-1 / 4 : ℝ) := by dsimp [p]; gcongr
      _ = (2 : ℝ) ^ (-4 : ℝ) := by rw [h3, h4]
      _ ≤ 1 := by simpa using h5
  have hblock_prob : ∀ A ∈ Q, unifProb (fun σ : Fin d → Bool => signSum σ A = 0) ≤ p := by
    intro A hA
    have hA_lo : T / 2 ≤ (A.card : ℝ) := (hQsize A hA).1
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; subst hemp
      simp only [Finset.card_empty, Nat.cast_zero] at hA_lo; linarith
    have h1 := unifProb_signSum_eq_zero_le_inv_sqrt hA_ne
    have h2 : 1 / Real.sqrt (A.card : ℝ) ≤ 1 / Real.sqrt (T / 2) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hA_lo)
    have h3 : 1 / Real.sqrt (T / 2) =
        Real.sqrt 2 * (d : ℝ) ^ (-((Δ : ℝ) / (2 * ((Δ : ℝ) + 1)))) := by
      rw [Real.sqrt_div (by positivity), one_div_div]
      have hsqrtT : Real.sqrt T = (d : ℝ) ^ ((Δ : ℝ) / (2 * ((Δ : ℝ) + 1))) := by
        dsimp [T]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; field_simp
      rw [hsqrtT, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
    have hexp : -((Δ : ℝ) / (2 * ((Δ : ℝ) + 1))) ≤ -1 / 4 := by
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      have hle : 1 / 4 ≤ (Δ : ℝ) / (2 * ((Δ : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have h4 : (d : ℝ) ^ (-((Δ : ℝ) / (2 * ((Δ : ℝ) + 1)))) ≤ (d : ℝ) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 hexp
    exact h1.trans (h2.trans (h3 ▸ by dsimp [p]; gcongr))
  have hmain : unifProb (fun σ : Fin d → Bool =>
      (∑ i ∈ I, (|signSum σ (S i)| : ℝ)) < L / 10) ≤ (2 : ℝ) ^ ℓ * p ^ m := by
    simpa [ℓ] using unifProb_powersetCard_signSum_bound Q id hQdisj m hp_pos.le
      hblock_prob hEvent_sub
  have hpow_m : p ^ m ≤ p ^ ((17 / 20 : ℝ) * (ℓ : ℝ)) := by
    rw [← Real.rpow_natCast p m]
    exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one hm_ge
  have hbase : (2 : ℝ) * p ^ (17 / 20 : ℝ) ≤ (d : ℝ) ^ (-1 / 8 : ℝ) := claim11_base_ineq hd
  calc
    unifProb (fun σ : Fin d → Bool =>
        (∑ i ∈ I, (|signSum σ (S i)| : ℝ)) < (d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 10)
        ≤ (2 : ℝ) ^ ℓ * p ^ m := hmain
    _ ≤ (2 : ℝ) ^ ℓ * p ^ ((17 / 20 : ℝ) * (ℓ : ℝ)) := by gcongr
    _ = ((2 : ℝ) * p ^ (17 / 20 : ℝ)) ^ (ℓ : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) ℓ]
        conv_rhs => rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp_pos.le]
    _ ≤ ((d : ℝ) ^ (-1 / 8 : ℝ)) ^ (ℓ : ℝ) := Real.rpow_le_rpow (by positivity) hbase hℓ_pos.le
    _ = (d : ℝ) ^ (-(ℓ : ℝ) / 8) := by rw [← Real.rpow_mul hd_pos.le]; congr 1; ring
    _ ≤ (d : ℝ) ^ (-((d : ℝ) ^ (1 / ((Δ : ℝ) + 1)) / 12)) := by
        apply Real.rpow_le_rpow_of_exponent_le hd_ge1; dsimp [L] at hℓ_lo; linarith

private theorem logb_two_three_lt : Real.logb 2 3 < 8 / 5 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),
    ← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 5),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (8 / 5 : ℝ) * 5 = (8 : ℕ) by norm_num, show (5 : ℝ) = (5 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  norm_num

private theorem logb_three_eq_div (x : ℝ) : Real.logb 3 x = Real.logb 2 x / Real.logb 2 3 := by
  simp only [Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]

theorem claim15_prob_bound {d ℓ : ℕ} (hd : 2 ^ 50 ≤ d) (hℓ : 1 ≤ ℓ)
    (S : Fin ℓ → Finset (Fin d))
    (hdisj : Set.PairwiseDisjoint Set.univ S)
    (hlo : ∀ j : Fin ℓ, (1 / 3 : ℝ) ^ (j.1 + 1) * (d : ℝ) ≤ ((S j).card : ℝ))
    (hlast : (S ⟨ℓ - 1, by omega⟩).card = 1) :
    unifProb (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, (|signSum σ (S j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10) ≤
    (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog2_ge : (50 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos,
      show (50 : ℝ) = (50 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hd
  have hd_le_three_pow : (d : ℝ) ≤ (3 : ℝ) ^ ℓ := by
    have h1 := hlo ⟨ℓ - 1, by omega⟩
    rw [hlast, show (ℓ - 1) + 1 = ℓ by omega] at h1
    have h1' : (1 / 3 : ℝ) ^ ℓ * (d : ℝ) ≤ 1 := by simpa using h1
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ ℓ := by positivity
    calc
      (d : ℝ) = ((1 / 3 : ℝ) ^ ℓ * (d : ℝ)) * (3 : ℝ) ^ ℓ := by
        rw [one_div, inv_pow]; field_simp [hpow_pos.ne']
      _ ≤ 1 * (3 : ℝ) ^ ℓ := by gcongr
      _ = (3 : ℝ) ^ ℓ := one_mul _
  have hlog3_le_ℓ : Real.logb 3 (d : ℝ) ≤ (ℓ : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos, Real.rpow_natCast]; exact hd_le_three_pow
  have hlog3_pos : 0 < Real.logb 3 (d : ℝ) := by
    rw [Real.logb_pos_iff (by norm_num) hd_pos]
    have h : (2 : ℝ) ^ 50 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [show (1 : ℝ) < (2 : ℝ) ^ 50 by norm_num]
  let J : ℕ := Nat.floor (Real.logb 3 (d : ℝ) / 2)
  have hJ_le_half : (J : ℝ) ≤ Real.logb 3 (d : ℝ) / 2 := Nat.floor_le (by positivity)
  have hJ_gt : Real.logb 3 (d : ℝ) / 2 - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
  have hJ_le_ℓ : J ≤ ℓ := by exact_mod_cast (by linarith : (J : ℝ) ≤ (ℓ : ℝ))
  let I₀ : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => j.1 < J
  have hI₀_card : I₀.card = J := by
    have hbij : I₀.card = (Finset.univ : Finset (Fin J)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)) ?_
      intro k _; refine ⟨⟨k.1, lt_of_lt_of_le k.2 hJ_le_ℓ⟩, ?_, Fin.ext rfl⟩; simp [I₀, k.2]
    simpa using hbij
  have hlog23_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog3_gt : (5 / 8 : ℝ) * Real.logb 2 (d : ℝ) < Real.logb 3 (d : ℝ) := by
    rw [logb_three_eq_div, lt_div_iff₀ hlog23_pos]; nlinarith [logb_two_three_lt]
  have hJ_ge : (5 / 16 : ℝ) * Real.logb 2 (d : ℝ) - 1 < (J : ℝ) := by linarith
  let m : ℕ := Nat.ceil (Real.logb 2 (d : ℝ) / 6)
  have hm_ge : Real.logb 2 (d : ℝ) / 6 ≤ (m : ℝ) := Nat.le_ceil _
  have hEvent_sub : ∀ σ : Fin d → Bool,
      (∑ j : Fin ℓ, (|signSum σ (S j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10 →
      ∃ K ∈ I₀.powersetCard m, ∀ j ∈ K, signSum σ (S j) = 0 := by
    intro σ hσ
    let Inz := I₀.filter fun j => signSum σ (S j) ≠ 0
    let Iz := I₀.filter fun j => signSum σ (S j) = 0
    have hnz_le : (Inz.card : ℝ) < Real.logb 2 (d : ℝ) / 10 := by
      have h1 : (Inz.card : ℝ) ≤ ∑ j ∈ Inz, (|signSum σ (S j)| : ℝ) := by
        calc
          (Inz.card : ℝ) = ∑ _j ∈ Inz, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Inz, (|signSum σ (S j)| : ℝ) := Finset.sum_le_sum fun j hj =>
              by exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp hj).2
      have h2 : ∑ j ∈ Inz, (|signSum σ (S j)| : ℝ) ≤ ∑ j : Fin ℓ, (|signSum σ (S j)| : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      linarith
    have hpart : (Iz.card : ℝ) + (Inz.card : ℝ) = (J : ℝ) := by
      exact_mod_cast (show Iz.card + Inz.card = J by
        simpa [Iz, Inz, hI₀_card] using Finset.card_filter_add_card_filter_not
          (s := I₀) (fun j => signSum σ (S j) = 0))
    have hm_le_Iz : m ≤ Iz.card := Nat.ceil_le.mpr (by linarith)
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hm_le_Iz
    refine ⟨K, Finset.mem_powersetCard.mpr ⟨hKsub.trans (Finset.filter_subset _ _), hKcard⟩, ?_⟩
    exact fun j hj => (Finset.mem_filter.mp (hKsub hj)).2
  have hblock_prob : ∀ j ∈ I₀,
      unifProb (fun σ : Fin d → Bool => signSum σ (S j) = 0) ≤ (d : ℝ) ^ (-1 / 4 : ℝ) := by
    intro j hj
    have hj_lt : j.1 < J := (Finset.mem_filter.mp hj).2
    have hj1 : ((j.1 : ℝ) + 1) ≤ Real.logb 3 (d : ℝ) / 2 := by
      have h2 : ((j.1 : ℝ) + 1) ≤ (J : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ J)
      linarith
    have hpow3 : (d : ℝ) ^ (-1 / 2 : ℝ) ≤ (1 / 3 : ℝ) ^ (j.1 + 1) := by
      have h31 : (1 / 3 : ℝ) ^ (j.1 + 1) = (3 : ℝ) ^ (-((j.1 : ℝ) + 1)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        push_cast; rfl
      have h32 : (3 : ℝ) ^ (-(Real.logb 3 (d : ℝ) / 2)) = (d : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [show -(Real.logb 3 (d : ℝ) / 2) = Real.logb 3 (d : ℝ) * (-1 / 2 : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
      rw [h31, ← h32]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hcard_lo : (d : ℝ) ^ (1 / 2 : ℝ) ≤ ((S j).card : ℝ) := by
      calc
        (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (-1 / 2 : ℝ) * (d : ℝ) := by
          conv_rhs => rhs; rw [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add hd_pos]; norm_num
        _ ≤ (1 / 3 : ℝ) ^ (j.1 + 1) * (d : ℝ) := by gcongr
        _ ≤ ((S j).card : ℝ) := hlo j
    have hSj_ne : (S j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard_lo
      linarith [Real.rpow_pos_of_pos hd_pos (1 / 2 : ℝ)]
    have h1 := unifProb_signSum_eq_zero_le_inv_sqrt hSj_ne
    have h2 : 1 / Real.sqrt ((S j).card : ℝ) ≤ 1 / Real.sqrt ((d : ℝ) ^ (1 / 2 : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hd_pos _))
        (Real.sqrt_le_sqrt hcard_lo)
    have h3 : 1 / Real.sqrt ((d : ℝ) ^ (1 / 2 : ℝ)) = (d : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le, one_div, ← Real.rpow_neg hd_pos.le]
      norm_num
    exact h1.trans (h2.trans_eq h3)
  have hd_neg_pos : 0 < (d : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hmain : unifProb (fun σ : Fin d → Bool =>
      (∑ j : Fin ℓ, (|signSum σ (S j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10) ≤
      (2 : ℝ) ^ J * ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ m := by
    simpa [hI₀_card] using unifProb_powersetCard_signSum_bound I₀ S
      (hdisj.subset (Set.subset_univ _)) m hd_neg_pos.le hblock_prob hEvent_sub
  have hJ_le_log2 : (J : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    have hlog23_ge1 : 1 ≤ Real.logb 2 3 := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
    have hlog3_le_log2 : Real.logb 3 (d : ℝ) ≤ Real.logb 2 (d : ℝ) := by
      rw [logb_three_eq_div]
      exact div_le_self (Real.logb_nonneg (by norm_num) hd_ge1) hlog23_ge1
    linarith
  have h2powJ : (2 : ℝ) ^ J ≤ (d : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ_le_log2).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) hd_pos)
  have hd_neg_le1 : (d : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero (d : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hpow_m : ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ m ≤ (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 24)) := by
    rw [← Real.rpow_natCast]
    calc
      ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ (m : ℝ)
          ≤ ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ (Real.logb 2 (d : ℝ) / 6) :=
            Real.rpow_le_rpow_of_exponent_ge hd_neg_pos hd_neg_le1 hm_ge
      _ = (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 24)) := by
            rw [← Real.rpow_mul hd_pos.le]; congr 1; ring
  have hprod_eq : (d : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 24)) =
      (d : ℝ) ^ (1 - Real.logb 2 (d : ℝ) / 24) := by
    conv_lhs => lhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos, sub_eq_add_neg]
  calc
    unifProb (fun σ : Fin d → Bool =>
        (∑ j : Fin ℓ, (|signSum σ (S j)| : ℝ)) < Real.logb 2 (d : ℝ) / 10)
        ≤ (2 : ℝ) ^ J * ((d : ℝ) ^ (-1 / 4 : ℝ)) ^ m := hmain
    _ ≤ (2 : ℝ) ^ J * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 24)) := by gcongr
    _ ≤ (d : ℝ) * (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 24)) := by gcongr
    _ = (d : ℝ) ^ (1 - Real.logb 2 (d : ℝ) / 24) := hprod_eq
    _ ≤ (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 60)) :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)

end Claims11And15

section ThresholdBounds

/-- If `30 ≤ log₂ (log₂ d)` and `1 ≤ Δ ≤ log₂ d / log₂ (log₂ d)`, then:
1. `512 ≤ d ^ (1 / Δ)` (preserving Lemma 10's invariant),
2. `d ^ (-(d ^ (1 / Δ) / (24 * Δ))) < 1 / (2 * Real.sqrt (2 * d + 1))`, and
3. `d ^ (1 / Δ) / (24 * Δ) < d ^ (1 / Δ) / 20 - 1 / 2`. -/
theorem depth_regime_bounds {d Δ : ℕ} (hd : 4 ≤ d)
    (hlog : 30 ≤ Real.logb 2 (Real.logb 2 (d : ℝ)))
    (hΔ1 : 1 ≤ Δ) (hΔ2 : (Δ : ℝ) ≤ Real.logb 2 (d : ℝ) / Real.logb 2 (Real.logb 2 (d : ℝ))) :
    (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) ∧
      (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) <
        1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ∧
      (d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) < (d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let x : ℝ := Real.logb 2 (d : ℝ)
  let y : ℝ := Real.logb 2 x
  have hx_ge2 : (2 : ℝ) ≤ x := by
    dsimp [x]; rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos]
    have h4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hy_le_div : y ≤ x / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔ_pos]; have h1 := (le_div_iff₀ hy_pos).mp hΔ2; linarith
  have hd_eq : (d : ℝ) = (2 : ℝ) ^ x := (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
  have hL_eq : (d : ℝ) ^ (1 / (Δ : ℝ)) = (2 : ℝ) ^ (x / (Δ : ℝ)) := by
    conv_lhs => rw [hd_eq]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hL_ge512 : (512 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) := by
    rw [hL_eq, show (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hx_le_L : x ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) := by
    rw [hL_eq]
    have hx_eq : x = (2 : ℝ) ^ y := (Real.rpow_logb (by norm_num) (by norm_num) hx_pos).symm
    conv_lhs => rw [hx_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hy_le_div
  have hratio_ge30 : (30 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) := by
    have h2 : x / (Δ : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) :=
      div_le_div_of_nonneg_right hx_le_L hΔ_pos.le
    linarith
  have hexp_ge : (5 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) := by
    rw [show (d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) =
      ((d : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ)) / 24 by ring]
    linarith
  have hx_ge_pow30 : (2 : ℝ) ^ (30 : ℝ) ≤ x := by
    dsimp [x, y] at hlog ⊢; exact (Real.le_logb_iff_rpow_le (by norm_num) hx_pos).mp hlog
  have hd_ge1024 : (1024 : ℝ) ≤ (d : ℝ) := by
    have h10 : (10 : ℝ) ≤ x := by
      have h230 : (10 : ℝ) ≤ (2 : ℝ) ^ (30 : ℝ) := by
        rw [show (30 : ℝ) = (30 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    rw [hd_eq, show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h10
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
  have hbound2 : (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) <
      1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) := by
    have hstep1 : (d : ℝ) ^ (-((d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)))) ≤
        (d : ℝ) ^ (-5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
    have hstep2 : 2 * Real.sqrt (2 * (d : ℝ) + 1) < (d : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hpow_lhs : (2 * Real.sqrt (2 * (d : ℝ) + 1)) ^ (4 : ℝ) =
          16 * (2 * (d : ℝ) + 1) ^ 2 := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
        have hsq : Real.sqrt (2 * (d : ℝ) + 1) ^ 4 = (2 * (d : ℝ) + 1) ^ 2 := by
          rw [show Real.sqrt (2 * (d : ℝ) + 1) ^ 4 = (Real.sqrt (2 * (d : ℝ) + 1) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (by positivity)]
        rw [hsq]; norm_num
      have hpow_rhs : ((d : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℝ) = (d : ℝ) ^ 5 := by
        rw [← Real.rpow_mul hd_pos.le, show (5 / 4 : ℝ) * 4 = (5 : ℕ) by norm_num,
          Real.rpow_natCast]
      rw [hpow_lhs, hpow_rhs]
      have hsq_le : 16 * (2 * (d : ℝ) + 1) ^ 2 ≤ 144 * (d : ℝ) ^ 2 := by
        nlinarith [show 2 * (d : ℝ) + 1 ≤ 3 * (d : ℝ) by linarith]
      have hd5 : 144 * (d : ℝ) ^ 2 < (d : ℝ) ^ 5 := by
        have hcube : (1024 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := by gcongr
        nlinarith [sq_nonneg (d : ℝ)]
      linarith
    have hstep3 : (d : ℝ) ^ (-5 / 4 : ℝ) < 1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) := by
      rw [show (-5 / 4 : ℝ) = -(5 / 4) by ring, Real.rpow_neg hd_pos.le, ← one_div]
      exact one_div_lt_one_div_of_lt (by positivity) hstep2
    exact hstep1.trans_lt hstep3
  have hbound3 : (d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) <
      (d : ℝ) ^ (1 / (Δ : ℝ)) / 20 - 1 / 2 := by
    have h1 : (d : ℝ) ^ (1 / (Δ : ℝ)) / (24 * (Δ : ℝ)) ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) / 24 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  exact ⟨hL_ge512, hbound2, hbound3⟩

/-- For `d ≥ 2 ^ 120`:
1. `d ^ (-(log₂ d / 120)) < 1 / (2 * Real.sqrt (2 * d + 1))`, and
2. `log₂ d / 120 < log₂ d / 20 - 1 / 2`. -/
theorem unbounded_regime_bounds {d : ℕ} (hd : 2 ^ 120 ≤ d) :
    (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 120)) < 1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) ∧
      Real.logb 2 (d : ℝ) / 120 < Real.logb 2 (d : ℝ) / 20 - 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge9 : (9 : ℝ) ≤ (d : ℝ) := by
    have h1 : (2 : ℝ) ^ 120 ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (9 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by linarith
  have hlog_ge : (120 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd_pos,
      show (120 : ℝ) = (120 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hd
  have hstep1 : (d : ℝ) ^ (-(Real.logb 2 (d : ℝ) / 120)) ≤ (d : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
  have hstep2 : 2 * Real.sqrt (2 * (d : ℝ) + 1) < (d : ℝ) := by
    rw [← Real.rpow_lt_rpow_iff (by positivity) hd_pos.le (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith
  have hstep3 : (d : ℝ) ^ (-1 : ℝ) < 1 / (2 * Real.sqrt (2 * (d : ℝ) + 1)) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hstep2
  exact ⟨hstep1.trans_lt hstep3, by linarith⟩

end ThresholdBounds

end Papers.lipics_ccc_2022_38
