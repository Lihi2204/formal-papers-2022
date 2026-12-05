module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronen Shaltiel and Emanuele Viola, "On
   Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization",
   lipics-itcs-2022-116, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.116. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_116.Definitions
public import Papers.lipics_itcs_2022_116.CoinProblem
public import CslibFrontier.Computability.DecisionTree.Composition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Extreme High-End Lower Bounds for Black-Box Hardness Amplification (Theorem 15)

This module proves **Theorem 15** of Shaltiel and Viola (ITCS 2022):

* **Theorem 15** (`theorem15_hardness_amplification_query_lower_bound`): Let `(Con, Red)` be a
  black-box `1`-hard-function `⇒` `(1/2 + ε)`-hard-function proof with parameters `ℓ, ℓ', a, q`.
  If `0 < ε ≤ 1/10`, `ℓ' ≥ log₂(1/ε) + 2`, and `a ≤ 2^ℓ / 10`, then `Red` must make at least
  `q ≥ max(1 / (24 * ε), (1 / 4) * (ℓ - log₂(2 * a)))` queries.
-/

public section

namespace Papers.lipics_itcs_2022_116

open Cslib Finset Real

/-! ### Biased-Coin Agreement Probability Lower Bound -/

/-- Exact variance of the Hamming weight under `Ber(q)^ι`: `E[(|m| - q L)^2] = L * q * (1 - q)`. -/
private theorem bernoulli_hammingWeight_variance {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) :
    ∑ m : ι → Bool, bernoulliWeight q m *
      (((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) -
        q * (Fintype.card ι : ℝ)) ^ 2 =
      (Fintype.card ι : ℝ) * q * (1 - q) := by
  let Z : ι → (ι → Bool) → ℝ := fun i m => (if m i then (1 : ℝ) else 0) - q
  have hdiff : ∀ m : ι → Bool,
      ((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) - q * (Fintype.card ι : ℝ) =
        ∑ i : ι, Z i m := by
    intro m
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    · ring
  have hsq : ∀ m : ι → Bool,
      (((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) -
        q * (Fintype.card ι : ℝ)) ^ 2 =
        ∑ i : ι, ∑ j : ι, Z i m * Z j m := by
    intro m
    rw [hdiff m, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : ι,
      ∑ m : ι → Bool, ∑ j : ι, bernoulliWeight q m * (Z i m * Z j m) = q * (1 - q) := by
    intro i
    rw [Finset.sum_comm]
    have hpair : ∀ j : ι,
        ∑ m : ι → Bool, bernoulliWeight q m * (Z i m * Z j m) =
          if j = i then q * (1 - q) else 0 := by
      intro j
      by_cases hji : j = i
      · rcases hji with rfl
        simp only [↓reduceIte]
        have hfactor : ∑ m : ι → Bool, bernoulliWeight q m * (Z j m * Z j m) =
            ∏ k : ι, ∑ b : Bool,
              (if b then q else 1 - q) *
                (if k = j then ((if b then (1 : ℝ) else 0) - q) ^ 2 else 1) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite_eq' Finset.univ j]
          simp [Z, sq]
        rw [hfactor]
        have hterm : ∀ k : ι,
            ∑ b : Bool, (if b then q else 1 - q) *
              (if k = j then ((if b then (1 : ℝ) else 0) - q) ^ 2 else 1) =
              if k = j then q * (1 - q) else 1 := by
          intro k
          by_cases hkj : k = j
          · subst hkj; simp; ring
          · simp [hkj]
        simp_rw [hterm]
        rw [Finset.prod_ite_eq' Finset.univ j]
        simp
      · simp only [hji, ↓reduceIte]
        have hfactor : ∑ m : ι → Bool, bernoulliWeight q m * (Z i m * Z j m) =
            ∏ k : ι, ∑ b : Bool,
              (if b then q else 1 - q) *
                (if k = i then (if b then (1 : ℝ) else 0) - q
                 else if k = j then (if b then (1 : ℝ) else 0) - q else 1) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.prod_mul_distrib]
          congr 1
          have hi_mem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
          rw [← Finset.mul_prod_erase _ _ hi_mem]
          have hj_mem : j ∈ (Finset.univ : Finset ι).erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          have hrest : ∏ k ∈ ((Finset.univ : Finset ι).erase i).erase j,
              (if k = i then (if m k then (1 : ℝ) else 0) - q
               else if k = j then (if m k then (1 : ℝ) else 0) - q else 1) = 1 := by
            refine Finset.prod_eq_one fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
          rw [hrest, mul_one]
          simp [Z, hji]
        rw [hfactor]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
        ring
    simp_rw [hpair]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Coupling identity: `Ber(1/2 + 2ε)^ι` equals the distribution of `m || y` where
`m ~ Ber(4ε)^ι` and `y ~ Ber(1/2)^ι` independently. -/
private theorem bernoulliProb_or_coupling {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (E : (ι → Bool) → Prop) :
    bernoulliProb (1 / 2 + 2 * ε) E =
      ∑ m : ι → Bool, bernoulliWeight (4 * ε) m *
        bernoulliProb (1 / 2) (fun y : ι → Bool => E (fun i => m i || y i)) := by
  classical
  have hpoint : ∀ x : ι → Bool,
      bernoulliWeight (1 / 2 + 2 * ε) x =
        ∑ m : ι → Bool, ∑ y : ι → Bool,
          if (fun i => m i || y i) = x then
            bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
          else 0 := by
    intro x
    have hfactor :
        ∑ m : ι → Bool, ∑ y : ι → Bool,
          (if (fun i => m i || y i) = x then
            bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
          else 0) =
        ∏ i : ι, ∑ b : Bool × Bool,
          if (b.1 || b.2) = x i then
            (if b.1 then 4 * ε else 1 - 4 * ε) * (if b.2 then (1 / 2 : ℝ) else 1 - 1 / 2)
          else 0 := by
      rw [Fintype.prod_sum]
      let ePair : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
        { toFun := fun p i => (p.1 i, p.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun p => by ext i <;> rfl
          right_inv := fun f => by funext i; exact Prod.eta (f i) }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ePair.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hfx : (fun i => (f i).1 || (f i).2) = x
      · have hall : ∀ i : ι, ((f i).1 || (f i).2) = x i := congrFun hfx
        simp only [ePair, Equiv.coe_fn_symm_mk, ↓reduceIte, hall]
        rw [bernoulliWeight_eq, bernoulliWeight_eq, Finset.prod_mul_distrib]
      · simp only [ePair, Equiv.coe_fn_symm_mk, hfx, ↓reduceIte]
        have hex : ∃ i : ι, ((f i).1 || (f i).2) ≠ x i := by
          by_contra h; push Not at h; exact hfx (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hfactor]
    rw [bernoulliWeight_eq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    cases x i <;> simp <;> ring
  simp_rw [bernoulliProb_eq]
  have hpush : ∀ x : ι → Bool,
      (if E x then
        ∑ m : ι → Bool, ∑ y : ι → Bool,
          if (fun i => m i || y i) = x then
            bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
          else 0
      else 0) =
      ∑ m : ι → Bool, ∑ y : ι → Bool,
        if E x then
          if (fun i => m i || y i) = x then
            bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
          else 0
        else 0 := fun x => by by_cases hE : E x <;> simp [hE]
  calc ∑ x : ι → Bool, (if E x then bernoulliWeight (1 / 2 + 2 * ε) x else 0)
      = ∑ x : ι → Bool, ∑ m : ι → Bool, ∑ y : ι → Bool,
          if E x then
            if (fun i => m i || y i) = x then
              bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
            else 0
          else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hpoint x, hpush x]
    _ = ∑ m : ι → Bool, ∑ y : ι → Bool, ∑ x : ι → Bool,
          if E x then
            if (fun i => m i || y i) = x then
              bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
            else 0
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ m : ι → Bool, ∑ y : ι → Bool,
          bernoulliWeight (4 * ε) m *
            (if E (fun i => m i || y i) then bernoulliWeight (1 / 2) y else 0) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
        have h1 : ∑ x : ι → Bool,
            (if E x then
              if (fun i => m i || y i) = x then
                bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y
              else 0
            else 0) =
            ∑ x : ι → Bool,
              if (fun i => m i || y i) = x then
                if E x then bernoulliWeight (4 * ε) m * bernoulliWeight (1 / 2) y else 0
              else 0 :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
        rw [h1, Finset.sum_ite_eq Finset.univ (fun i => m i || y i)]
        simp only [Finset.mem_univ, ↓reduceIte]
        split_ifs <;> ring
    _ = ∑ m : ι → Bool, bernoulliWeight (4 * ε) m *
          ∑ y : ι → Bool, (if E (fun i => m i || y i) then bernoulliWeight (1 / 2) y else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]

/-- **Biased-coin agreement lower bound.** If `0 < ε ≤ 1/10` and `4 / ε ≤ |ι|`, then under
`x ~ Ber(1/2 + 2ε)^ι`, the Hamming weight of `x` is at least `(1/2 + ε) |ι|` with probability at
least `3/8`. -/
theorem bernoulliProb_hammingWeight_ge_three_eighths {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 10) (hL : 4 / ε ≤ (Fintype.card ι : ℝ)) :
    (3 : ℝ) / 8 ≤ bernoulliProb (1 / 2 + 2 * ε) (fun x : ι → Bool =>
      (1 / 2 + ε) * (Fintype.card ι : ℝ) ≤
        ((Finset.univ.filter (fun i : ι => x i = true)).card : ℝ)) := by
  classical
  set L : ℕ := Fintype.card ι
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hε_pos) hL
  rw [bernoulliProb_or_coupling ε]
  let goodM : Finset (ι → Bool) :=
    Finset.univ.filter (fun m : ι → Bool =>
      2 * ε * (L : ℝ) ≤ ((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ))
  -- Step 1: For every m ∈ goodM, fair-coin symmetry gives prob ≥ 1/2.
  have hinner_ge : ∀ m ∈ goodM,
      (1 / 2 : ℝ) ≤ bernoulliProb (1 / 2) (fun y : ι → Bool =>
        (1 / 2 + ε) * (L : ℝ) ≤
          ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ)) := by
    intro m hm
    have hm_ge : 2 * ε * (L : ℝ) ≤ ((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) :=
      (Finset.mem_filter.mp hm).2
    let P : (ι → Bool) → Prop := fun y =>
      (1 / 2 + ε) * (L : ℝ) ≤
        ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ)
    -- For every y, either P y or P (not ∘ y) holds!
    have hor : ∀ y : ι → Bool, P y ∨ P (fun i => !(y i)) := by
      intro y
      let K : Finset ι := Finset.univ.filter (fun i : ι => m i = true)
      let U : Finset ι := Finset.univ.filter (fun i : ι => m i = false)
      have hKU : K.card + U.card = L := by
        have hdisj : Disjoint K U := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          simp_all
        have hun : K ∪ U = Finset.univ := by
          ext i; simp only [K, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases m i <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
      have hcard_or : ∀ z : ι → Bool,
          (Finset.univ.filter (fun i : ι => (m i || z i) = true)).card =
            K.card + (U.filter (fun i : ι => z i = true)).card := by
        intro z
        have hdisj : Disjoint K (U.filter (fun i : ι => z i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          simp_all
        have hun : Finset.univ.filter (fun i : ι => (m i || z i) = true) =
            K ∪ U.filter (fun i : ι => z i = true) := by
          ext i
          simp only [K, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          cases m i <;> simp
        rw [hun, Finset.card_union_of_disjoint hdisj]
      have hU_split : (U.filter (fun i : ι => y i = true)).card +
          (U.filter (fun i : ι => (!y i) = true)).card = U.card := by
        have hdisj : Disjoint (U.filter (fun i : ι => y i = true))
            (U.filter (fun i : ι => (!y i) = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          simp_all
        have hun : U.filter (fun i : ι => y i = true) ∪
            U.filter (fun i : ι => (!y i) = true) = U := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          cases y i <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hsum_r : ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ) +
          ((Finset.univ.filter (fun i : ι => (m i || !y i) = true)).card : ℝ) =
          (L : ℝ) + (K.card : ℝ) := by
        have hnat : (Finset.univ.filter (fun i : ι => (m i || y i) = true)).card +
            (Finset.univ.filter (fun i : ι => (m i || !y i) = true)).card = L + K.card := by
          rw [hcard_or y, hcard_or (fun i => !y i)]
          omega
        exact_mod_cast hnat
      by_cases h1 : P y
      · exact Or.inl h1
      · right
        unfold P at h1 ⊢
        linarith
    have hflip : bernoulliProb (1 / 2) (fun y : ι → Bool => P (fun i => !y i)) =
        bernoulliProb (1 / 2) P := by
      rw [bernoulliProb_eq, bernoulliProb_eq]
      let eNot : (ι → Bool) ≃ (ι → Bool) :=
        { toFun := fun y i => !y i
          invFun := fun y i => !y i
          left_inv := fun y => by funext i; simp
          right_inv := fun y => by funext i; simp }
      refine Fintype.sum_equiv eNot _ _ fun y => ?_
      have hw : bernoulliWeight (1 / 2) (eNot y) = bernoulliWeight (1 / 2) y := by
        rw [bernoulliWeight_eq, bernoulliWeight_eq]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases y i <;> simp [eNot] <;> norm_num
      rw [hw]
      rfl
    have hsum_ge1 : (1 : ℝ) ≤ bernoulliProb (1 / 2) P +
        bernoulliProb (1 / 2) (fun y : ι → Bool => P (fun i => !y i)) := by
      conv_lhs => rw [← sum_bernoulliWeight_eq_one (ι := ι) (1 / 2)]
      rw [bernoulliProb_eq, bernoulliProb_eq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have hw_nn : 0 ≤ bernoulliWeight (1 / 2) y :=
        bernoulliWeight_nonneg (by norm_num) (by norm_num) y
      rcases hor y with h1 | h2
      · simp only [h1, ↓reduceIte]
        split_ifs <;> linarith
      · simp only [h2, ↓reduceIte]
        split_ifs <;> linarith
    rw [hflip] at hsum_ge1
    linarith
  -- Step 2: By Chebyshev, Pr_{Ber(4ε)}[m ∈ goodM] ≥ 3/4.
  have hgoodM_prob : (3 : ℝ) / 4 ≤ ∑ m ∈ goodM, bernoulliWeight (4 * ε) m := by
    let badM : Finset (ι → Bool) :=
      Finset.univ.filter (fun m : ι → Bool =>
        ¬ (2 * ε * (L : ℝ) ≤ ((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ)))
    have hsplit : ∑ m ∈ goodM, bernoulliWeight (4 * ε) m +
        ∑ m ∈ badM, bernoulliWeight (4 * ε) m = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, sum_bernoulliWeight_eq_one]
    have hbad_le : ∑ m ∈ badM, bernoulliWeight (4 * ε) m ≤ 1 / 4 := by
      have hcheb : (∑ m ∈ badM, bernoulliWeight (4 * ε) m) * (2 * ε * (L : ℝ)) ^ 2 ≤
          (L : ℝ) * (4 * ε) * (1 - 4 * ε) := by
        rw [← bernoulli_hammingWeight_variance (ι := ι) (4 * ε), Finset.sum_mul]
        calc ∑ m ∈ badM, bernoulliWeight (4 * ε) m * (2 * ε * (L : ℝ)) ^ 2
            ≤ ∑ m ∈ badM, bernoulliWeight (4 * ε) m *
                (((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) -
                  (4 * ε) * (L : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hlt : ((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) <
                  2 * ε * (L : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hm).2
              have hw_nn : 0 ≤ bernoulliWeight (4 * ε) m :=
                bernoulliWeight_nonneg (by linarith) (by linarith) m
              refine mul_le_mul_of_nonneg_left ?_ hw_nn
              nlinarith
          _ ≤ ∑ m : ι → Bool, bernoulliWeight (4 * ε) m *
                (((Finset.univ.filter (fun i : ι => m i = true)).card : ℝ) -
                  (4 * ε) * (L : ℝ)) ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun m =>
                mul_nonneg (bernoulliWeight_nonneg (by linarith) (by linarith) m) (sq_nonneg _)
      have hden_pos : (0 : ℝ) < (2 * ε * (L : ℝ)) ^ 2 := by positivity
      have h1 : ∑ m ∈ badM, bernoulliWeight (4 * ε) m ≤
          (L : ℝ) * (4 * ε) * (1 - 4 * ε) / (2 * ε * (L : ℝ)) ^ 2 :=
        (le_div_iff₀ hden_pos).mpr hcheb
      have h2 : (L : ℝ) * (4 * ε) * (1 - 4 * ε) / (2 * ε * (L : ℝ)) ^ 2 ≤ 1 / (ε * (L : ℝ)) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith
      have h3 : 1 / (ε * (L : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h4 : 4 ≤ ε * (L : ℝ) := (div_le_iff₀ hε_pos).mp hL |>.trans_eq (mul_comm _ _)
        linarith
      linarith
    linarith
  -- Step 3: Combine (3/4) * (1/2) = 3/8.
  have hge_good : ∑ m ∈ goodM, bernoulliWeight (4 * ε) m * (1 / 2 : ℝ) ≤
      ∑ m : ι → Bool, bernoulliWeight (4 * ε) m *
        bernoulliProb (1 / 2) (fun y : ι → Bool =>
          (1 / 2 + ε) * (L : ℝ) ≤
            ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ)) := by
    calc ∑ m ∈ goodM, bernoulliWeight (4 * ε) m * (1 / 2 : ℝ)
        ≤ ∑ m ∈ goodM, bernoulliWeight (4 * ε) m *
            bernoulliProb (1 / 2) (fun y : ι → Bool =>
              (1 / 2 + ε) * (L : ℝ) ≤
                ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ)) := by
          refine Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_left (hinner_ge m hm)
              (bernoulliWeight_nonneg (by linarith) (by linarith) m)
      _ ≤ ∑ m : ι → Bool, bernoulliWeight (4 * ε) m *
            bernoulliProb (1 / 2) (fun y : ι → Bool =>
              (1 / 2 + ε) * (L : ℝ) ≤
                ((Finset.univ.filter (fun i : ι => (m i || y i) = true)).card : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun m =>
            mul_nonneg (bernoulliWeight_nonneg (by linarith) (by linarith) m)
              (bernoulliProb_nonneg (by norm_num) (by norm_num) _)
  rw [← Finset.sum_mul] at hge_good
  linarith

/-! ### Decision-Tree Shifting and Sequential Conjunction -/

/-- Transform a decision tree querying `D` into one querying `D'` where `D y = (D' y == g y)`. -/
@[expose] def shiftQueries {ι : Type*} (g : ι → Bool) :
    DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if g i then
      .node i (shiftQueries g t₀) (shiftQueries g t₁)
    else
      .node i (shiftQueries g t₁) (shiftQueries g t₀)

private theorem eval_shiftQueries {ι : Type*} (g : ι → Bool) (t : DecisionTree ι Bool)
    (D' : ι → Bool) :
    (shiftQueries g t).eval D' = t.eval (fun y => D' y == g y) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [shiftQueries, DecisionTree.eval_node]
    cases hg : g i <;> cases hD : D' i <;> simp [hD, ih₀, ih₁]

private theorem depth_shiftQueries {ι : Type*} (g : ι → Bool) (t : DecisionTree ι Bool) :
    (shiftQueries g t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [shiftQueries]
    cases g i <;> simp [ih₀, ih₁, max_comm]

/-- Sequential conjunction of a list of Boolean decision trees. -/
@[expose] def andTrees {α ι : Type*} :
    List α → (α → DecisionTree ι Bool) → DecisionTree ι Bool
  | [], _ => .leaf true
  | x :: xs, T => (T x).bind (fun b => if b then andTrees xs T else .leaf false)

private theorem eval_andTrees {α ι : Type*} (xs : List α) (T : α → DecisionTree ι Bool)
    (D : ι → Bool) :
    (andTrees xs T).eval D = true ↔ ∀ x ∈ xs, (T x).eval D = true := by
  induction xs with
  | nil => simp [andTrees]
  | cons x xs ih =>
    simp only [andTrees, DecisionTree.eval_bind, List.mem_cons, forall_eq_or_imp]
    cases h : (T x).eval D <;> simp [ih]

private theorem depth_andTrees_le {α ι : Type*} (xs : List α) (T : α → DecisionTree ι Bool)
    {q : ℕ} (hq : ∀ x ∈ xs, (T x).depth ≤ q) :
    (andTrees xs T).depth ≤ xs.length * q := by
  induction xs with
  | nil => simp [andTrees]
  | cons x xs ih =>
    simp only [andTrees, List.length_cons, Nat.add_mul, one_mul]
    have hx : (T x).depth ≤ q := hq x (List.mem_cons_self ..)
    have hxs : (andTrees xs T).depth ≤ xs.length * q :=
      ih fun y hy => hq y (List.mem_cons_of_mem _ hy)
    have hbind := (T x).depth_bind_le (fun b => if b then andTrees xs T else .leaf false)
      (d := xs.length * q) (fun b => by cases b <;> simp [hxs])
    omega

/-- Shifting every bit by a fixed function `g` preserves fair-coin `Ber(1/2)` probability. -/
private theorem bernoulliProb_half_shift {ι : Type*} [Fintype ι] (g : ι → Bool)
    (P : (ι → Bool) → Prop) :
    bernoulliProb (1 / 2) (fun D' : ι → Bool => P (fun y => D' y == g y)) =
      bernoulliProb (1 / 2) P := by
  classical
  rw [bernoulliProb_eq, bernoulliProb_eq]
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun D' y => D' y == g y
      invFun := fun D y => D y == g y
      left_inv := fun D' => by funext y; cases h1 : D' y <;> cases h2 : g y <;> simp [h1, h2]
      right_inv := fun D => by funext y; cases h1 : D y <;> cases h2 : g y <;> simp [h1, h2] }
  refine Fintype.sum_equiv e _ _ fun D' => ?_
  have hw : bernoulliWeight (1 / 2) (e D') = bernoulliWeight (1 / 2) D' := by
    rw [bernoulliWeight_eq, bernoulliWeight_eq]
    refine Finset.prod_congr rfl fun y _ => ?_
    cases D' y <;> cases g y <;> simp [e] <;> norm_num
  rw [hw]
  rfl

/-- Averaging bound: for any map `g : (ι → Bool) → α → β`, summing `Pr_{Ber(1/2)}[∃ a, g D a = b]`
over all `b : β` is at most `|α|`. -/
private theorem sum_bernoulliProb_exists_eq_le {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (g : (ι → Bool) → α → β) :
    ∑ b : β, bernoulliProb (1 / 2) (fun D : ι → Bool => ∃ a : α, g D a = b) ≤
      (Fintype.card α : ℝ) := by
  classical
  simp_rw [bernoulliProb_eq]
  rw [Finset.sum_comm]
  calc ∑ D : ι → Bool, ∑ b : β,
        if ∃ a : α, g D a = b then bernoulliWeight (1 / 2) D else 0
    _ ≤ ∑ D : ι → Bool, (Fintype.card α : ℝ) * bernoulliWeight (1 / 2) D := by
        refine Finset.sum_le_sum fun D _ => ?_
        have hsub : Finset.univ.filter (fun b : β => ∃ a : α, g D a = b) ⊆
            Finset.univ.image (g D) := by
          intro b hb
          obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hb).2
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
        have hcard : (Finset.univ.filter (fun b : β => ∃ a : α, g D a = b)).card ≤
            Fintype.card α :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (bernoulliWeight_nonneg (by norm_num) (by norm_num) D)
    _ = (Fintype.card α : ℝ) * ∑ D : ι → Bool, bernoulliWeight (1 / 2) D :=
        (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card α : ℝ) := by rw [sum_bernoulliWeight_eq_one, mul_one]

/-! ### Theorem 15: Query Lower Bound for Extreme High-End Black-Box Hardness Amplification -/

/-- **Theorem 15 (Lower bounds on black-box hardness amplification at the extreme high-end).**
Let `(Con, Red)` be a black-box `1`-hard-function `⇒` `(1/2 + ε)`-hard-function proof with
parameters `ℓ, ℓ', a, q`. If `0 < ε ≤ 1/10`, `ℓ' ≥ log₂(1/ε) + 2`, and `a ≤ 2^ℓ / 10`, then
`q ≥ max(1 / (24 * ε), (1 / 4) * (ℓ - log₂(2 * a)))`. -/
theorem theorem15_hardness_amplification_query_lower_bound {ℓ ℓ' a q : ℕ} {ε : ℝ}
    (Con : BooleanFunction ℓ → BooleanFunction ℓ')
    (Red : BitString ℓ → BitString a → DecisionTree (BitString ℓ') Bool)
    (hproof : BlackBoxHardFnToHardFnProof Con Red 1 (1 / 2 + ε))
    (hq_bound : MakesAtMostQueries Red q)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 10)
    (hℓ' : Real.logb 2 (1 / ε) + 2 ≤ (ℓ' : ℝ))
    (ha : (a : ℝ) ≤ (2 : ℝ) ^ ℓ / 10) :
    max (1 / (24 * ε)) ((1 / 4 : ℝ) * ((ℓ : ℝ) - Real.logb 2 (2 * (a : ℝ)))) ≤ (q : ℝ) := by
  -- First derive 4 / ε ≤ 2 ^ ℓ' from ℓ' ≥ log₂(1/ε) + 2.
  have hL_ge : 4 / ε ≤ (Fintype.card (BitString ℓ') : ℝ) := by
    have hcard : (Fintype.card (BitString ℓ') : ℝ) = (2 : ℝ) ^ ℓ' := by
      rw [card_bitString]; norm_cast
    rw [hcard]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hℓ'
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hpow
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h22] at hpow
    calc 4 / ε = 1 / ε * 4 := by ring
      _ ≤ (2 : ℝ) ^ ℓ' := hpow
  -- Special case ℓ = 0: a = 0, direct 5-line oracle-patching argument gives q > 1.6 / ε.
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have ha0 : a = 0 := by
      simp only [pow_zero] at ha
      have : (a : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst ha0
    let x₀ : BitString 0 := fun i => Fin.elim0 i
    let α₀ : BitString 0 := fun i => Fin.elim0 i
    let f₀ : BooleanFunction 0 := fun _ => false
    let f₁ : BooleanFunction 0 := fun _ => true
    let t : DecisionTree (BitString ℓ') Bool := Red x₀ α₀
    have hα_uniq : ∀ α : BitString 0, α = α₀ := fun α => by funext i; exact Fin.elim0 i
    have h1_eval : t.eval (Con f₁) = true := by
      have hbreak : RhoHardFnBreaks (Con f₁) (Con f₁) (1 / 2 + ε) := by
        rw [rhoHardFnBreaks_iff, agreementProb_eq]
        have hfilt : (Finset.univ.filter (fun y : BitString ℓ' => Con f₁ y = Con f₁ y)).card =
            2 ^ ℓ' := by
          rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, card_bitString]
        rw [hfilt, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
        linarith
      obtain ⟨α, hα⟩ := hproof f₁ (Con f₁) hbreak
      have heq := (hardFnBreaks_iff_eq _ _).mp hα
      have hfx := congrFun heq x₀
      simpa [t, f₁, hα_uniq α] using hfx
    -- Define D₀ agreeing with Con f₁ on t.queries (Con f₁), and with Con f₀ elsewhere.
    let Q : Finset (BitString ℓ') := t.queries (Con f₁)
    let D₀ : BooleanFunction ℓ' := fun y => if y ∈ Q then Con f₁ y else Con f₀ y
    have hD₀_t : t.eval D₀ = true := by
      rw [← h1_eval]
      apply DecisionTree.eval_eq_of_forall_mem_queries
      intro y hy
      simp [D₀, Q, hy]
    -- Therefore D₀ cannot (1/2 + ε)-break Con f₀, else t.eval D₀ = f₀ x₀ = false.
    have hnot_break : ¬ RhoHardFnBreaks D₀ (Con f₀) (1 / 2 + ε) := by
      intro hbr
      obtain ⟨α, hα⟩ := hproof f₀ D₀ hbr
      have heq := (hardFnBreaks_iff_eq _ _).mp hα
      have hfx := congrFun heq x₀
      simp only [hα_uniq α, f₀] at hfx
      rw [hD₀_t] at hfx
      exact Bool.noConfusion hfx
    rw [rhoHardFnBreaks_iff, agreementProb_eq] at hnot_break
    push Not at hnot_break
    have hcard_agree : 2 ^ ℓ' - Q.card ≤
        (Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y)).card := by
      have hsub : (Qᶜ : Finset (BitString ℓ')) ⊆
          Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y) := by
        intro y hy
        have hnotQ : y ∉ Q := Finset.mem_compl.mp hy
        simp [D₀, hnotQ]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_compl, card_bitString] at h1
      exact h1
    have hQ_le_q : Q.card ≤ q :=
      (DecisionTree.card_queries_le_depth t (Con f₁)).trans (hq_bound x₀ α₀)
    have h2ℓ'_r : 4 / ε ≤ (2 : ℝ) ^ ℓ' := by
      rw [card_bitString] at hL_ge; exact_mod_cast hL_ge
    have hq_gt : (1 / 2 - ε) * (2 : ℝ) ^ ℓ' < (q : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ')] at hnot_break
      have hcard_r : (2 : ℝ) ^ ℓ' - (q : ℝ) ≤
          ((Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y)).card : ℝ) := by
        by_cases hqL : q ≤ 2 ^ ℓ'
        · have hle : 2 ^ ℓ' - q ≤
              (Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y)).card := by omega
          have hcast : ((2 ^ ℓ' - q : ℕ) : ℝ) ≤
              ((Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y)).card : ℝ) := by
            exact_mod_cast hle
          rwa [Nat.cast_sub hqL, Nat.cast_pow, Nat.cast_ofNat] at hcast
        · push Not at hqL
          have : (2 : ℝ) ^ ℓ' < (q : ℝ) := by exact_mod_cast hqL
          linarith [Nat.cast_nonneg (α := ℝ)
            (Finset.univ.filter (fun y : BitString ℓ' => D₀ y = Con f₀ y)).card]
      linarith
    have hboundA : 1 / (24 * ε) ≤ (q : ℝ) := by
      have h1 : (2 / 5 : ℝ) * (4 / ε) ≤ (1 / 2 - ε) * (2 : ℝ) ^ ℓ' :=
        mul_le_mul (by linarith) h2ℓ'_r (by positivity) (by linarith)
      have h2 : 1 / (24 * ε) ≤ (2 / 5 : ℝ) * (4 / ε) := by
        rw [show (2 / 5 : ℝ) * (4 / ε) = 8 / (5 * ε) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    simp only [Nat.cast_zero, mul_zero, Real.logb_zero, sub_zero, mul_zero, max_le_iff]
    exact ⟨hboundA, Nat.cast_nonneg q⟩
  -- Main case: ℓ ≥ 1.
  have hℓ_pos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
  -- Define shifted event E_f(D') := ∃ α, ∀ x, Red^D(x, α) = f x where D = (D' == Con f).
  let shiftOracle (f : BooleanFunction ℓ) (D' : BooleanFunction ℓ') : BooleanFunction ℓ' :=
    fun y => D' y == Con f y
  let A (f : BooleanFunction ℓ) (α : BitString a) (D' : BooleanFunction ℓ') : Prop :=
    ∀ x : BitString ℓ, (Red x α).eval (shiftOracle f D') = f x
  let E (f : BooleanFunction ℓ) (D' : BooleanFunction ℓ') : Prop :=
    ∃ α : BitString a, A f α D'
  -- Step 1: Under Ber(1/2 + 2ε), every f has Pr[E f] ≥ 3/8.
  have hE_biased : ∀ f : BooleanFunction ℓ, (3 : ℝ) / 8 ≤ bernoulliProb (1 / 2 + 2 * ε) (E f) := by
    intro f
    refine (bernoulliProb_hammingWeight_ge_three_eighths hε_pos hε_hi hL_ge).trans ?_
    refine bernoulliProb_mono (by linarith) (by linarith) fun D' hD' => ?_
    have hbreak : RhoHardFnBreaks (shiftOracle f D') (Con f) (1 / 2 + ε) := by
      rw [rhoHardFnBreaks_iff, agreementProb_eq]
      have hcard_eq :
          (Finset.univ.filter (fun y : BitString ℓ' => shiftOracle f D' y = Con f y)).card =
          (Finset.univ.filter (fun y : BitString ℓ' => D' y = true)).card := by
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftOracle]
        cases D' y <;> cases Con f y <;> simp
      rw [hcard_eq]
      have hcard_bs : (Fintype.card (BitString ℓ') : ℝ) = (2 : ℝ) ^ ℓ' := by
        rw [card_bitString]; norm_cast
      rw [hcard_bs] at hD'
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ')).mpr hD'
    obtain ⟨α, hα⟩ := hproof f (shiftOracle f D') hbreak
    exact ⟨α, congrFun ((hardFnBreaks_iff_eq _ _).mp hα)⟩
  -- Step 2: Averaging over f under Ber(1/2), ∃ f₀ with Pr_{Ber(1/2)}[E f₀] ≤ 2^(a - 2^ℓ).
  have hex_f₀ : ∃ f₀ : BooleanFunction ℓ,
      bernoulliProb (1 / 2) (E f₀) ≤ (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) := by
    -- For fixed f, shiftOracle f is a bijection on BooleanFunction ℓ' preserving Ber(1/2).
    have hshift_unif : ∀ f : BooleanFunction ℓ,
        bernoulliProb (1 / 2) (E f) =
          bernoulliProb (1 / 2) (fun D : BooleanFunction ℓ' =>
            ∃ α : BitString a, (fun x : BitString ℓ => (Red x α).eval D) = f) := by
      intro f
      have hcongr : ∀ D' : BooleanFunction ℓ',
          E f D' ↔ (∃ α : BitString a,
            (fun x : BitString ℓ => (Red x α).eval (fun y => D' y == Con f y)) = f) := by
        intro D'
        simp only [E, A, shiftOracle, funext_iff]
      rw [bernoulliProb_congr (1 / 2) hcongr]
      exact bernoulliProb_half_shift (Con f)
        (fun D : BooleanFunction ℓ' =>
          ∃ α : BitString a, (fun x : BitString ℓ => (Red x α).eval D) = f)
    have havg : ∑ f : BooleanFunction ℓ, bernoulliProb (1 / 2) (E f) ≤ (2 : ℝ) ^ a := by
      simp_rw [hshift_unif]
      have hle := sum_bernoulliProb_exists_eq_le
        (fun (D : BooleanFunction ℓ') (α : BitString a) (x : BitString ℓ) => (Red x α).eval D)
      have hcard_a : (Fintype.card (BitString a) : ℝ) = (2 : ℝ) ^ a := by
        rw [card_bitString]; norm_cast
      rwa [hcard_a] at hle
    by_contra hnone
    push Not at hnone
    have hgt : ∑ _f : BooleanFunction ℓ, (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) <
        ∑ f : BooleanFunction ℓ, bernoulliProb (1 / 2) (E f) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hnone f
    rw [Finset.sum_const, nsmul_eq_mul] at hgt
    have hcard_f : ((Finset.univ : Finset (BooleanFunction ℓ)).card : ℝ) = (2 : ℝ) ^ (2 ^ ℓ) := by
      rw [Finset.card_univ, card_booleanFunction]; norm_cast
    have hpow_eq : (2 : ℝ) ^ (2 ^ ℓ : ℤ) = (2 : ℝ) ^ (2 ^ ℓ : ℕ) := by
      rw [show (2 ^ ℓ : ℤ) = ((2 ^ ℓ : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [hcard_f, zpow_sub₀ (by norm_num), zpow_natCast, hpow_eq,
      mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ (2 ^ ℓ) ≠ 0)] at hgt
    linarith
  obtain ⟨f₀, hf₀_unif⟩ := hex_f₀
  -- Step 3: Union bound over α ∈ BitString a gives α₀ with Pr_{Ber(p)}[A f₀ α₀] ≥ (3/8) 2^(-a).
  have hsum_A : (3 : ℝ) / 8 ≤ ∑ α : BitString a, bernoulliProb (1 / 2 + 2 * ε) (A f₀ α) :=
    (hE_biased f₀).trans (bernoulliProb_exists_le_sum (by linarith) (by linarith) (A f₀))
  have hex_α₀ : ∃ α₀ : BitString a,
      (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ)) ≤ bernoulliProb (1 / 2 + 2 * ε) (A f₀ α₀) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ α : BitString a, bernoulliProb (1 / 2 + 2 * ε) (A f₀ α) <
        ∑ _α : BitString a, (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ => hnone α
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard_a : ((Finset.univ : Finset (BitString a)).card : ℝ) = (2 : ℝ) ^ a := by
      rw [Finset.card_univ, card_bitString]; norm_cast
    rw [hcard_a, zpow_neg, zpow_natCast] at hlt
    have hcancel : (2 : ℝ) ^ a * ((3 : ℝ) / 8 * ((2 : ℝ) ^ a)⁻¹) = 3 / 8 := by
      field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity]
    rw [hcancel] at hlt
    linarith
  obtain ⟨α₀, hα₀_biased⟩ := hex_α₀
  have hα₀_unif : bernoulliProb (1 / 2) (A f₀ α₀) ≤ (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) :=
    (bernoulliProb_mono (by norm_num) (by norm_num) fun D' hD' => ⟨α₀, hD'⟩).trans hf₀_unif
  -- Represent A f₀ α₀ via depth-q decision trees T' x on D'.
  let T' : BitString ℓ → DecisionTree (BitString ℓ') Bool := fun x =>
    (shiftQueries (Con f₀) (Red x α₀)).map (fun b => b == f₀ x)
  have hT'_eval : ∀ (x : BitString ℓ) (D' : BooleanFunction ℓ'),
      (T' x).eval D' = true ↔ (Red x α₀).eval (shiftOracle f₀ D') = f₀ x := by
    intro x D'
    simp only [T', DecisionTree.eval_map, eval_shiftQueries, beq_iff_eq]
    rfl
  have hT'_depth : ∀ x : BitString ℓ, (T' x).depth ≤ q := by
    intro x
    simp only [T', DecisionTree.depth_map, depth_shiftQueries]
    exact hq_bound x α₀
  -- Step 4 (Bound A): q ≥ 1 / (24 * ε) via sequential decision tree of depth ≤ 2^ℓ * q.
  have hboundA : 1 / (24 * ε) ≤ (q : ℝ) := by
    let xs : List (BitString ℓ) := (Finset.univ : Finset (BitString ℓ)).toList
    let bigT : DecisionTree (BitString ℓ') Bool := andTrees xs T'
    have hbigT_eval : ∀ D' : BooleanFunction ℓ', bigT.eval D' = true ↔ A f₀ α₀ D' := by
      intro D'
      rw [eval_andTrees]
      constructor
      · intro h x
        exact (hT'_eval x D').mp (h x (Finset.mem_toList.mpr (Finset.mem_univ x)))
      · intro h x _
        exact (hT'_eval x D').mpr (h x)
    have hbigT_depth : bigT.depth ≤ 2 ^ ℓ * q := by
      have hlen : xs.length = 2 ^ ℓ := by
        rw [Finset.length_toList, Finset.card_univ, card_bitString]
      rw [← hlen]
      exact depth_andTrees_le xs T' (fun x _ => hT'_depth x)
    have hdt := bernoulliProb_decisionTree_le bigT (p := 1 / 2 + 2 * ε) (by linarith) (by linarith)
    rw [bernoulliProb_congr _ hbigT_eval, bernoulliProb_congr _ hbigT_eval] at hdt
    have h2p_eq : 2 * (1 / 2 + 2 * ε) = 1 + 4 * ε := by ring
    rw [h2p_eq] at hdt
    have hpow_le : (1 + 4 * ε) ^ bigT.depth ≤ Real.exp (4 * ε * ((2 : ℝ) ^ ℓ * (q : ℝ))) := by
      have h1 : (1 + 4 * ε) ^ bigT.depth ≤ (1 + 4 * ε) ^ (2 ^ ℓ * q) :=
        pow_le_pow_right₀ (by linarith) hbigT_depth
      have h2 : (1 + 4 * ε) ^ (2 ^ ℓ * q) ≤ (Real.exp (4 * ε)) ^ (2 ^ ℓ * q) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * ε)]) _
      refine (h1.trans h2).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hcomb : (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ)) ≤
        Real.exp (4 * ε * ((2 : ℝ) ^ ℓ * (q : ℝ))) * (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) := by
      calc (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ))
          ≤ bernoulliProb (1 / 2 + 2 * ε) (A f₀ α₀) := hα₀_biased
        _ ≤ (1 + 4 * ε) ^ bigT.depth * bernoulliProb (1 / 2) (A f₀ α₀) := hdt
        _ ≤ Real.exp (4 * ε * ((2 : ℝ) ^ ℓ * (q : ℝ))) * (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) :=
            mul_le_mul hpow_le hα₀_unif
              (bernoulliProb_nonneg (by norm_num) (by norm_num) _) (by positivity)
    -- Simplify to: (3/8) * 2^(2^ℓ - 2a) ≤ exp(4ε * 2^ℓ * q).
    have hexp_ge : (3 : ℝ) / 8 * (2 : ℝ) ^ ((2 ^ ℓ : ℝ) - 2 * (a : ℝ)) ≤
        Real.exp (4 * ε * ((2 : ℝ) ^ ℓ * (q : ℝ))) := by
      have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ)) := by positivity
      have h1 := (div_le_iff₀ hdiv_pos).mpr hcomb
      refine le_trans ?_ h1
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast]
      apply le_of_eq
      congr 1
      push_cast
      ring
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      have ha0 : a = 0 := by
        have : (a : ℝ) < 1 := by norm_num at ha; linarith
        exact Nat.lt_one_iff.mp (by exact_mod_cast this)
      subst ha0
      norm_num at hexp_ge
      have h32 : (3 / 2 : ℝ) ≤ Real.exp (4 * ε * (2 * (q : ℝ))) := by linarith
      have h13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hneg : 2 / 3 ≤ (Real.exp (1 / 3 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]
          linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
        have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
          calc (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ)
              ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le
            _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
        linarith
      have hle_exp : Real.exp (1 / 3 : ℝ) ≤ Real.exp (4 * ε * (2 * (q : ℝ))) := h13.trans h32
      have harg := Real.exp_le_exp.mp hle_exp
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have hℓ2 : 2 ≤ ℓ := by omega
      have h2ℓ_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        have : 4 ≤ 2 ^ ℓ := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ2
        exact_mod_cast this
      have hlog := Real.log_le_log (by positivity) hexp_ge
      rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow (by norm_num)] at hlog
      have hlog83 : Real.log (3 / 8 : ℝ) ≥ -1 := by
        have hlt : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hlog_inv : Real.log (8 / 3 : ℝ) < 1 := by
          rwa [Real.log_lt_iff_lt_exp (by norm_num)]
        have heq : Real.log (3 / 8 : ℝ) = -Real.log (8 / 3 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith
      have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2m2a : (4 / 5 : ℝ) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ - 2 * (a : ℝ) := by linarith
      have hprod_ge : (4 / 5 : ℝ) * (69 / 100 : ℝ) * (2 : ℝ) ^ ℓ ≤
          ((2 : ℝ) ^ ℓ - 2 * (a : ℝ)) * Real.log 2 := by nlinarith
      have hfinal : (3 / 10 : ℝ) * (2 : ℝ) ^ ℓ ≤ 4 * ε * ((2 : ℝ) ^ ℓ * (q : ℝ)) := by linarith
      have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
      have hq_ge : (3 / 10 : ℝ) ≤ 4 * ε * (q : ℝ) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
  -- Step 5 (Bound B): q ≥ (1/4) * (ℓ - log₂(2a)) via bounded-width CNF coin problem!
  have hq_pos : 1 ≤ q := by
    have hq_ge : (1 / (24 * (1 / 10 : ℝ)) : ℝ) ≤ (q : ℝ) := by
      refine le_trans ?_ hboundA
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hq_gt0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hq_ge
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at hq_gt0)
  have hboundB : (1 / 4 : ℝ) * ((ℓ : ℝ) - Real.logb 2 (2 * (a : ℝ))) ≤ (q : ℝ) := by
    let Φ : Finset (ClauseSpec (BitString ℓ')) :=
      (Finset.univ : Finset (BitString ℓ)).biUnion (fun x => dtToCNF (T' x))
    have hΦ_width : ∀ c ∈ Φ, (clauseSupp c).card ≤ q := by
      intro c hc
      obtain ⟨x, _, hcx⟩ := Finset.mem_biUnion.mp hc
      exact ((decisionTree_to_cnf (T' x)).1 c hcx).trans (hT'_depth x)
    have hΦ_eval : ∀ D' : BooleanFunction ℓ', CNFSatisfied Φ D' ↔ A f₀ α₀ D' := by
      intro D'
      constructor
      · intro hsat x
        rw [← hT'_eval x D', (decisionTree_to_cnf (T' x)).2 D']
        intro c hc
        exact hsat c (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc⟩)
      · intro hA c hc
        obtain ⟨x, _, hcx⟩ := Finset.mem_biUnion.mp hc
        exact ((decisionTree_to_cnf (T' x)).2 D').mp ((hT'_eval x D').mpr (hA x)) c hcx
    have hcnf := bernoulliProb_cnf_le q Φ hΦ_width (p := 1 / 2 + 2 * ε) (by linarith) (by linarith)
    rw [bernoulliProb_congr _ hΦ_eval, bernoulliProb_congr _ hΦ_eval] at hcnf
    set γ : ℝ := (8 : ℝ) ^ (-(q : ℤ))
    have hγ_pos : 0 < γ := by positivity
    have hcomb : (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ)) ≤
        ((2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ))) ^ γ := by
      calc (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ))
          ≤ bernoulliProb (1 / 2 + 2 * ε) (A f₀ α₀) := hα₀_biased
        _ ≤ (bernoulliProb (1 / 2) (A f₀ α₀)) ^ γ := hcnf
        _ ≤ ((2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ))) ^ γ :=
            Real.rpow_le_rpow
              (bernoulliProb_nonneg (by norm_num) (by norm_num) _) hα₀_unif hγ_pos.le
    -- Rewrite RHS as 2 ^ (γ * (a - 2^ℓ)) and take log₂.
    have hrhs_eq : ((2 : ℝ) ^ ((a : ℤ) - (2 ^ ℓ : ℤ))) ^ γ =
        (2 : ℝ) ^ (-(γ * ((2 : ℝ) ^ ℓ - (a : ℝ)))) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hlhs_ge : (2 : ℝ) ^ (-((a : ℝ) + 2)) ≤ (3 : ℝ) / 8 * (2 : ℝ) ^ (-(a : ℤ)) := by
      rw [show -((a : ℝ) + 2) = (-2 : ℝ) + (-(a : ℝ)) by ring, Real.rpow_add (by norm_num),
        ← Real.rpow_intCast]
      have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
      rw [h2m2, Int.cast_neg, Int.cast_natCast]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(a : ℝ)) := by positivity
      linarith
    have hpow_ineq : (2 : ℝ) ^ (-((a : ℝ) + 2)) ≤ (2 : ℝ) ^ (-(γ * ((2 : ℝ) ^ ℓ - (a : ℝ)))) := by
      rw [← hrhs_eq]
      exact hlhs_ge.trans hcomb
    have hexp_ineq : γ * ((2 : ℝ) ^ ℓ - (a : ℝ)) ≤ (a : ℝ) + 2 := by
      have h1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_ineq
      linarith
    have h8q_ge : ((2 : ℝ) ^ ℓ - (a : ℝ)) / ((a : ℝ) + 2) ≤ (8 : ℝ) ^ q := by
      rw [div_le_iff₀ (by positivity)]
      have h8inv : (8 : ℝ) ^ q * γ = 1 := by
        simp only [γ, zpow_neg, zpow_natCast]
        exact mul_inv_cancel₀ (by positivity)
      calc (2 : ℝ) ^ ℓ - (a : ℝ)
          = (8 : ℝ) ^ q * (γ * ((2 : ℝ) ^ ℓ - (a : ℝ))) := by
              rw [← mul_assoc, h8inv, one_mul]
        _ ≤ (8 : ℝ) ^ q * ((a : ℝ) + 2) := mul_le_mul_of_nonneg_left hexp_ineq (by positivity)
        _ = (8 : ℝ) ^ q * ((a : ℝ) + 2) := rfl
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.cast_zero, sub_zero, zero_add, mul_zero, Real.logb_zero] at h8q_ge ⊢
      have h2ℓm1 : (2 : ℝ) ^ ((ℓ : ℝ) - 1) ≤ (2 : ℝ) ^ (3 * (q : ℝ)) := by
        have hl : (2 : ℝ) ^ ((ℓ : ℝ) - 1) = (2 : ℝ) ^ ℓ / 2 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
        have hr : (2 : ℝ) ^ (3 * (q : ℝ)) = (8 : ℝ) ^ q := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          norm_num
        rw [hl, hr]
        exact h8q_ge
      have h3q := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2ℓm1
      linarith
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
      have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hlower : (2 : ℝ) ^ ℓ / (4 * (a : ℝ)) ≤ ((2 : ℝ) ^ ℓ - (a : ℝ)) / ((a : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2ℓ_div :
          (2 : ℝ) ^ ((ℓ : ℝ) - Real.logb 2 (2 * (a : ℝ)) - 1) ≤ (2 : ℝ) ^ (3 * (q : ℝ)) := by
        have hl : (2 : ℝ) ^ ((ℓ : ℝ) - Real.logb 2 (2 * (a : ℝ)) - 1) =
            (2 : ℝ) ^ ℓ / (4 * (a : ℝ)) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
            Real.rpow_natCast, Real.rpow_one,
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity), div_div]
          ring_nf
        have hr : (2 : ℝ) ^ (3 * (q : ℝ)) = (8 : ℝ) ^ q := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          norm_num
        rw [hl, hr]
        exact hlower.trans h8q_ge
      have h3q := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2ℓ_div
      linarith
  exact max_le hboundA hboundB

end Papers.lipics_itcs_2022_116
