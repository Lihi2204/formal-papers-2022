module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_07196.Defs
public import Papers.arxiv_2210_07196.NonSaturatingBoolean
public import PaperLib.Combinatorics.Additive.HarperIsoperimetry
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Saturating Sumset Constructions over Product and Composite Cyclic Groups

This module formalizes the product-group and composite cyclic-group steps of Section 6
(, lines 674–689) of Jacob Fox, Sammy Luo, Huy Tuan Pham, and
Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
(`arXiv:2210.07196`):

1. `exists_non_saturating_prod_zmod` (lines 674–689): transfers the Boolean hypercube construction
   to product groups `ZMod q × ∀ i : Fin m, ZMod (p i)` for distinct large odd primes `q, p_0, ...,
   p_{m-1}` via the odd-residue projection `π : (∀ i, ZMod (p i)) → (Fin m → ZMod 2)`.
2. `exists_non_saturating_zmod_composite` (lines 674–689): transports the product construction
   along the Chinese Remainder Theorem ring equivalence `ZMod (q * ∏ i, p i) ≃+* ZMod q × ∀ i,
   ZMod (p i)` to obtain dense non-saturating subsets in `ZMod N`.

## Main declarations

* `Papers.arxiv_2210_07196.exists_non_saturating_prod_zmod`
* `Papers.arxiv_2210_07196.exists_non_saturating_zmod_composite`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 6, lines 674–689):
* Product group `ZMod q × ∏_i ZMod (p i)` (lines 674–689): `exists_non_saturating_prod_zmod`.
* Theorem 1.8 / Theorem 6.1 over composite `ZMod N` (lines 674–689):
  `exists_non_saturating_zmod_composite`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Private Parity-Projection, Fiber, and Chinese Remainder Helpers -/

section Helpers

private def oddResidueBit (r : ℕ) (u : ZMod r) : ZMod 2 :=
  if Odd u.val then 1 else 0

private lemma oddResidueBit_zero (r : ℕ) : oddResidueBit r 0 = 0 := by
  simp [oddResidueBit]

private lemma hammingWeight_oddResidue_le_support {m : ℕ} (p : Fin m → ℕ)
    (y : ∀ i : Fin m, ZMod (p i)) :
    ZMod.hammingWeight (fun i ↦ oddResidueBit (p i) (y i)) ≤ #{i : Fin m | y i ≠ 0} := by
  rw [ZMod.hammingWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, fun hy0 ↦ ?_⟩
  rw [hy0, oddResidueBit_zero] at hi
  exact absurd hi.2 (by decide)

private lemma card_range_filter_odd (n : ℕ) :
    #(Finset.univ.filter fun i : Fin n ↦ Odd (i : ℕ)) = n / 2 := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnot : ¬ Odd (k + k) := by rintro ⟨m, hm⟩; omega
      simp [hnot]; omega
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [hodd]; omega

private lemma card_filter_oddResidueBit_eq (r : ℕ) [NeZero r] (hr : Odd r) (b : ZMod 2) :
    #(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = b) =
      if b = 1 then r / 2 else r / 2 + 1 := by
  have h1 : #(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = 1) = r / 2 := by
    calc #(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = 1)
        = #(Finset.univ.filter fun i : Fin r ↦ Odd (i : ℕ)) := by
            refine Finset.card_nbij' (fun u : ZMod r ↦ ⟨u.val, u.val_lt⟩)
              (fun i : Fin r ↦ (i : ZMod r)) ?_ ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp [oddResidueBit] at hu
              split_ifs at hu with hodd
              · exact hodd
              · exact absurd hu.2 (by decide)
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
              exact ⟨Finset.mem_univ _,
                by simp [oddResidueBit, ZMod.val_natCast_of_lt i.isLt, hi.2]⟩
            · intro u _; exact ZMod.natCast_zmod_val u
            · intro i _; ext; exact ZMod.val_natCast_of_lt i.isLt
      _ = r / 2 := card_range_filter_odd r
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
  · have hne : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hne, ite_false]
    have hcomp : #(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = 0) +
        #(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = 1) = r := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ u : ZMod r, ((if oddResidueBit r u = 0 then 1 else 0) +
            if oddResidueBit r u = 1 then 1 else 0)
          = ∑ _u : ZMod r, 1 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (oddResidueBit r u) with h0 | h1'
              · simp [h0]
              · simp [h1']
        _ = r := by simp [ZMod.card]
    rw [h1] at hcomp
    obtain ⟨k, rfl⟩ := hr
    omega
  · simp [h1]

private lemma fiber_bit_real_bounds {m r : ℕ} [NeZero r] (hr : Odd r) (hm : 1 ≤ m)
    (hrm : 4 * m + 3 ≤ r) (b : ZMod 2) :
    (1 - 1 / (2 * (m : ℝ))) * ((r : ℝ) / 2) ≤
        (#(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = b) : ℝ) ∧
      (#(Finset.univ.filter fun u : ZMod r ↦ oddResidueBit r u = b) : ℝ) ≤
        Real.exp (1 / (4 * (m : ℝ))) * ((r : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨k, rfl⟩ := hr
  have hk_ge : 2 * m + 1 ≤ k := by omega
  have hcard := card_filter_oddResidueBit_eq (2 * k + 1) ⟨k, rfl⟩ b
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at hcard
  have hlo : (k : ℝ) ≤ (#(Finset.univ.filter fun u : ZMod (2 * k + 1) ↦
      oddResidueBit (2 * k + 1) u = b) : ℝ) := by
    rw [hcard]; split_ifs <;> push_cast <;> linarith
  have hhi : (#(Finset.univ.filter fun u : ZMod (2 * k + 1) ↦
      oddResidueBit (2 * k + 1) u = b) : ℝ) ≤ (k : ℝ) + 1 := by
    rw [hcard]; split_ifs <;> push_cast <;> linarith
  have hk_real : (2 * (m : ℝ) + 1) ≤ k := by exact_mod_cast hk_ge
  refine ⟨?_, ?_⟩
  · have h1 : (1 - 1 / (2 * (m : ℝ))) * (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ (k : ℝ) := by
      push_cast; rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
      have hmul : (1 - 1 / (2 * (m : ℝ))) * (2 * (k : ℝ) + 1) =
          2 * (k : ℝ) + (2 * (m : ℝ) - 2 * (k : ℝ) - 1) / (2 * (m : ℝ)) := by field_simp; ring
      have hdiv_le : (2 * (m : ℝ) - 2 * (k : ℝ) - 1) / (2 * (m : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    linarith
  · have hexp_ge : 1 + 1 / (4 * (m : ℝ)) ≤ Real.exp (1 / (4 * (m : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (4 * (m : ℝ)))]
    have h1 : (k : ℝ) + 1 ≤ (1 + 1 / (4 * (m : ℝ))) * (((2 * k + 1 : ℕ) : ℝ) / 2) := by
      push_cast; rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2)]
      have hmul : (1 + 1 / (4 * (m : ℝ))) * (2 * (k : ℝ) + 1) =
          2 * (k : ℝ) + 1 + (2 * (k : ℝ) + 1) / (4 * (m : ℝ)) := by field_simp
      have hdiv_ge : 1 ≤ (2 * (k : ℝ) + 1) / (4 * (m : ℝ)) :=
        (one_le_div (by positivity)).mpr (by linarith)
      linarith
    have h2 : (1 + 1 / (4 * (m : ℝ))) * (((2 * k + 1 : ℕ) : ℝ) / 2) ≤
        Real.exp (1 / (4 * (m : ℝ))) * (((2 * k + 1 : ℕ) : ℝ) / 2) := by gcongr
    linarith

private lemma prod_fiber_bit_real_bounds {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ)
    (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    [∀ i, NeZero (p i)] (v : Fin m → ZMod 2) :
    (1 / 2 : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) ≤
        (#(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) = v) : ℝ) ∧
      (#(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) = v) : ℝ) ≤
        2 * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpi : (Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
      (fun i ↦ oddResidueBit (p i) (x i)) = v) =
      Fintype.piFinset fun i : Fin m ↦
        Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = v i := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
  refine ⟨?_, ?_⟩
  · have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hhalf_le : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hbase_nn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by linarith
    have hprod_ge : ∏ i : Fin m, ((1 - 1 / (2 * (m : ℝ))) * ((p i : ℝ) / 2)) ≤
        ∏ i : Fin m, (#(Finset.univ.filter fun u : ZMod (p i) ↦
          oddResidueBit (p i) u = v i) : ℝ) := by
      gcongr with i _
      exact (fiber_bit_real_bounds (hp i) hm (hpm i) (v i)).1
    have hprod_eq : ∏ i : Fin m, ((1 - 1 / (2 * (m : ℝ))) * ((p i : ℝ) / 2)) =
        (1 - 1 / (2 * (m : ℝ))) ^ m * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
      have h1 := one_add_mul_le_pow (a := -(1 / (2 * (m : ℝ)))) (by linarith) m
      have heq : 1 + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp; ring
      rw [sub_eq_add_neg]; linarith [h1, heq]
    have hmul : (1 / 2 : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) ≤
        (1 - 1 / (2 * (m : ℝ))) ^ m * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by gcongr
    linarith
  · have hprod_le : ∏ i : Fin m, (#(Finset.univ.filter fun u : ZMod (p i) ↦
        oddResidueBit (p i) u = v i) : ℝ) ≤
        ∏ i : Fin m, (Real.exp (1 / (4 * (m : ℝ))) * ((p i : ℝ) / 2)) := by
      gcongr with i _
      exact (fiber_bit_real_bounds (hp i) hm (hpm i) (v i)).2
    have hprod_eq : ∏ i : Fin m, (Real.exp (1 / (4 * (m : ℝ))) * ((p i : ℝ) / 2)) =
        Real.exp (1 / 4 : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 2; field_simp
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h1 : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at h1
      rw [le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h1; linarith
    have hmul : Real.exp (1 / 4 : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) ≤
        2 * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by gcongr
    linarith

private lemma card_preimage_oddVec_bounds {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ)
    (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    [∀ i, NeZero (p i)] (S : Finset (Fin m → ZMod 2)) :
    (1 / 2 : ℝ) * (#S : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) ≤
        (#(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) ∈ S) : ℝ) ∧
      (#(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) ∈ S) : ℝ) ≤
        2 * (#S : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
  let π : (∀ i : Fin m, ZMod (p i)) → (Fin m → ZMod 2) := fun x i ↦ oddResidueBit (p i) (x i)
  have hfib : #(Finset.univ.filter fun x ↦ π x ∈ S) =
      ∑ v ∈ S, #(Finset.univ.filter fun x ↦ π x = v) := by
    have heq : (Finset.univ.filter fun x ↦ π x ∈ S) =
        S.biUnion fun v ↦ Finset.univ.filter fun x ↦ π x = v := by
      ext x; simp [eq_comm]
    rw [heq, Finset.card_biUnion]
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hfib, Nat.cast_sum]
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) * (#S : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m)
        = ∑ _v ∈ S, (1 / 2 : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, (#(Finset.univ.filter fun x ↦ π x = v) : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ (prod_fiber_bit_real_bounds hm p hp hpm v).1
  · calc ∑ v ∈ S, (#(Finset.univ.filter fun x ↦ π x = v) : ℝ)
        ≤ ∑ _v ∈ S, 2 * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) :=
            Finset.sum_le_sum fun v _ ↦ (prod_fiber_bit_real_bounds hm p hp hpm v).2
      _ = 2 * (#S : ℝ) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma oddResidueBit_sub_one_of_eq_zero {r : ℕ} [NeZero r] (hr3 : 3 ≤ r)
    {u : ZMod r} (hu0 : oddResidueBit r u = 0) (hne : u ≠ 0) :
    oddResidueBit r (u - 1) = 1 := by
  have hu_even : ¬ Odd u.val := by
    dsimp [oddResidueBit] at hu0
    split_ifs at hu0 with h
    · exact absurd hu0 (by decide)
    · exact h
  have hu_pos : 0 < u.val := by
    by_contra h0
    exact hne (ZMod.val_injective r (by simpa using (by omega : u.val = 0)))
  have h1val : (1 : ZMod r).val = 1 := ZMod.val_one'' (by omega : r ≠ 1)
  have h1ne : (1 : ZMod r) ≠ 0 := by
    intro h; have := congrArg ZMod.val h; rw [h1val, ZMod.val_zero] at this; omega
  have hsub_val : (u - 1).val = u.val - 1 := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
    split_ifs with h1
    · exact absurd h1 h1ne
    · have hlt : u.val < r := u.val_lt
      rw [h1val]
      have heq : u.val + (r - 1) = (u.val - 1) + r := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  dsimp [oddResidueBit]
  split_ifs with hodd
  · rfl
  · exfalso; apply hodd; rw [hsub_val]
    rcases Nat.even_or_odd u.val with ⟨k, hk⟩ | hodd_u
    · rcases k with _ | k
      · omega
      · exact ⟨k, by omega⟩
    · exact absurd hodd_u hu_even

private def zmodCongr {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h; exact RingEquiv.refl _

private def piConsRingEquiv {m : ℕ} (p : Fin (m + 1) → ℕ) :
    ZMod (p 0) × (∀ i : Fin m, ZMod (p i.succ)) ≃+* (∀ i : Fin (m + 1), ZMod (p i)) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv x := by ext <;> simp
  right_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_mul' x y := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_add' x y := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma coprime_prod_fin (q : ℕ) :
    ∀ {m : ℕ} (p : Fin m → ℕ), (∀ i, Nat.Coprime q (p i)) → Nat.Coprime q (∏ i : Fin m, p i)
  | 0, _, _ => by simp
  | _ + 1, p, h => by
    rw [Fin.prod_univ_succ]
    exact (h 0).mul_right (coprime_prod_fin q (fun i ↦ p i.succ) fun i ↦ h i.succ)

private def zmodPiRingEquiv :
    ∀ {m : ℕ} (p : Fin m → ℕ), (∀ i, Nat.Prime (p i)) → Function.Injective p →
      ZMod (∏ i : Fin m, p i) ≃+* (∀ i : Fin m, ZMod (p i))
  | 0, p, _, _ =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ by
        have : Subsingleton (ZMod (∏ i : Fin 0, p i)) := by
          simp only [Finset.univ_eq_empty, Finset.prod_empty]; infer_instance
        exact Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      map_mul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
      map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
  | m + 1, p, hp, hinj => by
    have hcop : Nat.Coprime (p 0) (∏ i : Fin m, p i.succ) :=
      coprime_prod_fin (p 0) (fun i ↦ p i.succ) fun i ↦
        (Nat.coprime_primes (hp 0) (hp i.succ)).mpr (hinj.ne (Fin.succ_ne_zero i).symm)
    have hprod : ∏ i : Fin (m + 1), p i = p 0 * ∏ i : Fin m, p i.succ := Fin.prod_univ_succ p
    exact (zmodCongr hprod).trans
      ((ZMod.chineseRemainder hcop).trans
        ((RingEquiv.prodCongr (RingEquiv.refl _)
          (zmodPiRingEquiv (fun i ↦ p i.succ) (fun i ↦ hp i.succ)
            (fun i j h ↦ Fin.succ_injective _ (hinj h)))).trans
          (piConsRingEquiv p)))

private def zmodProdPiRingEquiv (q : ℕ) {m : ℕ} (p : Fin m → ℕ)
    (hq : Nat.Prime q) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hqp : ∀ i, q ≠ p i) :
    ZMod (q * ∏ i : Fin m, p i) ≃+* ZMod q × (∀ i : Fin m, ZMod (p i)) := by
  have hcop : Nat.Coprime q (∏ i : Fin m, p i) :=
    coprime_prod_fin q p fun i ↦ (Nat.coprime_primes hq (hp i)).mpr (hqp i)
  exact (ZMod.chineseRemainder hcop).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (zmodPiRingEquiv p hp hinj))


end Helpers

/-! ### Private Product-Cyclic Construction and Sumset Analysis -/

section CyclicProduct

private noncomputable def cyclicA₀ {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)] (θ : ℝ) :
    Finset (∀ i : Fin m, ZMod (p i)) :=
  Finset.univ.filter fun x ↦
    ZMod.hammingWeight (fun i ↦ oddResidueBit (p i) (x i)) ≤
      ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊

private noncomputable def cyclicB₀ {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)] (θ : ℝ) :
    Finset (∀ i : Fin m, ZMod (p i)) :=
  Finset.univ.filter fun y ↦
    #{i : Fin m | y i ≠ 0} ≤ ⌊θ * Real.sqrt m⌋₊ ∧
      ∀ i : Fin m, y i ∈ ({-1, 0, 1} : Finset (ZMod (p i)))

private noncomputable def cyclicProdSet (q : ℕ) {m : ℕ} (p : Fin m → ℕ) [NeZero q]
    [∀ i, NeZero (p i)] (θ : ℝ) : Finset (ZMod q × ∀ i : Fin m, ZMod (p i)) :=
  ({(0 : ZMod q)} ×ˢ cyclicA₀ p θ) ∪
    ((Finset.univ.erase (0 : ZMod q)) ×ˢ cyclicB₀ p θ)

private lemma cyclicProdSet_nonempty (q : ℕ) {m : ℕ} (p : Fin m → ℕ) [NeZero q]
    [∀ i, NeZero (p i)] (θ : ℝ) : (cyclicProdSet q p θ).Nonempty := by
  refine ⟨(0, 0), Finset.mem_union_left _ (Finset.mem_product.mpr ?_)⟩
  refine ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h0 : (fun i : Fin m ↦ oddResidueBit (p i) ((0 : ∀ i : Fin m, ZMod (p i)) i)) = 0 := by
    ext i; simp [oddResidueBit_zero]
  rw [h0, ZMod.hammingWeight_zero]
  exact Nat.zero_le _

private lemma cyclicProdSet_card_lb {q m : ℕ} (p : Fin m → ℕ) [NeZero q] [∀ i, NeZero (p i)]
    (hm : 1 ≤ m) (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    {θ c_A : ℝ}
    (hA : c_A * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ)) :
    (c_A / (2 * (q : ℝ))) * ((q : ℝ) * ∏ i : Fin m, (p i : ℝ)) ≤
      (#(cyclicProdSet q p θ) : ℝ) := by
  have hsub : cyclicA₀ p θ ⊆ (cyclicProdSet q p θ).image Prod.snd := by
    intro x hx
    exact Finset.mem_image.mpr ⟨(0, x), Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx⟩), rfl⟩
  have hcard1 : #(cyclicA₀ p θ) ≤ #(cyclicProdSet q p θ) :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpre : cyclicA₀ p θ = Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
      (fun i ↦ oddResidueBit (p i) (x i)) ∈
        ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ := by
    ext x; simp [cyclicA₀]
  have hfib := (card_preimage_oddVec_bounds hm p hp hpm
    (ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊)).1
  rw [← hpre, ZMod.card_hammingBall, Nat.cast_sum] at hfib
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hcast1 : (#(cyclicA₀ p θ) : ℝ) ≤ (#(cyclicProdSet q p θ) : ℝ) := by exact_mod_cast hcard1
  calc (c_A / (2 * (q : ℝ))) * ((q : ℝ) * ∏ i : Fin m, (p i : ℝ))
      = (1 / 2 : ℝ) * (c_A * (2 : ℝ) ^ m) * ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by
          field_simp
    _ ≤ (1 / 2 : ℝ) *
          (∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ)) *
          ((∏ i : Fin m, (p i : ℝ)) / (2 : ℝ) ^ m) := by gcongr
    _ ≤ (#(cyclicA₀ p θ) : ℝ) := hfib
    _ ≤ (#(cyclicProdSet q p θ) : ℝ) := hcast1

private lemma cyclicProdSet_doubling {q m : ℕ} (p : Fin m → ℕ) [NeZero q] [∀ i, NeZero (p i)]
    {θ c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam : 1 / c₀ + 1 ≤ lam)
    (hlb : c₀ * ((q : ℝ) * ∏ i : Fin m, (p i : ℝ)) ≤ (#(cyclicProdSet q p θ) : ℝ)) :
    (#(cyclicProdSet q p θ + cyclicProdSet q p θ) : ℝ) ≤
      lam * (#(cyclicProdSet q p θ) : ℝ) := by
  have hsum_le : (#(cyclicProdSet q p θ + cyclicProdSet q p θ) : ℝ) ≤
      (q : ℝ) * ∏ i : Fin m, (p i : ℝ) := by
    have hcard_le : #(cyclicProdSet q p θ + cyclicProdSet q p θ) ≤
        Fintype.card (ZMod q × ∀ i : Fin m, ZMod (p i)) := Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_pi, ZMod.card] at hcard_le
    simp only [ZMod.card] at hcard_le
    exact_mod_cast hcard_le
  have h1 : (q : ℝ) * ∏ i : Fin m, (p i : ℝ) ≤ (1 / c₀) * (#(cyclicProdSet q p θ) : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact hlb
  have hpos : 0 ≤ (#(cyclicProdSet q p θ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private def cyclicFiberEmbed {m : ℕ} (p : Fin m → ℕ)
    (r : ∀ i : Fin m, ZMod (p i)) (v : Fin m → ZMod 2) (i : Fin m) : ZMod (p i) :=
  if v i = 1 then r i - 1 else r i

private lemma oddResidue_cyclicFiberEmbed {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    (hp3 : ∀ i, 3 ≤ p i)
    {r : ∀ i : Fin m, ZMod (p i)} (hr : ∀ i, oddResidueBit (p i) (r i) = 0 ∧ r i ≠ 0)
    (v : Fin m → ZMod 2) :
    (fun i ↦ oddResidueBit (p i) (cyclicFiberEmbed p r v i)) = v := by
  ext i
  dsimp [cyclicFiberEmbed]
  split_ifs with hv1
  · rw [hv1]
    exact oddResidueBit_sub_one_of_eq_zero (hp3 i) (hr i).1 (hr i).2
  · rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (v i) with hv0 | hv1'
    · rw [hv0]; exact (hr i).1
    · exact absurd hv1' hv1

private lemma recover_fiber_of_cyclicFiberEmbed {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    (hp3 : ∀ i, 3 ≤ p i)
    {r : ∀ i : Fin m, ZMod (p i)} (hr : ∀ i, oddResidueBit (p i) (r i) = 0 ∧ r i ≠ 0)
    (v : Fin m → ZMod 2) (i : Fin m) :
    (if oddResidueBit (p i) (cyclicFiberEmbed p r v i) = 1 then
      cyclicFiberEmbed p r v i + 1 else cyclicFiberEmbed p r v i) = r i := by
  have hbit := congrFun (oddResidue_cyclicFiberEmbed p hp3 hr v) i
  rw [hbit]
  dsimp [cyclicFiberEmbed]
  split_ifs
  · exact sub_add_cancel _ _
  · rfl

private lemma cyclicFiberEmbed_add_hammingBall_sub {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    (r : ∀ i : Fin m, ZMod (p i)) (V : Finset (Fin m → ZMod 2)) (θ : ℝ) :
    (V + ZMod.hammingBall m ⌊θ * Real.sqrt m⌋₊).image (cyclicFiberEmbed p r) ⊆
      V.image (cyclicFiberEmbed p r) + cyclicB₀ p θ := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_add.mp hu
  rw [ZMod.mem_hammingBall_iff] at hw
  let y : ∀ i : Fin m, ZMod (p i) := fun i ↦ if w i = 0 then 0 else if v i = 0 then -1 else 1
  have hy_mem : y ∈ cyclicB₀ p θ := by
    rw [cyclicB₀, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun i : Fin m ↦ y i ≠ 0) ⊆
          Finset.univ.filter (fun i : Fin m ↦ w i = 1) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hw_ne : w i ≠ 0 := by intro hw0; simp [y, hw0] at hi
        rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (w i) with h0 | h1
        · exact absurd h0 hw_ne
        · exact h1
      exact (Finset.card_le_card hsub).trans hw
    · intro i
      dsimp [y]
      split_ifs <;> simp
  refine Finset.mem_add.mpr ⟨cyclicFiberEmbed p r v, Finset.mem_image_of_mem _ hv, y, hy_mem, ?_⟩
  ext i
  simp only [Pi.add_apply, cyclicFiberEmbed, y]
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (v i) with hv0 | hv1 <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (w i) with hw0 | hw1 <;>
    simp [*, sub_eq_add_neg]

private lemma cyclicB₀_subset_cyclicA₀ {m : ℕ} (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    {θ : ℝ} (h16θ : 16 * θ * Real.sqrt m ≤ m) :
    cyclicB₀ p θ ⊆ cyclicA₀ p θ := by
  intro y hy
  obtain ⟨_, hyw, _⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact ((hammingWeight_oddResidue_le_support p y).trans hyw).trans (Nat.floor_mono (by nlinarith))

private lemma cyclicProdSet_expansion_lb {q m : ℕ} (p : Fin m → ℕ) [NeZero q]
    [∀ i, NeZero (p i)] (hm : 36 ≤ m) (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    {θ c_H c_gap : ℝ} (_hθ : 0 ≤ θ) (h16θ : 16 * θ * Real.sqrt m ≤ m)
    (_hc_H : 0 < c_H) (hc_gap : 0 < c_gap)
    (hHarper : c_H * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ))
    (hGap : c_gap * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.Ioc ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
        ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊, (m.choose j : ℝ))
    {A' : Finset (ZMod q × ∀ i : Fin m, ZMod (p i))} (hA'_sub : A' ⊆ cyclicProdSet q p θ)
    (hA'_size : (1 - c_gap / (8 * (q : ℝ))) * (#(cyclicProdSet q p θ) : ℝ) ≤ (#A' : ℝ)) :
    (c_H / 4) * ((q : ℝ) * ∏ i : Fin m, (p i : ℝ)) ≤ (#(A' + cyclicProdSet q p θ) : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hp3 : ∀ i, 3 ≤ p i := fun i ↦ by have := hpm i; omega
  let N_prod : ℝ := ∏ i : Fin m, (p i : ℝ)
  have hN_pos : 0 < N_prod := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (NeZero.pos (p i))
  let rA : ℕ := ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊
  let rA1 : ℕ := ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
  let rB : ℕ := ⌊θ * Real.sqrt m⌋₊
  have hB₀_sub_A₀ : cyclicB₀ p θ ⊆ cyclicA₀ p θ := cyclicB₀_subset_cyclicA₀ p h16θ
  have hA_ub : (#(cyclicProdSet q p θ) : ℝ) ≤ (q : ℝ) * N_prod := by
    have hcard_le : #(cyclicProdSet q p θ) ≤ Fintype.card (ZMod q × ∀ i : Fin m, ZMod (p i)) :=
      Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_pi, ZMod.card] at hcard_le
    simp only [ZMod.card] at hcard_le
    have hcast : (#(cyclicProdSet q p θ) : ℝ) ≤ ((q * ∏ i : Fin m, p i : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    simpa [N_prod] using hcast
  let A'₀ : Finset (∀ i : Fin m, ZMod (p i)) :=
    (cyclicA₀ p θ).filter fun x ↦ ((0 : ZMod q), x) ∈ A'
  let Fibers : Finset (∀ i : Fin m, ZMod (p i)) :=
    Fintype.piFinset fun i : Fin m ↦
      Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = 0 ∧ u ≠ 0
  have hFibers_lb : (1 / 2 : ℝ) * (N_prod / (2 : ℝ) ^ m) ≤ (#Fibers : ℝ) := by
    have hcard_eq : #Fibers =
        #(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) = 1) := by
      have hpi1 : (Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) = 1) =
          Fintype.piFinset fun i : Fin m ↦
            Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = 1 := by
        ext x; simp [Fintype.mem_piFinset, funext_iff]
      rw [hpi1, Fintype.card_piFinset, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have heq : (Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = 0 ∧ u ≠ 0) =
          (Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = 0).erase 0 := by
        ext u; simp [and_comm]
      have h0 := card_filter_oddResidueBit_eq (p i) (hp i) 0
      have h1 := card_filter_oddResidueBit_eq (p i) (hp i) 1
      have h0mem : (0 : ZMod (p i)) ∈
          Finset.univ.filter fun u : ZMod (p i) ↦ oddResidueBit (p i) u = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddResidueBit_zero (p i)⟩
      rw [heq, Finset.card_erase_of_mem h0mem, h0, h1]
      simp
    have hcast : (#Fibers : ℝ) =
        (#(Finset.univ.filter fun x : ∀ i : Fin m, ZMod (p i) ↦
          (fun i ↦ oddResidueBit (p i) (x i)) = 1) : ℝ) := by exact_mod_cast hcard_eq
    rw [hcast]
    exact (prod_fiber_bit_real_bounds hm1 p hp hpm 1).1
  have hfib_inj : ∀ r₁ ∈ Fibers, ∀ r₂ ∈ Fibers, ∀ v₁ v₂ : Fin m → ZMod 2,
      cyclicFiberEmbed p r₁ v₁ = cyclicFiberEmbed p r₂ v₂ → r₁ = r₂ ∧ v₁ = v₂ := by
    intro r₁ hr₁ r₂ hr₂ v₁ v₂ heq
    have hr₁' : ∀ i, oddResidueBit (p i) (r₁ i) = 0 ∧ r₁ i ≠ 0 := fun i ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr₁ i)).2
    have hr₂' : ∀ i, oddResidueBit (p i) (r₂ i) = 0 ∧ r₂ i ≠ 0 := fun i ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr₂ i)).2
    have hr_eq : r₁ = r₂ := by
      ext i
      rw [← recover_fiber_of_cyclicFiberEmbed p hp3 hr₁' v₁ i,
        ← recover_fiber_of_cyclicFiberEmbed p hp3 hr₂' v₂ i, congrFun heq i]
    subst hr_eq
    have hv_eq : v₁ = v₂ := by
      rw [← oddResidue_cyclicFiberEmbed p hp3 hr₁' v₁,
        ← oddResidue_cyclicFiberEmbed p hp3 hr₁' v₂, heq]
    exact ⟨rfl, hv_eq⟩
  let B_all := ZMod.hammingBall m rA
  let V_of (r : ∀ i : Fin m, ZMod (p i)) : Finset (Fin m → ZMod 2) :=
    B_all.filter fun v ↦ cyclicFiberEmbed p r v ∈ A'₀
  let BadFibers : Finset (∀ i : Fin m, ZMod (p i)) :=
    Fibers.filter fun r ↦ c_gap * (2 : ℝ) ^ m ≤ (#(B_all \ V_of r) : ℝ)
  have hBad_card : (#BadFibers : ℝ) ≤ (1 / 4 : ℝ) * (#Fibers : ℝ) := by
    have hA₀_sdiff : #(cyclicA₀ p θ \ A'₀) ≤ #(cyclicProdSet q p θ \ A') := by
      refine Finset.card_le_card_of_injOn (fun x ↦ ((0 : ZMod q), x))
        (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx.1⟩),
        fun hmem ↦ hx.2 ⟨hx.1, hmem⟩⟩
    have hdisj_bad : (BadFibers : Set (∀ i : Fin m, ZMod (p i))).PairwiseDisjoint
        fun r ↦ (B_all \ V_of r).image (cyclicFiberEmbed p r) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hfib_inj r₁ (Finset.mem_filter.mp hr₁).1 r₂
        (Finset.mem_filter.mp hr₂).1 v₁ v₂ heq.symm).1
    have hsub_sdiff : BadFibers.biUnion (fun r ↦ (B_all \ V_of r).image (cyclicFiberEmbed p r)) ⊆
        cyclicA₀ p θ \ A'₀ := by
      intro x hx
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxr
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv
      have hr' : ∀ i, oddResidueBit (p i) (r i) = 0 ∧ r i ≠ 0 := fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 i)).2
      have hmemA₀ : cyclicFiberEmbed p r v ∈ cyclicA₀ p θ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ZMod.hammingWeight (fun i ↦ oddResidueBit (p i) (cyclicFiberEmbed p r v i)) ≤ rA
        rw [oddResidue_cyclicFiberEmbed p hp3 hr' v]
        exact ZMod.mem_hammingBall_iff.mp hv.1
      exact Finset.mem_sdiff.mpr ⟨hmemA₀, fun hmem ↦ hv.2 ⟨hv.1, hmem⟩⟩
    have hsum_bad : ∑ r ∈ BadFibers, #(B_all \ V_of r) ≤ #(cyclicProdSet q p θ \ A') := by
      calc ∑ r ∈ BadFibers, #(B_all \ V_of r)
          = ∑ r ∈ BadFibers, #((B_all \ V_of r).image (cyclicFiberEmbed p r)) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [Finset.card_image_of_injOn fun v₁ _ v₂ _ h ↦
                (hfib_inj r (Finset.mem_filter.mp hr).1 r
                  (Finset.mem_filter.mp hr).1 v₁ v₂ h).2]
        _ = #(BadFibers.biUnion fun r ↦ (B_all \ V_of r).image (cyclicFiberEmbed p r)) :=
              (Finset.card_biUnion hdisj_bad).symm
        _ ≤ #(cyclicA₀ p θ \ A'₀) := Finset.card_le_card hsub_sdiff
        _ ≤ #(cyclicProdSet q p θ \ A') := hA₀_sdiff
    have hsum_real : (#BadFibers : ℝ) * (c_gap * (2 : ℝ) ^ m) ≤
        (#(cyclicProdSet q p θ \ A') : ℝ) := by
      calc (#BadFibers : ℝ) * (c_gap * (2 : ℝ) ^ m)
          = ∑ _r ∈ BadFibers, (c_gap * (2 : ℝ) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ BadFibers, (#(B_all \ V_of r) : ℝ) :=
              Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2
        _ ≤ (#(cyclicProdSet q p θ \ A') : ℝ) := by exact_mod_cast hsum_bad
    have hsub_A' : (#(cyclicProdSet q p θ \ A') : ℝ) ≤
        (c_gap / (8 * (q : ℝ))) * (#(cyclicProdSet q p θ) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hA'_sub, Nat.cast_sub (Finset.card_le_card hA'_sub)]
      linarith
    have hmul_bad : (#BadFibers : ℝ) * (c_gap * (2 : ℝ) ^ m) ≤
        (1 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) * (c_gap * (2 : ℝ) ^ m) := by
      calc (#BadFibers : ℝ) * (c_gap * (2 : ℝ) ^ m)
          ≤ (#(cyclicProdSet q p θ \ A') : ℝ) := hsum_real
        _ ≤ (c_gap / (8 * (q : ℝ))) * (#(cyclicProdSet q p θ) : ℝ) := hsub_A'
        _ ≤ (c_gap / (8 * (q : ℝ))) * ((q : ℝ) * N_prod) := by gcongr
        _ = (1 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) * (c_gap * (2 : ℝ) ^ m) := by field_simp
    have hbad_le : (#BadFibers : ℝ) ≤ (1 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) :=
      le_of_mul_le_mul_right hmul_bad (by positivity)
    linarith
  let GoodFibers := Fibers \ BadFibers
  have hGood_lb : (3 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) ≤ (#GoodFibers : ℝ) := by
    have h1 : (#GoodFibers : ℝ) = (#Fibers : ℝ) - (#BadFibers : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Nat.cast_sub (Finset.card_filter_le _ _)]
    linarith
  have hGood_harper : ∀ r ∈ GoodFibers,
      c_H * (2 : ℝ) ^ m ≤
        (#((V_of r + ZMod.hammingBall m rB).image (cyclicFiberEmbed p r)) : ℝ) := by
    intro r hr
    obtain ⟨hrFib, hrNotBad⟩ := Finset.mem_sdiff.mp hr
    have hnot : ¬ c_gap * (2 : ℝ) ^ m ≤ (#(B_all \ V_of r) : ℝ) := fun h ↦
      hrNotBad (Finset.mem_filter.mpr ⟨hrFib, h⟩)
    push Not at hnot
    have hrA1_le_rA : rA1 ≤ rA := Nat.floor_mono (by nlinarith [Real.sqrt_nonneg m])
    have hsplit_sum : (∑ j ∈ Finset.range (rA1 + 1), (m.choose j : ℝ)) +
        (∑ j ∈ Finset.Ioc rA1 rA, (m.choose j : ℝ)) = (#B_all : ℝ) := by
      dsimp [B_all]
      rw [ZMod.card_hammingBall, Nat.cast_sum]
      have hIoc : Finset.Ioc rA1 rA = Finset.Ico (rA1 + 1) (rA + 1) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hIoc, Finset.sum_range_add_sum_Ico _ (by omega : rA1 + 1 ≤ rA + 1)]
    have hV_sub : V_of r ⊆ B_all := Finset.filter_subset _ _
    have hsub_V : (#B_all : ℝ) - (#(B_all \ V_of r) : ℝ) ≤ (#(V_of r) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hV_sub, Nat.cast_sub (Finset.card_le_card hV_sub)]
      linarith
    have hV_lb : ∑ j ∈ Finset.range (rA1 + 1), m.choose j ≤ #(V_of r) := by
      exact_mod_cast (by linarith :
        (∑ j ∈ Finset.range (rA1 + 1), (m.choose j : ℝ)) ≤ (#(V_of r) : ℝ))
    have h1 := ZMod.sum_choose_add_le_card_add_hammingBall (k := rB) (V_of r) hV_lb
    have hrad : ⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ ≤ rA1 + rB := by
      refine Nat.floor_le_of_le ?_
      have hrA1_gt : (m : ℝ) / 2 - (θ + 1) * Real.sqrt m - 1 < rA1 := Nat.sub_one_lt_floor _
      have hrB_gt : θ * Real.sqrt m - 1 < rB := Nat.sub_one_lt_floor _
      have hring : (θ + 1) * Real.sqrt m = θ * Real.sqrt m + Real.sqrt m := by ring
      have hsqrt6 : 6 ≤ Real.sqrt m := by
        have hm36 : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt (Nat.cast_nonneg m)]
      push_cast; linarith
    have h2 : ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), m.choose j ≤
        ∑ j ∈ Finset.range (rA1 + rB + 1), m.choose j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrad))
    rw [Finset.card_image_of_injOn fun v₁ _ v₂ _ h ↦ (hfib_inj r hrFib r hrFib v₁ v₂ h).2]
    exact hHarper.trans (by exact_mod_cast h2.trans h1)
  have hA'₀_B₀_lb : (c_H / 4) * N_prod ≤ (#(A'₀ + cyclicB₀ p θ) : ℝ) := by
    have hdisj_good : (GoodFibers : Set (∀ i : Fin m, ZMod (p i))).PairwiseDisjoint
        fun r ↦ (V_of r + ZMod.hammingBall m rB).image (cyclicFiberEmbed p r) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hfib_inj r₁ (Finset.mem_sdiff.mp hr₁).1 r₂
        (Finset.mem_sdiff.mp hr₂).1 v₁ v₂ heq.symm).1
    have hsub_sum : GoodFibers.biUnion
        (fun r ↦ (V_of r + ZMod.hammingBall m rB).image (cyclicFiberEmbed p r)) ⊆
        A'₀ + cyclicB₀ p θ := by
      intro x hx
      obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_add.mp
        (cyclicFiberEmbed_add_hammingBall_sub p r (V_of r) θ hxr)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.add_mem_add (Finset.mem_filter.mp hv).2 hb
    have hcard_sum : ∑ r ∈ GoodFibers,
        #((V_of r + ZMod.hammingBall m rB).image (cyclicFiberEmbed p r)) ≤
          #(A'₀ + cyclicB₀ p θ) := by
      rw [← Finset.card_biUnion hdisj_good]
      exact Finset.card_le_card hsub_sum
    calc (c_H / 4) * N_prod
        ≤ (3 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) * (c_H * (2 : ℝ) ^ m) := by
            have heq : (3 / 8 : ℝ) * (N_prod / (2 : ℝ) ^ m) * (c_H * (2 : ℝ) ^ m) =
                (3 / 8 : ℝ) * c_H * N_prod := by field_simp
            rw [heq]; nlinarith
      _ ≤ (#GoodFibers : ℝ) * (c_H * (2 : ℝ) ^ m) := by gcongr
      _ = ∑ _r ∈ GoodFibers, (c_H * (2 : ℝ) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ GoodFibers,
            (#((V_of r + ZMod.hammingBall m rB).image (cyclicFiberEmbed p r)) : ℝ) :=
            Finset.sum_le_sum hGood_harper
      _ ≤ (#(A'₀ + cyclicB₀ p θ) : ℝ) := by exact_mod_cast hcard_sum
  have hprod_in_sum : (Finset.univ : Finset (ZMod q)) ×ˢ (A'₀ + cyclicB₀ p θ) ⊆
      A' + cyclicProdSet q p θ := by
    intro z hz
    rw [Finset.mem_product] at hz
    obtain ⟨x₂, hx₂, b₂, hb₂, hz2⟩ := Finset.mem_add.mp hz.2
    have hx_mem : ((0 : ZMod q), x₂) ∈ A' := (Finset.mem_filter.mp hx₂).2
    by_cases hz1 : z.1 = 0
    · refine Finset.mem_add.mpr ⟨((0 : ZMod q), x₂), hx_mem,
        ((0 : ZMod q), b₂), Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hB₀_sub_A₀ hb₂⟩), ?_⟩
      ext <;> simp [hz1, hz2]
    · refine Finset.mem_add.mpr ⟨((0 : ZMod q), x₂), hx_mem,
        (z.1, b₂), Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ _⟩, hb₂⟩), ?_⟩
      ext <;> simp [hz2]
  have hcard_prod : q * #(A'₀ + cyclicB₀ p θ) ≤ #(A' + cyclicProdSet q p θ) := by
    calc q * #(A'₀ + cyclicB₀ p θ)
        = #((Finset.univ : Finset (ZMod q)) ×ˢ (A'₀ + cyclicB₀ p θ)) := by
            rw [Finset.card_product, Finset.card_univ, ZMod.card]
      _ ≤ #(A' + cyclicProdSet q p θ) := Finset.card_le_card hprod_in_sum
  calc (c_H / 4) * ((q : ℝ) * N_prod)
      = (q : ℝ) * ((c_H / 4) * N_prod) := by ring
    _ ≤ (q : ℝ) * (#(A'₀ + cyclicB₀ p θ) : ℝ) := by gcongr
    _ ≤ (#(A' + cyclicProdSet q p θ) : ℝ) := by exact_mod_cast hcard_prod

private lemma cyclicProdSet_perturbation_ub {q m s : ℕ} (p : Fin m → ℕ) [NeZero q]
    [∀ i, NeZero (p i)] (hm : 36 ≤ m) (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    {θ δ c_chern : ℝ} (hθ : 0 ≤ θ) (hδ_nn : 0 ≤ δ) (hδ_hi : δ < θ / 3)
    (h16θ : 16 * θ * Real.sqrt m ≤ m)
    (hc_chern : 0 < c_chern) (hc_chern_le : c_chern * θ * Real.sqrt m ≤ (1 / 32 : ℝ) * (m : ℝ))
    (hChern : ∀ (x : Fin m → ZMod 2), (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
      (#(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
          (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
          (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m))
    {A' A_s : Finset (ZMod q × ∀ i : Fin m, ZMod (p i))}
    (hA'_sub : A' ⊆ cyclicProdSet q p θ) (hAs_sub : A_s ⊆ cyclicProdSet q p θ)
    (hAs_size : #A_s ≤ s) :
    (#(A' + A_s) : ℝ) ≤
      (∏ i : Fin m, (p i : ℝ)) +
        (q : ℝ) * (2 * (∏ i : Fin m, (p i : ℝ)) * Real.exp (-δ ^ 2 / 2) +
          4 * (s : ℝ) * (∏ i : Fin m, (p i : ℝ)) *
            (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by
  have hm1 : 1 ≤ m := by omega
  have hm_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hrpow_pos : 0 < (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) :=
    Real.rpow_pos_of_pos (by positivity) _
  let N_prod : ℝ := ∏ i : Fin m, (p i : ℝ)
  have hN_pos : 0 < N_prod := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (NeZero.pos (p i))
  let π : (∀ i : Fin m, ZMod (p i)) → (Fin m → ZMod 2) := fun x i ↦ oddResidueBit (p i) (x i)
  let rA : ℕ := ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊
  let rB : ℕ := ⌊θ * Real.sqrt m⌋₊
  let rAnn : ℕ := ⌊(m : ℝ) / 2 - δ * Real.sqrt m⌋₊
  have hB₀_sub_A₀ : cyclicB₀ p θ ⊆ cyclicA₀ p θ := cyclicB₀_subset_cyclicA₀ p h16θ
  let B'₀ : Finset (∀ i : Fin m, ZMod (p i)) :=
    (cyclicB₀ p θ).filter fun y₂ ↦ ∃ y₁ : ZMod q, y₁ ≠ 0 ∧ (y₁, y₂) ∈ A_s
  let A_s0 : Finset (∀ i : Fin m, ZMod (p i)) :=
    (cyclicA₀ p θ).filter fun y₂ ↦ ((0 : ZMod q), y₂) ∈ A_s
  have hB'₀_card : #B'₀ ≤ s := by
    refine (Finset.card_le_card_of_injOn
      (fun y₂ ↦ if h : ∃ y₁ : ZMod q, y₁ ≠ 0 ∧ (y₁, y₂) ∈ A_s then (h.choose, y₂) else (0, y₂))
      (fun y₂ hy₂ ↦ ?_)
      (fun _ _ _ _ h ↦ by dsimp only at h; split_ifs at h <;> exact congrArg Prod.snd h)).trans
      hAs_size
    dsimp only; obtain ⟨_, h⟩ := Finset.mem_filter.mp hy₂; split_ifs; exact h.choose_spec.2
  have hAs0_card : #A_s0 ≤ s :=
    (Finset.card_le_card_of_injOn (fun y₂ ↦ ((0 : ZMod q), y₂))
      (fun _ hy₂ ↦ (Finset.mem_filter.mp hy₂).2) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)).trans
      hAs_size
  let SmallBall : Finset (∀ i : Fin m, ZMod (p i)) :=
    Finset.univ.filter fun y ↦ ZMod.hammingWeight (π y) ≤ rAnn
  let Ann : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v ↦
    (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight v : ℝ) ∧
    (ZMod.hammingWeight v : ℝ) ≤ (m : ℝ) / 2
  let GoodHad (b : ∀ i : Fin m, ZMod (p i)) (y : ∀ i : Fin m, ZMod (p i)) : Prop :=
    π y ∈ Ann ∧ (θ - δ) * Real.sqrt m ≤
      (ZMod.hammingWeight (hadamardProd (fun i ↦ if b i ≠ 0 then 1 else 0) (π y)) : ℝ)
  have hB₀_add_B₀ : cyclicB₀ p θ + cyclicB₀ p θ ⊆ SmallBall := by
    intro z hz
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨_, hw1, _⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨_, hw2, _⟩ := Finset.mem_filter.mp hy₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsupp_sub : Finset.univ.filter (fun i : Fin m ↦ (y₁ + y₂) i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin m ↦ y₁ i ≠ 0) ∪
          Finset.univ.filter (fun i : Fin m ↦ y₂ i ≠ 0) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : y₁ i = 0
      · right; refine ⟨Finset.mem_univ _, fun h2 ↦ hi.2 ?_⟩; simp [h1, h2]
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
    have hcard_le : #{i : Fin m | (y₁ + y₂) i ≠ 0} ≤ rB + rB :=
      ((Finset.card_le_card hsupp_sub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add hw1 hw2)
    refine ((hammingWeight_oddResidue_le_support p (y₁ + y₂)).trans hcard_le).trans
      (Nat.le_floor ?_)
    have hrB1 : (rB : ℝ) ≤ θ * Real.sqrt m := Nat.floor_le (by positivity)
    have hδ_mul : δ * Real.sqrt m ≤ (θ / 3) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right hδ_hi.le hsqrt_pos.le
    push_cast; nlinarith
  have hA₀_add_B'₀_sub : cyclicA₀ p θ + B'₀ ⊆ SmallBall ∪
      B'₀.biUnion fun b ↦ Finset.univ.filter (GoodHad b) := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    have ha_w : ZMod.hammingWeight (π a) ≤ rA := (Finset.mem_filter.mp ha).2
    by_cases hy_ann : (ZMod.hammingWeight (π (a + b)) : ℝ) < (m : ℝ) / 2 - δ * Real.sqrt m
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor hy_ann.le⟩)
    · push Not at hy_ann
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩)
      rw [Finset.mem_filter]
      let ub : Fin m → ZMod 2 := fun i ↦ if b i ≠ 0 then 1 else 0
      have ha_real : (ZMod.hammingWeight (π a) : ℝ) ≤ (m : ℝ) / 2 - θ * Real.sqrt m :=
        (Nat.cast_le.mpr ha_w).trans (Nat.floor_le (by nlinarith))
      have hb_w : #{i : Fin m | b i ≠ 0} ≤ rB :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
      have hub_real : (ZMod.hammingWeight ub : ℝ) ≤ θ * Real.sqrt m := by
        have h1 : ZMod.hammingWeight ub = #{i : Fin m | b i ≠ 0} := by
          rw [ZMod.hammingWeight_def]; congr 1; ext i; simp [ub]
        rw [h1]; exact (Nat.cast_le.mpr hb_w).trans (Nat.floor_le (by positivity))
      have hweight_diff : ZMod.hammingWeight (π (a + b)) ≤
          ZMod.hammingWeight (π a) + ZMod.hammingWeight (hadamardProd ub (π (a + b))) := by
        simp only [ZMod.hammingWeight_def, Finset.card_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hbi : b i = 0
        · simp [π, ub, hbi]
        · simp only [ub, hbi, ne_eq, not_false_eq_true, ↓reduceIte, hadamardProd_apply, one_mul]
          split_ifs <;> omega
      have hcast_diff : (ZMod.hammingWeight (π (a + b)) : ℝ) ≤
          (ZMod.hammingWeight (π a) : ℝ) +
          (ZMod.hammingWeight (hadamardProd ub (π (a + b))) : ℝ) := by exact_mod_cast hweight_diff
      have hsub_mul : (θ - δ) * Real.sqrt m = θ * Real.sqrt m - δ * Real.sqrt m :=
        sub_mul θ δ (Real.sqrt m)
      have hhad_ge : (θ - δ) * Real.sqrt m ≤
          (ZMod.hammingWeight (hadamardProd ub (π (a + b))) : ℝ) := by linarith
      have hhad_le : (ZMod.hammingWeight (hadamardProd ub (π (a + b))) : ℝ) ≤
          (ZMod.hammingWeight ub : ℝ) := by
        refine Nat.cast_le.mpr ?_
        rw [ZMod.hammingWeight_def, ZMod.hammingWeight_def]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadamardProd_apply] at hi ⊢
        rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (ub i) with h0 | h1
        · simp [h0] at hi
        · exact h1
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ann, ?_⟩, hhad_ge⟩
      linarith
  have hSmallBall_ub : (#SmallBall : ℝ) ≤ 2 * N_prod * Real.exp (-δ ^ 2 / 2) := by
    have hpre : SmallBall = Finset.univ.filter fun y ↦ π y ∈ ZMod.hammingBall m rAnn := by
      ext y; simp [SmallBall, rAnn]
    have hfib := (card_preimage_oddVec_bounds hm1 p hp hpm (ZMod.hammingBall m rAnn)).2
    rw [← hpre, ZMod.card_hammingBall, Nat.cast_sum] at hfib
    have hrAnn_le : (rAnn : ℝ) ≤ (m : ℝ) / 2 - δ * Real.sqrt m :=
      Nat.floor_le (by nlinarith [Real.sqrt_nonneg m])
    have htail : ∑ j ∈ Finset.range (rAnn + 1), (m.choose j : ℝ) ≤
        (2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2) := by
      calc ∑ j ∈ Finset.range (rAnn + 1), (m.choose j : ℝ)
          ≤ (2 : ℝ) ^ m * Real.exp (-(δ * Real.sqrt m) ^ 2 / (2 * (m : ℝ))) :=
              Nat.sum_choose_le_two_pow_mul_exp hm_nat (by positivity) hrAnn_le
        _ = (2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2) := by
              congr 2; rw [mul_pow, hsqrt_sq]; field_simp
    calc (#SmallBall : ℝ)
        ≤ 2 * (∑ j ∈ Finset.range (rAnn + 1), (m.choose j : ℝ)) * (N_prod / (2 : ℝ) ^ m) := hfib
      _ ≤ 2 * ((2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2)) * (N_prod / (2 : ℝ) ^ m) := by gcongr
      _ = 2 * N_prod * Real.exp (-δ ^ 2 / 2) := by field_simp
  have hB₀_ub : (#(cyclicB₀ p θ) : ℝ) ≤
      2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
    have hsub : cyclicB₀ p θ ⊆ Finset.univ.filter fun y ↦ π y ∈ ZMod.hammingBall m rB := by
      intro y hy
      obtain ⟨_, hyw, _⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ZMod.mem_hammingBall_iff.mpr ((hammingWeight_oddResidue_le_support p y).trans hyw)⟩
    have hfib := (card_preimage_oddVec_bounds hm1 p hp hpm (ZMod.hammingBall m rB)).2
    rw [ZMod.card_hammingBall, Nat.cast_sum] at hfib
    have hrB_le : (rB : ℝ) ≤ (m : ℝ) / 2 - ((m : ℝ) / 4) := by
      have h1 : (rB : ℝ) ≤ θ * Real.sqrt m := Nat.floor_le (by positivity); linarith
    have htail : ∑ j ∈ Finset.range (rB + 1), (m.choose j : ℝ) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
      calc ∑ j ∈ Finset.range (rB + 1), (m.choose j : ℝ)
          ≤ (2 : ℝ) ^ m * Real.exp (-((m : ℝ) / 4) ^ 2 / (2 * (m : ℝ))) :=
              Nat.sum_choose_le_two_pow_mul_exp hm_nat (by positivity) hrB_le
        _ ≤ (2 : ℝ) ^ m * Real.exp (-(c_chern * θ * Real.sqrt m)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
              nlinarith
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) :=
              mul_le_mul_of_nonneg_left (exp_neg_le_two_rpow_neg (by positivity)) (by positivity)
    have hcard_sub : (#(cyclicB₀ p θ) : ℝ) ≤
        (#(Finset.univ.filter fun y ↦ π y ∈ ZMod.hammingBall m rB) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    calc (#(cyclicB₀ p θ) : ℝ)
        ≤ 2 * (∑ j ∈ Finset.range (rB + 1), (m.choose j : ℝ)) * (N_prod / (2 : ℝ) ^ m) :=
            hcard_sub.trans hfib
      _ ≤ 2 * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) *
            (N_prod / (2 : ℝ) ^ m) := by gcongr
      _ = 2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by field_simp
  have hA₀_B'₀_ub : (#(cyclicA₀ p θ + B'₀) : ℝ) ≤
      2 * N_prod * Real.exp (-δ ^ 2 / 2) +
        2 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
    have hcard1 : #(cyclicA₀ p θ + B'₀) ≤ #SmallBall +
        ∑ b ∈ B'₀, #(Finset.univ.filter (GoodHad b)) :=
      (Finset.card_le_card hA₀_add_B'₀_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_b : (∑ b ∈ B'₀, (#(Finset.univ.filter (GoodHad b)) : ℝ)) ≤
        2 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
      calc ∑ b ∈ B'₀, (#(Finset.univ.filter (GoodHad b)) : ℝ)
          ≤ ∑ _b ∈ B'₀, 2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
              refine Finset.sum_le_sum fun b hb ↦ ?_
              let ub : Fin m → ZMod 2 := fun i ↦ if b i ≠ 0 then 1 else 0
              let S_b := Ann.filter fun v ↦
                (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd ub v) : ℝ)
              have hb_w : #{i : Fin m | b i ≠ 0} ≤ rB :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
              have hub_real : (ZMod.hammingWeight ub : ℝ) ≤ θ * Real.sqrt m := by
                have h1 : ZMod.hammingWeight ub = #{i : Fin m | b i ≠ 0} := by
                  rw [ZMod.hammingWeight_def]; congr 1; ext i; simp [ub]
                rw [h1]; exact (Nat.cast_le.mpr hb_w).trans (Nat.floor_le (by positivity))
              have hcard_Sb : (#S_b : ℝ) =
                  (#(Finset.univ.filter fun v : Fin m → ZMod 2 ↦
                    (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight v : ℝ) ∧
                    (ZMod.hammingWeight v : ℝ) ≤ (m : ℝ) / 2 ∧
                    (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd ub v) : ℝ)) : ℝ) := by
                congr 2; ext v
                simp only [S_b, Ann, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
              have hch : (#S_b : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
                rw [hcard_Sb]; exact hChern ub hub_real
              have heq_pre : Finset.univ.filter (GoodHad b) =
                  Finset.univ.filter fun y ↦ π y ∈ S_b := by
                ext y; simp [GoodHad, S_b, ub]
              rw [heq_pre]
              calc (#(Finset.univ.filter fun y ↦ π y ∈ S_b) : ℝ)
                  ≤ 2 * (#S_b : ℝ) * (N_prod / (2 : ℝ) ^ m) :=
                      (card_preimage_oddVec_bounds hm1 p hp hpm S_b).2
                _ ≤ 2 * ((2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m)) *
                      (N_prod / (2 : ℝ) ^ m) := by gcongr
                _ = 2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
                      rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < 2),
                        Real.rpow_natCast]
                      field_simp
        _ = (#B'₀ : ℝ) * (2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * (2 * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by gcongr
        _ = 2 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by ring
    have hcast1 : (#(cyclicA₀ p θ + B'₀) : ℝ) ≤
        (#SmallBall : ℝ) + ∑ b ∈ B'₀, (#(Finset.univ.filter (GoodHad b)) : ℝ) := by
      exact_mod_cast hcard1
    linarith
  have hAs0_B₀_ub : (#(A_s0 + cyclicB₀ p θ) : ℝ) ≤
      2 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
    have hcast : (#(A_s0 + cyclicB₀ p θ) : ℝ) ≤ (#A_s0 : ℝ) * (#(cyclicB₀ p θ) : ℝ) := by
      exact_mod_cast (Finset.card_add_le : #(A_s0 + cyclicB₀ p θ) ≤ #A_s0 * #(cyclicB₀ p θ))
    exact (hcast.trans (mul_le_mul (Nat.cast_le.mpr hAs0_card) hB₀_ub
      (by positivity) (by positivity))).trans_eq (by ring)
  have hsum_cover : A' + A_s ⊆
      ({(0 : ZMod q)} ×ˢ (Finset.univ : Finset (∀ i : Fin m, ZMod (p i)))) ∪
      ((Finset.univ : Finset (ZMod q)) ×ˢ ((cyclicA₀ p θ + B'₀) ∪ (A_s0 + cyclicB₀ p θ))) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rcases Finset.mem_union.mp (hA'_sub hx) with hx0 | hx1 <;>
      rcases Finset.mem_union.mp (hAs_sub hy) with hy0 | hy1
    · rw [Finset.mem_product, Finset.mem_singleton] at hx0 hy0
      refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      rw [Finset.mem_singleton, Prod.fst_add, hx0.1, hy0.1, add_zero]
    · rw [Finset.mem_product, Finset.mem_singleton] at hx0
      rw [Finset.mem_product, Finset.mem_erase] at hy1
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.add_mem_add hx0.2 ?_)⟩)
      exact Finset.mem_filter.mpr ⟨hy1.2, y.1, hy1.1.1, hy⟩
    · rw [Finset.mem_product, Finset.mem_erase] at hx1
      rw [Finset.mem_product, Finset.mem_singleton] at hy0
      have hy_As0 : y.2 ∈ A_s0 :=
        Finset.mem_filter.mpr ⟨hy0.2, (Prod.ext hy0.1.symm rfl : ((0 : ZMod q), y.2) = y) ▸ hy⟩
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right _ ?_⟩)
      rw [show (x + y).2 = y.2 + x.2 from add_comm x.2 y.2]
      exact Finset.add_mem_add hy_As0 hx1.2
    · rw [Finset.mem_product, Finset.mem_erase] at hx1 hy1
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.add_mem_add (hB₀_sub_A₀ hx1.2)
          (Finset.mem_filter.mpr ⟨hy1.2, y.1, hy1.1.1, hy⟩))⟩)
  have hcard_le : #(A' + A_s) ≤
      (∏ i : Fin m, p i) + q * (#(cyclicA₀ p θ + B'₀) + #(A_s0 + cyclicB₀ p θ)) := by
    calc #(A' + A_s)
        ≤ #({(0 : ZMod q)} ×ˢ (Finset.univ : Finset (∀ i : Fin m, ZMod (p i)))) +
            #((Finset.univ : Finset (ZMod q)) ×ˢ
              ((cyclicA₀ p θ + B'₀) ∪ (A_s0 + cyclicB₀ p θ))) :=
            (Finset.card_le_card hsum_cover).trans (Finset.card_union_le _ _)
      _ = (∏ i : Fin m, p i) + q * #((cyclicA₀ p θ + B'₀) ∪ (A_s0 + cyclicB₀ p θ)) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
              Finset.card_univ, Finset.card_univ, Fintype.card_pi, ZMod.card]
            simp only [ZMod.card]
      _ ≤ (∏ i : Fin m, p i) + q * (#(cyclicA₀ p θ + B'₀) + #(A_s0 + cyclicB₀ p θ)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)) _
  have hcast : (#(A' + A_s) : ℝ) ≤
      N_prod + (q : ℝ) * ((#(cyclicA₀ p θ + B'₀) : ℝ) + (#(A_s0 + cyclicB₀ p θ) : ℝ)) := by
    rw [show N_prod = ((∏ i : Fin m, p i : ℕ) : ℝ) by simp [N_prod]]
    exact_mod_cast hcard_le
  have hprod_ub : (q : ℝ) * ((#(cyclicA₀ p θ + B'₀) : ℝ) + (#(A_s0 + cyclicB₀ p θ) : ℝ)) ≤
      (q : ℝ) * (2 * N_prod * Real.exp (-δ ^ 2 / 2) +
        4 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private lemma cyclicProdSet_non_saturating {q m s : ℕ} (p : Fin m → ℕ) [NeZero q]
    [∀ i, NeZero (p i)] (hm : 36 ≤ m) (hp : ∀ i, Odd (p i)) (hpm : ∀ i, 4 * m + 3 ≤ p i)
    {ν θ δ c_H c_gap c_chern : ℝ} (hν : 0 < ν) (hθ : 0 ≤ θ) (hδ_nn : 0 ≤ δ) (hδ_hi : δ < θ / 3)
    (h16θ : 16 * θ * Real.sqrt m ≤ m)
    (hc_H : 0 < c_H) (hc_gap : 0 < c_gap) (hc_chern : 0 < c_chern)
    (hc_chern_le : c_chern * θ * Real.sqrt m ≤ (1 / 32 : ℝ) * (m : ℝ))
    (hHarper : c_H * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ))
    (hGap : c_gap * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.Ioc ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
        ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊, (m.choose j : ℝ))
    (hChern : ∀ (x : Fin m → ZMod 2), (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
      (#(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
          (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
          (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m))
    (hSmall : (1 : ℝ) / (q : ℝ) + 2 * Real.exp (-δ ^ 2 / 2) +
        4 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ ν * (c_H / 4)) :
    ∀ A' ⊆ cyclicProdSet q p θ,
      (1 - c_gap / (8 * (q : ℝ))) * (#(cyclicProdSet q p θ) : ℝ) ≤ (#A' : ℝ) →
      ∀ A_s ⊆ cyclicProdSet q p θ, #A_s ≤ s →
        (#(A' + A_s) : ℝ) ≤ ν * (#(A' + cyclicProdSet q p θ) : ℝ) := by
  intro A' hA'_sub hA'_size A_s hAs_sub hAs_size
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let N_prod : ℝ := ∏ i : Fin m, (p i : ℝ)
  have hN_pos : 0 < N_prod := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (NeZero.pos (p i))
  have hlb := cyclicProdSet_expansion_lb p hm hp hpm hθ h16θ hc_H hc_gap hHarper hGap
    hA'_sub hA'_size
  have hub := cyclicProdSet_perturbation_ub p hm hp hpm hθ hδ_nn hδ_hi h16θ hc_chern
    hc_chern_le hChern hA'_sub hAs_sub hAs_size
  calc (#(A' + A_s) : ℝ)
      ≤ N_prod + (q : ℝ) * (2 * N_prod * Real.exp (-δ ^ 2 / 2) +
          4 * (s : ℝ) * N_prod * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := hub
    _ = ((q : ℝ) * N_prod) * ((1 : ℝ) / (q : ℝ) + 2 * Real.exp (-δ ^ 2 / 2) +
          4 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by field_simp; ring
    _ ≤ ((q : ℝ) * N_prod) * (ν * (c_H / 4)) := by gcongr
    _ = ν * ((c_H / 4) * ((q : ℝ) * N_prod)) := by ring
    _ ≤ ν * (#(A' + cyclicProdSet q p θ) : ℝ) := mul_le_mul_of_nonneg_left hlb hν.le

end CyclicProduct

/-! ### Main Theorems over `ZMod q × ∏ ZMod (p i)`, `ZMod N`, `ℤ`, and `ZMod p` -/

/-- **Non-Saturating Sumset Construction in Product Cyclic Groups** (Section 6 of
`arXiv:2210.07196`, lines 674–689): for every `ν > 0`, there exist an odd prime `q` and constants
`lam > 1`, `ε > 0`, and `c₀ > 0` such that for every `s : ℕ`, there exists `M₀ : ℕ` such that for
every `m ≥ M₀` and any `m` distinct primes `p i ≥ max (q + 1) (4 * m + 3)`, there exists a
nonempty subset `A ⊆ ZMod q × ∀ i : Fin m, ZMod (p i)` of density
`#A ≥ c₀ * q * ∏ i, p i` and doubling `#(A + A) ≤ lam * #A` such that for every `A' ⊆ A` with
`#A' ≥ (1 - ε) * #A` and every `A_s ⊆ A` with `#A_s ≤ s`, `#(A' + A_s) ≤ ν * #(A' + A)`. -/
theorem exists_non_saturating_prod_zmod {ν : ℝ} (hν : 0 < ν) :
    ∃ (q : ℕ) (lam ε c₀ : ℝ),
      Nat.Prime q ∧ Odd q ∧ 1 < lam ∧ 0 < ε ∧ 0 < c₀ ∧
      ∀ (s : ℕ), ∃ M₀ : ℕ, ∀ (m : ℕ), M₀ ≤ m →
        ∀ (p : Fin m → ℕ),
          (∀ i, Nat.Prime (p i)) →
          Function.Injective p →
          (∀ i, max (q + 1) (4 * m + 3) ≤ p i) →
          ∃ A : Finset (ZMod q × ∀ i : Fin m, ZMod (p i)),
            A.Nonempty ∧
            c₀ * ((q : ℝ) * ∏ i : Fin m, (p i : ℝ)) ≤ (#A : ℝ) ∧
            (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
            ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
              ∀ A_s ⊆ A, #A_s ≤ s →
                (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  obtain ⟨c_chern₀, hc_chern₀, hChern₀⟩ := card_hammingAnnulus_hadamard_ge_le
  let c_chern : ℝ := min c_chern₀ (1 / 32)
  have hc_chern : 0 < c_chern := lt_min hc_chern₀ (by norm_num)
  obtain ⟨c_H, hc_H, M_H, hHarperH⟩ := Nat.exists_two_pow_mul_le_sum_choose (θ := 2) (by norm_num)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (⌈16 / (ν * c_H)⌉₊ + 5)
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_prime.pos
  have hq_bound : (1 : ℝ) / (q : ℝ) < (ν * c_H) / 16 := by
    have hceil : 16 / (ν * c_H) < (q : ℝ) := by
      have h1 : (⌈16 / (ν * c_H)⌉₊ : ℝ) + 1 ≤ q := by
        exact_mod_cast (by omega : ⌈16 / (ν * c_H)⌉₊ + 1 ≤ q)
      linarith [Nat.le_ceil (16 / (ν * c_H))]
    rw [div_lt_div_iff₀ hq_pos (by positivity)]
    have hmul : 16 < (q : ℝ) * (ν * c_H) := (div_lt_iff₀ (by positivity)).mp hceil
    linarith
  let θ : ℝ := max 1 (4 * (Real.sqrt (64 / (ν * c_H)) + 1))
  have hθ_ge1 : 1 ≤ θ := le_max_left _ _
  have hθ_pos : 0 < θ := by linarith
  let δ : ℝ := (7 / 24 : ℝ) * θ
  have hδ_lo : θ / 4 < δ := by dsimp [δ]; linarith
  have hδ_hi : δ < θ / 3 := by dsimp [δ]; linarith
  have hδ_exp : 2 * Real.exp (-δ ^ 2 / 2) < (ν * c_H) / 16 := by
    have hsqrt_le : Real.sqrt (64 / (ν * c_H)) + 1 ≤ θ / 4 := by
      have : 4 * (Real.sqrt (64 / (ν * c_H)) + 1) ≤ θ := le_max_right _ _
      linarith
    have hδ_gt : Real.sqrt (64 / (ν * c_H)) < δ := by dsimp [δ]; linarith
    have hsq_gt : 64 < δ ^ 2 * (ν * c_H) := by
      have hsq0 := Real.sq_sqrt (by positivity : 0 ≤ 64 / (ν * c_H))
      have h1 : 64 / (ν * c_H) < δ ^ 2 := by nlinarith [Real.sqrt_nonneg (64 / (ν * c_H))]
      exact (div_lt_iff₀ (by positivity)).mp h1
    have hexp_ge : 1 + δ ^ 2 / 2 ≤ Real.exp (δ ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (δ ^ 2 / 2)]
    have hexp_inv : (Real.exp (δ ^ 2 / 2))⁻¹ ≤ (1 + δ ^ 2 / 2)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_ge
    rw [show -δ ^ 2 / 2 = -(δ ^ 2 / 2) by ring, Real.exp_neg]
    calc 2 * (Real.exp (δ ^ 2 / 2))⁻¹
        ≤ 2 * (1 + δ ^ 2 / 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ < (ν * c_H) / 16 := by
          rw [inv_eq_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 < ν * c_H := mul_pos hν hc_H
          have hhalf : 32 < (ν * c_H) * (δ ^ 2 / 2) := by linarith
          have hdist : (ν * c_H) * (1 + δ ^ 2 / 2) = ν * c_H + (ν * c_H) * (δ ^ 2 / 2) := by ring
          linarith
  obtain ⟨c_A, hc_A, M_A, hBinA⟩ := Nat.exists_two_pow_mul_le_sum_choose hθ_pos.le
  obtain ⟨c_gap, hc_gap, M_gap, hGap⟩ := exists_gap_sum_choose hθ_pos.le
  let c₀ : ℝ := c_A / (2 * (q : ℝ))
  let lam : ℝ := 1 / c₀ + 1
  let ε : ℝ := c_gap / (8 * (q : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨q, lam, ε, c₀, hq_prime, hq_odd, by dsimp [lam]; linarith [show 0 < 1 / c₀ by positivity],
    by dsimp [ε]; positivity, hc₀_pos, fun s ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_tail : ℕ := ⌈((64 * (s : ℝ) + 64) / (ν * c_H * c_chern * θ * Real.log 2)) ^ 2⌉₊ + 1
  let M_quad : ℕ := ⌈(16 * θ) ^ 2⌉₊ + 36
  refine ⟨M_A + M_gap + M_H + M_tail + M_quad, fun m hm p hp _ hpm ↦ ?_⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  have hp_odd : ∀ i, Odd (p i) := fun i ↦ (hp i).odd_of_ne_two (by have := hpm i; omega)
  have hpm' : ∀ i, 4 * m + 3 ≤ p i := fun i ↦ (le_max_right _ _).trans (hpm i)
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have h16θ_sq : (16 * θ) ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(16 * θ) ^ 2⌉₊ ≤ m))
  have h16θ_le : 16 * θ * Real.sqrt m ≤ m := by
    have hprod : ((m : ℝ) + 16 * θ * Real.sqrt m) * ((m : ℝ) - 16 * θ * Real.sqrt m) =
        (m : ℝ) * ((m : ℝ) - (16 * θ) ^ 2) := by
      calc ((m : ℝ) + 16 * θ * Real.sqrt m) * ((m : ℝ) - 16 * θ * Real.sqrt m)
          = (m : ℝ) ^ 2 - (16 * θ) ^ 2 * (Real.sqrt m) ^ 2 := by ring
        _ = (m : ℝ) * ((m : ℝ) - (16 * θ) ^ 2) := by rw [hsqrt_sq]; ring
    have hsum_pos : 0 < (m : ℝ) + 16 * θ * Real.sqrt m := by positivity
    nlinarith
  have htail_small :
      4 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ (ν * c_H) / 16 := by
    have hceil_le : (((64 * (s : ℝ) + 64) /
        (ν * c_H * c_chern * θ * Real.log 2)) ^ 2) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        ⌈((64 * (s : ℝ) + 64) / (ν * c_H * c_chern * θ * Real.log 2)) ^ 2⌉₊ ≤ m))
    have hsqrt_ge : (64 * (s : ℝ) + 64) / (ν * c_H * c_chern * θ * Real.log 2) ≤ Real.sqrt m := by
      have hmon := Real.sqrt_le_sqrt hceil_le
      rwa [Real.sqrt_sq (by positivity)] at hmon
    have hprod_ge : 64 * (s : ℝ) + 64 ≤
        (ν * c_H) * (Real.log 2 * (c_chern * θ * Real.sqrt m)) := by
      rw [div_le_iff₀ (by positivity)] at hsqrt_ge; linarith
    have hexp_ge : 1 + Real.log 2 * (c_chern * θ * Real.sqrt m) ≤
        (2 : ℝ) ^ (c_chern * θ * Real.sqrt m) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (Real.log 2 * (c_chern * θ * Real.sqrt m))]
    have hmul_exp : ν * c_H + ν * c_H * (Real.log 2 * (c_chern * θ * Real.sqrt m)) ≤
        ν * c_H * (2 : ℝ) ^ (c_chern * θ * Real.sqrt m) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ ν * c_H)
      linarith
    rw [Real.rpow_neg (by positivity), inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) < ν * c_H by positivity]
  have hSmall : (1 : ℝ) / (q : ℝ) + 2 * Real.exp (-δ ^ 2 / 2) +
      4 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ ν * (c_H / 4) := by
    linarith [show (0 : ℝ) < ν * c_H by positivity]
  have hc_chern_le : c_chern * θ * Real.sqrt m ≤ (1 / 32 : ℝ) * m := by
    have h1 : c_chern ≤ 1 / 32 := min_le_right _ _
    nlinarith [show θ * Real.sqrt m ≤ m by linarith]
  have hChern_m : ∀ x : Fin m → ZMod 2, (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
      (#{y : Fin m → ZMod 2 |
        (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
        (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
        (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)} : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
    intro x hx
    refine (hChern₀ (by omega) hθ_pos hδ_lo hδ_hi x hx).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : c_chern ≤ c_chern₀ := min_le_left _ _
    nlinarith
  have hlb := cyclicProdSet_card_lb (q := q) p (by omega) hp_odd hpm' (hBinA m (by omega))
  have hdoub := cyclicProdSet_doubling (q := q) p (by positivity) le_rfl hlb
  have hnonsat := cyclicProdSet_non_saturating (q := q) (m := m) (p := p) (by omega : 36 ≤ m)
    hp_odd hpm' hν hθ_pos.le (by positivity) hδ_hi h16θ_le hc_H hc_gap hc_chern hc_chern_le
    (hHarperH m (by omega)) (hGap m (by omega)) hChern_m hSmall
  exact ⟨cyclicProdSet q p θ, cyclicProdSet_nonempty q p θ, hlb, hdoub, hnonsat⟩

/-- **Non-Saturating Sumset Construction in Composite Cyclic Groups `ZMod N`** (Theorem 1.8 /
Theorem 6.1 in `arXiv:2210.07196`, lines 674–689): transports `exists_non_saturating_prod_zmod`
along the Chinese Remainder Theorem ring equivalence `ZMod (q * ∏ i, p i) ≃+* ZMod q × ∀ i,
ZMod (p i)`. -/
theorem exists_non_saturating_zmod_composite {ν : ℝ} (hν : 0 < ν) :
    ∃ (q : ℕ) (lam ε c₀ : ℝ),
      Nat.Prime q ∧ Odd q ∧ 1 < lam ∧ 0 < ε ∧ 0 < c₀ ∧
      ∀ (s : ℕ), ∃ M₀ : ℕ, ∀ (m : ℕ), M₀ ≤ m →
        ∀ (p : Fin m → ℕ),
          (∀ i, Nat.Prime (p i)) →
          Function.Injective p →
          (∀ i, max (q + 1) (4 * m + 3) ≤ p i) →
          let N : ℕ := q * ∏ i : Fin m, p i
          ∃ A : Finset (ZMod N),
            A.Nonempty ∧
            c₀ * (N : ℝ) ≤ (#A : ℝ) ∧
            (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
            ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
              ∀ A_s ⊆ A, #A_s ≤ s →
                (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  obtain ⟨q, lam, ε, c₀, hq, hq_odd, hlam, hε, hc₀, hProd⟩ := exists_non_saturating_prod_zmod hν
  refine ⟨q, lam, ε, c₀, hq, hq_odd, hlam, hε, hc₀, fun s ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hProd s
  refine ⟨M₀, fun m hm p hp hinj hpm ↦ ?_⟩
  obtain ⟨B, hB_ne, hB_lb, hB_doub, hB_nonsat⟩ := hM₀ m hm p hp hinj hpm
  have hqp : ∀ i, q ≠ p i := fun i heq ↦ by
    have h1 := (le_max_left _ _).trans (hpm i); omega
  let e := zmodProdPiRingEquiv q p hq hp hinj hqp
  let emb : (ZMod q × ∀ i : Fin m, ZMod (p i)) ↪ ZMod (q * ∏ i : Fin m, p i) :=
    ⟨⇑e.symm, e.symm.injective⟩
  let projEmb : ZMod (q * ∏ i : Fin m, p i) ↪ (ZMod q × ∀ i : Fin m, ZMod (p i)) :=
    ⟨⇑e, e.injective⟩
  have hmap_add_emb : ∀ (U V : Finset (ZMod q × ∀ i : Fin m, ZMod (p i))),
      (U + V).map emb = U.map emb + V.map emb := by
    intro U V; ext z
    simp only [Finset.mem_map, Finset.mem_add, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨e.symm u, ⟨u, hu, rfl⟩, e.symm v, ⟨v, hv, rfl⟩, (map_add _ u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add _ u v⟩
  have hmap_proj : ∀ (S : Finset (ZMod (q * ∏ i : Fin m, p i))), (S.map projEmb).map emb = S := by
    intro S; ext z
    simp only [Finset.mem_map, projEmb, emb, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hz ↦ ⟨e z, ⟨z, hz, rfl⟩, RingEquiv.symm_apply_apply _ z⟩⟩
  have hN_cast : ((q * ∏ i : Fin m, p i : ℕ) : ℝ) = (q : ℝ) * ∏ i : Fin m, (p i : ℝ) := by
    push_cast; rfl
  refine ⟨B.map emb, hB_ne.map, ?_, ?_, ?_⟩
  · rw [Finset.card_map, hN_cast]; exact hB_lb
  · rw [← hmap_add_emb, Finset.card_map, Finset.card_map]; exact hB_doub
  · intro A' hA' hA'_sz A_s hAs hAs_sz
    let B' := A'.map projEmb
    let B_s := A_s.map projEmb
    have hB'_sub : B' ⊆ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (hA' hy)
      simpa [projEmb, emb] using hz
    have hBs_sub : B_s ⊆ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (hAs hy)
      simpa [projEmb, emb] using hz
    have hB'_sz : (1 - ε) * (#B : ℝ) ≤ (#B' : ℝ) := by
      rw [Finset.card_map]; simpa [Finset.card_map] using hA'_sz
    have hBs_sz : #B_s ≤ s := by rw [Finset.card_map]; exact hAs_sz
    have hmap1 : A' + A_s = (B' + B_s).map emb := by rw [hmap_add_emb, hmap_proj, hmap_proj]
    have hmap2 : A' + B.map emb = (B' + B).map emb := by rw [hmap_add_emb, hmap_proj]
    rw [hmap1, hmap2, Finset.card_map, Finset.card_map]
    exact hB_nonsat B' hB'_sub hB'_sz B_s hBs_sub hBs_sz


end Papers.arxiv_2210_07196
