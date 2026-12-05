module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.Partitions
public import Papers.arxiv_2211_09106.Tools
import Cslib.Probability.PMF
import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancedness, Block Swaps, and Slice Bijections (Section 4.6 Setup)

This module provides the structural setup for Section 4.6 (`subsec:bad`,
`parts/proof.tex:912-1041`) of `arXiv:2211.09106` unconditionally under standard Lean axioms:

* Balanced matchings `Bal_M(T)` and balanced labelings `Bal_L(T)` (`parts/proof.tex:938-941`).
* Chernoff tail bound showing the unbalanced contribution to `μ₃(R)` is at most
  `2 * exp(-m / (8 * (4k)!)) ≤ 2^(-η m)` for `η = 1 / (16 * (4k)!)` and `m ≥ 20 * (4k)!`
  (`parts/proof.tex:946-950`), using `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
* Swap involutions `swapSlotAD` and `swapSlotBD` exchanging block `D` with `A_i` or `B_i`, and
  invariance of `buildMatching`/`buildLabeling` under admissible swaps.
* Local parameterizations `localLOfBits` and `localMOfPerm` of `D`-consistent labelings and
  matchings, and coordinate-slice bijections linking `pL`/`pM` under swaps to product spaces.

## Main definitions

* `Papers.arxiv_2211_09106.IsBalancedB`, `IsBalancedA`: balancedness conditions on `B`-block
  permutations and `A`-block bit assignments.
* `Papers.arxiv_2211_09106.swapSlotAD`, `swapSlotBD`: block-exchange involutions on
  `Fin (nParam k m)`.
* `Papers.arxiv_2211_09106.localLOfBits`, `localMOfPerm`: parameterizations of `D`-consistent
  local labelings and matchings.
* `Papers.arxiv_2211_09106.genSet`: generator set `P(M, L)` of tuples `(τ, πB, bitsA)`
  producing `(M, L)` under `μ₃`.

## Main results

* `Papers.arxiv_2211_09106.unbalanced_prob_le`: Chernoff upper bound on unbalanced samples.
* `Papers.arxiv_2211_09106.card_filter_pL_swapAD_eq_slice`: slice identity for `pL` under
  `swapSlotAD`.
* `Papers.arxiv_2211_09106.card_filter_pM_swapBD_eq_slice`: slice identity for `pM` under
  `swapSlotBD`.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset Cslib.Probability.PMF

/-- Helper inequality: for every `k ≥ 1`, `2 ^ (4 * k) ≤ (4 * k)!`. -/
theorem two_pow_four_mul_le_factorial {k : ℕ} (hk : 0 < k) :
    2 ^ (4 * k) ≤ Nat.factorial (4 * k) := by
  have h4 : 4 ≤ 4 * k := by omega
  generalize 4 * k = n at h4 ⊢
  induction n, h4 using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ r hr ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 2 ^ r * 2 ≤ Nat.factorial r * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ Nat.factorial r * (r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (r + 1) * Nat.factorial r := mul_comm _ _

/-- Balancedness of `B`-block permutations (`M ∈ Bal_M(T)`, `parts/proof.tex:939`):
at least `m / (2 * (4k)!)` blocks satisfy `πB i = flipHalf k`. -/
def IsBalancedB (k m : ℕ) (πB : Fin m → Equiv.Perm (Fin (4 * k))) : Prop :=
  (m : ℝ) / (2 * (Nat.factorial (4 * k) : ℝ)) ≤
    ((Finset.univ.filter fun i : Fin m ↦ πB i = flipHalf k).card : ℝ)

/-- Balancedness of `A`-block labelings (`L ∈ Bal_L(T)`, `parts/proof.tex:941`):
at least `m / (2 * (4k)!)` blocks satisfy `bitsA i = lbBit k`. -/
def IsBalancedA (k m : ℕ) (bitsA : Fin m → Fin (4 * k) → Bool) : Prop :=
  (m : ℝ) / (2 * (Nat.factorial (4 * k) : ℝ)) ≤
    ((Finset.univ.filter fun i : Fin m ↦ bitsA i = lbBit k).card : ℝ)

/-- Characterization of `IsBalancedB`. -/
theorem isBalancedB_iff (k m : ℕ) (πB : Fin m → Equiv.Perm (Fin (4 * k))) :
    IsBalancedB k m πB ↔
      (m : ℝ) / (2 * (Nat.factorial (4 * k) : ℝ)) ≤
        ((Finset.univ.filter fun i : Fin m ↦ πB i = flipHalf k).card : ℝ) := by rfl

/-- Characterization of `IsBalancedA`. -/
theorem isBalancedA_iff (k m : ℕ) (bitsA : Fin m → Fin (4 * k) → Bool) :
    IsBalancedA k m bitsA ↔
      (m : ℝ) / (2 * (Nat.factorial (4 * k) : ℝ)) ≤
        ((Finset.univ.filter fun i : Fin m ↦ bitsA i = lbBit k).card : ℝ) := by rfl

/-- Chernoff lower-tail bound on uniform i.i.d. tuples `f : Fin m → α`: the fraction of tuples
hitting a fixed target `a₀ : α` fewer than `μ / 2` times (for `μ ≤ m / |α|`) is at most
`exp (-μ / 8)`. -/
private theorem card_unbalanced_iid_le {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (m : ℕ) {μ : ℝ} (hμ : μ ≤ (m : ℝ) / (Fintype.card α : ℝ)) :
    ((Finset.univ.filter fun f : Fin m → α ↦
        ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2).card : ℝ) /
      ((Fintype.card α ^ m : ℕ) : ℝ) ≤ Real.exp (-μ / 8) := by
  classical
  have : Nonempty α := ⟨a₀⟩
  let p : ∀ _ : Fin m, PMF α := fun _ ↦ uniformOfFintype α
  let score : ∀ _ : Fin m, α → ℝ := fun _ a ↦ if a = a₀ then 1 else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    simp only [score]
    split_ifs <;> norm_num
  have hmean : ∑ i : Fin m, ∑ a : α, (p i a).toReal * score i a =
      (m : ℝ) / (Fintype.card α : ℝ) := by
    have hcoord : ∀ i : Fin m, ∑ a : α, (p i a).toReal * score i a =
        (Fintype.card α : ℝ)⁻¹ := by
      intro i
      simp only [p, score, uniformOfFintype_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv]
  have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore
    (hmean ▸ hμ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsub : { f : Fin m → α |
      ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2 } ⊆
      { f : Fin m → α | ∑ i : Fin m, score i (f i) ≤ (1 - 1 / 2) * μ } := by
    intro f hf
    simp only [Set.mem_ofPred_eq, score] at hf ⊢
    rw [Finset.sum_boole]
    linarith
  have hT_ne_top : (pi p).toOuterMeasure
      { f : Fin m → α | ∑ i : Fin m, score i (f i) ≤ (1 - 1 / 2) * μ } ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [PMF.toOuterMeasure_apply, ← (pi p).tsum_coe]
    exact tsum_le_tsum fun f ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp
  have hmono : ((pi p).toOuterMeasure
      { f : Fin m → α | ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2 }).toReal ≤
      ((pi p).toOuterMeasure
      { f : Fin m → α | ∑ i : Fin m, score i (f i) ≤ (1 - 1 / 2) * μ }).toReal := by
    refine ENNReal.toReal_mono hT_ne_top ?_
    exact (pi p).toOuterMeasure.mono hsub
  have hmeas_eq : ((pi p).toOuterMeasure
      { f : Fin m → α | ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2 }).toReal =
      ((Finset.univ.filter fun f : Fin m → α ↦
        ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2).card : ℝ) /
      ((Fintype.card α ^ m : ℕ) : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      simp only [Set.indicator_apply]
      split_ifs
      · exact PMF.apply_ne_top (pi p) _
      · exact ENNReal.zero_ne_top]
    have hpi_val : ∀ f : Fin m → α, (pi p f).toReal = ((Fintype.card α ^ m : ℕ) : ℝ)⁻¹ := by
      intro f
      rw [pi_apply]
      simp only [p, uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        inv_pow, Nat.cast_pow]
    have hterm : ∀ f : Fin m → α,
        (Set.indicator
          { g : Fin m → α | ((Finset.univ.filter fun i : Fin m ↦ g i = a₀).card : ℝ) < μ / 2 }
          (fun g ↦ pi p g) f).toReal =
        if ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2 then
          ((Fintype.card α ^ m : ℕ) : ℝ)⁻¹
        else 0 := by
      intro f
      by_cases hf : ((Finset.univ.filter fun i : Fin m ↦ f i = a₀).card : ℝ) < μ / 2
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf, ↓reduceIte, hpi_val]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf, ↓reduceIte, ENNReal.toReal_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← div_eq_mul_inv]
  rw [← hmeas_eq]
  have hexp_eq : -((1 / 2 : ℝ) ^ 2 * μ / 2) = -μ / 8 := by ring
  rw [hexp_eq] at hchern
  exact hmono.trans hchern

/-- **Chernoff unbalanced bound (`parts/proof.tex:946-950`)**:
for `k > 0` and `m ≥ 20 * (4k)!`, the probability that a uniform `(πB, bitsA)` fails to be
balanced is at most `2 ^ (-η * m)` where `η = 1 / (16 * (4k)!)`. -/
theorem unbalanced_prob_le {k m : ℕ} (hk : 0 < k) (hm : 20 * Nat.factorial (4 * k) ≤ m)
    [DecidablePred (IsBalancedB k m)] [DecidablePred (IsBalancedA k m)] :
    ((Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
        ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card : ℝ) /
      ((((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(1 / (16 * (Nat.factorial (4 * k) : ℝ))) * (m : ℝ)) := by
  classical
  let ck : ℕ := Nat.factorial (4 * k)
  have hck_pos : (0 : ℝ) < (ck : ℝ) := by exact_mod_cast Nat.factorial_pos (4 * k)
  have h2_le_ck : (2 ^ (4 * k) : ℝ) ≤ (ck : ℝ) := by
    exact_mod_cast two_pow_four_mul_le_factorial hk
  have hcardB : Fintype.card (Equiv.Perm (Fin (4 * k))) = ck := by simp [ck, Fintype.card_perm]
  have hcardA : Fintype.card (Fin (4 * k) → Bool) = 2 ^ (4 * k) := by simp
  have hB := card_unbalanced_iid_le (flipHalf k) m (μ := (m : ℝ) / (ck : ℝ)) (by rw [hcardB])
  have hA := card_unbalanced_iid_le (lbBit k) m (μ := (m : ℝ) / (ck : ℝ)) (by
    rw [hcardA]
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) h2_le_ck)
  rw [hcardB] at hB
  rw [hcardA] at hA
  let badB := Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦ ¬ IsBalancedB k m πB
  let badA := Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦ ¬ IsBalancedA k m bitsA
  have hsub : (Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
      (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2) ⊆
      (badB ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ badA) := by
    rintro ⟨πB, bitsA⟩ hq
    rcases (Finset.mem_filter.mp hq).2 with h1 | h2
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
  have hcard_le : ((Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
      (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card : ℝ) ≤
      (badB.card : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) +
      (((ck ^ m : ℕ) : ℝ) * (badA.card : ℝ)) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, hcardB] at h1
    exact_mod_cast h1
  have hdenB_pos : (0 : ℝ) < ((ck ^ m : ℕ) : ℝ) := by positivity
  have hdenA_pos : (0 : ℝ) < (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by positivity
  have hunion : ((Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
      (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card : ℝ) /
      (((ck ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) ≤
      (badB.card : ℝ) / ((ck ^ m : ℕ) : ℝ) +
        (badA.card : ℝ) / (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
    calc _ ≤ ((badB.card : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) +
              ((ck ^ m : ℕ) : ℝ) * (badA.card : ℝ)) /
              (((ck ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hcard_le (mul_pos hdenB_pos hdenA_pos).le
      _ = _ := by field_simp [hdenB_pos.ne', hdenA_pos.ne']
  have hbadB_eq : badB = Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
      ((Finset.univ.filter fun i : Fin m ↦ πB i = flipHalf k).card : ℝ) <
        ((m : ℝ) / (ck : ℝ)) / 2 := by
    ext πB
    simp only [badB, IsBalancedB, ck, Finset.mem_filter, Finset.mem_univ, true_and, not_le, div_div,
      mul_comm ((Nat.factorial (4 * k) : ℕ) : ℝ) 2]
  have hbadA_eq : badA = Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
      ((Finset.univ.filter fun i : Fin m ↦ bitsA i = lbBit k).card : ℝ) <
        ((m : ℝ) / (ck : ℝ)) / 2 := by
    ext bitsA
    simp only [badA, IsBalancedA, ck, Finset.mem_filter, Finset.mem_univ, true_and, not_le, div_div,
      mul_comm ((Nat.factorial (4 * k) : ℕ) : ℝ) 2]
  have hsum_exp : (badB.card : ℝ) / ((ck ^ m : ℕ) : ℝ) +
      (badA.card : ℝ) / (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) ≤
      2 * Real.exp (-((m : ℝ) / (ck : ℝ)) / 8) := by
    rw [hbadB_eq, hbadA_eq]
    linarith
  have h2exp : 2 * Real.exp (-((m : ℝ) / (ck : ℝ)) / 8) ≤
      (2 : ℝ) ^ (-(1 / (16 * (ck : ℝ))) * (m : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * Real.exp (-((m : ℝ) / (ck : ℝ)) / 8)
        = Real.exp (Real.log 2) * Real.exp (-((m : ℝ) / (ck : ℝ)) / 8) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + -((m : ℝ) / (ck : ℝ)) / 8) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log 2 * (-(1 / (16 * (ck : ℝ))) * (m : ℝ))) := by
          rw [Real.exp_le_exp]
          have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          have hratio : (20 : ℝ) ≤ (m : ℝ) / (ck : ℝ) := by
            rw [le_div_iff₀ hck_pos]
            exact_mod_cast hm
          have heq1 : Real.log 2 * (-(1 / (16 * (ck : ℝ))) * (m : ℝ)) =
              -(Real.log 2 / 16) * ((m : ℝ) / (ck : ℝ)) := by ring
          have heq2 : -((m : ℝ) / (ck : ℝ)) / 8 = -(2 / 16) * ((m : ℝ) / (ck : ℝ)) := by ring
          rw [heq1, heq2]
          nlinarith
  exact (hunion.trans hsum_exp).trans h2exp

/-! ### Block-Exchange Involutions `swapSlotAD` and `swapSlotBD` -/

/-- Involution on `SlotSum k m` exchanging block `A_i` with block `D` (positions `3, …, 4k + 2`
of `C`), and acting as the identity for `none`. -/
def swapSumAD {k m : ℕ} (idx : Option (Fin m)) : Equiv.Perm (SlotSum k m) :=
  match idx with
  | none => Equiv.refl _
  | some i₀ =>
    let f : SlotSum k m → SlotSum k m := fun s ↦
      match s with
      | .inl (i, j) => if i = i₀ then .inr (.inr ⟨3 + j.val, by omega⟩) else .inl (i, j)
      | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr j) =>
        if h : j.val < 3 then .inr (.inr j)
        else .inl (i₀, ⟨j.val - 3, by omega⟩)
    have hf : Function.Involutive f := fun s ↦ by
      dsimp only [f]
      rcases s with ⟨i, j⟩ | p | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, show ¬ (3 + j.val < 3) by omega, ↓reduceDIte]
          congr 2; ext; dsimp; omega
        · simp [hi]
      · rfl
      · by_cases h : j.val < 3
        · simp [h]
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          congr 2; ext; dsimp; omega
    hf.toPerm f

/-- `swapSumAD` is an involution. -/
theorem swapSumAD_involutive {k m : ℕ} (idx : Option (Fin m)) (s : SlotSum k m) :
    swapSumAD idx (swapSumAD idx s) = s := by
  cases idx with
  | none => rfl
  | some i₀ => exact (swapSumAD (some i₀)).left_inv s

/-- Involution on `Fin (nParam k m)` exchanging block `A_i` with `D` (or identity for `none`). -/
def swapSlotAD {k : ℕ} (hk : 0 < k) (m : ℕ) (idx : Option (Fin m)) :
    Equiv.Perm (Fin (nParam k m)) :=
  (slotEquiv hk m).symm.trans ((swapSumAD idx).trans (slotEquiv hk m))

/-- `swapSlotAD` at `none` is the identity permutation. -/
theorem swapSlotAD_none {k : ℕ} (hk : 0 < k) (m : ℕ) :
    swapSlotAD hk m none = Equiv.refl (Fin (nParam k m)) := by
  ext x
  simp [swapSlotAD, swapSumAD]

/-- `swapSlotAD` is an involution. -/
theorem swapSlotAD_involutive {k : ℕ} (hk : 0 < k) (m : ℕ) (idx : Option (Fin m))
    (τ : Equiv.Perm (Fin (nParam k m))) :
    (swapSlotAD hk m idx).trans ((swapSlotAD hk m idx).trans τ) = τ := by
  ext x
  simp only [Equiv.trans_apply, swapSlotAD]
  rw [(slotEquiv hk m).symm_apply_apply, swapSumAD_involutive, (slotEquiv hk m).apply_symm_apply]

/-- Involution on `SlotSum k m` exchanging block `B_i` with block `D` (positions `3, …, 4k + 2`
of `C`), and acting as the identity for `none`. -/
def swapSumBD {k m : ℕ} (idx : Option (Fin m)) : Equiv.Perm (SlotSum k m) :=
  match idx with
  | none => Equiv.refl _
  | some i₀ =>
    let f : SlotSum k m → SlotSum k m := fun s ↦
      match s with
      | .inl p => .inl p
      | .inr (.inl (i, j)) =>
        if i = i₀ then .inr (.inr ⟨3 + j.val, by omega⟩) else .inr (.inl (i, j))
      | .inr (.inr j) =>
        if h : j.val < 3 then .inr (.inr j)
        else .inr (.inl (i₀, ⟨j.val - 3, by omega⟩))
    have hf : Function.Involutive f := fun s ↦ by
      dsimp only [f]
      rcases s with p | ⟨i, j⟩ | j
      · rfl
      · by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, show ¬ (3 + j.val < 3) by omega, ↓reduceDIte]
          congr 3; ext; dsimp; omega
        · simp [hi]
      · by_cases h : j.val < 3
        · simp [h]
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          congr 2; ext; dsimp; omega
    hf.toPerm f

/-- `swapSumBD` is an involution. -/
theorem swapSumBD_involutive {k m : ℕ} (idx : Option (Fin m)) (s : SlotSum k m) :
    swapSumBD idx (swapSumBD idx s) = s := by
  cases idx with
  | none => rfl
  | some i₀ => exact (swapSumBD (some i₀)).left_inv s

/-- Involution on `Fin (nParam k m)` exchanging block `B_i` with `D` (or identity for `none`). -/
def swapSlotBD {k : ℕ} (hk : 0 < k) (m : ℕ) (idx : Option (Fin m)) :
    Equiv.Perm (Fin (nParam k m)) :=
  (slotEquiv hk m).symm.trans ((swapSumBD idx).trans (slotEquiv hk m))

/-- `swapSlotBD` at `none` is the identity permutation. -/
theorem swapSlotBD_none {k : ℕ} (hk : 0 < k) (m : ℕ) :
    swapSlotBD hk m none = Equiv.refl (Fin (nParam k m)) := by
  ext x
  simp [swapSlotBD, swapSumBD]

/-- `swapSlotBD` is an involution. -/
theorem swapSlotBD_involutive {k : ℕ} (hk : 0 < k) (m : ℕ) (idx : Option (Fin m))
    (τ : Equiv.Perm (Fin (nParam k m))) :
    (swapSlotBD hk m idx).trans ((swapSlotBD hk m idx).trans τ) = τ := by
  ext x
  simp only [Equiv.trans_apply, swapSlotBD]
  rw [(slotEquiv hk m).symm_apply_apply, swapSumBD_involutive, (slotEquiv hk m).apply_symm_apply]

/-- Swapping `A_i` with `D` always leaves `buildMatching hk τ πB (m3Local k)` unchanged, because
both `A_i` and `D` carry `M_A`. -/
theorem buildMatching_swapSlotAD_m3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (idx : Option (Fin m)) :
    buildMatching hk ((swapSlotAD hk m idx).trans τ) πB (m3Local k) =
      buildMatching hk τ πB (m3Local k) := by
  cases idx with
  | none => rw [swapSlotAD_none, Equiv.refl_trans]
  | some i₀ =>
    have hcomm : ∀ s : SlotSum k m,
        swapSumAD (some i₀) (slotPerm πB (m3Local k) (swapSumAD (some i₀) s)) =
          slotPerm πB (m3Local k) s := by
      intro s
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            slotPerm_inr_inr, slotPerm_inl,
            m3Local_perm_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega)]
          simp only [show ¬ (3 + (flipHalf k ⟨3 + j.val - 3, by omega⟩).val < 3) by omega,
            ↓reduceDIte]
          congr 2
          apply Fin.ext; dsimp only; rw [Nat.add_sub_cancel_left]
          exact congrArg (fun r ↦ (flipHalf k r).val) (Fin.ext (Nat.add_sub_cancel_left 3 j.val))
        · simp [swapSumAD, Function.Involutive.toPerm, hi]
      · simp [swapSumAD, Function.Involutive.toPerm]
      · by_cases hj : j.val < 3
        · simp [swapSumAD, Function.Involutive.toPerm, hj, m3Local_perm_lt hj]
        · simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
            slotPerm_inl, ↓reduceIte, slotPerm_inr_inr, m3Local_perm_ge hj]
    refine PerfectMatching.ext (Equiv.ext fun x ↦ ?_) (funext fun x ↦ ?_)
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have h1 := buildMatching_perm_slot hk ((swapSlotAD hk m (some i₀)).trans τ) πB (m3Local k)
        (swapSumAD (some i₀) s)
      have h2 := buildMatching_perm_slot hk τ πB (m3Local k) s
      have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
        rw [swapSumAD_involutive]
      rw [harg] at h1
      rw [h1, h2]
      simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply, hcomm s]
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have h1 := buildMatching_color_slot hk ((swapSlotAD hk m (some i₀)).trans τ) πB (m3Local k)
        (swapSumAD (some i₀) s)
      have h2 := buildMatching_color_slot hk τ πB (m3Local k) s
      have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
        rw [swapSumAD_involutive]
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · by_cases hi : i = i₀ <;> simp [swapSumAD, Function.Involutive.toPerm, hi]
      · simp [swapSumAD, Function.Involutive.toPerm]
      · by_cases hj : j.val < 3 <;> simp [swapSumAD, Function.Involutive.toPerm, hj]

/-- Swapping `A_i` with `D` leaves `buildLabeling hk τ bitsA (l3Local k)` unchanged whenever
`idx = none` or `idx = some i₀` with `bitsA i₀ = lbBit k`. -/
theorem buildLabeling_swapSlotAD_l3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (bitsA : Fin m → Fin (4 * k) → Bool)
    (idx : Option (Fin m)) (hidx : ∀ i₀, idx = some i₀ → bitsA i₀ = lbBit k) :
    buildLabeling hk ((swapSlotAD hk m idx).trans τ) bitsA (l3Local k) =
      buildLabeling hk τ bitsA (l3Local k) := by
  cases idx with
  | none => rw [swapSlotAD_none, Equiv.refl_trans]
  | some i₀ =>
    have hbi : bitsA i₀ = lbBit k := hidx i₀ rfl
    refine Labeling.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
        rw [swapSumAD_involutive]
      have h1 := buildLabeling_u_slot hk ((swapSlotAD hk m (some i₀)).trans τ) bitsA (l3Local k)
        (swapSumAD (some i₀) s)
      have h2 := buildLabeling_u_slot hk τ bitsA (l3Local k) s
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            l3Local_u_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega), hbi]
          congr 1; ext; dsimp; omega
        · simp [swapSumAD, Function.Involutive.toPerm, hi]
      · simp [swapSumAD, Function.Involutive.toPerm]
      · by_cases hj : j.val < 3
        · simp [swapSumAD, Function.Involutive.toPerm, hj]
        · simp [swapSumAD, Function.Involutive.toPerm, hj, l3Local_u_ge hj, hbi]
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
        rw [swapSumAD_involutive]
      have h1 := buildLabeling_v_slot hk ((swapSlotAD hk m (some i₀)).trans τ) bitsA (l3Local k)
        (swapSumAD (some i₀) s)
      have h2 := buildLabeling_v_slot hk τ bitsA (l3Local k) s
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            l3Local_v_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega), hbi, lbBit_flipHalf]
          congr 1; ext; dsimp; omega
        · simp [swapSumAD, Function.Involutive.toPerm, hi]
      · simp [swapSumAD, Function.Involutive.toPerm]
      · by_cases hj : j.val < 3
        · simp [swapSumAD, Function.Involutive.toPerm, hj]
        · simp [swapSumAD, Function.Involutive.toPerm, hj, l3Local_v_ge hj, hbi, lbBit_flipHalf]

/-- Swapping `B_i` with `D` always leaves `buildLabeling hk τ bitsA (l3Local k)` unchanged,
because both `B_i` and `D` carry `L_B`. -/
theorem buildLabeling_swapSlotBD_l3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (bitsA : Fin m → Fin (4 * k) → Bool)
    (idx : Option (Fin m)) :
    buildLabeling hk ((swapSlotBD hk m idx).trans τ) bitsA (l3Local k) =
      buildLabeling hk τ bitsA (l3Local k) := by
  cases idx with
  | none => rw [swapSlotBD_none, Equiv.refl_trans]
  | some i₀ =>
    refine Labeling.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
        rw [swapSumBD_involutive]
      have h1 := buildLabeling_u_slot hk ((swapSlotBD hk m (some i₀)).trans τ) bitsA (l3Local k)
        (swapSumBD (some i₀) s)
      have h2 := buildLabeling_u_slot hk τ bitsA (l3Local k) s
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · simp [swapSumBD, Function.Involutive.toPerm]
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            l3Local_u_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega)]
          congr 1; ext; dsimp; omega
        · simp [swapSumBD, Function.Involutive.toPerm, hi]
      · by_cases hj : j.val < 3
        · simp [swapSumBD, Function.Involutive.toPerm, hj]
        · simp [swapSumBD, Function.Involutive.toPerm, hj, l3Local_u_ge hj]
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
        rw [swapSumBD_involutive]
      have h1 := buildLabeling_v_slot hk ((swapSlotBD hk m (some i₀)).trans τ) bitsA (l3Local k)
        (swapSumBD (some i₀) s)
      have h2 := buildLabeling_v_slot hk τ bitsA (l3Local k) s
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · simp [swapSumBD, Function.Involutive.toPerm]
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            l3Local_v_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega)]
          congr 1; ext; dsimp; omega
        · simp [swapSumBD, Function.Involutive.toPerm, hi]
      · by_cases hj : j.val < 3
        · simp [swapSumBD, Function.Involutive.toPerm, hj]
        · simp [swapSumBD, Function.Involutive.toPerm, hj, l3Local_v_ge hj]

/-- Swapping `B_i` with `D` leaves `buildMatching hk τ πB (m3Local k)` unchanged whenever
`idx = none` or `idx = some i₀` with `πB i₀ = flipHalf k`. -/
theorem buildMatching_swapSlotBD_m3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (idx : Option (Fin m)) (hidx : ∀ i₀, idx = some i₀ → πB i₀ = flipHalf k) :
    buildMatching hk ((swapSlotBD hk m idx).trans τ) πB (m3Local k) =
      buildMatching hk τ πB (m3Local k) := by
  cases idx with
  | none => rw [swapSlotBD_none, Equiv.refl_trans]
  | some i₀ =>
    have hpi : πB i₀ = flipHalf k := hidx i₀ rfl
    have hcomm : ∀ s : SlotSum k m,
        swapSumBD (some i₀) (slotPerm πB (m3Local k) (swapSumBD (some i₀) s)) =
          slotPerm πB (m3Local k) s := by
      intro s
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · simp [swapSumBD, Function.Involutive.toPerm]
      · by_cases hi : i = i₀
        · subst hi
          simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
            slotPerm_inr_inr, slotPerm_inr_inl,
            m3Local_perm_ge (show ¬ ((⟨3 + j.val, by omega⟩ : Fin (4 * k + 3)).val < 3) by
              dsimp; omega), hpi]
          simp only [show ¬ (3 + (flipHalf k ⟨3 + j.val - 3, by omega⟩).val < 3) by omega,
            ↓reduceDIte]
          congr 3
          apply Fin.ext; dsimp only; rw [Nat.add_sub_cancel_left]
          exact congrArg (fun r ↦ (flipHalf k r).val) (Fin.ext (Nat.add_sub_cancel_left 3 j.val))
        · simp [swapSumBD, Function.Involutive.toPerm, hi]
      · by_cases hj : j.val < 3
        · simp [swapSumBD, Function.Involutive.toPerm, hj, m3Local_perm_lt hj]
        · simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
            slotPerm_inr_inl, ↓reduceIte, slotPerm_inr_inr, m3Local_perm_ge hj, hpi]
    refine PerfectMatching.ext (Equiv.ext fun x ↦ ?_) (funext fun x ↦ ?_)
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have h1 := buildMatching_perm_slot hk ((swapSlotBD hk m (some i₀)).trans τ) πB (m3Local k)
        (swapSumBD (some i₀) s)
      have h2 := buildMatching_perm_slot hk τ πB (m3Local k) s
      have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
        rw [swapSumBD_involutive]
      rw [harg] at h1
      rw [h1, h2]
      simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply, hcomm s]
    · set s := (slotEquiv hk m).symm (τ.symm x)
      have hx : x = τ (slotEquiv hk m s) := by simp [s]
      rw [hx]
      have h1 := buildMatching_color_slot hk ((swapSlotBD hk m (some i₀)).trans τ) πB (m3Local k)
        (swapSumBD (some i₀) s)
      have h2 := buildMatching_color_slot hk τ πB (m3Local k) s
      have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
          τ (slotEquiv hk m s) := by
        simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
        rw [swapSumBD_involutive]
      rw [harg] at h1
      rw [h1, h2]
      rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
      · simp [swapSumBD, Function.Involutive.toPerm]
      · by_cases hi : i = i₀
        · subst hi
          simp [swapSumBD, Function.Involutive.toPerm, hpi, lbColor_eq_ite, lbBit_flipHalf]
        · simp [swapSumBD, Function.Involutive.toPerm, hi]
      · by_cases hj : j.val < 3
        · simp [swapSumBD, Function.Involutive.toPerm, hj]
        · simp [swapSumBD, Function.Involutive.toPerm, hj, hpi, lbColor_eq_ite, lbBit_flipHalf]

/-! ### Local Parameterization of `D`-Consistent Labelings and Matchings -/

/-- Local labeling on `Fin (4 * k + 3)` agreeing with `L_3(H)` on `H` and assigned `b` on `D`
(consistent with `M_A(D)`). -/
def localLOfBits (k : ℕ) (b : Fin (4 * k) → Bool) : Labeling (4 * k + 3) where
  u j := if h : j.val < 3 then true else b ⟨j.val - 3, by omega⟩
  v j := if h : j.val < 3 then false else b (flipHalf k ⟨j.val - 3, by omega⟩)

/-- Every `localLOfBits k b` satisfies `IsConsistentLocalL k`. -/
theorem isConsistentLocalL_localLOfBits (k : ℕ) (b : Fin (4 * k) → Bool) :
    IsConsistentLocalL k (localLOfBits k b) := by
  rw [isConsistentLocalL_iff]
  refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
  · simp [localLOfBits, j.isLt]
  · simp only [localLOfBits, show ¬ (3 + r.val < 3) by omega,
      show ¬ (3 + (flipHalf k r).val < 3) by omega, ↓reduceDIte]
    have h1 : (⟨3 + r.val - 3, by omega⟩ : Fin (4 * k)) = r := Fin.ext (by dsimp; omega)
    have h2 : (⟨3 + (flipHalf k r).val - 3, by omega⟩ : Fin (4 * k)) = flipHalf k r :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, flipHalf_involutive]

/-- Every `IsConsistentLocalL k LC` equals `localLOfBits k (fun r ↦ LC.u ⟨3 + r.val, _⟩)`. -/
theorem eq_localLOfBits_of_consistent {k : ℕ} {LC : Labeling (4 * k + 3)}
    (hLC : IsConsistentLocalL k LC) :
    LC = localLOfBits k (fun r ↦ LC.u ⟨3 + r.val, by omega⟩) := by
  rw [isConsistentLocalL_iff] at hLC
  ext j
  · simp only [localLOfBits]
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte]
      exact (hLC.1 ⟨j.val, hj⟩).1
    · simp only [hj, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  · simp only [localLOfBits]
    by_cases hj : j.val < 3
    · simp only [hj, ↓reduceDIte]
      exact (hLC.1 ⟨j.val, hj⟩).2
    · simp only [hj, ↓reduceDIte]
      have hD := hLC.2 (flipHalf k ⟨j.val - 3, by omega⟩)
      have hj' : (⟨3 + (flipHalf k (flipHalf k ⟨j.val - 3, by omega⟩)).val, by omega⟩ :
          Fin (4 * k + 3)) = j := by
        apply Fin.ext; dsimp only; rw [flipHalf_involutive]; dsimp; omega
      rw [hj'] at hD
      exact hD.symm

/-- `localLOfBits k (lbBit k) = l3Local k`. -/
theorem localLOfBits_lbBit (k : ℕ) : localLOfBits k (lbBit k) = l3Local k := by
  ext j
  · by_cases hj : j.val < 3
    · simp [localLOfBits, hj, l3Local_u_lt hj]
    · simp [localLOfBits, hj, l3Local_u_ge hj]
  · by_cases hj : j.val < 3
    · simp [localLOfBits, hj, l3Local_v_lt hj]
    · simp [localLOfBits, hj, l3Local_v_ge hj, lbBit_flipHalf]

/-- Local matching on `Fin (4 * k + 3)` agreeing with `M_3(H)` on `H` and assigned `π` on `D`
(consistent with `L_B(D)`). -/
def localMOfPerm (k : ℕ) (π : Equiv.Perm (Fin (4 * k))) : PerfectMatching (4 * k + 3) where
  perm :=
    { toFun := fun j ↦
        if h : j.val < 3 then j
        else ⟨3 + (π ⟨j.val - 3, by omega⟩).val, by omega⟩
      invFun := fun j ↦
        if h : j.val < 3 then j
        else ⟨3 + (π.symm ⟨j.val - 3, by omega⟩).val, by omega⟩
      left_inv := fun j ↦ by
        by_cases h : j.val < 3
        · simp [h]
        · simp only [h, show ¬ (3 + (π ⟨j.val - 3, by omega⟩).val < 3) by omega, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have h1 : (⟨3 + (π ⟨j.val - 3, by omega⟩).val - 3, by omega⟩ : Fin (4 * k)) =
              π ⟨j.val - 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun j ↦ by
        by_cases h : j.val < 3
        · simp [h]
        · simp only [h, show ¬ (3 + (π.symm ⟨j.val - 3, by omega⟩).val < 3) by omega, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have h1 : (⟨3 + (π.symm ⟨j.val - 3, by omega⟩).val - 3, by omega⟩ : Fin (4 * k)) =
              π.symm ⟨j.val - 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, Equiv.apply_symm_apply]; dsimp; omega }
  color := fun j ↦
    if h : j.val < 3 then .red
    else lbColor k ⟨j.val - 3, by omega⟩ (π ⟨j.val - 3, by omega⟩)

/-- Every `localMOfPerm k π` satisfies `IsConsistentLocalM k`. -/
theorem isConsistentLocalM_localMOfPerm (k : ℕ) (π : Equiv.Perm (Fin (4 * k))) :
    IsConsistentLocalM k (localMOfPerm k π) := by
  rw [isConsistentLocalM_iff]
  refine ⟨fun j ↦ ⟨by simp [localMOfPerm, j.isLt], by simp [localMOfPerm, j.isLt]⟩, fun r ↦ ?_⟩
  refine ⟨π r, ?_, ?_⟩
  · simp only [localMOfPerm, Equiv.coe_fn_mk, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte]
    apply Fin.ext; dsimp only
    have h1 : (⟨3 + r.val - 3, by omega⟩ : Fin (4 * k)) = r := Fin.ext (by dsimp; omega)
    rw [h1]
  · simp only [localMOfPerm, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte]
    have h1 : (⟨3 + r.val - 3, by omega⟩ : Fin (4 * k)) = r := Fin.ext (by dsimp; omega)
    rw [h1]

/-- Every `IsConsistentLocalM k MC` equals `localMOfPerm k π` for some `π : Equiv.Perm (Fin (4*k))`.
-/
theorem exists_eq_localMOfPerm_of_consistent {k : ℕ} {MC : PerfectMatching (4 * k + 3)}
    (hMC : IsConsistentLocalM k MC) :
    ∃ π : Equiv.Perm (Fin (4 * k)), MC = localMOfPerm k π := by
  classical
  rw [isConsistentLocalM_iff] at hMC
  choose f hf_perm hf_col using hMC.2
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have h1 := hf_perm r₁
    have h2 := hf_perm r₂
    rw [h] at h1
    have hinj := MC.perm.injective (h1.trans h2.symm)
    have hval := congrArg Fin.val hinj
    exact Fin.ext (by dsimp at hval; omega)
  let π : Equiv.Perm (Fin (4 * k)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, PerfectMatching.ext (Equiv.ext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
  · by_cases hj : j.val < 3
    · have hH := (hMC.1 ⟨j.val, hj⟩).1
      have hj' : (⟨j.val, by omega⟩ : Fin (4 * k + 3)) = j := Fin.ext rfl
      rw [hj'] at hH
      simp [localMOfPerm, hj, hH]
    · have hD := hf_perm ⟨j.val - 3, by omega⟩
      have hj' : (⟨3 + (j.val - 3), by omega⟩ : Fin (4 * k + 3)) = j := Fin.ext (by dsimp; omega)
      rw [hj'] at hD
      simp [localMOfPerm, hj, π, hD]
  · by_cases hj : j.val < 3
    · have hH := (hMC.1 ⟨j.val, hj⟩).2
      have hj' : (⟨j.val, by omega⟩ : Fin (4 * k + 3)) = j := Fin.ext rfl
      rw [hj'] at hH
      simp [localMOfPerm, hj, hH]
    · have hD := hf_col ⟨j.val - 3, by omega⟩
      have hj' : (⟨3 + (j.val - 3), by omega⟩ : Fin (4 * k + 3)) = j := Fin.ext (by dsimp; omega)
      rw [hj'] at hD
      simp [localMOfPerm, hj, π, hD]

/-- `localMOfPerm k (flipHalf k) = m3Local k`. -/
theorem localMOfPerm_flipHalf (k : ℕ) : localMOfPerm k (flipHalf k) = m3Local k := by
  refine PerfectMatching.ext (Equiv.ext fun j ↦ ?_) (funext fun j ↦ ?_)
  · by_cases hj : j.val < 3
    · simp [localMOfPerm, hj, m3Local_perm_lt hj]
    · simp [localMOfPerm, hj, m3Local_perm_ge hj]
  · by_cases hj : j.val < 3
    · simp [localMOfPerm, hj]
    · simp [localMOfPerm, lbColor_eq_ite, lbBit_flipHalf]

/-! ### Coordinate-Slice Bijections Linking `pL`/`pM` Under Swaps to Product Spaces -/

/-- Canonical embedding `Option (Fin m) ≃ Fin (m + 1)` (`none ↦ 0`, `some i ↦ i.succ`). -/
def optFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun j := Fin.cases none some j
  left_inv x := by cases x <;> simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

/-- `optFinEquiv m none = 0`. -/
@[simp] theorem optFinEquiv_none (m : ℕ) : optFinEquiv m none = 0 := by rfl

/-- `optFinEquiv m (some i) = i.succ`. -/
@[simp] theorem optFinEquiv_some (m : ℕ) (i : Fin m) : optFinEquiv m (some i) = i.succ := by rfl

/-- Assemble a full labeling from `(m + 1)` block assignments `x : Fin (m + 1) → Fin (4*k) → Bool`,
putting `x 0` on `D` and `x i.succ` on `A_i`. -/
def buildLabelingProd {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (x : Fin (m + 1) → Fin (4 * k) → Bool) :
    ValidLabeling (nParam k m) :=
  ⟨buildLabeling hk τ (fun i ↦ x i.succ) (localLOfBits k (x 0)),
    buildLabeling_isOddParityValid hk τ _ (isOddParityValid_of_consistentLocalL
      (isConsistentLocalL_localLOfBits k (x 0)))⟩

/-- Slice identity: for any `idx : Option (Fin m)` and `b : Fin (4*k) → Bool`, the number of
`bitsA` making `buildLabeling ((swapSlotAD idx).trans τ) bitsA (localLOfBits b)` land in `vL`
equals the slice count `|{x ∈ Y | x (optFinEquiv m idx) = b}|`. -/
theorem card_filter_pL_swapAD_eq_slice {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (idx : Option (Fin m)) (b : Fin (4 * k) → Bool) :
    (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
      vL ⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bitsA (localLOfBits k b),
        buildLabeling_isOddParityValid hk _ bitsA
          (isOddParityValid_of_consistentLocalL
            (isConsistentLocalL_localLOfBits k b))⟩ = true).card =
    ((Finset.univ.filter fun x : Fin (m + 1) → Fin (4 * k) → Bool ↦
        vL (buildLabelingProd hk τ x) = true).filter fun x ↦ x (optFinEquiv m idx) = b).card := by
  classical
  let toX (bitsA : Fin m → Fin (4 * k) → Bool) : Fin (m + 1) → Fin (4 * k) → Bool :=
    match idx with
    | none => Fin.cons b bitsA
    | some i₀ => Fin.cons (bitsA i₀) (Function.update bitsA i₀ b)
  have hbuild_eq : ∀ bitsA : Fin m → Fin (4 * k) → Bool,
      buildLabeling hk ((swapSlotAD hk m idx).trans τ) bitsA (localLOfBits k b) =
        (buildLabelingProd hk τ (toX bitsA)).1 := by
    intro bitsA
    cases idx with
    | none =>
      rw [swapSlotAD_none, Equiv.refl_trans]
      dsimp only [buildLabelingProd, toX]
      simp only [Fin.cons_succ, Fin.cons_zero]
    | some i₀ =>
      refine Labeling.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
      · set s := (slotEquiv hk m).symm (τ.symm x)
        have hx : x = τ (slotEquiv hk m s) := by simp [s]
        rw [hx]
        have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
            τ (slotEquiv hk m s) := by
          simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
          rw [swapSumAD_involutive]
        have h1 := buildLabeling_u_slot hk ((swapSlotAD hk m (some i₀)).trans τ) bitsA
          (localLOfBits k b) (swapSumAD (some i₀) s)
        have h2 := buildLabeling_u_slot hk τ (fun i ↦ toX bitsA i.succ)
          (localLOfBits k (toX bitsA 0)) s
        rw [harg] at h1
        dsimp only [buildLabelingProd]
        rw [h1, h2]
        rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
        · by_cases hi : i = i₀
          · subst hi
            simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
              localLOfBits, show ¬ (3 + j.val < 3) by omega, ↓reduceDIte, toX, Fin.cons_succ,
              Function.update_self]
            congr 1; ext; dsimp; omega
          · simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hi, ↓reduceIte, toX,
              Fin.cons_succ, Function.update_of_ne hi]
        · simp [swapSumAD, Function.Involutive.toPerm]
        · by_cases hj : j.val < 3
          · simp [swapSumAD, Function.Involutive.toPerm, hj, localLOfBits]
          · simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
              localLOfBits, toX, Fin.cons_zero]
      · set s := (slotEquiv hk m).symm (τ.symm x)
        have hx : x = τ (slotEquiv hk m s) := by simp [s]
        rw [hx]
        have harg : ((swapSlotAD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumAD (some i₀) s)) =
            τ (slotEquiv hk m s) := by
          simp only [Equiv.trans_apply, swapSlotAD, Equiv.symm_apply_apply]
          rw [swapSumAD_involutive]
        have h1 := buildLabeling_v_slot hk ((swapSlotAD hk m (some i₀)).trans τ) bitsA
          (localLOfBits k b) (swapSumAD (some i₀) s)
        have h2 := buildLabeling_v_slot hk τ (fun i ↦ toX bitsA i.succ)
          (localLOfBits k (toX bitsA 0)) s
        rw [harg] at h1
        dsimp only [buildLabelingProd]
        rw [h1, h2]
        rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
        · by_cases hi : i = i₀
          · subst hi
            simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
              localLOfBits, show ¬ (3 + j.val < 3) by omega, ↓reduceDIte, toX, Fin.cons_succ,
              Function.update_self]
            congr 2; ext; dsimp; omega
          · simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hi, ↓reduceIte, toX,
              Fin.cons_succ, Function.update_of_ne hi]
        · simp [swapSumAD, Function.Involutive.toPerm]
        · by_cases hj : j.val < 3
          · simp [swapSumAD, Function.Involutive.toPerm, hj, localLOfBits]
          · simp only [swapSumAD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
              localLOfBits, toX, Fin.cons_zero]
  refine Finset.card_bij (fun bitsA _ ↦ toX bitsA) ?_ ?_ ?_
  · intro bitsA hbits
    have hv := (Finset.mem_filter.mp hbits).2
    have hsub : (⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bitsA (localLOfBits k b),
        buildLabeling_isOddParityValid hk _ bitsA
          (isOddParityValid_of_consistentLocalL (isConsistentLocalL_localLOfBits k b))⟩ :
        ValidLabeling (nParam k m)) = buildLabelingProd hk τ (toX bitsA) :=
      Subtype.ext (hbuild_eq bitsA)
    rw [hsub] at hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    cases idx with
    | none => simp [toX]
    | some i₀ => simp [toX]
  · intro a₁ _ a₂ _ heq
    cases idx with
    | none =>
      ext i j
      have hs := congrFun (congrFun heq i.succ) j
      simpa only [toX, Fin.cons_succ] using hs
    | some i₀ =>
      ext i j
      by_cases hi : i = i₀
      · subst hi
        have h0 := congrFun (congrFun heq 0) j
        simpa only [toX, Fin.cons_zero] using h0
      · have hs := congrFun (congrFun heq i.succ) j
        simpa only [toX, Fin.cons_succ, Function.update_of_ne hi] using hs
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxY, hxb⟩
    have hvx : vL (buildLabelingProd hk τ x) = true := (Finset.mem_filter.mp hxY).2
    let bitsA : Fin m → Fin (4 * k) → Bool :=
      match idx with
      | none => fun i ↦ x i.succ
      | some i₀ => Function.update (fun i ↦ x i.succ) i₀ (x 0)
    have htoX : toX bitsA = x := by
      cases idx with
      | none =>
        simp only [optFinEquiv_none] at hxb
        ext j r
        refine Fin.cases ?_ ?_ j
        · simpa only [toX, Fin.cons_zero] using congrFun hxb.symm r
        · intro i; simp only [toX, bitsA, Fin.cons_succ]
      | some i₀ =>
        simp only [optFinEquiv_some] at hxb
        ext j r
        refine Fin.cases ?_ ?_ j
        · simp only [toX, bitsA, Fin.cons_zero, Function.update_self]
        · intro i
          by_cases hi : i = i₀
          · subst hi
            simpa only [toX, Fin.cons_succ, Function.update_self] using congrFun hxb.symm r
          · simp only [toX, bitsA, Fin.cons_succ, Function.update_of_ne hi]
    refine ⟨bitsA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoX⟩
    have hsub : (⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bitsA (localLOfBits k b),
        buildLabeling_isOddParityValid hk _ bitsA
          (isOddParityValid_of_consistentLocalL (isConsistentLocalL_localLOfBits k b))⟩ :
        ValidLabeling (nParam k m)) = buildLabelingProd hk τ x := by
      rw [← htoX]
      exact Subtype.ext (hbuild_eq bitsA)
    rw [hsub]
    exact hvx

/-- Assemble a full matching from `(m + 1)` block permutations
`x : Fin (m + 1) → Equiv.Perm (Fin (4 * k))`, putting `x 0` on `D` and `x i.succ` on `B_i`. -/
def buildMatchingProd {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (x : Fin (m + 1) → Equiv.Perm (Fin (4 * k))) :
    OddRedMatching (nParam k m) :=
  ⟨buildMatching hk τ (fun i ↦ x i.succ) (localMOfPerm k (x 0)),
    buildMatching_isOddRed hk τ _ (isOddRed_of_consistentLocalM
      (isConsistentLocalM_localMOfPerm k (x 0)))⟩

/-- Slice identity for `pM` under `swapSlotBD`. -/
theorem card_filter_pM_swapBD_eq_slice {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (idx : Option (Fin m)) (π : Equiv.Perm (Fin (4 * k))) :
    (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
      uM ⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) πB (localMOfPerm k π),
        buildMatching_isOddRed hk _ πB
          (isOddRed_of_consistentLocalM (isConsistentLocalM_localMOfPerm k π))⟩ = true).card =
    ((Finset.univ.filter fun x : Fin (m + 1) → Equiv.Perm (Fin (4 * k)) ↦
        uM (buildMatchingProd hk τ x) = true).filter fun x ↦ x (optFinEquiv m idx) = π).card := by
  classical
  let toX (πB : Fin m → Equiv.Perm (Fin (4 * k))) : Fin (m + 1) → Equiv.Perm (Fin (4 * k)) :=
    match idx with
    | none => Fin.cons π πB
    | some i₀ => Fin.cons (πB i₀) (Function.update πB i₀ π)
  have hbuild_eq : ∀ πB : Fin m → Equiv.Perm (Fin (4 * k)),
      buildMatching hk ((swapSlotBD hk m idx).trans τ) πB (localMOfPerm k π) =
        (buildMatchingProd hk τ (toX πB)).1 := by
    intro πB
    cases idx with
    | none =>
      rw [swapSlotBD_none, Equiv.refl_trans]
      dsimp only [buildMatchingProd, toX]
      simp only [Fin.cons_succ, Fin.cons_zero]
    | some i₀ =>
      have hcomm : ∀ s : SlotSum k m,
          swapSumBD (some i₀) (slotPerm πB (localMOfPerm k π) (swapSumBD (some i₀) s)) =
            slotPerm (fun i ↦ toX πB i.succ) (localMOfPerm k (toX πB 0)) s := by
        intro s
        rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
        · simp [swapSumBD, Function.Involutive.toPerm]
        · by_cases hi : i = i₀
          · subst hi
            simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
              slotPerm_inr_inr, slotPerm_inr_inl, localMOfPerm, show ¬ (3 + j.val < 3) by omega,
              ↓reduceDIte, toX, Fin.cons_succ, Function.update_self]
            simp only [show ¬ (3 + (π ⟨3 + j.val - 3, by omega⟩).val < 3) by omega, ↓reduceDIte]
            congr 3
            apply Fin.ext; dsimp only; rw [Nat.add_sub_cancel_left]
            exact congrArg (fun r ↦ (π r).val) (Fin.ext (Nat.add_sub_cancel_left 3 j.val))
          · simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hi, ↓reduceIte,
              slotPerm_inr_inl, toX, Fin.cons_succ, Function.update_of_ne hi]
        · by_cases hj : j.val < 3
          · simp [swapSumBD, Function.Involutive.toPerm, hj, localMOfPerm]
          · simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
              slotPerm_inr_inl, ↓reduceIte, slotPerm_inr_inr, localMOfPerm, toX, Fin.cons_zero]
      refine PerfectMatching.ext (Equiv.ext fun x ↦ ?_) (funext fun x ↦ ?_)
      · set s := (slotEquiv hk m).symm (τ.symm x)
        have hx : x = τ (slotEquiv hk m s) := by simp [s]
        rw [hx]
        have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
            τ (slotEquiv hk m s) := by
          simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
          rw [swapSumBD_involutive]
        have h1 := buildMatching_perm_slot hk ((swapSlotBD hk m (some i₀)).trans τ) πB
          (localMOfPerm k π) (swapSumBD (some i₀) s)
        have h2 := buildMatching_perm_slot hk τ (fun i ↦ toX πB i.succ)
          (localMOfPerm k (toX πB 0)) s
        rw [harg] at h1
        dsimp only [buildMatchingProd]
        rw [h1, h2]
        simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply, hcomm s]
      · set s := (slotEquiv hk m).symm (τ.symm x)
        have hx : x = τ (slotEquiv hk m s) := by simp [s]
        rw [hx]
        have harg : ((swapSlotBD hk m (some i₀)).trans τ) (slotEquiv hk m (swapSumBD (some i₀) s)) =
            τ (slotEquiv hk m s) := by
          simp only [Equiv.trans_apply, swapSlotBD, Equiv.symm_apply_apply]
          rw [swapSumBD_involutive]
        have h1 := buildMatching_color_slot hk ((swapSlotBD hk m (some i₀)).trans τ) πB
          (localMOfPerm k π) (swapSumBD (some i₀) s)
        have h2 := buildMatching_color_slot hk τ (fun i ↦ toX πB i.succ)
          (localMOfPerm k (toX πB 0)) s
        rw [harg] at h1
        dsimp only [buildMatchingProd]
        rw [h1, h2]
        rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
        · simp [swapSumBD, Function.Involutive.toPerm]
        · by_cases hi : i = i₀
          · subst hi
            simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte,
              localMOfPerm, show ¬ (3 + j.val < 3) by omega, ↓reduceDIte, toX, Fin.cons_succ,
              Function.update_self]
            have h1 : (⟨3 + j.val - 3, by omega⟩ : Fin (4 * k)) = j := Fin.ext (by dsimp; omega)
            rw [h1]
          · simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hi, ↓reduceIte, toX,
              Fin.cons_succ, Function.update_of_ne hi]
        · by_cases hj : j.val < 3
          · simp [swapSumBD, Function.Involutive.toPerm, hj, localMOfPerm]
          · simp only [swapSumBD, Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte,
              localMOfPerm, toX, Fin.cons_zero]
  refine Finset.card_bij (fun πB _ ↦ toX πB) ?_ ?_ ?_
  · intro πB hπB
    have hu := (Finset.mem_filter.mp hπB).2
    have hsub : (⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) πB (localMOfPerm k π),
        buildMatching_isOddRed hk _ πB
          (isOddRed_of_consistentLocalM (isConsistentLocalM_localMOfPerm k π))⟩ :
        OddRedMatching (nParam k m)) = buildMatchingProd hk τ (toX πB) :=
      Subtype.ext (hbuild_eq πB)
    rw [hsub] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
    cases idx with
    | none => simp [toX]
    | some i₀ => simp [toX]
  · intro a₁ _ a₂ _ heq
    cases idx with
    | none =>
      funext i; apply Equiv.ext; intro j
      have hs := congrArg (fun f : Equiv.Perm (Fin (4 * k)) ↦ f j) (congrFun heq i.succ)
      simpa only [toX, Fin.cons_succ] using hs
    | some i₀ =>
      funext i; apply Equiv.ext; intro j
      by_cases hi : i = i₀
      · subst hi
        have h0 := congrArg (fun f : Equiv.Perm (Fin (4 * k)) ↦ f j) (congrFun heq 0)
        simpa only [toX, Fin.cons_zero] using h0
      · have hs := congrArg (fun f : Equiv.Perm (Fin (4 * k)) ↦ f j) (congrFun heq i.succ)
        simpa only [toX, Fin.cons_succ, Function.update_of_ne hi] using hs
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxY, hxπ⟩
    have hux : uM (buildMatchingProd hk τ x) = true := (Finset.mem_filter.mp hxY).2
    let πB : Fin m → Equiv.Perm (Fin (4 * k)) :=
      match idx with
      | none => fun i ↦ x i.succ
      | some i₀ => Function.update (fun i ↦ x i.succ) i₀ (x 0)
    have htoX : toX πB = x := by
      cases idx with
      | none =>
        simp only [optFinEquiv_none] at hxπ
        funext j; apply Equiv.ext; intro r
        refine Fin.cases ?_ ?_ j
        · have h0 := congrArg (fun f : Equiv.Perm (Fin (4 * k)) ↦ f r) hxπ.symm
          simpa only [toX, Fin.cons_zero] using h0
        · intro i; simp only [toX, πB, Fin.cons_succ]
      | some i₀ =>
        simp only [optFinEquiv_some] at hxπ
        funext j; apply Equiv.ext; intro r
        refine Fin.cases ?_ ?_ j
        · simp only [toX, πB, Fin.cons_zero, Function.update_self]
        · intro i
          by_cases hi : i = i₀
          · subst hi
            have hs := congrArg (fun f : Equiv.Perm (Fin (4 * k)) ↦ f r) hxπ.symm
            simpa only [toX, Fin.cons_succ, Function.update_self] using hs
          · simp only [toX, πB, Fin.cons_succ, Function.update_of_ne hi]
    refine ⟨πB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htoX⟩
    have hsub : (⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) πB (localMOfPerm k π),
        buildMatching_isOddRed hk _ πB
          (isOddRed_of_consistentLocalM (isConsistentLocalM_localMOfPerm k π))⟩ :
        OddRedMatching (nParam k m)) = buildMatchingProd hk τ x := by
      rw [← htoX]
      exact Subtype.ext (hbuild_eq πB)
    rw [hsub]
    exact hux

/-- Generator set `P(M, L)` of all sampling tuples `(τ, πB, bitsA)` generating `(M, L)` under `μ₃`
(`parts/proof.tex:962`). -/
def genSet {k : ℕ} (hk : 0 < k) (m : ℕ)
    (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)) :
    Finset (Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
      (Fin m → Fin (4 * k) → Bool)) :=
  Finset.univ.filter fun p ↦
    buildMatching hk p.1 p.2.1 (m3Local k) = M.1 ∧ buildLabeling hk p.1 p.2.2 (l3Local k) = L.1

/-- Membership characterization for `genSet`. -/
theorem mem_genSet_iff {k : ℕ} (hk : 0 < k) (m : ℕ)
    (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m))
    (p : Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
      (Fin m → Fin (4 * k) → Bool)) :
    p ∈ genSet hk m M L ↔
      buildMatching hk p.1 p.2.1 (m3Local k) = M.1 ∧
        buildLabeling hk p.1 p.2.2 (l3Local k) = L.1 := by
  simp [genSet]

/-- Equality of `genSet` with the filtered universal finset. -/
theorem genSet_eq_filter {k : ℕ} (hk : 0 < k) (m : ℕ)
    (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)) :
    genSet hk m M L = Finset.univ.filter fun p ↦
      buildMatching hk p.1 p.2.1 (m3Local k) = M.1 ∧
        buildLabeling hk p.1 p.2.2 (l3Local k) = L.1 := by rfl

end Papers.arxiv_2211_09106
