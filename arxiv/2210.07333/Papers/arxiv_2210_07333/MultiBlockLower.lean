module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2210_07333.AdversarialLower
public import Papers.arxiv_2210_07333.RandomOrderLowerLemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Block Hard Instance and Large-Gap Random-Order Impossibility (`γ ∈ (1 / 100, 1)`)

This module constructs the multi-block private/public instance family `multiBlockInstance` and
proves the large-gap regime (`γ ∈ (1 / 100, 1)`) of Theorem 3.1 (`thm:lower`) and Theorem 1.5
(`thm:main_lower`, `main.tex:212-214, 445-451`) of Hajiaghayi, Khani, Panigrahi, and Springer
(`arXiv:2210.07333`).

In the single-block analysis (`main.tex:533`), the step `5 / (24 γ) - 1 > 0` restricts the
single-block construction to small `γ`. Partitioning `n` agents into `B = ⌊n / √n⌋` independent
blocks of size `r = ⌊√n⌋` (each with `k` block-public items and `r - 1` private item types of
size `k`) and combining Chebyshev negative correlation (`powersetCard_no_block_full_le`,
`powersetCard_all_blocks_hit_le`) with an `(R + 1)`-way swap Yao argument establishes the same
`Ω((ln n) / γ)` lower bound across all `γ ∈ (1 / 100, 1)` unconditionally under standard Lean
axioms.

## Main definitions

- `Papers.arxiv_2210_07333.multiBlockInstance`

## Main results

- `Papers.arxiv_2210_07333.optInt_multiBlockInstance`
- `Papers.arxiv_2210_07333.optFrac_multiBlockInstance`
- `Papers.arxiv_2210_07333.thm_lower_large_gamma`
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Auxiliary Helpers -/

/-- For any Santa Claus instance with `n * k` items and `n ≥ 1` agents, `optFrac ≤ k`. -/
private theorem optFrac_le_of_mul {n k : ℕ} [NeZero n] (inst : SantaClausInstance (n * k) n) :
    optFrac inst ≤ (k : ℝ) := by
  refine optFrac_le inst fun x hx ↦ ?_
  have hsum : ∑ i : Fin n, agentValue inst x i ≤ ((n * k : ℕ) : ℝ) := by
    simp_rw [agentValue_eq_sum]
    rw [Finset.sum_comm]
    calc ∑ t : Fin (n * k), ∑ i : Fin n, inst.val t i * x t i
        ≤ ∑ t : Fin (n * k), ∑ i : Fin n, x t i := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          calc inst.val t i * x t i ≤ 1 * x t i :=
                mul_le_mul_of_nonneg_right (inst.val_le_one t i) (hx.nonneg t i)
            _ = x t i := one_mul _
      _ ≤ ∑ _t : Fin (n * k), (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hx.sum_le_one t
      _ = ((n * k : ℕ) : ℝ) := by simp
  have hmin : (n : ℝ) * minAgentValue inst x ≤ ∑ i : Fin n, agentValue inst x i := by
    calc (n : ℝ) * minAgentValue inst x
        = ∑ _i : Fin n, minAgentValue inst x := by simp
      _ ≤ ∑ i : Fin n, agentValue inst x i :=
        Finset.sum_le_sum fun i _ ↦ minAgentValue_le inst x i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnk : ((n * k : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) := by push_cast; ring
  nlinarith

/-- Pigeonhole on a finite type: if the average of `f` is `≤ B`, some point satisfies `f x ≤ B`. -/
private theorem exists_le_of_avg_le_mb {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {B : ℝ}
    (h : (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a ≤ B) :
    ∃ a : α, f a ≤ B := by
  by_contra hnot
  push Not at hnot
  have hsum_gt : ∑ _a : α, B < ∑ a : α, f a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hnot a
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hB : ∑ _a : α, B = (Fintype.card α : ℝ) * B := by simp
  rw [hB] at hsum_gt
  have havg_gt : B < (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
    have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hN_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
  linarith

private theorem log_three_le_two_mb : Real.log (3 : ℝ) ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log (3 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
    _ = 2 := Real.log_exp 2

/-! ### Multi-Block Hard Instance Family -/

/-- Multi-block private/public Santa Claus instance on `n` agents and `n * k` items, partitioning
the first `B * r` agents into `B` independent blocks of size `r`:
- in block `b < B`, item-block `b * r` contains `k` **block-public** items valued at `1` by all
  `r` agents in block `b` (and `0` outside);
- for `1 ≤ c < r`, item-block `b * r + c` contains `k` **private** items valued at `1` solely by
  agent `b * r + (ρ b c)` and `0` by every other agent;
- leftover agents `u ≥ B * r` each receive `k` private items in item-block `u`.

Agent `b * r + (ρ b 0)` is the unique public agent of block `b`. -/
def multiBlockInstance (n k B r : ℕ) (hr : 0 < r)
    (ρ : Fin B → Equiv.Perm (Fin r)) : SantaClausInstance (n * k) n where
  val t i :=
    let u := t.val / k
    if hu : u < B * r then
      let b : Fin B := ⟨u / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩
      let c : Fin r := ⟨u % r, Nat.mod_lt u hr⟩
      if c.val = 0 then
        if i.val / r = b.val then 1 else 0
      else
        if i.val = b.val * r + (ρ b c).val then 1 else 0
    else
      if i.val = u then 1 else 0
  val_mem t i := by
    dsimp only
    split_ifs <;> norm_num

private theorem multiBlockInstance_val_block_public {n k B r : ℕ} (hr : 0 < r)
    (ρ : Fin B → Equiv.Perm (Fin r)) {t : Fin (n * k)} {b : Fin B}
    (ht : t.val / k = b.val * r) (i : Fin n) :
    (multiBlockInstance n k B r hr ρ).val t i = if i.val / r = b.val then 1 else 0 := by
  unfold multiBlockInstance
  have hu : t.val / k < B * r := by
    rw [ht]
    calc b.val * r < (b.val + 1) * r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hr
      _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
  have hdiv : (t.val / k) / r = b.val := by rw [ht, Nat.mul_div_cancel _ hr]
  have hmod : (t.val / k) % r = 0 := by rw [ht, Nat.mul_mod_left]
  simp [hu, hdiv, hmod]

private theorem multiBlockInstance_val_block_private {n k B r : ℕ} (hr : 0 < r)
    (ρ : Fin B → Equiv.Perm (Fin r)) {t : Fin (n * k)} {b : Fin B} {c : Fin r}
    (hc : c.val ≠ 0) (ht : t.val / k = b.val * r + c.val) (i : Fin n) :
    (multiBlockInstance n k B r hr ρ).val t i =
      if i.val = b.val * r + (ρ b c).val then 1 else 0 := by
  unfold multiBlockInstance
  have hu : t.val / k < B * r := by
    rw [ht]
    calc b.val * r + c.val < b.val * r + r := Nat.add_lt_add_left c.isLt _
      _ = (b.val + 1) * r := by ring
      _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
  have hdiv : (t.val / k) / r = b.val := by
    rw [ht, mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, add_zero]
  have hmod : (t.val / k) % r = c.val := by
    rw [ht, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hb_eq : (⟨(t.val / k) / r,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩ : Fin B) = b := Fin.ext hdiv
  have hc_eq : (⟨(t.val / k) % r, Nat.mod_lt (t.val / k) hr⟩ : Fin r) = c := Fin.ext hmod
  simp only [hu, dite_true]
  change (if (t.val / k) % r = 0 then _
    else if i.val = (t.val / k) / r * r +
      (ρ ⟨(t.val / k) / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩
        ⟨(t.val / k) % r, Nat.mod_lt (t.val / k) hr⟩).val then 1 else 0) = _
  have hmod_ne : (t.val / k) % r ≠ 0 := by rwa [hmod]
  simp only [hmod_ne, ite_false]
  rw [hb_eq, hc_eq, hdiv]

private theorem multiBlockInstance_val_dummy {n k B r : ℕ} (hr : 0 < r)
    (ρ : Fin B → Equiv.Perm (Fin r)) {t : Fin (n * k)} (hu : B * r ≤ t.val / k) (i : Fin n) :
    (multiBlockInstance n k B r hr ρ).val t i = if i.val = t.val / k then 1 else 0 := by
  unfold multiBlockInstance
  have hnot : ¬ t.val / k < B * r := not_lt.mpr hu
  simp [hnot]

/-- The integral optimum of `multiBlockInstance` equals `k` whenever `B * r ≤ n`. -/
theorem optInt_multiBlockInstance {n k B r : ℕ} [NeZero n] (hr : 0 < r) (hBr : B * r ≤ n)
    (ρ : Fin B → Equiv.Perm (Fin r)) :
    optInt (multiBlockInstance n k B r hr ρ) = (k : ℝ) := by
  apply le_antisymm
  · exact (optInt_le_optFrac _).trans (optFrac_le_of_mul _)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using optInt_nonneg (multiBlockInstance n 0 B r hr ρ)
    · let a : Fin (n * k) → Option (Fin n) := fun t ↦
        let u := t.val / k
        if hu : u < B * r then
          let b : Fin B := ⟨u / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩
          let c : Fin r := ⟨u % r, Nat.mod_lt u hr⟩
          some ⟨b.val * r + (ρ b c).val, by
            calc b.val * r + (ρ b c).val < b.val * r + r := Nat.add_lt_add_left (ρ b c).isLt _
              _ = (b.val + 1) * r := by ring
              _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
              _ ≤ n := hBr⟩
        else
          some ⟨u, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm n k))⟩
      refine (le_optInt _ a).trans' ?_
      refine le_minAgentValue _ _ fun i ↦ ?_
      rw [agentValue_intAllocToFrac]
      let j_i : Fin n :=
        if hi : i.val < B * r then
          let b : Fin B := ⟨i.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (mul_comm B r))⟩
          let c : Fin r := (ρ b).symm ⟨i.val % r, Nat.mod_lt i.val hr⟩
          ⟨b.val * r + c.val, by
            calc b.val * r + c.val < b.val * r + r := Nat.add_lt_add_left c.isLt _
              _ = (b.val + 1) * r := by ring
              _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
              _ ≤ n := hBr⟩
        else i
      have hterm : ∀ t ∈ blockItemSet n k j_i,
          (if a t = some i then (multiBlockInstance n k B r hr ρ).val t i else 0) = 1 := by
        intro t ht
        have htu : t.val / k = j_i.val := mem_blockItemSet_iff.mp ht
        by_cases hi : i.val < B * r
        · let b : Fin B := ⟨i.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (mul_comm B r))⟩
          let c : Fin r := (ρ b).symm ⟨i.val % r, Nat.mod_lt i.val hr⟩
          have hj_val : j_i.val = b.val * r + c.val := by simp [j_i, hi, b, c]
          have htu' : t.val / k = b.val * r + c.val := htu.trans hj_val
          have hu : t.val / k < B * r := by
            rw [htu']
            calc b.val * r + c.val < b.val * r + r := Nat.add_lt_add_left c.isLt _
              _ = (b.val + 1) * r := by ring
              _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
          have hdiv : (t.val / k) / r = b.val := by
            rw [htu', mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, add_zero]
          have hmod : (t.val / k) % r = c.val := by
            rw [htu', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          have hb_eq : (⟨(t.val / k) / r,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩ : Fin B) = b :=
            Fin.ext hdiv
          have hc_eq : (⟨(t.val / k) % r, Nat.mod_lt (t.val / k) hr⟩ : Fin r) = c := Fin.ext hmod
          have hρbc : (ρ b c).val = i.val % r := by
            have : ρ b c = ⟨i.val % r, Nat.mod_lt i.val hr⟩ := by simp [c]
            exact congrArg Fin.val this
          have hi_decomp : b.val * r + (ρ b c).val = i.val := by
            rw [hρbc]
            dsimp [b]
            have := Nat.div_add_mod i.val r
            linarith [mul_comm r (i.val / r)]
          have ha_eq : a t = some i := by
            dsimp only [a]
            simp only [hu, dite_true]
            congr 1
            apply Fin.ext
            change (t.val / k) / r * r +
              (ρ ⟨(t.val / k) / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (mul_comm B r))⟩
                ⟨(t.val / k) % r, Nat.mod_lt (t.val / k) hr⟩).val = i.val
            rw [hb_eq, hc_eq, hdiv]
            exact hi_decomp
          simp only [ha_eq, ite_true]
          by_cases hc0 : c.val = 0
          · have htu0 : t.val / k = b.val * r := by omega
            rw [multiBlockInstance_val_block_public hr ρ htu0 i]
            simp [b]
          · rw [multiBlockInstance_val_block_private hr ρ hc0 htu' i]
            simp [hi_decomp]
        · have hj_val : j_i.val = i.val := by simp [j_i, hi]
          have htu' : t.val / k = i.val := htu.trans hj_val
          have hnotu : ¬ t.val / k < B * r := by omega
          have ha_eq : a t = some i := by
            dsimp only [a]
            simp only [hnotu, dite_false]
            congr 1
            exact Fin.ext htu'
          simp only [ha_eq, ite_true]
          rw [multiBlockInstance_val_dummy hr ρ (not_lt.mp hnotu) i]
          simp [htu']
      calc (k : ℝ) = ((blockItemSet n k j_i).card : ℝ) := by rw [card_blockItemSet hk]
        _ = ∑ _t ∈ blockItemSet n k j_i, (1 : ℝ) := by simp
        _ = ∑ t ∈ blockItemSet n k j_i,
              if a t = some i then (multiBlockInstance n k B r hr ρ).val t i else 0 :=
            (Finset.sum_congr rfl fun t ht ↦ hterm t ht).symm
        _ ≤ ∑ t : Fin (n * k),
              if a t = some i then (multiBlockInstance n k B r hr ρ).val t i else 0 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun t ↦ ?_
            split_ifs
            · exact (multiBlockInstance n k B r hr ρ).val_nonneg t i
            · exact le_rfl

/-- The fractional optimum of `multiBlockInstance` equals `k` whenever `B * r ≤ n`. -/
theorem optFrac_multiBlockInstance {n k B r : ℕ} [NeZero n] (hr : 0 < r) (hBr : B * r ≤ n)
    (ρ : Fin B → Equiv.Perm (Fin r)) :
    optFrac (multiBlockInstance n k B r hr ρ) = (k : ℝ) :=
  le_antisymm (optFrac_le_of_mul _)
    ((optInt_multiBlockInstance hr hBr ρ).symm.le.trans (optInt_le_optFrac _))

/-! ### Multi-Block Yao Indistinguishability Bound -/

/-- Good permutation predicate for the multi-block Yao argument: some block `b < B` has all `k` of
its public items inside the `s`-prefix AND at least `R` distinct private item types missing from
the `s`-prefix. -/
private def GoodMultiPerm {n k B r s : ℕ} (hr : 0 < r) (hBr : B * r ≤ n) (hs : s ≤ n * k)
    (R : ℕ) (π : Equiv.Perm (Fin (n * k))) : Prop :=
  ∃ (b : Fin B) (f : Fin R → Fin r),
    Function.Injective f ∧
    blockItemSet n k ⟨b.val * r, by
      calc b.val * r < (b.val + 1) * r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hr
        _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
        _ ≤ n := hBr⟩ ⊆ permPrefixSet π s hs ∧
    ∀ ℓ : Fin R, (f ℓ).val ≠ 0 ∧
      Disjoint (permPrefixSet π s hs)
        (blockItemSet n k ⟨b.val * r + (f ℓ).val, by
          calc b.val * r + (f ℓ).val < b.val * r + r := Nat.add_lt_add_left (f ℓ).isLt _
            _ = (b.val + 1) * r := by ring
            _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
            _ ≤ n := hBr⟩)

/-- **Multi-block Yao indistinguishability bound**: on any permutation satisfying
`GoodMultiPerm hr hBr hs R π`, averaging over all block relabelings `ρ : Fin B → Perm (Fin r)`
caps `alg.valOn` at `k / (R + 1)`. Hence there exists `ρ` with random-order expected value at most
`k * (Pr[¬ GoodMultiPerm] + 1 / (R + 1))`. -/
private theorem multi_block_yao_bound {n k B r s R : ℕ} [NeZero n] (hk : 0 < k) (hr : 0 < r)
    (hBr : B * r ≤ n) (hs : s ≤ n * k)
    [DecidablePred (GoodMultiPerm (n := n) (k := k) (B := B) (r := r) (s := s) hr hBr hs R)]
    (alg : OnlineFracAlg (n * k) n) :
    ∃ ρ : Fin B → Equiv.Perm (Fin r),
      alg.expectedValRandomOrder (multiBlockInstance n k B r hr ρ) ≤
        (k : ℝ) *
          ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
                ¬ GoodMultiPerm hr hBr hs R π)).card : ℝ) +
            1 / ((R + 1 : ℕ) : ℝ)) := by
  have hval_le_k : ∀ (ρ : Fin B → Equiv.Perm (Fin r)) (π : Equiv.Perm (Fin (n * k))),
      alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) ≤ (k : ℝ) := by
    intro ρ π
    rw [OnlineFracAlg.valOn_eq]
    calc minAgentValue ((multiBlockInstance n k B r hr ρ).permute π)
            (alg.run ((multiBlockInstance n k B r hr ρ).permute π).val)
        ≤ optFrac ((multiBlockInstance n k B r hr ρ).permute π) :=
          le_optFrac _ (alg.isFracAlloc_run _)
      _ = optFrac (multiBlockInstance n k B r hr ρ) := optFrac_permute _ π
      _ = (k : ℝ) := optFrac_multiBlockInstance hr hBr ρ
  have hgood_avg : ∀ π : Equiv.Perm (Fin (n * k)), GoodMultiPerm hr hBr hs R π →
      (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
          ∑ ρ : Fin B → Equiv.Perm (Fin r),
            alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) ≤
        (k : ℝ) / ((R + 1 : ℕ) : ℝ) := by
    intro π hgood
    obtain ⟨b, f, hf_inj, hpub_sub, hpriv_miss⟩ := hgood
    have hbr_lt : b.val * r < n := by
      calc b.val * r < (b.val + 1) * r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hr
        _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
        _ ≤ n := hBr
    let pubBlock : Finset (Fin (n * k)) := blockItemSet n k ⟨b.val * r, hbr_lt⟩
    let P_b : Finset (Fin (n * k)) := Finset.univ.filter (fun t : Fin (n * k) ↦ π t ∈ pubBlock)
    have hPb_card : P_b.card = k := by
      have hbij : P_b.card = pubBlock.card := by
        refine Finset.card_bij (fun t _ ↦ π t) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ heq; exact π.injective heq
        · intro x hx; exact ⟨π.symm x, by simp [P_b, hx], by simp⟩
      rw [hbij, card_blockItemSet hk]
    let g : Fin (R + 1) → Fin r := Fin.cases (⟨0, hr⟩ : Fin r) f
    have hg_inj : Function.Injective g := by
      intro q₁ q₂ heq
      cases q₁ using Fin.cases with
      | zero =>
        cases q₂ using Fin.cases with
        | zero => rfl
        | succ ℓ₂ =>
          simp only [g, Fin.cases_zero, Fin.cases_succ] at heq
          exact ((hpriv_miss ℓ₂).1 (congrArg Fin.val heq.symm)).elim
      | succ ℓ₁ =>
        cases q₂ using Fin.cases with
        | zero =>
          simp only [g, Fin.cases_zero, Fin.cases_succ] at heq
          exact ((hpriv_miss ℓ₁).1 (congrArg Fin.val heq)).elim
        | succ ℓ₂ =>
          simp only [g, Fin.cases_succ] at heq
          exact congrArg Fin.succ (hf_inj heq)
    let τ : Fin (R + 1) → (Fin B → Equiv.Perm (Fin r)) ≃ (Fin B → Equiv.Perm (Fin r)) := fun q ↦
      { toFun := fun ρ ↦ Function.update ρ b (ρ b * Equiv.swap (⟨0, hr⟩ : Fin r) (g q))
        invFun := fun ρ ↦ Function.update ρ b (ρ b * Equiv.swap (⟨0, hr⟩ : Fin r) (g q))
        left_inv := fun ρ ↦ by
          funext b'
          by_cases hb' : b' = b
          · subst hb'; simp [mul_assoc]
          · simp [hb']
        right_inv := fun ρ ↦ by
          funext b'
          by_cases hb' : b' = b
          · subst hb'; simp [mul_assoc]
          · simp [hb'] }
    have htuple : ∀ ρ : Fin B → Equiv.Perm (Fin r),
        ∑ q : Fin (R + 1),
          alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π) ≤ (k : ℝ) := by
      intro ρ
      set I₀ := (multiBlockInstance n k B r hr ρ).permute π
      have hrun_eq : ∀ (q : Fin (R + 1)) (t : Fin (n * k)), t.val < s →
          alg.run ((multiBlockInstance n k B r hr (τ q ρ)).permute π).val t =
            alg.run I₀.val t := by
        intro q t ht
        refine alg.run_eq_of_prefix_eq fun u hu ↦ ?_
        have hus : u.val < s := lt_of_le_of_lt hu ht
        funext i
        simp only [I₀, SantaClausInstance.permute_val]
        by_cases hdom : (π u).val / k < B * r
        · let b' : Fin B :=
            ⟨(π u).val / k / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hdom (mul_comm B r))⟩
          let c' : Fin r := ⟨(π u).val / k % r, Nat.mod_lt _ hr⟩
          have hdecomp : (π u).val / k = b'.val * r + c'.val := by
            dsimp [b', c']
            have := Nat.div_add_mod ((π u).val / k) r
            linarith [mul_comm r ((π u).val / k / r)]
          by_cases hc0 : c'.val = 0
          · have htu0 : (π u).val / k = b'.val * r := by omega
            rw [multiBlockInstance_val_block_public hr (τ q ρ) htu0 i,
              multiBlockInstance_val_block_public hr ρ htu0 i]
          · rw [multiBlockInstance_val_block_private hr (τ q ρ) hc0 hdecomp i,
              multiBlockInstance_val_block_private hr ρ hc0 hdecomp i]
            by_cases hb' : b' = b
            · have hc'_ne0 : c' ≠ (⟨0, hr⟩ : Fin r) := fun h ↦ hc0 (congrArg Fin.val h)
              have hc'_neg : c' ≠ g q := by
                cases q using Fin.cases with
                | zero => exact hc'_ne0
                | succ ℓ =>
                  intro heq
                  have hmem_pref : π u ∈ permPrefixSet π s hs := by
                    rw [mem_permPrefixSet_iff]; simpa using hus
                  have hmem_blk : π u ∈ blockItemSet n k ⟨b.val * r + (f ℓ).val, by
                      calc b.val * r + (f ℓ).val < b.val * r + r := Nat.add_lt_add_left (f ℓ).isLt _
                        _ = (b.val + 1) * r := by ring
                        _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
                        _ ≤ n := hBr⟩ := by
                    rw [mem_blockItemSet_iff]
                    simp only [g, Fin.cases_succ] at heq
                    rw [hdecomp, hb', heq]
                  exact Finset.disjoint_left.mp (hpriv_miss ℓ).2 hmem_pref hmem_blk
              have hτ_eq : (τ q ρ) b' c' = ρ b' c' := by
                rw [hb']
                simp [τ, Equiv.swap_apply_of_ne_of_ne hc'_ne0 hc'_neg]
              rw [hτ_eq]
            · have hτ_eq : (τ q ρ) b' = ρ b' := by simp [τ, hb']
              rw [hτ_eq]
        · have hge := not_lt.mp hdom
          rw [multiBlockInstance_val_dummy hr (τ q ρ) hge i,
            multiBlockInstance_val_dummy hr ρ hge i]
      let a : Fin (R + 1) → Fin n := fun q ↦
        ⟨b.val * r + (ρ b (g q)).val, by
          calc b.val * r + (ρ b (g q)).val < b.val * r + r :=
                Nat.add_lt_add_left (ρ b (g q)).isLt _
            _ = (b.val + 1) * r := by ring
            _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
            _ ≤ n := hBr⟩
      have ha_inj : Function.Injective a := by
        intro q₁ q₂ heq
        have hval : b.val * r + (ρ b (g q₁)).val = b.val * r + (ρ b (g q₂)).val :=
          congrArg Fin.val heq
        exact hg_inj ((ρ b).injective (Fin.ext (by omega)))
      have hq_le : ∀ q : Fin (R + 1),
          alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π) ≤
            ∑ t ∈ P_b, alg.run I₀.val t (a q) := by
        intro q
        set Iq := (multiBlockInstance n k B r hr (τ q ρ)).permute π
        rw [OnlineFracAlg.valOn_eq]
        refine (minAgentValue_le Iq _ (a q)).trans ?_
        rw [agentValue_eq_sum]
        have ha_div : (a q).val / r = b.val := by
          dsimp [a]
          rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt (ρ b (g q)).isLt, add_zero]
        have hτ0 : (τ q ρ) b ⟨0, hr⟩ = ρ b (g q) := by simp [τ, Equiv.Perm.coe_mul]
        have hterm : ∀ t : Fin (n * k),
            Iq.val t (a q) * alg.run Iq.val t (a q) =
              if t ∈ P_b then alg.run I₀.val t (a q) else 0 := by
          intro t
          by_cases htP : t ∈ P_b
          · simp only [htP, ite_true]
            have hpub : π t ∈ pubBlock := (Finset.mem_filter.mp htP).2
            have htu : (π t).val / k = b.val * r := mem_blockItemSet_iff.mp hpub
            have hval1 : Iq.val t (a q) = 1 := by
              simp only [Iq, SantaClausInstance.permute_val]
              rw [multiBlockInstance_val_block_public hr (τ q ρ) htu (a q)]
              simp [ha_div]
            have hts : t.val < s := by
              have hpref : π t ∈ permPrefixSet π s hs := hpub_sub hpub
              rw [mem_permPrefixSet_iff] at hpref
              simpa using hpref
            rw [hval1, one_mul, hrun_eq q t hts]
          · simp only [htP, ite_false]
            have hval0 : Iq.val t (a q) = 0 := by
              simp only [Iq, SantaClausInstance.permute_val]
              by_cases hdom : (π t).val / k < B * r
              · let b' : Fin B :=
                  ⟨(π t).val / k / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hdom (mul_comm B r))⟩
                let c' : Fin r := ⟨(π t).val / k % r, Nat.mod_lt _ hr⟩
                have hdecomp : (π t).val / k = b'.val * r + c'.val := by
                  dsimp [b', c']
                  have := Nat.div_add_mod ((π t).val / k) r
                  linarith [mul_comm r ((π t).val / k / r)]
                by_cases hc0 : c'.val = 0
                · have htu0 : (π t).val / k = b'.val * r := by omega
                  rw [multiBlockInstance_val_block_public hr (τ q ρ) htu0 (a q)]
                  have hne : (a q).val / r ≠ b'.val := by
                    rw [ha_div]
                    intro heq
                    apply htP
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [mem_blockItemSet_iff, htu0]
                    simp [heq]
                  simp [hne]
                · rw [multiBlockInstance_val_block_private hr (τ q ρ) hc0 hdecomp (a q)]
                  have hne : (a q).val ≠ b'.val * r + ((τ q ρ) b' c').val := by
                    intro heq
                    have hdiv_eq : (a q).val / r = b'.val := by
                      rw [heq, mul_comm, Nat.mul_add_div hr,
                        Nat.div_eq_of_lt ((τ q ρ) b' c').isLt, add_zero]
                    have hbb : b' = b := Fin.ext (hdiv_eq.symm.trans ha_div)
                    rw [hbb] at heq
                    have hval_eq : (ρ b (g q)).val = ((τ q ρ) b c').val := by
                      dsimp [a] at heq; omega
                    have hfin_eq : (τ q ρ) b ⟨0, hr⟩ = (τ q ρ) b c' := by
                      rw [hτ0]; exact Fin.ext hval_eq
                    exact hc0 (congrArg Fin.val (((τ q ρ) b).injective hfin_eq).symm)
                  simp [hne]
              · have hge := not_lt.mp hdom
                rw [multiBlockInstance_val_dummy hr (τ q ρ) hge (a q)]
                have ha_lt : (a q).val < B * r := by
                  dsimp [a]
                  calc b.val * r + (ρ b (g q)).val < b.val * r + r :=
                        Nat.add_lt_add_left (ρ b (g q)).isLt _
                    _ = (b.val + 1) * r := by ring
                    _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
                have hne : (a q).val ≠ (π t).val / k := by omega
                simp [hne]
            rw [hval0, zero_mul]
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact le_rfl
      calc ∑ q : Fin (R + 1),
              alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π)
          ≤ ∑ q : Fin (R + 1), ∑ t ∈ P_b, alg.run I₀.val t (a q) :=
            Finset.sum_le_sum fun q _ ↦ hq_le q
        _ = ∑ t ∈ P_b, ∑ q : Fin (R + 1), alg.run I₀.val t (a q) := Finset.sum_comm
        _ ≤ ∑ _t ∈ P_b, (1 : ℝ) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hle : ∑ q : Fin (R + 1), alg.run I₀.val t (a q) ≤
                ∑ i : Fin n, alg.run I₀.val t i := by
              rw [← Finset.sum_image (f := fun i ↦ alg.run I₀.val t i) (g := a)
                (fun q₁ _ q₂ _ h ↦ ha_inj h)]
              exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
                (alg.isFracAlloc_run I₀.val).nonneg t i
            exact hle.trans ((alg.isFracAlloc_run I₀.val).sum_le_one t)
        _ = (k : ℝ) := by simp [hPb_card]
    have hsum_τ : ∀ q : Fin (R + 1),
        ∑ ρ : Fin B → Equiv.Perm (Fin r),
          alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π) =
        ∑ ρ : Fin B → Equiv.Perm (Fin r),
          alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) :=
      fun q ↦ Fintype.sum_equiv (τ q) _ _ fun _ ↦ rfl
    have hsum_le : ((R + 1 : ℕ) : ℝ) *
        ∑ ρ : Fin B → Equiv.Perm (Fin r),
          alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) ≤
        (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ) * (k : ℝ) := by
      calc ((R + 1 : ℕ) : ℝ) *
            ∑ ρ : Fin B → Equiv.Perm (Fin r),
              alg.valOn ((multiBlockInstance n k B r hr ρ).permute π)
          = ∑ q : Fin (R + 1),
              ∑ ρ : Fin B → Equiv.Perm (Fin r),
                alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π) := by
            simp_rw [hsum_τ]; simp
        _ = ∑ ρ : Fin B → Equiv.Perm (Fin r),
              ∑ q : Fin (R + 1),
                alg.valOn ((multiBlockInstance n k B r hr (τ q ρ)).permute π) :=
            Finset.sum_comm
        _ ≤ ∑ _ρ : Fin B → Equiv.Perm (Fin r), (k : ℝ) :=
            Finset.sum_le_sum fun ρ _ ↦ htuple ρ
        _ = (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ) * (k : ℝ) := by simp
    have hN_pos : (0 : ℝ) < (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin B → Equiv.Perm (Fin r))
    have hR_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (by positivity :
        (0 : ℝ) ≤ (((R + 1 : ℕ) : ℝ) * (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ))⁻¹)
    have hL : (((R + 1 : ℕ) : ℝ) * (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ))⁻¹ *
          (((R + 1 : ℕ) : ℝ) *
            ∑ ρ : Fin B → Equiv.Perm (Fin r),
              alg.valOn ((multiBlockInstance n k B r hr ρ).permute π)) =
        (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
          ∑ ρ : Fin B → Equiv.Perm (Fin r),
            alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    have hR : (((R + 1 : ℕ) : ℝ) * (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ))⁻¹ *
          ((Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ) * (k : ℝ)) =
        (k : ℝ) / ((R + 1 : ℕ) : ℝ) := by
      field_simp [hN_pos.ne', hR_pos.ne']
    linarith
  have havg_all :
      (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
          ∑ ρ : Fin B → Equiv.Perm (Fin r),
            alg.expectedValRandomOrder (multiBlockInstance n k B r hr ρ) ≤
        (k : ℝ) *
          ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
                ¬ GoodMultiPerm hr hBr hs R π)).card : ℝ) +
            1 / ((R + 1 : ℕ) : ℝ)) := by
    simp_rw [OnlineFracAlg.expectedValRandomOrder_eq]
    have hswap :
        (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
            ∑ ρ : Fin B → Equiv.Perm (Fin r),
              ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (n * k)),
                  alg.valOn ((multiBlockInstance n k B r hr ρ).permute π)) =
          (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
                ∑ ρ : Fin B → Equiv.Perm (Fin r),
                  alg.valOn ((multiBlockInstance n k B r hr ρ).permute π)) := by
      rw [← Finset.mul_sum, ← mul_assoc,
        mul_comm (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹,
        mul_assoc, Finset.sum_comm]
      congr 1
      rw [Finset.mul_sum]
    rw [hswap]
    have hpt : ∀ π : Equiv.Perm (Fin (n * k)),
        (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
            ∑ ρ : Fin B → Equiv.Perm (Fin r),
              alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) ≤
          (if ¬ GoodMultiPerm hr hBr hs R π then (k : ℝ) else 0) +
            (k : ℝ) / ((R + 1 : ℕ) : ℝ) := by
      intro π
      by_cases hg : GoodMultiPerm hr hBr hs R π
      · simp only [hg, not_true_eq_false, ite_false, zero_add]
        exact hgood_avg π hg
      · simp only [hg, not_false_eq_true, ite_true]
        have hN_pos : (0 : ℝ) < (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Fin B → Equiv.Perm (Fin r))
        have hle_k : (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
            ∑ ρ : Fin B → Equiv.Perm (Fin r),
              alg.valOn ((multiBlockInstance n k B r hr ρ).permute π) ≤ (k : ℝ) := by
          calc _ ≤ (Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
                ∑ _ρ : Fin B → Equiv.Perm (Fin r), (k : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ ↦ hval_le_k ρ π)
                  (inv_nonneg.mpr hN_pos.le)
            _ = (k : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                field_simp [hN_pos.ne']
        have hpos : (0 : ℝ) ≤ (k : ℝ) / ((R + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hM_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (n * k)))
    calc (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((Fintype.card (Fin B → Equiv.Perm (Fin r)) : ℝ)⁻¹ *
                ∑ ρ : Fin B → Equiv.Perm (Fin r),
                  alg.valOn ((multiBlockInstance n k B r hr ρ).permute π))
        ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((if ¬ GoodMultiPerm hr hBr hs R π then (k : ℝ) else 0) +
                (k : ℝ) / ((R + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hpt π)
            (inv_nonneg.mpr hM_pos.le)
      _ = (k : ℝ) *
            ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
                ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
                  ¬ GoodMultiPerm hr hBr hs R π)).card : ℝ) +
              1 / ((R + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
            add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
          field_simp [hM_pos.ne']
  exact exists_le_of_avg_le_mb _ havg_all

/-! ### Probability Bound on `¬ GoodMultiPerm` -/

/-- Decoupled probability bound for `¬ GoodMultiPerm` at prefix `s = (n * k) / 2`:
`Pr[¬ GoodMultiPerm] ≤ exp (-B · (1/3)^k) + B · R · exp (-g · (1/3)^k)`. -/
private theorem multiBlock_bad_prob_le {n k B r g R : ℕ} (hn16 : 16 ≤ n) (hk : 0 < k)
    (hr : 0 < r) (hBr : B * r ≤ n) (hg : 0 < g) (hRg : R * g ≤ r - 1)
    [DecidablePred (GoodMultiPerm (n := n) (k := k) (B := B) (r := r) (s := n * k / 2)
      hr hBr (Nat.div_le_self (n * k) 2) R)] :
    (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          ¬ GoodMultiPerm hr hBr (Nat.div_le_self (n * k) 2) R π)).card : ℝ) ≤
      Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) +
        (B : ℝ) * (R : ℝ) * Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) := by
  classical
  have hm_pos : 0 < n * k := Nat.mul_pos (by omega) hk
  have hs_le : n * k / 2 ≤ n * k := Nat.div_le_self (n * k) 2
  have h16k : 16 * k ≤ n * k := Nat.mul_le_mul_right k hn16
  have hk_le_s : k ≤ n * k / 2 := by omega
  have hks_le_m : k + n * k / 2 ≤ n * k := by omega
  have hsk_third : (1 / 3 : ℝ) ≤ (((n * k / 2 - k : ℕ) : ℝ)) / ((n * k : ℕ) : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have hnat : n * k ≤ 3 * (n * k / 2 - k) := by omega
    have hR : ((n * k : ℕ) : ℝ) ≤ 3 * ((n * k / 2 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hmsk_third : (1 / 3 : ℝ) ≤ (((n * k - n * k / 2 - k : ℕ) : ℝ)) / ((n * k : ℕ) : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have hnat : n * k ≤ 3 * (n * k - n * k / 2 - k) := by omega
    have hR : ((n * k : ℕ) : ℝ) ≤ 3 * ((n * k - n * k / 2 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  let pubBlk : Fin B → Finset (Fin (n * k)) := fun b ↦
    blockItemSet n k ⟨b.val * r, by
      calc b.val * r < (b.val + 1) * r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hr
        _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
        _ ≤ n := hBr⟩
  have hpubBlk_disj : ∀ b₁ b₂ : Fin B, b₁ ≠ b₂ → Disjoint (pubBlk b₁) (pubBlk b₂) := by
    intro b₁ b₂ hne
    refine disjoint_blockItemSet fun heq ↦ hne (Fin.ext ?_)
    exact Nat.eq_of_mul_eq_mul_right hr (congrArg Fin.val heq)
  let privBlk : Fin B → Fin R → Fin g → Finset (Fin (n * k)) := fun b q t ↦
    blockItemSet n k ⟨b.val * r + 1 + q.val * g + t.val, by
      have hqg : q.val * g + t.val < r - 1 := by
        calc q.val * g + t.val < q.val * g + g := Nat.add_lt_add_left t.isLt _
          _ = (q.val + 1) * g := by ring
          _ ≤ R * g := Nat.mul_le_mul_right g q.isLt
          _ ≤ r - 1 := hRg
      calc b.val * r + 1 + q.val * g + t.val < b.val * r + r := by omega
        _ = (b.val + 1) * r := by ring
        _ ≤ B * r := Nat.mul_le_mul_right r b.isLt
        _ ≤ n := hBr⟩
  -- Bad Event 1 bound via `powersetCard_no_block_full_le`.
  have hbad1_prob :
      (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            ∀ b : Fin B, ¬ pubBlk b ⊆ permPrefixSet π (n * k / 2) hs_le)).card : ℝ) ≤
        Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) := by
    let P₁ : Finset (Fin (n * k)) → Prop := fun S ↦ ∀ b : Fin B, ¬ pubBlk b ⊆ S
    have hbridge := avg_perm_permPrefixSet hs_le (fun S ↦ if P₁ S then (1 : ℝ) else 0)
    have hlhs : (∑ π : Equiv.Perm (Fin (n * k)),
          if P₁ (permPrefixSet π (n * k / 2) hs_le) then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          P₁ (permPrefixSet π (n * k / 2) hs_le))).card : ℝ) := by rw [Finset.sum_boole]
    have hrhs : (∑ A ∈ Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k))),
          if P₁ A then (1 : ℝ) else 0) =
        (((Finset.powersetCard (n * k / 2)
          (Finset.univ : Finset (Fin (n * k)))).filter P₁).card : ℝ) := by rw [Finset.sum_boole]
    rw [hlhs, hrhs] at hbridge
    change (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          P₁ (permPrefixSet π (n * k / 2) hs_le))).card : ℝ) ≤ _
    rw [hbridge]
    have hneg := powersetCard_no_block_full_le hs_le pubBlk hpubBlk_disj
    have hfac : ∀ b : Fin B,
        (1 / 3 : ℝ) ^ k ≤ (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
          (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ pubBlk b ⊆ S)).card : ℝ) := by
      intro b
      have hcard_b : (pubBlk b).card = k := card_blockItemSet hk _
      rw [prob_subset_block_eq (pubBlk b) (by omega), hcard_b]
      exact (pow_le_pow_left₀ (by positivity) hsk_third k).trans
        (choose_sub_sub_div_choose_ge_pow_k hk_le_s hs_le hm_pos)
    have h1 : ∏ b : Fin B, (1 - (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
        (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ pubBlk b ⊆ S)).card : ℝ)) ≤
        ∏ _b : Fin B, (1 - (1 / 3 : ℝ) ^ k) := by
      refine Finset.prod_le_prod₀ ?_ (fun b _ ↦ by linarith [hfac b])
      intro b _
      have hch_pos : (0 : ℝ) < ((n * k).choose (n * k / 2) : ℝ) := by
        have : 0 < (n * k).choose (n * k / 2) := Nat.choose_pos hs_le
        positivity
      have hcle : (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ pubBlk b ⊆ S)).card : ℝ) ≤ ((n * k).choose (n * k / 2) : ℝ) := by
        have : ((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ pubBlk b ⊆ S)).card ≤ (n * k).choose (n * k / 2) := by
          calc _ ≤ (Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).card :=
                Finset.card_filter_le _ _
            _ = (n * k).choose (n * k / 2) := by simp [Finset.card_powersetCard]
        exact_mod_cast this
      have hle1 : (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
          (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ pubBlk b ⊆ S)).card : ℝ) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hch_pos]
        exact hcle
      linarith
    have h1' : ∏ b : Fin B, (1 - (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
        (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ pubBlk b ⊆ S)).card : ℝ)) ≤
        (1 - (1 / 3 : ℝ) ^ k) ^ B := by
      simpa using h1
    have h2 : (1 - (1 / 3 : ℝ) ^ k) ^ B ≤ Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      have h3k_le1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc (1 - (1 / 3 : ℝ) ^ k) ^ B
          ≤ (Real.exp (-((1 / 3 : ℝ) ^ k))) ^ B :=
            pow_le_pow_left₀ (by linarith)
              (by linarith [Real.add_one_le_exp (-((1 / 3 : ℝ) ^ k))]) B
        _ = Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    exact hneg.trans (h1'.trans h2)
  -- Bad Event 2(b, q) bound via `powersetCard_all_blocks_hit_le`.
  have hbad2_prob : ∀ (b : Fin B) (q : Fin R),
      (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            ∀ t : Fin g, (permPrefixSet π (n * k / 2) hs_le ∩ privBlk b q t).Nonempty)).card : ℝ) ≤
        Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) := by
    intro b q
    have hdisj : ∀ t₁ t₂ : Fin g, t₁ ≠ t₂ → Disjoint (privBlk b q t₁) (privBlk b q t₂) := by
      intro t₁ t₂ hne
      refine disjoint_blockItemSet fun heq ↦ hne (Fin.ext ?_)
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    let P₂ : Finset (Fin (n * k)) → Prop := fun S ↦ ∀ t : Fin g, (S ∩ privBlk b q t).Nonempty
    have hbridge := avg_perm_permPrefixSet hs_le (fun S ↦ if P₂ S then (1 : ℝ) else 0)
    have hlhs : (∑ π : Equiv.Perm (Fin (n * k)),
          if P₂ (permPrefixSet π (n * k / 2) hs_le) then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          P₂ (permPrefixSet π (n * k / 2) hs_le))).card : ℝ) := by rw [Finset.sum_boole]
    have hrhs : (∑ A ∈ Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k))),
          if P₂ A then (1 : ℝ) else 0) =
        (((Finset.powersetCard (n * k / 2)
          (Finset.univ : Finset (Fin (n * k)))).filter P₂).card : ℝ) := by rw [Finset.sum_boole]
    rw [hlhs, hrhs] at hbridge
    change (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          P₂ (permPrefixSet π (n * k / 2) hs_le))).card : ℝ) ≤ _
    rw [hbridge]
    have hneg := powersetCard_all_blocks_hit_le hs_le (privBlk b q) hdisj
    have hfac : ∀ t : Fin g,
        (1 / 3 : ℝ) ^ k ≤ (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
          (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ Disjoint S (privBlk b q t))).card : ℝ) := by
      intro t
      have hcard_t : (privBlk b q t).card = k := card_blockItemSet hk _
      rw [prob_disjoint_block_eq (privBlk b q t), hcard_t]
      exact (pow_le_pow_left₀ (by positivity) hmsk_third k).trans
        (choose_sub_div_choose_ge_pow_k hks_le_m hm_pos)
    have h1 : ∏ t : Fin g, (1 - (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
        (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ Disjoint S (privBlk b q t))).card : ℝ)) ≤
        ∏ _t : Fin g, (1 - (1 / 3 : ℝ) ^ k) := by
      refine Finset.prod_le_prod₀ ?_ (fun t _ ↦ by linarith [hfac t])
      intro t _
      have hch_pos : (0 : ℝ) < ((n * k).choose (n * k / 2) : ℝ) := by
        have : 0 < (n * k).choose (n * k / 2) := Nat.choose_pos hs_le
        positivity
      have hcle : (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ Disjoint S (privBlk b q t))).card : ℝ) ≤ ((n * k).choose (n * k / 2) : ℝ) := by
        have : ((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ Disjoint S (privBlk b q t))).card ≤ (n * k).choose (n * k / 2) := by
          calc _ ≤ (Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).card :=
                Finset.card_filter_le _ _
            _ = (n * k).choose (n * k / 2) := by simp [Finset.card_powersetCard]
        exact_mod_cast this
      have hle1 : (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
          (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
            (fun S ↦ Disjoint S (privBlk b q t))).card : ℝ) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hch_pos]
        exact hcle
      linarith
    have h1' : ∏ t : Fin g, (1 - (((n * k).choose (n * k / 2) : ℝ))⁻¹ *
        (((Finset.powersetCard (n * k / 2) (Finset.univ : Finset (Fin (n * k)))).filter
          (fun S ↦ Disjoint S (privBlk b q t))).card : ℝ)) ≤
        (1 - (1 / 3 : ℝ) ^ k) ^ g := by
      simpa using h1
    have h2 : (1 - (1 / 3 : ℝ) ^ k) ^ g ≤ Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      have h3k_le1 : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc (1 - (1 / 3 : ℝ) ^ k) ^ g
          ≤ (Real.exp (-((1 / 3 : ℝ) ^ k))) ^ g :=
            pow_le_pow_left₀ (by linarith)
              (by linarith [Real.add_one_le_exp (-((1 / 3 : ℝ) ^ k))]) g
        _ = Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    exact hneg.trans (h1'.trans h2)
  -- Union bound covering `¬ GoodMultiPerm` by `F₁ ∪ ⋃_{b, q} F₂ b q`.
  let F_bad := Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
    ¬ GoodMultiPerm hr hBr hs_le R π)
  let F₁ := Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
    ∀ b : Fin B, ¬ pubBlk b ⊆ permPrefixSet π (n * k / 2) hs_le)
  let F₂ : Fin B → Fin R → Finset (Equiv.Perm (Fin (n * k))) := fun b q ↦
    Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      ∀ t : Fin g, (permPrefixSet π (n * k / 2) hs_le ∩ privBlk b q t).Nonempty)
  have hsub : F_bad ⊆ F₁ ∪ (Finset.univ : Finset (Fin B × Fin R)).biUnion (fun p ↦ F₂ p.1 p.2) := by
    intro π hπ
    have hng : ¬ GoodMultiPerm hr hBr hs_le R π := (Finset.mem_filter.mp hπ).2
    by_cases h1 : ∀ b : Fin B, ¬ pubBlk b ⊆ permPrefixSet π (n * k / 2) hs_le
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · push Not at h1
      obtain ⟨b, hb⟩ := h1
      by_contra hnot
      have h2 : ∀ q : Fin R, ∃ t : Fin g,
          Disjoint (permPrefixSet π (n * k / 2) hs_le) (privBlk b q t) := by
        intro q
        have hnot_q : π ∉ F₂ b q := fun hmem ↦
          hnot (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨(b, q), Finset.mem_univ _, hmem⟩))
        simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_q
        push Not at hnot_q
        obtain ⟨t, ht⟩ := hnot_q
        exact ⟨t, Finset.disjoint_iff_inter_eq_empty.mpr ht⟩
      let f : Fin R → Fin r := fun q ↦
        ⟨1 + q.val * g + (Classical.choose (h2 q)).val, by
          have hqg : q.val * g + (Classical.choose (h2 q)).val < r - 1 := by
            calc q.val * g + (Classical.choose (h2 q)).val
                < q.val * g + g := Nat.add_lt_add_left (Classical.choose (h2 q)).isLt _
              _ = (q.val + 1) * g := by ring
              _ ≤ R * g := Nat.mul_le_mul_right g q.isLt
              _ ≤ r - 1 := hRg
          omega⟩
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ heq
        have hval : 1 + q₁.val * g + (Classical.choose (h2 q₁)).val =
            1 + q₂.val * g + (Classical.choose (h2 q₂)).val := congrArg Fin.val heq
        have hdiv1 : (q₁.val * g + (Classical.choose (h2 q₁)).val) / g = q₁.val := by
          rw [mul_comm, Nat.mul_add_div hg,
            Nat.div_eq_of_lt (Classical.choose (h2 q₁)).isLt, add_zero]
        have hdiv2 : (q₂.val * g + (Classical.choose (h2 q₂)).val) / g = q₂.val := by
          rw [mul_comm, Nat.mul_add_div hg,
            Nat.div_eq_of_lt (Classical.choose (h2 q₂)).isLt, add_zero]
        have heq_sub : q₁.val * g + (Classical.choose (h2 q₁)).val =
            q₂.val * g + (Classical.choose (h2 q₂)).val := by omega
        exact Fin.ext (by rw [← hdiv1, ← hdiv2, heq_sub])
      apply hng
      refine ⟨b, f, hf_inj, hb, fun q ↦ ⟨by dsimp [f]; omega, ?_⟩⟩
      have hdisj_q := Classical.choose_spec (h2 q)
      convert hdisj_q using 2
      ext
      dsimp [f]
      omega
  have hcard_le : (F_bad.card : ℝ) ≤
      (F₁.card : ℝ) + ∑ b : Fin B, ∑ q : Fin R, ((F₂ b q).card : ℝ) := by
    have hnat : F_bad.card ≤ F₁.card + ∑ p : Fin B × Fin R, (F₂ p.1 p.2).card := by
      calc F_bad.card
          ≤ (F₁ ∪ (Finset.univ : Finset (Fin B × Fin R)).biUnion (fun p ↦ F₂ p.1 p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ F₁.card + ((Finset.univ : Finset (Fin B × Fin R)).biUnion (fun p ↦ F₂ p.1 p.2)).card :=
            Finset.card_union_le _ _
        _ ≤ F₁.card + ∑ p : Fin B × Fin R, (F₂ p.1 p.2).card :=
            Nat.add_le_add_left (Finset.card_biUnion_le) _
    have hR : (F_bad.card : ℝ) ≤
        (F₁.card : ℝ) + ∑ p : Fin B × Fin R, ((F₂ p.1 p.2).card : ℝ) := by exact_mod_cast hnat
    rwa [Fintype.sum_prod_type] at hR
  have hM_nonneg : (0 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  calc (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ * (F_bad.card : ℝ)
      ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((F₁.card : ℝ) + ∑ b : Fin B, ∑ q : Fin R, ((F₂ b q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_le hM_nonneg
    _ = (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ * (F₁.card : ℝ) +
          ∑ b : Fin B, ∑ q : Fin R,
            (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ * ((F₂ b q).card : ℝ) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
    _ ≤ Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) +
          ∑ _b : Fin B, ∑ _q : Fin R, Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) :=
        add_le_add hbad1_prob
          (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun q _ ↦ hbad2_prob b q)
    _ = Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) +
          (B : ℝ) * (R : ℝ) * Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) := by
        simp [mul_assoc]

/-! ### Large-Gap Random-Order Lower Bound (`γ ∈ (1 / 100, 1)`) -/

/-- Decoupled exponential-decay bound for the two error terms in `multiBlock_bad_prob_le`. -/
private theorem multiBlock_exp_terms_le {x η : ℝ} {B g R k : ℕ}
    (hx512 : 512 ≤ x) (hexp_neg_x_η : Real.exp (-x) ≤ η / 4)
    (hB_exp : Real.exp (25 * x) / 2 ≤ (B : ℝ))
    (hB_le : (B : ℝ) ≤ Real.exp (50 * x))
    (hR_le : (R : ℝ) ≤ Real.exp x)
    (hg_exp : Real.exp (24 * x) ≤ (g : ℝ))
    (hthird_ge : Real.exp (-x) ≤ (1 / 3 : ℝ) ^ k) :
    Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) +
        (B : ℝ) * (R : ℝ) * Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) ≤
      η / 2 := by
  have hterm1 : Real.exp (-((B : ℝ) * (1 / 3 : ℝ) ^ k)) ≤ η / 4 := by
    have hBx_ge : x ≤ (B : ℝ) * (1 / 3 : ℝ) ^ k := by
      have hprod : Real.exp (24 * x) / 2 ≤ (B : ℝ) * (1 / 3 : ℝ) ^ k := by
        calc Real.exp (24 * x) / 2
            = (Real.exp (25 * x) / 2) * Real.exp (-x) := by
              rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
          _ ≤ (B : ℝ) * (1 / 3 : ℝ) ^ k :=
              mul_le_mul hB_exp hthird_ge (Real.exp_pos _).le (by positivity)
      linarith only [hprod, Real.add_one_le_exp (24 * x), hx512]
    exact (Real.exp_le_exp.mpr (neg_le_neg hBx_ge)).trans hexp_neg_x_η
  have hterm2 : (B : ℝ) * (R : ℝ) * Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k)) ≤ η / 4 := by
    have hBR_le : (B : ℝ) * (R : ℝ) ≤ Real.exp (51 * x) := by
      calc (B : ℝ) * (R : ℝ) ≤ Real.exp (50 * x) * Real.exp x :=
            mul_le_mul hB_le hR_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (51 * x) := by rw [← Real.exp_add]; congr 1; ring
    have hg_prod : 52 * x ≤ (g : ℝ) * (1 / 3 : ℝ) ^ k := by
      have h1 : Real.exp (23 * x) ≤ (g : ℝ) * (1 / 3 : ℝ) ^ k := by
        calc Real.exp (23 * x) = Real.exp (24 * x) * Real.exp (-x) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (g : ℝ) * (1 / 3 : ℝ) ^ k :=
              mul_le_mul hg_exp hthird_ge (Real.exp_pos _).le (by positivity)
      have h2 : (11 * x) ^ 2 ≤ Real.exp (23 * x) := by
        have h11 : 11 * x ≤ Real.exp (11 * x) := by linarith only [Real.add_one_le_exp (11 * x)]
        calc (11 * x) ^ 2 ≤ (Real.exp (11 * x)) ^ 2 :=
              pow_le_pow_left₀ (by linarith only [hx512]) h11 2
          _ = Real.exp (22 * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (23 * x) := Real.exp_le_exp.mpr (by linarith only [hx512])
      nlinarith only [h1, h2, hx512]
    calc (B : ℝ) * (R : ℝ) * Real.exp (-((g : ℝ) * (1 / 3 : ℝ) ^ k))
        ≤ Real.exp (51 * x) * Real.exp (-(52 * x)) :=
          mul_le_mul hBR_le (Real.exp_le_exp.mpr (neg_le_neg hg_prod)) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ η / 4 := hexp_neg_x_η
  linarith only [hterm1, hterm2]

/-- Large-gap random-order lower bound (`γ ∈ (1 / 100, 1)`): using `multiBlockInstance` with
`r = ⌊√n⌋`, `B = ⌊n / r⌋`, and half-stream prefix `s = n * k / 2`. -/
theorem thm_lower_large_gamma {γ : ℝ} (hγ_gt : 1 / 100 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
      ∃ k : ℕ, 0 < k ∧
        (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ∧
        ∀ (alg : OnlineFracAlg (n * k) n),
          ∃ inst : SantaClausInstance (n * k) n,
            optInt inst = (k : ℝ) ∧ optFrac inst = (k : ℝ) ∧
              alg.expectedValRandomOrder inst < (1 - γ) * optInt inst := by
  classical
  set η : ℝ := 1 - γ
  have hη0 : 0 < η := sub_pos.mpr hγ1
  have hγ0 : 0 < γ := by linarith
  set R : ℕ := Nat.ceil (4 / η)
  have hR_ge4 : 4 ≤ R := by
    have : (4 : ℝ) ≤ (R : ℝ) := by
      have hη_lt1 : η < 1 := by dsimp [η]; linarith
      have h4 : (4 : ℝ) < 4 / η := (lt_div_iff₀ hη0).mpr (by nlinarith)
      exact h4.le.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hR_pos : 0 < R := by omega
  set X₀ : ℝ := max 512 (max (Real.log (4 * (R : ℝ) + 1)) (Real.log (4 / η)))
  refine ⟨max 16 (Nat.ceil (Real.exp (50 * X₀))), fun n hn _ ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp (50 * X₀) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog_ge : 50 * X₀ ≤ Real.log (n : ℝ) := by
    calc 50 * X₀ = Real.log (Real.exp (50 * X₀)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hn_exp
  set x : ℝ := Real.log (n : ℝ) / 50
  have hx_ge_X0 : X₀ ≤ x := by dsimp [x]; linarith
  have hx512 : 512 ≤ x := (le_max_left _ _).trans hx_ge_X0
  have hx_R : Real.log (4 * (R : ℝ) + 1) ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge_X0
  have hx_η : Real.log (4 / η) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge_X0
  have hexp_x_R : 4 * (R : ℝ) + 1 ≤ Real.exp x := by
    calc 4 * (R : ℝ) + 1 = Real.exp (Real.log (4 * (R : ℝ) + 1)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx_R
  have hexp_neg_x_η : Real.exp (-x) ≤ η / 4 := by
    have h4 : 4 / η ≤ Real.exp x := by
      calc 4 / η = Real.exp (Real.log (4 / η)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp x := Real.exp_le_exp.mpr hx_η
    rw [Real.exp_neg]
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 4 / η) h4
    simpa [inv_div] using h1
  set k : ℕ := Nat.floor ((1 / 10000 : ℝ) * Real.log (n : ℝ) / γ)
  have hlog25600 : (25600 : ℝ) ≤ Real.log (n : ℝ) := by dsimp [x] at hx512; linarith
  have htarget_ge : (2 : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ := by
    rw [le_div_iff₀ hγ0]; nlinarith
  have hk_le : (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ := Nat.floor_le (by linarith)
  have hk_gt : (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge : (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) := by
    have hhalf : (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ =
        ((1 / 10000 : ℝ) * Real.log (n : ℝ) / γ) / 2 := by ring
    linarith
  have hk_pos : 0 < k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_log : (k : ℝ) ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hγ0]; nlinarith
    linarith
  refine ⟨k, hk_pos, hk_ge, hk_le, fun alg ↦ ?_⟩
  set r : ℕ := Nat.sqrt n
  set B : ℕ := n / r
  have hr4 : 4 ≤ r := Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ n)
  have hr_pos : 0 < r := by omega
  have hBr : B * r ≤ n := Nat.div_mul_le_self n r
  have hr_le_B : r ≤ B := (Nat.le_div_iff_mul_le hr_pos).mpr (Nat.sqrt_le n)
  have hB_le_n : B ≤ n := Nat.div_le_self n r
  have hr_exp : Real.exp (25 * x) / 2 ≤ (r : ℝ) := by
    have hlt_sq : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    have h2r : n ≤ (2 * r) * (2 * r) := by nlinarith
    have h2rR : (n : ℝ) ≤ (2 * (r : ℝ)) ^ 2 := by
      have : (n : ℝ) ≤ ((2 * r) * (2 * r) : ℕ) := by exact_mod_cast h2r
      push_cast at this; nlinarith
    have hn_eq : (n : ℝ) = Real.exp (50 * x) := by
      have harg : 50 * x = Real.log (n : ℝ) := by dsimp [x]; ring
      rw [harg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ))]
    have hsq_eq : (Real.exp (25 * x)) ^ 2 = Real.exp (50 * x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hle : Real.exp (25 * x) ≤ 2 * (r : ℝ) := by nlinarith [Real.exp_pos (25 * x)]
    linarith
  have hB_exp : Real.exp (25 * x) / 2 ≤ (B : ℝ) := hr_exp.trans (by exact_mod_cast hr_le_B)
  have hthird_ge : Real.exp (-x) ≤ (1 / 3 : ℝ) ^ k := by
    have hrw : (1 / 3 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 3)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    rw [hrw]
    apply Real.exp_le_exp.mpr
    have hprod : (k : ℝ) * Real.log 3 ≤ ((1 / 100 : ℝ) * Real.log (n : ℝ)) * 2 :=
      mul_le_mul hk_le_log log_three_le_two_mb (Real.log_nonneg (by norm_num)) (by positivity)
    dsimp [x]
    linarith
  set g : ℕ := (r - 1) / R
  have hr_ge_4R : 4 * (R : ℝ) + 1 ≤ (r : ℝ) := by
    have hexp24 : (2 : ℝ) ≤ Real.exp (24 * x) := by linarith [Real.add_one_le_exp (24 * x)]
    have h1 : Real.exp x ≤ Real.exp (25 * x) / 2 := by
      have hsplit : Real.exp (25 * x) = Real.exp (24 * x) * Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      nlinarith [Real.exp_pos x]
    linarith
  have hg_exp : Real.exp (24 * x) ≤ (g : ℝ) := by
    have hdiv_lt : r - 1 < R * (g + 1) := by
      simpa [g, mul_comm] using Nat.lt_mul_div_succ (r - 1) hR_pos
    have hdivR : ((r : ℝ) - 1) < (R : ℝ) * ((g : ℝ) + 1) := by
      have h1 : ((r - 1 : ℕ) : ℝ) < ((R * (g + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
      rw [Nat.cast_sub (by omega : 1 ≤ r)] at h1
      push_cast at h1 ⊢
      exact h1
    have hRg : (r : ℝ) / 2 ≤ (R : ℝ) * (g : ℝ) := by
      have hR4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
      nlinarith
    have h1 : Real.exp (25 * x) / (4 * (R : ℝ)) ≤ (g : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (R : ℝ))]
      nlinarith
    have h2 : Real.exp (24 * x) ≤ Real.exp (25 * x) / (4 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R : ℝ))]
      have hsplit : Real.exp (25 * x) = Real.exp (24 * x) * Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h4R_le : 4 * (R : ℝ) ≤ Real.exp x := by linarith
      nlinarith [Real.exp_pos (24 * x)]
    linarith
  have hg_pos : 0 < g := by
    have : (1 : ℝ) ≤ (g : ℝ) := by linarith [Real.add_one_le_exp (24 * x)]
    exact_mod_cast this
  have hRg_le : R * g ≤ r - 1 := Nat.mul_div_le (r - 1) R
  have hB_le : (B : ℝ) ≤ Real.exp (50 * x) := by
    have h1 : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
    have hn_eq : (n : ℝ) = Real.exp (50 * x) := by
      have harg : 50 * x = Real.log (n : ℝ) := by dsimp [x]; ring
      rw [harg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ))]
    exact h1.trans_eq hn_eq
  have hR_le : (R : ℝ) ≤ Real.exp x := by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    linarith only [hexp_x_R, hR0]
  have hexp_terms := multiBlock_exp_terms_le hx512 hexp_neg_x_η hB_exp hB_le hR_le hg_exp hthird_ge
  have hbad_le := multiBlock_bad_prob_le hn16 hk_pos hr_pos hBr hg_pos hRg_le
  obtain ⟨ρ, hρ⟩ := multi_block_yao_bound hk_pos hr_pos hBr (Nat.div_le_self (n * k) 2) (R := R) alg
  refine ⟨multiBlockInstance n k B r hr_pos ρ,
    optInt_multiBlockInstance hr_pos hBr ρ, optFrac_multiBlockInstance hr_pos hBr ρ, ?_⟩
  rw [optInt_multiBlockInstance hr_pos hBr]
  have hR_inv : 1 / ((R + 1 : ℕ) : ℝ) < η / 4 := by
    have h4 : 4 / η < ((R + 1 : ℕ) : ℝ) := by
      have : 4 / η ≤ (R : ℝ) := Nat.le_ceil _
      push_cast; linarith only [this]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((R + 1 : ℕ) : ℝ))]
    have hmul := (div_lt_iff₀ hη0).mp h4
    linarith only [hmul]
  have hsum_lt :
      (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            ¬ GoodMultiPerm hr_pos hBr (Nat.div_le_self (n * k) 2) R π)).card : ℝ) +
        1 / ((R + 1 : ℕ) : ℝ) < η := by
    linarith only [hbad_le, hexp_terms, hR_inv, hη0]
  have hk_Rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hk_Rpos
  dsimp [η] at hmul_lt
  linarith only [hρ, hmul_lt]

end Papers.arxiv_2210_07333
