module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14731.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG
import Papers.arxiv_2208_14731.Foundations

/-!
# Intersection Operation on Permutation Automata

Formalization of Section 3.5 (`lem:intersection-lower-interval`, Conjecture 18,
`lem:intersection-reachability`, `thm:unary-intersection-upper-interval`,
`cor:unary-intersection-dfa`, `lem:unary-intersection-nm`) from Christian Rauch and Markus Holzer,
"On the Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main definitions

* `intersectionMagicConjecture`: **Conjecture 18** (`main.tex:661-671`) on the magic numbers in
  `[max(n, m) + 1, nm - min(n, m)]` for unary PFA intersection.

## Main results

* `lem_intersection_lower_interval`: **Lemma 17** (`main.tex:642-656`).
* `lem_intersection_reachability`: **Lemma 19** (`main.tex:678-694`).
* `thm_unary_intersection_upper_interval_disjoint`, `thm_unary_intersection_upper_interval`:
  **Theorem 20** (`main.tex:707-722`).
* `cor_unary_intersection_dfa_disjoint`, `cor_unary_intersection_dfa`: **Corollary 21**
  (`main.tex:732-734`).
* `lem_unary_intersection_nm`: **Lemma 22** (`main.tex:739-755`).
-/

public section

namespace Papers.arxiv_2208_14731

universe u v

/-- Commutativity of `gInterPFAUnary`. -/
theorem gInterPFAUnary_comm (m n : ℕ) : gInterPFAUnary m n = gInterPFAUnary n m := by
  ext r
  simp only [mem_binaryOpRangePFAUnary]
  constructor <;> rintro ⟨L₁, L₂, h₁, h₂, hm, hn, hr⟩ <;>
    exact ⟨L₂, L₁, h₂, h₁, hn, hm, by rwa [inf_comm]⟩

/-- Commutativity of `gInterUnary`. -/
theorem gInterUnary_comm (m n : ℕ) : gInterUnary m n = gInterUnary n m := by
  ext r
  simp only [mem_binaryOpRangeUnary]
  constructor <;> rintro ⟨L₁, L₂, h₁, h₂, hm, hn, hr⟩ <;>
    exact ⟨L₂, L₁, h₂, h₁, hn, hm, by rwa [inf_comm]⟩

/-- **Lemma 17** (`lem:intersection-lower-interval`, `main.tex:642-656`):
For `m, n ≥ 1`, `[0, max(n, m)] ⊆ g^{asc,u}_{∩,PFA}(m, n)`. -/
theorem lem_intersection_lower_interval {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.Icc 0 (max n m) ⊆ gInterPFAUnary m n := by
  wlog hnm : n ≤ m generalizing m n
  · rw [gInterPFAUnary_comm, max_comm]
    exact this hn hm (by omega)
  intro α hα
  rw [max_eq_right hnm, Set.mem_Icc] at hα
  have hαm : α ≤ m := hα.2
  -- Use `B_len = n + 1`, `A_len = (m + 2) * B_len` (two empty trailing blocks ensure strict
  -- minimality for all `m, n ≥ 1` and `0 ≤ α ≤ m`, including `n = 1, m = 2, α = 1`).
  let B_len := n + 1
  have hB : 0 < B_len := by omega
  have hB_eq : B_len = n + 1 := rfl
  let A_len := (m + 2) * B_len
  have hA : 0 < A_len := Nat.mul_pos (by omega) hB
  have hA_eq : A_len = (m + 2) * B_len := rfl
  let I_B : Finset (Fin B_len) := Finset.univ.filter fun q : Fin B_len ↦ q.val < n
  have hminB : IsMinimalDFA (cyclicPFA B_len hB I_B) :=
    cyclicPFA_isMinimal_of_block hB I_B n hn (by omega) (by intro q; simp [I_B])
  have hcardB : I_B.card = n := by
    let eqv : Fin n ≃ { q : Fin B_len // q ∈ I_B } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_B]⟩
        invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    have hcard := (Fintype.card_congr eqv).symm
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  -- `I_A`: block `b < α` accepts at offset `0`; block `α ≤ b < m` accepts at offset `n`;
  -- blocks `m` and `m + 1` are empty (`2 * B_len` consecutive zeros).
  let I_A : Finset (Fin A_len) := Finset.univ.filter fun q : Fin A_len ↦
    (q.val / B_len < α ∧ q.val % B_len = 0) ∨
    (α ≤ q.val / B_len ∧ q.val / B_len < m ∧ q.val % B_len = n)
  have hIA_mem : ∀ q : Fin A_len, q ∈ I_A ↔
      (q.val / B_len < α ∧ q.val % B_len = 0) ∨
      (α ≤ q.val / B_len ∧ q.val / B_len < m ∧ q.val % B_len = n) := by
    intro q; simp [I_A]
  have hcardA : I_A.card = m := by
    let eqv : Fin m ≃ { q : Fin A_len // q ∈ I_A } :=
      { toFun := fun i ↦
          if hi : i.val < α then
            ⟨⟨i.val * B_len, by nlinarith [i.isLt, hA_eq, hB_eq]⟩, by
              rw [hIA_mem]; dsimp only
              have hdiv : (i.val * B_len) / B_len = i.val := Nat.mul_div_cancel i.val hB
              have hmod : (i.val * B_len) % B_len = 0 := Nat.mul_mod_left i.val B_len
              left; exact ⟨by omega, hmod⟩⟩
          else
            ⟨⟨i.val * B_len + n, by nlinarith [i.isLt, hA_eq, hB_eq]⟩, by
              rw [hIA_mem]; dsimp only
              have hdiv : (i.val * B_len + n) / B_len = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : n < B_len),
                  add_zero]
              have hmod : (i.val * B_len + n) % B_len = n := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n < B_len)]
              right; exact ⟨by omega, by omega, hmod⟩⟩
        invFun := fun q ↦ ⟨q.1.val / B_len, by have := (hIA_mem q.1).mp q.2; omega⟩
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with hi
          · ext; change (i.val * B_len) / B_len = i.val; exact Nat.mul_div_cancel i.val hB
          · ext; change (i.val * B_len + n) / B_len = i.val
            rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : n < B_len), add_zero]
        right_inv := fun q ↦ by
          have hq := (hIA_mem q.1).mp q.2
          dsimp only
          split_ifs with hi
          · apply Subtype.ext; apply Fin.ext
            have hrem : q.1.val % B_len = 0 := by omega
            change q.1.val / B_len * B_len = q.1.val
            have := Nat.div_add_mod q.1.val B_len
            rw [hrem, add_zero, Nat.mul_comm] at this; exact this
          · apply Subtype.ext; apply Fin.ext
            have hrem : q.1.val % B_len = n := by omega
            change q.1.val / B_len * B_len + n = q.1.val
            rw [← hrem, Nat.mul_comm]; exact Nat.div_add_mod q.1.val B_len }
    have hcard := (Fintype.card_congr eqv).symm
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  -- Minimality of `A`: the gap wrapping from the `(m - 1)`-th `1` to the `0`-th `1` has length
  -- `≥ 2 * B_len`, strictly exceeding every internal gap `≤ 2 * B_len - 2`.
  have hminA : IsMinimalDFA (cyclicPFA A_len hA I_A) := by
    have hA_split : A_len = m * B_len + 2 * B_len := by rw [hA_eq, Nat.add_mul]
    have hm1_split : (m - 1) * B_len + B_len = m * B_len := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    let lastPos : ℕ := if α = m then (m - 1) * B_len else m * B_len - 1
    let firstPos : ℕ := if α = 0 then n else 0
    have hlast_lt : lastPos < A_len := by
      dsimp only [lastPos]; split_ifs <;> omega
    have hlast_in : (⟨lastPos, hlast_lt⟩ : Fin A_len) ∈ I_A := by
      rw [hIA_mem]; dsimp only
      dsimp only [lastPos]
      split_ifs with hαm'
      · left
        rw [Nat.mul_div_cancel _ hB, Nat.mul_mod_left]
        omega
      · right
        have h1 : m * B_len - 1 = (m - 1) * B_len + n := by omega
        rw [h1, Nat.mul_comm (m - 1) B_len, Nat.mul_add_div hB, Nat.mul_add_mod,
          Nat.div_eq_of_lt (by omega : n < B_len), Nat.mod_eq_of_lt (by omega : n < B_len),
          add_zero]
        omega
    let q0_val : ℕ := lastPos + 1
    have hq0_lt : q0_val < A_len := by
      dsimp only [q0_val, lastPos]; split_ifs <;> omega
    let Z : ℕ := A_len - q0_val + firstPos
    have hZ_ge : 2 * B_len ≤ Z := by
      dsimp only [Z, q0_val, lastPos, firstPos]
      split_ifs <;> omega
    have hZ_lt : Z < A_len := by
      dsimp only [Z, q0_val, lastPos, firstPos]
      split_ifs <;> omega
    have hpred_q0 : cyclicShift hA (A_len - 1) ⟨q0_val, hq0_lt⟩ = ⟨lastPos, hlast_lt⟩ := by
      ext
      rw [cyclicShift_val]
      change (lastPos + 1 + (A_len - 1)) % A_len = lastPos
      have : lastPos + 1 + (A_len - 1) = lastPos + 1 * A_len := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlast_lt]
    have hfirst_lt : firstPos < A_len := by
      dsimp only [firstPos]; split_ifs <;> omega
    have hfirst_in : (⟨firstPos, hfirst_lt⟩ : Fin A_len) ∈ I_A := by
      rw [hIA_mem]; dsimp only [firstPos]
      split_ifs with hα0
      · right
        rw [Nat.div_eq_of_lt (by omega : n < B_len), Nat.mod_eq_of_lt (by omega : n < B_len)]
        omega
      · left; rw [Nat.zero_div, Nat.zero_mod]; omega
    have hZ_end : cyclicShift hA Z ⟨q0_val, hq0_lt⟩ = ⟨firstPos, hfirst_lt⟩ := by
      ext
      rw [cyclicShift_val]
      change (q0_val + (A_len - q0_val + firstPos)) % A_len = firstPos
      have : q0_val + (A_len - q0_val + firstPos) = firstPos + 1 * A_len := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfirst_lt]
    refine cyclicPFA_isMinimal_of_unique_bounded_zero_run hA I_A Z ⟨q0_val, hq0_lt⟩
      ⟨by rw [hpred_q0]; exact hlast_in, ?_, by rw [hZ_end]; exact hfirst_in⟩ ?_
    · intro s hs
      rw [hIA_mem, cyclicShift_val]
      dsimp only
      by_cases hwrap : q0_val + s < A_len
      · rw [Nat.mod_eq_of_lt hwrap]
        dsimp only [q0_val, lastPos] at hwrap ⊢
        split_ifs with hαm'
        · by_cases hblk : (m - 1) * B_len + 1 + s < m * B_len
          · have hrem_lt : 1 + s < B_len := by omega
            have hmod : ((m - 1) * B_len + 1 + s) % B_len = 1 + s := by
              rw [Nat.add_assoc, Nat.mul_comm (m - 1) B_len, Nat.mul_add_mod,
                Nat.mod_eq_of_lt hrem_lt]
            rw [hmod]
            rintro (⟨_, h0⟩ | ⟨hlo, hhi, _⟩) <;> omega
          · have hdiv_ge : m ≤ ((m - 1) * B_len + 1 + s) / B_len :=
              (Nat.le_div_iff_mul_le hB).mpr (by omega)
            omega
        · have hge : m * B_len ≤ m * B_len - 1 + 1 + s := by omega
          have hdiv_ge : m ≤ (m * B_len - 1 + 1 + s) / B_len :=
            (Nat.le_div_iff_mul_le hB).mpr hge
          omega
      · have hmodA : (q0_val + s) % A_len = q0_val + s - A_len := by
          have hsplit : q0_val + s = (q0_val + s - A_len) + 1 * A_len := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmodA]
        have hlt_first : q0_val + s - A_len < firstPos := by omega
        dsimp only [firstPos] at hlt_first
        split_ifs at hlt_first with hα0
        · rw [Nat.div_eq_of_lt (by omega : q0_val + s - A_len < B_len),
            Nat.mod_eq_of_lt (by omega : q0_val + s - A_len < B_len)]
          omega
        · omega
    · intro q ⟨hprev, hzeros, _⟩
      -- Let `p = pred q ∈ I_A`; if `p ≠ lastPos` then the next `I_A` element is `< 2 * B_len` away
      let p := cyclicShift hA (A_len - 1) q
      have hp_in : p ∈ I_A := hprev
      have hq_eq_succ : q = cyclicShift hA 1 p := by
        rw [cyclicShift_add]
        ext
        rw [cyclicShift_val]
        have : q.val + (A_len - 1 + 1) = q.val + 1 * A_len := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
      have hp_mem := (hIA_mem p).mp hp_in
      have hp_blk_lt : p.val / B_len < m := by omega
      by_cases hp_last : p.val / B_len = m - 1
      · -- `p` is in block `m - 1`, so `p.val = lastPos`, hence `q = ⟨q0_val, hq0_lt⟩`
        have hp_val : p.val = lastPos := by
          have hdiv := Nat.div_add_mod p.val B_len
          rw [hp_last, Nat.mul_comm] at hdiv
          dsimp only [lastPos]
          split_ifs with hαm'
          · have hrem : p.val % B_len = 0 := by omega
            omega
          · have hrem : p.val % B_len = n := by omega
            have : (m - 1) * B_len + B_len = m * B_len := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            omega
        rw [hq_eq_succ]
        ext
        rw [cyclicShift_val, hp_val]
        exact Nat.mod_eq_of_lt hq0_lt
      · -- `p.val / B_len < m - 1`: block `b + 1` element of `I_A` is at shift `s < 2 * B_len ≤ Z`
        exfalso
        let b := p.val / B_len
        have hb_lt : b + 1 < m := by omega
        let nextPos : ℕ := if b + 1 < α then (b + 1) * B_len else (b + 1) * B_len + n
        have hnext_lt : nextPos < A_len := by
          have h1 : (b + 1 + 1) * B_len ≤ (m + 2) * B_len :=
            Nat.mul_le_mul_right B_len (by omega)
          rw [Nat.add_mul, one_mul] at h1
          dsimp only [nextPos]
          split_ifs <;> omega
        have hnext_in : (⟨nextPos, hnext_lt⟩ : Fin A_len) ∈ I_A := by
          rw [hIA_mem]; dsimp only
          dsimp only [nextPos]
          split_ifs with hb1
          · left; rw [Nat.mul_div_cancel _ hB, Nat.mul_mod_left]; exact ⟨hb1, rfl⟩
          · right
            rw [Nat.mul_comm (b + 1) B_len, Nat.mul_add_div hB, Nat.mul_add_mod,
              Nat.div_eq_of_lt (by omega : n < B_len), Nat.mod_eq_of_lt (by omega : n < B_len),
              add_zero]
            omega
        have hdiv_p : p.val = b * B_len + p.val % B_len := by
          have := Nat.div_add_mod p.val B_len
          rw [Nat.mul_comm] at this; exact this.symm
        have hb1_eq : (b + 1) * B_len = b * B_len + B_len := by rw [Nat.add_mul, one_mul]
        have hp_lt_next : p.val < nextPos := by
          have hrem := Nat.mod_lt p.val hB
          dsimp only [nextPos]
          split_ifs <;> omega
        have hdiff_le : nextPos - p.val ≤ 2 * B_len - 1 := by
          dsimp only [nextPos]
          split_ifs <;> omega
        let s := nextPos - p.val - 1
        have hs_lt : s < Z := by omega
        apply hzeros s hs_lt
        have hshift_eq : cyclicShift hA s q = ⟨nextPos, hnext_lt⟩ := by
          rw [hq_eq_succ, cyclicShift_add]
          ext
          rw [cyclicShift_val]
          have : p.val + (1 + s) = nextPos := by omega
          rw [this, Nat.mod_eq_of_lt hnext_lt]
        rw [hshift_eq]
        exact hnext_in
  -- Compute `L(A) ⊓ L(B)`: accepting states `I_C = { q | q / B_len < α ∧ q % B_len = 0 }`
  let I_C : Finset (Fin A_len) := Finset.univ.filter fun q : Fin A_len ↦
    q.val / B_len < α ∧ q.val % B_len = 0
  have hinter_eq : (cyclicPFA A_len hA I_A).accepts ⊓ (cyclicPFA B_len hB I_B).accepts =
      (cyclicPFA A_len hA I_C).accepts := by
    ext w
    change (w ∈ (cyclicPFA A_len hA I_A).accepts ∧ w ∈ (cyclicPFA B_len hB I_B).accepts) ↔ _
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [I_A, I_B, I_C, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (w.length % A_len) % B_len = w.length % B_len :=
      Nat.mod_mul_left_mod w.length (m + 2) B_len
    rw [← hmod]
    omega
  rw [mem_binaryOpRangePFAUnary]
  refine ⟨(cyclicPFA A_len hA I_A).accepts, (cyclicPFA B_len hB I_B).accepts,
    cyclicPFA_accepts_isPRegular A_len hA I_A, cyclicPFA_accepts_isPRegular B_len hB I_B,
    by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
    by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
    ?_⟩
  rw [hinter_eq]
  by_cases hα0 : α = 0
  · subst hα0
    have hemp : (cyclicPFA A_len hA I_C).accepts = 0 := by
      ext w; rw [mem_cyclicPFA_accepts]; simp [I_C]
    rw [hemp, acceptingStateComplexity_zero]
  · have hα1 : 1 ≤ α := Nat.pos_of_ne_zero hα0
    have hcardC : I_C.card = α := by
      let eqv : Fin α ≃ { q : Fin A_len // q ∈ I_C } :=
        { toFun := fun i ↦ ⟨⟨i.val * B_len, by
            have : i.val < m + 2 := by have := i.isLt; omega
            exact Nat.mul_lt_mul_of_pos_right this hB⟩, by
            simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [Nat.mul_div_cancel _ hB]; exact i.isLt, Nat.mul_mod_left _ _⟩⟩
          invFun := fun q ↦ ⟨q.1.val / B_len, (Finset.mem_filter.mp q.2).2.1⟩
          left_inv := fun i ↦ Fin.ext (by
            change (i.val * B_len) / B_len = i.val; exact Nat.mul_div_cancel _ hB)
          right_inv := fun q ↦ Subtype.ext (Fin.ext (by
            have hq := (Finset.mem_filter.mp q.2).2
            change q.1.val / B_len * B_len = q.1.val
            have := Nat.div_add_mod q.1.val B_len
            rw [hq.2, add_zero, Nat.mul_comm] at this; exact this)) }
      have hcard := (Fintype.card_congr eqv).symm
      rw [Fintype.card_coe, Fintype.card_fin] at hcard
      exact hcard
    -- Minimality of `C`: unique longest zero-run starts at `(α - 1) * B_len + 1` of length
    -- `A_len - ((α - 1) * B_len + 1) ≥ 3 * B_len - 1 > B_len - 1`.
    have hminC : IsMinimalDFA (cyclicPFA A_len hA I_C) := by
      have hA_split : A_len = m * B_len + 2 * B_len := by rw [hA_eq, Nat.add_mul]
      have hα_le_mB : α * B_len ≤ m * B_len := Nat.mul_le_mul_right B_len hαm
      have hα1_split : (α - 1) * B_len + B_len = α * B_len := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hα1]
      let q0_val := (α - 1) * B_len + 1
      have hq0_lt : q0_val < A_len := by omega
      let Z := A_len - q0_val
      have hZ_ge : 2 * B_len ≤ Z := by omega
      have hpred : cyclicShift hA (A_len - 1) ⟨q0_val, hq0_lt⟩ =
          ⟨(α - 1) * B_len, by omega⟩ := by
        ext; rw [cyclicShift_val]
        change ((α - 1) * B_len + 1 + (A_len - 1)) % A_len = (α - 1) * B_len
        have : (α - 1) * B_len + 1 + (A_len - 1) = (α - 1) * B_len + 1 * A_len := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hZ_end : cyclicShift hA Z ⟨q0_val, hq0_lt⟩ = ⟨0, hA⟩ := by
        ext; rw [cyclicShift_val]
        have : q0_val + Z = A_len := by omega
        rw [this, Nat.mod_self]
      have hpred_in : cyclicShift hA (A_len - 1) ⟨q0_val, hq0_lt⟩ ∈ I_C := by
        rw [hpred]
        simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_div_cancel _ hB, Nat.mul_mod_left]
        exact ⟨by omega, rfl⟩
      have h0_in : (⟨0, hA⟩ : Fin A_len) ∈ I_C := by
        simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_div, Nat.zero_mod]
        exact ⟨by omega, trivial⟩
      refine cyclicPFA_isMinimal_of_unique_bounded_zero_run hA I_C Z ⟨q0_val, hq0_lt⟩
        ⟨hpred_in, ?_, by rw [hZ_end]; exact h0_in⟩ ?_
      · intro s hs
        simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
        have hlt : q0_val + s < A_len := by omega
        rw [Nat.mod_eq_of_lt hlt]
        by_cases h1 : q0_val + s < α * B_len
        · have hrem : ((α - 1) * B_len + 1 + s) % B_len = 1 + s := by
            rw [Nat.add_assoc, Nat.mul_comm (α - 1) B_len, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : 1 + s < B_len)]
          change ¬ (((α - 1) * B_len + 1 + s) / B_len < α ∧ ((α - 1) * B_len + 1 + s) % B_len = 0)
          rw [hrem]; omega
        · have hdiv_ge : α ≤ (q0_val + s) / B_len := (Nat.le_div_iff_mul_le hB).mpr (by omega)
          omega
      · intro q ⟨hprev, hzeros, _⟩
        let p := cyclicShift hA (A_len - 1) q
        have hq_eq_succ : q = cyclicShift hA 1 p := by
          rw [cyclicShift_add]; ext; rw [cyclicShift_val]
          have : q.val + (A_len - 1 + 1) = q.val + 1 * A_len := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        have hp_mem : p.val / B_len < α ∧ p.val % B_len = 0 := (Finset.mem_filter.mp hprev).2
        by_cases hp_last : p.val / B_len = α - 1
        · have hp_val : p.val = (α - 1) * B_len := by
            have := Nat.div_add_mod p.val B_len
            rw [hp_last, hp_mem.2, add_zero, Nat.mul_comm] at this; exact this.symm
          rw [hq_eq_succ]; ext; rw [cyclicShift_val, hp_val]
          exact Nat.mod_eq_of_lt hq0_lt
        · exfalso
          have hb_lt : p.val / B_len + 1 < α := by omega
          have hp_val : p.val = (p.val / B_len) * B_len := by
            have := Nat.div_add_mod p.val B_len
            rw [hp_mem.2, add_zero, Nat.mul_comm] at this; exact this.symm
          apply hzeros (B_len - 1) (by omega)
          rw [hq_eq_succ, cyclicShift_add]
          simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
          have hsum : p.val + (1 + (B_len - 1)) = (p.val / B_len + 1) * B_len := by
            conv_lhs => rw [hp_val]
            rw [Nat.add_one_mul]; omega
          have hlt : (p.val / B_len + 1) * B_len < A_len :=
            Nat.mul_lt_mul_of_pos_right (by omega) hB
          rw [hsum, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hB, Nat.mul_mod_left]
          exact ⟨hb_lt, rfl⟩
    rw [asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]

/-- **Conjecture 18** (`main.tex:661-671`):
All numbers in `[max(n, m) + 1, nm - min(n, m)]` outside `[max(n, m), n + m]` and outside
multiples `t_n * x_m` (with `0 < t_n ∣ n`) and `t_m * x_n` (with `0 < t_m ∣ m`) are magic for
unary PFA intersection `g^{asc,u}_{∩,PFA}(m, n)`. -/
public def intersectionMagicConjecture (m n : ℕ) : Prop :=
  ∀ α ∈ Set.Icc (max n m + 1) (n * m - min n m),
    α ∉ Set.Icc (max n m) (n + m) →
    (∀ t_n x_m : ℕ, t_n ≠ 0 → t_n ∣ n → x_m ≤ (n * m - min n m) / t_n → α ≠ t_n * x_m) →
    (∀ t_m x_n : ℕ, t_m ≠ 0 → t_m ∣ m → x_n ≤ (n * m - min n m) / t_m → α ≠ t_m * x_n) →
    α ∉ gInterPFAUnary m n

private theorem dfa_inter_evalFrom {α : Type u} {σA σB : Type v}
    (A : DFA α σA) (B : DFA α σB) (p : σA × σB) (w : List α) :
    (A.inter B).evalFrom p w = (A.evalFrom p.1 w, B.evalFrom p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a t ih => exact ih (A.step p.1 a, B.step p.2 a)

private theorem dfa_inter_eval {α : Type u} {σA σB : Type v}
    (A : DFA α σA) (B : DFA α σB) (w : List α) :
    (A.inter B).eval w = (A.eval w, B.eval w) :=
  dfa_inter_evalFrom A B (A.start, B.start) w

private theorem unary_evalFrom_replicate {σ : Type*} (M : DFA Unit σ) (q : σ) (k : ℕ) :
    M.evalFrom q (List.replicate k ()) = (fun s ↦ M.step s ())^[k] q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih, Function.iterate_succ_apply]

/-- **Lemma 19** (`lem:intersection-reachability`, `main.tex:678-694`):
For finite unary PFAs `A` and `B` (in particular, minimal unary PFAs), if `(q₀, p₀)`, `(q₁, p₀)`,
and `(q₀, p₁)` are initially reachable in the cross product automaton `A.inter B`, then `(q₁, p₁)`
is also initially reachable in `A.inter B`. -/
theorem lem_intersection_reachability {σA σB : Type v} [Finite σA] [Finite σB]
    {A : DFA Unit σA} {B : DFA Unit σB} (hA : IsPermutationDFA A) (hB : IsPermutationDFA B)
    {q₀ q₁ : σA} {p₀ p₁ : σB}
    (h00 : ∃ w, (A.inter B).eval w = (q₀, p₀))
    (h10 : ∃ w, (A.inter B).eval w = (q₁, p₀))
    (h01 : ∃ w, (A.inter B).eval w = (q₀, p₁)) :
    ∃ w, (A.inter B).eval w = (q₁, p₁) := by
  obtain ⟨w₀, hw₀⟩ := h00
  obtain ⟨w₁, hw₁⟩ := h10
  obtain ⟨w₂, hw₂⟩ := h01
  rw [dfa_inter_eval, Prod.mk.injEq] at hw₀ hw₁ hw₂
  obtain ⟨P_A, hPA_pos, hPA_id⟩ := hA.exists_pow_eq_id ()
  obtain ⟨P_B, hPB_pos, hPB_id⟩ := hB.exists_pow_eq_id ()
  let P := P_A * P_B
  have hP_pos : 0 < P := Nat.mul_pos hPA_pos hPB_pos
  have hPA_fn : (fun s ↦ A.step s ())^[P_A] = id :=
    funext fun q ↦ by rw [← unary_evalFrom_replicate]; exact hPA_id q
  have hPB_fn : (fun s ↦ B.step s ())^[P_B] = id :=
    funext fun q ↦ by rw [← unary_evalFrom_replicate]; exact hPB_id q
  have hiterA : ∀ k, (fun s ↦ A.step s ())^[k * P] = id := by
    intro k
    have : k * P = P_A * (k * P_B) := by ring
    rw [this, Function.iterate_mul, hPA_fn]
    exact Function.iterate_id _
  have hiterB : ∀ k, (fun s ↦ B.step s ())^[k * P] = id := by
    intro k
    have : k * P = P_B * (k * P_A) := by ring
    rw [this, Function.iterate_mul, hPB_fn]
    exact Function.iterate_id _
  let l₀ := w₀.length
  let l₁ := w₁.length
  let l₂ := w₂.length
  have hA0 : (fun s ↦ A.step s ())^[l₀] A.start = q₀ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₀]; exact hw₀.1
  have hB0 : (fun s ↦ B.step s ())^[l₀] B.start = p₀ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₀]; exact hw₀.2
  have hA1 : (fun s ↦ A.step s ())^[l₁] A.start = q₁ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₁]; exact hw₁.1
  have hB1 : (fun s ↦ B.step s ())^[l₁] B.start = p₀ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₁]; exact hw₁.2
  have hA2 : (fun s ↦ A.step s ())^[l₂] A.start = q₀ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₂]; exact hw₂.1
  have hB2 : (fun s ↦ B.step s ())^[l₂] B.start = p₁ := by
    rw [← unary_evalFrom_replicate, ← list_unit_eq_replicate w₂]; exact hw₂.2
  let k := l₀ + 1
  have hl₀_le : l₀ ≤ k * P := by
    have : k * 1 ≤ k * P := Nat.mul_le_mul_left k hP_pos
    omega
  let d := k * P - l₀
  refine ⟨List.replicate (l₁ + l₂ + d) (), ?_⟩
  rw [dfa_inter_eval, Prod.mk.injEq]
  constructor
  · change A.evalFrom A.start (List.replicate (l₁ + l₂ + d) ()) = q₁
    rw [unary_evalFrom_replicate]
    have hstepA : (fun s ↦ A.step s ())^[l₂ + d] A.start = A.start := by
      calc
        (fun s ↦ A.step s ())^[l₂ + d] A.start
            = (fun s ↦ A.step s ())^[d] ((fun s ↦ A.step s ())^[l₂] A.start) := by
              rw [Nat.add_comm, Function.iterate_add_apply]
        _ = (fun s ↦ A.step s ())^[d] ((fun s ↦ A.step s ())^[l₀] A.start) := by rw [hA2, hA0]
        _ = (fun s ↦ A.step s ())^[k * P] A.start := by
              rw [← Function.iterate_add_apply, show d + l₀ = k * P by omega]
        _ = A.start := by rw [hiterA k]; rfl
    rw [show l₁ + l₂ + d = l₁ + (l₂ + d) by omega, Function.iterate_add_apply, hstepA, hA1]
  · change B.evalFrom B.start (List.replicate (l₁ + l₂ + d) ()) = p₁
    rw [unary_evalFrom_replicate]
    have hstepB : (fun s ↦ B.step s ())^[l₁ + d] B.start = B.start := by
      calc
        (fun s ↦ B.step s ())^[l₁ + d] B.start
            = (fun s ↦ B.step s ())^[d] ((fun s ↦ B.step s ())^[l₁] B.start) := by
              rw [Nat.add_comm, Function.iterate_add_apply]
        _ = (fun s ↦ B.step s ())^[d] ((fun s ↦ B.step s ())^[l₀] B.start) := by rw [hB1, hB0]
        _ = (fun s ↦ B.step s ())^[k * P] B.start := by
              rw [← Function.iterate_add_apply, show d + l₀ = k * P by omega]
        _ = B.start := by rw [hiterB k]; rfl
    rw [show l₁ + l₂ + d = l₂ + (l₁ + d) by omega, Function.iterate_add_apply, hstepB, hB2]

/-- Core CRT cardinality bound for the intersection of two cyclic accepting sets `I₁ ⊆ Fin k₁`
and `I₂ ⊆ Fin k₂`: the product accepting set `K ⊆ Fin (lcm k₁ k₂)` has cardinality either
`I₁.card * I₂.card` or at most `I₁.card * I₂.card - min I₂.card I₁.card`. -/
private theorem cyclic_inter_lcm_card_cases {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (I₁ : Finset (Fin k₁)) (I₂ : Finset (Fin k₂)) :
    let L := Nat.lcm k₁ k₂
    let K : Finset (Fin L) := Finset.univ.filter fun z : Fin L ↦
      (⟨z.val % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁) ∈ I₁ ∧
      (⟨z.val % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂) ∈ I₂
    K.card = I₁.card * I₂.card ∨ K.card ≤ I₁.card * I₂.card - min I₂.card I₁.card := by
  classical
  let L := Nat.lcm k₁ k₂
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hk₁) (Nat.ne_of_gt hk₂))
  let d := Nat.gcd k₁ k₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k₂ hk₁
  have hd_dvd_k₁ : d ∣ k₁ := Nat.gcd_dvd_left k₁ k₂
  have hd_dvd_k₂ : d ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
  have hk₁_dvd_L : k₁ ∣ L := Nat.dvd_lcm_left k₁ k₂
  have hk₂_dvd_L : k₂ ∣ L := Nat.dvd_lcm_right k₁ k₂
  let K : Finset (Fin L) := Finset.univ.filter fun z : Fin L ↦
    (⟨z.val % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁) ∈ I₁ ∧
    (⟨z.val % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂) ∈ I₂
  let A : Fin d → Finset (Fin k₁) := fun r ↦ I₁.filter fun x ↦ x.val % d = r.val
  let B : Fin d → Finset (Fin k₂) := fun r ↦ I₂.filter fun y ↦ y.val % d = r.val
  let C : Fin d → Finset (Fin L) := fun r ↦ K.filter fun z ↦ z.val % d = r.val
  -- For each residue `r : Fin d`, `(C r).card = (A r).card * (B r).card` via generalized CRT.
  have hC_card : ∀ r : Fin d, (C r).card = (A r).card * (B r).card := by
    intro r
    have hbij : (C r).card = ((A r) ×ˢ (B r)).card := by
      refine Finset.card_bij
        (fun z _ ↦ ((⟨z.val % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁),
                    (⟨z.val % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂))) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz
        have hzK := (Finset.mem_filter.mp hz.1).2
        rw [Finset.mem_product]
        constructor
        · rw [Finset.mem_filter]
          exact ⟨hzK.1, by rw [Nat.mod_mod_of_dvd z.val hd_dvd_k₁]; exact hz.2⟩
        · rw [Finset.mem_filter]
          exact ⟨hzK.2, by rw [Nat.mod_mod_of_dvd z.val hd_dvd_k₂]; exact hz.2⟩
      · intro z₁ _ z₂ _ heq
        have h1 : z₁.val % k₁ = z₂.val % k₁ := congrArg (fun p ↦ p.1.val) heq
        have h2 : z₁.val % k₂ = z₂.val % k₂ := congrArg (fun p ↦ p.2.val) heq
        have hdvd : ∀ a b : ℕ, a < L → b < L → a ≤ b →
            a % k₁ = b % k₁ → a % k₂ = b % k₂ → a = b := by
          intro a b ha hb hab hmod1 hmod2
          have hd1 : k₁ ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod1
          have hd2 : k₂ ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod2
          have hdL : L ∣ b - a := Nat.lcm_dvd hd1 hd2
          obtain ⟨t, ht⟩ := hdL
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · omega
          · have : L ≤ L * t := Nat.le_mul_of_pos_right L htpos
            omega
        rcases le_total z₁.val z₂.val with hle | hle
        · exact Fin.ext (hdvd z₁.val z₂.val z₁.isLt z₂.isLt hle h1 h2)
        · exact Fin.ext (hdvd z₂.val z₁.val z₂.isLt z₁.isLt hle h1.symm h2.symm).symm
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        rcases hp with ⟨⟨hxI₁, hxd⟩, ⟨hyI₂, hyd⟩⟩
        -- Solve `z ≡ x [MOD k₁]` and `z ≡ y [MOD k₂]` via Bezout's identity for `d = gcd k₁ k₂`.
        let q : ℤ := (p.2.val / d : ℕ) - (p.1.val / d : ℕ)
        have hdiff : (p.2.val : ℤ) - (p.1.val : ℤ) = (d : ℤ) * q := by
          have hx := Nat.div_add_mod p.1.val d
          have hy := Nat.div_add_mod p.2.val d
          have hxz : (p.1.val : ℤ) = (d : ℤ) * (p.1.val / d : ℕ) + (r.val : ℤ) := by
            exact_mod_cast (by rw [hxd] at hx; exact hx.symm)
          have hyz : (p.2.val : ℤ) = (d : ℤ) * (p.2.val / d : ℕ) + (r.val : ℤ) := by
            exact_mod_cast (by rw [hyd] at hy; exact hy.symm)
          dsimp only [q]
          linarith
        have hbez : (d : ℤ) = (k₁ : ℤ) * Nat.gcdA k₁ k₂ + (k₂ : ℤ) * Nat.gcdB k₁ k₂ :=
          Nat.gcd_eq_gcd_ab k₁ k₂
        let z_int : ℤ := (p.1.val : ℤ) + (k₁ : ℤ) * (Nat.gcdA k₁ k₂ * q)
        have hz_int_y : z_int = (p.2.val : ℤ) + (k₂ : ℤ) * (-(Nat.gcdB k₁ k₂ * q)) := by
          dsimp only [z_int]
          have : (d : ℤ) * q = (k₁ : ℤ) * (Nat.gcdA k₁ k₂ * q) +
              (k₂ : ℤ) * (Nat.gcdB k₁ k₂ * q) := by
            rw [hbez]; ring
          linarith
        have hL_int_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
        let z_nat : ℕ := (z_int % (L : ℤ)).toNat
        have hz_cast : (z_nat : ℤ) = z_int % (L : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg z_int (ne_of_gt hL_int_pos))
        have hz_lt : z_nat < L := by
          have : (z_nat : ℤ) < (L : ℤ) := by
            rw [hz_cast]; exact Int.emod_lt_of_pos z_int hL_int_pos
          exact_mod_cast this
        have hz_mod1 : z_nat % k₁ = p.1.val := by
          have hmodz : ((z_nat % k₁ : ℕ) : ℤ) = (p.1.val : ℤ) := by
            rw [Int.natCast_emod, hz_cast,
              Int.emod_emod_of_dvd z_int (Int.natCast_dvd_natCast.mpr hk₁_dvd_L)]
            dsimp only [z_int]
            rw [Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr p.1.isLt)]
          exact_mod_cast hmodz
        have hz_mod2 : z_nat % k₂ = p.2.val := by
          have hmodz : ((z_nat % k₂ : ℕ) : ℤ) = (p.2.val : ℤ) := by
            rw [Int.natCast_emod, hz_cast,
              Int.emod_emod_of_dvd z_int (Int.natCast_dvd_natCast.mpr hk₂_dvd_L),
              hz_int_y, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr p.2.isLt)]
          exact_mod_cast hmodz
        refine ⟨⟨z_nat, hz_lt⟩, ?_, Prod.ext (Fin.ext hz_mod1) (Fin.ext hz_mod2)⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by convert hxI₁ using 1; exact Fin.ext hz_mod1,
                 by convert hyI₂ using 1; exact Fin.ext hz_mod2⟩
        · rw [← Nat.mod_mod_of_dvd z_nat hd_dvd_k₁, hz_mod1, hxd]
    rw [hbij, Finset.card_product]
  have hsum_A : ∑ r : Fin d, (A r).card = I₁.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin k₁ ↦ (⟨x.val % d, Nat.mod_lt _ hd⟩ : Fin d))
      (s := I₁) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hcard]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact congrArg Finset.card (by ext x; simp [A, Fin.ext_iff])
  have hsum_B : ∑ r : Fin d, (B r).card = I₂.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun y : Fin k₂ ↦ (⟨y.val % d, Nat.mod_lt _ hd⟩ : Fin d))
      (s := I₂) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hcard]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact congrArg Finset.card (by ext y; simp [B, Fin.ext_iff])
  have hsum_K : K.card = ∑ r : Fin d, (A r).card * (B r).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun z : Fin L ↦ (⟨z.val % d, Nat.mod_lt _ hd⟩ : Fin d))
      (s := K) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hcard]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hC_card r]
    exact congrArg Finset.card (by ext z; simp [C, Fin.ext_iff])
  -- Handle empty `I₁` or `I₂` first so `I₁.card, I₂.card ≥ 1` below.
  rcases Nat.eq_zero_or_pos I₁.card with hI₁0 | hI₁pos
  · left
    have hA0 : ∀ r : Fin d, (A r).card = 0 := fun r ↦ by
      have hle : (A r).card ≤ I₁.card :=
        Finset.card_le_card (Finset.filter_subset (fun x : Fin k₁ ↦ x.val % d = r.val) I₁)
      omega
    rw [hsum_K, hI₁0, zero_mul]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hA0 r, zero_mul]
  rcases Nat.eq_zero_or_pos I₂.card with hI₂0 | hI₂pos
  · left
    have hB0 : ∀ r : Fin d, (B r).card = 0 := fun r ↦ by
      have hle : (B r).card ≤ I₂.card :=
        Finset.card_le_card (Finset.filter_subset (fun y : Fin k₂ ↦ y.val % d = r.val) I₂)
      omega
    rw [hsum_K, hI₂0, mul_zero]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hB0 r, mul_zero]
  -- Now compare `∑ r, a_r * b_r` against `I₁.card * I₂.card`:
  -- Either some `r₀` has `a_{r₀} = I₁.card` (`a_r = 0` for `r ≠ r₀`), or every `a_r < I₁.card`.
  by_cases hex : ∃ r₀ : Fin d, (A r₀).card = I₁.card
  · obtain ⟨r₀, hr₀⟩ := hex
    have hzero : ∀ r : Fin d, r ≠ r₀ → (A r).card = 0 := by
      intro r hrne
      have hle : (A r₀).card + (A r).card ≤ ∑ s : Fin d, (A s).card := by
        have hpair : ({r₀, r} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset (f := fun s : Fin d ↦ (A s).card) hpair
        rwa [Finset.sum_pair hrne.symm] at hsum_le
      omega
    have hK_eq : K.card = I₁.card * (B r₀).card := by
      rw [hsum_K, Finset.sum_eq_single r₀]
      · rw [hr₀]
      · intro r _ hrne; rw [hzero r hrne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hBr_le : (B r₀).card ≤ I₂.card := by
      rw [← hsum_B]
      exact Finset.single_le_sum (f := fun s : Fin d ↦ (B s).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)
    rcases eq_or_lt_of_le hBr_le with hEq | hLt
    · left; rw [hK_eq, hEq]
    · right
      have h1 : I₁.card * (B r₀).card ≤ I₁.card * (I₂.card - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : I₁.card * (I₂.card - 1) = I₁.card * I₂.card - I₁.card := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have h3 : min I₂.card I₁.card ≤ I₁.card := min_le_right _ _
      exact (hK_eq.le.trans h1).trans (by rw [h2]; exact Nat.sub_le_sub_left h3 _)
  · push Not at hex
    right
    have hall : ∀ r : Fin d, (A r).card ≤ I₁.card - 1 := by
      intro r
      have hle : (A r).card ≤ I₁.card := by
        rw [← hsum_A]
        exact Finset.single_le_sum (f := fun s : Fin d ↦ (A s).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have hne := hex r
      omega
    have hK_le : K.card ≤ (I₁.card - 1) * I₂.card := by
      calc
        K.card = ∑ r : Fin d, (A r).card * (B r).card := hsum_K
        _ ≤ ∑ r : Fin d, (I₁.card - 1) * (B r).card :=
          Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (hall r)
        _ = (I₁.card - 1) * ∑ r : Fin d, (B r).card := (Finset.mul_sum _ _ _).symm
        _ = (I₁.card - 1) * I₂.card := by rw [hsum_B]
    have h2 : (I₁.card - 1) * I₂.card = I₁.card * I₂.card - I₂.card := by
      rw [Nat.mul_sub_right_distrib, one_mul]
    have h3 : min I₂.card I₁.card ≤ I₂.card := min_le_left _ _
    exact hK_le.trans (by rw [h2]; exact Nat.sub_le_sub_left h3 _)

/-- Helper: if `α ∣ m * n` and `n * m - min n m + 1 ≤ α ≤ n * m - 1`, contradiction. -/
private theorem not_dvd_mul_in_upper_interval {m n α : ℕ}
    (hlo : n * m - min n m + 1 ≤ α) (hhi : α ≤ n * m - 1) (hdvd : α ∣ m * n) : False := by
  have hmin2 : 2 ≤ min n m := by omega
  have hmn_ge : 2 * min n m ≤ n * m := by
    have hm_ge : min n m ≤ m := min_le_right n m
    have hn_ge : min n m ≤ n := min_le_left n m
    have hprod : min n m * min n m ≤ n * m := Nat.mul_le_mul hn_ge hm_ge
    have h2 : 2 * min n m ≤ min n m * min n m := Nat.mul_le_mul_right _ hmin2
    exact h2.trans hprod
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    by_contra hlt
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [mul_zero] at hq
      have : 0 < m * n := by rw [Nat.mul_comm]; omega
      omega
    · rw [mul_one, Nat.mul_comm] at hq
      omega
  have h2α : 2 * α ≤ m * n := by
    rw [hq, Nat.mul_comm α q]
    exact Nat.mul_le_mul_right α hq2
  rw [Nat.mul_comm m n] at h2α
  omega

/-- **Theorem 20 (disjointness)** (`thm:unary-intersection-upper-interval`, `main.tex:707-722`):
For all `m, n : ℕ`, no integer in `[nm - min(n, m) + 1, nm - 1]` belongs to
`g^{asc,u}_{∩,PFA}(m, n)`. -/
theorem thm_unary_intersection_upper_interval_disjoint (m n : ℕ) :
    Disjoint (Set.Icc (n * m - min n m + 1) (n * m - 1)) (gInterPFAUnary m n) := by
  rw [Set.disjoint_left]
  intro α hα hmem
  rw [Set.mem_Icc] at hα
  rw [mem_binaryOpRangePFAUnary] at hmem
  rcases hmem with ⟨L₁, L₂, hpfa₁, hpfa₂, hm, hn, rfl⟩
  obtain ⟨k₁, hk₁, I₁, hmin₁, hL₁⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA L₁).mp hpfa₁
  obtain ⟨k₂, hk₂, I₂, hmin₂, hL₂⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA L₂).mp hpfa₂
  have hcard₁ : I₁.card = m := by
    rw [← cyclicPFA_acceptCount k₁ hk₁ I₁, ← asc_eq_acceptCount_of_isMinimal hmin₁ hL₁, hm]
  have hcard₂ : I₂.card = n := by
    rw [← cyclicPFA_acceptCount k₂ hk₂ I₂, ← asc_eq_acceptCount_of_isMinimal hmin₂ hL₂, hn]
  let L := Nat.lcm k₁ k₂
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hk₁) (Nat.ne_of_gt hk₂))
  let K : Finset (Fin L) := Finset.univ.filter fun z : Fin L ↦
    (⟨z.val % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁) ∈ I₁ ∧
    (⟨z.val % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂) ∈ I₂
  have hinter : L₁ ⊓ L₂ = (cyclicPFA L hL K).accepts := by
    rw [← hL₁, ← hL₂]
    ext w
    change (w ∈ (cyclicPFA k₁ hk₁ I₁).accepts ∧ w ∈ (cyclicPFA k₂ hk₂ I₂).accepts) ↔ _
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : w.length % L % k₁ = w.length % k₁ :=
      Nat.mod_mod_of_dvd w.length (Nat.dvd_lcm_left k₁ k₂)
    have h2 : w.length % L % k₂ = w.length % k₂ :=
      Nat.mod_mod_of_dvd w.length (Nat.dvd_lcm_right k₁ k₂)
    simp only [h1, h2]
  have hdvd : acceptingStateComplexity (L₁ ⊓ L₂) ∣ K.card := by
    rw [hinter]; exact (acceptingStateComplexity_cyclicPFA_dvd L hL K).1
  have hle : acceptingStateComplexity (L₁ ⊓ L₂) ≤ K.card := by
    rw [hinter]
    calc
      acceptingStateComplexity (cyclicPFA L hL K).accepts ≤ acceptCount (cyclicPFA L hL K) :=
        acceptingStateComplexity_le _
      _ = K.card := cyclicPFA_acceptCount L hL K
  rcases cyclic_inter_lcm_card_cases hk₁ hk₂ I₁ I₂ with hEq | hLe
  · change K.card = I₁.card * I₂.card at hEq
    rw [hcard₁, hcard₂] at hEq
    rw [hEq] at hdvd
    exact not_dvd_mul_in_upper_interval hα.1 hα.2 hdvd
  · change K.card ≤ I₁.card * I₂.card - min I₂.card I₁.card at hLe
    rw [hcard₁, hcard₂, Nat.mul_comm m n] at hLe
    omega

/-- **Theorem 20** (`thm:unary-intersection-upper-interval`, `main.tex:707-722`):
For `min(n, m) ≥ 2` (so the interval is nonempty),
`[nm - min(n, m) + 1, nm - 1] ⊈ g^{asc,u}_{∩,PFA}(m, n)`. -/
theorem thm_unary_intersection_upper_interval {m n : ℕ} (h : 2 ≤ min n m) :
    ¬ Set.Icc (n * m - min n m + 1) (n * m - 1) ⊆ gInterPFAUnary m n := by
  intro hsub
  have hmem : n * m - 1 ∈ Set.Icc (n * m - min n m + 1) (n * m - 1) := by
    have hm : 2 ≤ m := le_trans h (min_le_right n m)
    have hn : 2 ≤ n := le_trans h (min_le_left n m)
    have hnm : min n m ≤ n * m := by
      have : 1 * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
      have : min n m ≤ m := min_le_right n m
      omega
    exact ⟨by omega, le_rfl⟩
  exact Set.disjoint_left.mp (thm_unary_intersection_upper_interval_disjoint m n) hmem (hsub hmem)

/-- Standard tail-cycle decomposition of a finite minimal unary DFA `M`:
there exist tail length `t` and positive cycle length `c` such that `k ↦ M.eval (a^k)` is
injective on `[0, t + c)`, periodic with period `c` from `t` onward, and surjective onto `σ`. -/
private theorem exists_tail_cycle_of_minimal_unary_dfa {σ : Type*} [Finite σ]
    {M : DFA Unit σ} (hmin : IsMinimalDFA M) :
    ∃ (t c : ℕ), 0 < c ∧
      (∀ i j, i < t + c → j < t + c →
        M.eval (List.replicate i ()) = M.eval (List.replicate j ()) → i = j) ∧
      (∀ k, t ≤ k → M.eval (List.replicate k ()) =
        M.eval (List.replicate (t + (k - t) % c) ())) ∧
      (∀ q : σ, ∃ k < t + c, M.eval (List.replicate k ()) = q) := by
  classical
  let f : ℕ → σ := fun k ↦ M.eval (List.replicate k ())
  have hstep : ∀ k, f (k + 1) = M.step (f k) () := fun k ↦ by
    change M.eval (List.replicate (k + 1) ()) = M.step (M.eval (List.replicate k ())) ()
    rw [List.replicate_succ', DFA.eval_append_singleton]
  have hcol : ∃ b : ℕ, ∃ i < b, f i = f b := by
    obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j, i, hlt, hfeq⟩
    · exact ⟨i, j, hgt, hfeq.symm⟩
  let b := Nat.find hcol
  obtain ⟨t, ht_lt, hft⟩ := Nat.find_spec hcol
  let c := b - t
  have hc : 0 < c := by omega
  have htc : t + c = b := by omega
  have hinj : ∀ i j, i < t + c → j < t + c → f i = f j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hcol (by omega : j < b) ⟨i, hlt, heq⟩
    · exact Nat.find_min hcol (by omega : i < b) ⟨j, hgt, heq.symm⟩
  have hper_step : ∀ r : ℕ, f (t + r + c) = f (t + r) := by
    intro r
    induction r with
    | zero => rw [add_zero, htc]; exact hft.symm
    | succ r ih =>
      rw [show t + (r + 1) + c = (t + r + c) + 1 by omega,
        show t + (r + 1) = (t + r) + 1 by omega, hstep, hstep, ih]
  have hper_mul : ∀ q r : ℕ, f (t + r + q * c) = f (t + r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show t + r + (q + 1) * c = t + (r + q * c) + c by ring, hper_step,
        show t + (r + q * c) = t + r + q * c by omega, ih]
  have hmod : ∀ k, t ≤ k → f k = f (t + (k - t) % c) := by
    intro k hk
    have hdiv := Nat.div_add_mod (k - t) c
    have hk_eq : k = t + (k - t) % c + (k - t) / c * c := by
      rw [Nat.mul_comm] at hdiv; omega
    conv_lhs => rw [hk_eq]
    exact hper_mul ((k - t) / c) ((k - t) % c)
  have hsurj : ∀ q : σ, ∃ k < t + c, f k = q := by
    intro q
    obtain ⟨w, hw⟩ := (isMinimalDFA_iff_surjective_injective M).mp hmin |>.1 q
    have hfw : f w.length = q := by
      dsimp only [f]; rw [← list_unit_eq_replicate w]; exact hw
    by_cases hlt : w.length < t + c
    · exact ⟨w.length, hlt, hfw⟩
    · refine ⟨t + (w.length - t) % c, ?_, ?_⟩
      · have := Nat.mod_lt (w.length - t) hc; omega
      · rw [← hmod w.length (by omega), hfw]
  exact ⟨t, c, hc, hinj, hmod, hsurj⟩

/-- **Corollary 21 (disjointness form)** (`cor:unary-intersection-dfa`, `main.tex:732-734`):
For all `m, n : ℕ`, no integer in `[nm - min(n, m) + 2, nm - 1]` belongs to `g^{asc,u}_∩(m, n)`. -/
theorem cor_unary_intersection_dfa_disjoint (m n : ℕ) :
    Disjoint (Set.Icc (n * m - min n m + 2) (n * m - 1)) (gInterUnary m n) := by
  classical
  rw [Set.disjoint_left]
  intro α hα hmem
  rw [Set.mem_Icc] at hα
  rw [mem_binaryOpRangeUnary] at hmem
  rcases hmem with ⟨L₁, L₂, hreg₁, hreg₂, hm, hn, hα_eq⟩
  have hmin3 : 3 ≤ min n m := by omega
  -- Decompose the minimal unary DFAs `A = L₁.toDFA` and `B = L₂.toDFA` into tail + cycle.
  let A := L₁.toDFA
  let B := L₂.toDFA
  have : Finite (Set.range L₁.leftQuotient) := hreg₁.finite_range_leftQuotient
  have : Finite (Set.range L₂.leftQuotient) := hreg₂.finite_range_leftQuotient
  have := Fintype.ofFinite (Set.range L₁.leftQuotient)
  have := Fintype.ofFinite (Set.range L₂.leftQuotient)
  have hminA : IsMinimalDFA A := isMinimalDFA_toDFA hreg₁
  have hminB : IsMinimalDFA B := isMinimalDFA_toDFA hreg₂
  have hcardA : acceptCount A = m := by
    rw [← acceptingStateComplexity_eq_acceptCount_toDFA hreg₁, hm]
  have hcardB : acceptCount B = n := by
    rw [← acceptingStateComplexity_eq_acceptCount_toDFA hreg₂, hn]
  obtain ⟨tA, cA, hcA, hinjA, hmodA, hsurjA⟩ := exists_tail_cycle_of_minimal_unary_dfa hminA
  obtain ⟨tB, cB, hcB, hinjB, hmodB, hsurjB⟩ := exists_tail_cycle_of_minimal_unary_dfa hminB
  let fA : ℕ → Set.range L₁.leftQuotient := fun k ↦ A.eval (List.replicate k ())
  let fB : ℕ → Set.range L₂.leftQuotient := fun k ↦ B.eval (List.replicate k ())
  -- Reachable accepting pairs in `A.inter B` bound `acceptingStateComplexity (L₁ ⊓ L₂)`.
  let Reach : Set (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
    Set.range (A.inter B).eval
  let M_reach : DFA Unit Reach :=
    { step := fun p a ↦ ⟨(A.inter B).step p.1 a, by
        obtain ⟨w, hw⟩ := p.2
        exact ⟨w ++ [a], by rw [DFA.eval_append_singleton, hw]⟩⟩
      start := ⟨(A.inter B).start, ⟨[], rfl⟩⟩
      accept := { p : Reach | p.1 ∈ (A.inter B).accept } }
  have hM_eval : ∀ w : List Unit, (M_reach.eval w).1 = (A.inter B).eval w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
      exact congrArg (fun p ↦ (A.inter B).step p a) ih
  have hM_acc : M_reach.accepts = L₁ ⊓ L₂ := by
    ext w
    rw [DFA.mem_accepts, show (M_reach.eval w ∈ M_reach.accept) ↔
      (A.inter B).eval w ∈ (A.inter B).accept by rw [← hM_eval w]; rfl]
    change w ∈ (A.inter B).accepts ↔ w ∈ L₁ ⊓ L₂
    rw [DFA.accepts_inter, Language.accepts_toDFA, Language.accepts_toDFA]
  let R_acc : Finset (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
    Finset.univ.filter fun p ↦ p.1 ∈ A.accept ∧ p.2 ∈ B.accept ∧ ∃ k : ℕ, (fA k, fB k) = p
  have hα_le_Racc : α ≤ R_acc.card := by
    rw [← hα_eq, ← hM_acc]
    have hle := acceptingStateComplexity_le M_reach
    have heq : acceptCount M_reach = R_acc.card := by
      rw [acceptCount_eq, Nat.card_eq_fintype_card]
      let eqv : { p : Reach // p ∈ M_reach.accept } ≃ { p // p ∈ R_acc } :=
        { toFun := fun p ↦ ⟨p.1.1, by
            simp only [R_acc, Finset.mem_filter, Finset.mem_univ, true_and]
            obtain ⟨w, hw⟩ := p.1.2
            have hp : p.1.1 ∈ (A.inter B).accept := p.2
            exact ⟨hp.1, hp.2, w.length, by
              rw [← hw, dfa_inter_eval]; dsimp only [fA, fB]; rw [← list_unit_eq_replicate w]⟩⟩
          invFun := fun p ↦
            have hp := (Finset.mem_filter.mp p.2).2
            ⟨⟨p.1, by
              obtain ⟨k, hk⟩ := hp.2.2
              exact ⟨List.replicate k (), by rw [dfa_inter_eval]; exact hk⟩⟩, ⟨hp.1, hp.2.1⟩⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      simpa [Fintype.card_coe] using Fintype.card_congr eqv
    omega
  -- Check whether `A` or `B` has an accepting state in its tail.
  by_cases htailA : ∃ i < tA, fA i ∈ A.accept
  · -- Tail accepting state of `A` appears in at most 1 reachable pair in `R_acc`!
    obtain ⟨i₀, hi₀_lt, hi₀_acc⟩ := htailA
    have huniq_i₀ : ∀ k : ℕ, fA k = fA i₀ → k = i₀ := by
      intro k hk
      by_cases hlt : k < tA + cA
      · exact hinjA k i₀ hlt (by omega) hk
      · have h1 := hmodA k (by omega)
        have hlt' : tA + (k - tA) % cA < tA + cA := by
          have := Nat.mod_lt (k - tA) hcA; omega
        have heq := hinjA (tA + (k - tA) % cA) i₀ hlt' (by omega) (h1.symm.trans hk)
        omega
    let FA : Finset (Set.range L₁.leftQuotient) := Finset.univ.filter (· ∈ A.accept)
    let FB : Finset (Set.range L₂.leftQuotient) := Finset.univ.filter (· ∈ B.accept)
    have hFA_card : FA.card = m := by
      rw [← hcardA, acceptCount_eq, Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    have hFB_card : FB.card = n := by
      rw [← hcardB, acceptCount_eq, Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    let S1 : Finset (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
      R_acc.filter fun p ↦ p.1 = fA i₀
    let S2 : Finset (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
      R_acc.filter fun p ↦ p.1 ≠ fA i₀
    have hS1_le : S1.card ≤ 1 := by
      have hsub : S1 ⊆ {(fA i₀, fB i₀)} := by
        intro p hp
        rw [Finset.mem_singleton]
        rw [Finset.mem_filter] at hp
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp.1).2.2.2
        have hk1 : fA k = fA i₀ := by rw [← hp.2]; exact congrArg Prod.fst hk
        have hkeq : k = i₀ := huniq_i₀ k hk1
        rw [← hk, hkeq]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hS2_le : S2.card ≤ (m - 1) * n := by
      have hsub : S2 ⊆ (FA.erase (fA i₀)) ×ˢ FB := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpR := (Finset.mem_filter.mp hp.1).2
        rw [Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨hp.2, by simp [FA, hpR.1]⟩, by simp [FB, hpR.2.1]⟩
      have hmem_FA : fA i₀ ∈ FA := by simp [FA, hi₀_acc]
      calc
        S2.card ≤ ((FA.erase (fA i₀)) ×ˢ FB).card := Finset.card_le_card hsub
        _ = (FA.erase (fA i₀)).card * FB.card := Finset.card_product _ _
        _ = (m - 1) * n := by rw [Finset.card_erase_of_mem hmem_FA, hFA_card, hFB_card]
    have hRacc_eq : R_acc.card = S1.card + S2.card := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : S1 ∪ S2 = R_acc := by
        ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hbound : R_acc.card ≤ n * m - min n m + 1 := by
      have h1 : (m - 1) * n = n * m - n := by
        rw [Nat.mul_sub_right_distrib, one_mul, Nat.mul_comm]
      have h2 : min n m ≤ n := min_le_left n m
      have h3 : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
      omega
    omega
  · by_cases htailB : ∃ j < tB, fB j ∈ B.accept
    · -- Symmetric: tail accepting state of `B` appears in at most 1 reachable pair!
      obtain ⟨j₀, hj₀_lt, hj₀_acc⟩ := htailB
      have huniq_j₀ : ∀ k : ℕ, fB k = fB j₀ → k = j₀ := by
        intro k hk
        by_cases hlt : k < tB + cB
        · exact hinjB k j₀ hlt (by omega) hk
        · have h1 := hmodB k (by omega)
          have hlt' : tB + (k - tB) % cB < tB + cB := by
            have := Nat.mod_lt (k - tB) hcB; omega
          have heq := hinjB (tB + (k - tB) % cB) j₀ hlt' (by omega) (h1.symm.trans hk)
          omega
      let FA : Finset (Set.range L₁.leftQuotient) := Finset.univ.filter (· ∈ A.accept)
      let FB : Finset (Set.range L₂.leftQuotient) := Finset.univ.filter (· ∈ B.accept)
      have hFA_card : FA.card = m := by
        rw [← hcardA, acceptCount_eq, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype _).symm
      have hFB_card : FB.card = n := by
        rw [← hcardB, acceptCount_eq, Nat.card_eq_fintype_card]
        exact (Fintype.card_subtype _).symm
      let S1 : Finset (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
        R_acc.filter fun p ↦ p.2 = fB j₀
      let S2 : Finset (Set.range L₁.leftQuotient × Set.range L₂.leftQuotient) :=
        R_acc.filter fun p ↦ p.2 ≠ fB j₀
      have hS1_le : S1.card ≤ 1 := by
        have hsub : S1 ⊆ {(fA j₀, fB j₀)} := by
          intro p hp
          rw [Finset.mem_singleton]
          rw [Finset.mem_filter] at hp
          obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp.1).2.2.2
          have hk2 : fB k = fB j₀ := by rw [← hp.2]; exact congrArg Prod.snd hk
          have hkeq : k = j₀ := huniq_j₀ k hk2
          rw [← hk, hkeq]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hS2_le : S2.card ≤ m * (n - 1) := by
        have hsub : S2 ⊆ FA ×ˢ (FB.erase (fB j₀)) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          have hpR := (Finset.mem_filter.mp hp.1).2
          rw [Finset.mem_product, Finset.mem_erase]
          exact ⟨by simp [FA, hpR.1], ⟨hp.2, by simp [FB, hpR.2.1]⟩⟩
        have hmem_FB : fB j₀ ∈ FB := by simp [FB, hj₀_acc]
        calc
          S2.card ≤ (FA ×ˢ (FB.erase (fB j₀))).card := Finset.card_le_card hsub
          _ = FA.card * (FB.erase (fB j₀)).card := Finset.card_product _ _
          _ = m * (n - 1) := by rw [Finset.card_erase_of_mem hmem_FB, hFA_card, hFB_card]
      have hRacc_eq : R_acc.card = S1.card + S2.card := by
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : S1 ∪ S2 = R_acc := by
          ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hbound : R_acc.card ≤ n * m - min n m + 1 := by
        have h1 : m * (n - 1) = n * m - m := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm]
        have h2 : min n m ≤ m := min_le_right n m
        have h3 : m ≤ n * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      omega
    · -- Neither `A` nor `B` has accepting states in its tail: `L₁ ⊓ L₂` agrees with a periodic
      -- `cyclicPFA (lcm cA cB) _ K` shifted by `T = max tA tB`, so `asc(L₁ ⊓ L₂) = asc(L_per)`!
      push Not at htailA htailB
      let T := max tA tB
      have htA_le : tA ≤ T := le_max_left tA tB
      have htB_le : tB ≤ T := le_max_right tA tB
      let I_A : Finset (Fin cA) := Finset.univ.filter fun i : Fin cA ↦ fA (T + i.val) ∈ A.accept
      let I_B : Finset (Fin cB) := Finset.univ.filter fun j : Fin cB ↦ fB (T + j.val) ∈ B.accept
      have hIA_card : I_A.card = m := by
        -- `i ↦ fA (T + i)` bijects `I_A` onto `{ q // q ∈ A.accept }`!
        let FA : Finset (Set.range L₁.leftQuotient) := Finset.univ.filter (· ∈ A.accept)
        have hFA_card : FA.card = m := by
          rw [← hcardA, acceptCount_eq, Nat.card_eq_fintype_card]
          exact (Fintype.card_subtype _).symm
        rw [← hFA_card]
        refine Finset.card_bij (fun i _ ↦ fA (T + i.val)) ?_ ?_ ?_
        · intro i hi; simp only [I_A, FA, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ heq
          have h1 := hmodA (T + i₁.val) (by omega)
          have h2 := hmodA (T + i₂.val) (by omega)
          have hlt₁ : tA + (T + i₁.val - tA) % cA < tA + cA := by
            have := Nat.mod_lt (T + i₁.val - tA) hcA; omega
          have hlt₂ : tA + (T + i₂.val - tA) % cA < tA + cA := by
            have := Nat.mod_lt (T + i₂.val - tA) hcA; omega
          have hmod_eq : (T + i₁.val - tA) % cA = (T + i₂.val - tA) % cA := by
            have := hinjA _ _ hlt₁ hlt₂ (h1.symm.trans (heq.trans h2)); omega
          have hmod_eq' : ((T - tA) + i₁.val) % cA = ((T - tA) + i₂.val) % cA := by
            simpa [show T + i₁.val - tA = (T - tA) + i₁.val by omega,
              show T + i₂.val - tA = (T - tA) + i₂.val by omega] using hmod_eq
          have hmeq : i₁.val ≡ i₂.val [MOD cA] := Nat.ModEq.add_left_cancel' (T - tA) hmod_eq'
          rw [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmeq
          exact Fin.ext hmeq
        · intro q hq
          have hqacc : q ∈ A.accept := (Finset.mem_filter.mp hq).2
          obtain ⟨k, hk_lt, hfk⟩ := hsurjA q
          have hk_ge : tA ≤ k := by
            by_contra hlt
            rw [← hfk] at hqacc
            exact htailA k (by omega) hqacc
          let off : ℕ := (k - tA + cA - (T - tA) % cA) % cA
          have hfeq : fA (T + off) = q := by
            change A.eval (List.replicate (T + off) ()) = q
            rw [hmodA (T + off) (by omega), ← hfk]
            have hrem : (T + off - tA) % cA = k - tA := by
              have h1 : T + off - tA = (T - tA) + off := by omega
              rw [h1]
              dsimp only [off]
              have hle : (T - tA) % cA ≤ cA := le_of_lt (Nat.mod_lt _ hcA)
              have hsum : (T - tA) % cA + (k - tA + cA - (T - tA) % cA) = (k - tA) + 1 * cA := by
                omega
              rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hrem, show tA + (k - tA) = k by omega]
          refine ⟨⟨off, Nat.mod_lt _ hcA⟩, ?_, hfeq⟩
          simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and, hfeq]
          exact hqacc
      have hIB_card : I_B.card = n := by
        let FB : Finset (Set.range L₂.leftQuotient) := Finset.univ.filter (· ∈ B.accept)
        have hFB_card : FB.card = n := by
          rw [← hcardB, acceptCount_eq, Nat.card_eq_fintype_card]
          exact (Fintype.card_subtype _).symm
        rw [← hFB_card]
        refine Finset.card_bij (fun j _ ↦ fB (T + j.val)) ?_ ?_ ?_
        · intro j hj; simp only [I_B, FB, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ heq
          have h1 := hmodB (T + j₁.val) (by omega)
          have h2 := hmodB (T + j₂.val) (by omega)
          have hlt₁ : tB + (T + j₁.val - tB) % cB < tB + cB := by
            have := Nat.mod_lt (T + j₁.val - tB) hcB; omega
          have hlt₂ : tB + (T + j₂.val - tB) % cB < tB + cB := by
            have := Nat.mod_lt (T + j₂.val - tB) hcB; omega
          have hmod_eq : (T + j₁.val - tB) % cB = (T + j₂.val - tB) % cB := by
            have := hinjB _ _ hlt₁ hlt₂ (h1.symm.trans (heq.trans h2)); omega
          have hmod_eq' : ((T - tB) + j₁.val) % cB = ((T - tB) + j₂.val) % cB := by
            simpa [show T + j₁.val - tB = (T - tB) + j₁.val by omega,
              show T + j₂.val - tB = (T - tB) + j₂.val by omega] using hmod_eq
          have hmeq : j₁.val ≡ j₂.val [MOD cB] := Nat.ModEq.add_left_cancel' (T - tB) hmod_eq'
          rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmeq
          exact Fin.ext hmeq
        · intro q hq
          have hqacc : q ∈ B.accept := (Finset.mem_filter.mp hq).2
          obtain ⟨k, hk_lt, hfk⟩ := hsurjB q
          have hk_ge : tB ≤ k := by
            by_contra hlt
            rw [← hfk] at hqacc
            exact htailB k (by omega) hqacc
          let off : ℕ := (k - tB + cB - (T - tB) % cB) % cB
          have hfeq : fB (T + off) = q := by
            change B.eval (List.replicate (T + off) ()) = q
            rw [hmodB (T + off) (by omega), ← hfk]
            have hrem : (T + off - tB) % cB = k - tB := by
              have h1 : T + off - tB = (T - tB) + off := by omega
              rw [h1]
              dsimp only [off]
              have hle : (T - tB) % cB ≤ cB := le_of_lt (Nat.mod_lt _ hcB)
              have hsum : (T - tB) % cB + (k - tB + cB - (T - tB) % cB) = (k - tB) + 1 * cB := by
                omega
              rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hrem, show tB + (k - tB) = k by omega]
          refine ⟨⟨off, Nat.mod_lt _ hcB⟩, ?_, hfeq⟩
          simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and, hfeq]
          exact hqacc
      -- Construct `L_per = (cyclicPFA L_cyc _ K).accepts` and prove `asc(L₁ ⊓ L₂) = asc(L_per)`.
      let L_cyc := Nat.lcm cA cB
      have hL_cyc : 0 < L_cyc :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hcA) (Nat.ne_of_gt hcB))
      let K : Finset (Fin L_cyc) := Finset.univ.filter fun z : Fin L_cyc ↦
        (⟨z.val % cA, Nat.mod_lt _ hcA⟩ : Fin cA) ∈ I_A ∧
        (⟨z.val % cB, Nat.mod_lt _ hcB⟩ : Fin cB) ∈ I_B
      let L_per := (cyclicPFA L_cyc hL_cyc K).accepts
      have hfA_shift : ∀ k, T ≤ k → fA (T + (k - T) % cA) = fA k := fun k hk ↦ by
        change A.eval (List.replicate (T + (k - T) % cA) ()) = A.eval (List.replicate k ())
        rw [hmodA (T + (k - T) % cA) (by omega), hmodA k (by omega)]
        congr 2
        have hsub : T + (k - T) % cA - tA = (T - tA) + (k - T) % cA := by omega
        have hsub2 : k - tA = (T - tA) + (k - T) := by omega
        rw [hsub, hsub2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hfB_shift : ∀ k, T ≤ k → fB (T + (k - T) % cB) = fB k := fun k hk ↦ by
        change B.eval (List.replicate (T + (k - T) % cB) ()) = B.eval (List.replicate k ())
        rw [hmodB (T + (k - T) % cB) (by omega), hmodB k (by omega)]
        congr 2
        have hsub : T + (k - T) % cB - tB = (T - tB) + (k - T) % cB := by omega
        have hsub2 : k - tB = (T - tB) + (k - T) := by omega
        rw [hsub, hsub2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmem_inter : ∀ w : List Unit,
          w ∈ L₁ ⊓ L₂ ↔ T ≤ w.length ∧ List.replicate (w.length - T) () ∈ L_per := by
        intro w
        have h1 : w ∈ L₁ ↔ fA w.length ∈ A.accept := by
          conv_lhs => rw [← Language.accepts_toDFA (L := L₁)]
          rw [DFA.mem_accepts]
          dsimp only [fA, A]; rw [← list_unit_eq_replicate w]
        have h2 : w ∈ L₂ ↔ fB w.length ∈ B.accept := by
          conv_lhs => rw [← Language.accepts_toDFA (L := L₂)]
          rw [DFA.mem_accepts]
          dsimp only [fB, B]; rw [← list_unit_eq_replicate w]
        change (w ∈ L₁ ∧ w ∈ L₂) ↔ _
        rw [h1, h2]
        have hmA : (w.length - T) % L_cyc % cA = (w.length - T) % cA :=
          Nat.mod_mod_of_dvd (w.length - T) (Nat.dvd_lcm_left cA cB)
        have hmB : (w.length - T) % L_cyc % cB = (w.length - T) % cB :=
          Nat.mod_mod_of_dvd (w.length - T) (Nat.dvd_lcm_right cA cB)
        constructor
        · rintro ⟨hwA, hwB⟩
          have hT : T ≤ w.length := by
            have hA' : tA ≤ w.length := by
              by_contra hlt; exact htailA w.length (by omega) hwA
            have hB' : tB ≤ w.length := by
              by_contra hlt; exact htailB w.length (by omega) hwB
            omega
          refine ⟨hT, ?_⟩
          rw [mem_cyclicPFA_accepts, List.length_replicate]
          simp only [K, I_A, I_B, Finset.mem_filter, Finset.mem_univ, true_and, hmA, hmB]
          exact ⟨by rwa [hfA_shift w.length hT], by rwa [hfB_shift w.length hT]⟩
        · rintro ⟨hT, hw_per⟩
          rw [mem_cyclicPFA_accepts, List.length_replicate] at hw_per
          simp only [K, I_A, I_B, Finset.mem_filter, Finset.mem_univ, true_and, hmA, hmB] at hw_per
          exact ⟨(hfA_shift w.length hT) ▸ hw_per.1, (hfB_shift w.length hT) ▸ hw_per.2⟩
      -- Every accepting left quotient of `L₁ ⊓ L₂` equals an accepting left quotient of `L_per`!
      have hquot_eq : ∀ w : List Unit, T ≤ w.length →
          (L₁ ⊓ L₂).leftQuotient w = L_per.leftQuotient (List.replicate (w.length - T) ()) := by
        intro w hT
        ext v
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient, hmem_inter (w ++ v),
          List.length_append]
        have hlen : T ≤ w.length + v.length := by omega
        simp only [hlen, true_and]
        have hrep : List.replicate (w.length + v.length - T) () =
            List.replicate (w.length - T) () ++ v := by
          conv_rhs => rw [list_unit_eq_replicate v]
          rw [← List.replicate_add]
          exact congrArg (fun k ↦ List.replicate k ()) (by omega)
        rw [hrep]
      have hasc_eq : acceptingStateComplexity (L₁ ⊓ L₂) = acceptingStateComplexity L_per := by
        have hreg_inter : (L₁ ⊓ L₂).IsRegular := hreg₁.inf hreg₂
        have hreg_per : L_per.IsRegular := (cyclicPFA_accepts_isPRegular L_cyc hL_cyc K).isRegular
        rw [acceptingStateComplexity_eq_acceptCount_toDFA hreg_inter,
          acceptingStateComplexity_eq_acceptCount_toDFA hreg_per,
          acceptCount_eq, acceptCount_eq]
        -- Bijection between accepting Myhill-Nerode states via equality of languages.
        let e : { s : Set.range (L₁ ⊓ L₂).leftQuotient // s ∈ (L₁ ⊓ L₂).toDFA.accept } ≃
            { s : Set.range L_per.leftQuotient // s ∈ L_per.toDFA.accept } :=
          { toFun := fun s ↦
              have hs_acc : [] ∈ s.1.val := (Language.mem_accept_toDFA s.1).mp s.2
              ⟨⟨s.1.val, by
                obtain ⟨w, hw⟩ := s.1.2
                have hw_in : w ∈ L₁ ⊓ L₂ := by
                  have : [] ∈ (L₁ ⊓ L₂).leftQuotient w := hw.symm ▸ hs_acc
                  simpa [Language.mem_leftQuotient] using this
                have hT : T ≤ w.length := ((hmem_inter w).mp hw_in).1
                exact ⟨List.replicate (w.length - T) (), (hquot_eq w hT).symm.trans hw⟩⟩,
               (Language.mem_accept_toDFA _).mpr hs_acc⟩
            invFun := fun s ↦
              have hs_acc : [] ∈ s.1.val := (Language.mem_accept_toDFA s.1).mp s.2
              ⟨⟨s.1.val, by
                obtain ⟨u, hu⟩ := s.1.2
                refine ⟨List.replicate (T + u.length) (), ?_⟩
                rw [hquot_eq (List.replicate (T + u.length) ()) (by simp),
                  List.length_replicate, Nat.add_sub_cancel_left, ← list_unit_eq_replicate u, hu]⟩,
               (Language.mem_accept_toDFA _).mpr hs_acc⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
        exact Nat.card_congr e
      have hdvd : α ∣ K.card := by
        rw [← hα_eq, hasc_eq]
        exact (acceptingStateComplexity_cyclicPFA_dvd L_cyc hL_cyc K).1
      have hle : α ≤ K.card := by
        rw [← hα_eq, hasc_eq]
        calc
          acceptingStateComplexity L_per ≤ acceptCount (cyclicPFA L_cyc hL_cyc K) :=
            acceptingStateComplexity_le _
          _ = K.card := cyclicPFA_acceptCount L_cyc hL_cyc K
      rcases cyclic_inter_lcm_card_cases hcA hcB I_A I_B with hEq | hLe
      · change K.card = I_A.card * I_B.card at hEq
        rw [hIA_card, hIB_card] at hEq
        rw [hEq] at hdvd
        exact not_dvd_mul_in_upper_interval (by omega) hα.2 hdvd
      · change K.card ≤ I_A.card * I_B.card - min I_B.card I_A.card at hLe
        rw [hIA_card, hIB_card, Nat.mul_comm m n] at hLe
        omega

/-- **Corollary 21** (`cor:unary-intersection-dfa`, `main.tex:732-734`):
For `min(n, m) ≥ 3` (so the interval is nonempty),
`[nm - min(n, m) + 2, nm - 1] ⊈ g^{asc,u}_∩(m, n)`. -/
theorem cor_unary_intersection_dfa {m n : ℕ} (h : 3 ≤ min n m) :
    ¬ Set.Icc (n * m - min n m + 2) (n * m - 1) ⊆ gInterUnary m n := by
  intro hsub
  have hmem : n * m - 1 ∈ Set.Icc (n * m - min n m + 2) (n * m - 1) := by
    have hm : 3 ≤ m := le_trans h (min_le_right n m)
    have hn : 3 ≤ n := le_trans h (min_le_left n m)
    have hnm : min n m ≤ n * m := by
      have : 1 * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
      have : min n m ≤ m := min_le_right n m
      omega
    exact ⟨by omega, le_rfl⟩
  exact Set.disjoint_left.mp (cor_unary_intersection_dfa_disjoint m n) hmem (hsub hmem)

/-- **Lemma 22** (`lem:unary-intersection-nm`, `main.tex:739-755`):
For all `m, n : ℕ`, `nm ∈ g^{asc,u}_{∩,PFA}(m, n)`. -/
theorem lem_unary_intersection_nm (m n : ℕ) : n * m ∈ gInterPFAUnary m n := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [mul_zero, mem_binaryOpRangePFAUnary]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · refine ⟨0, 0, isPRegular_zero, isPRegular_zero, acceptingStateComplexity_zero,
        acceptingStateComplexity_zero, ?_⟩
      have : (0 : Language Unit) ⊓ 0 = 0 := bot_inf_eq 0
      rw [this, acceptingStateComplexity_zero]
    · have hL : 0 < n + 1 := by omega
      let I : Finset (Fin (n + 1)) := Finset.univ.filter fun q : Fin (n + 1) ↦ q.val < n
      have hmin : IsMinimalDFA (cyclicPFA (n + 1) hL I) :=
        cyclicPFA_isMinimal_of_block hL I n hnpos (by omega) (by intro q; simp [I])
      have hcard : I.card = n := by
        let eqv : Fin n ≃ { q : Fin (n + 1) // q ∈ I } :=
          { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I]⟩
            invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        have h := (Fintype.card_congr eqv).symm
        rw [Fintype.card_coe, Fintype.card_fin] at h; exact h
      refine ⟨0, (cyclicPFA (n + 1) hL I).accepts, isPRegular_zero,
        cyclicPFA_accepts_isPRegular (n + 1) hL I, acceptingStateComplexity_zero,
        by rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount, hcard], ?_⟩
      have : (0 : Language Unit) ⊓ (cyclicPFA (n + 1) hL I).accepts = 0 := bot_inf_eq _
      rw [this, acceptingStateComplexity_zero]
  · by_cases hn0 : n = 0
    · subst hn0
      rw [zero_mul, gInterPFAUnary_comm, mem_binaryOpRangePFAUnary]
      have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hL : 0 < m + 1 := by omega
      let I : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ q.val < m
      have hmin : IsMinimalDFA (cyclicPFA (m + 1) hL I) :=
        cyclicPFA_isMinimal_of_block hL I m hmpos (by omega) (by intro q; simp [I])
      have hcard : I.card = m := by
        let eqv : Fin m ≃ { q : Fin (m + 1) // q ∈ I } :=
          { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I]⟩
            invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        have h := (Fintype.card_congr eqv).symm
        rw [Fintype.card_coe, Fintype.card_fin] at h; exact h
      refine ⟨0, (cyclicPFA (m + 1) hL I).accepts, isPRegular_zero,
        cyclicPFA_accepts_isPRegular (m + 1) hL I, acceptingStateComplexity_zero,
        by rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount, hcard], ?_⟩
      have : (0 : Language Unit) ⊓ (cyclicPFA (m + 1) hL I).accepts = 0 := bot_inf_eq _
      rw [this, acceptingStateComplexity_zero]
    · -- `m ≥ 1, n ≥ 1`: `w = 1^m 0^n` (length `m + n`) and `w' = 1^n 0^{m + 1}` (`m + n + 1`).
      have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      let p := m + n
      let q := m + n + 1
      have hp : 0 < p := by omega
      have hq : 0 < q := by omega
      have hcop : Nat.Coprime p q := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
      let I : Finset (Fin p) := Finset.univ.filter fun x : Fin p ↦ x.val < m
      let J : Finset (Fin q) := Finset.univ.filter fun y : Fin q ↦ y.val < n
      have hminI : IsMinimalDFA (cyclicPFA p hp I) :=
        cyclicPFA_isMinimal_of_block hp I m hm (by omega) (by intro x; simp [I])
      have hminJ : IsMinimalDFA (cyclicPFA q hq J) :=
        cyclicPFA_isMinimal_of_block hq J n hn (by omega) (by intro y; simp [J])
      have hcardI : I.card = m := by
        let eqv : Fin m ≃ { x : Fin p // x ∈ I } :=
          { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I]⟩
            invFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        have h := (Fintype.card_congr eqv).symm
        rw [Fintype.card_coe, Fintype.card_fin] at h; exact h
      have hcardJ : J.card = n := by
        let eqv : Fin n ≃ { y : Fin q // y ∈ J } :=
          { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, by simp [J]⟩
            invFun := fun y ↦ ⟨y.1.val, (Finset.mem_filter.mp y.2).2⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        have h := (Fintype.card_congr eqv).symm
        rw [Fintype.card_coe, Fintype.card_fin] at h; exact h
      have hI_ne : I.Nonempty := ⟨⟨0, hp⟩, by simp [I]; omega⟩
      have hJ_ne : J.Nonempty := ⟨⟨0, hq⟩, by simp [J]; omega⟩
      obtain ⟨hminK, haccK, hcardK⟩ :=
        cyclicPFA_inter_coprime_isMinimal hp hq hcop I J hI_ne hJ_ne hminI hminJ
      rw [mem_binaryOpRangePFAUnary]
      refine ⟨(cyclicPFA p hp I).accepts, (cyclicPFA q hq J).accepts,
        cyclicPFA_accepts_isPRegular p hp I, cyclicPFA_accepts_isPRegular q hq J,
        by rw [asc_eq_acceptCount_of_isMinimal hminI rfl, cyclicPFA_acceptCount, hcardI],
        by rw [asc_eq_acceptCount_of_isMinimal hminJ rfl, cyclicPFA_acceptCount, hcardJ],
        ?_⟩
      rw [← haccK, asc_eq_acceptCount_of_isMinimal hminK rfl, cyclicPFA_acceptCount, hcardK,
        hcardI, hcardJ, Nat.mul_comm]

end Papers.arxiv_2208_14731
