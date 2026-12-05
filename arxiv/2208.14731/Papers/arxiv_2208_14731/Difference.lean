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

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_14731.Foundations
import Papers.arxiv_2208_14731.UnionRange

/-!
# Difference Operation on Permutation Automata

Formalization of Section 3.4 (`lem:diff-lower-range`, `lem:diff-upper-range-less`,
`lem:diff-upper-range-n-1`, `cor:set-minus`) from Christian Rauch and Markus Holzer, "On the
Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main results

* `lem_diff_lower_range`: **Lemma 13** (`main.tex:567-580`).
* `lem_diff_upper_range_less`: **Lemma 14** (`main.tex:585-597`).
* `lem_diff_upper_range_n_1`: **Lemma 15** (`main.tex:603-620`).
* `cor_set_minus`: **Corollary 16** (`main.tex:622-631`).
-/

public section

namespace Papers.arxiv_2208_14731

/-! ### Section 3.4: Difference (`main.tex:537-631`) -/

/-- **Lemma 13** (`lem:diff-lower-range`, `main.tex:567-580`):
For `m, n ≥ 1`, `[0, m] ⊆ g^{asc,u}_{\,PFA}(m, n)`. -/
theorem lem_diff_lower_range {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.Icc 0 m ⊆ gDiffPFAUnary m n := by
  intro α hα
  have hαm : α ≤ m := hα.2
  let B_len := n + 1
  have hB : 0 < B_len := by omega
  have hB_eq : B_len = n + 1 := rfl
  let A_len := (m + 1) * B_len
  have hA : 0 < A_len := Nat.mul_pos (by omega) hB
  have hA_eq : A_len = (m + 1) * B_len := rfl
  -- `w' = 1^n 0`: accepting states `[0, n)` in `Fin (n + 1)`
  let I_B : Finset (Fin B_len) := Finset.univ.filter fun q : Fin B_len ↦ q.val < n
  have hminB : IsMinimalDFA (cyclicPFA B_len hB I_B) :=
    cyclicPFA_isMinimal_of_block hB I_B n hn (by omega) (by intro q; simp [I_B])
  have hcardB : I_B.card = n := by
    let eqv : Fin n ≃ { q : Fin B_len // q ∈ I_B } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_B]⟩
        invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  -- `w = (0^n 1)^α (1 0^n)^{m - α} 0^{n + 1}`
  let I_A : Finset (Fin A_len) := Finset.univ.filter fun q : Fin A_len ↦
    (q.val / B_len < α ∧ q.val % B_len = n) ∨
    (α ≤ q.val / B_len ∧ q.val / B_len < m ∧ q.val % B_len = 0)
  have hIA_mem : ∀ q : Fin A_len, q ∈ I_A ↔
      (q.val / B_len < α ∧ q.val % B_len = n) ∨
      (α ≤ q.val / B_len ∧ q.val / B_len < m ∧ q.val % B_len = 0) := by
    intro q; simp [I_A]
  -- Cardinality of `I_A` is `m`
  have hcardA : I_A.card = m := by
    let eqv : Fin m ≃ { q : Fin A_len // q ∈ I_A } :=
      { toFun := fun i ↦
          if hi : i.val < α then
            ⟨⟨i.val * B_len + n, by nlinarith [i.isLt, hA_eq, hB_eq]⟩, by
              rw [hIA_mem]; dsimp only
              have hdiv : (i.val * B_len + n) / B_len = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : n < B_len),
                  add_zero]
              have hmod : (i.val * B_len + n) % B_len = n := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n < B_len)]
              left; exact ⟨by omega, hmod⟩⟩
          else
            ⟨⟨i.val * B_len, by nlinarith [i.isLt, hA_eq, hB_eq]⟩, by
              rw [hIA_mem]; dsimp only
              have hdiv : (i.val * B_len) / B_len = i.val := Nat.mul_div_cancel i.val hB
              have hmod : (i.val * B_len) % B_len = 0 := Nat.mul_mod_left i.val B_len
              right; exact ⟨by omega, by omega, hmod⟩⟩
        invFun := fun q ↦ ⟨q.1.val / B_len, by
          have hq := (hIA_mem q.1).mp q.2; omega⟩
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with hi
          · ext; change (i.val * B_len + n) / B_len = i.val
            rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
          · ext; change (i.val * B_len) / B_len = i.val
            exact Nat.mul_div_cancel i.val hB
        right_inv := fun q ↦ by
          have hq := (hIA_mem q.1).mp q.2
          dsimp only
          split_ifs with hi
          · apply Subtype.ext; apply Fin.ext
            have hrem : q.1.val % B_len = n := by omega
            change q.1.val / B_len * B_len + n = q.1.val
            rw [← hrem, Nat.mul_comm]; exact Nat.div_add_mod q.1.val B_len
          · apply Subtype.ext; apply Fin.ext
            have hrem : q.1.val % B_len = 0 := by omega
            change q.1.val / B_len * B_len = q.1.val
            have := Nat.div_add_mod q.1.val B_len
            rw [hrem, add_zero, Nat.mul_comm] at this; exact this }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  -- Minimality of `A`:
  have hminA : IsMinimalDFA (cyclicPFA A_len hA I_A) := by
    by_cases hα0 : α = 0
    · -- `α = 0`: unique run of `2 * n + 1` zeros starts at `(m - 1) * B_len + 1`
      have hmb_lt : (m - 1) * B_len + 1 < A_len := by
        have h1 : (m - 1) * B_len + 2 * B_len = A_len := by
          have : (m - 1) + 2 = m + 1 := by omega
          rw [← Nat.add_mul, this]
        omega
      refine cyclicPFA_isMinimal_of_unique_zero_run hA I_A (2 * n + 1)
        ⟨(m - 1) * B_len + 1, hmb_lt⟩ ?_ ?_
      · intro s hs
        rw [hIA_mem, cyclicShift_val]; dsimp only
        have hlt : (m - 1) * B_len + 1 + s < A_len := by
          have h1 : (m - 1) * B_len + 2 * B_len = A_len := by
            have : (m - 1) + 2 = m + 1 := by omega
            rw [← Nat.add_mul, this]
          omega
        rw [Nat.mod_eq_of_lt hlt]
        by_cases h1 : 1 + s < B_len
        · have hmod : ((m - 1) * B_len + 1 + s) % B_len = 1 + s := by
            rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
          rw [hα0, hmod]
          rintro (⟨hlt, _⟩ | ⟨_, _, h0⟩)
          · exact Nat.not_lt_zero _ hlt
          · omega
        · have hdiv : ((m - 1) * B_len + 1 + s) / B_len = m := by
            have : (m - 1) * B_len + 1 + s = m * B_len + (1 + s - B_len) := by
              have : (m - 1) * B_len + B_len = m * B_len := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
              omega
            rw [this, Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
          rw [hα0, hdiv]; omega
      · intro q hq
        -- Every block `b < m` has a `1` at `b * B_len`; if `q` isn't `(m - 1) * B_len + 1`,
        -- some `s < 2 * n + 1` hits `b * B_len` for some `b < m`!
        have hq_not : q ∉ I_A := by
          have h0 := hq 0 (by omega)
          have hshift : cyclicShift hA 0 q = q :=
            Fin.ext (by rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt])
          rwa [hshift] at h0
        have hq_div : q.val / B_len < m + 1 := (Nat.div_lt_iff_lt_mul hB).mpr q.isLt
        by_cases hqm : q.val / B_len = m
        · -- `q` is in block `m`: shift `A_len - q.val ≤ B_len < 2 * n + 1` hits `0 ∈ I_A`!
          exfalso
          let s := A_len - q.val
          have hs_lt : s < 2 * n + 1 := by
            have hA_split : A_len = m * B_len + B_len := by rw [hA_eq, Nat.add_mul, one_mul]
            have hdiv := Nat.div_add_mod q.val B_len
            rw [hqm, Nat.mul_comm] at hdiv
            omega
          apply hq s hs_lt
          rw [hIA_mem, cyclicShift_val]
          have : q.val + s = A_len := by omega
          rw [this, Nat.mod_self, Nat.zero_div, Nat.zero_mod]; right; omega
        · by_cases hq_lt : q.val / B_len < m - 1
          · -- Shift `B_len - q % B_len ≤ B_len < 2 * n + 1` hits `(q / B_len + 1) * B_len ∈ I_A`
            exfalso
            let s := B_len - q.val % B_len
            have hs_lt : s < 2 * n + 1 := by omega
            apply hq s hs_lt
            rw [hIA_mem, cyclicShift_val]
            have hsum : q.val + s = (q.val / B_len + 1) * B_len := by
              have h1 := Nat.div_add_mod q.val B_len
              rw [Nat.add_one_mul, Nat.mul_comm (q.val / B_len) B_len]
              have hrem := Nat.mod_lt q.val hB
              omega
            have hlt : (q.val / B_len + 1) * B_len < A_len :=
              Nat.mul_lt_mul_of_pos_right (by omega) hB
            rw [hsum, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hB, Nat.mul_mod_left]
            right; rw [hα0]; exact ⟨Nat.zero_le _, by omega, rfl⟩
          · -- `q / B_len = m - 1`!
            have hqeq : q.val / B_len = m - 1 := by omega
            have hrem_pos : 1 ≤ q.val % B_len := by
              by_contra h0
              apply hq_not
              rw [hIA_mem]; right; omega
            by_cases hrem1 : q.val % B_len = 1
            · ext
              change q.val = (m - 1) * B_len + 1
              have := Nat.div_add_mod q.val B_len
              rw [hqeq, hrem1, Nat.mul_comm] at this; exact this.symm
            · -- `q % B_len ≥ 2`: shift `A_len - q.val ≤ 2 * n < 2 * n + 1` hits `0 ∈ I_A`
              exfalso
              let s := A_len - q.val
              have hs_lt : s < 2 * n + 1 := by
                have h1 : (m - 1) * B_len + 2 * B_len = A_len := by
                  have : (m - 1) + 2 = m + 1 := by omega
                  rw [← Nat.add_mul, this]
                have := Nat.div_add_mod q.val B_len
                rw [hqeq, Nat.mul_comm] at this
                omega
              apply hq s hs_lt
              rw [hIA_mem, cyclicShift_val]
              have : q.val + s = A_len := by omega
              rw [this, Nat.mod_self, Nat.zero_div, Nat.zero_mod]; right; omega
    · by_cases hαm_eq : α = m
      · -- `α = m`: unique run of `2 * n + 1` zeros starts at `m * B_len`!
        have hmb_lt : m * B_len < A_len := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hB
        refine cyclicPFA_isMinimal_of_unique_zero_run hA I_A (2 * n + 1)
          ⟨m * B_len, hmb_lt⟩ ?_ ?_
        · intro s hs
          rw [hIA_mem, cyclicShift_val]
          by_cases h1 : s < B_len
          · have hlt : m * B_len + s < A_len := by nlinarith [hA_eq, hB_eq]
            rw [Nat.mod_eq_of_lt hlt]
            have hdiv : (m * B_len + s) / B_len = m := by
              rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, add_zero]
            omega
          · have hmod_A : (m * B_len + s) % A_len = s - B_len := by
              have hA_split : A_len = m * B_len + B_len := by rw [hA_eq, Nat.add_mul, one_mul]
              have : m * B_len + s = (s - B_len) + 1 * A_len := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith [hA_eq, hB_eq])]
            rw [hmod_A, Nat.mod_eq_of_lt (by omega : s - B_len < B_len)]
            omega
        · intro q hq
          have hq_not : q ∉ I_A := by
            have h0 := hq 0 (by omega)
            have hshift : cyclicShift hA 0 q = q :=
              Fin.ext (by rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt])
            rwa [hshift] at h0
          have hq_div : q.val / B_len < m + 1 := (Nat.div_lt_iff_lt_mul hB).mpr q.isLt
          by_cases hqm : q.val / B_len = m
          · by_cases hrem0 : q.val % B_len = 0
            · ext
              change q.val = m * B_len
              have := Nat.div_add_mod q.val B_len
              rw [hqm, hrem0, add_zero, Nat.mul_comm] at this; exact this.symm
            · -- `q % B_len ≥ 1`: shift `A_len - q.val + n ≤ 2 * n < 2 * n + 1` hits `n ∈ I_A`!
              exfalso
              let s := A_len - q.val + n
              have hs_lt : s < 2 * n + 1 := by
                have hA_split : A_len = m * B_len + B_len := by rw [hA_eq, Nat.add_mul, one_mul]
                have hdiv := Nat.div_add_mod q.val B_len
                rw [hqm, Nat.mul_comm] at hdiv
                omega
              apply hq s hs_lt
              rw [hIA_mem, cyclicShift_val]
              have hmod : (q.val + s) % A_len = n := by
                have : q.val + s = n + 1 * A_len := by omega
                rw [this, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt (by nlinarith [hA_eq, hB_eq])]
              rw [hmod, Nat.div_eq_of_lt (by omega : n < B_len),
                Nat.mod_eq_of_lt (by omega : n < B_len)]
              left; omega
          · -- `q / B_len < m`: shift `n - q % B_len ≤ n < 2 * n + 1` hits `(q / B_len) * B_len + n`
            exfalso
            have hrem_lt : q.val % B_len < n := by
              have := Nat.mod_lt q.val hB
              by_contra hge
              apply hq_not
              rw [hIA_mem]; left; omega
            let s := n - q.val % B_len
            apply hq s (by omega)
            rw [hIA_mem, cyclicShift_val]
            have hsum : q.val + s = (q.val / B_len) * B_len + n := by
              have := Nat.div_add_mod q.val B_len; rw [Nat.mul_comm] at this; omega
            have hlt : (q.val / B_len) * B_len + n < A_len := by nlinarith [hA_eq, hB_eq]
            rw [hsum, Nat.mod_eq_of_lt hlt]
            have hdiv : ((q.val / B_len) * B_len + n) / B_len = q.val / B_len := by
              rw [Nat.mul_comm (q.val / B_len) B_len, Nat.mul_add_div hB,
                Nat.div_eq_of_lt (by omega : n < B_len), add_zero]
            have hmod : ((q.val / B_len) * B_len + n) % B_len = n := by
              rw [Nat.mul_comm (q.val / B_len) B_len, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : n < B_len)]
            left; omega
      · -- `0 < α < m`: unique run of `2` consecutive `1`s starts at `(α - 1) * B_len + n`!
        have hα1 : 1 ≤ α := Nat.pos_of_ne_zero hα0
        have hαlt : α < m := by omega
        have hαb_lt : (α - 1) * B_len + n < A_len := by
          have h1 : (α - 1 + 1) * B_len ≤ (m + 1) * B_len := Nat.mul_le_mul_right B_len (by omega)
          rw [Nat.add_mul, one_mul] at h1
          omega
        refine cyclicPFA_isMinimal_of_unique_one_run hA I_A 2
          ⟨(α - 1) * B_len + n, hαb_lt⟩ ?_ ?_
        · intro s hs
          rw [hIA_mem, cyclicShift_val]
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · rw [add_zero, Nat.mod_eq_of_lt hαb_lt]
            have hdiv : ((α - 1) * B_len + n) / B_len = α - 1 := by
              rw [Nat.mul_comm (α - 1) B_len, Nat.mul_add_div hB,
                Nat.div_eq_of_lt (by omega : n < B_len), add_zero]
            have hmod : ((α - 1) * B_len + n) % B_len = n := by
              rw [Nat.mul_comm (α - 1) B_len, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : n < B_len)]
            left; omega
          · have hsum : (α - 1) * B_len + n + 1 = α * B_len := by
              have : (α - 1) * B_len + B_len = α * B_len := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hα1]
              omega
            have hlt : α * B_len < A_len := Nat.mul_lt_mul_of_pos_right (by omega) hB
            rw [hsum, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hB, Nat.mul_mod_left]
            right; omega
        · intro q hq
          have h0 := (hIA_mem _).mp (hq 0 (by omega))
          have h1 := (hIA_mem _).mp (hq 1 (by omega))
          rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt] at h0
          rw [cyclicShift_val] at h1
          have hlt1 : q.val + 1 < A_len := by
            have hq_ltm : q.val / B_len < m := by omega
            have h1 : (q.val / B_len + 1) * B_len ≤ m * B_len :=
              Nat.mul_le_mul_right B_len hq_ltm
            rw [Nat.add_mul, one_mul] at h1
            have hA_split : A_len = m * B_len + B_len := by rw [hA_eq, Nat.add_mul, one_mul]
            have hdiv := Nat.div_add_mod q.val B_len
            rw [Nat.mul_comm] at hdiv
            have hrem := Nat.mod_lt q.val hB
            omega
          rw [Nat.mod_eq_of_lt hlt1] at h1
          rcases h0 with ⟨hdiv0, hmod0⟩ | ⟨hdiv_lo, hdiv_hi, hmod0⟩
          · have hdiv1 : (q.val + 1) / B_len = q.val / B_len + 1 := by
              have hdiv := Nat.div_add_mod q.val B_len
              have : q.val + 1 = B_len * (q.val / B_len + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [this, Nat.mul_div_cancel_left _ hB]
            have hmod1 : (q.val + 1) % B_len = 0 := by
              have hdiv := Nat.div_add_mod q.val B_len
              have : q.val + 1 = B_len * (q.val / B_len + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [this, Nat.mul_mod_right]
            rw [hdiv1, hmod1] at h1
            have hqdiv_eq : q.val / B_len = α - 1 := by omega
            ext
            change q.val = (α - 1) * B_len + n
            have := Nat.div_add_mod q.val B_len
            rw [hqdiv_eq, hmod0, Nat.mul_comm] at this; exact this.symm
          · exfalso
            have hmod1 : (q.val + 1) % B_len = 1 := by
              have hdiv := Nat.div_add_mod q.val B_len
              have : q.val + 1 = B_len * (q.val / B_len) + 1 := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < B_len)]
            have hdiv1 : (q.val + 1) / B_len = q.val / B_len := by
              have hdiv := Nat.div_add_mod q.val B_len
              have : q.val + 1 = B_len * (q.val / B_len) + 1 := by omega
              rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : 1 < B_len), add_zero]
            rw [hdiv1, hmod1] at h1
            omega
  -- Compute `L(A) - L(B)`: accepting states `I_C = { q | q / B_len < α ∧ q % B_len = n }`
  let I_C : Finset (Fin A_len) := Finset.univ.filter fun q : Fin A_len ↦
    q.val / B_len < α ∧ q.val % B_len = n
  have hdiff_eq : (cyclicPFA A_len hA I_A).accepts - (cyclicPFA B_len hB I_B).accepts =
      (cyclicPFA A_len hA I_C).accepts := by
    ext w
    rw [Language.mem_sub, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [I_A, I_B, I_C, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (w.length % A_len) % B_len = w.length % B_len :=
      Nat.mod_mul_left_mod w.length (m + 1) B_len
    rw [← hmod]
    omega
  rw [mem_binaryOpRangePFAUnary]
  refine ⟨(cyclicPFA A_len hA I_A).accepts, (cyclicPFA B_len hB I_B).accepts,
    cyclicPFA_accepts_isPRegular A_len hA I_A, cyclicPFA_accepts_isPRegular B_len hB I_B,
    by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
    by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
    ?_⟩
  rw [hdiff_eq]
  by_cases hα0 : α = 0
  · subst hα0
    have hemp : (cyclicPFA A_len hA I_C).accepts = 0 := by
      ext w
      rw [mem_cyclicPFA_accepts]
      simp [I_C]
    rw [hemp, acceptingStateComplexity_zero]
  · have hα1 : 1 ≤ α := Nat.pos_of_ne_zero hα0
    have hcardC : I_C.card = α := by
      let eqv : Fin α ≃ { q : Fin A_len // q ∈ I_C } :=
        { toFun := fun i ↦ ⟨⟨i.val * B_len + n, by nlinarith [i.isLt, hA_eq, hB_eq]⟩, by
            simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]
            have hdiv : (i.val * B_len + n) / B_len = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : n < B_len),
                add_zero]
            have hmod : (i.val * B_len + n) % B_len = n := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : n < B_len)]
            exact ⟨by omega, hmod⟩⟩
          invFun := fun q ↦ ⟨q.1.val / B_len, (Finset.mem_filter.mp q.2).2.1⟩
          left_inv := fun i ↦ Fin.ext (by
            change (i.val * B_len + n) / B_len = i.val
            rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : n < B_len),
              add_zero])
          right_inv := fun q ↦ Subtype.ext (Fin.ext (by
            have hq := (Finset.mem_filter.mp q.2).2
            change q.1.val / B_len * B_len + n = q.1.val
            rw [← hq.2, Nat.mul_comm]; exact Nat.div_add_mod q.1.val B_len)) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    -- Minimality of `C`: unique run of `2 * n + 1` zeros starts at `α * B_len`!
    have hminC : IsMinimalDFA (cyclicPFA A_len hA I_C) := by
      have hαb_lt : α * B_len < A_len := Nat.mul_lt_mul_of_pos_right (by omega) hB
      refine cyclicPFA_isMinimal_of_unique_zero_run hA I_C ((m + 1 - α) * B_len + n)
        ⟨α * B_len, hαb_lt⟩ ?_ ?_
      · intro s hs
        simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
        by_cases h1 : α * B_len + s < A_len
        · rw [Nat.mod_eq_of_lt h1]
          have hdiv : α ≤ (α * B_len + s) / B_len :=
            (Nat.le_div_iff_mul_le hB).mpr (Nat.le_add_right _ _)
          omega
        · have hmodA : (α * B_len + s) % A_len = α * B_len + s - A_len := by
            have hlt : α * B_len + s - A_len < A_len := by
              have hsum : α * B_len + (m + 1 - α) * B_len = A_len := by
                rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
              have hB_le : B_len ≤ A_len := Nat.le_mul_of_pos_left B_len (by omega)
              omega
            have hsplit : α * B_len + s = (α * B_len + s - A_len) + 1 * A_len := by omega
            conv_lhs => rw [hsplit]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hlt_n : α * B_len + s - A_len < n := by
            have : α * B_len + (m + 1 - α) * B_len = A_len := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          rw [hmodA, Nat.mod_eq_of_lt (by omega : α * B_len + s - A_len < B_len)]
          omega
      · intro q hq
        have hlen_ge : 2 * n + 1 ≤ (m + 1 - α) * B_len + n := by
          have : 1 * B_len ≤ (m + 1 - α) * B_len := Nat.mul_le_mul_right B_len (by omega)
          omega
        have hq_not : q ∉ I_C := by
          have h0 := hq 0 (by omega)
          have hshift : cyclicShift hA 0 q = q :=
            Fin.ext (by rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt])
          rwa [hshift] at h0
        by_cases hq_lt : q.val / B_len < α
        · exfalso
          have hrem_lt : q.val % B_len < n := by
            have := Nat.mod_lt q.val hB
            by_contra hge
            apply hq_not
            simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          let s := n - q.val % B_len
          apply hq s (by omega)
          simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
          have hsum : q.val + s = (q.val / B_len) * B_len + n := by
            have := Nat.div_add_mod q.val B_len; rw [Nat.mul_comm] at this; omega
          have hlt : (q.val / B_len) * B_len + n < A_len := by nlinarith [hA_eq, hB_eq]
          rw [hsum, Nat.mod_eq_of_lt hlt]
          have hdiv : ((q.val / B_len) * B_len + n) / B_len = q.val / B_len := by
            rw [Nat.mul_comm (q.val / B_len) B_len, Nat.mul_add_div hB,
              Nat.div_eq_of_lt (by omega : n < B_len), add_zero]
          have hmod : ((q.val / B_len) * B_len + n) % B_len = n := by
            rw [Nat.mul_comm (q.val / B_len) B_len, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : n < B_len)]
          exact ⟨by omega, hmod⟩
        · have hq_ge : α * B_len ≤ q.val := by
            have hdiv := Nat.div_add_mod q.val B_len
            have hle : α * B_len ≤ q.val / B_len * B_len := Nat.mul_le_mul_right B_len (by omega)
            rw [Nat.mul_comm (q.val / B_len) B_len] at hle; omega
          ext
          change q.val = α * B_len
          by_contra hne
          have hq_gt : α * B_len < q.val := by omega
          let s := A_len - q.val + n
          have hs_lt : s < (m + 1 - α) * B_len + n := by
            have : α * B_len + (m + 1 - α) * B_len = A_len := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          apply hq s hs_lt
          simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
          have hmodA : (q.val + s) % A_len = n := by
            have : q.val + s = n + 1 * A_len := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith [hA_eq, hB_eq])]
          rw [hmodA, Nat.div_eq_of_lt (by omega : n < B_len),
            Nat.mod_eq_of_lt (by omega : n < B_len)]
          exact ⟨hα1, rfl⟩
    rw [asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]

/-- **Lemma 14** (`lem:diff-upper-range-less`, `main.tex:586-598`):
For `m, n ≥ 1` and `α ≥ m + 1` with `α % m = 0`, `α ∈ g^{asc,u}_{\,PFA}(m, n)`. -/
theorem lem_diff_upper_range_less {m n α : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hα : m + 1 ≤ α) (hmod : α % m = 0) : α ∈ gDiffPFAUnary m n := by
  let x := α / m
  have hxm : x * m = α := by
    have := Nat.div_add_mod α m
    rw [hmod, add_zero, Nat.mul_comm] at this; exact this
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hxle : x ≤ 1 := by omega
    have : x * m ≤ 1 * m := Nat.mul_le_mul_right m hxle
    omega
  let q := x + n
  have hq : 0 < q := by omega
  let k := q - m % q + 1
  let p := m + k
  have hp : 0 < p := by omega
  have hcop : Nat.Coprime p q := by
    have hpmod : p % q = 1 % q := by
      have hdiv : m = (m / q) * q + m % q := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m q).symm
      have hlt : m % q < q := Nat.mod_lt m hq
      have h1 : p = 1 + (m / q + 1) * q := by
        have : (m / q + 1) * q = m / q * q + q := by rw [Nat.add_mul, one_mul]
        omega
      rw [h1, Nat.add_mul_mod_self_right]
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hpmod,
      Nat.mod_eq_of_lt (by omega : 1 < q), Nat.gcd_one_left]
  let I_A : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < m
  let I_Bc : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.val < x
  let I_B : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ x ≤ j.val
  have hminA : IsMinimalDFA (cyclicPFA p hp I_A) :=
    cyclicPFA_isMinimal_of_block hp I_A m hm (by omega) (by intro i; simp [I_A])
  have hminBc : IsMinimalDFA (cyclicPFA q hq I_Bc) :=
    cyclicPFA_isMinimal_of_block hq I_Bc x (by omega) (by omega) (by intro j; simp [I_Bc])
  have hcardA : I_A.card = m := by
    let eqv : Fin m ≃ { i : Fin p // i ∈ I_A } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_A]⟩
        invFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  have hcardBc : I_Bc.card = x := by
    let eqv : Fin x ≃ { j : Fin q // j ∈ I_Bc } :=
      { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, by simp [I_Bc]⟩
        invFun := fun j ↦ ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  have hcardB : I_B.card = n := by
    let eqv : Fin n ≃ { j : Fin q // j ∈ I_B } :=
      { toFun := fun j ↦ ⟨⟨x + j.val, by omega⟩, by simp [I_B]⟩
        invFun := fun j ↦ ⟨j.1.val - x, by
          have := j.1.isLt; have := (Finset.mem_filter.mp j.2).2; omega⟩
        left_inv := fun _ ↦ Fin.ext (by simp)
        right_inv := fun j ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp j.2).2; dsimp only; omega)) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  have hBc_compl : (cyclicPFA q hq I_B).acceptsᶜ = (cyclicPFA q hq I_Bc).accepts := by
    ext w
    change w ∉ (cyclicPFA q hq I_B).accepts ↔ w ∈ (cyclicPFA q hq I_Bc).accepts
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [I_B, I_Bc, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hminB : IsMinimalDFA (cyclicPFA q hq I_B) := by
    have h1 := hminBc.compl
    rw [isMinimalDFA_iff_stateCount_eq] at h1 ⊢
    have hacc : (cyclicPFA q hq I_B).accepts = (cyclicPFA q hq I_Bc)ᶜ.accepts := by
      rw [DFA.accepts_compl, ← hBc_compl, Language.compl_compl]
    rw [hacc, ← h1, stateCount_eq, stateCount_eq]
  have ⟨hminK, haccK, hcardK⟩ := cyclicPFA_inter_coprime_isMinimal hp hq hcop I_A I_Bc
    ⟨⟨0, hp⟩, by simp [I_A]; omega⟩ ⟨⟨0, hq⟩, by simp [I_Bc]; omega⟩ hminA hminBc
  have hdiff : (cyclicPFA p hp I_A).accepts - (cyclicPFA q hq I_B).accepts =
      (cyclicPFA p hp I_A).accepts ⊓ (cyclicPFA q hq I_Bc).accepts := by
    ext w
    rw [Language.mem_sub, Language.mem_inf, ← hBc_compl]
    rfl
  refine mem_binaryOpRangePFAUnary.mpr ⟨(cyclicPFA p hp I_A).accepts, (cyclicPFA q hq I_B).accepts,
    cyclicPFA_accepts_isPRegular p hp I_A, cyclicPFA_accepts_isPRegular q hq I_B,
    by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
    by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
    ?_⟩
  rw [hdiff, ← haccK, asc_eq_acceptCount_of_isMinimal hminK rfl, cyclicPFA_acceptCount,
    hcardK, hcardA, hcardBc, Nat.mul_comm, hxm]

/-- **Lemma 15** (`lem:diff-upper-range-n-1`, `main.tex:604-607`):
For `m, n ≥ 1` and `α ≥ m + 1` with `α % m ≠ 0`, `α ∈ g^{asc,u}_{\,PFA}(m, n)`. -/
theorem lem_diff_upper_range_n_1 {m n α : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hα : m + 1 ≤ α) (hmod : α % m ≠ 0) : α ∈ gDiffPFAUnary m n := by
  let q := α / m
  let r := α % m
  have hα_eq : q * m + r = α := by rw [Nat.mul_comm]; exact Nat.div_add_mod α m
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hm
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hmod
  have hrm : r < m := Nat.mod_lt α hm
  have hmr1 : 1 ≤ m - r := by omega
  -- Mod-3 parameters: `N = 2q + 1 + n`, `s = N / 2`, `b0 = q + 1`, `b1 = q`, `b2 = 3s - N`
  let N := 2 * q + 1 + n
  let s := N / 2
  have hs_ge : q + 1 ≤ s := by omega
  let b0 := q + 1
  let b1 := q
  let b2 := 3 * s - N
  have hb2_le : b2 ≤ s := by omega
  let p := m * s + 1
  have hp_gt_m : m < p := by
    have : m * 1 ≤ m * s := Nat.mul_le_mul_left m (by omega)
    omega
  have hs_pos : 0 < s := by omega
  have hp_pos : 0 < p := by omega
  have hcop : Nat.Coprime p s := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    have hpmod : p % s = 1 % s := by
      dsimp [p]
      rw [Nat.mul_comm, Nat.mul_add_mod]
    rw [hpmod, Nat.mod_eq_of_lt (by omega : 1 < s), Nat.gcd_one_left]
  have h3p : 0 < 3 * p := by omega
  have h3s : 0 < 3 * s := by omega
  have h3ps : 0 < 3 * (p * s) := Nat.mul_pos (by omega) (Nat.mul_pos hp_pos hs_pos)
  -- `A` (length `3 * p`): class 0 has `[0, r)`, class 1 has `[0, m - r)`, class 2 has `∅`
  let I_A : Finset (Fin (3 * p)) := Finset.univ.filter fun x : Fin (3 * p) ↦
    (x.val % 3 = 0 ∧ x.val / 3 < r) ∨ (x.val % 3 = 1 ∧ x.val / 3 < m - r)
  -- `B` (length `3 * s`): class `c` has `[b_c, s)` (so `Bᶜ` has `[0, b_c)`)
  let bc : ℕ → ℕ := fun c ↦ if c = 0 then b0 else if c = 1 then b1 else b2
  let I_B : Finset (Fin (3 * s)) := Finset.univ.filter fun x : Fin (3 * s) ↦
    bc (x.val % 3) ≤ x.val / 3
  -- Helper: cardinality of a residue-class slice `{ x : Fin (3 * M) | x % 3 = c ∧ P (x / 3) }`
  have hslice_card : ∀ (M : ℕ) (hM : 0 < M) (c : ℕ) (hc : c < 3) (lo hi : ℕ) (hlo : lo ≤ hi)
      (hhi : hi ≤ M),
      (Finset.univ.filter fun x : Fin (3 * M) ↦
        x.val % 3 = c ∧ lo ≤ x.val / 3 ∧ x.val / 3 < hi).card = hi - lo := by
    intro M hM c hc lo hi hlo hhi
    let eqv : Fin (hi - lo) ≃
        { x : Fin (3 * M) // x.val % 3 = c ∧ lo ≤ x.val / 3 ∧ x.val / 3 < hi } :=
      { toFun := fun i ↦ ⟨⟨3 * (lo + i.val) + c, by omega⟩, by
          dsimp only
          refine ⟨by omega, ?_, ?_⟩
          · have hdiv : (3 * (lo + i.val) + c) / 3 = lo + i.val := by
              rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hc, add_zero]
            omega
          · have hdiv : (3 * (lo + i.val) + c) / 3 = lo + i.val := by
              rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hc, add_zero]
            omega⟩
        invFun := fun x ↦ ⟨x.1.val / 3 - lo, by omega⟩
        left_inv := fun i ↦ Fin.ext (by
          change (3 * (lo + i.val) + c) / 3 - lo = i.val
          rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hc, add_zero]; omega)
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          change 3 * (lo + (x.1.val / 3 - lo)) + c = x.1.val
          have := Nat.div_add_mod x.1.val 3
          omega)) }
    have hcard := Fintype.card_congr eqv
    rw [Fintype.card_fin, Fintype.card_subtype] at hcard
    exact hcard.symm
  -- Helper: if shift `d` preserves `S ⊆ Fin (3 * M)`, class `c` and `(c + d) % 3` have equal size
  have hshift_class_card : ∀ {M : ℕ} (hM : 0 < 3 * M) (S : Finset (Fin (3 * M))) (d : ℕ),
      (∀ x : Fin (3 * M), x ∈ S ↔ cyclicShift hM d x ∈ S) →
      ∀ c : ℕ, c < 3 →
        (S.filter fun x : Fin (3 * M) ↦ x.val % 3 = c).card =
        (S.filter fun x : Fin (3 * M) ↦ x.val % 3 = (c + d) % 3).card := by
    intro M hM S d hinv c hc
    refine Finset.card_bij (fun x _ ↦ cyclicShift hM d x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨(hinv x).mp hx.1, ?_⟩
      rw [cyclicShift_val, Nat.mod_mul_right_mod, Nat.add_mod, hx.2,
        Nat.add_mod c d 3, Nat.mod_eq_of_lt hc]
    · intro x₁ _ x₂ _ h; exact (cyclicShift_bijective hM d).1 h
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hx⟩ := (cyclicShift_bijective hM d).2 y
      refine ⟨x, ?_, hx⟩
      rw [Finset.mem_filter]
      refine ⟨(hinv x).mpr (hx ▸ hy.1), ?_⟩
      have hmod : (x.val + d) % 3 = (c + d) % 3 := by
        have h1 : (cyclicShift hM d x).val % 3 = (c + d) % 3 := by rw [hx]; exact hy.2
        rwa [cyclicShift_val, Nat.mod_mul_right_mod] at h1
      omega
  -- Cardinality and minimality of `A`
  have hcardA : I_A.card = m := by
    let A0 := Finset.univ.filter fun x : Fin (3 * p) ↦ x.val % 3 = 0 ∧ 0 ≤ x.val / 3 ∧ x.val / 3 < r
    let A1 := Finset.univ.filter fun x : Fin (3 * p) ↦
      x.val % 3 = 1 ∧ 0 ≤ x.val / 3 ∧ x.val / 3 < m - r
    have hEq : I_A = A0 ∪ A1 := by ext x; simp [I_A, A0, A1]
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      hslice_card p hp_pos 0 (by omega) 0 r (by omega) (by omega),
      hslice_card p hp_pos 1 (by omega) 0 (m - r) (by omega) (by omega)]
    omega
  have hminA : IsMinimalDFA (cyclicPFA (3 * p) h3p I_A) := by
    rw [cyclicPFA_isMinimal_iff_no_shift]
    intro d hd0 hd3p hinv
    have hcls0 : (I_A.filter fun x : Fin (3 * p) ↦ x.val % 3 = 0).card = r := by
      have : (I_A.filter fun x : Fin (3 * p) ↦ x.val % 3 = 0) =
          Finset.univ.filter fun x : Fin (3 * p) ↦
            x.val % 3 = 0 ∧ 0 ≤ x.val / 3 ∧ x.val / 3 < r := by
        ext x; simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [this, hslice_card p hp_pos 0 (by omega) 0 r (by omega) (by omega)]; omega
    have hcls1 : (I_A.filter fun x : Fin (3 * p) ↦ x.val % 3 = 1).card = m - r := by
      have : (I_A.filter fun x : Fin (3 * p) ↦ x.val % 3 = 1) =
          Finset.univ.filter fun x : Fin (3 * p) ↦
            x.val % 3 = 1 ∧ 0 ≤ x.val / 3 ∧ x.val / 3 < m - r := by
        ext x; simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [this, hslice_card p hp_pos 1 (by omega) 0 (m - r) (by omega) (by omega)]; omega
    have hcls2 : (I_A.filter fun x : Fin (3 * p) ↦ x.val % 3 = 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega
    have hd3 : d % 3 = 0 := by
      have h2 := hshift_class_card h3p I_A d hinv 2 (by omega)
      rw [hcls2] at h2
      by_cases h1 : d % 3 = 1
      · have : (2 + d) % 3 = 0 := by omega
        rw [this, hcls0] at h2; omega
      · by_cases h2' : d % 3 = 2
        · have : (2 + d) % 3 = 1 := by omega
          rw [this, hcls1] at h2; omega
        · omega
    -- Write `d = 3 * u` with `0 < u < p`; shift by `u` preserves `[0, r)` in `Fin p`!
    let u := d / 3
    have hd_eq : d = 3 * u := by have := Nat.div_add_mod d 3; omega
    have hu0 : 0 < u := by omega
    have hup : u < p := by omega
    let I0 : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < r
    have hmin0 : IsMinimalDFA (cyclicPFA p hp_pos I0) :=
      cyclicPFA_isMinimal_of_block hp_pos I0 r hr1 (by omega) (by intro i; simp [I0])
    apply (cyclicPFA_isMinimal_iff_no_shift p hp_pos I0).mp hmin0 u hu0 hup
    intro i
    have h := hinv ⟨3 * i.val, by omega⟩
    simp only [I_A, I0, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val] at h ⊢
    have h1 : (3 * i.val) % 3 = 0 := by omega
    have h2 : (3 * i.val) / 3 = i.val := by omega
    have h3 : (3 * i.val + d) % (3 * p) = 3 * ((i.val + u) % p) := by
      rw [hd_eq, ← Nat.mul_add, Nat.mul_mod_mul_left]
    have h4 : (3 * ((i.val + u) % p)) % 3 = 0 := by omega
    have h5 : (3 * ((i.val + u) % p)) / 3 = (i.val + u) % p := by omega
    rw [h1, h2, h3, h4, h5] at h
    simpa using h
  -- Cardinality and minimality of `B`
  have hcardB : I_B.card = n := by
    let B0 := Finset.univ.filter fun x : Fin (3 * s) ↦
      x.val % 3 = 0 ∧ b0 ≤ x.val / 3 ∧ x.val / 3 < s
    let B1 := Finset.univ.filter fun x : Fin (3 * s) ↦
      x.val % 3 = 1 ∧ b1 ≤ x.val / 3 ∧ x.val / 3 < s
    let B2 := Finset.univ.filter fun x : Fin (3 * s) ↦
      x.val % 3 = 2 ∧ b2 ≤ x.val / 3 ∧ x.val / 3 < s
    have hEq : I_B = (B0 ∪ B1) ∪ B2 := by
      ext x
      simp only [I_B, B0, B1, B2, bc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hxlt : x.val / 3 < s := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by
        simpa [Nat.mul_comm] using x.isLt)
      have hmod3 : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases hmod3 with h0 | h1 | h2
      · simp [h0, hxlt]
      · simp [h1, hxlt]
      · simp [h2, hxlt]
    have hd01 : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
    have hd012 : Disjoint (B0 ∪ B1) B2 := by
      rw [Finset.disjoint_left]; intro x h01 h2
      simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h01 h2
      omega
    rw [hEq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      hslice_card s hs_pos 0 (by omega) b0 s (by omega) le_rfl,
      hslice_card s hs_pos 1 (by omega) b1 s (by omega) le_rfl,
      hslice_card s hs_pos 2 (by omega) b2 s hb2_le le_rfl]
    omega
  have hminB : IsMinimalDFA (cyclicPFA (3 * s) h3s I_B) := by
    rw [cyclicPFA_isMinimal_iff_no_shift]
    intro d hd0 hd3s hinv
    have hcls : ∀ c : ℕ, c < 3 →
        (I_B.filter fun x : Fin (3 * s) ↦ x.val % 3 = c).card = s - bc c := by
      intro c hc
      have hEq : (I_B.filter fun x : Fin (3 * s) ↦ x.val % 3 = c) =
          Finset.univ.filter fun x : Fin (3 * s) ↦
            x.val % 3 = c ∧ bc c ≤ x.val / 3 ∧ x.val / 3 < s := by
        ext x
        simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and]
        have hxlt : x.val / 3 < s := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by
          simpa [Nat.mul_comm] using x.isLt)
        constructor
        · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1, hxlt⟩
        · rintro ⟨rfl, h1, _⟩; exact ⟨h1, rfl⟩
      rw [hEq]
      have hbc_le : bc c ≤ s := by dsimp [bc]; split_ifs <;> omega
      exact hslice_card s hs_pos c hc (bc c) s hbc_le le_rfl
    -- Since `bc 0 = q + 1 ≠ q = bc 1`, `(s - bc 0, s - bc 1, s - bc 2)` is nonconstant, so `3 ∣ d`
    have hd3 : d % 3 = 0 := by
      have h0 := hshift_class_card h3s I_B d hinv 0 (by omega)
      have h1 := hshift_class_card h3s I_B d hinv 1 (by omega)
      rw [hcls 0 (by omega), hcls ((0 + d) % 3) (Nat.mod_lt _ (by omega))] at h0
      rw [hcls 1 (by omega), hcls ((1 + d) % 3) (Nat.mod_lt _ (by omega))] at h1
      by_cases hd1 : d % 3 = 1
      · have ha : (0 + d) % 3 = 1 := by omega
        rw [ha] at h0; dsimp [bc] at h0; omega
      · by_cases hd2 : d % 3 = 2
        · have hb : (1 + d) % 3 = 0 := by omega
          rw [hb] at h1; dsimp [bc] at h1; omega
        · omega
    let v := d / 3
    have hd_eq : d = 3 * v := by have := Nat.div_add_mod d 3; omega
    have hv0 : 0 < v := by omega
    have hvs : v < s := by omega
    let J1 : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ q ≤ j.val
    have hmin1 : IsMinimalDFA (cyclicPFA s hs_pos J1) := by
      refine cyclicPFA_isMinimal_of_shifted_block hs_pos J1 q (s - q) (by omega) (by omega) ?_
      intro j
      simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.mod_eq_of_lt (by omega : q < s)]
      by_cases hge : q ≤ j.val
      · have h1 : (j.val + s - q) % s = j.val - q := by
          have : j.val + s - q = (j.val - q) + 1 * s := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      · have h1 : (j.val + s - q) % s = j.val + s - q := Nat.mod_eq_of_lt (by omega)
        rw [h1]; omega
    apply (cyclicPFA_isMinimal_iff_no_shift s hs_pos J1).mp hmin1 v hv0 hvs
    intro j
    have h := hinv ⟨3 * j.val + 1, by omega⟩
    simp only [I_B, J1, bc, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val] at h ⊢
    have h1 : (3 * j.val + 1) % 3 = 1 := by omega
    have h2 : (3 * j.val + 1) / 3 = j.val := by omega
    have h3 : (3 * j.val + 1 + d) % (3 * s) = 3 * ((j.val + v) % s) + 1 := by
      have heq : 3 * j.val + 1 + d = 3 * (j.val + v) + 1 := by omega
      have hdiv := Nat.div_add_mod (j.val + v) s
      have hdecomp : 3 * (j.val + v) + 1 =
          (3 * ((j.val + v) % s) + 1) + ((j.val + v) / s) * (3 * s) := by
        nlinarith
      rw [heq, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by
        have := Nat.mod_lt (j.val + v) hs_pos; omega)]
    have h4 : (3 * ((j.val + v) % s) + 1) % 3 = 1 := by omega
    have h5 : (3 * ((j.val + v) % s) + 1) / 3 = (j.val + v) % s := by omega
    rw [h1, h2, h3, h4, h5] at h
    simpa [b1] using h
  -- Product `C = A - B` of length `3 * (p * s)`
  let I_C : Finset (Fin (3 * (p * s))) := Finset.univ.filter fun x : Fin (3 * (p * s)) ↦
    (x.val % 3 = 0 ∧ (x.val / 3) % p < r ∧ (x.val / 3) % s < b0) ∨
    (x.val % 3 = 1 ∧ (x.val / 3) % p < m - r ∧ (x.val / 3) % s < b1)
  have hdiff_eq : (cyclicPFA (3 * p) h3p I_A).accepts - (cyclicPFA (3 * s) h3s I_B).accepts =
      (cyclicPFA (3 * (p * s)) h3ps I_C).accepts := by
    ext w
    rw [Language.mem_sub, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [I_A, I_B, I_C, bc, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm3 : ∀ M : ℕ, (w.length % (3 * M)) % 3 = w.length % 3 := fun M ↦
      Nat.mod_mul_right_mod w.length 3 M
    have hdiv3 : ∀ M : ℕ, (w.length % (3 * M)) / 3 = (w.length / 3) % M := fun M ↦ by
      -- Direct verification via `Nat.div_add_mod`
      have h1 := Nat.div_add_mod (w.length / 3) M
      have h2 := Nat.div_add_mod w.length 3
      have h3 : w.length =
          (3 * ((w.length / 3) % M) + w.length % 3) + ((w.length / 3) / M) * (3 * M) := by
        nlinarith
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp
      · have hlt : 3 * ((w.length / 3) % M) + w.length % 3 < 3 * M := by
          have := Nat.mod_lt (w.length / 3) hMpos
          have := Nat.mod_lt w.length (by omega : 0 < 3); omega
        conv_lhs => rw [h3]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
          Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
    rw [hm3 p, hm3 s, hm3 (p * s), hdiv3 p, hdiv3 s, hdiv3 (p * s),
      Nat.mod_mul_right_mod, Nat.mod_mul_left_mod]
    have hmod3 : w.length % 3 = 0 ∨ w.length % 3 = 1 ∨ w.length % 3 = 2 := by omega
    rcases hmod3 with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  -- CRT counts and minimality for `C`
  let φ : Fin (p * s) → Fin p × Fin s :=
    fun x ↦ (⟨x.val % p, Nat.mod_lt _ hp_pos⟩, ⟨x.val % s, Nat.mod_lt _ hs_pos⟩)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1 : x.val % p = y.val % p := congrArg (fun t ↦ t.1.val) hxy
    have h2 : x.val % s = y.val % s := congrArg (fun t ↦ t.2.val) hxy
    have hmod : x.val ≡ y.val [MOD p * s] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by simp [Fintype.card_prod]⟩
  let e_crt : Fin (p * s) ≃ Fin p × Fin s := Equiv.ofBijective φ hφ_bij
  -- Count `I_C` in each mod-3 class
  have hC_cls0 : (I_C.filter fun x : Fin (3 * (p * s)) ↦ x.val % 3 = 0).card = r * b0 := by
    let eqv : Fin r × Fin b0 ≃
        { x : Fin (3 * (p * s)) // x ∈ I_C.filter fun y ↦ y.val % 3 = 0 } :=
      { toFun := fun ⟨i, j⟩ ↦
          let k := e_crt.symm (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          ⟨⟨3 * k.val, by omega⟩, by
            have hk := e_crt.apply_symm_apply (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
            have hkp : k.val % p = i.val := congrArg (fun t ↦ t.1.val) hk
            have hks : k.val % s = j.val := congrArg (fun t ↦ t.2.val) hk
            simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : (3 * k.val) % 3 = 0 := by omega
            have h2 : (3 * k.val) / 3 = k.val := by omega
            rw [h1, h2, hkp, hks]
            exact ⟨Or.inl ⟨rfl, i.isLt, j.isLt⟩, rfl⟩⟩
        invFun := fun x ↦
          have hx := Finset.mem_filter.mp x.2
          have hxC := (Finset.mem_filter.mp hx.1).2
          ⟨⟨(x.1.val / 3) % p, by omega⟩, ⟨(x.1.val / 3) % s, by omega⟩⟩
        left_inv := fun ⟨i, j⟩ ↦ by
          let k := e_crt.symm (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          have hk := e_crt.apply_symm_apply (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          have hkp : k.val % p = i.val := congrArg (fun t ↦ t.1.val) hk
          have hks : k.val % s = j.val := congrArg (fun t ↦ t.2.val) hk
          apply Prod.ext <;> apply Fin.ext
          · change (3 * k.val) / 3 % p = i.val
            rw [Nat.mul_div_cancel_left _ (by omega : 0 < 3), hkp]
          · change (3 * k.val) / 3 % s = j.val
            rw [Nat.mul_div_cancel_left _ (by omega : 0 < 3), hks]
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have hx := Finset.mem_filter.mp x.2
          have hdiv_lt : x.1.val / 3 < p * s := by omega
          have heq : e_crt.symm (⟨(x.1.val / 3) % p, Nat.mod_lt _ hp_pos⟩,
              ⟨(x.1.val / 3) % s, Nat.mod_lt _ hs_pos⟩) = ⟨x.1.val / 3, hdiv_lt⟩ := by
            apply e_crt.injective
            rw [e_crt.apply_symm_apply]
            rfl
          change 3 * (e_crt.symm _).val = x.1.val
          rw [heq]
          dsimp only
          have := Nat.div_add_mod x.1.val 3
          omega)) }
    have hcard := (Fintype.card_congr eqv).symm
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have hC_cls1 : (I_C.filter fun x : Fin (3 * (p * s)) ↦ x.val % 3 = 1).card = (m - r) * b1 := by
    let eqv : Fin (m - r) × Fin b1 ≃
        { x : Fin (3 * (p * s)) // x ∈ I_C.filter fun y ↦ y.val % 3 = 1 } :=
      { toFun := fun ⟨i, j⟩ ↦
          let k := e_crt.symm (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          ⟨⟨3 * k.val + 1, by omega⟩, by
            have hk := e_crt.apply_symm_apply (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
            have hkp : k.val % p = i.val := congrArg (fun t ↦ t.1.val) hk
            have hks : k.val % s = j.val := congrArg (fun t ↦ t.2.val) hk
            simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : (3 * k.val + 1) % 3 = 1 := by omega
            have h2 : (3 * k.val + 1) / 3 = k.val := by omega
            rw [h1, h2, hkp, hks]
            exact ⟨Or.inr ⟨rfl, i.isLt, j.isLt⟩, rfl⟩⟩
        invFun := fun x ↦
          have hx := Finset.mem_filter.mp x.2
          have hxC := (Finset.mem_filter.mp hx.1).2
          ⟨⟨(x.1.val / 3) % p, by omega⟩, ⟨(x.1.val / 3) % s, by omega⟩⟩
        left_inv := fun ⟨i, j⟩ ↦ by
          let k := e_crt.symm (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          have hk := e_crt.apply_symm_apply (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
          have hkp : k.val % p = i.val := congrArg (fun t ↦ t.1.val) hk
          have hks : k.val % s = j.val := congrArg (fun t ↦ t.2.val) hk
          apply Prod.ext <;> apply Fin.ext
          · change (3 * k.val + 1) / 3 % p = i.val
            rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega), add_zero, hkp]
          · change (3 * k.val + 1) / 3 % s = j.val
            rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt (by omega), add_zero, hks]
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have hx := Finset.mem_filter.mp x.2
          have hdiv_lt : x.1.val / 3 < p * s := by omega
          have heq : e_crt.symm (⟨(x.1.val / 3) % p, Nat.mod_lt _ hp_pos⟩,
              ⟨(x.1.val / 3) % s, Nat.mod_lt _ hs_pos⟩) = ⟨x.1.val / 3, hdiv_lt⟩ := by
            apply e_crt.injective
            rw [e_crt.apply_symm_apply]
            rfl
          change 3 * (e_crt.symm _).val + 1 = x.1.val
          rw [heq]
          dsimp only
          have := Nat.div_add_mod x.1.val 3
          omega)) }
    have hcard := (Fintype.card_congr eqv).symm
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have hC_cls2 : (I_C.filter fun x : Fin (3 * (p * s)) ↦ x.val % 3 = 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega
  have hcardC : I_C.card = α := by
    let C0 := I_C.filter fun x : Fin (3 * (p * s)) ↦ x.val % 3 = 0
    let C1 := I_C.filter fun x : Fin (3 * (p * s)) ↦ x.val % 3 = 1
    have hEq : I_C = C0 ∪ C1 := by
      ext x
      simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hx' := (Finset.mem_filter.mp hx).2
        rcases hx' with h0 | h1
        · exact Or.inl ⟨hx, h0.1⟩
        · exact Or.inr ⟨hx, h1.1⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [C0, C1, Finset.mem_filter] at h0 h1; omega
    rw [hEq, Finset.card_union_of_disjoint hdisj, hC_cls0, hC_cls1]
    have hmul : r * (q + 1) + (m - r) * q = q * m + r := by
      have : r * (q + 1) + (m - r) * q = (r + (m - r)) * q + r := by ring
      rw [this, Nat.add_sub_cancel' (le_of_lt hrm), Nat.mul_comm]
    dsimp only [b0, b1]
    omega
  have hminC : IsMinimalDFA (cyclicPFA (3 * (p * s)) h3ps I_C) := by
    rw [cyclicPFA_isMinimal_iff_no_shift]
    intro d hd0 hd3ps hinv
    have hd3 : d % 3 = 0 := by
      have h2 := hshift_class_card h3ps I_C d hinv 2 (by omega)
      rw [hC_cls2] at h2
      by_cases h1 : d % 3 = 1
      · have : (2 + d) % 3 = 0 := by omega
        rw [this, hC_cls0] at h2
        have : 0 < r * b0 := Nat.mul_pos hr1 (by omega)
        omega
      · by_cases h2' : d % 3 = 2
        · have : (2 + d) % 3 = 1 := by omega
          rw [this, hC_cls1] at h2
          have : 0 < (m - r) * b1 := Nat.mul_pos hmr1 (by omega)
          omega
        · omega
    let w := d / 3
    have hd_eq : d = 3 * w := by have := Nat.div_add_mod d 3; omega
    have hw0 : 0 < w := by omega
    have hwps : w < p * s := by omega
    -- In class 1, shift by `w` preserves the coprime product `[0, m - r) × [0, q)`!
    let Ip : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < m - r
    let Js : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ j.val < q
    have hminIp : IsMinimalDFA (cyclicPFA p hp_pos Ip) :=
      cyclicPFA_isMinimal_of_block hp_pos Ip (m - r) hmr1 (by omega) (by intro i; simp [Ip])
    have hminJs : IsMinimalDFA (cyclicPFA s hs_pos Js) :=
      cyclicPFA_isMinimal_of_block hs_pos Js q hq1 (by omega) (by intro j; simp [Js])
    have ⟨hminK, _, _⟩ := cyclicPFA_inter_coprime_isMinimal hp_pos hs_pos hcop Ip Js
      ⟨⟨0, hp_pos⟩, by simp [Ip]; omega⟩ ⟨⟨0, hs_pos⟩, by simp [Js]; omega⟩ hminIp hminJs
    apply (cyclicPFA_isMinimal_iff_no_shift (p * s)
      (Nat.mul_pos hp_pos hs_pos) _).mp hminK w hw0 hwps
    intro k
    have h := hinv ⟨3 * k.val + 1, by omega⟩
    simp only [I_C, Ip, Js, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val] at h ⊢
    have h1 : (3 * k.val + 1) % 3 = 1 := by omega
    have h2 : (3 * k.val + 1) / 3 = k.val := by omega
    have h3 : (3 * k.val + 1 + d) % (3 * (p * s)) = 3 * ((k.val + w) % (p * s)) + 1 := by
      have heq : 3 * k.val + 1 + d = 3 * (k.val + w) + 1 := by omega
      have hdiv := Nat.div_add_mod (k.val + w) (p * s)
      have hdecomp : 3 * (k.val + w) + 1 =
          (3 * ((k.val + w) % (p * s)) + 1) + ((k.val + w) / (p * s)) * (3 * (p * s)) := by
        calc
          3 * (k.val + w) + 1
              = 3 * (p * s * ((k.val + w) / (p * s)) + (k.val + w) % (p * s)) + 1 := by rw [hdiv]
          _ = (3 * ((k.val + w) % (p * s)) + 1) + ((k.val + w) / (p * s)) * (3 * (p * s)) := by
            ring
      rw [heq, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by
        have := Nat.mod_lt (k.val + w) (Nat.mul_pos hp_pos hs_pos); omega)]
    have h4 : (3 * ((k.val + w) % (p * s)) + 1) % 3 = 1 := by omega
    have h5 : (3 * ((k.val + w) % (p * s)) + 1) / 3 = (k.val + w) % (p * s) := by omega
    rw [h1, h2, h3, h4, h5] at h
    simpa [b1] using h
  refine mem_binaryOpRangePFAUnary.mpr
    ⟨(cyclicPFA (3 * p) h3p I_A).accepts, (cyclicPFA (3 * s) h3s I_B).accepts,
      cyclicPFA_accepts_isPRegular (3 * p) h3p I_A,
      cyclicPFA_accepts_isPRegular (3 * s) h3s I_B,
      by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
      by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
      ?_⟩
  rw [hdiff_eq, asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]

/-- **Corollary 16** (`cor:set-minus`, `main.tex:613-631`):
`g^{asc,u}_\(m, n) = g^{asc,u}_{\,PFA}(m, n)` equals `{m}` if `n = 0`, `{0}` if `m = 0`, and
`{0} ∪ ℕ` (`Set.univ`) otherwise. -/
theorem cor_set_minus (m n : ℕ) :
    gDiffUnary m n = gDiffPFAUnary m n ∧
    gDiffPFAUnary m n = if n = 0 then {m} else if m = 0 then {0} else insert 0 posNat := by
  have hsub : gDiffPFAUnary m n ⊆ gDiffUnary m n :=
    binaryOpRangePFAUnary_subset_binaryOpRangeUnary _ _ m n
  have hupper : gDiffUnary m n ⊆ if n = 0 then {m} else if m = 0 then {0} else insert 0 posNat := by
    intro α hα
    rw [mem_binaryOpRangeUnary] at hα
    rcases hα with ⟨L₁, L₂, h₁, h₂, hm, hn, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, Set.mem_singleton_iff]
      have hL2 : L₂ = 0 := (acceptingStateComplexity_eq_zero_iff h₂).mp hn
      have hsub0 : L₁ - 0 = L₁ := by ext w; simp
      rw [hL2, hsub0, hm]
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [hn0, ite_false, ite_true, Set.mem_singleton_iff]
        have hL1 : L₁ = 0 := (acceptingStateComplexity_eq_zero_iff h₁).mp hm
        have h0sub : (0 : Language Unit) - L₂ = 0 := by ext w; simp
        rw [hL1, h0sub, acceptingStateComplexity_zero]
      · simp only [hn0, hm0, ite_false]
        rcases Nat.eq_zero_or_pos (acceptingStateComplexity (L₁ - L₂)) with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr hpos
  have hlower : (if n = 0 then {m} else if m = 0 then {0} else insert 0 posNat) ⊆
      gDiffPFAUnary m n := by
    intro α hα
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, Set.mem_singleton_iff] at hα
      rw [hα, mem_binaryOpRangePFAUnary]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨0, 0, isPRegular_zero, isPRegular_zero, acceptingStateComplexity_zero,
          acceptingStateComplexity_zero, ?_⟩
        have : (0 : Language Unit) - 0 = 0 := by ext w; simp
        rw [this, acceptingStateComplexity_zero]
      · obtain ⟨L, hpfa, hasc⟩ := exists_minimal_unary_pfa_with_asc hmpos
        refine ⟨L, 0, hpfa, isPRegular_zero, hasc, acceptingStateComplexity_zero, ?_⟩
        have : L - 0 = L := by ext w; simp
        rw [this, hasc]
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [hn0, ite_false, ite_true, Set.mem_singleton_iff] at hα
        rw [hα, mem_binaryOpRangePFAUnary]
        obtain ⟨L, hpfa, hasc⟩ := exists_minimal_unary_pfa_with_asc (Nat.pos_of_ne_zero hn0)
        refine ⟨0, L, isPRegular_zero, hpfa, acceptingStateComplexity_zero, hasc, ?_⟩
        have : (0 : Language Unit) - L = 0 := by ext w; simp
        rw [this, acceptingStateComplexity_zero]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        by_cases hle : α ≤ m
        · exact lem_diff_lower_range hm1 hn1 ⟨Nat.zero_le α, hle⟩
        · by_cases hmod : α % m = 0
          · exact lem_diff_upper_range_less hm1 hn1 (by omega) hmod
          · exact lem_diff_upper_range_n_1 hm1 hn1 (by omega) hmod
  exact ⟨Set.Subset.antisymm (hupper.trans hlower) hsub,
    Set.Subset.antisymm (hsub.trans hupper) hlower⟩


end Papers.arxiv_2208_14731
