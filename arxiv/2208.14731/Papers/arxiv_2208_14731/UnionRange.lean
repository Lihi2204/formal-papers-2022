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
import Mathlib.Tactic.WLOG
import Papers.arxiv_2208_14731.Foundations

/-!
# Union Operation on Permutation Automata: Upper and Lower Ranges

Formalization of the upper-range and lower-range union results from Section 3.3
(`lem:union-upper-range`, `lem:union-upper-range-union`, `thm:union-upper-range`,
`thm:union-lower-range`) of Christian Rauch and Markus Holzer, "On the Accepting State Complexity
of Operations on Permutation Automata" (`arXiv:2208.14731`, DOI: `10.4204/EPTCS.367.12`).

## Main results

* `lem_union_upper_range`, `lem_union_upper_range_union`, `thm_union_upper_range`: **Lemma 8**,
  **Lemma 9**, and **Theorem 7** (`main.tex:468-491`).
* `thm_union_lower_range`: **Theorem 10** (`main.tex:498-502`).
-/

public section

namespace Papers.arxiv_2208_14731

/-! ### Section 3.3: Union (`main.tex:440-535`) -/

/-- Commutativity of `gUnionPFAUnary`. -/
theorem gUnionPFAUnary_comm (m n : ℕ) : gUnionPFAUnary m n = gUnionPFAUnary n m := by
  ext r
  simp only [mem_binaryOpRangePFAUnary]
  constructor <;> rintro ⟨L₁, L₂, h₁, h₂, hm, hn, hr⟩ <;>
    exact ⟨L₂, L₁, h₂, h₁, hn, hm, by rwa [add_comm]⟩

/-- Helper: a minimal unary PFA with `m` accepting states (`m ≥ 1`). -/
theorem exists_minimal_unary_pfa_with_asc {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : Language Unit, IsPRegular L ∧ acceptingStateComplexity L = m := by
  have hj : 0 < m + 1 := by omega
  let I : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ q.val < m
  have hmin : IsMinimalDFA (cyclicPFA (m + 1) hj I) :=
    cyclicPFA_isMinimal_of_block hj I m hm (by omega) (by intro q; simp [I])
  have hcard : I.card = m := by
    let e : Fin m ≃ { q : Fin (m + 1) // q ∈ I } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I]⟩
        invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
  refine ⟨(cyclicPFA (m + 1) hj I).accepts, cyclicPFA_accepts_isPRegular (m + 1) hj I, ?_⟩
  rw [asc_eq_acceptCount_of_isMinimal hmin rfl, cyclicPFA_acceptCount, hcard]

/-- Helper: cyclic union of a `cyclicPFA` of length `j * L_B` and one of length `L_B`. -/
private theorem cyclicPFA_union_multiple {j L_B : ℕ} (hj : 0 < j) (hLB : 0 < L_B)
    (I_A : Finset (Fin (j * L_B))) (I_B : Finset (Fin L_B)) :
    let hLA : 0 < j * L_B := Nat.mul_pos hj hLB
    let I_C : Finset (Fin (j * L_B)) := Finset.univ.filter fun q : Fin (j * L_B) ↦
      q ∈ I_A ∨ (⟨q.val % L_B, Nat.mod_lt _ hLB⟩ : Fin L_B) ∈ I_B
    (cyclicPFA (j * L_B) hLA I_A).accepts + (cyclicPFA L_B hLB I_B).accepts =
      (cyclicPFA (j * L_B) hLA I_C).accepts := by
  have hLA : 0 < j * L_B := Nat.mul_pos hj hLB
  ext w
  rw [Language.mem_add, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_mul_left_mod]

/-- Core upper-range union construction: for `1 ≤ n ≤ m ≤ α`, there exist minimal unary PFAs
`cyclicPFA L_A _ I_A` and `cyclicPFA L_B _ I_B` with accepting counts `m` and `n` whose union has
accepting state complexity `α`. -/
private theorem exists_union_pfa_of_ge {m n α : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hα : m ≤ α) :
    ∃ (L_A L_B : ℕ) (hLA : 0 < L_A) (hLB : 0 < L_B)
      (I_A : Finset (Fin L_A)) (I_B : Finset (Fin L_B)),
      IsMinimalDFA (cyclicPFA L_A hLA I_A) ∧ IsMinimalDFA (cyclicPFA L_B hLB I_B) ∧
      I_A.card = m ∧ I_B.card = n ∧
      acceptingStateComplexity ((cyclicPFA L_A hLA I_A).accepts +
        (cyclicPFA L_B hLB I_B).accepts) = α := by
  rcases eq_or_lt_of_le hα with rfl | hαgt
  · -- `α = m`: same length `m + 1`, `I_B ⊆ I_A`
    have hL : 0 < m + 1 := by omega
    let I_A : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ q.val < m
    let I_B : Finset (Fin (m + 1)) := Finset.univ.filter fun q : Fin (m + 1) ↦ q.val < n
    have hminA : IsMinimalDFA (cyclicPFA (m + 1) hL I_A) :=
      cyclicPFA_isMinimal_of_block hL I_A m (by omega) (by omega) (by intro q; simp [I_A])
    have hminB : IsMinimalDFA (cyclicPFA (m + 1) hL I_B) :=
      cyclicPFA_isMinimal_of_block hL I_B n hn (by omega) (by intro q; simp [I_B])
    have hcardA : I_A.card = m := by
      let e : Fin m ≃ { q : Fin (m + 1) // q ∈ I_A } :=
        { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_A]⟩
          invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
    have hcardB : I_B.card = n := by
      let e : Fin n ≃ { q : Fin (m + 1) // q ∈ I_B } :=
        { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_B]⟩
          invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
    have hunion : (cyclicPFA (m + 1) hL I_A).accepts + (cyclicPFA (m + 1) hL I_B).accepts =
        (cyclicPFA (m + 1) hL I_A).accepts := by
      ext w
      rw [Language.mem_add, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
      simp only [I_A, I_B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    refine ⟨m + 1, m + 1, hL, hL, I_A, I_B, hminA, hminB, hcardA, hcardB, ?_⟩
    rw [hunion, asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA]
  · -- `α > m ≥ n ≥ 1`: set `j = (α - 1) / n ≥ 1`, `e = α - j * n ∈ [1, n]`, `d = m - e < j * n`
    let j := (α - 1) / n
    have hj_pos : 0 < j := Nat.div_pos (by omega) hn
    have hjn_lt : j * n < α := by
      have : j * n ≤ α - 1 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (α - 1) n
      omega
    have hα_le : α ≤ j * n + n := by
      have h1 : j * n + (α - 1) % n = α - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (α - 1) n
      have h2 : (α - 1) % n < n := Nat.mod_lt _ hn
      omega
    let e := α - j * n
    have he1 : 1 ≤ e := by omega
    have hen : e ≤ n := by omega
    let d := m - e
    have hd_lt : d < j * n := by omega
    let k := m + 2
    let L_B := n + k
    have hLB : 0 < L_B := by omega
    let L_A := j * L_B
    have hLA : 0 < L_A := Nat.mul_pos hj_pos hLB
    have hLA_ge : L_B ≤ L_A := Nat.le_mul_of_pos_left L_B hj_pos
    let I_B : Finset (Fin L_B) := Finset.univ.filter fun q : Fin L_B ↦ q.val < n
    have hminB : IsMinimalDFA (cyclicPFA L_B hLB I_B) :=
      cyclicPFA_isMinimal_of_block hLB I_B n hn (by omega) (by intro q; simp [I_B])
    have hcardB : I_B.card = n := by
      let eqv : Fin n ≃ { q : Fin L_B // q ∈ I_B } :=
        { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_B]⟩
          invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    -- Target union accepting set `I_C`: `S_B ∪ [n, n + e)`
    let I_C : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦
      q.val % L_B < n ∨ (n ≤ q.val ∧ q.val < n + e)
    have hIC_mem : ∀ q : Fin L_A, q ∈ I_C ↔ q.val % L_B < n ∨ (n ≤ q.val ∧ q.val < n + e) := by
      intro q; simp [I_C]
    -- `I_C` has unique run of `n + e` consecutive `1`s starting at `0`
    have hminC : IsMinimalDFA (cyclicPFA L_A hLA I_C) := by
      refine cyclicPFA_isMinimal_of_unique_one_run hLA I_C (n + e) ⟨0, hLA⟩ ?_ ?_
      · intro r hr
        rw [hIC_mem, cyclicShift_val, zero_add]
        have hrLA : r % L_A = r := Nat.mod_eq_of_lt (by omega)
        rw [hrLA]
        by_cases hrn : r < n
        · left; rw [Nat.mod_eq_of_lt (by omega)]; exact hrn
        · right; omega
      · intro q hq
        -- Every run of length `n + e` must start in block `0` and at position `0`
        have hblk : q.val / L_B = 0 := by
          by_contra hne
          have hq_ge : L_B ≤ q.val := by
            have := Nat.div_add_mod q.val L_B
            have h1 : 1 ≤ q.val / L_B := Nat.pos_of_ne_zero hne
            have : L_B * 1 ≤ L_B * (q.val / L_B) := Nat.mul_le_mul_left L_B h1
            omega
          -- Consider `r = n - q.val % L_B` if `q.val % L_B < n`, else `r = 0`
          by_cases hrem : q.val % L_B < n
          · let r := n - q.val % L_B
            have hr_lt : r < n + e := by omega
            have hmem := (hIC_mem _).mp (hq r hr_lt)
            rw [cyclicShift_val] at hmem
            have hsum_lt : q.val + r < L_A := by
              have hqdiv : q.val / L_B < j := (Nat.div_lt_iff_lt_mul hLB).mpr q.isLt
              have hdiv_eq : L_B * (q.val / L_B) + q.val % L_B = q.val := Nat.div_add_mod q.val L_B
              have : L_B * (q.val / L_B + 1) ≤ L_A := by
                rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
              rw [Nat.mul_add, mul_one] at this
              omega
            rw [Nat.mod_eq_of_lt hsum_lt] at hmem
            have hmod_n : (q.val + r) % L_B = n := by
              have hdiv_eq : q.val + r = L_B * (q.val / L_B) + n := by
                have := Nat.div_add_mod q.val L_B; omega
              rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_n] at hmem
            omega
          · have hmem := (hIC_mem _).mp (hq 0 (by omega))
            rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt] at hmem
            omega
        have hq_ltB : q.val < L_B := by
          have := Nat.div_add_mod q.val L_B
          rw [hblk, mul_zero, zero_add] at this
          rw [← this]
          exact Nat.mod_lt _ hLB
        ext
        by_contra hq0
        have hqpos : 0 < q.val := Nat.pos_of_ne_zero hq0
        by_cases hq_in : q.val < n + e
        · let r := n + e - q.val
          have hr_lt : r < n + e := by omega
          have hmem := (hIC_mem _).mp (hq r hr_lt)
          rw [cyclicShift_val] at hmem
          have hsum : q.val + r = n + e := by omega
          have hltLA : n + e < L_A := by
            have : L_B ≤ L_A := Nat.le_mul_of_pos_left L_B hj_pos
            omega
          rw [hsum, Nat.mod_eq_of_lt hltLA, Nat.mod_eq_of_lt (by omega : n + e < L_B)] at hmem
          omega
        · have hmem := (hIC_mem _).mp (hq 0 (by omega))
          rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt,
            Nat.mod_eq_of_lt hq_ltB] at hmem
          omega
    -- Cardinality of `I_C` is `j * n + e = α`
    have hcardC : I_C.card = α := by
      let S1 : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦ q.val % L_B < n
      let S2 : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦ n ≤ q.val ∧ q.val < n + e
      have hIC_eq : I_C = S1 ∪ S2 := by
        ext q; simp [I_C, S1, S2]
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        rw [Nat.mod_eq_of_lt (by omega : q.val < L_B)] at hq1
        omega
      have hcardS1 : S1.card = j * n := by
        let eqv : Fin j × Fin n ≃ { q : Fin L_A // q ∈ S1 } :=
          { toFun := fun ⟨b, r⟩ ↦ ⟨⟨b.val * L_B + r.val, by
              have h1 : (b.val + 1) * L_B ≤ j * L_B := Nat.mul_le_mul_right L_B b.isLt
              rw [Nat.add_mul, one_mul] at h1
              have hr := r.isLt
              change b.val * L_B + r.val < j * L_B
              omega⟩, by
              simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              exact r.isLt⟩
            invFun := fun q ↦ ⟨⟨q.1.val / L_B, (Nat.div_lt_iff_lt_mul hLB).mpr q.1.isLt⟩,
              ⟨q.1.val % L_B, (Finset.mem_filter.mp q.2).2⟩⟩
            left_inv := fun ⟨b, r⟩ ↦ by
              apply Prod.ext <;> apply Fin.ext
              · change (b.val * L_B + r.val) / L_B = b.val
                rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
              · change (b.val * L_B + r.val) % L_B = r.val
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            right_inv := fun q ↦ Subtype.ext (Fin.ext (by
              change q.1.val / L_B * L_B + q.1.val % L_B = q.1.val
              rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val L_B)) }
        simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
          (Fintype.card_congr eqv).symm
      have hcardS2 : S2.card = e := by
        let eqv : Fin e ≃ { q : Fin L_A // q ∈ S2 } :=
          { toFun := fun i ↦ ⟨⟨n + i.val, by omega⟩, by simp [S2]⟩
            invFun := fun q ↦ ⟨q.1.val - n, by
              have hq := (Finset.mem_filter.mp q.2).2
              omega⟩
            left_inv := fun _ ↦ Fin.ext (by simp)
            right_inv := fun q ↦ Subtype.ext (Fin.ext (by
              have hq := (Finset.mem_filter.mp q.2).2
              dsimp only; omega)) }
        simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
      rw [hIC_eq, Finset.card_union_of_disjoint hdisj, hcardS1, hcardS2]
      omega
    -- Construct `I_A ⊆ I_C` of size `m` containing `[n, n + e)`
    by_cases hdn : d < n
    · -- Subcase `d < n`: `I_A = [n - d, n + e)`, a single shifted block of length `d + e = m`
      let I_A : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦
        n - d ≤ q.val ∧ q.val < n + e
      have hminA : IsMinimalDFA (cyclicPFA L_A hLA I_A) := by
        refine cyclicPFA_isMinimal_of_shifted_block hLA I_A (n - d) m (by omega) (by omega) ?_
        intro q
        simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.mod_eq_of_lt (by omega : n - d < L_A)]
        by_cases hge : n - d ≤ q.val
        · have h1 : (q.val + L_A - (n - d)) % L_A = q.val - (n - d) := by
            have : q.val + L_A - (n - d) = (q.val - (n - d)) + 1 * L_A := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]; omega
        · have h1 : (q.val + L_A - (n - d)) % L_A = q.val + L_A - (n - d) :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]; omega
      have hcardA : I_A.card = m := by
        let eqv : Fin m ≃ { q : Fin L_A // q ∈ I_A } :=
          { toFun := fun i ↦ ⟨⟨(n - d) + i.val, by omega⟩, by simp [I_A]; omega⟩
            invFun := fun q ↦ ⟨q.1.val - (n - d), by
              have hq := (Finset.mem_filter.mp q.2).2
              omega⟩
            left_inv := fun _ ↦ Fin.ext (by dsimp only; omega)
            right_inv := fun q ↦ Subtype.ext (Fin.ext (by
              have hq := (Finset.mem_filter.mp q.2).2
              dsimp only; omega)) }
        simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
      have hunion : (cyclicPFA L_A hLA I_A).accepts + (cyclicPFA L_B hLB I_B).accepts =
          (cyclicPFA L_A hLA I_C).accepts := by
        rw [cyclicPFA_union_multiple hj_pos hLB I_A I_B]
        refine congrArg (fun S ↦ (cyclicPFA L_A hLA S).accepts) ?_
        ext q
        simp only [I_A, I_B, I_C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2⟩ | hlt)
          · by_cases hqn : q.val < n
            · left; rw [Nat.mod_eq_of_lt (by omega)]; exact hqn
            · right; omega
          · exact Or.inl hlt
        · rintro (hlt | ⟨h1, h2⟩)
          · exact Or.inr hlt
          · exact Or.inl ⟨by omega, h2⟩
      refine ⟨L_A, L_B, hLA, hLB, I_A, I_B, hminA, hminB, hcardA, hcardB, ?_⟩
      rw [hunion, asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]
    · -- Subcase `n ≤ d < j * n`: block `0` gets `[0, n + e)`, blocks `1..q-1` get `[0, n)`,
      -- block `q` gets `[0, r)` where `d = q * n + r`
      let q0 := d / n
      let r0 := d % n
      have hq0_pos : 1 ≤ q0 := Nat.div_pos (by omega) hn
      have hq0_lt : q0 < j := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using hd_lt)
      have hr0_lt : r0 < n := Nat.mod_lt d hn
      have hd_eq : q0 * n + r0 = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d n
      let I_A : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦
        (q.val < n + e) ∨
        (1 ≤ q.val / L_B ∧ q.val / L_B < q0 ∧ q.val % L_B < n) ∨
        (q.val / L_B = q0 ∧ q.val % L_B < r0)
      have hIA_mem : ∀ q : Fin L_A, q ∈ I_A ↔
          (q.val < n + e) ∨
          (1 ≤ q.val / L_B ∧ q.val / L_B < q0 ∧ q.val % L_B < n) ∨
          (q.val / L_B = q0 ∧ q.val % L_B < r0) := by
        intro q; simp [I_A]
      have hIA_sub_IC : ∀ q : Fin L_A, q ∈ I_A → q ∈ I_C := by
        intro q hq
        rw [hIA_mem] at hq
        rw [hIC_mem]
        rcases hq with h0 | ⟨_, _, hrem⟩ | ⟨_, hrem⟩
        · by_cases hqn : q.val < n
          · left; rw [Nat.mod_eq_of_lt (by omega)]; exact hqn
          · right; omega
        · exact Or.inl hrem
        · exact Or.inl (by omega)
      -- Unique run of `n + e` consecutive `1`s in `I_A` starts at `0` (same reason as `I_C`)
      have hminA : IsMinimalDFA (cyclicPFA L_A hLA I_A) := by
        refine cyclicPFA_isMinimal_of_unique_one_run hLA I_A (n + e) ⟨0, hLA⟩ ?_ ?_
        · intro r hr
          rw [hIA_mem, cyclicShift_val, zero_add, Nat.mod_eq_of_lt (by
            have : L_B ≤ L_A := Nat.le_mul_of_pos_left L_B hj_pos; omega)]
          exact Or.inl hr
        · intro q hq
          have hqC : ∀ r < n + e, cyclicShift hLA r q ∈ I_C :=
            fun r hr ↦ hIA_sub_IC _ (hq r hr)
          -- Reuse the fact that in `I_C`, `0` is the unique start of an `(n + e)`-run
          have hblk : q.val / L_B = 0 := by
            by_contra hne
            have hq_ge : L_B ≤ q.val := by
              have := Nat.div_add_mod q.val L_B
              have h1 : 1 ≤ q.val / L_B := Nat.pos_of_ne_zero hne
              have : L_B * 1 ≤ L_B * (q.val / L_B) := Nat.mul_le_mul_left L_B h1
              omega
            by_cases hrem : q.val % L_B < n
            · let r := n - q.val % L_B
              have hmem := (hIC_mem _).mp (hqC r (by omega))
              rw [cyclicShift_val] at hmem
              have hsum_lt : q.val + r < L_A := by
                have hqdiv : q.val / L_B < j := (Nat.div_lt_iff_lt_mul hLB).mpr q.isLt
                have hdiv_eq : L_B * (q.val / L_B) + q.val % L_B = q.val :=
                  Nat.div_add_mod q.val L_B
                have : L_B * (q.val / L_B + 1) ≤ L_A := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
                rw [Nat.mul_add, mul_one] at this
                omega
              rw [Nat.mod_eq_of_lt hsum_lt] at hmem
              have hmod_n : (q.val + r) % L_B = n := by
                have hdiv_eq : q.val + r = L_B * (q.val / L_B) + n := by
                  have := Nat.div_add_mod q.val L_B; omega
                rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_n] at hmem; omega
            · have hmem := (hIC_mem _).mp (hqC 0 (by omega))
              rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt] at hmem; omega
          have hq_ltB : q.val < L_B := by
            have := Nat.div_add_mod q.val L_B
            rw [hblk, mul_zero, zero_add] at this
            rw [← this]; exact Nat.mod_lt _ hLB
          ext
          by_contra hq0
          have hqpos : 0 < q.val := Nat.pos_of_ne_zero hq0
          by_cases hq_in : q.val < n + e
          · let r := n + e - q.val
            have hmem := (hIC_mem _).mp (hqC r (by omega))
            rw [cyclicShift_val] at hmem
            have hltLA : n + e < L_A := by omega
            have hsum : q.val + r = n + e := by omega
            rw [hsum, Nat.mod_eq_of_lt hltLA, Nat.mod_eq_of_lt (by omega : n + e < L_B)] at hmem
            omega
          · have hmem := (hIC_mem _).mp (hqC 0 (by omega))
            rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt q.isLt,
              Nat.mod_eq_of_lt hq_ltB] at hmem; omega
      have hcardA : I_A.card = m := by
        let A0 : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦ q.val < n + e
        let A1 : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦
          1 ≤ q.val / L_B ∧ q.val / L_B < q0 ∧ q.val % L_B < n
        let A2 : Finset (Fin L_A) := Finset.univ.filter fun q : Fin L_A ↦
          q.val / L_B = q0 ∧ q.val % L_B < r0
        have hIA_eq : I_A = (A0 ∪ A1) ∪ A2 := by
          ext q; simp only [I_A, A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; tauto
        have hd01 : Disjoint A0 A1 := by
          rw [Finset.disjoint_left]
          intro q h0 h1
          simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
          have : q.val / L_B = 0 := Nat.div_eq_of_lt (by omega)
          omega
        have hd012 : Disjoint (A0 ∪ A1) A2 := by
          rw [Finset.disjoint_left]
          intro q h01 h2
          simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and] at h01 h2
          rcases h01 with h0 | h1
          · have : q.val / L_B = 0 := Nat.div_eq_of_lt (by omega)
            omega
          · omega
        have hcardA0 : A0.card = n + e := by
          let eqv : Fin (n + e) ≃ { q : Fin L_A // q ∈ A0 } :=
            { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [A0]⟩
              invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
              left_inv := fun _ ↦ Fin.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
          simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
        have hcardA1 : A1.card = (q0 - 1) * n := by
          let eqv : Fin (q0 - 1) × Fin n ≃ { q : Fin L_A // q ∈ A1 } :=
            { toFun := fun ⟨b, r⟩ ↦ ⟨⟨(b.val + 1) * L_B + r.val, by
                have hle : b.val + 1 + 1 ≤ j := by have := b.isLt; omega
                have h1 : (b.val + 1 + 1) * L_B ≤ j * L_B := Nat.mul_le_mul_right L_B hle
                rw [Nat.add_mul, one_mul] at h1
                have hr := r.isLt
                change (b.val + 1) * L_B + r.val < j * L_B
                omega⟩, by
                simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
                have hdiv : ((b.val + 1) * L_B + r.val) / L_B = b.val + 1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
                have hmod : ((b.val + 1) * L_B + r.val) % L_B = r.val := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                rw [hdiv, hmod]
                exact ⟨by omega, by omega, r.isLt⟩⟩
              invFun := fun q ↦
                ⟨⟨q.1.val / L_B - 1, by
                  have hq := (Finset.mem_filter.mp q.2).2; omega⟩,
                 ⟨q.1.val % L_B, by
                  have hq := (Finset.mem_filter.mp q.2).2; exact hq.2.2⟩⟩
              left_inv := fun ⟨b, r⟩ ↦ by
                apply Prod.ext <;> apply Fin.ext
                · change ((b.val + 1) * L_B + r.val) / L_B - 1 = b.val
                  rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
                  omega
                · change ((b.val + 1) * L_B + r.val) % L_B = r.val
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              right_inv := fun q ↦ Subtype.ext (Fin.ext (by
                have hq := (Finset.mem_filter.mp q.2).2
                change (q.1.val / L_B - 1 + 1) * L_B + q.1.val % L_B = q.1.val
                rw [Nat.sub_add_cancel hq.1, Nat.mul_comm]
                exact Nat.div_add_mod q.1.val L_B)) }
          simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
            (Fintype.card_congr eqv).symm
        have hcardA2 : A2.card = r0 := by
          let eqv : Fin r0 ≃ { q : Fin L_A // q ∈ A2 } :=
            { toFun := fun i ↦ ⟨⟨q0 * L_B + i.val, by
                have h1 : (q0 + 1) * L_B ≤ j * L_B := Nat.mul_le_mul_right L_B hq0_lt
                rw [Nat.add_mul, one_mul] at h1
                have hi := i.isLt
                change q0 * L_B + i.val < j * L_B
                omega⟩, by
                simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]
                have hdiv : (q0 * L_B + i.val) / L_B = q0 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
                have hmod : (q0 * L_B + i.val) % L_B = i.val := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                rw [hdiv, hmod]
                exact ⟨rfl, i.isLt⟩⟩
              invFun := fun q ↦ ⟨q.1.val % L_B, (Finset.mem_filter.mp q.2).2.2⟩
              left_inv := fun i ↦ Fin.ext (by
                change (q0 * L_B + i.val) % L_B = i.val
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
              right_inv := fun q ↦ Subtype.ext (Fin.ext (by
                have hq := (Finset.mem_filter.mp q.2).2
                change q0 * L_B + q.1.val % L_B = q.1.val
                rw [← hq.1, Nat.mul_comm]
                exact Nat.div_add_mod q.1.val L_B)) }
          simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
        rw [hIA_eq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
          hcardA0, hcardA1, hcardA2]
        have hmul : (q0 - 1) * n + n = q0 * n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hq0_pos]
        omega
      have hunion : (cyclicPFA L_A hLA I_A).accepts + (cyclicPFA L_B hLB I_B).accepts =
          (cyclicPFA L_A hLA I_C).accepts := by
        rw [cyclicPFA_union_multiple hj_pos hLB I_A I_B]
        refine congrArg (fun S ↦ (cyclicPFA L_A hLA S).accepts) ?_
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hqA | hqB)
          · exact hIA_sub_IC q hqA
          · exact (hIC_mem q).mpr (Or.inl (by simpa [I_B] using hqB))
        · intro hqC
          rcases (hIC_mem q).mp hqC with hrem | ⟨_, hhi⟩
          · exact Or.inr (by simpa [I_B] using hrem)
          · exact Or.inl ((hIA_mem q).mpr (Or.inl hhi))
      refine ⟨L_A, L_B, hLA, hLB, I_A, I_B, hminA, hminB, hcardA, hcardB, ?_⟩
      rw [hunion, asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]

/-- **Lemma 8** (`lem:union-upper-range`, `main.tex:478-483`):
For `m ≥ n ≥ 1`, `i : ℕ`, and `α ∈ [max(in, m), in + m]`, there exist minimal unary PFAs `A` and
`B` with accepting state complexities `m` and `n` such that `asc(L(A) ∪ L(B)) = α`. -/
theorem lem_union_upper_range {m n i α : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hα : α ∈ Set.Icc (max (i * n) m) (i * n + m)) :
    ∃ (σA σB : Type) (_ : Finite σA) (_ : Finite σB) (A : DFA Unit σA) (B : DFA Unit σB),
      IsMinimalDFA A ∧ IsPermutationDFA A ∧ acceptCount A = m ∧
      IsMinimalDFA B ∧ IsPermutationDFA B ∧ acceptCount B = n ∧
      acceptingStateComplexity (A.accepts + B.accepts) = α := by
  have hαm : m ≤ α := le_trans (le_max_right _ _) hα.1
  obtain ⟨L_A, L_B, hLA, hLB, I_A, I_B, hminA, hminB, hcardA, hcardB, hasc⟩ :=
    exists_union_pfa_of_ge hn hnm hαm
  exact ⟨Fin L_A, Fin L_B, inferInstance, inferInstance,
    cyclicPFA L_A hLA I_A, cyclicPFA L_B hLB I_B,
    hminA, cyclicPFA_isPermutation L_A hLA I_A, by rw [cyclicPFA_acceptCount, hcardA],
    hminB, cyclicPFA_isPermutation L_B hLB I_B, by rw [cyclicPFA_acceptCount, hcardB],
    hasc⟩

/-- **Lemma 9** (`lem:union-upper-range-union`, `main.tex:488-491`):
For `m ≥ n ≥ 1`, `⋃_{i ∈ ℕ} [max(in, m), in + m] = ℕ_{≥ m}`. -/
theorem lem_union_upper_range_union {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (⋃ i ∈ posNat, Set.Icc (max (i * n) m) (i * n + m)) = posNatGe m := by
  ext α
  rw [Set.mem_iUnion₂, posNatGe_of_one_le (by omega)]
  constructor
  · rintro ⟨i, _, hα⟩
    exact le_trans (le_max_right _ _) hα.1
  · intro hα
    have hαm : m ≤ α := hα
    by_cases hle : α ≤ n + m
    · refine ⟨1, Set.mem_Ici.mpr le_rfl, ?_, by rw [one_mul]; exact hle⟩
      exact max_le (by omega) hαm
    · let i := (α - 1) / n
      have hi1 : 1 ≤ i := Nat.div_pos (by omega) hn
      have hin : i * n ≤ α - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (α - 1) n
      have hα_le : α ≤ i * n + n := by
        have h1 : i * n + (α - 1) % n = α - 1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (α - 1) n
        have h2 : (α - 1) % n < n := Nat.mod_lt _ hn
        omega
      refine ⟨i, hi1, max_le (by omega) hα, by omega⟩

/-- **Theorem 7** (`thm:union-upper-range`, `main.tex:468-471`):
For `m, n ≥ 1`, `ℕ_{≥ max(n, m)} ⊆ g^{asc,u}_{∪,PFA}(m, n)`. -/
theorem thm_union_upper_range {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    posNatGe (max n m) ⊆ gUnionPFAUnary m n := by
  wlog hnm : n ≤ m generalizing m n
  · rw [gUnionPFAUnary_comm, max_comm]
    exact this hn hm (by omega)
  rw [max_eq_right hnm, ← lem_union_upper_range_union hn hnm]
  rintro α hα
  rw [Set.mem_iUnion₂] at hα
  obtain ⟨i, _, hαI⟩ := hα
  obtain ⟨σA, σB, _, _, A, B, hminA, hpermA, hcardA, hminB, hpermB, hcardB, hasc⟩ :=
    lem_union_upper_range hn hnm hαI
  rw [mem_binaryOpRangePFAUnary]
  exact ⟨A.accepts, B.accepts,
    isPRegular_iff.mpr ⟨σA, inferInstance, A, hpermA, rfl⟩,
    isPRegular_iff.mpr ⟨σB, inferInstance, B, hpermB, rfl⟩,
    by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, hcardA],
    by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, hcardB],
    hasc⟩

/-- Helper: unique start of a zero-run of length `≥ 2` implies minimality of `cyclicPFA`. -/
private theorem cyclicPFA_isMinimal_of_unique_two_zero_start {j : ℕ} (hj : 0 < j)
    (I : Finset (Fin j)) (q₀ : Fin j)
    (hq₀ : cyclicShift hj (j - 1) q₀ ∈ I ∧ q₀ ∉ I ∧ cyclicShift hj 1 q₀ ∉ I)
    (huniq : ∀ q : Fin j,
      (cyclicShift hj (j - 1) q ∈ I ∧ q ∉ I ∧ cyclicShift hj 1 q ∉ I) → q = q₀) :
    IsMinimalDFA (cyclicPFA j hj I) := by
  let P : Fin j → Prop := fun q ↦
    cyclicShift hj (j - 1) q ∈ I ∧ q ∉ I ∧ cyclicShift hj 1 q ∉ I
  refine cyclicPFA_isMinimal_of_unique_feature hj I P q₀ hq₀ huniq ?_
  intro d hshift q ⟨h1, h2, h3⟩
  have hcomm : ∀ s, cyclicShift hj s (cyclicShift hj d q) =
      cyclicShift hj d (cyclicShift hj s q) := fun s ↦ by
    rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomm, ← hshift]; exact h1
  · rw [← hshift]; exact h2
  · rw [hcomm, ← hshift]; exact h3

/-- **Theorem 10** (`thm:union-lower-range`, `main.tex:498-502`):
For `m, n ≥ 1`, `[1, min(n, m)] ⊆ g^{asc,u}_{∪,PFA}(m, n)`. -/
theorem thm_union_lower_range {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.Icc 1 (min n m) ⊆ gUnionPFAUnary m n := by
  wlog hnm : n ≤ m generalizing m n
  · rw [gUnionPFAUnary_comm, min_comm]
    exact this hn hm (by omega)
  intro α hα
  have hα1 : 1 ≤ α := hα.1
  have hαn : α ≤ n := le_trans hα.2 (min_le_left n m)
  let r := m / α + 1
  have hr2 : 2 ≤ r := by
    have : 1 ≤ m / α := Nat.div_pos (by omega) hα1
    omega
  have hrα_gt : m < r * α := by
    have h1 : m / α * α + m % α = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m α
    have h2 : m % α < α := Nat.mod_lt m hα1
    have h3 : r * α = m / α * α + α := by rw [Nat.add_mul, one_mul]
    omega
  have hrα_le : r * α ≤ m + α := by
    have h1 : m / α * α ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m α
    have h3 : r * α = m / α * α + α := by rw [Nat.add_mul, one_mul]
    omega
  let x := r * α - m
  have hx1 : 1 ≤ x := by omega
  have hxα : x ≤ α := by omega
  let y := r * α - n
  have hy1 : 1 ≤ y := by omega
  have hy_le : y ≤ (r - 1) * α := by
    have : (r - 1) * α + α = r * α := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  let L0 := α + 1
  have hL0 : 0 < L0 := by omega
  let L := r * L0
  have hL : 0 < L := Nat.mul_pos (by omega) hL0
  let I0 : Finset (Fin L0) := Finset.univ.filter fun q : Fin L0 ↦ q.val < α
  have hmin0 : IsMinimalDFA (cyclicPFA L0 hL0 I0) :=
    cyclicPFA_isMinimal_of_block hL0 I0 α hα1 (by omega) (by intro q; simp [I0])
  have hcard0 : I0.card = α := by
    let eqv : Fin α ≃ { q : Fin L0 // q ∈ I0 } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I0]⟩
        invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  -- `I_A`: all elements of `S_C` with `x ≤ q.val` (omits `[0, x)` from block `0`)
  let I_A : Finset (Fin L) := Finset.univ.filter fun q : Fin L ↦ q.val % L0 < α ∧ x ≤ q.val
  -- `I_B`: omit the first `y = q0 * α + t0` elements of `S_C` in blocks `1 .. r - 1`
  let q0 := y / α
  let t0 := y % α
  have hy_eq : q0 * α + t0 = y := by rw [Nat.mul_comm]; exact Nat.div_add_mod y α
  have ht0_lt : t0 < α := Nat.mod_lt y hα1
  have hq0_le : q0 ≤ r - 1 := by
    have : q0 * α ≤ (r - 1) * α := by omega
    exact Nat.le_of_mul_le_mul_right this hα1
  let cut := (q0 + 1) * L0 + t0
  let I_B : Finset (Fin L) := Finset.univ.filter fun q : Fin L ↦
    q.val % L0 < α ∧ (q.val < L0 ∨ cut ≤ q.val)
  -- Helper for `pred` and `succ` in `Fin L`
  have hpred_val : ∀ q : Fin L, (cyclicShift hL (L - 1) q).val =
      if q.val = 0 then L - 1 else q.val - 1 := by
    intro q
    rw [cyclicShift_val]
    split_ifs with hq0
    · simp [hq0, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    · have : q.val + (L - 1) = (q.val - 1) + 1 * L := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hsucc_val : ∀ q : Fin L, (cyclicShift hL 1 q).val =
      if q.val + 1 = L then 0 else q.val + 1 := by
    intro q
    rw [cyclicShift_val]
    split_ifs with hqL
    · rw [hqL, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by have := q.isLt; omega)
  have hL_ge2 : 2 * L0 ≤ L := Nat.mul_le_mul_right L0 hr2
  have hL_mod : (L - 1) % L0 = α := by
    have h1 : L - 1 = (r - 1) * L0 + α := by
      have : (r - 1) * L0 + L0 = r * L0 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hL_m2_mod : (L - 2) % L0 = α - 1 := by
    have h1 : L - 2 = (r - 1) * L0 + (α - 1) := by
      have : (r - 1) * L0 + L0 = r * L0 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- Minimality of `A`: unique 2-zero-run start is `L - 1`
  have hminA : IsMinimalDFA (cyclicPFA L hL I_A) := by
    refine cyclicPFA_isMinimal_of_unique_two_zero_start hL I_A ⟨L - 1, by omega⟩ ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val]
        have hne0 : L - 1 ≠ 0 := by omega
        simp only [hne0, ite_false]
        have : L - 1 - 1 = L - 2 := by omega
        rw [this, hL_m2_mod]
        omega
      · simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and, hL_mod]; omega
      · simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and, hsucc_val]
        have : L - 1 + 1 = L := by omega
        simp [this]; omega
    · intro q ⟨hprev, hq, hnext⟩
      simp only [I_A, Finset.mem_filter, Finset.mem_univ, true_and] at hprev hq hnext
      ext
      change q.val = L - 1
      by_contra hne
      have hsucc : (cyclicShift hL 1 q).val = q.val + 1 := by
        have hqL : q.val + 1 ≠ L := by have := q.isLt; omega
        rw [hsucc_val]
        simp only [hqL, ite_false]
      rw [hsucc] at hnext
      by_cases hqx : q.val < x
      · by_cases hq0 : q.val = 0
        · rw [hpred_val] at hprev
          simp only [hq0, ite_true, hL_mod] at hprev
          omega
        · rw [hpred_val] at hprev
          simp only [hq0, ite_false] at hprev
          omega
      · have hqmod : q.val % L0 = α := by
          have := Nat.mod_lt q.val hL0; omega
        have hnext_mod : (q.val + 1) % L0 = 0 := by
          have hdiv := Nat.div_add_mod q.val L0
          have : q.val + 1 = L0 * (q.val / L0 + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_mod_right]
        apply hnext
        exact ⟨by omega, by omega⟩
  -- Minimality of `B`: unique 2-zero-run start is `α`
  have hminB : IsMinimalDFA (cyclicPFA L hL I_B) := by
    refine cyclicPFA_isMinimal_of_unique_two_zero_start hL I_B ⟨α, by omega⟩ ?_ ?_
    · refine ⟨?_, ?_, ?_⟩
      · simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val]
        have hne0 : α ≠ 0 := by omega
        simp only [hne0, ite_false, Nat.mod_eq_of_lt (by omega : α - 1 < L0)]
        exact ⟨by omega, Or.inl (by omega)⟩
      · simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.mod_eq_of_lt (by omega : α < L0)]
        omega
      · simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and, hsucc_val]
        have hneL : α + 1 ≠ L := by omega
        simp only [hneL, ite_false]
        have hcut_gt : α + 1 < cut := by
          have h1 : (q0 + 1) * L0 = q0 * L0 + L0 := by rw [Nat.add_mul, one_mul]
          by_cases hq0_0 : q0 = 0
          · have : 1 ≤ t0 := by
              rw [hq0_0, zero_mul, zero_add] at hy_eq
              omega
            change α + 1 < (q0 + 1) * L0 + t0
            omega
          · have hq0_pos : 1 ≤ q0 := Nat.pos_of_ne_zero hq0_0
            have : L0 ≤ q0 * L0 := Nat.le_mul_of_pos_left L0 hq0_pos
            change α + 1 < (q0 + 1) * L0 + t0
            omega
        omega
    · intro q ⟨hprev, hq, hnext⟩
      simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and] at hprev hq hnext
      ext
      change q.val = α
      by_contra hne
      by_cases hlt_cut : q.val < cut
      · by_cases hlt_L0 : q.val < L0
        · -- `q.val < L0 = α + 1` and `q.val ≠ α`, so `q.val < α`, hence `q ∈ I_B`
          exact hq ⟨by rw [Nat.mod_eq_of_lt hlt_L0]; omega, Or.inl hlt_L0⟩
        · -- `L0 ≤ q.val < cut`: check `q - 1`
          have hq0 : q.val ≠ 0 := by omega
          rw [hpred_val] at hprev
          simp only [hq0, ite_false] at hprev
          by_cases hqL0 : q.val = L0
          · rw [hqL0] at hprev
            have : L0 - 1 = α := by omega
            rw [this, Nat.mod_eq_of_lt (by omega : α < L0)] at hprev
            omega
          · omega
      · -- `cut ≤ q.val`
        have hqmod : q.val % L0 = α := by
          have := Nat.mod_lt q.val hL0; omega
        by_cases hqL : q.val + 1 = L
        · rw [hsucc_val] at hnext
          simp only [hqL, ite_true] at hnext
          apply hnext
          exact ⟨by rw [Nat.zero_mod]; exact hα1, Or.inl hL0⟩
        · rw [hsucc_val] at hnext
          simp only [hqL, ite_false] at hnext
          have hnext_mod : (q.val + 1) % L0 = 0 := by
            have hdiv := Nat.div_add_mod q.val L0
            have : q.val + 1 = L0 * (q.val / L0 + 1) := by rw [Nat.mul_add, mul_one]; omega
            rw [this, Nat.mul_mod_right]
          apply hnext
          exact ⟨by omega, Or.inr (by omega)⟩
  -- Cardinalities: `I_A.card = m` and `I_B.card = n`
  let S_C : Finset (Fin L) := Finset.univ.filter fun q : Fin L ↦ q.val % L0 < α
  have hcardSC : S_C.card = r * α := by
    let eqv : Fin r × Fin α ≃ { q : Fin L // q ∈ S_C } :=
      { toFun := fun ⟨b, i⟩ ↦ ⟨⟨b.val * L0 + i.val, by
          have h1 : (b.val + 1) * L0 ≤ r * L0 := Nat.mul_le_mul_right L0 b.isLt
          rw [Nat.add_mul, one_mul] at h1
          have hi := i.isLt
          change b.val * L0 + i.val < r * L0
          omega⟩, by
          simp only [S_C, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact i.isLt⟩
        invFun := fun q ↦ ⟨⟨q.1.val / L0, (Nat.div_lt_iff_lt_mul hL0).mpr q.1.isLt⟩,
          ⟨q.1.val % L0, (Finset.mem_filter.mp q.2).2⟩⟩
        left_inv := fun ⟨b, i⟩ ↦ by
          apply Prod.ext <;> apply Fin.ext
          · change (b.val * L0 + i.val) / L0 = b.val
            rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
          · change (b.val * L0 + i.val) % L0 = i.val
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        right_inv := fun q ↦ Subtype.ext (Fin.ext (by
          change q.1.val / L0 * L0 + q.1.val % L0 = q.1.val
          rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val L0)) }
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_congr eqv).symm
  have hcardA : I_A.card = m := by
    let M_A : Finset (Fin L) := Finset.univ.filter fun q : Fin L ↦ q.val < x
    have hdisj : Disjoint I_A M_A := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [I_A, M_A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : I_A ∪ M_A = S_C := by
      ext q
      simp only [I_A, M_A, S_C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · rw [Nat.mod_eq_of_lt (by omega : q.val < L0)]; omega
      · intro h1
        by_cases hx : x ≤ q.val
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr (by omega)
    have hcardMA : M_A.card = x := by
      let eqv : Fin x ≃ { q : Fin L // q ∈ M_A } :=
        { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [M_A]⟩
          invFun := fun q ↦ ⟨q.1.val, (Finset.mem_filter.mp q.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcardSC, hcardMA] at hsum
    omega
  have hcardB : I_B.card = n := by
    let M_B : Finset (Fin L) := Finset.univ.filter fun q : Fin L ↦
      q.val % L0 < α ∧ L0 ≤ q.val ∧ q.val < cut
    have hdisj : Disjoint I_B M_B := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [I_B, M_B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : I_B ∪ M_B = S_C := by
      ext q
      simp only [I_B, M_B, S_C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _, _⟩) <;> exact h1
      · intro h1
        by_cases h : q.val < L0 ∨ cut ≤ q.val
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
    have hcardMB : M_B.card = y := by
      let eqv : Fin y ≃ { q : Fin L // q ∈ M_B } :=
        { toFun := fun i ↦
            ⟨⟨(i.val / α + 1) * L0 + i.val % α, by
              have hi_div : i.val / α < r - 1 := by
                by_contra hge
                have h1 : (r - 1) * α ≤ i.val / α * α := Nat.mul_le_mul_right α (by omega)
                have h2 : i.val / α * α ≤ i.val := by
                  rw [Nat.mul_comm]; exact Nat.mul_div_le i.val α
                omega
              have hrem : i.val % α < α := Nat.mod_lt i.val hα1
              have h1 : (i.val / α + 1 + 1) * L0 ≤ r * L0 := Nat.mul_le_mul_right L0 (by omega)
              rw [Nat.add_mul, one_mul] at h1
              change (i.val / α + 1) * L0 + i.val % α < r * L0
              omega⟩, by
              simp only [M_B, Finset.mem_filter, Finset.mem_univ, true_and]
              have hrem : i.val % α < α := Nat.mod_lt i.val hα1
              have hmod : ((i.val / α + 1) * L0 + i.val % α) % L0 = i.val % α := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              refine ⟨by omega, ?_, ?_⟩
              · have h1 : L0 ≤ (i.val / α + 1) * L0 :=
                  Nat.le_mul_of_pos_left L0 (Nat.succ_pos _)
                omega
              · have hi_le : i.val / α ≤ q0 := Nat.div_le_div_right (le_of_lt i.isLt)
                rcases eq_or_lt_of_le hi_le with hdiv_eq | hdiv_lt
                · have hdiv_i : i.val / α * α + i.val % α = i.val := by
                    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val α
                  rw [hdiv_eq] at hdiv_i ⊢
                  dsimp [cut]
                  omega
                · have h1 : (i.val / α + 1) * L0 + L0 ≤ (q0 + 1) * L0 := by
                    have hle : i.val / α + 1 + 1 ≤ q0 + 1 := by omega
                    have h2 : (i.val / α + 1 + 1) * L0 ≤ (q0 + 1) * L0 :=
                      Nat.mul_le_mul_right L0 hle
                    rw [Nat.add_mul, one_mul] at h2
                    exact h2
                  dsimp [cut]
                  omega⟩
          invFun := fun q ↦
            ⟨(q.1.val / L0 - 1) * α + q.1.val % L0, by
              have hq := (Finset.mem_filter.mp q.2).2
              have hdiv_ge : 1 ≤ q.1.val / L0 := Nat.div_pos hq.2.1 hL0
              have hdiv_eq : q.1.val / L0 * L0 + q.1.val % L0 = q.1.val := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod q.1.val L0
              have hdiv_le : q.1.val / L0 ≤ q0 + 1 := by
                by_contra hgt
                have h2 : (q0 + 1 + 1) * L0 ≤ q.1.val / L0 * L0 :=
                  Nat.mul_le_mul_right L0 (by omega)
                rw [Nat.add_mul, one_mul] at h2
                dsimp [cut] at hq
                omega
              rcases eq_or_lt_of_le hdiv_le with hEq | hLt
              · rw [hEq] at hdiv_eq ⊢
                dsimp [cut] at hq
                have : (q0 + 1 - 1) * α = q0 * α := by simp
                omega
              · have : (q.1.val / L0 - 1) + 1 ≤ q0 := by omega
                have h1 : (q.1.val / L0 - 1) * α + α ≤ q0 * α := by
                  rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right α this
                omega⟩
          left_inv := fun i ↦ Fin.ext (by
            have hrem : i.val % α < α := Nat.mod_lt i.val hα1
            have hremL0 : i.val % α < L0 := lt_trans hrem (Nat.lt_succ_self α)
            have hdiv : ((i.val / α + 1) * L0 + i.val % α) / L0 = i.val / α + 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt hremL0, add_zero]
            have hmod : ((i.val / α + 1) * L0 + i.val % α) % L0 = i.val % α := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hremL0]
            change (((i.val / α + 1) * L0 + i.val % α) / L0 - 1) * α +
              ((i.val / α + 1) * L0 + i.val % α) % L0 = i.val
            rw [hdiv, hmod, Nat.add_sub_cancel, Nat.mul_comm]
            exact Nat.div_add_mod i.val α)
          right_inv := fun q ↦ Subtype.ext (Fin.ext (by
            have hq := (Finset.mem_filter.mp q.2).2
            have hdiv_ge : 1 ≤ q.1.val / L0 := Nat.div_pos hq.2.1 hL0
            have h1 : ((q.1.val / L0 - 1) * α + q.1.val % L0) / α = q.1.val / L0 - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hα1, Nat.div_eq_of_lt hq.1, add_zero]
            have h2 : ((q.1.val / L0 - 1) * α + q.1.val % L0) % α = q.1.val % L0 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq.1]
            change (((q.1.val / L0 - 1) * α + q.1.val % L0) / α + 1) * L0 +
              ((q.1.val / L0 - 1) * α + q.1.val % L0) % α = q.1.val
            rw [h1, h2, Nat.sub_add_cancel hdiv_ge, Nat.mul_comm]
            exact Nat.div_add_mod q.1.val L0)) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcardSC, hcardMB] at hsum
    omega
  -- Union of `A` and `B` equals `cyclicPFA L0 hL0 I0`
  have hunion : (cyclicPFA L hL I_A).accepts + (cyclicPFA L hL I_B).accepts =
      (cyclicPFA L0 hL0 I0).accepts := by
    ext w
    rw [Language.mem_add, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [I_A, I_B, I0, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : w.length % L % L0 = w.length % L0 := Nat.mod_mul_left_mod w.length r L0
    rw [hmod]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : w.length % L < L0
      · exact Or.inr ⟨h, Or.inl hlt⟩
      · exact Or.inl ⟨h, by omega⟩
  rw [mem_binaryOpRangePFAUnary]
  refine ⟨(cyclicPFA L hL I_A).accepts, (cyclicPFA L hL I_B).accepts,
    cyclicPFA_accepts_isPRegular L hL I_A, cyclicPFA_accepts_isPRegular L hL I_B,
    by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
    by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
    ?_⟩
  rw [hunion, asc_eq_acceptCount_of_isMinimal hmin0 rfl, cyclicPFA_acceptCount, hcard0]


end Papers.arxiv_2208_14731
