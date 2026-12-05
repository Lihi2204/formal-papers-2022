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
import Mathlib.Tactic.WLOG
import Papers.arxiv_2208_14731.Foundations
import Papers.arxiv_2208_14731.UnionRange

/-!
# Union Operation on Permutation Automata: Middle Range and Complete Characterization

Formalization of `thm:union-mid-range` and `cor:union` from Section 3.3 of Christian Rauch and
Markus Holzer, "On the Accepting State Complexity of Operations on Permutation Automata"
(`arXiv:2208.14731`, DOI: `10.4204/EPTCS.367.12`).

## Main results

* `thm_union_mid_range`: **Theorem 11** (`main.tex:513-517`).
* `cor_union_swapped_disproof` and `cor_union`: disproof of the transposed zero-branch typo in
  `cor:union` (`main.tex:529-530`) and the sharp characterization of `gUnionUnary` /
  `gUnionPFAUnary`.
-/

public section

namespace Papers.arxiv_2208_14731

/-- **Theorem 11** (`thm:union-mid-range`, `main.tex:513-517`):
For `m, n ≥ 1`, `[min(n, m) + 1, max(n, m) - 1] ⊆ g^{asc,u}_{∪,PFA}(m, n)`. -/
theorem thm_union_mid_range {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.Icc (min n m + 1) (max n m - 1) ⊆ gUnionPFAUnary m n := by
  wlog hnm : n ≤ m generalizing m n
  · rw [gUnionPFAUnary_comm, min_comm, max_comm]
    exact this hn hm (by omega)
  intro α hα
  rw [min_eq_left hnm, max_eq_right hnm, Set.mem_Icc] at hα
  have hn_lt_α : n < α := by omega
  have hα_lt_m : α < m := by omega
  -- Set `q = (α - 1) / n ≥ 1`, `e = α - q * n ∈ [1, n]`, `r = m / α + 1 ≥ 2`, `d = m - r * e`
  let q := (α - 1) / n
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hn
  have hqn_lt : q * n < α := by
    have : q * n ≤ α - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (α - 1) n
    omega
  have hα_le_qn : α ≤ q * n + n := by
    have h1 : q * n + (α - 1) % n = α - 1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (α - 1) n
    have h2 : (α - 1) % n < n := Nat.mod_lt _ hn
    omega
  let e := α - q * n
  have he1 : 1 ≤ e := by omega
  have hen : e ≤ n := by omega
  have h2e_le_α : 2 * e ≤ α := by
    have : 1 * n ≤ q * n := Nat.mul_le_mul_right n hq1
    omega
  let c := m / α
  have hc1 : 1 ≤ c := Nat.div_pos (by omega) (by omega)
  let r := c + 1
  have hr2 : 2 ≤ r := by omega
  have hre_lt_m : r * e < m := by
    have hcm : c * α ≤ m := by rw [Nat.mul_comm]; exact Nat.mul_div_le m α
    rcases eq_or_lt_of_le hc1 with hc_eq | hc2
    · have : c = 1 := hc_eq.symm
      have : r * e = 2 * e := by dsimp [r]; rw [this]
      omega
    · have : r * e < 2 * c * e := by
        have : r < 2 * c := by omega
        exact Nat.mul_lt_mul_of_pos_right this he1
      have : 2 * c * e = c * (2 * e) := by ring
      have : c * (2 * e) ≤ c * α := Nat.mul_le_mul_left c h2e_le_α
      omega
  have hm_lt_rα : m < r * α := by
    have h1 : c * α + m % α = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m α
    have h2 : m % α < α := Nat.mod_lt m (by omega)
    have h3 : r * α = c * α + α := by rw [Nat.add_mul, one_mul]
    omega
  let d := m - r * e
  have hd1 : 1 ≤ d := by omega
  have hd_lt : d < r * q * n := by
    have h1 : r * α = r * q * n + r * e := by
      calc
        r * α = r * (q * n + e) := by congr 1; omega
        _ = r * (q * n) + r * e := Nat.mul_add r (q * n) e
        _ = r * q * n + r * e := by rw [Nat.mul_assoc]
    omega
  -- Block parameters: `k = 2 * (n + e) + 2`, `L_B = n + k`, `L0 = q * L_B`, `L_A = r * L0`
  let k := 2 * (n + e) + 2
  let L_B := n + k
  have hLB : 0 < L_B := by omega
  let L0 := q * L_B
  have hL0 : 0 < L0 := Nat.mul_pos hq1 hLB
  let L_A := r * L0
  have hLA : 0 < L_A := Nat.mul_pos (by omega) hL0
  have hL_A_eq : L_A = (r * q) * L_B := (Nat.mul_assoc r q L_B).symm
  have hmodLA_B : ∀ a : ℕ, (a % L_A) % L_B = a % L_B := fun a ↦ by
    rw [hL_A_eq]; exact Nat.mod_mul_left_mod a (r * q) L_B
  -- Automaton `B`: `cyclicPFA L_B hLB [0, n)`
  let I_B : Finset (Fin L_B) := Finset.univ.filter fun x : Fin L_B ↦ x.val < n
  have hminB : IsMinimalDFA (cyclicPFA L_B hLB I_B) :=
    cyclicPFA_isMinimal_of_block hLB I_B n hn (by omega) (by intro x; simp [I_B])
  have hcardB : I_B.card = n := by
    let eqv : Fin n ≃ { x : Fin L_B // x ∈ I_B } :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [I_B]⟩
        invFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
  have hmul_add_lt : ∀ {a b c d : ℕ}, a < d → c < b → a * b + c < d * b := by
    intro a b c d had hcb
    have h1 : (a + 1) * b ≤ d * b := Nat.mul_le_mul_right b had
    rw [Nat.add_mul, one_mul] at h1
    omega
  -- Automaton `C`: period `L0 = q * L_B`, accepting `x % L_B < n ∨ (n ≤ x ∧ x < n + e)`
  let I_C : Finset (Fin L0) := Finset.univ.filter fun x : Fin L0 ↦
    x.val % L_B < n ∨ (n ≤ x.val ∧ x.val < n + e)
  have hminC : IsMinimalDFA (cyclicPFA L0 hL0 I_C) := by
    refine cyclicPFA_isMinimal_of_unique_one_run hL0 I_C (n + e) ⟨0, hL0⟩ ?_ ?_
    · intro s hs
      simp only [I_C, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val, zero_add]
      have hlt0 : s < L0 := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
      have hmod0 : s % L0 = s := Nat.mod_eq_of_lt hlt0
      rw [hmod0]
      by_cases hsn : s < n
      · left; rw [Nat.mod_eq_of_lt (by omega)]; exact hsn
      · right; omega
    · intro x hx
      have hblk : x.val / L_B = 0 := by
        by_contra hne
        have hx_ge : L_B ≤ x.val := by
          have := Nat.div_add_mod x.val L_B
          have h1 : 1 ≤ x.val / L_B := Nat.pos_of_ne_zero hne
          have : L_B * 1 ≤ L_B * (x.val / L_B) := Nat.mul_le_mul_left L_B h1
          omega
        by_cases hrem : x.val % L_B < n
        · let s := n - x.val % L_B
          have hmem := (Finset.mem_filter.mp (hx s (by omega))).2
          rw [cyclicShift_val] at hmem
          have hsum_lt : x.val + s < L0 := by
            have hxdiv : x.val / L_B < q := (Nat.div_lt_iff_lt_mul hLB).mpr x.isLt
            have hdiv_eq : L_B * (x.val / L_B) + x.val % L_B = x.val := Nat.div_add_mod x.val L_B
            have : L_B * (x.val / L_B + 1) ≤ L0 := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
            rw [Nat.mul_add, mul_one] at this; omega
          rw [Nat.mod_eq_of_lt hsum_lt] at hmem
          have hmod_n : (x.val + s) % L_B = n := by
            have : x.val + s = L_B * (x.val / L_B) + n := by
              have := Nat.div_add_mod x.val L_B; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_n] at hmem; omega
        · have hmem := (Finset.mem_filter.mp (hx 0 (by omega))).2
          rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt x.isLt] at hmem; omega
      have hx_ltB : x.val < L_B := by
        have := Nat.div_add_mod x.val L_B
        rw [hblk, mul_zero, zero_add] at this
        rw [← this]; exact Nat.mod_lt _ hLB
      ext
      by_contra hx0
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero hx0
      by_cases hxin : x.val < n + e
      · let s := n + e - x.val
        have hmem := (Finset.mem_filter.mp (hx s (by omega))).2
        rw [cyclicShift_val] at hmem
        have hltL0 : n + e < L0 := by
          have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
        have hsum : x.val + s = n + e := by omega
        rw [hsum, Nat.mod_eq_of_lt hltL0, Nat.mod_eq_of_lt (by omega : n + e < L_B)] at hmem
        omega
      · have hmem := (Finset.mem_filter.mp (hx 0 (by omega))).2
        rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt x.isLt,
          Nat.mod_eq_of_lt hx_ltB] at hmem; omega
  have hcardC : I_C.card = α := by
    let S1 : Finset (Fin L0) := Finset.univ.filter fun x : Fin L0 ↦ x.val % L_B < n
    let S2 : Finset (Fin L0) := Finset.univ.filter fun x : Fin L0 ↦ n ≤ x.val ∧ x.val < n + e
    have hIC_eq : I_C = S1 ∪ S2 := by ext x; simp [I_C, S1, S2]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [Nat.mod_eq_of_lt (by omega : x.val < L_B)] at h1; omega
    have hcardS1 : S1.card = q * n := by
      let eqv : Fin q × Fin n ≃ { x : Fin L0 // x ∈ S1 } :=
        { toFun := fun ⟨b, i⟩ ↦ ⟨⟨b.val * L_B + i.val,
            hmul_add_lt b.isLt (by have := i.isLt; omega)⟩, by
            simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact i.isLt⟩
          invFun := fun x ↦ ⟨⟨x.1.val / L_B, (Nat.div_lt_iff_lt_mul hLB).mpr x.1.isLt⟩,
            ⟨x.1.val % L_B, (Finset.mem_filter.mp x.2).2⟩⟩
          left_inv := fun ⟨b, i⟩ ↦ by
            apply Prod.ext <;> apply Fin.ext
            · change (b.val * L_B + i.val) / L_B = b.val
              rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
            · change (b.val * L_B + i.val) % L_B = i.val
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          right_inv := fun x ↦ Subtype.ext (Fin.ext (by
            change x.1.val / L_B * L_B + x.1.val % L_B = x.1.val
            rw [Nat.mul_comm]; exact Nat.div_add_mod x.1.val L_B)) }
      simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
        (Fintype.card_congr eqv).symm
    have hcardS2 : S2.card = e := by
      let eqv : Fin e ≃ { x : Fin L0 // x ∈ S2 } :=
        { toFun := fun i ↦ ⟨⟨n + i.val, by
            have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega⟩, by simp [S2]⟩
          invFun := fun x ↦ ⟨x.1.val - n, by have := (Finset.mem_filter.mp x.2).2; omega⟩
          left_inv := fun _ ↦ Fin.ext (by simp)
          right_inv := fun x ↦ Subtype.ext (Fin.ext (by
            have := (Finset.mem_filter.mp x.2).2; dsimp only; omega)) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    rw [hIC_eq, Finset.card_union_of_disjoint hdisj, hcardS1, hcardS2]; omega
  -- Helper: any `I_A ⊆ Fin L_A` of size `m` with `E ⊆ I_A ⊆ E ∪ S_B` whose `cyclicPFA` is minimal
  -- gives `α ∈ gUnionPFAUnary m n`.
  let E_set : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦
    n ≤ x.val % L0 ∧ x.val % L0 < n + e
  let S_B_set : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦ x.val % L_B < n
  have hE_disj_SB : Disjoint E_set S_B_set := by
    rw [Finset.disjoint_left]
    intro x hE hSB
    simp only [E_set, S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hE hSB
    have hmod : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
    rw [← hmod, Nat.mod_eq_of_lt (by omega : x.val % L0 < L_B)] at hSB
    omega
  have hcardE : E_set.card = r * e := by
    let eqv : Fin r × Fin e ≃ { x : Fin L_A // x ∈ E_set } :=
      { toFun := fun ⟨s, i⟩ ↦ ⟨⟨s.val * L0 + (n + i.val), by
          have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
          exact hmul_add_lt s.isLt (by have := i.isLt; omega)⟩, by
          simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and]
          have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega⟩
        invFun := fun x ↦ ⟨⟨x.1.val / L0, (Nat.div_lt_iff_lt_mul hL0).mpr x.1.isLt⟩,
          ⟨x.1.val % L0 - n, by have := (Finset.mem_filter.mp x.2).2; omega⟩⟩
        left_inv := fun ⟨s, i⟩ ↦ by
          have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
          apply Prod.ext <;> apply Fin.ext
          · change (s.val * L0 + (n + i.val)) / L0 = s.val
            rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
          · change (s.val * L0 + (n + i.val)) % L0 - n = i.val
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have hx := (Finset.mem_filter.mp x.2).2
          change x.1.val / L0 * L0 + (n + (x.1.val % L0 - n)) = x.1.val
          have : n + (x.1.val % L0 - n) = x.1.val % L0 := by omega
          rw [this, Nat.mul_comm]; exact Nat.div_add_mod x.1.val L0)) }
    simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_congr eqv).symm
  have hfinish : ∀ D : Finset (Fin L_A), D ⊆ S_B_set → D.card = d →
      IsMinimalDFA (cyclicPFA L_A hLA (E_set ∪ D)) → α ∈ gUnionPFAUnary m n := by
    intro D hDsub hDcard hminA
    have hdisj : Disjoint E_set D := Disjoint.mono_right hDsub hE_disj_SB
    have hcardA : (E_set ∪ D).card = m := by
      rw [Finset.card_union_of_disjoint hdisj, hcardE, hDcard]; omega
    have hunion : (cyclicPFA L_A hLA (E_set ∪ D)).accepts + (cyclicPFA L_B hLB I_B).accepts =
        (cyclicPFA L0 hL0 I_C).accepts := by
      ext w
      rw [Language.mem_add, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
      simp only [Finset.mem_union, E_set, I_B, I_C, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod0 : (w.length % L_A) % L0 = w.length % L0 := Nat.mod_mul_left_mod w.length r L0
      have hmodB : (w.length % L_A) % L_B = w.length % L_B := by
        rw [hL_A_eq]; exact Nat.mod_mul_left_mod w.length (r * q) L_B
      have hmod0B : (w.length % L0) % L_B = w.length % L_B := Nat.mod_mul_left_mod w.length q L_B
      rw [hmod0, hmod0B]
      constructor
      · rintro ((hE | hD) | hB)
        · exact Or.inr hE
        · have hSB := hDsub hD
          simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hSB
          rw [hmodB] at hSB
          exact Or.inl hSB
        · exact Or.inl hB
      · rintro (hB | hE)
        · exact Or.inr hB
        · exact Or.inl (Or.inl hE)
    rw [mem_binaryOpRangePFAUnary]
    refine ⟨(cyclicPFA L_A hLA (E_set ∪ D)).accepts, (cyclicPFA L_B hLB I_B).accepts,
      cyclicPFA_accepts_isPRegular L_A hLA (E_set ∪ D),
      cyclicPFA_accepts_isPRegular L_B hLB I_B,
      by rw [asc_eq_acceptCount_of_isMinimal hminA rfl, cyclicPFA_acceptCount, hcardA],
      by rw [asc_eq_acceptCount_of_isMinimal hminB rfl, cyclicPFA_acceptCount, hcardB],
      ?_⟩
    rw [hunion, asc_eq_acceptCount_of_isMinimal hminC rfl, cyclicPFA_acceptCount, hcardC]
  -- Now construct `D ⊆ S_B_set` of cardinality `d` in three clean cases!
  -- Helper: any element `x ∈ E_set ∪ D` (with `D ⊆ S_B_set`) has `x % L_B < n + e`.
  have hmem_rem : ∀ D : Finset (Fin L_A), D ⊆ S_B_set →
      ∀ x : Fin L_A, x ∈ E_set ∪ D → x.val % L_B < n + e := by
    intro D hDsub x hx
    rcases Finset.mem_union.mp hx with hE | hD
    · simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      have hmod : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
      rw [← hmod, Nat.mod_eq_of_lt (by omega : x.val % L0 < L_B)]; omega
    · have hSB := hDsub hD
      simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hSB; omega
  have hshift0_eq : ∀ x : Fin L_A, cyclicShift hLA 0 x = x := fun x ↦
    Fin.ext (by rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt x.isLt])
  -- Case 1: `d ≤ n`: put `[n - d, n)` in subblock `0` (unique run of `d + e` ones at `n - d`)
  by_cases hd_le_n : d ≤ n
  · let D : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦ n - d ≤ x.val ∧ x.val < n
    have hDsub : D ⊆ S_B_set := by
      intro x hx
      simp only [D, S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Nat.mod_eq_of_lt (by omega)]; exact hx.2
    have hDcard : D.card = d := by
      let eqv : Fin d ≃ { x : Fin L_A // x ∈ D } :=
        { toFun := fun i ↦ ⟨⟨(n - d) + i.val, by
            have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
            have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega)
            omega⟩, by simp [D]; omega⟩
          invFun := fun x ↦ ⟨x.1.val - (n - d), by have := (Finset.mem_filter.mp x.2).2; omega⟩
          left_inv := fun _ ↦ Fin.ext (by dsimp only; omega)
          right_inv := fun x ↦ Subtype.ext (Fin.ext (by
            have := (Finset.mem_filter.mp x.2).2; dsimp only; omega)) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    refine hfinish D hDsub hDcard ?_
    refine cyclicPFA_isMinimal_of_unique_one_run hLA (E_set ∪ D) (d + e) ⟨n - d, by
      have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
      have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega⟩ ?_ ?_
    · intro s hs
      have hltLA : n + e ≤ L_A := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
        have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega
      have hltL0 : n + e ≤ L0 := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
      rw [Finset.mem_union]
      by_cases hsn : (n - d) + s < n
      · right
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left
        simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
        have hmA : (n - d + s) % L_A = n - d + s := Nat.mod_eq_of_lt (by omega)
        rw [hmA, Nat.mod_eq_of_lt (by omega)]; omega
    · intro x hx
      -- Elements of `E_set ∪ D` outside block `0` lie in `E_set` (`x % L0 ∈ [n, n + e)`).
      have hlt_L0 : x.val < L0 := by
        by_contra hge
        have h0 := hx 0 (by omega)
        rw [hshift0_eq] at h0
        have hxE : x ∈ E_set := by
          rcases Finset.mem_union.mp h0 with hE | hD
          · exact hE
          · exfalso
            have := (Finset.mem_filter.mp hD).2
            have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
        have hx_rem := (Finset.mem_filter.mp hxE).2
        let s := n + e - x.val % L0
        have hs_lt : s < d + e := by omega
        have hbad := hx s hs_lt
        have hbad_lt := hmem_rem D hDsub _ hbad
        rw [cyclicShift_val] at hbad_lt
        have hmodB : ((x.val + s) % L_A) % L_B = n + e := by
          have h1 : ((x.val + s) % L_A) % L0 = (x.val + s) % L0 :=
            Nat.mod_mul_left_mod (x.val + s) r L0
          have h2 : (x.val + s) % L0 = n + e := by
            have hsL0 : s % L0 = s := Nat.mod_eq_of_lt (by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)
            rw [Nat.add_mod, hsL0]
            have : x.val % L0 + s = n + e := by omega
            rw [this, Nat.mod_eq_of_lt (by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)]
          have h3 : ((x.val + s) % L_A) % L_B = (((x.val + s) % L_A) % L0) % L_B :=
            (Nat.mod_mul_left_mod _ q L_B).symm
          rw [h3, h1, h2, Nat.mod_eq_of_lt (by omega)]
        omega
      -- Now `x.val < L0`
      have h0 := hx 0 (by omega)
      rw [hshift0_eq] at h0
      have hbounds : n - d ≤ x.val ∧ x.val < n + e := by
        rcases Finset.mem_union.mp h0 with hE | hD
        · have := (Finset.mem_filter.mp hE).2
          rw [Nat.mod_eq_of_lt hlt_L0] at this; omega
        · have := (Finset.mem_filter.mp hD).2; omega
      ext
      change x.val = n - d
      by_contra hne
      let s := n + e - x.val
      have hs_lt : s < d + e := by omega
      have hbad := hx s hs_lt
      have hbad_lt := hmem_rem D hDsub _ hbad
      rw [cyclicShift_val] at hbad_lt
      have hsum : x.val + s = n + e := by omega
      have hltLA : n + e < L_A := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
        have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega
      rw [hsum, Nat.mod_eq_of_lt hltLA, Nat.mod_eq_of_lt (by omega : n + e < L_B)] at hbad_lt
      omega
  -- Now `n < d < r * q * n`
  have hd_gt_n : n < d := by omega
  -- Case 2: `d ≤ n + r * (q - 1) * n`: put `[0, n)` in subblock `0` (creating unique run of length
  -- `n + e` at `0`), and place `d - n` elements in non-multiples-of-`q` subblocks
  by_cases hd_mid : d ≤ n + r * (q - 1) * n
  · -- Enumerate the `r * (q - 1)` non-`0`-mod-`q` subblocks via `(s, b)` with `s < r`, `1 ≤ b < q`
    have hq2 : 2 ≤ q := by
      by_contra hq1'
      have hqeq : q = 1 := by omega
      rw [hqeq] at hd_mid; simp at hd_mid; omega
    let rem := d - n
    have hrem_le : rem ≤ r * (q - 1) * n := by omega
    -- Choose the first `rem` elements from `(Fin r × Fin (q - 1)) × Fin n`
    let nonZeroMap : Fin (r * (q - 1) * n) → Fin L_A := fun idx ↦
      let blk := idx.val / n
      let off := idx.val % n
      let s := blk / (q - 1)
      let b := blk % (q - 1) + 1
      ⟨s * L0 + b * L_B + off, by
        have hblk_lt : blk < r * (q - 1) := (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt
        have hs_lt : s < r := (Nat.div_lt_iff_lt_mul (by omega : 0 < q - 1)).mpr hblk_lt
        have hb_lt : b < q := by have := Nat.mod_lt blk (by omega : 0 < q - 1); omega
        have hoff_lt : off < n := Nat.mod_lt idx.val hn
        have h1 : b * L_B + off < L0 := hmul_add_lt hb_lt (by omega)
        have h2 : s * L0 + (b * L_B + off) < L_A := hmul_add_lt hs_lt h1
        omega⟩
    have hnz_inj : Function.Injective nonZeroMap := by
      intro i₁ i₂ h
      have hval := congrArg Fin.val h
      dsimp only [nonZeroMap] at hval
      have hlt_blk : ∀ i : Fin (r * (q - 1) * n),
          ((i.val / n) % (q - 1) + 1) * L_B + i.val % n < L0 := by
        intro i
        have hb_lt : (i.val / n) % (q - 1) + 1 < q := by
          have := Nat.mod_lt (i.val / n) (by omega : 0 < q - 1); omega
        have hoff_lt : i.val % n < n := Nat.mod_lt i.val hn
        exact hmul_add_lt hb_lt (by omega)
      have hs_eq : (i₁.val / n) / (q - 1) = (i₂.val / n) / (q - 1) := by
        have h1 := congrArg (· / L0) hval
        have hdiv : ∀ i : Fin (r * (q - 1) * n),
            ((i.val / n) / (q - 1) * L0 + (((i.val / n) % (q - 1) + 1) * L_B + i.val % n)) / L0 =
              (i.val / n) / (q - 1) := by
          intro i
          rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (hlt_blk i), add_zero]
        simpa only [Nat.add_assoc, hdiv] using h1
      have hrest_eq : ((i₁.val / n) % (q - 1) + 1) * L_B + i₁.val % n =
          ((i₂.val / n) % (q - 1) + 1) * L_B + i₂.val % n := by
        have := congrArg (· % L0) hval
        have hmod : ∀ i : Fin (r * (q - 1) * n),
            ((i.val / n) / (q - 1) * L0 + (((i.val / n) % (q - 1) + 1) * L_B + i.val % n)) % L0 =
              ((i.val / n) % (q - 1) + 1) * L_B + i.val % n := by
          intro i
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt_blk i)]
        simpa only [Nat.add_assoc, hmod] using this
      have hb_eq : (i₁.val / n) % (q - 1) = (i₂.val / n) % (q - 1) := by
        have h1 := congrArg (· / L_B) hrest_eq
        have hdiv : ∀ i : Fin (r * (q - 1) * n),
            (((i.val / n) % (q - 1) + 1) * L_B + i.val % n) / L_B =
              (i.val / n) % (q - 1) + 1 := by
          intro i
          have : i.val % n < L_B := lt_trans (Nat.mod_lt i.val hn) (by omega)
          rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt this, add_zero]
        rw [hdiv i₁, hdiv i₂] at h1; omega
      have hoff_eq : i₁.val % n = i₂.val % n := by
        have h1 := congrArg (· % L_B) hrest_eq
        have hmod : ∀ i : Fin (r * (q - 1) * n),
            (((i.val / n) % (q - 1) + 1) * L_B + i.val % n) % L_B = i.val % n := by
          intro i
          have : i.val % n < L_B := lt_trans (Nat.mod_lt i.val hn) (by omega)
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
        rw [hmod i₁, hmod i₂] at h1; exact h1
      have hblk_eq : i₁.val / n = i₂.val / n := by
        rw [← Nat.div_add_mod (i₁.val / n) (q - 1), ← Nat.div_add_mod (i₂.val / n) (q - 1),
          hs_eq, hb_eq]
      exact Fin.ext (by
        rw [← Nat.div_add_mod i₁.val n, ← Nat.div_add_mod i₂.val n, hblk_eq, hoff_eq])
    let D0 : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦ x.val < n
    let D1 : Finset (Fin L_A) :=
      (Finset.univ.filter fun i : Fin (r * (q - 1) * n) ↦ i.val < rem).map ⟨nonZeroMap, hnz_inj⟩
    let D := D0 ∪ D1
    have hD1_prop : ∀ x ∈ D1, L_B ≤ x.val % L0 ∧ x.val % L_B < n := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      dsimp only [Function.Embedding.coeFn_mk, nonZeroMap]
      have hb_lt : (i.val / n) % (q - 1) + 1 < q := by
        have := Nat.mod_lt (i.val / n) (by omega : 0 < q - 1); omega
      have hoff_lt : i.val % n < n := Nat.mod_lt i.val hn
      have hlt_L0 : ((i.val / n) % (q - 1) + 1) * L_B + i.val % n < L0 :=
        hmul_add_lt hb_lt (by omega)
      have hmod0 : ((i.val / n) / (q - 1) * L0 +
          (((i.val / n) % (q - 1) + 1) * L_B + i.val % n)) % L0 =
          ((i.val / n) % (q - 1) + 1) * L_B + i.val % n := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_L0]
      have hmodB : (((i.val / n) / (q - 1) * L0 +
          (((i.val / n) % (q - 1) + 1) * L_B + i.val % n)) % L0) % L_B = i.val % n := by
        rw [hmod0, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hmodB' : ((i.val / n) / (q - 1) * L0 +
          (((i.val / n) % (q - 1) + 1) * L_B + i.val % n)) % L_B = i.val % n := by
        rw [← Nat.mod_mul_left_mod _ q L_B]; exact hmodB
      rw [Nat.add_assoc, hmod0, hmodB']
      have hgeB : L_B ≤ ((i.val / n) % (q - 1) + 1) * L_B :=
        Nat.le_mul_of_pos_left L_B (Nat.succ_pos _)
      exact ⟨by omega, hoff_lt⟩
    have hDsub : D ⊆ S_B_set := by
      intro x hx
      rcases Finset.mem_union.mp hx with h0 | h1
      · simp only [D0, S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at h0 ⊢
        rw [Nat.mod_eq_of_lt (by omega)]; exact h0
      · simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hD1_prop x h1).2
    have hdisj01 : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have hx0 : x.val < n := (Finset.mem_filter.mp h0).2
      have hx1 := (hD1_prop x h1).1
      have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
      rw [Nat.mod_eq_of_lt (by omega : x.val < L0)] at hx1
      omega
    have hcardD0 : D0.card = n := by
      let eqv : Fin n ≃ { x : Fin L_A // x ∈ D0 } :=
        { toFun := fun i ↦ ⟨⟨i.val, by
            have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
            have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega⟩, by simp [D0]⟩
          invFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
    have hcardD1 : D1.card = rem := by
      rw [Finset.card_map]
      let eqv : Fin rem ≃ { i : Fin (r * (q - 1) * n) // i.val < rem } :=
        { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
          invFun := fun i ↦ ⟨i.1.val, i.2⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      have hcard := (Fintype.card_congr eqv).symm
      rw [Fintype.card_fin, Fintype.card_subtype] at hcard
      exact hcard
    have hDcard : D.card = d := by
      rw [Finset.card_union_of_disjoint hdisj01, hcardD0, hcardD1]; omega
    refine hfinish D hDsub hDcard ?_
    -- Unique run of `n + e` consecutive ones in `E_set ∪ D` starts at `0`!
    refine cyclicPFA_isMinimal_of_unique_one_run hLA (E_set ∪ D) (n + e) ⟨0, hLA⟩ ?_ ?_
    · intro s hs
      have hltLA : n + e ≤ L_A := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
        have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega
      have hltL0 : n + e ≤ L0 := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
      rw [Finset.mem_union]
      by_cases hsn : s < n
      · right; apply Finset.mem_union_left
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]; exact hsn
      · left
        simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val, zero_add]
        have hmA : s % L_A = s := Nat.mod_eq_of_lt (by omega)
        rw [hmA, Nat.mod_eq_of_lt (by omega)]; omega
    · intro x hx
      -- Show `x.val < L_B` first: in other `L_B`-subblocks only `D1` or `E_set` appears.
      have hx_ltB : x.val < L_B := by
        by_contra hge
        have h0 := hx 0 (by omega)
        rw [hshift0_eq] at h0
        rcases Finset.mem_union.mp h0 with hE | hD
        · -- `x ∈ E_set`: `x % L0 ∈ [n, n + e)`, so shift `s = n + e - x % L0` hits `n + e`.
          have hxE := (Finset.mem_filter.mp hE).2
          let s := n + e - x.val % L0
          have hbad_lt := hmem_rem D hDsub _ (hx s (by omega))
          rw [cyclicShift_val] at hbad_lt
          have hmodB : ((x.val + s) % L_A) % L_B = n + e := by
            have h1 : ((x.val + s) % L_A) % L0 = (x.val + s) % L0 :=
              Nat.mod_mul_left_mod (x.val + s) r L0
            have h2 : (x.val + s) % L0 = n + e := by
              have hsL0 : s % L0 = s := Nat.mod_eq_of_lt (by
                have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)
              rw [Nat.add_mod, hsL0]
              have : x.val % L0 + s = n + e := by omega
              rw [this, Nat.mod_eq_of_lt (by
                have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)]
            rw [← Nat.mod_mul_left_mod _ q L_B, h1, h2, Nat.mod_eq_of_lt (by omega)]
          omega
        · -- `x ∈ D`: since `x.val ≥ L_B > n`, `x ∈ D1`, so `L_B ≤ x % L0` and `x % L_B < n`
          have hx1 : x ∈ D1 := by
            rcases Finset.mem_union.mp hD with h0' | h1'
            · exfalso; have := (Finset.mem_filter.mp h0').2; omega
            · exact h1'
          have ⟨hxL0, hxB⟩ := hD1_prop x hx1
          let s := n - x.val % L_B
          have hs_lt : s < n + e := by omega
          have hbad := hx s hs_lt
          -- At `y = cyclicShift hLA s x`, `y % L_B = n` and `y % L0 ≥ L_B` (`∉ E_set ∪ S_B_set`).
          have hmodB : ((x.val + s) % L_A) % L_B = n := by
            rw [hmodLA_B, Nat.add_mod, Nat.mod_eq_of_lt (by omega : s < L_B)]
            have : x.val % L_B + s = n := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hmod0 : L_B ≤ ((x.val + s) % L_A) % L0 := by
            rw [Nat.mod_mul_left_mod]
            have hx_rem : x.val % L0 < L0 := Nat.mod_lt x.val hL0
            have hx_bdiv : (x.val % L0) / L_B < q := (Nat.div_lt_iff_lt_mul hLB).mpr hx_rem
            have hdiv_eq : L_B * ((x.val % L0) / L_B) + (x.val % L0) % L_B = x.val % L0 :=
              Nat.div_add_mod (x.val % L0) L_B
            have hrem_eq : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
            have hsum_lt : x.val % L0 + s < L0 := by
              have : L_B * ((x.val % L0) / L_B + 1) ≤ L0 := by
                rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
              rw [Nat.mul_add, mul_one] at this; omega
            have hsL0 : s % L0 = s := Nat.mod_eq_of_lt (by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)
            rw [Nat.add_mod, hsL0, Nat.mod_eq_of_lt hsum_lt]
            omega
          rcases Finset.mem_union.mp hbad with hE' | hD'
          · have := (Finset.mem_filter.mp hE').2
            rw [cyclicShift_val] at this; omega
          · have := hDsub hD'
            simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and,
              cyclicShift_val] at this
            omega
      -- Now `x.val < L_B`, prove `x.val = 0`
      ext
      by_contra hx0
      have hxpos : 0 < x.val := Nat.pos_of_ne_zero hx0
      by_cases hxin : x.val < n + e
      · let s := n + e - x.val
        have hbad_lt := hmem_rem D hDsub _ (hx s (by omega))
        rw [cyclicShift_val] at hbad_lt
        have hsum : x.val + s = n + e := by omega
        have hltLA : n + e < L_A := by
          have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
          have : L0 ≤ L_A := Nat.le_mul_of_pos_left L0 (by omega); omega
        rw [hsum, Nat.mod_eq_of_lt hltLA, Nat.mod_eq_of_lt (by omega : n + e < L_B)] at hbad_lt
        omega
      · have hbad_lt := hmem_rem D hDsub _ (hx 0 (by omega))
        rw [cyclicShift_val, add_zero, Nat.mod_eq_of_lt x.isLt,
          Nat.mod_eq_of_lt hx_ltB] at hbad_lt
        omega
  -- Case 3: `d > n + r * (q - 1) * n`: let `u = r * q * n - d ∈ [1, (r - 1) * n - 1]`,
  -- write `u = t * n + v` (`0 ≤ t ≤ r - 2`, `0 ≤ v < n`), omit blocks `1..t` and `[n - v, n)` of
  -- block `t + 1` (superblocks `s * L0`)!
  · let u := r * q * n - d
    have hu1 : 1 ≤ u := by omega
    have hu_lt : u < (r - 1) * n := by
      have h1 : r * q * n - (n + r * (q - 1) * n) = (r - 1) * n := by
        have hqsub : r * q * n = r * (q - 1) * n + r * n := by
          calc
            r * q * n = r * ((q - 1) + 1) * n := by rw [Nat.sub_add_cancel hq1]
            _ = (r * (q - 1) + r) * n := by rw [Nat.mul_add, mul_one]
            _ = r * (q - 1) * n + r * n := Nat.add_mul _ _ _
        have hrsub : r * n = (r - 1) * n + n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      omega
    let t := u / n
    let v := u % n
    have hu_eq : t * n + v = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u n
    have hv_lt : v < n := Nat.mod_lt u hn
    have ht_lt : t < r - 1 := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using hu_lt)
    -- Omitted set `O ⊆ S_B_set`:
    -- superblocks `1 ≤ s ≤ t`, offset `0 ≤ i < n` (in subblock `0` of superblock `s`),
    -- plus superblock `s = t + 1`, offset `n - v ≤ i < n`!
    let O_set : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦
      (1 ≤ x.val / L0 ∧ x.val / L0 ≤ t ∧ x.val % L0 < n) ∨
      (x.val / L0 = t + 1 ∧ n - v ≤ x.val % L0 ∧ x.val % L0 < n)
    have hOsub : O_set ⊆ S_B_set := by
      intro x hx
      simp only [O_set, S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hmod : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
      rcases hx with ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩ <;>
        · rw [← hmod, Nat.mod_eq_of_lt (by omega : x.val % L0 < L_B)]; exact hlt
    have hcardSB : S_B_set.card = r * q * n := by
      let eqv : Fin (r * q) × Fin n ≃ { x : Fin L_A // x ∈ S_B_set } :=
        { toFun := fun ⟨b, i⟩ ↦ ⟨⟨b.val * L_B + i.val, by
            rw [hL_A_eq]; exact hmul_add_lt b.isLt (by have := i.isLt; omega)⟩, by
            simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact i.isLt⟩
          invFun := fun x ↦
            ⟨⟨x.1.val / L_B, (Nat.div_lt_iff_lt_mul hLB).mpr (by rw [← hL_A_eq]; exact x.1.isLt)⟩,
             ⟨x.1.val % L_B, (Finset.mem_filter.mp x.2).2⟩⟩
          left_inv := fun ⟨b, i⟩ ↦ by
            apply Prod.ext <;> apply Fin.ext
            · change (b.val * L_B + i.val) / L_B = b.val
              rw [Nat.mul_comm, Nat.mul_add_div hLB, Nat.div_eq_of_lt (by omega), add_zero]
            · change (b.val * L_B + i.val) % L_B = i.val
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          right_inv := fun x ↦ Subtype.ext (Fin.ext (by
            change x.1.val / L_B * L_B + x.1.val % L_B = x.1.val
            rw [Nat.mul_comm]; exact Nat.div_add_mod x.1.val L_B)) }
      simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
        (Fintype.card_congr eqv).symm
    have hcardO : O_set.card = u := by
      let O1 : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦
        1 ≤ x.val / L0 ∧ x.val / L0 ≤ t ∧ x.val % L0 < n
      let O2 : Finset (Fin L_A) := Finset.univ.filter fun x : Fin L_A ↦
        x.val / L0 = t + 1 ∧ n - v ≤ x.val % L0 ∧ x.val % L0 < n
      have hOeq : O_set = O1 ∪ O2 := by ext x; simp [O_set, O1, O2]
      have hdisjO : Disjoint O1 O2 := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [O1, O2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hcardO1 : O1.card = t * n := by
        let eqv : Fin t × Fin n ≃ { x : Fin L_A // x ∈ O1 } :=
          { toFun := fun ⟨s, i⟩ ↦ ⟨⟨(s.val + 1) * L0 + i.val, by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              exact hmul_add_lt (by omega : s.val + 1 < r) (by have := i.isLt; omega)⟩, by
              simp only [O1, Finset.mem_filter, Finset.mem_univ, true_and]
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              have hdiv : ((s.val + 1) * L0 + i.val) / L0 = s.val + 1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
              have hmod : ((s.val + 1) * L0 + i.val) % L0 = i.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hdiv, hmod]; exact ⟨by omega, by omega, i.isLt⟩⟩
            invFun := fun x ↦
              ⟨⟨x.1.val / L0 - 1, by have := (Finset.mem_filter.mp x.2).2; omega⟩,
               ⟨x.1.val % L0, (Finset.mem_filter.mp x.2).2.2.2⟩⟩
            left_inv := fun ⟨s, i⟩ ↦ by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              apply Prod.ext <;> apply Fin.ext
              · change ((s.val + 1) * L0 + i.val) / L0 - 1 = s.val
                rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
                omega
              · change ((s.val + 1) * L0 + i.val) % L0 = i.val
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            right_inv := fun x ↦ Subtype.ext (Fin.ext (by
              have hx := (Finset.mem_filter.mp x.2).2
              change (x.1.val / L0 - 1 + 1) * L0 + x.1.val % L0 = x.1.val
              rw [Nat.sub_add_cancel hx.1, Nat.mul_comm]; exact Nat.div_add_mod x.1.val L0)) }
        simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
          (Fintype.card_congr eqv).symm
      have hcardO2 : O2.card = v := by
        let eqv : Fin v ≃ { x : Fin L_A // x ∈ O2 } :=
          { toFun := fun i ↦ ⟨⟨(t + 1) * L0 + (n - v + i.val), by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              exact hmul_add_lt (by omega : t + 1 < r) (by have := i.isLt; omega)⟩, by
              simp only [O2, Finset.mem_filter, Finset.mem_univ, true_and]
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              have hdiv : ((t + 1) * L0 + (n - v + i.val)) / L0 = t + 1 := by
                rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
              have hmod : ((t + 1) * L0 + (n - v + i.val)) % L0 = n - v + i.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hdiv, hmod]; omega⟩
            invFun := fun x ↦ ⟨x.1.val % L0 - (n - v), by
              have := (Finset.mem_filter.mp x.2).2; omega⟩
            left_inv := fun i ↦ Fin.ext (by
              have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1
              change ((t + 1) * L0 + (n - v + i.val)) % L0 - (n - v) = i.val
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega)
            right_inv := fun x ↦ Subtype.ext (Fin.ext (by
              have hx := (Finset.mem_filter.mp x.2).2
              change (t + 1) * L0 + (n - v + (x.1.val % L0 - (n - v))) = x.1.val
              have h1 : n - v + (x.1.val % L0 - (n - v)) = x.1.val % L0 := by omega
              rw [h1, ← hx.1, Nat.mul_comm]; exact Nat.div_add_mod x.1.val L0)) }
        simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr eqv).symm
      rw [hOeq, Finset.card_union_of_disjoint hdisjO, hcardO1, hcardO2, hu_eq]
    let D := S_B_set \ O_set
    have hDsub : D ⊆ S_B_set := Finset.sdiff_subset
    have hDcard : D.card = d := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hOsub, hcardSB, hcardO]; omega
    refine hfinish D hDsub hDcard ?_
    by_cases hv0 : v = 0
    · -- Subcase `v = 0` (`1 ≤ t ≤ r - 2`): unique position starting a run of `n + e` ones whose
      -- `+ L0` shift does NOT start a run of `n + e` ones is `0`!
      have ht1 : 1 ≤ t := by
        rw [hv0, add_zero] at hu_eq
        have htne : t ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hu_eq; omega
        exact Nat.pos_of_ne_zero htne
      let Run : Fin L_A → Prop := fun x ↦ ∀ s < n + e, cyclicShift hLA s x ∈ E_set ∪ D
      have hRun_iff : ∀ x : Fin L_A, Run x ↔
          x.val % L0 = 0 ∧ (x.val / L0 = 0 ∨ t + 1 ≤ x.val / L0) := by
        intro x
        constructor
        · intro hrun
          -- Show `x % L0 = 0` first
          have hx_mod0 : x.val % L0 = 0 := by
            by_contra hne
            have h0 := hrun 0 (by omega)
            rw [hshift0_eq] at h0
            have hlt_ne := hmem_rem D hDsub x h0
            by_cases hx_in0 : x.val % L0 < L_B
            · -- `0 < x % L0 < L_B`
              have hx_lt_ne : x.val % L0 < n + e := by
                have : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
                rw [← this, Nat.mod_eq_of_lt hx_in0] at hlt_ne; exact hlt_ne
              let s := n + e - x.val % L0
              have hbad := hmem_rem D hDsub _ (hrun s (by omega))
              rw [cyclicShift_val] at hbad
              have hmodB : ((x.val + s) % L_A) % L_B = n + e := by
                have h1 : ((x.val + s) % L_A) % L0 = (x.val + s) % L0 :=
                  Nat.mod_mul_left_mod _ r L0
                have h2 : (x.val + s) % L0 = n + e := by
                  have hsL0 : s % L0 = s := Nat.mod_eq_of_lt (by
                    have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)
                  rw [Nat.add_mod, hsL0]
                  have : x.val % L0 + s = n + e := by omega
                  rw [this, Nat.mod_eq_of_lt (by
                    have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)]
                rw [← Nat.mod_mul_left_mod _ q L_B, h1, h2, Nat.mod_eq_of_lt (by omega)]
              omega
            · -- `L_B ≤ x % L0`: then `x ∉ E_set`, so `x ∈ D ⊆ S_B_set`, so `x % L_B < n`
              have hxB : x.val % L_B < n := by
                rcases Finset.mem_union.mp h0 with hE | hD
                · exfalso; have := (Finset.mem_filter.mp hE).2; omega
                · have := hDsub hD
                  simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at this
                  exact this
              let s := n - x.val % L_B
              have hbad := hrun s (by omega)
              have hmodB : ((x.val + s) % L_A) % L_B = n := by
                rw [hmodLA_B, Nat.add_mod, Nat.mod_eq_of_lt (by omega : s < L_B)]
                have : x.val % L_B + s = n := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              have hmod0 : L_B ≤ ((x.val + s) % L_A) % L0 := by
                rw [Nat.mod_mul_left_mod]
                have hx_rem : x.val % L0 < L0 := Nat.mod_lt x.val hL0
                have hx_bdiv : (x.val % L0) / L_B < q := (Nat.div_lt_iff_lt_mul hLB).mpr hx_rem
                have hdiv_eq : L_B * ((x.val % L0) / L_B) + (x.val % L0) % L_B = x.val % L0 :=
                  Nat.div_add_mod (x.val % L0) L_B
                have hrem_eq : (x.val % L0) % L_B = x.val % L_B :=
                  Nat.mod_mul_left_mod x.val q L_B
                have hsum_lt : x.val % L0 + s < L0 := by
                  have : L_B * ((x.val % L0) / L_B + 1) ≤ L0 := by
                    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
                  rw [Nat.mul_add, mul_one] at this; omega
                have hsL0 : s % L0 = s := Nat.mod_eq_of_lt (by
                  have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega)
                rw [Nat.add_mod, hsL0, Nat.mod_eq_of_lt hsum_lt]
                omega
              rcases Finset.mem_union.mp hbad with hE' | hD'
              · have := (Finset.mem_filter.mp hE').2
                rw [cyclicShift_val] at this; omega
              · have := hDsub hD'
                simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and,
                  cyclicShift_val] at this; omega
          refine ⟨hx_mod0, ?_⟩
          by_contra hmid
          have h0 := hrun 0 (by omega)
          rw [hshift0_eq] at h0
          rcases Finset.mem_union.mp h0 with hE | hD
          · have := (Finset.mem_filter.mp hE).2; omega
          · have hnotO := (Finset.mem_sdiff.mp hD).2
            apply hnotO
            simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and]
            left
            exact ⟨Nat.pos_of_ne_zero (fun h0 ↦ hmid (Or.inl h0)), by omega, by omega⟩
        · rintro ⟨hx0, hxdiv⟩ s hs
          have hltL0 : n + e ≤ L0 := by
            have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
          have hdiv_eq : x.val = (x.val / L0) * L0 := by
            have := Nat.div_add_mod x.val L0; rw [hx0, add_zero, Nat.mul_comm] at this
            exact this.symm
          have hsum_lt : x.val + s < L_A := by
            have hlt : x.val / L0 < r := (Nat.div_lt_iff_lt_mul hL0).mpr x.isLt
            rw [hdiv_eq]
            exact hmul_add_lt hlt (by omega)
          have hshift_div : ((x.val + s) % L_A) / L0 = x.val / L0 := by
            rw [Nat.mod_eq_of_lt hsum_lt]
            conv_lhs => rw [hdiv_eq]
            rw [Nat.mul_comm (x.val / L0) L0, Nat.mul_add_div hL0,
              Nat.div_eq_of_lt (by omega : s < L0), add_zero]
          have hshift_mod : ((x.val + s) % L_A) % L0 = s := by
            rw [Nat.mod_eq_of_lt hsum_lt]
            conv_lhs => rw [hdiv_eq]
            rw [Nat.mul_comm (x.val / L0) L0, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : s < L0)]
          rw [Finset.mem_union]
          by_cases hsn : s < n
          · right
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val]
              rw [← Nat.mod_mul_left_mod _ q L_B, hshift_mod, Nat.mod_eq_of_lt (by omega)]
              exact hsn
            · simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val,
                hshift_div, hshift_mod, hv0]
              omega
          · left
            simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, cyclicShift_val,
              hshift_mod]
            omega
      let P : Fin L_A → Prop := fun x ↦ Run x ∧ ¬ Run (cyclicShift hLA L0 x)
      refine cyclicPFA_isMinimal_of_unique_feature hLA (E_set ∪ D) P ⟨0, hLA⟩ ?_ ?_ ?_
      · refine ⟨(hRun_iff _).mpr ⟨by simp, Or.inl (by simp)⟩, ?_⟩
        rw [hRun_iff]
        have hlt : L0 < L_A := by
          have : 2 * L0 ≤ r * L0 := Nat.mul_le_mul_right L0 hr2; omega
        simp only [cyclicShift_val, zero_add, Nat.mod_eq_of_lt hlt, Nat.div_self hL0]
        omega
      · intro x ⟨h1, h2⟩
        rw [hRun_iff] at h1 h2
        have hdiv_lt : x.val / L0 < r := (Nat.div_lt_iff_lt_mul hL0).mpr x.isLt
        have hshift_div : (cyclicShift hLA L0 x).val / L0 = (x.val / L0 + 1) % r := by
          rw [cyclicShift_val]
          have hx_eq : x.val = (x.val / L0) * L0 := by
            have := Nat.div_add_mod x.val L0; rw [h1.1, add_zero, Nat.mul_comm] at this
            exact this.symm
          by_cases hlast : x.val / L0 + 1 = r
          · have hsumL : x.val + L0 = L_A := by
              rw [hx_eq, ← Nat.add_one_mul, hlast]
            rw [hsumL, Nat.mod_self, hlast, Nat.mod_self, Nat.zero_div]
          · have hlt : x.val + L0 < L_A := by
              have : (x.val / L0 + 1) * L0 < r * L0 :=
                Nat.mul_lt_mul_of_pos_right (by omega) hL0
              rw [Nat.add_one_mul] at this; omega
            rw [Nat.mod_eq_of_lt hlt]
            conv_lhs => rw [hx_eq]
            rw [← Nat.add_one_mul, Nat.mul_div_cancel _ hL0, Nat.mod_eq_of_lt (by omega)]
        have hshift_mod : (cyclicShift hLA L0 x).val % L0 = 0 := by
          rw [cyclicShift_val, Nat.mod_mul_left_mod, Nat.add_mod, h1.1, Nat.mod_self, add_zero,
            Nat.zero_mod]
        rw [hshift_mod, hshift_div] at h2
        have hx0 : x.val / L0 = 0 := by
          rcases h1.2 with h0 | hge
          · exact h0
          · exfalso
            apply h2
            refine ⟨rfl, ?_⟩
            by_cases hlast : x.val / L0 + 1 = r
            · rw [hlast, Nat.mod_self]; exact Or.inl rfl
            · rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (by omega)
        ext
        have := Nat.div_add_mod x.val L0
        rw [hx0, h1.1, mul_zero, add_zero] at this
        exact this.symm
      · intro s hshift x ⟨h1, h2⟩
        have hrun_inv : ∀ y : Fin L_A, Run y ↔ Run (cyclicShift hLA s y) := by
          intro y
          constructor
          · intro hy j' hj'
            have hcomm : cyclicShift hLA j' (cyclicShift hLA s y) =
                cyclicShift hLA s (cyclicShift hLA j' y) := by
              rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
            rw [hcomm, ← hshift]; exact hy j' hj'
          · intro hy j' hj'
            have hcomm : cyclicShift hLA j' (cyclicShift hLA s y) =
                cyclicShift hLA s (cyclicShift hLA j' y) := by
              rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
            rw [hshift, ← hcomm]; exact hy j' hj'
        refine ⟨(hrun_inv x).mp h1, ?_⟩
        have hcomm : cyclicShift hLA L0 (cyclicShift hLA s x) =
            cyclicShift hLA s (cyclicShift hLA L0 x) := by
          rw [cyclicShift_add, cyclicShift_add, Nat.add_comm]
        rw [hcomm, ← hrun_inv]
        exact h2
    · -- Subcase `1 ≤ v < n`: unique bounded zero-run of length `v` starts at
      -- `q₀ = (t + 1) * L0 + (n - v)`!
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv0
      have hlt_L0 : n + e < L0 := by
        have : L_B ≤ L0 := Nat.le_mul_of_pos_left L_B hq1; omega
      let q0_fin : Fin L_A := ⟨(t + 1) * L0 + (n - v),
        hmul_add_lt (by omega : t + 1 < r) (by omega)⟩
      refine cyclicPFA_isMinimal_of_unique_bounded_zero_run hLA (E_set ∪ D) v q0_fin ?_ ?_
      · -- Verify `q0_fin` is a bounded zero-run of length `v`
        have hdiv_q0 : q0_fin.val / L0 = t + 1 := by
          change ((t + 1) * L0 + (n - v)) / L0 = t + 1
          rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod_q0 : q0_fin.val % L0 = n - v := by
          change ((t + 1) * L0 + (n - v)) % L0 = n - v
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, ?_, ?_⟩
        · -- Predecessor `(t + 1) * L0 + (n - v - 1) ∈ D`
          have hpos : 0 < q0_fin.val := by
            have : L0 ≤ (t + 1) * L0 := Nat.le_mul_of_pos_left L0 (Nat.succ_pos _)
            change 0 < (t + 1) * L0 + (n - v); omega
          have hpred : (cyclicShift hLA (L_A - 1) q0_fin).val = (t + 1) * L0 + (n - v - 1) := by
            rw [cyclicShift_val]
            have : q0_fin.val + (L_A - 1) = ((t + 1) * L0 + (n - v - 1)) + 1 * L_A := by
              change (t + 1) * L0 + (n - v) + (L_A - 1) = _; omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt
              (hmul_add_lt (by omega : t + 1 < r) (by omega))]
          apply Finset.mem_union_right
          rw [Finset.mem_sdiff]
          have hdiv' : ((t + 1) * L0 + (n - v - 1)) / L0 = t + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
          have hmod' : ((t + 1) * L0 + (n - v - 1)) % L0 = n - v - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          refine ⟨?_, ?_⟩
          · simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred]
            rw [← Nat.mod_mul_left_mod _ q L_B, hmod', Nat.mod_eq_of_lt (by omega)]; omega
          · simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred, hdiv', hmod']
            omega
        · -- Every `s < v` gives `(t + 1) * L0 + (n - v + s) ∈ O_set` (and `∉ E_set`)
          intro s hs
          have hval_s : (cyclicShift hLA s q0_fin).val = (t + 1) * L0 + (n - v + s) := by
            rw [cyclicShift_val]
            have hlt : (t + 1) * L0 + (n - v + s) < L_A :=
              hmul_add_lt (by omega : t + 1 < r) (by omega)
            have : q0_fin.val + s = (t + 1) * L0 + (n - v + s) := by
              change (t + 1) * L0 + (n - v) + s = _; omega
            rw [this, Nat.mod_eq_of_lt hlt]
          have hdiv' : ((t + 1) * L0 + (n - v + s)) / L0 = t + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega), add_zero]
          have hmod' : ((t + 1) * L0 + (n - v + s)) % L0 = n - v + s := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          intro hmem
          rcases Finset.mem_union.mp hmem with hE | hD
          · simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, hval_s, hmod'] at hE
            omega
          · have hnotO := (Finset.mem_sdiff.mp hD).2
            apply hnotO
            simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and, hval_s, hdiv', hmod']
            right; omega
        · -- `(t + 1) * L0 + n ∈ E_set`
          have hval_v : (cyclicShift hLA v q0_fin).val = (t + 1) * L0 + n := by
            rw [cyclicShift_val]
            have hlt : (t + 1) * L0 + n < L_A :=
              hmul_add_lt (by omega : t + 1 < r) (by omega)
            have : q0_fin.val + v = (t + 1) * L0 + n := by
              change (t + 1) * L0 + (n - v) + v = _; omega
            rw [this, Nat.mod_eq_of_lt hlt]
          have hmod' : ((t + 1) * L0 + n) % L0 = n := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          apply Finset.mem_union_left
          simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, hval_v, hmod']
          omega
      · -- Uniqueness: any `x` with `pred x ∈ E ∪ D`, `x ∉ E ∪ D`, and `shift v x ∈ E ∪ D`
        -- MUST equal `q0_fin`!
        intro x ⟨hprev, hzeros, hnext⟩
        have hx_not : x ∉ E_set ∪ D := by
          have h0 := hzeros 0 hv1
          rwa [hshift0_eq] at h0
        have hprev_rem : (cyclicShift hLA (L_A - 1) x).val % L_B < n + e :=
          hmem_rem D hDsub _ hprev
        have hnext_rem : (cyclicShift hLA v x).val % L_B < n + e :=
          hmem_rem D hDsub _ hnext
        -- Show `x.val % L_B < n + e`: if `x.val % L_B ≥ n + e`, then `hprev_rem` forces
        -- `x.val % L_B = n + e`, so `(x + v) % L_B = n + e + v ≥ n + e`, contradicting `hnext_rem`.
        have hx_rem_lt : x.val % L_B < n + e := by
          by_contra hge
          have hltB : x.val % L_B < L_B := Nat.mod_lt x.val hLB
          have hprev_mod : (cyclicShift hLA (L_A - 1) x).val % L_B = x.val % L_B - 1 := by
            rw [cyclicShift_val, hmodLA_B]
            have hLA_B : L_B ∣ L_A := ⟨r * q, by rw [hL_A_eq, Nat.mul_comm]⟩
            have h1 : x.val + (L_A - 1) = (x.val - 1) + L_A := by
              have hx_pos : 1 ≤ x.val := by
                have := Nat.div_add_mod x.val L_B; omega
              omega
            by_cases hx_pos : 1 ≤ x.val
            · have h2 : (x.val + (L_A - 1)) % L_B = (x.val - 1) % L_B := by
                rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hLA_B, add_zero, Nat.mod_mod]
              rw [h2]
              have hdiv := Nat.div_add_mod x.val L_B
              have h3 : x.val - 1 = L_B * (x.val / L_B) + (x.val % L_B - 1) := by omega
              rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            · have : x.val = 0 := by omega
              rw [this, Nat.zero_mod] at hge; omega
          have hxeq : x.val % L_B = n + e := by omega
          have hsum_lt : x.val % L_B + v < L_B := by omega
          have hnext_mod : (cyclicShift hLA v x).val % L_B = x.val % L_B + v := by
            rw [cyclicShift_val, hmodLA_B, Nat.add_mod,
              Nat.mod_eq_of_lt (by omega : v < L_B), Nat.mod_eq_of_lt hsum_lt]
          omega
        -- Since `x ∉ E_set ∪ D` and `x % L_B < n + e`:
        -- Either `x ∈ O_set` OR `n ≤ x % L_B < n + e`!
        have hx_in_O : x ∈ O_set := by
          by_cases hxn : x.val % L_B < n
          · by_contra hnotO
            apply hx_not
            apply Finset.mem_union_right
            exact Finset.mem_sdiff.mpr ⟨by simp [S_B_set, hxn], hnotO⟩
          · -- `n ≤ x % L_B < n + e`: since `x ∉ E_set`, `x % L0 ≥ L_B`!
            -- Then `(x + v) % L_B ∈ [n + 1, L_B)` and `(x + v) % L0 ≥ L_B`, contradicting `hnext`.
            exfalso
            have hx_mod0_ge : L_B ≤ x.val % L0 := by
              by_contra hlt
              have hmod : (x.val % L0) % L_B = x.val % L_B := Nat.mod_mul_left_mod x.val q L_B
              rw [Nat.mod_eq_of_lt (by omega : x.val % L0 < L_B)] at hmod
              apply hx_not
              apply Finset.mem_union_left
              simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hnext_modB : (cyclicShift hLA v x).val % L_B = x.val % L_B + v := by
              rw [cyclicShift_val, hmodLA_B, Nat.add_mod,
                Nat.mod_eq_of_lt (by omega : v < L_B), Nat.mod_eq_of_lt (by omega)]
            have hnext_mod0 : L_B ≤ (cyclicShift hLA v x).val % L0 := by
              rw [cyclicShift_val, Nat.mod_mul_left_mod]
              have hx_rem : x.val % L0 < L0 := Nat.mod_lt x.val hL0
              have hx_bdiv : (x.val % L0) / L_B < q := (Nat.div_lt_iff_lt_mul hLB).mpr hx_rem
              have hdiv_eq : L_B * ((x.val % L0) / L_B) + (x.val % L0) % L_B = x.val % L0 :=
                Nat.div_add_mod (x.val % L0) L_B
              have hrem_eq : (x.val % L0) % L_B = x.val % L_B :=
                Nat.mod_mul_left_mod x.val q L_B
              have hsum_lt : x.val % L0 + v < L0 := by
                have : L_B * ((x.val % L0) / L_B + 1) ≤ L0 := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L_B (by omega)
                rw [Nat.mul_add, mul_one] at this; omega
              have hvL0 : v % L0 = v := Nat.mod_eq_of_lt (by omega)
              rw [Nat.add_mod, hvL0, Nat.mod_eq_of_lt hsum_lt]
              omega
            rcases Finset.mem_union.mp hnext with hE' | hD'
            · have := (Finset.mem_filter.mp hE').2; omega
            · have := hDsub hD'
              simp only [S_B_set, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
        -- Now `x ∈ O_set`!
        simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx_in_O
        rcases hx_in_O with ⟨hdiv1, hdivt, hmodn⟩ | ⟨hdiv_eq, hmod_lo, hmod_hi⟩
        · -- `1 ≤ x / L0 ≤ t` and `x % L0 < n`: cannot have `pred x ∈ E ∪ D`!
          exfalso
          have hx_pos : 0 < x.val := by
            have h1 := Nat.div_add_mod x.val L0
            have h2 : L0 ≤ L0 * (x.val / L0) := Nat.le_mul_of_pos_right L0 hdiv1
            omega
          have hpred_val : (cyclicShift hLA (L_A - 1) x).val = x.val - 1 := by
            rw [cyclicShift_val]
            have : x.val + (L_A - 1) = (x.val - 1) + 1 * L_A := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hm0 : x.val % L0 = 0
          · -- `x - 1` has `(x - 1) % L_B = L_B - 1 ≥ n + e`, contradicting `hprev_rem`!
            have hxm : x.val % L_B = 0 := by
              rw [← Nat.mod_mul_left_mod x.val q L_B, hm0, Nat.zero_mod]
            have hpred_B : (x.val - 1) % L_B = L_B - 1 := by
              have hdiv := Nat.div_add_mod x.val L_B
              rw [hxm, add_zero] at hdiv
              have hq_pos : 1 ≤ x.val / L_B := by
                by_contra h0
                have hzero : x.val / L_B = 0 := Nat.eq_zero_of_not_pos h0
                rw [hzero, mul_zero] at hdiv; omega
              have h1 : x.val - 1 = L_B * (x.val / L_B - 1) + (L_B - 1) := by
                have : L_B * (x.val / L_B - 1) + L_B = L_B * (x.val / L_B) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
                omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hpred_val, hpred_B] at hprev_rem; omega
          · -- `1 ≤ x % L0 < n`: `x - 1` is STILL in `O_set` (and `∉ E_set`), contradicting `hprev`!
            have hpred_div : (x.val - 1) / L0 = x.val / L0 := by
              have hdiv := Nat.div_add_mod x.val L0
              have : x.val - 1 = L0 * (x.val / L0) + (x.val % L0 - 1) := by omega
              rw [this, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega : x.val % L0 - 1 < L0),
                add_zero]
            have hpred_mod : (x.val - 1) % L0 = x.val % L0 - 1 := by
              have hdiv := Nat.div_add_mod x.val L0
              have : x.val - 1 = L0 * (x.val / L0) + (x.val % L0 - 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x.val % L0 - 1 < L0)]
            rcases Finset.mem_union.mp hprev with hE' | hD'
            · simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val,
                hpred_mod] at hE'; omega
            · apply (Finset.mem_sdiff.mp hD').2
              simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val,
                hpred_div, hpred_mod]
              left; omega
        · -- `x / L0 = t + 1` and `n - v ≤ x % L0 < n`: show `x % L0 = n - v`!
          have hmod_eq : x.val % L0 = n - v := by
            by_contra hne
            have hx_gt : n - v < x.val % L0 := by omega
            have hx_pos : 0 < x.val := by
              have h1 := Nat.div_add_mod x.val L0
              have h2 : L0 ≤ L0 * (x.val / L0) :=
                Nat.le_mul_of_pos_right L0 (by rw [hdiv_eq]; exact Nat.succ_pos t)
              omega
            have hpred_val : (cyclicShift hLA (L_A - 1) x).val = x.val - 1 := by
              rw [cyclicShift_val]
              have : x.val + (L_A - 1) = (x.val - 1) + 1 * L_A := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hpred_div : (x.val - 1) / L0 = t + 1 := by
              have hdiv := Nat.div_add_mod x.val L0
              rw [hdiv_eq] at hdiv
              have : x.val - 1 = L0 * (t + 1) + (x.val % L0 - 1) := by omega
              rw [this, Nat.mul_add_div hL0, Nat.div_eq_of_lt (by omega : x.val % L0 - 1 < L0),
                add_zero]
            have hpred_mod : (x.val - 1) % L0 = x.val % L0 - 1 := by
              have hdiv := Nat.div_add_mod x.val L0
              rw [hdiv_eq] at hdiv
              have : x.val - 1 = L0 * (t + 1) + (x.val % L0 - 1) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x.val % L0 - 1 < L0)]
            rcases Finset.mem_union.mp hprev with hE' | hD'
            · simp only [E_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val,
                hpred_mod] at hE'; omega
            · apply (Finset.mem_sdiff.mp hD').2
              simp only [O_set, Finset.mem_filter, Finset.mem_univ, true_and, hpred_val,
                hpred_div, hpred_mod]
              right; omega
          ext
          change x.val = (t + 1) * L0 + (n - v)
          rw [← Nat.div_add_mod x.val L0, hdiv_eq, hmod_eq, Nat.mul_comm]

/-- **Disproof of transposed zero-branch typo in Corollary 12 (`cor:union`, `main.tex:529-530`)**:
For `(m, n) = (1, 0)`, `gUnionPFAUnary 1 0 = {1} ≠ {0}` (and `gUnionUnary 1 0 ≠ {0}`). -/
theorem cor_union_swapped_disproof :
    gUnionPFAUnary 1 0 ≠ {0} ∧ gUnionUnary 1 0 ≠ {0} := by
  have h1 : 1 ∈ gUnionPFAUnary 1 0 := by
    rw [mem_binaryOpRangePFAUnary]
    refine ⟨⊤, 0, isPRegular_top, isPRegular_zero, acceptingStateComplexity_top,
      acceptingStateComplexity_zero, ?_⟩
    rw [add_zero, acceptingStateComplexity_top]
  refine ⟨fun h ↦ by have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ h1; simp at this,
    fun h ↦ by
      have h1' : 1 ∈ gUnionUnary 1 0 :=
        binaryOpRangePFAUnary_subset_binaryOpRangeUnary _ _ 1 0 h1
      have : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ h1'; simp at this⟩

/-- **Corollary 12 (repaired)** (`cor:union`, `main.tex:524-534`):
`g^{asc,u}_∪(m, n) = g^{asc,u}_{∪,PFA}(m, n)` equals `{m}` if `n = 0`, `{n}` if `m = 0`, and `ℕ`
otherwise. -/
theorem cor_union (m n : ℕ) :
    gUnionUnary m n = gUnionPFAUnary m n ∧
    gUnionPFAUnary m n = if n = 0 then {m} else if m = 0 then {n} else posNat := by
  have hsub : gUnionPFAUnary m n ⊆ gUnionUnary m n :=
    binaryOpRangePFAUnary_subset_binaryOpRangeUnary _ _ m n
  have hupper : gUnionUnary m n ⊆ if n = 0 then {m} else if m = 0 then {n} else posNat := by
    intro α hα
    rw [mem_binaryOpRangeUnary] at hα
    rcases hα with ⟨L₁, L₂, h₁, h₂, hm, hn, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, Set.mem_singleton_iff]
      have hL2 : L₂ = 0 := (acceptingStateComplexity_eq_zero_iff h₂).mp hn
      rw [hL2, add_zero, hm]
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [hn0, ite_false, ite_true, Set.mem_singleton_iff]
        have hL1 : L₁ = 0 := (acceptingStateComplexity_eq_zero_iff h₁).mp hm
        rw [hL1, zero_add, hn]
      · simp only [hn0, hm0, ite_false]
        have hne : ∃ w, w ∈ L₁ := by
          by_contra hemp; push Not at hemp
          have hL1 : L₁ = 0 := by ext w; simp [hemp w]
          rw [hL1, acceptingStateComplexity_zero] at hm; exact hm0 hm.symm
        obtain ⟨w, hw⟩ := hne
        exact one_le_acceptingStateComplexity (h₁.add h₂)
          ⟨w, (Language.mem_add _ _ _).mpr (Or.inl hw)⟩
  have hlower : (if n = 0 then {m} else if m = 0 then {n} else posNat) ⊆ gUnionPFAUnary m n := by
    intro α hα
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, Set.mem_singleton_iff] at hα
      rw [hα, mem_binaryOpRangePFAUnary]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact ⟨0, 0, isPRegular_zero, isPRegular_zero, acceptingStateComplexity_zero,
          acceptingStateComplexity_zero, by rw [add_zero, acceptingStateComplexity_zero]⟩
      · obtain ⟨L, hpfa, hasc⟩ := exists_minimal_unary_pfa_with_asc hmpos
        exact ⟨L, 0, hpfa, isPRegular_zero, hasc, acceptingStateComplexity_zero,
          by rw [add_zero, hasc]⟩
    · by_cases hm0 : m = 0
      · subst hm0
        simp only [hn0, ite_false, ite_true, Set.mem_singleton_iff] at hα
        rw [hα, mem_binaryOpRangePFAUnary]
        obtain ⟨L, hpfa, hasc⟩ := exists_minimal_unary_pfa_with_asc (Nat.pos_of_ne_zero hn0)
        exact ⟨0, L, isPRegular_zero, hpfa, acceptingStateComplexity_zero, hasc,
          by rw [zero_add, hasc]⟩
      · simp only [hn0, hm0, ite_false] at hα
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        by_cases h1 : α ≤ min n m
        · exact thm_union_lower_range hm1 hn1 ⟨hα, h1⟩
        · by_cases h2 : max n m ≤ α
          · exact thm_union_upper_range hm1 hn1 (by
              rw [posNatGe_of_one_le (by omega)]; exact h2)
          · exact thm_union_mid_range hm1 hn1 ⟨by omega, by omega⟩
  exact ⟨Set.Subset.antisymm (hupper.trans hlower) hsub,
    Set.Subset.antisymm (hsub.trans hupper) hlower⟩


end Papers.arxiv_2208_14731
