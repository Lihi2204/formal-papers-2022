module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_05125.BlockStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Individual Node Degree Formula, Link Vector Properties, and Symmetry for the HDDM

This module formalizes the node degree formula  and Appendix A of Jonas Berx,
*"Hierarchical deposition and scale-free networks: a visibility algorithm approach"*
(`arXiv:2202.05125v1`), proved under standard Lean axioms:

1. **Block-tridiagonal degree recurrences**: `hddmGraph_degree_succ_left`,
   `hddmGraph_degree_succ_mid`, `hddmGraph_degree_succ_right` (using block-index bounds
   `lt_three_pow_succ`, `three_pow_add_lt_three_pow_succ`, and
   `two_mul_three_pow_add_lt_three_pow_succ`) expressing $\deg_{n+1}$ in terms of $\deg_n$ and the
   link vector `hddmLinkVec n`.
2. **Closed-form degree formula**: base-3 high-digit shift `hddmSigmaShift`,
   `hddmNodeDegreeFormula`, proof `hddmGraph_degree_eq_formula`, and worked Appendix A checks
   (`hddmGraph_degree_two_seven` for $j = 8, j' = 7$ and `ternaryDigit_seventeen` for $j = 18,
   j' = 17$).
3. **Link-vector and reflection properties**: ternary no-zero-digit characterization
   `hddmLinkVec_eq_one_iff_no_zero`, values at endpoints and center (`hddmLinkVec_last`,
   `hddmLinkVec_zero_site`, `hddmLinkVec_center`, `hddmLinkVec_eq_zero_of_lt_center`,
   `hddmLinkVec_center_succ`), center reflection lemma `hddmLinkVec_reflect_center_iff`, graph
   reflection symmetry `hddmGraph_adj_reflect` and `hddmGraph_degree_reflect`, and baseline
   degrees `hddmGraph_degree_pos`, `hddmGraph_degree_zero`, `hddmGraph_degree_last`, and
   `hddmGraph_degree_center`.

## Source correspondence

-  (`main.tex:107-121`): `hddmSigmaShift`, `hddmNodeDegreeFormula`,
  `hddmGraph_degree_eq_formula`.
- Appendix A (`main.tex:365-481`): `ternaryDigit_seventeen`, `hddmGraph_degree_two_seven`,
  `hddmLinkVec_eq_zero_of_lt_center`, `hddmLinkVec_center_succ`.

## Formalization Notes

- Section II.A (`main.tex:121`) writes $j = 17$ for the base-3 expansion
  $17 = 2 \cdot 3^0 + 2 \cdot 3^1 + 1 \cdot 3^2 + 0 \cdot 3^3$, whereas Appendix A (`main.tex:360`)
  correctly identifies this as node $j = 18$ ($j' = j - 1 = 17$, $\vec{\alpha}_{18} = (2,2,1,0)$).
-/

public section

namespace Papers.arxiv_2202_05125

/-! ### 1. Block Index Helpers and Degree Recurrences -/

/-- Index bound for embedding `Fin (3 ^ n)` into the left block of `Fin (3 ^ (n + 1))`. -/
theorem lt_three_pow_succ {n r : ℕ} (h : r < 3 ^ n) : r < 3 ^ (n + 1) := by
  rw [pow_succ']; omega

/-- Index bound for embedding `Fin (3 ^ n)` into the middle block of `Fin (3 ^ (n + 1))`. -/
theorem three_pow_add_lt_three_pow_succ {n r : ℕ} (h : r < 3 ^ n) :
    3 ^ n + r < 3 ^ (n + 1) := by
  rw [pow_succ']; omega

/-- Index bound for embedding `Fin (3 ^ n)` into the right block of `Fin (3 ^ (n + 1))`. -/
theorem two_mul_three_pow_add_lt_three_pow_succ {n r : ℕ} (h : r < 3 ^ n) :
    2 * 3 ^ n + r < 3 ^ (n + 1) := by
  rw [pow_succ']; omega

private lemma hddmGraph_degree_eq_sum_col (n : ℕ) (j : Fin (3 ^ n)) :
    (hddmGraph n).degree j = ∑ i : Fin (3 ^ n), hddmAdjMatrix n i j := by
  rw [SimpleGraph.degree]
  have hset : (hddmGraph n).neighborFinset j =
      Finset.univ.filter (fun i : Fin (3 ^ n) ↦ (hddmGraph n).Adj j i) := by ext i; simp
  rw [hset, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hddmAdjMatrix_apply]; simp only [(hddmGraph n).adj_comm j i]

private lemma sum_fin_three_pow_succ (n : ℕ) (f : Fin (3 ^ (n + 1)) → ℕ) :
    ∑ i : Fin (3 ^ (n + 1)), f i =
      (∑ u : Fin (3 ^ n), f ⟨u.val, lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n), f ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩) +
      (∑ u : Fin (3 ^ n), f ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩) :=
  by
  let g : ℕ → ℕ := fun m ↦ if hm : m < 3 ^ (n + 1) then f ⟨m, hm⟩ else 0
  have h1 : ∑ i : Fin (3 ^ (n + 1)), f i = ∑ m ∈ Finset.range (3 ^ (n + 1)), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  have hpow : 3 ^ (n + 1) = (3 ^ n + 3 ^ n) + 3 ^ n := by ring
  conv_lhs => rw [h1, hpow, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
    · simp [g, lt_three_pow_succ u.isLt]
    · simp [g, three_pow_add_lt_three_pow_succ u.isLt]
  · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show 3 ^ n + 3 ^ n + u.val = 2 * 3 ^ n + u.val by ring]
    simp [g, two_mul_three_pow_add_lt_three_pow_succ u.isLt]

private lemma fin3_zero_eq {n : ℕ} (u : Fin (3 ^ n)) :
    (⟨u.val, lt_three_pow_succ u.isLt⟩ : Fin (3 ^ (n + 1))) =
      ⟨0 * 3 ^ n + u.val, by have := lt_three_pow_succ u.isLt; omega⟩ := by ext; simp

private lemma fin3_one_eq {n : ℕ} (u : Fin (3 ^ n)) :
    (⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩ : Fin (3 ^ (n + 1))) =
      ⟨1 * 3 ^ n + u.val, by have := three_pow_add_lt_three_pow_succ u.isLt; omega⟩ := by
  ext; simp

/-- Degree recurrence for a vertex in the left block ($j' < 3^n$, $\alpha_{n+1} = 0$) of
generation $n + 1$: $\deg_{n+1}(j') = \deg_n(j') + v^{(n)}_{j'+1}$. -/
theorem hddmGraph_degree_succ_left (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).degree ⟨r.val, lt_three_pow_succ r.isLt⟩ =
      (hddmGraph n).degree r + hddmLinkVec n r := by
  rw [hddmGraph_degree_eq_sum_col, hddmGraph_degree_eq_sum_col, sum_fin_three_pow_succ,
    fin3_zero_eq r]
  have hs0 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨u.val, lt_three_pow_succ u.isLt⟩
        ⟨0 * 3 ^ n + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ =
      ∑ u : Fin (3 ^ n), hddmAdjMatrix n u r :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [fin3_zero_eq u, hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨0, by decide⟩ u r]; rfl
  have hs1 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨0 * 3 ^ n + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ =
      hddmLinkVec n r := by
    have hcongr : ∀ u : Fin (3 ^ n),
        hddmAdjMatrix (n + 1) ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩
          ⟨0 * 3 ^ n + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ =
        if u.val = 0 then hddmLinkVec n r else 0 := fun u ↦ by
      rw [fin3_one_eq u, hddmAdjMatrix_succ_apply n ⟨1, by decide⟩ ⟨0, by decide⟩ u r]
      change hddmBlockC n u r = _; rw [hddmBlockC_apply]
    rw [Finset.sum_congr rfl (fun u _ ↦ hcongr u),
      Finset.sum_eq_single ⟨0, Nat.one_le_pow n 3 (by decide)⟩]
    · simp
    · intro u _ hu; simp [show u.val ≠ 0 from fun h ↦ hu (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨0 * 3 ^ n + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      rw [hddmAdjMatrix_succ_apply n ⟨2, by decide⟩ ⟨0, by decide⟩ u r]; rfl
  rw [hs0, hs1, hs2, add_zero]

/-- Degree recurrence for a vertex in the middle block ($3^n + r$, $\alpha_{n+1} = 1$) of
generation $n + 1$: $\deg_{n+1}(3^n + r) = \deg_n(r) + 2^n(\delta_{r, 0} + \delta_{r, 3^n - 1})$. -/
theorem hddmGraph_degree_succ_mid (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).degree ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ =
      (hddmGraph n).degree r +
        (if r.val = 0 then 2 ^ n else 0) + (if r.val = 3 ^ n - 1 then 2 ^ n else 0) := by
  rw [hddmGraph_degree_eq_sum_col, hddmGraph_degree_eq_sum_col, sum_fin_three_pow_succ,
    fin3_one_eq r]
  have hs0 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨u.val, lt_three_pow_succ u.isLt⟩
        ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ =
      if r.val = 0 then 2 ^ n else 0 := by
    have hcongr : ∀ u : Fin (3 ^ n),
        hddmAdjMatrix (n + 1) ⟨u.val, lt_three_pow_succ u.isLt⟩
          ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ =
        if r.val = 0 then hddmLinkVec n u else 0 := fun u ↦ by
      rw [fin3_zero_eq u, hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨1, by decide⟩ u r]
      change (hddmBlockC n).transpose u r = _; rw [Matrix.transpose_apply, hddmBlockC_apply]
    rw [Finset.sum_congr rfl (fun u _ ↦ hcongr u)]
    by_cases hr0 : r.val = 0 <;> simp [hr0, sum_hddmLinkVec]
  have hs1 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ =
      ∑ u : Fin (3 ^ n), hddmAdjMatrix n u r :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [fin3_one_eq u, hddmAdjMatrix_succ_apply n ⟨1, by decide⟩ ⟨1, by decide⟩ u r]; rfl
  have hs2 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ =
      if r.val = 3 ^ n - 1 then 2 ^ n else 0 := by
    have hcongr : ∀ u : Fin (3 ^ n),
        hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩
          ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ =
        if r.val = 3 ^ n - 1 then hddmLinkVec n ⟨3 ^ n - 1 - u.val, by omega⟩ else 0 := fun u ↦ by
      rw [hddmAdjMatrix_succ_apply n ⟨2, by decide⟩ ⟨1, by decide⟩ u r]
      change hddmBlockB n u r = _; rw [hddmBlockB_apply]
      have hcond : (r.val + 1 = 3 ^ n) ↔ (r.val = 3 ^ n - 1) := by
        have := r.isLt; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); omega
      simp [hcond]
    rw [Finset.sum_congr rfl (fun u _ ↦ hcongr u)]
    by_cases hrl : r.val = 3 ^ n - 1
    · simp only [hrl, ↓reduceIte]
      have hrev : ∑ u : Fin (3 ^ n), hddmLinkVec n ⟨3 ^ n - 1 - u.val, by omega⟩ =
          ∑ u : Fin (3 ^ n), hddmLinkVec n u := by
        refine Finset.sum_bij (fun u _ ↦ (⟨3 ^ n - 1 - u.val, by omega⟩ : Fin (3 ^ n)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ _ u₂ _ h ↦ by have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
          (fun v _ ↦ ⟨⟨3 ^ n - 1 - v.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hrev, sum_hddmLinkVec]
    · simp [hrl]
  rw [hs0, hs1, hs2]; ring

/-- Degree recurrence for a vertex in the right block ($2 \cdot 3^n + r$, $\alpha_{n+1} = 2$) of
generation $n + 1$: $\deg_{n+1}(2 \cdot 3^n + r) = \deg_n(r) + v^{(n)}_{3^n - r}$. -/
theorem hddmGraph_degree_succ_right (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).degree ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
      (hddmGraph n).degree r + hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ := by
  rw [hddmGraph_degree_eq_sum_col, hddmGraph_degree_eq_sum_col, sum_fin_three_pow_succ]
  have hs0 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨u.val, lt_three_pow_succ u.isLt⟩
        ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by
      rw [fin3_zero_eq u, hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨2, by decide⟩ u r]; rfl
  have hs1 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
      hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ := by
    have hcongr : ∀ u : Fin (3 ^ n),
        hddmAdjMatrix (n + 1) ⟨3 ^ n + u.val, three_pow_add_lt_three_pow_succ u.isLt⟩
          ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
        if u.val = 3 ^ n - 1 then hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ else 0 := fun u ↦ by
      rw [fin3_one_eq u, hddmAdjMatrix_succ_apply n ⟨1, by decide⟩ ⟨2, by decide⟩ u r]
      change (hddmBlockB n).transpose u r = _; rw [Matrix.transpose_apply, hddmBlockB_apply]
      have hcond : (u.val + 1 = 3 ^ n) ↔ (u.val = 3 ^ n - 1) := by
        have := u.isLt; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); omega
      simp [hcond]
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [Finset.sum_congr rfl (fun u _ ↦ hcongr u), Finset.sum_eq_single ⟨3 ^ n - 1, by omega⟩]
    · simp
    · intro u _ hu; simp [show u.val ≠ 3 ^ n - 1 from fun h ↦ hu (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 : ∑ u : Fin (3 ^ n),
      hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + u.val, two_mul_three_pow_add_lt_three_pow_succ u.isLt⟩
        ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ =
      ∑ u : Fin (3 ^ n), hddmAdjMatrix n u r :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [hddmAdjMatrix_succ_apply n ⟨2, by decide⟩ ⟨2, by decide⟩ u r]; rfl
  rw [hs0, hs1, hs2, zero_add, add_comm]

/-! ### 2. Closed-Form Degree Formula -/

/-- The high-digit base-3 shift $\sigma_{n,k} = \sum_{l=k}^{n-1} \alpha_{l+1} 3^l$ subtracting the
top $n - k$ ternary digits of $j'$, so that $j' - \sigma_{n,k} = j' \bmod 3^k$. -/
def hddmSigmaShift (n k j' : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc k (n - 1), ternaryDigit j' l * 3 ^ l

/-- Definitional unfolding of `hddmSigmaShift`. -/
theorem hddmSigmaShift_def (n k j' : ℕ) :
    hddmSigmaShift n k j' = ∑ l ∈ Finset.Icc k (n - 1), ternaryDigit j' l * 3 ^ l := by rfl

private lemma ternaryDigit_top_block (m a r : ℕ) (hr : r < 3 ^ m) :
    ternaryDigit (a * 3 ^ m + r) m = a % 3 := by
  have hpos : 0 < 3 ^ m := Nat.pow_pos (by decide)
  rw [ternaryDigit_def, add_comm (a * 3 ^ m) r, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt hr, zero_add]

private lemma hddmSigmaShift_succ_top (m a r : ℕ) (ha : a < 3) (hr : r < 3 ^ m) :
    hddmSigmaShift (m + 1) m (a * 3 ^ m + r) = a * 3 ^ m := by
  simp only [hddmSigmaShift_def, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
    ternaryDigit_top_block m a r hr, Nat.mod_eq_of_lt ha]

private lemma hddmSigmaShift_succ_lt {m k : ℕ} (hk : k < m) (a r : ℕ) (ha : a < 3)
    (hr : r < 3 ^ m) :
    hddmSigmaShift (m + 1) k (a * 3 ^ m + r) = hddmSigmaShift m k r + a * 3 ^ m := by
  simp only [hddmSigmaShift_def, Nat.add_sub_cancel]
  have hm1 : 1 ≤ m := by omega
  have hsplit : Finset.Icc k m = insert m (Finset.Icc k (m - 1)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m ∉ Finset.Icc k (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, ternaryDigit_top_block m a r hr, Nat.mod_eq_of_lt ha,
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l < m := by simp only [Finset.mem_Icc] at hl; omega
  rw [ternaryDigit_add_mul_three_pow a r hlm]

private lemma hddmSigmaShift_le_and_sub_lt {n k j' : ℕ} (hk : k ≤ n) (hj : j' < 3 ^ n) :
    hddmSigmaShift n k j' ≤ j' ∧ j' - hddmSigmaShift n k j' < 3 ^ k := by
  induction n generalizing j' with
  | zero =>
    have hk0 : k = 0 := by omega
    have hj0 : j' = 0 := by simp at hj; omega
    subst hk0 hj0; simp [hddmSigmaShift_def, ternaryDigit_def]
  | succ m ih =>
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
    let a := j' / 3 ^ m; let r := j' % 3 ^ m
    have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by decide)
    have ha : a < 3 := by dsimp [a]; rw [Nat.div_lt_iff_lt_mul h3m_pos]; omega
    have hr : r < 3 ^ m := Nat.mod_lt _ h3m_pos
    have hj_eq : j' = a * 3 ^ m + r := by dsimp [a, r]; rw [mul_comm, Nat.div_add_mod]
    rcases eq_or_lt_of_le hk with rfl | hkm
    · have h0 : hddmSigmaShift (m + 1) (m + 1) j' = 0 := by simp [hddmSigmaShift_def]
      rw [h0]; exact ⟨Nat.zero_le _, by simpa using hj⟩
    · have hkm_le : k ≤ m := by omega
      rcases eq_or_lt_of_le hkm_le with hkm_eq | hkm'
      · rw [hkm_eq, hj_eq, hddmSigmaShift_succ_top m a r ha hr]; exact ⟨by omega, by omega⟩
      · obtain ⟨hle, hlt⟩ := ih hkm_le hr
        have hpowk : 3 ^ k ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hkm_le
        rw [hj_eq, hddmSigmaShift_succ_lt hkm' a r ha hr]; exact ⟨by omega, by omega⟩

/-- Closed-form node degree formula $k_j(n)$ for site
$j' \in \mathrm{Fin}(3^n)$ in generation $n \ge 1$ in terms of its ternary digits $\alpha_{l+1}$
and shifts $\sigma_{n,k}$ and $\Xi_{k,i}$. -/
def hddmNodeDegreeFormula (n : ℕ) (j : Fin (3 ^ n)) : ℕ :=
  (1 + if ternaryDigit j.val 0 = 1 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 (n - 1),
      ((if ternaryDigit j.val k = 0 then 1 else 0) *
          ∑ i ∈ Finset.range (2 ^ (k - 1)),
            ((if 2 * (j.val - hddmSigmaShift n k j.val) + 1 = xiShiftTwice k i then 1 else 0) +
             (if 2 * (j.val - hddmSigmaShift n k j.val) = xiShiftTwice k i + 1 then 1 else 0)) +
       (if ternaryDigit j.val k = 2 then 1 else 0) *
          ∑ i ∈ Finset.range (2 ^ (k - 1)),
            ((if 2 * (3 ^ k - 1 - (j.val - hddmSigmaShift n k j.val)) + 1 =
                xiShiftTwice k i then 1 else 0) +
             (if 2 * (3 ^ k - 1 - (j.val - hddmSigmaShift n k j.val)) =
                xiShiftTwice k i + 1 then 1 else 0)) +
       (if ternaryDigit j.val k = 1 then 1 else 0) * 2 ^ k *
          ((if j.val - hddmSigmaShift n k j.val = 0 then 1 else 0) +
           (if j.val - hddmSigmaShift n k j.val = 3 ^ k - 1 then 1 else 0)))

/-- Definitional unfolding of `hddmNodeDegreeFormula`. -/
theorem hddmNodeDegreeFormula_def (n : ℕ) (j : Fin (3 ^ n)) :
    hddmNodeDegreeFormula n j =
      (1 + if ternaryDigit j.val 0 = 1 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          ((if ternaryDigit j.val k = 0 then 1 else 0) *
              ∑ i ∈ Finset.range (2 ^ (k - 1)),
                ((if 2 * (j.val - hddmSigmaShift n k j.val) + 1 = xiShiftTwice k i then 1 else 0) +
                 (if 2 * (j.val - hddmSigmaShift n k j.val) = xiShiftTwice k i + 1 then 1 else 0)) +
           (if ternaryDigit j.val k = 2 then 1 else 0) *
              ∑ i ∈ Finset.range (2 ^ (k - 1)),
                ((if 2 * (3 ^ k - 1 - (j.val - hddmSigmaShift n k j.val)) + 1 =
                    xiShiftTwice k i then 1 else 0) +
                 (if 2 * (3 ^ k - 1 - (j.val - hddmSigmaShift n k j.val)) =
                    xiShiftTwice k i + 1 then 1 else 0)) +
           (if ternaryDigit j.val k = 1 then 1 else 0) * 2 ^ k *
              ((if j.val - hddmSigmaShift n k j.val = 0 then 1 else 0) +
               (if j.val - hddmSigmaShift n k j.val = 3 ^ k - 1 then 1 else 0))) := by rfl

private def hddmLevelContrib (k d rem : ℕ) : ℕ :=
  (if d = 0 then 1 else 0) * ∑ i ∈ Finset.range (2 ^ (k - 1)),
    ((if 2 * rem + 1 = xiShiftTwice k i then 1 else 0) +
     (if 2 * rem = xiShiftTwice k i + 1 then 1 else 0)) +
  (if d = 2 then 1 else 0) * ∑ i ∈ Finset.range (2 ^ (k - 1)),
    ((if 2 * (3 ^ k - 1 - rem) + 1 = xiShiftTwice k i then 1 else 0) +
     (if 2 * (3 ^ k - 1 - rem) = xiShiftTwice k i + 1 then 1 else 0)) +
  (if d = 1 then 1 else 0) * 2 ^ k *
    ((if rem = 0 then 1 else 0) + (if rem = 3 ^ k - 1 then 1 else 0))

private lemma hddmNodeDegreeFormula_eq_contrib (n : ℕ) (j : Fin (3 ^ n)) :
    hddmNodeDegreeFormula n j = (1 + if ternaryDigit j.val 0 = 1 then 1 else 0) +
      ∑ k ∈ Finset.Icc 1 (n - 1), hddmLevelContrib k (ternaryDigit j.val k)
        (j.val - hddmSigmaShift n k j.val) := rfl

private lemma hddmGraph_degree_one_eq (j : Fin (3 ^ 1)) :
    (hddmGraph 1).degree j = 1 + if ternaryDigit j.val 0 = 1 then 1 else 0 := by
  rw [hddmGraph_degree_eq_sum_col, hddmAdjMatrix_one]
  fin_cases j <;> simp [Fin.sum_univ_three, ternaryDigit_def]

private lemma hddmNodeDegreeFormula_succ_block (m a : ℕ) (hm : 1 ≤ m) (ha : a < 3)
    (r : Fin (3 ^ m)) :
    hddmNodeDegreeFormula (m + 1)
        ⟨a * 3 ^ m + r.val, by have := r.isLt; rw [pow_succ']; nlinarith⟩ =
      hddmNodeDegreeFormula m r +
        ((if a = 0 then hddmLinkVec m r else 0) +
         (if a = 2 then hddmLinkVec m ⟨3 ^ m - 1 - r.val, by omega⟩ else 0) +
         (if a = 1 then 2 ^ m * ((if r.val = 0 then 1 else 0) +
           (if r.val = 3 ^ m - 1 then 1 else 0)) else 0)) := by
  simp only [hddmNodeDegreeFormula_eq_contrib, Nat.add_sub_cancel]
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [ternaryDigit_add_mul_three_pow a r.val hm, hsplit, Finset.sum_insert hnotmem]
  have htop : hddmLevelContrib m (ternaryDigit (a * 3 ^ m + r.val) m)
        (a * 3 ^ m + r.val - hddmSigmaShift (m + 1) m (a * 3 ^ m + r.val)) =
      (if a = 0 then hddmLinkVec m r else 0) +
      (if a = 2 then hddmLinkVec m ⟨3 ^ m - 1 - r.val, by omega⟩ else 0) +
      (if a = 1 then 2 ^ m * ((if r.val = 0 then 1 else 0) +
        (if r.val = 3 ^ m - 1 then 1 else 0)) else 0) := by
    rw [ternaryDigit_top_block m a r.val r.isLt, Nat.mod_eq_of_lt ha,
      hddmSigmaShift_succ_top m a r.val ha r.isLt, Nat.add_sub_cancel_left]
    dsimp only [hddmLevelContrib]
    rw [← hddmLinkVec_eq_sum hm r, ← hddmLinkVec_eq_sum hm ⟨3 ^ m - 1 - r.val, by omega⟩]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp
  have hrest : ∑ k ∈ Finset.Icc 1 (m - 1), hddmLevelContrib k (ternaryDigit (a * 3 ^ m + r.val) k)
        (a * 3 ^ m + r.val - hddmSigmaShift (m + 1) k (a * 3 ^ m + r.val)) =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        hddmLevelContrib k (ternaryDigit r.val k) (r.val - hddmSigmaShift m k r.val) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := by simp only [Finset.mem_Icc] at hk; omega
    obtain ⟨hle, _⟩ := hddmSigmaShift_le_and_sub_lt (by omega : k ≤ m) r.isLt
    have hsub : a * 3 ^ m + r.val - hddmSigmaShift (m + 1) k (a * 3 ^ m + r.val) =
        r.val - hddmSigmaShift m k r.val := by
      rw [hddmSigmaShift_succ_lt hkm a r.val ha r.isLt]; omega
    rw [ternaryDigit_add_mul_three_pow a r.val hkm, hsub]
  rw [htop, hrest]; ring

/-- Exact closed-form degree formula for every vertex
$j \in \mathrm{Fin}(3^n)$ in generation $n \ge 1$ of the HDDM visibility graph. -/
theorem hddmGraph_degree_eq_formula {n : ℕ} (hn : 1 ≤ n) (j : Fin (3 ^ n)) :
    (hddmGraph n).degree j = hddmNodeDegreeFormula n j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rw [hddmGraph_degree_one_eq]; simp [hddmNodeDegreeFormula_def]
  | succ m ih =>
    by_cases hj1 : j.val < 3 ^ (m + 1)
    · let r : Fin (3 ^ (m + 1)) := ⟨j.val, hj1⟩
      have hjeq : j = ⟨0 * 3 ^ (m + 1) + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ := by
        ext; simp [r]
      rw [show j = ⟨r.val, lt_three_pow_succ r.isLt⟩ from rfl, hddmGraph_degree_succ_left (m + 1) r,
        ← show j = ⟨r.val, lt_three_pow_succ r.isLt⟩ from rfl, hjeq,
        hddmNodeDegreeFormula_succ_block (m + 1) 0 (by omega) (by decide) r, ih r]; simp
    · by_cases hj2 : j.val < 2 * 3 ^ (m + 1)
      · let r : Fin (3 ^ (m + 1)) := ⟨j.val - 3 ^ (m + 1), by omega⟩
        have hj_eq : j = ⟨1 * 3 ^ (m + 1) + r.val,
            by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ :=
          Fin.ext (by dsimp [r]; omega)
        have hj_mid : j = ⟨3 ^ (m + 1) + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ :=
          Fin.ext (by dsimp [r]; omega)
        rw [hj_mid, hddmGraph_degree_succ_mid (m + 1) r, ← hj_mid, hj_eq,
          hddmNodeDegreeFormula_succ_block (m + 1) 1 (by omega) (by decide) r, ih r]
        simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]; split_ifs <;> ring
      · have hjlt : j.val < 3 * 3 ^ (m + 1) := by
          have := j.isLt
          have hpow : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by ring
          omega
        let r : Fin (3 ^ (m + 1)) := ⟨j.val - 2 * 3 ^ (m + 1), by omega⟩
        have hj_eq : j = ⟨2 * 3 ^ (m + 1) + r.val,
            two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ :=
          Fin.ext (by dsimp [r]; omega)
        rw [hj_eq, hddmGraph_degree_succ_right (m + 1) r,
          hddmNodeDegreeFormula_succ_block (m + 1) 2 (by omega) (by decide) r, ih r]; simp

/-- Verification of the worked example in Appendix A: in generation $n = 2$, the 8th node
($j = 8$, 0-indexed $j' = 7$, ternary digits $\vec{\alpha}_8 = (1, 2)$) has degree $k_8 = 3$. -/
theorem hddmGraph_degree_two_seven : (hddmGraph 2).degree ⟨7, by decide⟩ = 3 := by
  have h7 : (⟨7, by decide⟩ : Fin (3 ^ 2)) = ⟨2 * 3 ^ 1 + 1, by decide⟩ := by ext; decide
  rw [h7, hddmGraph_degree_succ_right 1 ⟨1, by decide⟩, hddmGraph_degree_one_eq]
  simp [hddmLinkVec_one, ternaryDigit_def]

/-- Verification of the ternary expansion example in Appendix A (`main.tex:360`): for $j = 18$
($j' = 17$) in generation $n = 4$, the ternary digits are $(2, 2, 1, 0)$. -/
theorem ternaryDigit_seventeen :
    List.map (ternaryDigit 17) [0, 1, 2, 3] = [2, 2, 1, 0] := by
  simp [ternaryDigit_def]

/-! ### 3. Link-Vector Characterization and Graph Symmetry -/

/-- Every entry of the link vector $\vec{v}^{(n)}$ is at most $1$. -/
theorem hddmLinkVec_le_one (n : ℕ) (j : Fin (3 ^ n)) : hddmLinkVec n j ≤ 1 := by
  induction n with
  | zero => simp [hddmLinkVec_zero]
  | succ n ih =>
    by_cases hj1 : j.val < 3 ^ n
    · rw [show j = ⟨j.val, lt_three_pow_succ hj1⟩ from rfl, hddmLinkVec_succ_left j hj1]
      exact Nat.zero_le 1
    · by_cases hj2 : j.val < 2 * 3 ^ n
      · let r : Fin (3 ^ n) := ⟨j.val - 3 ^ n, by omega⟩
        rw [show j = ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ from
            Fin.ext (by dsimp [r]; omega), hddmLinkVec_succ_mid r]
        exact ih r
      · have hjlt : j.val < 3 * 3 ^ n := by
          have := j.isLt
          have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
          omega
        let r : Fin (3 ^ n) := ⟨j.val - 2 * 3 ^ n, by omega⟩
        rw [show j = ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ from
            Fin.ext (by dsimp [r]; omega), hddmLinkVec_succ_right r]
        exact ih r

/-- Any entry of $\vec{v}^{(n)}$ different from $1$ equals $0$. -/
theorem hddmLinkVec_eq_zero_of_ne_one {n : ℕ} {j : Fin (3 ^ n)} (h : hddmLinkVec n j ≠ 1) :
    hddmLinkVec n j = 0 := by
  have := hddmLinkVec_le_one n j; omega

/-- Ternary characterization of the link vector: $v^{(n)}_j = 1$ if and only if none of the
lowest $n$ base-$3$ digits of $j'$ equals $0$ (i.e., all digits lie in $\{1, 2\}$). -/
theorem hddmLinkVec_eq_one_iff_no_zero (n : ℕ) (j : Fin (3 ^ n)) :
    hddmLinkVec n j = 1 ↔ ∀ l < n, ternaryDigit j.val l ≠ 0 := by
  induction n with
  | zero => simp [hddmLinkVec_zero]
  | succ n ih =>
    by_cases hj1 : j.val < 3 ^ n
    · rw [hddmLinkVec_succ_left j hj1]
      simp only [zero_ne_one, false_iff, not_forall, not_not]
      have hdiv : j.val / 3 ^ n = 0 := Nat.div_eq_of_lt hj1
      exact ⟨n, Nat.lt_succ_self n, by simp [ternaryDigit_def, hdiv]⟩
    · by_cases hj2 : j.val < 2 * 3 ^ n
      · let r : Fin (3 ^ n) := ⟨j.val - 3 ^ n, by omega⟩
        have hjval : j.val = 1 * 3 ^ n + r.val := by dsimp [r]; omega
        have hlhs : hddmLinkVec (n + 1) j = hddmLinkVec n r := by
          have hjeq : j = ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ :=
            Fin.ext (by dsimp [r]; omega)
          rw [hjeq, hddmLinkVec_succ_mid r]
        rw [hlhs, ih r]
        refine ⟨fun hr l hl ↦ ?_, fun h l hl ↦ ?_⟩
        · rw [hjval]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | hleq
          · rw [ternaryDigit_add_mul_three_pow 1 r.val hlt]; exact hr l hlt
          · rw [hleq, ternaryDigit_top_block n 1 r.val r.isLt]; decide
        · have hlt := h l (Nat.lt_succ_of_lt hl)
          rw [hjval, ternaryDigit_add_mul_three_pow 1 r.val hl] at hlt; exact hlt
      · have hjlt : j.val < 3 * 3 ^ n := by
          have := j.isLt
          have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
          omega
        let r : Fin (3 ^ n) := ⟨j.val - 2 * 3 ^ n, by omega⟩
        have hjval : j.val = 2 * 3 ^ n + r.val := by dsimp [r]; omega
        have hlhs : hddmLinkVec (n + 1) j = hddmLinkVec n r := by
          have hjeq : j = ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ :=
            Fin.ext (by dsimp [r]; omega)
          rw [hjeq, hddmLinkVec_succ_right r]
        rw [hlhs, ih r]
        refine ⟨fun hr l hl ↦ ?_, fun h l hl ↦ ?_⟩
        · rw [hjval]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | hleq
          · rw [ternaryDigit_add_mul_three_pow 2 r.val hlt]; exact hr l hlt
          · rw [hleq, ternaryDigit_top_block n 2 r.val r.isLt]; decide
        · have hlt := h l (Nat.lt_succ_of_lt hl)
          rw [hjval, ternaryDigit_add_mul_three_pow 2 r.val hl] at hlt; exact hlt

private lemma ternaryDigit_three_pow_sub_one_sub {n l x : ℕ} (hl : l < n) (hx : x < 3 ^ n) :
    ternaryDigit (3 ^ n - 1 - x) l = 2 - ternaryDigit x l := by
  induction n generalizing l x with
  | zero => omega
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hsplit : 3 ^ (n + 1) - 1 - x = 3 * (3 ^ n - 1 - x / 3) + (2 - x % 3) := by omega
    have hdiv : (3 ^ (n + 1) - 1 - x) / 3 = 3 ^ n - 1 - x / 3 := by rw [hsplit]; omega
    have hmod : (3 ^ (n + 1) - 1 - x) % 3 = 2 - x % 3 := by rw [hsplit]; omega
    cases l with
    | zero => rw [ternaryDigit_zero, ternaryDigit_zero, hmod]
    | succ m => rw [ternaryDigit_succ, ternaryDigit_succ, hdiv]; exact ih (by omega) (by omega)

private lemma eq_hddmCenter_of_ternaryDigit_eq_one {n x : ℕ} (hx : x < 3 ^ n)
    (h : ∀ l < n, ternaryDigit x l = 1) : x = hddmCenter n := by
  induction n generalizing x with
  | zero =>
    have hc : hddmCenter 0 = 0 := by simp [hddmCenter_def]
    omega
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have h0 : x % 3 = 1 := by simpa [ternaryDigit_zero] using h 0 (Nat.zero_lt_succ n)
    have hdiv : x / 3 = hddmCenter n := by
      refine ih (by omega) fun l hl ↦ ?_
      rw [← ternaryDigit_succ]; exact h (l + 1) (Nat.succ_lt_succ hl)
    have hc := two_mul_hddmCenter_add_one n
    have hcs := two_mul_hddmCenter_add_one (n + 1)
    omega

/-- The last vertex $3^n - 1$ has link-vector entry $1$. -/
theorem hddmLinkVec_last (n : ℕ) :
    hddmLinkVec n ⟨3 ^ n - 1, by have := Nat.one_le_pow n 3 (by decide); omega⟩ = 1 := by
  rw [hddmLinkVec_eq_one_iff_no_zero]
  intro l hl
  have h0 : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have heq : 3 ^ n - 1 = 3 ^ n - 1 - 0 := by omega
  dsimp only
  rw [heq, ternaryDigit_three_pow_sub_one_sub hl h0]
  simp [ternaryDigit_def]

/-- For $n \ge 1$, the first vertex $0$ has link-vector entry $0$. -/
theorem hddmLinkVec_zero_site {n : ℕ} (hn : 1 ≤ n) :
    hddmLinkVec n ⟨0, Nat.one_le_pow n 3 (by decide)⟩ = 0 := by
  have hne : hddmLinkVec n ⟨0, Nat.one_le_pow n 3 (by decide)⟩ ≠ 1 := by
    rw [ne_eq, hddmLinkVec_eq_one_iff_no_zero]
    push Not
    exact ⟨0, hn, by simp [ternaryDigit_def]⟩
  exact hddmLinkVec_eq_zero_of_ne_one hne

/-- The central vertex `hddmCenter n` has link-vector entry $1$. -/
theorem hddmLinkVec_center (n : ℕ) :
    hddmLinkVec n ⟨hddmCenter n, hddmCenter_lt n⟩ = 1 := by
  rw [hddmLinkVec_eq_one_iff_no_zero]
  intro l hl
  have hsym : 3 ^ n - 1 - hddmCenter n = hddmCenter n := by
    have := two_mul_hddmCenter_add_one n; omega
  have hdig := ternaryDigit_three_pow_sub_one_sub hl (hddmCenter_lt n)
  rw [hsym] at hdig
  have hlt := ternaryDigit_lt_three (hddmCenter n) l
  dsimp only; omega

/-- Every entry strictly preceding the central vertex `hddmCenter n` in $\vec{v}^{(n)}$ equals
$0$ (`main.tex:468`). -/
theorem hddmLinkVec_eq_zero_of_lt_center {n : ℕ} {j : Fin (3 ^ n)} (hj : j.val < hddmCenter n) :
    hddmLinkVec n j = 0 := by
  induction n with
  | zero => simp [hddmCenter_def] at hj
  | succ n ih =>
    have hcn : hddmCenter n < 3 ^ n := hddmCenter_lt n
    have hcs := hddmCenter_succ n
    by_cases hj1 : j.val < 3 ^ n
    · exact hddmLinkVec_succ_left j hj1
    · let r : Fin (3 ^ n) := ⟨j.val - 3 ^ n, by omega⟩
      have hj_eq : j = ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hj_eq, hddmLinkVec_succ_mid r]
      exact ih (by dsimp [r]; omega)

/-- For $n \ge 1$, the second entry `hddmCenter n + 1` in $\vec{v}^{(n)}$ (adjacent to the first
nonzero entry `hddmCenter n`, corresponding to 1-indexed positions $(3^n+1)/2$ and $(3^n+3)/2$ in
`main.tex:468`) also equals $1$. -/
theorem hddmLinkVec_center_succ {n : ℕ} (hn : 1 ≤ n) :
    hddmLinkVec n ⟨hddmCenter n + 1, by
      have h3 : 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
      have := two_mul_hddmCenter_add_one n; omega⟩ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    have hc : hddmCenter 1 = 1 := by simp [hddmCenter_def]
    have h2 : (⟨hddmCenter 1 + 1, by
        have h3 : 3 ≤ 3 ^ 1 := by decide
        have := two_mul_hddmCenter_add_one 1; omega⟩ : Fin (3 ^ 1)) = ⟨2, by decide⟩ := by
      ext; simp [hc]
    rw [h2, hddmLinkVec_one]; decide
  | succ m ih =>
    have hcs := hddmCenter_succ (m + 1)
    have h3 : 3 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_add_left 1 m)
    have h2c := two_mul_hddmCenter_add_one (m + 1)
    have hlt : hddmCenter (m + 1) + 1 < 3 ^ (m + 1) := by omega
    have heq : (⟨hddmCenter (m + 1 + 1) + 1, by
        have h3s : 3 ≤ 3 ^ (m + 1 + 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_add_left 1 (m + 1))
        have := two_mul_hddmCenter_add_one (m + 1 + 1); omega⟩ : Fin (3 ^ (m + 1 + 1))) =
        ⟨3 ^ (m + 1) + (hddmCenter (m + 1) + 1), three_pow_add_lt_three_pow_succ hlt⟩ := by
      ext; dsimp only; omega
    rw [heq, hddmLinkVec_succ_mid ⟨hddmCenter (m + 1) + 1, hlt⟩]
    exact ih (Nat.le_add_left 1 m)

/-- A site $r \in \mathrm{Fin}(3^n)$ satisfies $v^{(n)}_r = v^{(n)}_{3^n - 1 - r} = 1$ if and only
if $r$ is the central site `hddmCenter n`. -/
theorem hddmLinkVec_reflect_center_iff (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmLinkVec n r = 1 ∧ hddmLinkVec n ⟨3 ^ n - 1 - r.val, by omega⟩ = 1) ↔
      r.val = hddmCenter n := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [hddmLinkVec_eq_one_iff_no_zero] at h1 h2
    refine eq_hddmCenter_of_ternaryDigit_eq_one r.isLt fun l hl ↦ ?_
    have d1 := h1 l hl; have d2 := h2 l hl
    dsimp only at d2
    rw [ternaryDigit_three_pow_sub_one_sub hl r.isLt] at d2
    have hlt := ternaryDigit_lt_three r.val l
    omega
  · intro hr
    have hr' : r = ⟨hddmCenter n, hddmCenter_lt n⟩ := Fin.ext hr
    have href : (⟨3 ^ n - 1 - hddmCenter n, by omega⟩ : Fin (3 ^ n)) =
        ⟨hddmCenter n, hddmCenter_lt n⟩ :=
      Fin.ext (by dsimp only; have := two_mul_hddmCenter_add_one n; omega)
    rw [hr']
    exact ⟨hddmLinkVec_center n, by rw [href]; exact hddmLinkVec_center n⟩

private lemma hddmGraph_adj_reflect_lt {n : ℕ} {u v : Fin (3 ^ n)} (huv : u < v)
    (h : (hddmGraph n).Adj u v) :
    (hddmGraph n).Adj ⟨3 ^ n - 1 - v.val, by omega⟩ ⟨3 ^ n - 1 - u.val, by omega⟩ := by
  rw [hddmGraph_adj, horizVisible_iff_of_lt _ huv] at h
  have hlt : (⟨3 ^ n - 1 - v.val, by omega⟩ : Fin (3 ^ n)) < ⟨3 ^ n - 1 - u.val, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp huv; omega)
  rw [hddmGraph_adj, horizVisible_iff_of_lt _ hlt]
  intro k hk1 hk2
  rw [Fin.lt_def] at hk1 hk2; dsimp only at hk1 hk2
  let k' : Fin (3 ^ n) := ⟨3 ^ n - 1 - k.val, by omega⟩
  have hk1' : u < k' := Fin.lt_def.mpr (by dsimp [k']; omega)
  have hk2' : k' < v := Fin.lt_def.mpr (by dsimp [k']; omega)
  have hpair := h k' hk1' hk2'
  have hk'lt : 3 ^ n - 1 - k.val < 3 ^ n := k'.isLt
  have hkr : k.val = 3 ^ n - 1 - k'.val := by dsimp [k']; omega
  have h1 : hddmScaledHeight n (3 ^ n - 1 - k.val) < hddmScaledHeight n u.val := hpair.1
  have h2 : hddmScaledHeight n (3 ^ n - 1 - k.val) < hddmScaledHeight n v.val := hpair.2
  rw [hddmScaledHeight_reflect k.isLt] at h1 h2
  rw [hddmScaledHeight_reflect v.isLt, hddmScaledHeight_reflect u.isLt]
  exact ⟨h2, h1⟩

/-- Reflection symmetry $j' \mapsto 3^n - 1 - j'$ preserves adjacency in `hddmGraph n`. -/
theorem hddmGraph_adj_reflect (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph n).Adj ⟨3 ^ n - 1 - u.val, by omega⟩ ⟨3 ^ n - 1 - v.val, by omega⟩ ↔
      (hddmGraph n).Adj u v := by
  have mp_all : ∀ a b : Fin (3 ^ n), (hddmGraph n).Adj a b →
      (hddmGraph n).Adj ⟨3 ^ n - 1 - a.val, by omega⟩ ⟨3 ^ n - 1 - b.val, by omega⟩ := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ((hddmGraph n).adj_comm _ _).mp (hddmGraph_adj_reflect_lt hlt hab)
    · exact (hab.ne rfl).elim
    · exact hddmGraph_adj_reflect_lt hgt (((hddmGraph n).adj_comm _ _).mp hab)
  refine ⟨fun h ↦ ?_, mp_all u v⟩
  have h2 := mp_all _ _ h
  have hua : (⟨3 ^ n - 1 - (3 ^ n - 1 - u.val), by omega⟩ : Fin (3 ^ n)) = u := by
    ext; dsimp only; omega
  have hvb : (⟨3 ^ n - 1 - (3 ^ n - 1 - v.val), by omega⟩ : Fin (3 ^ n)) = v := by
    ext; dsimp only; omega
  simpa [hua, hvb] using h2

/-- Reflection symmetry of vertex degrees in `hddmGraph n`. -/
theorem hddmGraph_degree_reflect (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph n).degree ⟨3 ^ n - 1 - r.val, by omega⟩ = (hddmGraph n).degree r := by
  let rev : Fin (3 ^ n) → Fin (3 ^ n) := fun i ↦ ⟨3 ^ n - 1 - i.val, by omega⟩
  have hrr : ∀ i, rev (rev i) = i := fun i ↦ by ext; dsimp [rev]; omega
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun i _ ↦ rev i)
    (fun i hi ↦ by
      simp only [SimpleGraph.mem_neighborFinset] at hi ⊢
      have hi' : (hddmGraph n).Adj ⟨3 ^ n - 1 - r.val, by omega⟩ (rev (rev i)) := by
        simpa only [hrr] using hi
      exact (hddmGraph_adj_reflect n r (rev i)).mp hi')
    (fun i₁ _ i₂ _ h ↦ by have hv := congrArg Fin.val h; dsimp [rev] at hv; ext; omega)
    (fun i hi ↦ ⟨rev i, by
      simp only [SimpleGraph.mem_neighborFinset] at hi ⊢
      exact (hddmGraph_adj_reflect n r i).mpr hi, hrr i⟩)

/-- Every vertex in generation $n \ge 1$ has degree at least $1$. -/
theorem hddmGraph_degree_pos {n : ℕ} (hn : 1 ≤ n) (j : Fin (3 ^ n)) :
    1 ≤ (hddmGraph n).degree j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rw [hddmGraph_degree_one_eq]; omega
  | succ m ih =>
    by_cases hj1 : j.val < 3 ^ (m + 1)
    · let r : Fin (3 ^ (m + 1)) := ⟨j.val, hj1⟩
      rw [show j = ⟨r.val, lt_three_pow_succ r.isLt⟩ from rfl, hddmGraph_degree_succ_left (m + 1) r]
      exact le_trans (ih r) (Nat.le_add_right _ _)
    · by_cases hj2 : j.val < 2 * 3 ^ (m + 1)
      · let r : Fin (3 ^ (m + 1)) := ⟨j.val - 3 ^ (m + 1), by omega⟩
        rw [show j = ⟨3 ^ (m + 1) + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ from
            Fin.ext (by dsimp [r]; omega), hddmGraph_degree_succ_mid (m + 1) r]
        have := ih r; omega
      · have hjlt : j.val < 3 * 3 ^ (m + 1) := by
          have := j.isLt
          have hpow : 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by ring
          omega
        let r : Fin (3 ^ (m + 1)) := ⟨j.val - 2 * 3 ^ (m + 1), by omega⟩
        rw [show j = ⟨2 * 3 ^ (m + 1) + r.val,
            two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩ from Fin.ext (by dsimp [r]; omega),
          hddmGraph_degree_succ_right (m + 1) r]
        exact le_trans (ih r) (Nat.le_add_right _ _)

/-- The leftmost vertex $0$ has degree $1$ for every $n \ge 1$. -/
theorem hddmGraph_degree_zero {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).degree ⟨0, Nat.one_le_pow n 3 (by decide)⟩ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => rw [hddmGraph_degree_one_eq]; simp [ternaryDigit_zero]
  | succ m ih =>
    let r : Fin (3 ^ (m + 1)) := ⟨0, Nat.one_le_pow (m + 1) 3 (by decide)⟩
    have h0 : (⟨0, Nat.one_le_pow (m + 2) 3 (by decide)⟩ : Fin (3 ^ (m + 2))) =
        ⟨r.val, lt_three_pow_succ r.isLt⟩ := rfl
    rw [h0, hddmGraph_degree_succ_left (m + 1) r, ih, hddmLinkVec_zero_site (by omega)]

/-- The rightmost vertex $3^n - 1$ has degree $1$ for every $n \ge 1$. -/
theorem hddmGraph_degree_last {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).degree ⟨3 ^ n - 1, by have := Nat.one_le_pow n 3 (by decide); omega⟩ = 1 := by
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have heq : (⟨3 ^ n - 1, by omega⟩ : Fin (3 ^ n)) = ⟨3 ^ n - 1 - 0, by omega⟩ := by ext; simp
  rw [heq, hddmGraph_degree_reflect n ⟨0, h1⟩, hddmGraph_degree_zero hn]

/-- The central vertex `hddmCenter n` has degree $2$ for every $n \ge 1$. -/
theorem hddmGraph_degree_center {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).degree ⟨hddmCenter n, hddmCenter_lt n⟩ = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [hddmGraph_degree_one_eq]
    have hc : hddmCenter 1 = 1 := by simp [hddmCenter_def]
    simp [hc, ternaryDigit_zero]
  | succ m ih =>
    let r : Fin (3 ^ (m + 1)) := ⟨hddmCenter (m + 1), hddmCenter_lt (m + 1)⟩
    have hce : (⟨hddmCenter (m + 2), hddmCenter_lt (m + 2)⟩ : Fin (3 ^ (m + 2))) =
        ⟨3 ^ (m + 1) + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩ :=
      Fin.ext (hddmCenter_succ (m + 1))
    have h3 : 3 ≤ 3 ^ (m + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 1)
    have hc := two_mul_hddmCenter_add_one (m + 1)
    have hr0 : r.val ≠ 0 := by dsimp [r]; omega
    have hrl : r.val ≠ 3 ^ (m + 1) - 1 := by dsimp [r]; omega
    rw [hce, hddmGraph_degree_succ_mid (m + 1) r, ih]; simp [hr0, hrl]

end Papers.arxiv_2202_05125

end
