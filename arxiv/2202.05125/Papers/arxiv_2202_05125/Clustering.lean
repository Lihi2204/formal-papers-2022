module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_05125.DegreeDistribution

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clustering Coefficients and Mean Clustering Limit for the HDDM Visibility Graph

This module formalizes the local and mean clustering coefficients of the HDDM horizontal
visibility graph `hddmGraph n` from Section II.B (`main.tex:168-218`) of Jonas Berx,
*"Hierarchical deposition and scale-free networks: a visibility algorithm approach"*
(`arXiv:2202.05125v1`), proved under standard Lean axioms:

1. **Degree-dependent clustering function**:
   `hddmClusteringByDegree`, branch identities for $k \le 1$, even $k \ge 2$, and odd $k \ge 3$,
   and the hierarchical scaling limit $\lim_{k \to \infty} k C(k) = 2$
   (`tendsto_degree_mul_hddmClusteringByDegree`).
2. **Induced path structure on $S_n = \{r \mid v^{(n)}_r = 1\}$**: `sum_linkSet_adj` and
   `sum_linkSet_adj_of_mem`, showing that $S_n$ induces a path of $2^n$ vertices
   ($2^n - 1$ edges) with endpoints `hddmCenter n` and $3^n - 1$.
3. **Exact triangle counts and vertex clustering coefficients**: simultaneous induction proving
   `hddmGraph_triangleCountAt_center`, `hddmGraph_vertexClusteringCoeff_center`,
   `hddmGraph_triangleCountAt_even`, `hddmGraph_triangleCountAt_odd`, and
   `hddmGraph_vertexClusteringCoeff_eq_byDegree`.
4. **Degree-averaged clustering and Table I (`tbl:clustering`)**: `hddmDegreeAvgClustering`,
   evaluations `hddmClustering_table_values`, and spectrum/clustering entries across generations
   $n = 1, \dots, 5$.
5. **Mean clustering**:
   `hddmGraph_localClusteringCoeff_eq`, `hddmGraph_localClusteringCoeff_ne_sum_byDegree`,
   `hddmMeanClusteringLimit`, `tendsto_hddmGraph_localClusteringCoeff`, and numerical bounds
   `0.6418 < hddmMeanClusteringLimit < 0.6419`.

## Source correspondence

-  (`main.tex:190-195`): `hddmClusteringByDegree`,
  `hddmGraph_vertexClusteringCoeff_eq_byDegree`, `hddmGraph_vertexClusteringCoeff_even_mem`,
  `hddmGraph_vertexClusteringCoeff_odd_mem`, `tendsto_degree_mul_hddmClusteringByDegree`.
- Table I `tbl:clustering` (`main.tex:169-188`): `hddmDegreeAvgClustering`,
  `hddmDegreeAvgClustering_one_two`, `hddmDegreeAvgClustering_eq_byDegree`,
  `hddmClustering_table_values`.
-  (`main.tex:198-203`): `hddmGraph_localClusteringCoeff_eq`,
  `hddmGraph_localClusteringCoeff_ne_sum_byDegree`.
-  (`main.tex:205-218`): `hddmMeanClusteringLimit`,
  `tendsto_hddmGraph_localClusteringCoeff`, `hddmMeanClusteringLimit_bounds`.

## Formalization Notes

- For every $n \ge 1$, `hddmCenter n` has degree $2$ and $0$ triangles
  (`hddmGraph_vertexClusteringCoeff_center`), whereas non-center degree-$2$ nodes have
  clustering $1$. Eq.  (`main.tex:198-203`) omits the resulting
  $-3^{-n}$ offset from `localClusteringCoeff` (`hddmGraph_localClusteringCoeff_ne_sum_byDegree`,
  `hddmGraph_localClusteringCoeff_eq`), though $-3^{-n} \to 0$ as $n \to \infty$.
-/

public section

namespace Papers.arxiv_2202_05125

open Filter Topology

/-! ### 1. Degree-Dependent Clustering Function  -/

/-- Closed-form clustering coefficient $C(k)$ for non-center
vertices of degree $k$ in `hddmGraph n`: $0$ for $k \le 1$, $2 / k$ for even $k \ge 2$, and
$2(k - 2) / (k(k - 1))$ for odd $k \ge 3$. -/
noncomputable def hddmClusteringByDegree (k : ℕ) : ℝ :=
  if k ≤ 1 then 0
  else if Even k then 2 / (k : ℝ)
  else 2 * ((k : ℝ) - 2) / ((k : ℝ) * ((k : ℝ) - 1))

/-- Definitional unfolding of `hddmClusteringByDegree`. -/
theorem hddmClusteringByDegree_def (k : ℕ) :
    hddmClusteringByDegree k =
      if k ≤ 1 then 0
      else if Even k then 2 / (k : ℝ)
      else 2 * ((k : ℝ) - 2) / ((k : ℝ) * ((k : ℝ) - 1)) := by rfl

/-- Base value $C(0) = 0$. -/
@[simp] theorem hddmClusteringByDegree_zero : hddmClusteringByDegree 0 = 0 := by
  simp [hddmClusteringByDegree_def]

/-- Base value $C(1) = 0$. -/
@[simp] theorem hddmClusteringByDegree_one : hddmClusteringByDegree 1 = 0 := by
  simp [hddmClusteringByDegree_def]

/-- Non-center degree-$2$ value $C(2) = 1$. -/
@[simp] theorem hddmClusteringByDegree_two : hddmClusteringByDegree 2 = 1 := by
  norm_num [hddmClusteringByDegree_def]

/-- Non-center degree-$3$ value $C(3) = 1 / 3$. -/
@[simp] theorem hddmClusteringByDegree_three : hddmClusteringByDegree 3 = 1 / 3 := by
  rw [hddmClusteringByDegree_def]
  have hnot1 : ¬ (3 : ℕ) ≤ 1 := by decide
  have hnoteven : ¬ Even (3 : ℕ) := by decide
  simp only [hnot1, hnoteven, ↓reduceIte]; norm_num

/-- For every even $k \ge 2$, `hddmClusteringByDegree k = 2 / k`. -/
theorem hddmClusteringByDegree_even {k : ℕ} (hk2 : 2 ≤ k) (hk : Even k) :
    hddmClusteringByDegree k = 2 / (k : ℝ) := by
  have hk1 : ¬ k ≤ 1 := by omega
  simp [hddmClusteringByDegree_def, hk1, hk]

/-- For every odd $k \ge 3$, `hddmClusteringByDegree k = 2(k - 2) / (k(k - 1))`. -/
theorem hddmClusteringByDegree_odd {k : ℕ} (hk3 : 3 ≤ k) (hk : Odd k) :
    hddmClusteringByDegree k = 2 * ((k : ℝ) - 2) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hk1 : ¬ k ≤ 1 := by omega
  have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
  simp [hddmClusteringByDegree_def, hk1, hne]

/-- Nonnegativity of `hddmClusteringByDegree k` for all $k \in \mathbb{N}$. -/
theorem hddmClusteringByDegree_nonneg (k : ℕ) : 0 ≤ hddmClusteringByDegree k := by
  rw [hddmClusteringByDegree_def]
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    exact div_nonneg (by linarith) (by nlinarith)

/-- Upper bound `hddmClusteringByDegree k ≤ 1` for all $k \in \mathbb{N}$. -/
theorem hddmClusteringByDegree_le_one (k : ℕ) : hddmClusteringByDegree k ≤ 1 := by
  rw [hddmClusteringByDegree_def]
  split_ifs with h1 h2
  · norm_num
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    exact div_le_one_of_le₀ hk2 (by linarith)
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
      have hne : k ≠ 2 := fun h ↦ h2 (by subst h; decide)
      exact_mod_cast (by omega : 3 ≤ k)
    have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    rw [div_le_one hden_pos]; nlinarith

/-- Hierarchical scaling law $\lim_{k \to \infty} k \, C(k) = 2$. -/
theorem tendsto_degree_mul_hddmClusteringByDegree :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * hddmClusteringByDegree k) atTop (𝓝 2) := by
  have hinv : Tendsto (fun k : ℕ ↦ (2 : ℝ) - 2 / ((k : ℝ) - 1)) atTop (𝓝 2) := by
    have hsub : Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_const_nhds.div_atTop hsub)
  have hcases : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) * hddmClusteringByDegree k = 2 ∨
        (k : ℝ) * hddmClusteringByDegree k = 2 - 2 / ((k : ℝ) - 1) := by
    intro k hk
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    rcases Nat.even_or_odd k with hev | hod
    · exact Or.inl (by rw [hddmClusteringByDegree_even hk hev, mul_div_cancel₀ _ hk_ne])
    · refine Or.inr ?_
      have hk3 : 3 ≤ k := by
        have h2 : k ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hod
        omega
      rw [hddmClusteringByDegree_odd hk3 hod]; field_simp; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 2] with k hk <;>
    · have hpos : 0 ≤ 2 / ((k : ℝ) - 1) :=
        div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k)))
      rcases hcases k hk with h | h <;> linarith

/-! ### 2. Induced Path Structure on the Link Set $S_n$ -/

private def leftIdx {n : ℕ} (r : Fin (3 ^ n)) : Fin (3 ^ (n + 1)) :=
  ⟨r.val, lt_three_pow_succ r.isLt⟩
private def midIdx {n : ℕ} (r : Fin (3 ^ n)) : Fin (3 ^ (n + 1)) :=
  ⟨3 ^ n + r.val, three_pow_add_lt_three_pow_succ r.isLt⟩
private def rightIdx {n : ℕ} (r : Fin (3 ^ n)) : Fin (3 ^ (n + 1)) :=
  ⟨2 * 3 ^ n + r.val, two_mul_three_pow_add_lt_three_pow_succ r.isLt⟩

private lemma leftIdx_eq {n : ℕ} (r : Fin (3 ^ n)) :
    leftIdx r = ⟨0 * 3 ^ n + r.val, by have := lt_three_pow_succ r.isLt; omega⟩ :=
  Fin.ext (by simp [leftIdx])
private lemma midIdx_eq {n : ℕ} (r : Fin (3 ^ n)) :
    midIdx r = ⟨1 * 3 ^ n + r.val, by have := three_pow_add_lt_three_pow_succ r.isLt; omega⟩ :=
  Fin.ext (by simp [midIdx])
private lemma rightIdx_eq {n : ℕ} (r : Fin (3 ^ n)) : rightIdx r =
    ⟨2 * 3 ^ n + r.val, by have := two_mul_three_pow_add_lt_three_pow_succ r.isLt; omega⟩ :=
  Fin.ext (by simp [rightIdx])

private lemma hddmLinkVec_succ_leftIdx {n : ℕ} (r : Fin (3 ^ n)) :
    hddmLinkVec (n + 1) (leftIdx r) = 0 := hddmLinkVec_succ_left (leftIdx r) r.isLt
private lemma hddmLinkVec_succ_midIdx {n : ℕ} (r : Fin (3 ^ n)) :
    hddmLinkVec (n + 1) (midIdx r) = hddmLinkVec n r := hddmLinkVec_succ_mid r
private lemma hddmLinkVec_succ_rightIdx {n : ℕ} (r : Fin (3 ^ n)) :
    hddmLinkVec (n + 1) (rightIdx r) = hddmLinkVec n r := hddmLinkVec_succ_right r

private lemma sum_fin_three_pow_one {α : Type*} [AddCommMonoid α] (f : Fin (3 ^ 1) → α) :
    ∑ j : Fin (3 ^ 1), f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  let e : Fin (3 ^ 1) ≃ Fin 3 := finCongr (by decide : 3 ^ 1 = 3)
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_three]; rfl

private lemma sum_fin_three_pow_succ {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin (3 ^ (n + 1)) → α) :
    ∑ i : Fin (3 ^ (n + 1)), f i =
      (∑ u : Fin (3 ^ n), f (leftIdx u)) +
      (∑ u : Fin (3 ^ n), f (midIdx u)) +
      (∑ u : Fin (3 ^ n), f (rightIdx u)) := by
  let g : ℕ → α := fun m ↦ if hm : m < 3 ^ (n + 1) then f ⟨m, hm⟩ else 0
  have h1 : ∑ i : Fin (3 ^ (n + 1)), f i = ∑ m ∈ Finset.range (3 ^ (n + 1)), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
  have hpow : 3 ^ (n + 1) = (3 ^ n + 3 ^ n) + 3 ^ n := by ring
  conv_lhs => rw [h1, hpow, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;> refine Finset.sum_congr rfl fun u _ ↦ ?_
    · simp [g, leftIdx, lt_three_pow_succ u.isLt]
    · simp [g, midIdx, three_pow_add_lt_three_pow_succ u.isLt]
  · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show 3 ^ n + 3 ^ n + u.val = 2 * 3 ^ n + u.val by ring]
    simp [g, rightIdx, two_mul_three_pow_add_lt_three_pow_succ u.isLt]

private lemma sum_prod_fin_three_pow_succ (n : ℕ)
    (f : Fin (3 ^ (n + 1)) → Fin (3 ^ (n + 1)) → ℕ) :
    (∑ u : Fin (3 ^ (n + 1)), ∑ w : Fin (3 ^ (n + 1)), f u w) =
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (leftIdx u) (leftIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (leftIdx u) (midIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (leftIdx u) (rightIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (midIdx u) (leftIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (midIdx u) (midIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (midIdx u) (rightIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (rightIdx u) (leftIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (rightIdx u) (midIdx w)) +
      (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n), f (rightIdx u) (rightIdx w)) := by
  have hinner : ∀ u : Fin (3 ^ (n + 1)),
      (∑ w : Fin (3 ^ (n + 1)), f u w) =
        (∑ w : Fin (3 ^ n), f u (leftIdx w)) +
        (∑ w : Fin (3 ^ n), f u (midIdx w)) +
        (∑ w : Fin (3 ^ n), f u (rightIdx w)) := fun u ↦ sum_fin_three_pow_succ n (f u)
  simp_rw [hinner]
  rw [sum_fin_three_pow_succ n]
  simp only [Finset.sum_add_distrib]; ring

private lemma sum_ite_eq_val_one {N : ℕ} (P : Prop) [Decidable P] (k : ℕ) (hk : k < N) :
    (∑ u : Fin N, if P ∧ u.val = k then (1 : ℕ) else 0) = if P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro u _ hne; simp [show u.val ≠ k from fun h ↦ hne (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp [hP]

private lemma hddmGraph_adj_iff_matrix_eq_one (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph n).Adj u v ↔ hddmAdjMatrix n u v = 1 := by
  rw [hddmAdjMatrix_apply]
  by_cases h : (hddmGraph n).Adj u v <;> simp [h, -hddmGraph_adj]

private lemma hddmGraph_adj_one_iff (a b : Fin (3 ^ 1)) :
    (hddmGraph 1).Adj a b ↔
      (a.val = 1 ∧ (b.val = 0 ∨ b.val = 2)) ∨
        (b.val = 1 ∧ (a.val = 0 ∨ a.val = 2)) := by
  rw [hddmGraph_adj_iff_matrix_eq_one, hddmAdjMatrix_one]
  fin_cases a <;> fin_cases b <;> decide

private lemma hddmGraph_adj_left_left (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (leftIdx u) (leftIdx v) ↔ (hddmGraph n).Adj u v := by
  rw [hddmGraph_adj_iff_matrix_eq_one, hddmGraph_adj_iff_matrix_eq_one,
    leftIdx_eq u, leftIdx_eq v, hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨0, by decide⟩ u v]
  rfl

private lemma hddmGraph_adj_mid_mid (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (midIdx u) (midIdx v) ↔ (hddmGraph n).Adj u v := by
  rw [hddmGraph_adj_iff_matrix_eq_one, hddmGraph_adj_iff_matrix_eq_one,
    midIdx_eq u, midIdx_eq v, hddmAdjMatrix_succ_apply n ⟨1, by decide⟩ ⟨1, by decide⟩ u v]
  rfl

private lemma hddmGraph_adj_right_right (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (rightIdx u) (rightIdx v) ↔ (hddmGraph n).Adj u v := by
  rw [hddmGraph_adj_iff_matrix_eq_one, hddmGraph_adj_iff_matrix_eq_one,
    rightIdx_eq u, rightIdx_eq v, hddmAdjMatrix_succ_apply n ⟨2, by decide⟩ ⟨2, by decide⟩ u v]
  rfl

private lemma hddmGraph_adj_left_mid (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (leftIdx u) (midIdx v) ↔
      v.val = 0 ∧ hddmLinkVec n u = 1 := by
  rw [hddmGraph_adj_iff_matrix_eq_one, leftIdx_eq u, midIdx_eq v,
    hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨1, by decide⟩ u v]
  change (hddmBlockC n).transpose u v = 1 ↔ _
  rw [Matrix.transpose_apply, hddmBlockC_apply]
  split_ifs with hv0 <;> simp [hv0]

private lemma hddmGraph_adj_mid_left (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (midIdx u) (leftIdx v) ↔
      u.val = 0 ∧ hddmLinkVec n v = 1 := by
  rw [(hddmGraph (n + 1)).adj_comm, hddmGraph_adj_left_mid]

private lemma hddmGraph_adj_mid_right (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (midIdx u) (rightIdx v) ↔
      u.val = 3 ^ n - 1 ∧ hddmLinkVec n ⟨3 ^ n - 1 - v.val, by omega⟩ = 1 := by
  rw [hddmGraph_adj_iff_matrix_eq_one, midIdx_eq u]
  have hmat := hddmAdjMatrix_succ_apply n ⟨1, by decide⟩ ⟨2, by decide⟩ u v
  change hddmAdjMatrix (n + 1) ⟨1 * 3 ^ n + u.val, _⟩ (rightIdx v) =
    (hddmBlockB n).transpose u v at hmat
  rw [hmat, Matrix.transpose_apply, hddmBlockB_apply]
  have hcond : (u.val + 1 = 3 ^ n) ↔ (u.val = 3 ^ n - 1) := by
    have := u.isLt; have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); omega
  split_ifs with h1
  · simp [hcond.mp h1]
  · simp [show u.val ≠ 3 ^ n - 1 from fun heq ↦ h1 (hcond.mpr heq)]

private lemma hddmGraph_adj_right_mid (n : ℕ) (u v : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).Adj (rightIdx u) (midIdx v) ↔
      v.val = 3 ^ n - 1 ∧ hddmLinkVec n ⟨3 ^ n - 1 - u.val, by omega⟩ = 1 := by
  rw [(hddmGraph (n + 1)).adj_comm, hddmGraph_adj_mid_right]

private lemma hddmGraph_not_adj_left_right (n : ℕ) (u v : Fin (3 ^ n)) :
    ¬ (hddmGraph (n + 1)).Adj (leftIdx u) (rightIdx v) := by
  rw [hddmGraph_adj_iff_matrix_eq_one, leftIdx_eq u]
  have hmat := hddmAdjMatrix_succ_apply n ⟨0, by decide⟩ ⟨2, by decide⟩ u v
  change hddmAdjMatrix (n + 1) ⟨0 * 3 ^ n + u.val, _⟩ (rightIdx v) = 0 at hmat
  rw [hmat]; decide

private lemma hddmGraph_not_adj_right_left (n : ℕ) (u v : Fin (3 ^ n)) :
    ¬ (hddmGraph (n + 1)).Adj (rightIdx u) (leftIdx v) := fun h ↦
  hddmGraph_not_adj_left_right n v u (((hddmGraph (n + 1)).adj_comm _ _).mp h)

/-- Total number of ordered edges inside the link-vector set $S_n = \{r \mid v^{(n)}_r = 1\}$
equals $2(2^n - 1)$ for every $n \in \mathbb{N}$ ($S_n$ induces a path of $2^n$ vertices). -/
theorem sum_linkSet_adj (n : ℕ) :
    (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if hddmLinkVec n u = 1 ∧ hddmLinkVec n w = 1 ∧ (hddmGraph n).Adj u w then 1 else 0) =
      2 * (2 ^ n - 1) := by
  induction n with
  | zero =>
    have h0 : ∑ u : Fin (3 ^ 0), ∑ w : Fin (3 ^ 0),
        (if hddmLinkVec 0 u = 1 ∧ hddmLinkVec 0 w = 1 ∧
          (hddmGraph 0).Adj u w then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
        have huw : u = w := Fin.ext (by have := u.isLt; have := w.isLt; omega)
        subst huw; simp
    rw [h0]; decide
  | succ n ih =>
    rw [sum_prod_fin_three_pow_succ n]
    simp only [hddmLinkVec_succ_leftIdx, zero_ne_one, false_and, and_false, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add]
    have hMM : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
        if hddmLinkVec (n + 1) (midIdx u) = 1 ∧ hddmLinkVec (n + 1) (midIdx w) = 1 ∧
            (hddmGraph (n + 1)).Adj (midIdx u) (midIdx w) then 1 else 0) = 2 * (2 ^ n - 1) := by
      rw [← ih]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [hddmLinkVec_succ_midIdx, hddmGraph_adj_mid_mid]
    have hRR : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
        if hddmLinkVec (n + 1) (rightIdx u) = 1 ∧ hddmLinkVec (n + 1) (rightIdx w) = 1 ∧
            (hddmGraph (n + 1)).Adj (rightIdx u) (rightIdx w) then 1 else 0) =
        2 * (2 ^ n - 1) := by
      rw [← ih]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [hddmLinkVec_succ_rightIdx, hddmGraph_adj_right_right]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    let rLast : Fin (3 ^ n) := ⟨3 ^ n - 1, by omega⟩
    let rC : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
    have hMR : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
        if hddmLinkVec (n + 1) (midIdx u) = 1 ∧ hddmLinkVec (n + 1) (rightIdx w) = 1 ∧
            (hddmGraph (n + 1)).Adj (midIdx u) (rightIdx w) then 1 else 0) = 1 := by
      have hterm : ∀ u w : Fin (3 ^ n),
          (if hddmLinkVec (n + 1) (midIdx u) = 1 ∧ hddmLinkVec (n + 1) (rightIdx w) = 1 ∧
              (hddmGraph (n + 1)).Adj (midIdx u) (rightIdx w) then 1 else 0) =
            if u = rLast ∧ w = rC then 1 else 0 := fun u w ↦ by
        simp only [hddmLinkVec_succ_midIdx, hddmLinkVec_succ_rightIdx]
        refine if_congr ⟨fun ⟨_, hw1, hadj⟩ ↦ ?_, fun ⟨hu, hw⟩ ↦ ?_⟩ rfl rfl
        · obtain ⟨huL, hwr⟩ := (hddmGraph_adj_mid_right n u w).mp hadj
          exact ⟨Fin.ext huL, Fin.ext ((hddmLinkVec_reflect_center_iff n w).mp ⟨hw1, hwr⟩)⟩
        · subst hu hw
          have hvr := (hddmLinkVec_reflect_center_iff n rC).mpr rfl
          exact ⟨hddmLinkVec_last n, hvr.1,
            (hddmGraph_adj_mid_right n rLast rC).mpr ⟨rfl, hvr.2⟩⟩
      simp_rw [hterm, ite_and]; simp
    have hRM : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
        if hddmLinkVec (n + 1) (rightIdx u) = 1 ∧ hddmLinkVec (n + 1) (midIdx w) = 1 ∧
            (hddmGraph (n + 1)).Adj (rightIdx u) (midIdx w) then 1 else 0) = 1 := by
      refine Eq.trans ?_ hMR; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ if_congr ?_ rfl rfl
      rw [(hddmGraph (n + 1)).adj_comm]; tauto
    rw [hMM, hMR, hRM, hRR]
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- Every vertex $r \in S_n$ ($n \ge 1$) has $1$ neighbor in $S_n$ if $r$ is an endpoint
(`hddmCenter n` or $3^n - 1$) and $2$ neighbors in $S_n$ otherwise. -/
theorem sum_linkSet_adj_of_mem {n : ℕ} (hn : 1 ≤ n) {r : Fin (3 ^ n)}
    (hr : hddmLinkVec n r = 1) :
    (∑ u : Fin (3 ^ n),
      if hddmLinkVec n u = 1 ∧ (hddmGraph n).Adj r u then 1 else 0) =
      if r.val = hddmCenter n ∨ r.val = 3 ^ n - 1 then 1 else 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    suffices h1 : ∀ s : Fin (3 ^ 1), hddmLinkVec 1 s = 1 →
        (∑ u : Fin (3 ^ 1), if hddmLinkVec 1 u = 1 ∧ (hddmGraph 1).Adj s u then 1 else 0) =
          if s.val = hddmCenter 1 ∨ s.val = 3 ^ 1 - 1 then 1 else 2 from h1 r hr
    intro s hs
    have hc : hddmCenter 1 = 1 := by simp [hddmCenter_def]
    rw [sum_fin_three_pow_one, hc]
    simp_rw [hddmLinkVec_one, hddmGraph_adj_one_iff]
    rw [hddmLinkVec_one] at hs
    fin_cases s <;> first | exact absurd hs (by decide) | decide
  | succ m ih =>
    have hk : 1 ≤ m + 1 := by omega
    have hpow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
    have h3k : 3 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
    have hck := two_mul_hddmCenter_add_one (m + 1)
    have hcs := hddmCenter_succ (m + 1)
    have hL : ∑ u : Fin (3 ^ (m + 1)),
        (if hddmLinkVec (m + 2) (leftIdx u) = 1 ∧
            (hddmGraph (m + 2)).Adj r (leftIdx u) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [hddmLinkVec_succ_leftIdx u]
    have hr1 : ¬ r.val < 3 ^ (m + 1) := fun h ↦ by
      rw [hddmLinkVec_succ_left r h] at hr; exact absurd hr (by decide)
    by_cases hr2 : r.val < 2 * 3 ^ (m + 1)
    · let s : Fin (3 ^ (m + 1)) := ⟨r.val - 3 ^ (m + 1), by omega⟩
      have hreq : r = midIdx s := Fin.ext (by dsimp [midIdx, s]; omega)
      have hr_val : r.val = 3 ^ (m + 1) + s.val := by dsimp [s]; omega
      have hs : hddmLinkVec (m + 1) s = 1 := by
        rw [hreq, hddmLinkVec_succ_midIdx s] at hr; exact hr
      have hM : ∑ u : Fin (3 ^ (m + 1)),
          (if hddmLinkVec (m + 2) (midIdx u) = 1 ∧
              (hddmGraph (m + 2)).Adj r (midIdx u) then 1 else 0) =
          if s.val = hddmCenter (m + 1) ∨ s.val = 3 ^ (m + 1) - 1 then 1 else 2 := by
        rw [← ih hs]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hreq]; simp only [hddmLinkVec_succ_midIdx u, hddmGraph_adj_mid_mid]
      have hR : ∑ u : Fin (3 ^ (m + 1)),
          (if hddmLinkVec (m + 2) (rightIdx u) = 1 ∧
              (hddmGraph (m + 2)).Adj r (rightIdx u) then 1 else 0) =
          if s.val = 3 ^ (m + 1) - 1 then 1 else 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
          (sum_ite_eq_val_one _ (hddmCenter (m + 1)) (hddmCenter_lt _))
        rw [hreq]; simp only [hddmLinkVec_succ_rightIdx u, hddmGraph_adj_mid_right]
        refine if_congr ⟨fun ⟨hu1, hsL, hur⟩ ↦
          ⟨hsL, (hddmLinkVec_reflect_center_iff (m + 1) u).mp ⟨hu1, hur⟩⟩,
          fun ⟨hsL, huC⟩ ↦ ?_⟩ rfl rfl
        have huc := (hddmLinkVec_reflect_center_iff (m + 1) u).mpr huC
        exact ⟨huc.1, hsL, huc.2⟩
      rw [sum_fin_three_pow_succ (m + 1), hL, zero_add, hM, hR]
      have hnot_last : r.val ≠ 3 ^ (m + 2) - 1 := by
        have := s.isLt; rw [hr_val, hpow3]; omega
      have hcenter_iff : (r.val = hddmCenter (m + 2)) ↔ (s.val = hddmCenter (m + 1)) := by
        rw [hr_val, hcs]; omega
      simp only [hnot_last, or_false, hcenter_iff]; split_ifs <;> omega
    · have hrlt : r.val < 3 * 3 ^ (m + 1) := by have := r.isLt; omega
      let s : Fin (3 ^ (m + 1)) := ⟨r.val - 2 * 3 ^ (m + 1), by omega⟩
      have hreq : r = rightIdx s := Fin.ext (by dsimp [rightIdx, s]; omega)
      have hr_val : r.val = 2 * 3 ^ (m + 1) + s.val := by dsimp [s]; omega
      have hs : hddmLinkVec (m + 1) s = 1 := by
        rw [hreq, hddmLinkVec_succ_rightIdx s] at hr; exact hr
      have hM : ∑ u : Fin (3 ^ (m + 1)),
          (if hddmLinkVec (m + 2) (midIdx u) = 1 ∧
              (hddmGraph (m + 2)).Adj r (midIdx u) then 1 else 0) =
          if s.val = hddmCenter (m + 1) then 1 else 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
          (sum_ite_eq_val_one _ (3 ^ (m + 1) - 1) (by omega))
        rw [hreq]; simp only [hddmLinkVec_succ_midIdx u, hddmGraph_adj_right_mid]
        refine if_congr ⟨fun ⟨_, huL, hsr⟩ ↦
          ⟨(hddmLinkVec_reflect_center_iff (m + 1) s).mp ⟨hs, hsr⟩, huL⟩,
          fun ⟨hsC, huL⟩ ↦ ?_⟩ rfl rfl
        have hsc := (hddmLinkVec_reflect_center_iff (m + 1) s).mpr hsC
        rw [show u = ⟨3 ^ (m + 1) - 1, by omega⟩ from Fin.ext huL]
        exact ⟨hddmLinkVec_last (m + 1), rfl, hsc.2⟩
      have hR : ∑ u : Fin (3 ^ (m + 1)),
          (if hddmLinkVec (m + 2) (rightIdx u) = 1 ∧
              (hddmGraph (m + 2)).Adj r (rightIdx u) then 1 else 0) =
          if s.val = hddmCenter (m + 1) ∨ s.val = 3 ^ (m + 1) - 1 then 1 else 2 := by
        rw [← ih hs]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hreq]; simp only [hddmLinkVec_succ_rightIdx u, hddmGraph_adj_right_right]
      rw [sum_fin_three_pow_succ (m + 1), hL, zero_add, hM, hR]
      have hnot_center : r.val ≠ hddmCenter (m + 2) := by
        have := hddmCenter_lt (m + 1); rw [hr_val, hcs]; omega
      have hlast_iff : (r.val = 3 ^ (m + 2) - 1) ↔ (s.val = 3 ^ (m + 1) - 1) := by
        rw [hr_val, hpow3]; omega
      simp only [hnot_center, false_or, hlast_iff]; split_ifs <;> omega

/-! ### 3. Exact Triangle Counts and Vertex Clustering Coefficients -/

/-- Reflection symmetry $j' \mapsto 3^n - 1 - j'$ preserves the triangle count
`triangleCountAt` in `hddmGraph n`. -/
theorem hddmGraph_triangleCountAt_reflect (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph n).triangleCountAt ⟨3 ^ n - 1 - r.val, by omega⟩ =
      (hddmGraph n).triangleCountAt r := by
  let rev : Fin (3 ^ n) → Fin (3 ^ n) := fun i ↦ ⟨3 ^ n - 1 - i.val, by omega⟩
  have hrr : ∀ i, rev (rev i) = i := fun i ↦ by ext; dsimp [rev]; omega
  rw [SimpleGraph.triangleCountAt_def, SimpleGraph.triangleCountAt_def]
  change (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph n).Adj u (rev r) ∧ (hddmGraph n).Adj (rev r) w ∧
          (hddmGraph n).Adj w u then 1 else 0) = _
  refine Finset.sum_bij (fun u _ ↦ rev u) (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ u₂ _ h ↦ by have hv := congrArg Fin.val h; dsimp [rev] at hv; ext; omega)
    (fun u _ ↦ ⟨rev u, Finset.mem_univ _, hrr u⟩) fun u _ ↦ ?_
  refine Finset.sum_bij (fun w _ ↦ rev w) (fun _ _ ↦ Finset.mem_univ _)
    (fun w₁ _ w₂ _ h ↦ by have hv := congrArg Fin.val h; dsimp [rev] at hv; ext; omega)
    (fun w _ ↦ ⟨rev w, Finset.mem_univ _, hrr w⟩) fun w _ ↦ ?_
  have hadj1 : (hddmGraph n).Adj u (rev r) ↔ (hddmGraph n).Adj (rev u) r := by
    have h1 := hddmGraph_adj_reflect n (rev u) r
    change (hddmGraph n).Adj (rev (rev u)) (rev r) ↔ _ at h1; rwa [hrr u] at h1
  have hadj2 : (hddmGraph n).Adj (rev r) w ↔ (hddmGraph n).Adj r (rev w) := by
    have h2 := hddmGraph_adj_reflect n r (rev w)
    change (hddmGraph n).Adj (rev r) (rev (rev w)) ↔ _ at h2; rwa [hrr w] at h2
  have hadj3 : (hddmGraph n).Adj w u ↔ (hddmGraph n).Adj (rev w) (rev u) :=
    (hddmGraph_adj_reflect n w u).symm
  simp only [hadj1, hadj2, hadj3]

private lemma sum_triangle_block_eq_zero {n : ℕ} {v : Fin (3 ^ (n + 1))}
    (f g : Fin (3 ^ n) → Fin (3 ^ (n + 1)))
    (hdisj : (∀ u, ¬ (hddmGraph (n + 1)).Adj (f u) v) ∨
      (∀ w, ¬ (hddmGraph (n + 1)).Adj v (g w))) :
    (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (f u) v ∧ (hddmGraph (n + 1)).Adj v (g w) ∧
          (hddmGraph (n + 1)).Adj (g w) (f u) then 1 else 0) = 0 :=
  Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
    rcases hdisj with hf | hg
    · simp only [hf u, false_and, ↓reduceIte]
    · simp only [hg w, false_and, and_false, ↓reduceIte]

private lemma sum_triangle_block_self {n : ℕ} (f : Fin (3 ^ n) → Fin (3 ^ (n + 1)))
    (hadj : ∀ u v, (hddmGraph (n + 1)).Adj (f u) (f v) ↔ (hddmGraph n).Adj u v)
    (r : Fin (3 ^ n)) :
    (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (f u) (f r) ∧ (hddmGraph (n + 1)).Adj (f r) (f w) ∧
          (hddmGraph (n + 1)).Adj (f w) (f u) then 1 else 0) =
      (hddmGraph n).triangleCountAt r := by
  rw [SimpleGraph.triangleCountAt_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [hadj]

private lemma triangleCountAt_leftIdx (n : ℕ) (r : Fin (3 ^ n)) :
    (hddmGraph (n + 1)).triangleCountAt (leftIdx r) =
      (hddmGraph n).triangleCountAt r +
        if hddmLinkVec n r = 1 then
          2 * ∑ u : Fin (3 ^ n),
            if hddmLinkVec n u = 1 ∧ (hddmGraph n).Adj r u then 1 else 0
        else 0 := by
  rw [SimpleGraph.triangleCountAt_def, sum_prod_fin_three_pow_succ n]
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hLM : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (leftIdx u) (leftIdx r) ∧
          (hddmGraph (n + 1)).Adj (leftIdx r) (midIdx w) ∧
          (hddmGraph (n + 1)).Adj (midIdx w) (leftIdx u) then 1 else 0) =
      if hddmLinkVec n r = 1 then
        ∑ u : Fin (3 ^ n), if hddmLinkVec n u = 1 ∧ (hddmGraph n).Adj r u then 1 else 0
      else 0 := by
    have hinner : ∀ u : Fin (3 ^ n), (∑ w : Fin (3 ^ n),
        if (hddmGraph (n + 1)).Adj (leftIdx u) (leftIdx r) ∧
            (hddmGraph (n + 1)).Adj (leftIdx r) (midIdx w) ∧
            (hddmGraph (n + 1)).Adj (midIdx w) (leftIdx u) then 1 else 0) =
        if hddmLinkVec n r = 1 ∧ hddmLinkVec n u = 1 ∧
          (hddmGraph n).Adj r u then 1 else 0 := fun u ↦ by
      refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ if_congr ?_ rfl rfl)
        (sum_ite_eq_val_one _ 0 h1)
      simp only [hddmGraph_adj_left_left, hddmGraph_adj_left_mid, hddmGraph_adj_mid_left,
        (hddmGraph n).adj_comm]; tauto
    simp_rw [hinner]
    by_cases hr : hddmLinkVec n r = 1 <;>
      simp only [hr, true_and, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hML : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (midIdx u) (leftIdx r) ∧
          (hddmGraph (n + 1)).Adj (leftIdx r) (leftIdx w) ∧
          (hddmGraph (n + 1)).Adj (leftIdx w) (midIdx u) then 1 else 0) =
      if hddmLinkVec n r = 1 then
        ∑ u : Fin (3 ^ n), if hddmLinkVec n u = 1 ∧ (hddmGraph n).Adj r u then 1 else 0
      else 0 := by
    rw [← hLM, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ if_congr ?_ rfl rfl
    simp only [hddmGraph_adj_left_left, hddmGraph_adj_left_mid, hddmGraph_adj_mid_left,
      (hddmGraph n).adj_comm]; tauto
  have hMM : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (midIdx u) (leftIdx r) ∧
          (hddmGraph (n + 1)).Adj (leftIdx r) (midIdx w) ∧
          (hddmGraph (n + 1)).Adj (midIdx w) (midIdx u) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp only [hddmGraph_adj_mid_left, hddmGraph_adj_left_mid, hddmGraph_adj_mid_mid]
      split_ifs with hc
      · have huw : w = u := Fin.ext (by omega)
        subst huw; exact absurd hc.2.2 ((hddmGraph n).loopless.irrefl w)
      · rfl
  have hLR := fun w ↦ hddmGraph_not_adj_left_right n r w
  have hRL := fun u ↦ hddmGraph_not_adj_right_left n u r
  rw [sum_triangle_block_self leftIdx (hddmGraph_adj_left_left n) r, hLM,
    sum_triangle_block_eq_zero leftIdx rightIdx (Or.inr hLR), hML, hMM,
    sum_triangle_block_eq_zero midIdx rightIdx (Or.inr hLR),
    sum_triangle_block_eq_zero rightIdx leftIdx (Or.inl hRL),
    sum_triangle_block_eq_zero rightIdx midIdx (Or.inl hRL),
    sum_triangle_block_eq_zero rightIdx rightIdx (Or.inl hRL)]
  split_ifs <;> ring

private lemma triangleCountAt_midIdx_interior {n : ℕ} {r : Fin (3 ^ n)} (hr0 : r.val ≠ 0)
    (hrl : r.val ≠ 3 ^ n - 1) :
    (hddmGraph (n + 1)).triangleCountAt (midIdx r) = (hddmGraph n).triangleCountAt r := by
  rw [SimpleGraph.triangleCountAt_def, sum_prod_fin_three_pow_succ n]
  have hL1 := fun x h ↦ hr0 ((hddmGraph_adj_left_mid n x r).mp h).1
  have hL2 := fun x h ↦ hr0 ((hddmGraph_adj_mid_left n r x).mp h).1
  have hR1 := fun x h ↦ hrl ((hddmGraph_adj_right_mid n x r).mp h).1
  have hR2 := fun x h ↦ hrl ((hddmGraph_adj_mid_right n r x).mp h).1
  rw [sum_triangle_block_eq_zero leftIdx leftIdx (Or.inl hL1),
    sum_triangle_block_eq_zero leftIdx midIdx (Or.inl hL1),
    sum_triangle_block_eq_zero leftIdx rightIdx (Or.inl hL1),
    sum_triangle_block_eq_zero midIdx leftIdx (Or.inr hL2),
    sum_triangle_block_self midIdx (hddmGraph_adj_mid_mid n) r,
    sum_triangle_block_eq_zero midIdx rightIdx (Or.inr hR2),
    sum_triangle_block_eq_zero rightIdx leftIdx (Or.inl hR1),
    sum_triangle_block_eq_zero rightIdx midIdx (Or.inl hR1),
    sum_triangle_block_eq_zero rightIdx rightIdx (Or.inl hR1)]
  ring

private lemma triangleCountAt_midIdx_zero {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph (n + 1)).triangleCountAt (midIdx ⟨0, Nat.one_le_pow n 3 (by decide)⟩) =
      2 * (2 ^ n - 1) := by
  have h3 : 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
  let z : Fin (3 ^ n) := ⟨0, Nat.one_le_pow n 3 (by decide)⟩
  have hzl : z.val ≠ 3 ^ n - 1 := by dsimp [z]; omega
  rw [SimpleGraph.triangleCountAt_def, sum_prod_fin_three_pow_succ n]
  have hLL : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (leftIdx u) (midIdx z) ∧
          (hddmGraph (n + 1)).Adj (midIdx z) (leftIdx w) ∧
          (hddmGraph (n + 1)).Adj (leftIdx w) (leftIdx u) then 1 else 0) =
      2 * (2 ^ n - 1) := by
    rw [← sum_linkSet_adj n]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hddmGraph_adj_left_mid, hddmGraph_adj_mid_left, hddmGraph_adj_left_left, z,
      true_and, (hddmGraph n).adj_comm]
  have hLM : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (leftIdx u) (midIdx z) ∧
          (hddmGraph (n + 1)).Adj (midIdx z) (midIdx w) ∧
          (hddmGraph (n + 1)).Adj (midIdx w) (leftIdx u) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp only [hddmGraph_adj_left_mid, hddmGraph_adj_mid_mid, hddmGraph_adj_mid_left]
      split_ifs with hc
      · have hwz : z = w := Fin.ext (by dsimp [z]; omega)
        subst hwz; exact absurd hc.2.1 ((hddmGraph n).loopless.irrefl z)
      · rfl
  have hML : (∑ u : Fin (3 ^ n), ∑ w : Fin (3 ^ n),
      if (hddmGraph (n + 1)).Adj (midIdx u) (midIdx z) ∧
          (hddmGraph (n + 1)).Adj (midIdx z) (leftIdx w) ∧
          (hddmGraph (n + 1)).Adj (leftIdx w) (midIdx u) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp only [hddmGraph_adj_mid_mid, hddmGraph_adj_mid_left, hddmGraph_adj_left_mid]
      split_ifs with hc
      · have huz : u = z := Fin.ext (by dsimp [z]; omega)
        subst huz; exact absurd hc.1 ((hddmGraph n).loopless.irrefl z)
      · rfl
  have hMM : (hddmGraph n).triangleCountAt z = 0 := by
    have hle := (hddmGraph n).triangleCountAt_le_degree_mul_pred z
    rw [hddmGraph_degree_zero hn] at hle; omega
  have hR1 := fun x h ↦ hzl ((hddmGraph_adj_right_mid n x z).mp h).1
  have hR2 := fun x h ↦ hzl ((hddmGraph_adj_mid_right n z x).mp h).1
  rw [hLL, hLM, sum_triangle_block_eq_zero leftIdx rightIdx (Or.inr hR2), hML,
    sum_triangle_block_self midIdx (hddmGraph_adj_mid_mid n) z, hMM,
    sum_triangle_block_eq_zero midIdx rightIdx (Or.inr hR2),
    sum_triangle_block_eq_zero rightIdx leftIdx (Or.inl hR1),
    sum_triangle_block_eq_zero rightIdx midIdx (Or.inl hR1),
    sum_triangle_block_eq_zero rightIdx rightIdx (Or.inl hR1)]
  ring

private lemma hddm_triangle_ind (n : ℕ) (hn : 1 ≤ n) :
    ∀ j : Fin (3 ^ n),
      (j.val = hddmCenter n → (hddmGraph n).triangleCountAt j = 0) ∧
      (j.val ≠ hddmCenter n → Even ((hddmGraph n).degree j) →
        (hddmGraph n).triangleCountAt j = 2 * ((hddmGraph n).degree j - 1)) ∧
      (Odd ((hddmGraph n).degree j) → 3 ≤ (hddmGraph n).degree j →
        (hddmGraph n).triangleCountAt j = 2 * ((hddmGraph n).degree j - 2)) ∧
      (hddmLinkVec n j = 1 → j.val ≠ hddmCenter n → j.val ≠ 3 ^ n - 1 →
        Odd ((hddmGraph n).degree j) ∧ 3 ≤ (hddmGraph n).degree j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    intro j
    have hc : hddmCenter 1 = 1 := by simp [hddmCenter_def]
    have htri : ∀ x : Fin (3 ^ 1), (hddmGraph 1).triangleCountAt x = 0 := fun x ↦ by
      rw [SimpleGraph.triangleCountAt_def, sum_fin_three_pow_one]
      simp_rw [sum_fin_three_pow_one]
      fin_cases x <;> simp only [hddmGraph_adj_one_iff] <;> decide
    have hd0 : (hddmGraph 1).degree ⟨0, by decide⟩ = 1 := hddmGraph_degree_zero (by decide)
    have hd1 : (hddmGraph 1).degree ⟨1, by decide⟩ = 2 := by
      rw [show (⟨1, by decide⟩ : Fin (3 ^ 1)) = ⟨hddmCenter 1, hddmCenter_lt 1⟩ from
        Fin.ext (by simp [hc])]
      exact hddmGraph_degree_center (n := 1) (by decide)
    have hd2 : (hddmGraph 1).degree ⟨2, by decide⟩ = 1 :=
      hddmGraph_degree_last (n := 1) (by decide)
    fin_cases j
    · exact ⟨fun h ↦ by simp [hc] at h, fun _ h ↦ absurd h (by rw [hd0]; decide),
        fun _ h ↦ by rw [hd0] at h; omega, fun h _ _ ↦ by simp [hddmLinkVec_one] at h⟩
    · exact ⟨fun _ ↦ htri _, fun h _ ↦ by simp [hc] at h,
        fun h _ ↦ absurd h (by rw [hd1]; decide), fun _ h _ ↦ by simp [hc] at h⟩
    · exact ⟨fun h ↦ by simp [hc] at h, fun _ h ↦ absurd h (by rw [hd2]; decide),
        fun _ h ↦ by rw [hd2] at h; omega, fun _ _ h ↦ by simp at h⟩
  | succ m ih =>
    have hk : 1 ≤ m + 1 := by omega
    have hpow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
    have h3k : 3 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
    have hck := two_mul_hddmCenter_add_one (m + 1)
    have hcs := hddmCenter_succ (m + 1)
    have h2even : Even (2 ^ (m + 1)) := Nat.even_pow.mpr ⟨by decide, by omega⟩
    have h2ge2 : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    have hleft_all : ∀ r : Fin (3 ^ (m + 1)),
        ((leftIdx r).val ≠ hddmCenter (m + 2) → Even ((hddmGraph (m + 2)).degree (leftIdx r)) →
          (hddmGraph (m + 2)).triangleCountAt (leftIdx r) =
            2 * ((hddmGraph (m + 2)).degree (leftIdx r) - 1)) ∧
        (Odd ((hddmGraph (m + 2)).degree (leftIdx r)) →
          3 ≤ (hddmGraph (m + 2)).degree (leftIdx r) →
          (hddmGraph (m + 2)).triangleCountAt (leftIdx r) =
            2 * ((hddmGraph (m + 2)).degree (leftIdx r) - 2)) := fun r ↦ by
      have hdegL : (hddmGraph (m + 2)).degree (leftIdx r) =
          (hddmGraph (m + 1)).degree r + hddmLinkVec (m + 1) r :=
        hddmGraph_degree_succ_left (m + 1) r
      have htriL := triangleCountAt_leftIdx (m + 1) r
      obtain ⟨iha, ihb, ihc, ihd⟩ := ih r
      by_cases hv : hddmLinkVec (m + 1) r = 1
      · rw [hv, sum_linkSet_adj_of_mem hk hv] at htriL; rw [hv] at hdegL
        by_cases hrc : r.val = hddmCenter (m + 1)
        · have hdr : (hddmGraph (m + 1)).degree r = 2 := by
            rw [show r = ⟨hddmCenter (m + 1), hddmCenter_lt (m + 1)⟩ from Fin.ext hrc]
            exact hddmGraph_degree_center hk
          rw [hdegL, hdr]; rw [iha hrc, hrc] at htriL
          simp only [true_or, ↓reduceIte, zero_add, mul_one] at htriL
          exact ⟨fun _ h ↦ absurd h (by decide), fun _ _ ↦ by rw [htriL]⟩
        · by_cases hrl : r.val = 3 ^ (m + 1) - 1
          · have hdr : (hddmGraph (m + 1)).degree r = 1 := by
              rw [show r = ⟨3 ^ (m + 1) - 1, by omega⟩ from Fin.ext hrl]
              exact hddmGraph_degree_last hk
            have htri_r : (hddmGraph (m + 1)).triangleCountAt r = 0 := by
              have hle := (hddmGraph (m + 1)).triangleCountAt_le_degree_mul_pred r
              rw [hdr] at hle; omega
            rw [hdegL, hdr]; rw [htri_r, hrl] at htriL
            simp only [or_true, ↓reduceIte, zero_add, mul_one] at htriL
            exact ⟨fun _ _ ↦ by rw [htriL], fun h _ ↦ absurd h (by decide)⟩
          · obtain ⟨hodd_r, h3_r⟩ := ihd hv hrc hrl
            have htri_val : (hddmGraph (m + 2)).triangleCountAt (leftIdx r) =
                2 * (hddmGraph (m + 1)).degree r := by
              rw [htriL, ihc hodd_r h3_r]; simp only [hrc, hrl, or_self, ↓reduceIte]; omega
            have hnot_odd : ¬ Odd ((hddmGraph (m + 2)).degree (leftIdx r)) :=
              Nat.not_odd_iff_even.mpr (by rw [hdegL]; exact hodd_r.add_one)
            exact ⟨fun _ _ ↦ by rw [htri_val, hdegL]; omega, fun h _ ↦ absurd h hnot_odd⟩
      · have hrc : r.val ≠ hddmCenter (m + 1) := fun h ↦ hv <| by
          rw [show r = ⟨hddmCenter (m + 1), hddmCenter_lt (m + 1)⟩ from Fin.ext h]
          exact hddmLinkVec_center (m + 1)
        simp only [hv, ↓reduceIte, add_zero] at htriL
        rw [hddmLinkVec_eq_zero_of_ne_one hv, add_zero] at hdegL
        exact ⟨fun _ h ↦ by rw [htriL, hdegL]; exact ihb hrc (by rwa [← hdegL]),
          fun h h3 ↦ by rw [htriL, hdegL]; exact ihc (by rwa [← hdegL]) (by rwa [← hdegL])⟩
    intro j
    by_cases hj1 : j.val < 3 ^ (m + 1)
    · let r : Fin (3 ^ (m + 1)) := ⟨j.val, hj1⟩
      rw [show j = leftIdx r from Fin.ext rfl]
      have hnotC : (leftIdx r).val ≠ hddmCenter (m + 2) := by
        rw [hcs]; dsimp [leftIdx]; have := r.isLt; omega
      have hnotV : hddmLinkVec (m + 2) (leftIdx r) ≠ 1 := by
        rw [hddmLinkVec_succ_leftIdx r]; decide
      exact ⟨fun h ↦ absurd h hnotC, (hleft_all r).1, (hleft_all r).2,
        fun h1 _ _ ↦ absurd h1 hnotV⟩
    · by_cases hj2 : j.val < 2 * 3 ^ (m + 1)
      · let r : Fin (3 ^ (m + 1)) := ⟨j.val - 3 ^ (m + 1), by omega⟩
        rw [show j = midIdx r from Fin.ext (by dsimp [midIdx, r]; omega)]
        have hc_iff : ((midIdx r).val = hddmCenter (m + 2)) ↔ (r.val = hddmCenter (m + 1)) := by
          change 3 ^ (m + 1) + r.val = hddmCenter (m + 2) ↔ _; rw [hcs]; omega
        let z0 : Fin (3 ^ (m + 1)) := ⟨0, Nat.one_le_pow (m + 1) 3 (by decide)⟩
        have hdeg_z0 : (hddmGraph (m + 2)).degree (midIdx z0) = 1 + 2 ^ (m + 1) := by
          have hd : (hddmGraph (m + 2)).degree (midIdx z0) = _ :=
            hddmGraph_degree_succ_mid (m + 1) z0
          rw [hd, hddmGraph_degree_zero hk]
          simp [z0, show z0.val ≠ 3 ^ (m + 1) - 1 by dsimp [z0]; omega]
        by_cases hr0 : r.val = 0
        · have hre : r = z0 := Fin.ext hr0
          have hdegM : (hddmGraph (m + 2)).degree (midIdx r) = 1 + 2 ^ (m + 1) := by
            rw [hre, hdeg_z0]
          have htriM : (hddmGraph (m + 2)).triangleCountAt (midIdx r) =
              2 * (2 ^ (m + 1) - 1) := by rw [hre]; exact triangleCountAt_midIdx_zero hk
          have hoddM : Odd ((hddmGraph (m + 2)).degree (midIdx r)) := by
            rw [hdegM, Nat.odd_iff]; obtain ⟨t, ht⟩ := h2even; omega
          have hv0 : hddmLinkVec (m + 2) (midIdx r) ≠ 1 := by
            rw [hddmLinkVec_succ_midIdx r, hre, hddmLinkVec_zero_site hk]; decide
          exact ⟨fun h ↦ by rw [hc_iff] at h; omega,
            fun _ hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hoddM),
            fun _ _ ↦ by rw [htriM, hdegM]; omega, fun h1 _ _ ↦ absurd h1 hv0⟩
        · by_cases hrl : r.val = 3 ^ (m + 1) - 1
          · have href : midIdx r =
                ⟨3 ^ (m + 2) - 1 - (midIdx z0).val, by have := (midIdx z0).isLt; omega⟩ := by
              ext; dsimp [midIdx, z0]; rw [hpow3]; omega
            have hdegM : (hddmGraph (m + 2)).degree (midIdx r) = 1 + 2 ^ (m + 1) := by
              rw [href, hddmGraph_degree_reflect, hdeg_z0]
            have htriM : (hddmGraph (m + 2)).triangleCountAt (midIdx r) =
                2 * (2 ^ (m + 1) - 1) := by
              rw [href, hddmGraph_triangleCountAt_reflect]; exact triangleCountAt_midIdx_zero hk
            have hoddM : Odd ((hddmGraph (m + 2)).degree (midIdx r)) := by
              rw [hdegM, Nat.odd_iff]; obtain ⟨t, ht⟩ := h2even; omega
            exact ⟨fun h ↦ by rw [hc_iff] at h; omega,
              fun _ hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hoddM),
              fun _ _ ↦ by rw [htriM, hdegM]; omega, fun _ _ _ ↦ ⟨hoddM, by rw [hdegM]; omega⟩⟩
          · have hdegM : (hddmGraph (m + 2)).degree (midIdx r) =
                (hddmGraph (m + 1)).degree r := by
              have hd : (hddmGraph (m + 2)).degree (midIdx r) = _ :=
                hddmGraph_degree_succ_mid (m + 1) r
              rw [hd]; simp [hr0, hrl]
            have htriM := triangleCountAt_midIdx_interior hr0 hrl
            obtain ⟨iha, ihb, ihc, ihd⟩ := ih r
            exact ⟨fun h ↦ by rw [htriM]; exact iha (hc_iff.mp h),
              fun hne _ ↦ by
                rw [htriM, hdegM]; exact ihb (fun h ↦ hne (hc_iff.mpr h)) (by rwa [← hdegM]),
              fun _ _ ↦ by
                rw [htriM, hdegM]; exact ihc (by rwa [← hdegM]) (by rwa [← hdegM]),
              fun h1 hne _ ↦ by
                rw [hddmLinkVec_succ_midIdx r] at h1; rw [hdegM]
                exact ihd h1 (fun h ↦ hne (hc_iff.mpr h)) hrl⟩
      · have hjlt : j.val < 3 * 3 ^ (m + 1) := by have := j.isLt; omega
        let r : Fin (3 ^ (m + 1)) := ⟨j.val - 2 * 3 ^ (m + 1), by omega⟩
        rw [show j = rightIdx r from Fin.ext (by dsimp [rightIdx, r]; omega)]
        let r' : Fin (3 ^ (m + 1)) := ⟨3 ^ (m + 1) - 1 - r.val, by omega⟩
        have href : rightIdx r =
            ⟨3 ^ (m + 2) - 1 - (leftIdx r').val, by have := (leftIdx r').isLt; omega⟩ := by
          ext; dsimp [rightIdx, leftIdx, r']; rw [hpow3]; omega
        have hdegR : (hddmGraph (m + 2)).degree (rightIdx r) =
            (hddmGraph (m + 2)).degree (leftIdx r') := by rw [href, hddmGraph_degree_reflect]
        have htriR : (hddmGraph (m + 2)).triangleCountAt (rightIdx r) =
            (hddmGraph (m + 2)).triangleCountAt (leftIdx r') := by
          rw [href, hddmGraph_triangleCountAt_reflect]
        have hnotCR : (rightIdx r).val ≠ hddmCenter (m + 2) := by
          rw [hcs]; dsimp [rightIdx]; have := hddmCenter_lt (m + 1); omega
        have hnotCL : (leftIdx r').val ≠ hddmCenter (m + 2) := by
          rw [hcs]; dsimp [leftIdx]; have := r'.isLt; omega
        obtain ⟨hlb, hlc⟩ := hleft_all r'
        refine ⟨fun h ↦ absurd h hnotCR,
          fun _ _ ↦ by rw [htriR, hdegR]; exact hlb hnotCL (by rwa [← hdegR]),
          fun _ _ ↦ by rw [htriR, hdegR]; exact hlc (by rwa [← hdegR]) (by rwa [← hdegR]),
          fun h1 _ hnl ↦ ?_⟩
        rw [hddmLinkVec_succ_rightIdx r] at h1
        have hrl : r.val ≠ 3 ^ (m + 1) - 1 := fun h ↦ hnl <| by
          dsimp [rightIdx]; rw [hpow3]; omega
        have hdeg_eq : (hddmGraph (m + 2)).degree (rightIdx r) = _ :=
          hddmGraph_degree_succ_right (m + 1) r
        by_cases hrc : r.val = hddmCenter (m + 1)
        · have hdr : (hddmGraph (m + 1)).degree r = 2 := by
            rw [show r = ⟨hddmCenter (m + 1), hddmCenter_lt (m + 1)⟩ from Fin.ext hrc]
            exact hddmGraph_degree_center hk
          have hvr' : hddmLinkVec (m + 1) ⟨3 ^ (m + 1) - 1 - r.val, by omega⟩ = 1 := by
            change hddmLinkVec (m + 1) r' = 1
            rw [show r' = ⟨hddmCenter (m + 1), hddmCenter_lt (m + 1)⟩ from
              Fin.ext (by dsimp [r']; rw [hrc]; omega)]
            exact hddmLinkVec_center (m + 1)
          rw [hdeg_eq, hdr, hvr']; exact ⟨by decide, by decide⟩
        · have hvr' : hddmLinkVec (m + 1) ⟨3 ^ (m + 1) - 1 - r.val, by omega⟩ = 0 :=
            hddmLinkVec_eq_zero_of_ne_one fun h ↦
              hrc ((hddmLinkVec_reflect_center_iff (m + 1) r).mp ⟨h1, h⟩)
          rw [hdeg_eq, hvr', add_zero]; exact (ih r).2.2.2 h1 hrc hrl

/-- The central site `hddmCenter n` ($n \ge 1$) belongs to zero triangles in `hddmGraph n`. -/
theorem hddmGraph_triangleCountAt_center {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).triangleCountAt ⟨hddmCenter n, hddmCenter_lt n⟩ = 0 :=
  (hddm_triangle_ind n hn ⟨hddmCenter n, hddmCenter_lt n⟩).1 rfl

/-- The central site `hddmCenter n` ($n \ge 1$) has vertex clustering coefficient $0$. -/
theorem hddmGraph_vertexClusteringCoeff_center {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).vertexClusteringCoeff ⟨hddmCenter n, hddmCenter_lt n⟩ = 0 := by
  rw [SimpleGraph.vertexClusteringCoeff_def, hddmGraph_triangleCountAt_center hn, Nat.cast_zero,
    zero_div]

/-- Every non-center vertex $j$ of even degree in `hddmGraph n` ($n \ge 1$) has ordered triangle
count $2(\deg j - 1)$. -/
theorem hddmGraph_triangleCountAt_even {n : ℕ} (hn : 1 ≤ n) {j : Fin (3 ^ n)}
    (hj : j.val ≠ hddmCenter n) (heven : Even ((hddmGraph n).degree j)) :
    (hddmGraph n).triangleCountAt j = 2 * ((hddmGraph n).degree j - 1) :=
  (hddm_triangle_ind n hn j).2.1 hj heven

/-- Every vertex $j$ of odd degree $k \ge 3$ in `hddmGraph n` ($n \ge 1$) has ordered triangle
count $2(\deg j - 2)$. -/
theorem hddmGraph_triangleCountAt_odd {n : ℕ} (hn : 1 ≤ n) {j : Fin (3 ^ n)}
    (hodd : Odd ((hddmGraph n).degree j)) (h3 : 3 ≤ (hddmGraph n).degree j) :
    (hddmGraph n).triangleCountAt j = 2 * ((hddmGraph n).degree j - 2) :=
  (hddm_triangle_ind n hn j).2.2.1 hodd h3

/-- Exact vertex clustering coefficient formula: every non-center
vertex $j$ in `hddmGraph n` ($n \ge 1$) satisfies `vertexClusteringCoeff j = C(deg j)`. -/
theorem hddmGraph_vertexClusteringCoeff_eq_byDegree {n : ℕ} (hn : 1 ≤ n) {j : Fin (3 ^ n)}
    (hj : j.val ≠ hddmCenter n) :
    (hddmGraph n).vertexClusteringCoeff j =
      hddmClusteringByDegree ((hddmGraph n).degree j) := by
  set k := (hddmGraph n).degree j
  have hk1 : 1 ≤ k := hddmGraph_degree_pos hn j
  rcases eq_or_ne k 1 with hk_eq | hne1
  · rw [SimpleGraph.vertexClusteringCoeff_eq_zero_of_degree_le_one _ (by omega),
      hk_eq, hddmClusteringByDegree_one]
  · have hk2 : 2 ≤ k := by omega
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rcases Nat.even_or_odd k with hev | hod
    · rw [SimpleGraph.vertexClusteringCoeff_def, hddmClusteringByDegree_even hk2 hev]
      change ((hddmGraph n).triangleCountAt j : ℝ) / ((k * (k - 1) : ℕ) : ℝ) = 2 / (k : ℝ)
      rw [hddmGraph_triangleCountAt_even hn hj hev]
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      push_cast; rw [hkm1]
      have hkne : (k : ℝ) ≠ 0 := by linarith
      have hkm1ne : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · have hk3 : 3 ≤ k := by
        have hne2 : k ≠ 2 := fun h ↦ by rw [h] at hod; exact absurd hod (by decide)
        omega
      rw [SimpleGraph.vertexClusteringCoeff_def, hddmClusteringByDegree_odd hk3 hod]
      change ((hddmGraph n).triangleCountAt j : ℝ) / ((k * (k - 1) : ℕ) : ℝ) =
        2 * ((k : ℝ) - 2) / ((k : ℝ) * ((k : ℝ) - 1))
      rw [hddmGraph_triangleCountAt_odd hn hod hk3]
      have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast; rw [hkm1, hkm2]

/-- Every vertex of degree $1$ in `hddmGraph n` has clustering coefficient $0$. -/
theorem hddmGraph_vertexClusteringCoeff_of_degree_one {n : ℕ} {j : Fin (3 ^ n)}
    (hdeg : (hddmGraph n).degree j = 1) :
    (hddmGraph n).vertexClusteringCoeff j = 0 :=
  SimpleGraph.vertexClusteringCoeff_eq_zero_of_degree_le_one _ (by omega)

/-- Every non-center vertex with even degree $k \in \Lambda^{(n)}_{\mathrm{even}} \cup \{2\}$
has clustering coefficient $2 / k$. -/
theorem hddmGraph_vertexClusteringCoeff_even_mem {n : ℕ} (hn : 1 ≤ n) {j : Fin (3 ^ n)}
    (hj : j.val ≠ hddmCenter n)
    (hk : (hddmGraph n).degree j = 2 ∨ (hddmGraph n).degree j ∈ hddmEvenDegrees n) :
    (hddmGraph n).vertexClusteringCoeff j = 2 / ((hddmGraph n).degree j : ℝ) := by
  rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hj]
  rcases hk with h2 | hev
  · rw [h2, hddmClusteringByDegree_two]; norm_num
  · rw [hddmEvenDegrees_def, Finset.mem_image] at hev
    rcases hev with ⟨m, hm, hmeq⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩
    have h2t : 2 ≤ 2 ^ (t + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ t + 1)
    exact hddmClusteringByDegree_even (by rw [← hmeq]; omega)
      (by rw [← hmeq, pow_succ']; exact ⟨1 + 2 ^ t, by ring⟩)

/-- Every vertex with odd degree $k \in \Lambda^{(n)}_{\mathrm{odd}}$ has clustering coefficient
$2(k - 2) / (k(k - 1))$. -/
theorem hddmGraph_vertexClusteringCoeff_odd_mem {n : ℕ} (hn : 1 ≤ n) {j : Fin (3 ^ n)}
    (hk : (hddmGraph n).degree j ∈ hddmOddDegrees n) :
    (hddmGraph n).vertexClusteringCoeff j =
      2 * (((hddmGraph n).degree j : ℝ) - 2) /
        (((hddmGraph n).degree j : ℝ) * (((hddmGraph n).degree j : ℝ) - 1)) := by
  rw [hddmOddDegrees_def, Finset.mem_image] at hk
  rcases hk with ⟨m, hm, hmeq⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hneC : j.val ≠ hddmCenter n := fun h ↦ by
    have hd2 : (hddmGraph n).degree j = 2 := by
      rw [show j = ⟨hddmCenter n, hddmCenter_lt n⟩ from Fin.ext h]
      exact hddmGraph_degree_center hn
    rw [← hmeq, pow_succ'] at hd2; omega
  rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hneC,
    hddmClusteringByDegree_odd (by rw [← hmeq, pow_succ']; omega)
      (by rw [← hmeq, pow_succ']; exact ⟨2 ^ t, by ring⟩)]

/-! ### 4. Degree-Averaged Clustering and Table I (`tbl:clustering`) -/

/-- Degree-averaged clustering coefficient $C^{(n)}(k)$ over all vertices of degree $k$ in
`hddmGraph n` ($0$ if no vertex has degree $k$). -/
noncomputable def hddmDegreeAvgClustering (n k : ℕ) : ℝ :=
  let S := Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k
  if S.card = 0 then 0
  else (∑ j ∈ S, (hddmGraph n).vertexClusteringCoeff j) / (S.card : ℝ)

/-- Definitional unfolding of `hddmDegreeAvgClustering`. -/
theorem hddmDegreeAvgClustering_def (n k : ℕ) :
    hddmDegreeAvgClustering n k =
      let S := Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k
      if S.card = 0 then 0
      else (∑ j ∈ S, (hddmGraph n).vertexClusteringCoeff j) / (S.card : ℝ) := by rfl

/-- Every degree $k \in K^{(n)}$ ($n \ge 1$) has strictly positive probability
$P^{(n)}(k) > 0$. -/
theorem hddmDegreeProb_pos_of_mem {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ hddmDegreeSpectrum n) :
    0 < hddmDegreeProb n k := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [hddmDegreeSpectrum_def, le_refl, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp
  · have hn2 : 2 ≤ n := by omega
    rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ by omega)] at hk
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
      hddmEvenDegrees_def, Finset.mem_image, Finset.mem_Icc] at hk
    rcases hk with ((rfl | rfl) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · rw [hddmDegreeProb_one hn2]; positivity
    · rw [hddmDegreeProb_two hn2]; norm_num
    · rcases eq_or_ne m 1 with rfl | hm1
      · rw [show 1 + 2 ^ 1 = 3 by decide, hddmDegreeProb_three hn2, div_pow,
          show (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        have h3ne : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
        have hp2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n - 1)
        rw [show (2 : ℝ) ^ (n - 1) / (3 : ℝ) ^ (n - 1) - 2 / (3 * (3 : ℝ) ^ (n - 1)) =
          (3 * (2 : ℝ) ^ (n - 1) - 2) / (3 * (3 : ℝ) ^ (n - 1)) by field_simp]
        exact div_pos (by linarith) (by positivity)
      · rw [hddmDegreeProb_one_add_two_pow (by omega) hm.2]; positivity
    · rcases eq_or_ne m 1 with rfl | hm1
      · rw [show 2 + 2 ^ 1 = 4 by decide, hddmDegreeProb_four hn2]
        have hle : (2 / 3 : ℝ) ^ (n - 1) ≤ (2 / 3 : ℝ) ^ 2 := by
          rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        linarith [show (0 : ℝ) < 1 / (3 : ℝ) ^ n by positivity,
          show (2 / 3 : ℝ) ^ 2 = 4 / 9 by norm_num]
      · let l := m + 1
        have hln : l ≤ n - 1 := by omega
        rw [show 2 + 2 ^ m = 2 + 2 ^ (l - 1) by rfl,
          hddmDegreeProb_two_add_two_pow (by omega : 3 ≤ l) hln]
        have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
        have hfac : (2 : ℝ) ^ (-(l : ℤ)) * (2 / 3 : ℝ) ^ n =
            (2 / 3 : ℝ) ^ (n - l) * (3 : ℝ) ^ (-(l : ℤ)) := by
          rw [show (2 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ (n - l) * (2 / 3 : ℝ) ^ l by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]]
          simp only [div_pow, zpow_neg, zpow_natCast]; field_simp
        have hlt1 : (2 / 3 : ℝ) ^ (n - l) < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) (by omega : n - l ≠ 0)
        rw [hfac]; nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (-(l : ℤ)) by positivity]

private lemma card_filter_hddmDeg_pos {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ hddmDegreeSpectrum n) :
    0 < (Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card := by
  have hprob := hddmDegreeProb_pos_of_mem hn hk
  rw [← empirical_hddmDegree_eq_hddmDegreeProb hn k] at hprob
  by_contra hle
  rw [show (Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card = 0 by
    omega] at hprob
  norm_num at hprob

private lemma card_filter_hddmDeg_two {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = 2).card =
      3 ^ (n - 1) := by
  have hprob2 : hddmDegreeProb n 2 = 1 / 3 := by
    rcases eq_or_ne n 1 with rfl | hn1
    · exact hddmDegreeProb_one_two
    · exact hddmDegreeProb_two (by omega)
  have hemp := empirical_hddmDegree_eq_hddmDegreeProb hn 2
  rw [hprob2, show ((3 ^ n : ℕ) : ℝ) = 3 * (3 : ℝ) ^ (n - 1) by
    push_cast; rw [← pow_succ', Nat.sub_add_cancel hn]] at hemp
  have h3m : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hmul := congrArg (· * (3 * (3 : ℝ) ^ (n - 1))) hemp
  exact Nat.cast_injective (R := ℝ) (by
    change ((Finset.univ.filter fun j : Fin (3 ^ n) ↦
      (hddmGraph n).degree j = 2).card : ℝ) = ((3 ^ (n - 1) : ℕ) : ℝ)
    push_cast; field_simp at hmul; linarith)

/-- Degree-averaged clustering coefficient of degree $2$ vertices in `hddmGraph n` ($n \ge 1$)
equals $1 - 3^{-(n-1)}$ (equal to $0$ at $n = 1$ and tending to $1$ as $n \to \infty$). -/
theorem hddmDegreeAvgClustering_two {n : ℕ} (hn : 1 ≤ n) :
    hddmDegreeAvgClustering n 2 = 1 - 1 / (3 : ℝ) ^ (n - 1) := by
  let S := Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = 2
  let c : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hddmGraph_degree_center hn⟩
  have hS_ne : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨c, hc_mem⟩
  have hS_card : (S.card : ℝ) = (3 : ℝ) ^ (n - 1) := by
    have hcard : S.card = 3 ^ (n - 1) := card_filter_hddmDeg_two hn
    rw [hcard]; push_cast; rfl
  have h3m_ne : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hsum : ∑ j ∈ S, (hddmGraph n).vertexClusteringCoeff j = (S.card : ℝ) - 1 := by
    rw [← Finset.add_sum_erase _ _ hc_mem, hddmGraph_vertexClusteringCoeff_center hn, zero_add]
    have hconst : ∀ j ∈ S.erase c, (hddmGraph n).vertexClusteringCoeff j = 1 := fun j hj ↦ by
      have hjv : j.val ≠ hddmCenter n := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hjdeg : (hddmGraph n).degree j = 2 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hjv, hjdeg, hddmClusteringByDegree_two]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hc_mem, Nat.cast_sub (Finset.card_pos.mpr ⟨c, hc_mem⟩),
      Nat.cast_one]
  rw [hddmDegreeAvgClustering_def]; dsimp only
  split_ifs with h0
  · exact (hS_ne h0).elim
  · rw [hsum, hS_card]; field_simp

/-- At generation $n = 1$, the central vertex is the sole degree-$2$ node, so
$C^{(1)}(2) = 0$. -/
theorem hddmDegreeAvgClustering_one_two : hddmDegreeAvgClustering 1 2 = 0 := by
  rw [hddmDegreeAvgClustering_two (le_refl 1)]; norm_num

/-- For every degree $k \in K^{(n)} \setminus \{2\}$ ($n \ge 1$), the degree-averaged
clustering coefficient equals $C(k)$. -/
theorem hddmDegreeAvgClustering_eq_byDegree {n k : ℕ} (hn : 1 ≤ n) (hk2 : k ≠ 2)
    (hk : k ∈ hddmDegreeSpectrum n) :
    hddmDegreeAvgClustering n k = hddmClusteringByDegree k := by
  let S := Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k
  have hne0 : S.card ≠ 0 := Nat.ne_of_gt (card_filter_hddmDeg_pos hn hk)
  have hS_neR : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
  have hconst : ∀ j ∈ S, (hddmGraph n).vertexClusteringCoeff j = hddmClusteringByDegree k := by
    intro j hj
    have hdeg : (hddmGraph n).degree j = k := (Finset.mem_filter.mp hj).2
    have hjv : j.val ≠ hddmCenter n := fun h ↦ hk2 <| hdeg.symm.trans <| by
      rw [show j = ⟨hddmCenter n, hddmCenter_lt n⟩ from Fin.ext h]
      exact hddmGraph_degree_center hn
    rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hjv, hdeg]
  rw [hddmDegreeAvgClustering_def]; dsimp only
  split_ifs with h0
  · exact (hne0 h0).elim
  · rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hS_neR]

/-- For every $(n, k)$ with $n \ge 1$, $k \in K^{(n)}$, and $(n, k) \ne (1, 2)$, there exists a
non-center vertex of degree $k$ whose clustering coefficient equals $C(k)$. -/
theorem exists_nonCenter_vertex_of_mem_spectrum {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ hddmDegreeSpectrum n) (hnk : ¬ (n = 1 ∧ k = 2)) :
    ∃ j : Fin (3 ^ n), j.val ≠ hddmCenter n ∧
      (hddmGraph n).degree j = k ∧
      (hddmGraph n).vertexClusteringCoeff j = hddmClusteringByDegree k := by
  let S := Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k
  rcases eq_or_ne k 2 with rfl | hk2
  · have hn2 : 2 ≤ n := by omega
    let c : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
    have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hddmGraph_degree_center hn⟩
    have hge3 : 3 ≤ S.card := by
      have hcard : S.card = 3 ^ (n - 1) := card_filter_hddmDeg_two hn
      rw [hcard]; exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ n - 1)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc_mem]; omega)
    have hjv : j.val ≠ hddmCenter n := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hjdeg := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    exact ⟨j, hjv, hjdeg, by rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hjv, hjdeg]⟩
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (card_filter_hddmDeg_pos hn hk)
    have hjdeg : (hddmGraph n).degree j = k := (Finset.mem_filter.mp hj).2
    have hjv : j.val ≠ hddmCenter n := fun h ↦ hk2 <| hjdeg.symm.trans <| by
      rw [show j = ⟨hddmCenter n, hddmCenter_lt n⟩ from Fin.ext h]
      exact hddmGraph_degree_center hn
    exact ⟨j, hjv, hjdeg, by rw [hddmGraph_vertexClusteringCoeff_eq_byDegree hn hjv, hjdeg]⟩

private lemma hddmDegreeSpectrum_mem_iff {n k : ℕ} (hn : 2 ≤ n) :
    k ∈ hddmDegreeSpectrum n ↔
      k = 1 ∨ k = 2 ∨ (∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ 1 + 2 ^ m = k) ∨
        (∃ m, 1 ≤ m ∧ m ≤ n - 2 ∧ 2 + 2 ^ m = k) := by
  rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ by omega)]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
    hddmEvenDegrees_def, Finset.mem_image, Finset.mem_Icc, and_assoc, or_assoc]

private lemma table_mem_witness (n k : ℕ) (hn : 2 ≤ n)
    (h : k = 2 ∨ (∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ 1 + 2 ^ m = k) ∨
      (∃ m, 1 ≤ m ∧ m ≤ n - 2 ∧ 2 + 2 ^ m = k)) :
    k ∈ hddmDegreeSpectrum n ∧
      ∃ j : Fin (3 ^ n), j.val ≠ hddmCenter n ∧ (hddmGraph n).degree j = k ∧
        (hddmGraph n).vertexClusteringCoeff j = hddmClusteringByDegree k :=
  have hm := (hddmDegreeSpectrum_mem_iff hn).mpr (Or.inr h)
  ⟨hm, exists_nonCenter_vertex_of_mem_spectrum (by omega) hm (by omega)⟩

private lemma table_not_mem_le4 {n k : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (h1 : k ≠ 1) (h2 : k ≠ 2) (h3 : k ≠ 3) (h4 : n ≤ 2 ∨ (k ≠ 4 ∧ k ≠ 5))
    (h5 : n ≤ 3 ∨ (k ≠ 6 ∧ k ≠ 9)) : k ∉ hddmDegreeSpectrum n := by
  rw [hddmDegreeSpectrum_mem_iff hn2]
  rintro (rfl | rfl | ⟨m, hm1, hm2, rfl⟩ | ⟨m, hm1, hm2, rfl⟩)
  · exact h1 rfl
  · exact h2 rfl
  · rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> norm_num at * <;> omega
  · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> norm_num at * <;> omega

/-- Verification of Table I (`tbl:clustering`) across generations $n = 1, \dots, 5$: exact
branch values $C(k)$ for $k \in \{2, 3, 4, 5, 6, 9, 10, 17\}$, finite-size exception
$C^{(1)}(2) = 0$, spectrum membership/absence in $K^{(n)}$, and non-center vertex witnesses for
every populated table cell in $n = 2, \dots, 5$. -/
theorem hddmClustering_table_values :
    (hddmClusteringByDegree 2 = 1 ∧ hddmClusteringByDegree 3 = 1 / 3 ∧
      hddmClusteringByDegree 4 = 1 / 2 ∧ hddmClusteringByDegree 5 = 3 / 10 ∧
      hddmClusteringByDegree 6 = 1 / 3 ∧ hddmClusteringByDegree 9 = 7 / 36 ∧
      hddmClusteringByDegree 10 = 1 / 5 ∧ hddmClusteringByDegree 17 = 15 / 136) ∧
    (hddmDegreeAvgClustering 1 2 = 0 ∧ 2 ∈ hddmDegreeSpectrum 1 ∧
      ∀ k ∈ ({3, 4, 5, 6, 9, 10, 17} : Finset ℕ), k ∉ hddmDegreeSpectrum 1) ∧
    ((∀ k ∈ ({2, 3} : Finset ℕ), k ∈ hddmDegreeSpectrum 2 ∧
        ∃ j : Fin (3 ^ 2), j.val ≠ hddmCenter 2 ∧ (hddmGraph 2).degree j = k ∧
          (hddmGraph 2).vertexClusteringCoeff j = hddmClusteringByDegree k) ∧
      ∀ k ∈ ({4, 5, 6, 9, 10, 17} : Finset ℕ), k ∉ hddmDegreeSpectrum 2) ∧
    ((∀ k ∈ ({2, 3, 4, 5} : Finset ℕ), k ∈ hddmDegreeSpectrum 3 ∧
        ∃ j : Fin (3 ^ 3), j.val ≠ hddmCenter 3 ∧ (hddmGraph 3).degree j = k ∧
          (hddmGraph 3).vertexClusteringCoeff j = hddmClusteringByDegree k) ∧
      ∀ k ∈ ({6, 9, 10, 17} : Finset ℕ), k ∉ hddmDegreeSpectrum 3) ∧
    ((∀ k ∈ ({2, 3, 4, 5, 6, 9} : Finset ℕ), k ∈ hddmDegreeSpectrum 4 ∧
        ∃ j : Fin (3 ^ 4), j.val ≠ hddmCenter 4 ∧ (hddmGraph 4).degree j = k ∧
          (hddmGraph 4).vertexClusteringCoeff j = hddmClusteringByDegree k) ∧
      ∀ k ∈ ({10, 17} : Finset ℕ), k ∉ hddmDegreeSpectrum 4) ∧
    (∀ k ∈ ({2, 3, 4, 5, 6, 9, 10, 17} : Finset ℕ), k ∈ hddmDegreeSpectrum 5 ∧
      ∃ j : Fin (3 ^ 5), j.val ≠ hddmCenter 5 ∧ (hddmGraph 5).degree j = k ∧
        (hddmGraph 5).vertexClusteringCoeff j = hddmClusteringByDegree k) := by
  have hs1 : ∀ k, k ∈ hddmDegreeSpectrum 1 ↔ k = 1 ∨ k = 2 := by
    intro k; simp [hddmDegreeSpectrum_def]
  refine ⟨⟨hddmClusteringByDegree_two, hddmClusteringByDegree_three, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨hddmDegreeAvgClustering_one_two, (hs1 2).mpr (Or.inr rfl), fun k hk ↦ ?_⟩,
      ⟨fun k hk ↦ table_mem_witness 2 k (by decide) ?_, fun k hk ↦ ?_⟩,
      ⟨fun k hk ↦ table_mem_witness 3 k (by decide) ?_, fun k hk ↦ ?_⟩,
      ⟨fun k hk ↦ table_mem_witness 4 k (by decide) ?_, fun k hk ↦ ?_⟩,
      fun k hk ↦ table_mem_witness 5 k (by decide) ?_⟩
  all_goals try first
    | (rw [hddmClusteringByDegree_even (by decide) (by decide)]; norm_num)
    | (rw [hddmClusteringByDegree_odd (by decide) (by decide)]; norm_num)
    | (fin_cases hk <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨1, by decide⟩)
      | exact Or.inr (Or.inl ⟨2, by decide⟩)
      | exact Or.inr (Or.inl ⟨3, by decide⟩)
      | exact Or.inr (Or.inl ⟨4, by decide⟩)
      | exact Or.inr (Or.inr ⟨1, by decide⟩)
      | exact Or.inr (Or.inr ⟨2, by decide⟩)
      | exact Or.inr (Or.inr ⟨3, by decide⟩))
  · rw [hs1]; fin_cases hk <;> decide
  · fin_cases hk <;> exact table_not_mem_le4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  · fin_cases hk <;> exact table_not_mem_le4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  · fin_cases hk <;> exact table_not_mem_le4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (by decide)) (Or.inr (by decide))

/-! ### 5. Mean Clustering Coefficient  and Limit -/

/-- Exact mean clustering coefficient ( with the $-3^{-n}$
finite-size correction from the central degree-$2$ node) for every generation $n \ge 1$. -/
theorem hddmGraph_localClusteringCoeff_eq {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).localClusteringCoeff =
      (∑ k ∈ hddmDegreeSpectrum n, hddmClusteringByDegree k * hddmDegreeProb n k) -
        1 / (3 : ℝ) ^ n := by
  let c : Fin (3 ^ n) := ⟨hddmCenter n, hddmCenter_lt n⟩
  have hsum_vcc : (∑ j : Fin (3 ^ n), (hddmGraph n).vertexClusteringCoeff j) =
      (∑ j : Fin (3 ^ n), hddmClusteringByDegree ((hddmGraph n).degree j)) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin (3 ^ n)))
        (fun j ↦ hddmClusteringByDegree ((hddmGraph n).degree j)) (Finset.mem_univ c),
      hddmGraph_vertexClusteringCoeff_center hn, hddmGraph_degree_center hn,
      hddmClusteringByDegree_two, Finset.sum_congr rfl fun j hj ↦
        hddmGraph_vertexClusteringCoeff_eq_byDegree hn
          (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))]
    ring
  have hfib : (∑ j : Fin (3 ^ n), hddmClusteringByDegree ((hddmGraph n).degree j)) =
      ∑ k ∈ hddmDegreeSpectrum n,
        ((Finset.univ.filter fun j : Fin (3 ^ n) ↦ (hddmGraph n).degree j = k).card : ℝ) *
          hddmClusteringByDegree k := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun j _ ↦ hddmGraph_degree_mem_spectrum hn j)
      (fun j ↦ hddmClusteringByDegree ((hddmGraph n).degree j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [SimpleGraph.localClusteringCoeff_def, Fintype.card_fin, hsum_vcc, hfib, sub_div,
    Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm _ (hddmClusteringByDegree k), mul_div_assoc,
      empirical_hddmDegree_eq_hddmDegreeProb hn k]
  · push_cast; rfl

/-- Refutation of the unadjusted sum formula : for every $n \ge 1$,
`localClusteringCoeff` strictly differs from $\sum_{k \in K^{(n)}} C(k) P^{(n)}(k)$ by
$-3^{-n}$ due to the central degree-$2$ node. -/
theorem hddmGraph_localClusteringCoeff_ne_sum_byDegree {n : ℕ} (hn : 1 ≤ n) :
    (hddmGraph n).localClusteringCoeff ≠
      ∑ k ∈ hddmDegreeSpectrum n, hddmClusteringByDegree k * hddmDegreeProb n k := by
  rw [hddmGraph_localClusteringCoeff_eq hn]
  have h3pos : (0 : ℝ) < 1 / (3 : ℝ) ^ n := by positivity
  linarith

/-- Asymptotic limit  of the mean clustering coefficient of
`hddmGraph n` as $n \to \infty$. -/
noncomputable def hddmMeanClusteringLimit : ℝ :=
  11 / 18 + 8 * ∑' l : ℕ, (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3))

/-- Definitional unfolding of `hddmMeanClusteringLimit`. -/
theorem hddmMeanClusteringLimit_def :
    hddmMeanClusteringLimit =
      11 / 18 + 8 * ∑' l : ℕ, (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3)) := by rfl

/-- The infinite series in `hddmMeanClusteringLimit` is summable. -/
theorem summable_hddmMeanClusteringSeries :
    Summable (fun l : ℕ ↦ (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3))) := by
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
  calc (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3))
      ≤ (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) :=
        div_le_self (by positivity)
          (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (l + 3) by positivity])
    _ = (1 / 27 : ℝ) * (1 / 3 : ℝ) ^ l := by
        rw [zpow_neg, zpow_natCast, pow_add, one_div, mul_inv, div_pow, one_pow]; norm_num; ring
    _ ≤ (1 / 3 : ℝ) ^ l := by linarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) ^ l by positivity]

private lemma sum_hddmDegreeSpectrum_eq {n : ℕ} (hn : 4 ≤ n) (g : ℕ → ℝ) :
    (∑ k ∈ hddmDegreeSpectrum n, g k) =
      g 1 + g 2 + g 3 + (∑ m ∈ Finset.Icc 2 (n - 1), g (1 + 2 ^ m)) +
        g 4 + ∑ t ∈ Finset.range (n - 3), g (2 + 2 ^ (t + 2)) := by
  rw [hddmDegreeSpectrum_def, ite_eq_right (fun h ↦ by omega)]
  have hdisj1 : Disjoint ({1, 2} : Finset ℕ) (hddmOddDegrees n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [hddmOddDegrees_def, Finset.mem_image] at hk2; rcases hk2 with ⟨m, hm, rfl⟩
    have : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.mem_Icc.mp hm).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1; omega
  have hdisj2 : Disjoint ({1, 2} ∪ hddmOddDegrees n) (hddmEvenDegrees n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [hddmEvenDegrees_def, Finset.mem_image] at hk2; rcases hk2 with ⟨m, hm, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩
    have hr2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have hr0 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hddmOddDegrees_def,
      Finset.mem_image, Finset.mem_Icc] at hk1
    rcases hk1 with h | ⟨s, hs, hseq⟩
    · rcases h with h | h <;> rw [hr2] at h <;> omega
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have hs2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      rw [hr2, hs2] at hseq; omega
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hodd : ∑ k ∈ hddmOddDegrees n, g k =
      g 3 + ∑ m ∈ Finset.Icc 2 (n - 1), g (1 + 2 ^ m) := by
    rw [hddmOddDegrees_def, Finset.sum_image
      (fun _ _ _ _ h ↦ Nat.pow_right_injective (by decide : 1 < 2) (Nat.add_left_cancel h)),
      show Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]; rfl
  have heven : ∑ k ∈ hddmEvenDegrees n, g k =
      g 4 + ∑ t ∈ Finset.range (n - 3), g (2 + 2 ^ (t + 2)) := by
    rw [hddmEvenDegrees_def, Finset.sum_image
      (fun _ _ _ _ h ↦ Nat.pow_right_injective (by decide : 1 < 2) (Nat.add_left_cancel h)),
      show Finset.Icc 1 (n - 2) = insert 1 (Finset.Icc 2 (n - 2)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m - 2)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun t ht ↦ ⟨t + 2, Finset.mem_Icc.mpr
        ⟨by omega, by rw [Finset.mem_range] at ht; omega⟩, by omega⟩)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [show m - 2 + 2 = m by omega])
  rw [hodd, heven]; ring

/-- Convergence of the mean clustering coefficient of `hddmGraph n` to
`hddmMeanClusteringLimit`. -/
theorem tendsto_hddmGraph_localClusteringCoeff :
    Tendsto (fun n ↦ (hddmGraph n).localClusteringCoeff) atTop (𝓝 hddmMeanClusteringLimit) := by
  let f : ℕ → ℝ := fun l ↦ (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3))
  let oddSum : ℕ → ℝ := fun n ↦ hddmClusteringByDegree 3 * hddmDegreeProb n 3 +
    ∑ m ∈ Finset.Icc 2 (n - 1),
      hddmClusteringByDegree (1 + 2 ^ m) * hddmDegreeProb n (1 + 2 ^ m)
  let evenRem : ℕ → ℝ := fun n ↦ ∑ t ∈ Finset.range (n - 3),
    8 * ((2 : ℝ) ^ (-((t + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (t + 3))) * (2 / 3 : ℝ) ^ n
  have hev_eq : ∀ᶠ n in atTop, (hddmGraph n).localClusteringCoeff =
      1 / 3 + (1 / 2) * (5 / 9 - (2 / 3 : ℝ) ^ (n - 1) + 1 / (3 : ℝ) ^ n) +
        8 * ∑ t ∈ Finset.range (n - 3), f t + oddSum n - evenRem n - 1 / (3 : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [hddmGraph_localClusteringCoeff_eq (by omega), sum_hddmDegreeSpectrum_eq hn]
    have hteven : ∑ t ∈ Finset.range (n - 3),
        hddmClusteringByDegree (2 + 2 ^ (t + 2)) * hddmDegreeProb n (2 + 2 ^ (t + 2)) =
        8 * ∑ t ∈ Finset.range (n - 3), f t - evenRem n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htr := Finset.mem_range.mp ht
      have hprob' := hddmDegreeProb_two_add_two_pow (n := n) (l := t + 3) (by omega) (by omega)
      rw [show t + 3 - 1 = t + 2 from rfl] at hprob'
      have hden_ne : (4 : ℝ) + (2 : ℝ) ^ (t + 3) ≠ 0 := by positivity
      have hden2_ne : (2 : ℝ) + (2 : ℝ) ^ (t + 2) ≠ 0 := by positivity
      have hcast : ((2 + 2 ^ (t + 2) : ℕ) : ℝ) = 2 + (2 : ℝ) ^ (t + 2) := by push_cast; rfl
      rw [hddmClusteringByDegree_even (Nat.le_add_right 2 _) ⟨1 + 2 ^ (t + 1), by ring⟩,
        hprob', hcast, show (2 : ℝ) / (2 + (2 : ℝ) ^ (t + 2)) = 4 / (4 + (2 : ℝ) ^ (t + 3)) by
          rw [show (2 : ℝ) ^ (t + 3) = 2 * (2 : ℝ) ^ (t + 2) by ring]; field_simp; ring]
      dsimp only [f]; ring
    rw [hddmClusteringByDegree_one, zero_mul, zero_add, hddmClusteringByDegree_two,
      hddmDegreeProb_two (by omega), one_mul, hteven,
      hddmClusteringByDegree_even (k := 4) (by decide) (by decide),
      hddmDegreeProb_four (by omega)]
    dsimp only [oddSum]; norm_num; ring
  have hpow23 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow23_pred : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ (n - 1)) atTop (𝓝 0) :=
    hpow23.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  have hpow13 : Tendsto (fun n : ℕ ↦ 1 / (3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)
  have hgeom2_le : ∀ M : ℕ, ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 := fun M ↦ by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) M,
      show ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M by ring]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
  have hodd_tendsto : Tendsto oddSum atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦
        (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ (n - 1) - 2 * (1 / (3 : ℝ) ^ n)) +
          2 * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
      rw [← show (1 / 3 : ℝ) * (0 - 2 * 0) + 2 * 0 = 0 by norm_num]
      exact (tendsto_const_nhds.mul (hpow23_pred.sub (tendsto_const_nhds.mul hpow13))).add
        (tendsto_const_nhds.mul hpow23)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun n ↦ add_nonneg
        (mul_nonneg (hddmClusteringByDegree_nonneg 3) (hddmDegreeProb_nonneg n 3))
        (Finset.sum_nonneg fun m _ ↦
          mul_nonneg (hddmClusteringByDegree_nonneg _) (hddmDegreeProb_nonneg n _))) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hterm1 : hddmClusteringByDegree 3 * hddmDegreeProb n 3 =
        (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ (n - 1) - 2 * (1 / (3 : ℝ) ^ n)) := by
      rw [hddmClusteringByDegree_three, hddmDegreeProb_three hn2]; ring
    have hterm2 : ∑ m ∈ Finset.Icc 2 (n - 1),
        hddmClusteringByDegree (1 + 2 ^ m) * hddmDegreeProb n (1 + 2 ^ m) ≤
        2 * (2 / 3 : ℝ) ^ n := calc
      _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm' := Finset.mem_Icc.mp hm
          rw [hddmDegreeProb_one_add_two_pow hm'.1 hm'.2, zpow_neg, zpow_natCast, one_div,
            inv_pow]
          exact mul_le_of_le_one_left (by positivity) (hddmClusteringByDegree_le_one _)
      _ = (∑ m ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega))
            (fun _ _ _ ↦ by positivity)) (by positivity)
      _ ≤ 2 * (2 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hgeom2_le n) (by positivity)
    dsimp only [oddSum]; linarith
  have hevenRem_tendsto : Tendsto evenRem atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul hpow23)
      (Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun t _ ↦ by positivity)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    calc evenRem n
        ≤ ∑ t ∈ Finset.range (n - 3), 2 * (1 / 2 : ℝ) ^ (t + 3) * (2 / 3 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hden : (4 : ℝ) ≤ 4 + (2 : ℝ) ^ (t + 3) := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (t + 3) by positivity]
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
          calc 8 * (((2 : ℝ) ^ (t + 3))⁻¹ / (4 + (2 : ℝ) ^ (t + 3)))
              ≤ 8 * (((2 : ℝ) ^ (t + 3))⁻¹ / 4) := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden) (by norm_num)
            _ = 2 * ((2 : ℝ) ^ (t + 3))⁻¹ := by ring
      _ = 2 * (∑ t ∈ Finset.range (n - 3), (1 / 2 : ℝ) ^ (t + 3)) * (2 / 3 : ℝ) ^ n := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n := by
          gcongr
          rw [← Finset.sum_image (f := fun m ↦ (1 / 2 : ℝ) ^ m) (g := (· + 3))
            (fun a _ b _ h ↦ by dsimp only at h; omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
            exact Finset.mem_range.mpr (by rw [Finset.mem_range] at ht; omega))
            (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * 2 * (2 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hgeom2_le n) (by norm_num)) (by positivity)
      _ = 4 * (2 / 3 : ℝ) ^ n := by ring
  have hseries_tendsto : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range (n - 3), f t) atTop
      (𝓝 (∑' l : ℕ, f l)) :=
    (summable_hddmMeanClusteringSeries.tendsto_sum_tsum_nat).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 3, fun n hn ↦ by omega⟩)
  refine Filter.Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  rw [show hddmMeanClusteringLimit =
      1 / 3 + (1 / 2) * (5 / 9 - 0 + 0) + 8 * (∑' l : ℕ, f l) + 0 - 0 - 0 by
    rw [hddmMeanClusteringLimit_def]; norm_num [f]]
  exact (((((tendsto_const_nhds.add
    (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hpow23_pred).add hpow13))).add
    (tendsto_const_nhds.mul hseries_tendsto)).add hodd_tendsto).sub
    hevenRem_tendsto).sub hpow13)

/-- Numerical bounds $0.6418 < \langle C^\infty \rangle < 0.6419$ for
. -/
theorem hddmMeanClusteringLimit_bounds :
    (0.6418 : ℝ) < hddmMeanClusteringLimit ∧ hddmMeanClusteringLimit < (0.6419 : ℝ) := by
  let f : ℕ → ℝ := fun l ↦ (3 : ℝ) ^ (-((l + 3 : ℕ) : ℤ)) / (4 + (2 : ℝ) ^ (l + 3))
  have hs := summable_hddmMeanClusteringSeries
  have h5_eval : (∑ l ∈ Finset.range 5, f l) = 94267 / 24538140 := by
    simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  refine ⟨?_, ?_⟩
  · have hle := hs.sum_le_tsum (Finset.range 5) (fun l _ ↦ by positivity)
    rw [h5_eval] at hle; rw [hddmMeanClusteringLimit_def]; linarith
  · have hsplit := (hs.sum_add_tsum_nat_add 5).symm
    have hterm_le : ∀ k : ℕ, f (k + 5) ≤ (1 / (6561 * 260) : ℝ) * (1 / 3 : ℝ) ^ k := fun k ↦ by
      dsimp only [f]
      have h2_8 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (k + 5 + 3) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k + 5 + 3)
      have hden : (260 : ℝ) ≤ 4 + (2 : ℝ) ^ (k + 5 + 3) := by
        linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
      rw [show (3 : ℝ) ^ (-((k + 5 + 3 : ℕ) : ℤ)) = (1 / 6561 : ℝ) * (1 / 3 : ℝ) ^ k by
        rw [zpow_neg, zpow_natCast, show k + 5 + 3 = k + 8 by ring, pow_add, one_div, mul_inv,
          div_pow, one_pow]; norm_num; ring]
      calc ((1 / 6561 : ℝ) * (1 / 3 : ℝ) ^ k) / (4 + (2 : ℝ) ^ (k + 5 + 3))
          ≤ ((1 / 6561 : ℝ) * (1 / 3 : ℝ) ^ k) / 260 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = (1 / (6561 * 260) : ℝ) * (1 / 3 : ℝ) ^ k := by ring
    have htail_le : ∑' k : ℕ, f (k + 5) ≤ (1 / (6561 * 260) : ℝ) * (1 - (1 / 3 : ℝ))⁻¹ := calc
      _ ≤ ∑' k : ℕ, (1 / (6561 * 260) : ℝ) * (1 / 3 : ℝ) ^ k :=
          ((summable_nat_add_iff 5).mpr hs).tsum_le_tsum hterm_le
            ((summable_geometric_of_lt_one (by norm_num)
              (by norm_num : (1 / 3 : ℝ) < 1)).mul_left _)
      _ = (1 / (6561 * 260) : ℝ) * ∑' k : ℕ, (1 / 3 : ℝ) ^ k := tsum_mul_left
      _ = (1 / (6561 * 260) : ℝ) * (1 - (1 / 3 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)]
    dsimp only [f] at htail_le
    rw [hddmMeanClusteringLimit_def, hsplit, h5_eval]; linarith

end Papers.arxiv_2202_05125

end
