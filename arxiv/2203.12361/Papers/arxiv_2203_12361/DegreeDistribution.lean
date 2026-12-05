module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jia-Bao Liu, Yan Bao, and Wu-Ting Zheng, "Analyses of Some Structural Properties on a Class of
Hierarchical Scale-free Networks", arXiv:2203.12361 (v1, 2022), https://arxiv.org/abs/2203.12361v1,
DOI: 10.1142/S0218348X22501365. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_12361.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Sequence and Cumulative Degree Distributions of Hierarchical Scale-Free Networks

This module formalizes Section 3.3 (`\label{sct3.3}`) of Liu, Bao, and Zheng
(`arXiv:2203.12361v1`), proving exact vertexwise degree formulas on
`Papers.arxiv_2203_12361.hierarchicalNet z t`, the complete hub and bottom degree-class enumerations
of Table 1 (`\label{ta1}`), the role-restricted cumulative degree distributions of Equations (6) and
(7) (`\label{pcmh}` and `\label{pcmb}`), repaired exact scaling forms, and counterexamples to the
omitted prefactors and numeric exponent approximation in Section 3.3.

## Main declarations

- `Papers.arxiv_2203_12361.hubZeroSuffixLen`, `Papers.arxiv_2203_12361.bottomNonzeroSuffixLen`,
  `Papers.arxiv_2203_12361.hubDegree`: maximal all-zero and all-nonzero suffix lengths of
  hierarchical block addresses and the hub degree sequence
  $k_i = \frac{2(z - 1)^i - 2}{z - 2}$.
- `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isHub`,
  `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isBottom`: exact vertexwise degree formulas on
  `(Papers.arxiv_2203_12361.hierarchicalNet z t).degree u`.
- `Papers.arxiv_2203_12361.card_isHub_degree_eq`,
  `Papers.arxiv_2203_12361.card_isBottom_degree_eq`: exact counts of hub and bottom vertices in each
  degree class (Table 1).
- `Papers.arxiv_2203_12361.totalCumulDegreeDist`, `Papers.arxiv_2203_12361.hubCumulDegreeDist`,
  `Papers.arxiv_2203_12361.bottomCumulDegreeDist`: total and role-restricted cumulative degree
  distributions.
- `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq`,
  `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq`,
  `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_prefactor_mul_rpow`,
  `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq_prefactor_mul_pow`: exact cumulative
  distribution formulas for hub and bottom vertices.
- `Papers.arxiv_2203_12361.erratum_hub_cumul_prefactor_counterexample`,
  `Papers.arxiv_2203_12361.erratum_bottom_cumul_prefactor_counterexample`,
  `Papers.arxiv_2203_12361.erratum_gamma_three_gt_two`: counterexamples and exact bounds addressing
  the discrepancies in Theorem 3.3 and its $z = 3$ exponent estimate.

## Source correspondence

Anchored to `newscript.tex` (`arXiv:2203.12361v1`, Section 3.3,
`\label{sct3.3}`):

- Vertex degrees and Table 1 (`\label{ta1}`):
  `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isHub`,
  `Papers.arxiv_2203_12361.degree_hierarchicalNet_of_isBottom`,
  `Papers.arxiv_2203_12361.card_isHub_degree_eq`,
  `Papers.arxiv_2203_12361.card_isBottom_degree_eq`.
- Equation (6) (`\label{pcmh}`): `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_div`,
  `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_zpow`,
  `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq`.
- Equation (7) (`\label{pcmb}`): `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq_div`,
  `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq`.
- Theorem 3.3 repaired scaling identities:
  `Papers.arxiv_2203_12361.hubCumulDegreeDist_eq_prefactor_mul_rpow`,
  `Papers.arxiv_2203_12361.bottomCumulDegreeDist_eq_prefactor_mul_pow`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_12361

open SimpleGraph

/-! ### Block-Address Suffix Lengths and Theoretical Hub Degree -/

/-- Length of the maximal all-zero suffix of a hierarchical block address `f : Fin t → Fin z`,
counting how many trailing coordinates of `f` have value `0`. For a hub vertex `u`, its degree
in $G_t^z$ corresponds to generation `hubZeroSuffixLen u.1 + 1`. -/
def hubZeroSuffixLen {z : ℕ} : ∀ {t : ℕ}, (Fin t → Fin z) → ℕ
  | 0, _ => 0
  | t + 1, f =>
    let k := hubZeroSuffixLen (Fin.tail f)
    if k = t ∧ (f 0).1 = 0 then t + 1 else k

/-- Evaluation of `Papers.arxiv_2203_12361.hubZeroSuffixLen` at generation `0`. -/
@[simp, grind =]
theorem hubZeroSuffixLen_zero {z : ℕ} (f : Fin 0 → Fin z) :
    hubZeroSuffixLen f = 0 :=
  rfl

/-- Recursive evaluation of `Papers.arxiv_2203_12361.hubZeroSuffixLen` at generation `t + 1`. -/
theorem hubZeroSuffixLen_succ {z t : ℕ} (f : Fin (t + 1) → Fin z) :
    hubZeroSuffixLen f =
      if hubZeroSuffixLen (Fin.tail f) = t ∧ (f 0).1 = 0 then t + 1
      else hubZeroSuffixLen (Fin.tail f) :=
  rfl

/-- Evaluation of `Papers.arxiv_2203_12361.hubZeroSuffixLen` after prepending a block
coordinate. -/
@[simp, grind =]
theorem hubZeroSuffixLen_cons {z t : ℕ} (c : Fin z) (f : Fin t → Fin z) :
    hubZeroSuffixLen (Fin.cons c f) =
      if hubZeroSuffixLen f = t ∧ c.1 = 0 then t + 1 else hubZeroSuffixLen f := by
  rw [hubZeroSuffixLen_succ]
  simp

/-- The maximal all-zero suffix length of a length-`t` block address never exceeds `t`. -/
theorem hubZeroSuffixLen_le {z t : ℕ} (f : Fin t → Fin z) :
    hubZeroSuffixLen f ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hubZeroSuffixLen_succ]
    split_ifs with h
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih (Fin.tail f))

/-- The maximal all-zero suffix length equals `t` if and only if every coordinate has value `0`. -/
theorem hubZeroSuffixLen_eq_iff_forall_zero {z t : ℕ} (f : Fin t → Fin z) :
    hubZeroSuffixLen f = t ↔ ∀ i : Fin t, (f i).1 = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hubZeroSuffixLen_succ]
    have hle := hubZeroSuffixLen_le (Fin.tail f)
    constructor
    · intro h
      split_ifs at h with hc
      · have htail := (ih (Fin.tail f)).mp hc.1
        exact Fin.cases hc.2 htail
      · omega
    · intro hall
      have htail : hubZeroSuffixLen (Fin.tail f) = t := (ih (Fin.tail f)).mpr fun i ↦ hall i.succ
      have h0 : (f 0).1 = 0 := hall 0
      simp [htail, h0]

/-- Characterization of `Papers.arxiv_2203_12361.isLargestHub` in terms of
`Papers.arxiv_2203_12361.hubZeroSuffixLen`. -/
theorem isLargestHub_iff_hubZeroSuffixLen_eq {z t : ℕ} (u : HierarchicalNetVertex z t) :
    isLargestHub u ↔ u.2 = 0 ∧ hubZeroSuffixLen u.1 = t := by
  rw [isLargestHub_def, hubZeroSuffixLen_eq_iff_forall_zero]

/-- For `m ≤ t`, having all-zero suffix length at least `m` depends only on `Fin.tail f`. -/
theorem le_hubZeroSuffixLen_succ_iff {z t m : ℕ} (hm : m ≤ t) (f : Fin (t + 1) → Fin z) :
    m ≤ hubZeroSuffixLen f ↔ m ≤ hubZeroSuffixLen (Fin.tail f) := by
  rw [hubZeroSuffixLen_succ]
  split_ifs with h
  · have hmt : m ≤ t + 1 := Nat.le_succ_of_le hm
    simp [h.1, hm, hmt]
  · rfl

/-- Characterization of `m ≤ hubZeroSuffixLen f` in terms of trailing zero coordinates. -/
theorem le_hubZeroSuffixLen_iff {z t m : ℕ} (hm : m ≤ t) (f : Fin t → Fin z) :
    m ≤ hubZeroSuffixLen f ↔ ∀ i : Fin t, t - m ≤ i.1 → (f i).1 = 0 := by
  induction t generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  | succ t ih =>
    by_cases hmt : m = t + 1
    · subst hmt
      have hle := hubZeroSuffixLen_le f
      have heq : t + 1 ≤ hubZeroSuffixLen f ↔ hubZeroSuffixLen f = t + 1 :=
        ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩
      rw [heq, hubZeroSuffixLen_eq_iff_forall_zero]
      simp
    · have hm' : m ≤ t := Nat.lt_succ_iff.mp (lt_of_le_of_ne hm hmt)
      rw [le_hubZeroSuffixLen_succ_iff hm', ih hm']
      constructor
      · intro h i hi
        refine Fin.cases (fun hi0 ↦ ?_) (fun j hj ↦ h j ?_) i hi
        · exfalso
          have hsub : 1 ≤ t + 1 - m := by omega
          exact absurd hi0 (by simp; omega)
        · simp only [Fin.val_succ] at hj
          omega
      · intro h j hj
        exact h j.succ (by simp; omega)

/-- Length of the maximal all-nonzero suffix of a hierarchical block address `f : Fin t → Fin z`,
counting how many trailing coordinates of `f` are nonzero. For a bottom vertex `u`, its degree in
$G_t^z$ equals `bottomNonzeroSuffixLen u.1 + 2`. -/
def bottomNonzeroSuffixLen {z : ℕ} : ∀ {t : ℕ}, (Fin t → Fin z) → ℕ
  | 0, _ => 0
  | t + 1, f =>
    let k := bottomNonzeroSuffixLen (Fin.tail f)
    if k = t ∧ (f 0).1 ≠ 0 then t + 1 else k

/-- Evaluation of `Papers.arxiv_2203_12361.bottomNonzeroSuffixLen` at generation `0`. -/
@[simp, grind =]
theorem bottomNonzeroSuffixLen_zero {z : ℕ} (f : Fin 0 → Fin z) :
    bottomNonzeroSuffixLen f = 0 :=
  rfl

/-- Recursive evaluation of `Papers.arxiv_2203_12361.bottomNonzeroSuffixLen` at generation
`t + 1`. -/
theorem bottomNonzeroSuffixLen_succ {z t : ℕ} (f : Fin (t + 1) → Fin z) :
    bottomNonzeroSuffixLen f =
      if bottomNonzeroSuffixLen (Fin.tail f) = t ∧ (f 0).1 ≠ 0 then t + 1
      else bottomNonzeroSuffixLen (Fin.tail f) :=
  rfl

/-- Evaluation of `Papers.arxiv_2203_12361.bottomNonzeroSuffixLen` after prepending a block
coordinate. -/
@[simp, grind =]
theorem bottomNonzeroSuffixLen_cons {z t : ℕ} (c : Fin z) (f : Fin t → Fin z) :
    bottomNonzeroSuffixLen (Fin.cons c f) =
      if bottomNonzeroSuffixLen f = t ∧ c.1 ≠ 0 then t + 1 else bottomNonzeroSuffixLen f := by
  rw [bottomNonzeroSuffixLen_succ]
  simp

/-- The maximal all-nonzero suffix length of a length-`t` block address never exceeds `t`. -/
theorem bottomNonzeroSuffixLen_le {z t : ℕ} (f : Fin t → Fin z) :
    bottomNonzeroSuffixLen f ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [bottomNonzeroSuffixLen_succ]
    split_ifs with h
    · exact le_rfl
    · exact Nat.le_succ_of_le (ih (Fin.tail f))

/-- The maximal all-nonzero suffix length equals `t` if and only if all coordinates are nonzero. -/
theorem bottomNonzeroSuffixLen_eq_iff_forall_ne_zero {z t : ℕ} (f : Fin t → Fin z) :
    bottomNonzeroSuffixLen f = t ↔ ∀ i : Fin t, (f i).1 ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [bottomNonzeroSuffixLen_succ]
    have hle := bottomNonzeroSuffixLen_le (Fin.tail f)
    constructor
    · intro h
      split_ifs at h with hc
      · have htail := (ih (Fin.tail f)).mp hc.1
        exact Fin.cases hc.2 htail
      · omega
    · intro hall
      have htail : bottomNonzeroSuffixLen (Fin.tail f) = t :=
        (ih (Fin.tail f)).mpr fun i ↦ hall i.succ
      have h0 : (f 0).1 ≠ 0 := hall 0
      simp [htail, h0]

/-- Characterization of `Papers.arxiv_2203_12361.isLastLayerBottom` via
`Papers.arxiv_2203_12361.bottomNonzeroSuffixLen`. -/
theorem isLastLayerBottom_iff_bottomNonzeroSuffixLen_eq {z t : ℕ}
    (u : HierarchicalNetVertex z t) :
    isLastLayerBottom u ↔ u.2 ≠ 0 ∧ bottomNonzeroSuffixLen u.1 = t := by
  rw [isLastLayerBottom_def, bottomNonzeroSuffixLen_eq_iff_forall_ne_zero]

/-- For `m ≤ t`, having all-nonzero suffix length at least `m` depends only on `Fin.tail f`. -/
theorem le_bottomNonzeroSuffixLen_succ_iff {z t m : ℕ} (hm : m ≤ t)
    (f : Fin (t + 1) → Fin z) :
    m ≤ bottomNonzeroSuffixLen f ↔ m ≤ bottomNonzeroSuffixLen (Fin.tail f) := by
  rw [bottomNonzeroSuffixLen_succ]
  split_ifs with h
  · have hmt : m ≤ t + 1 := Nat.le_succ_of_le hm
    simp [h.1, hm, hmt]
  · rfl

/-- Theoretical degree $k_i = \frac{2(z - 1)^i - 2}{z - 2}$ of a hub vertex of generation `i`
($1 \le i \le t + 1$) in the hierarchical network $G_t^z$. -/
def hubDegree (z i : ℕ) : ℕ :=
  (2 * (z - 1) ^ i - 2) / (z - 2)

/-- Unfolding formula for `Papers.arxiv_2203_12361.hubDegree`. -/
theorem hubDegree_def (z i : ℕ) :
    hubDegree z i = (2 * (z - 1) ^ i - 2) / (z - 2) :=
  rfl

/-- At `i = 0`, `Papers.arxiv_2203_12361.hubDegree` evaluates to `0`. -/
@[simp]
theorem hubDegree_zero (z : ℕ) : hubDegree z 0 = 0 := by
  simp [hubDegree_def]

private theorem two_mul_geom_sum_eq (z i : ℕ) (hz : 2 < z) :
    (z - 2) * (2 * ∑ k ∈ Finset.range i, (z - 1) ^ k) = 2 * (z - 1) ^ i - 2 := by
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hpow : 2 ≤ 2 * (z - 1) ^ i := by
    have h1 : 1 ≤ (z - 1) ^ i := Nat.one_le_pow i (z - 1) (by omega)
    omega
  zify [hz1, hz2, hpow]
  have hsum :
      (((z : ℤ) - 1) - 1) * ∑ k ∈ Finset.range i, ((z : ℤ) - 1) ^ k =
        ((z : ℤ) - 1) ^ i - 1 :=
    mul_geom_sum ((z : ℤ) - 1) i
  calc
    ((z : ℤ) - 2) * (2 * ∑ k ∈ Finset.range i, ((z : ℤ) - 1) ^ k)
      = 2 * ((((z : ℤ) - 1) - 1) * ∑ k ∈ Finset.range i, ((z : ℤ) - 1) ^ k) := by ring
    _ = 2 * (((z : ℤ) - 1) ^ i - 1) := by rw [hsum]
    _ = 2 * ((z : ℤ) - 1) ^ i - 2 := by ring

/-- For `2 < z`, `Papers.arxiv_2203_12361.hubDegree z i` equals the geometric sum
$2 \sum_{k = 0}^{i - 1} (z - 1)^k$. -/
theorem hubDegree_eq_two_mul_sum {z : ℕ} (hz : 2 < z) (i : ℕ) :
    hubDegree z i = 2 * ∑ k ∈ Finset.range i, (z - 1) ^ k := by
  rw [hubDegree_def, ← two_mul_geom_sum_eq z i hz]
  exact Nat.mul_div_right _ (Nat.sub_pos_of_lt hz)

/-- For `2 < z`, clearing the denominator in `Papers.arxiv_2203_12361.hubDegree` gives
`(z - 2) * hubDegree z i = 2 * (z - 1) ^ i - 2`. -/
theorem hubDegree_mul_sub_two {z : ℕ} (hz : 2 < z) (i : ℕ) :
    (z - 2) * hubDegree z i = 2 * (z - 1) ^ i - 2 := by
  rw [hubDegree_eq_two_mul_sum hz, two_mul_geom_sum_eq z i hz]

/-- Step recurrence for `Papers.arxiv_2203_12361.hubDegree`: for `2 < z`,
`hubDegree z (i + 1) = hubDegree z i + 2 * (z - 1) ^ i`. -/
theorem hubDegree_succ {z : ℕ} (hz : 2 < z) (i : ℕ) :
    hubDegree z (i + 1) = hubDegree z i + 2 * (z - 1) ^ i := by
  rw [hubDegree_eq_two_mul_sum hz, hubDegree_eq_two_mul_sum hz, Finset.sum_range_succ]
  ring

/-- For `2 < z`, the lowest hub degree (`i = 1`) is `2`. -/
@[simp]
theorem hubDegree_one {z : ℕ} (hz : 2 < z) : hubDegree z 1 = 2 := by
  simp [hubDegree_eq_two_mul_sum hz]

/-- For `2 < z`, the second-lowest hub degree (`i = 2`) is `2 + 2 * (z - 1)`. -/
theorem hubDegree_two {z : ℕ} (hz : 2 < z) : hubDegree z 2 = 2 + 2 * (z - 1) := by
  rw [hubDegree_succ hz 1, hubDegree_one hz]
  ring

/-- For `2 < z`, `hubDegree z` is strictly monotone in the generation `i`. -/
theorem strictMono_hubDegree {z : ℕ} (hz : 2 < z) : StrictMono (hubDegree z) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [hubDegree_succ hz i]
  have hpos : 0 < 2 * (z - 1) ^ i := Nat.mul_pos (by omega) (pow_pos (by omega) i)
  omega

/-- Injectivity of `Papers.arxiv_2203_12361.hubDegree z` for `2 < z`. -/
theorem hubDegree_inj {z : ℕ} (hz : 2 < z) {i j : ℕ} :
    hubDegree z i = hubDegree z j ↔ i = j :=
  (strictMono_hubDegree hz).injective.eq_iff

/-- Monotonicity equivalence for `Papers.arxiv_2203_12361.hubDegree z` when `2 < z`. -/
theorem hubDegree_le_iff {z : ℕ} (hz : 2 < z) {i j : ℕ} :
    hubDegree z i ≤ hubDegree z j ↔ i ≤ j :=
  (strictMono_hubDegree hz).le_iff_le

/-- Real-cast formula `(hubDegree z i : ℝ) = (2 * ((z : ℝ) - 1) ^ i - 2) / ((z : ℝ) - 2)` for
`2 < z`. -/
theorem cast_hubDegree {z : ℕ} (hz : 2 < z) (i : ℕ) :
    (hubDegree z i : ℝ) = (2 * ((z : ℝ) - 1) ^ i - 2) / ((z : ℝ) - 2) := by
  have hz_cast : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_sub_ne : (z : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz_cast)
  have hmul := congrArg (Nat.cast : ℕ → ℝ) (hubDegree_mul_sub_two hz i)
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hpow : 2 ≤ 2 * (z - 1) ^ i := by
    have h1 : 1 ≤ (z - 1) ^ i := Nat.one_le_pow i (z - 1) (by omega)
    omega
  push_cast [hz1, hz2, hpow] at hmul
  rw [eq_div_iff hz_sub_ne]
  linarith

/-! ### Exact Vertex Degrees in the Hierarchical Network -/

/-- At generation `0`, every vertex of $G_0^z$ has degree `2`. -/
@[simp]
theorem degree_hierarchicalNet_zero (z : ℕ) (u : HierarchicalNetVertex z 0) :
    (hierarchicalNet z 0).degree u = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hbij :
      #(Finset.univ.filter fun v : HierarchicalNetVertex z 0 ↦ (hierarchicalNet z 0).Adj u v) =
        #(Finset.univ.filter fun r : Fin 3 ↦ u.2 ≠ r) := by
    refine Finset.card_bij (fun v _ ↦ v.2) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_)
      (fun r hr ↦ ⟨(Fin.elim0, r), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hierarchicalNet_adj_zero] at hv ⊢
      exact hv
    · exact Prod.ext (Subsingleton.elim _ _) h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hierarchicalNet_adj_zero] at hr ⊢
      exact hr
  rw [hbij]
  have hfilt : (Finset.univ.filter fun r : Fin 3 ↦ u.2 ≠ r) = Finset.univ.erase u.2 := by
    ext r
    simp [ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u.2), Finset.card_univ, Fintype.card_fin]

private theorem degree_hierarchicalNet_succ {z t : ℕ} (w : HierarchicalNetVertex z (t + 1)) :
    (hierarchicalNet z (t + 1)).degree w =
      (hierarchicalNet z t).degree (Fin.tail w.1, w.2) +
        (if isHub w ∧ (w.1 0).1 = 0 ∧ isLargestHub (Fin.tail w.1, w.2) then
          2 * (z - 1) ^ (t + 1)
        else if isBottom w ∧ (w.1 0).1 ≠ 0 ∧ isLastLayerBottom (Fin.tail w.1, w.2) then 1
        else 0) := by
  let c : Fin z := w.1 0
  let u : HierarchicalNetVertex z t := (Fin.tail w.1, w.2)
  have hz : 0 < z := lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hw : w = hierarchicalBlockEmbed z t c u := by
    refine Prod.ext ?_ rfl
    exact (Fin.cons_self_tail w.1).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hbij :
      #(Finset.univ.filter fun v : HierarchicalNetVertex z (t + 1) ↦
          (hierarchicalNet z (t + 1)).Adj w v) =
        #(Finset.univ.filter fun p : Fin z × HierarchicalNetVertex z t ↦
          (hierarchicalNet z (t + 1)).Adj
            (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t p.1 p.2)) := by
    refine Finset.card_bij (fun v _ ↦ (hierarchicalNetVertexSuccEquiv z t).symm v)
      (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ (hierarchicalNetVertexSuccEquiv z t).symm.injective h)
      (fun p hp ↦ ⟨hierarchicalNetVertexSuccEquiv z t p, ?_,
        (hierarchicalNetVertexSuccEquiv z t).symm_apply_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [← hw, hierarchicalNetVertexSuccEquiv_symm_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hw]
      exact hp
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have hsum :
      (∑ d : Fin z, ∑ v : HierarchicalNetVertex z t,
          if (hierarchicalNet z (t + 1)).Adj
              (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)
          then 1 else 0) =
        ∑ d : Fin z,
          #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
            (hierarchicalNet z (t + 1)).Adj
              (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hdiag :
      #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
          (hierarchicalNet z (t + 1)).Adj
            (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t c v)) =
        (hierarchicalNet z t).degree u := by
    simp only [Embedding.map_adj_iff]
    rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdiag]
  congr 1
  by_cases hhub : isHub w
  · have hnotbot : ¬isBottom w := (not_isBottom_iff_isHub w).mpr hhub
    have hu_hub : u.2 = 0 := by simpa [isHub_iff, u] using hhub
    have hu_notbot : ¬isLastLayerBottom u := fun h ↦ h.1 hu_hub
    simp only [hhub, hnotbot, true_and, false_and, ↓reduceIte]
    by_cases hcond : (w.1 0).1 = 0 ∧ isLargestHub (Fin.tail w.1, w.2)
    · rw [ite_eq_left hcond]
      have hterm :
          ∀ d ∈ Finset.univ.erase c,
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
                (hierarchicalNet z (t + 1)).Adj
                  (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)) =
              2 * (z - 1) ^ t := by
        intro d hd
        have hcd : c ≠ d := (Finset.ne_of_mem_erase hd).symm
        have hset :
            (Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
                (hierarchicalNet z (t + 1)).Adj
                  (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)) =
              Finset.univ.filter (@isLastLayerBottom z t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            hierarchicalBlockEmbed_adj_iff_of_ne hcd]
          constructor
          · rintro (⟨_, _, hv⟩ | ⟨_, _, hu⟩)
            · exact hv
            · exact absurd hu hu_notbot
          · intro hv
            exact Or.inl ⟨hcond.1, hcond.2, hv⟩
        rw [hset, card_isLastLayerBottom_hierarchicalNet hz t]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, pow_succ]
      ring
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hcd : c ≠ d := (Finset.ne_of_mem_erase hd).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      rw [hierarchicalBlockEmbed_adj_iff_of_ne hcd]
      rintro (⟨hc0, hlu, _⟩ | ⟨_, _, hu⟩)
      · exact hcond ⟨hc0, hlu⟩
      · exact hu_notbot hu
  · have hbot : isBottom w := (not_isHub_iff_isBottom w).mp hhub
    have hu_bot : u.2 ≠ 0 := by simpa [isBottom_iff, u] using hbot
    have hu_nothub : ¬isLargestHub u := fun h ↦ hu_bot h.1
    simp only [hhub, hbot, false_and, true_and, ↓reduceIte]
    by_cases hcond : (w.1 0).1 ≠ 0 ∧ isLastLayerBottom (Fin.tail w.1, u.2)
    · rw [ite_eq_left hcond]
      let z0 : Fin z := ⟨0, hz⟩
      have hz0_mem : z0 ∈ Finset.univ.erase c :=
        Finset.mem_erase.mpr ⟨fun h ↦ hcond.1 (by simp [c, ← h, z0]), Finset.mem_univ z0⟩
      rw [← Finset.add_sum_erase _ _ hz0_mem]
      have hz0_ne : c ≠ z0 := (Finset.ne_of_mem_erase hz0_mem).symm
      have hz0_val :
          #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
              (hierarchicalNet z (t + 1)).Adj
                (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t z0 v)) = 1 := by
        have hset :
            (Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
                (hierarchicalNet z (t + 1)).Adj
                  (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t z0 v)) =
              Finset.univ.filter (@isLargestHub z t) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            hierarchicalBlockEmbed_adj_iff_of_ne hz0_ne]
          constructor
          · rintro (⟨_, hu, _⟩ | ⟨_, hv, _⟩)
            · exact absurd hu hu_nothub
            · exact hv
          · intro hv
            exact Or.inr ⟨rfl, hv, hcond.2⟩
        rw [hset, card_isLargestHub_hierarchicalNet hz t]
      have hother :
          ∑ d ∈ (Finset.univ.erase c).erase z0,
            #(Finset.univ.filter fun v : HierarchicalNetVertex z t ↦
                (hierarchicalNet z (t + 1)).Adj
                  (hierarchicalBlockEmbed z t c u) (hierarchicalBlockEmbed z t d v)) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hdz0 : d ≠ z0 := Finset.ne_of_mem_erase hd
        have hdc : c ≠ d := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)).symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        rw [hierarchicalBlockEmbed_adj_iff_of_ne hdc]
        rintro (⟨_, hu, _⟩ | ⟨hd0, _, _⟩)
        · exact hu_nothub hu
        · exact hdz0 (Fin.ext hd0)
      rw [hz0_val, hother, add_zero]
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hdc : c ≠ d := (Finset.ne_of_mem_erase hd).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      rw [hierarchicalBlockEmbed_adj_iff_of_ne hdc]
      rintro (⟨_, hu, _⟩ | ⟨hd0, _, hu⟩)
      · exact hu_nothub hu
      · refine hcond ⟨fun hc0 ↦ hdc (Fin.ext (hc0.trans hd0.symm)), hu⟩

/-- Exact degree formula in terms of `Papers.arxiv_2203_12361.hubDegree` for any hub vertex `u`
of `Papers.arxiv_2203_12361.hierarchicalNet z t` when `2 < z`. -/
theorem degree_hierarchicalNet_of_isHub_eq_hubDegree {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).degree u = hubDegree z (hubZeroSuffixLen u.1 + 1) := by
  induction t with
  | zero =>
    rw [degree_hierarchicalNet_zero, hubZeroSuffixLen_zero, zero_add, hubDegree_one hz]
  | succ t ih =>
    rw [degree_hierarchicalNet_succ]
    have hnotbot : ¬isBottom u := (not_isBottom_iff_isHub u).mpr hu
    simp only [hu, hnotbot, true_and, false_and, ↓reduceIte]
    have hut : isHub (Fin.tail u.1, u.2) := by simpa [isHub_iff] using hu
    rw [ih hut, hubZeroSuffixLen_succ]
    by_cases h0 : (u.1 0).1 = 0 ∧ isLargestHub (Fin.tail u.1, u.2)
    · have htail : hubZeroSuffixLen (Fin.tail u.1) = t :=
        ((isLargestHub_iff_hubZeroSuffixLen_eq (Fin.tail u.1, u.2)).mp h0.2).2
      rw [ite_eq_left h0, ite_eq_left ⟨htail, h0.1⟩]
      dsimp only
      rw [htail, hubDegree_succ hz (t + 1)]
    · have hnot : ¬(hubZeroSuffixLen (Fin.tail u.1) = t ∧ (u.1 0).1 = 0) := by
        rintro ⟨htail, hc0⟩
        exact h0 ⟨hc0, (isLargestHub_iff_hubZeroSuffixLen_eq (Fin.tail u.1, u.2)).mpr
          ⟨by simpa [isHub_iff] using hu, htail⟩⟩
      rw [ite_eq_right h0, add_zero, ite_eq_right hnot]

/-- Exact degree formula for any hub vertex `u` of `Papers.arxiv_2203_12361.hierarchicalNet z t`
when `2 < z`:
`degree u = (2 * (z - 1) ^ (hubZeroSuffixLen u.1 + 1) - 2) / (z - 2)`. -/
theorem degree_hierarchicalNet_of_isHub {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).degree u = (2 * (z - 1) ^ (hubZeroSuffixLen u.1 + 1) - 2) / (z - 2) := by
  rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_def]

/-- Denominator-cleared degree identity for any hub vertex `u` of
`Papers.arxiv_2203_12361.hierarchicalNet z t` when `2 < z`:
`degree u * (z - 2) = 2 * (z - 1) ^ (hubZeroSuffixLen u.1 + 1) - 2`. -/
theorem degree_hierarchicalNet_mul_sub_two_of_isHub {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).degree u * (z - 2) =
      2 * (z - 1) ^ (hubZeroSuffixLen u.1 + 1) - 2 := by
  rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, mul_comm, hubDegree_mul_sub_two hz]

/-- Exact degree formula for any bottom vertex `u` of
`Papers.arxiv_2203_12361.hierarchicalNet z t`:
`degree u = bottomNonzeroSuffixLen u.1 + 2`. -/
theorem degree_hierarchicalNet_of_isBottom {z t : ℕ}
    {u : HierarchicalNetVertex z t} (hu : isBottom u) :
    (hierarchicalNet z t).degree u = bottomNonzeroSuffixLen u.1 + 2 := by
  induction t with
  | zero =>
    rw [degree_hierarchicalNet_zero, bottomNonzeroSuffixLen_zero, zero_add]
  | succ t ih =>
    rw [degree_hierarchicalNet_succ]
    have hnothub : ¬isHub u := (not_isHub_iff_isBottom u).mpr hu
    simp only [hnothub, hu, false_and, true_and, ↓reduceIte]
    have hut : isBottom (Fin.tail u.1, u.2) := by simpa [isBottom_iff] using hu
    rw [ih hut, bottomNonzeroSuffixLen_succ]
    by_cases h0 : (u.1 0).1 ≠ 0 ∧ isLastLayerBottom (Fin.tail u.1, u.2)
    · have htail : bottomNonzeroSuffixLen (Fin.tail u.1) = t :=
        ((isLastLayerBottom_iff_bottomNonzeroSuffixLen_eq (Fin.tail u.1, u.2)).mp h0.2).2
      rw [ite_eq_left h0, ite_eq_left ⟨htail, h0.1⟩]
      dsimp only
      rw [htail]
    · have hnot : ¬(bottomNonzeroSuffixLen (Fin.tail u.1) = t ∧ (u.1 0).1 ≠ 0) := by
        rintro ⟨htail, hc0⟩
        exact h0 ⟨hc0, (isLastLayerBottom_iff_bottomNonzeroSuffixLen_eq (Fin.tail u.1, u.2)).mpr
          ⟨by simpa [isBottom_iff] using hu, htail⟩⟩
      rw [ite_eq_right h0, add_zero, ite_eq_right hnot]

/-- Every vertex of `Papers.arxiv_2203_12361.hierarchicalNet z t` has degree at least `2` when
`2 < z`. -/
theorem two_le_degree_hierarchicalNet {z t : ℕ} (hz : 2 < z) (u : HierarchicalNetVertex z t) :
    2 ≤ (hierarchicalNet z t).degree u := by
  by_cases hu : isHub u
  · rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu]
    have h1 : 1 ≤ hubZeroSuffixLen u.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    calc
      2 = hubDegree z 1 := (hubDegree_one hz).symm
      _ ≤ hubDegree z (hubZeroSuffixLen u.1 + 1) := (hubDegree_le_iff hz).mpr h1
  · have hbot : isBottom u := (not_isHub_iff_isBottom u).mp hu
    rw [degree_hierarchicalNet_of_isBottom hbot]
    exact Nat.le_add_left 2 _

/-- Every bottom vertex of `Papers.arxiv_2203_12361.hierarchicalNet z t` has degree at most
`t + 2`. -/
theorem degree_hierarchicalNet_le_of_isBottom {z t : ℕ} {u : HierarchicalNetVertex z t}
    (hu : isBottom u) : (hierarchicalNet z t).degree u ≤ t + 2 := by
  rw [degree_hierarchicalNet_of_isBottom hu]
  exact Nat.add_le_add_right (bottomNonzeroSuffixLen_le u.1) 2

/-- Every hub vertex of `Papers.arxiv_2203_12361.hierarchicalNet z t` has degree at most
`hubDegree z (t + 1)` when `2 < z`. -/
theorem degree_hierarchicalNet_le_of_isHub {z t : ℕ} (hz : 2 < z)
    {u : HierarchicalNetVertex z t} (hu : isHub u) :
    (hierarchicalNet z t).degree u ≤ hubDegree z (t + 1) := by
  rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_le_iff hz]
  exact Nat.succ_le_succ (hubZeroSuffixLen_le u.1)

/-! ### Exact Degree-Class Counts (Table 1) -/

private theorem card_fin_pi_split {z t : ℕ} (P : (Fin (t + 1) → Fin z) → Prop)
    [DecidablePred P] :
    #(Finset.univ.filter P) =
      ∑ c : Fin z, #(Finset.univ.filter fun f : Fin t → Fin z ↦ P (Fin.cons c f)) := by
  let e : Fin z × (Fin t → Fin z) ≃ (Fin (t + 1) → Fin z) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, Fin.tail f)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun f ↦ Fin.cons_self_tail f }
  have hbij :
      #(Finset.univ.filter P) =
        #(Finset.univ.filter fun p : Fin z × (Fin t → Fin z) ↦ P (Fin.cons p.1 p.2)) := by
    refine Finset.card_bij (fun f _ ↦ e.symm f) (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      simpa [e, Fin.cons_self_tail] using hf
    · simpa [e] using hp
  rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]

private theorem card_filter_le_hubZeroSuffixLen {z : ℕ} (hz : 0 < z) (t m : ℕ) (hm : m ≤ t) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ m ≤ hubZeroSuffixLen f) = z ^ (t - m) := by
  induction t generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  | succ t ih =>
    rw [card_fin_pi_split]
    by_cases hmt : m = t + 1
    · subst hmt
      let z0 : Fin z := ⟨0, hz⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hz0_sum :
          #(Finset.univ.filter fun f : Fin t → Fin z ↦
              t + 1 ≤ hubZeroSuffixLen (Fin.cons z0 f)) = 1 := by
        have hset :
            (Finset.univ.filter fun f : Fin t → Fin z ↦
                t + 1 ≤ hubZeroSuffixLen (Fin.cons z0 f)) =
              Finset.univ.filter fun f : Fin t → Fin z ↦ t ≤ hubZeroSuffixLen f := by
          ext f
          have hle := hubZeroSuffixLen_le f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hubZeroSuffixLen_cons, z0,
            and_true]
          split_ifs <;> omega
        rw [hset, ih t le_rfl, Nat.sub_self, pow_zero]
      have hother :
          ∑ c ∈ Finset.univ.erase z0,
            #(Finset.univ.filter fun f : Fin t → Fin z ↦
                t + 1 ≤ hubZeroSuffixLen (Fin.cons c f)) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcz0 : c ≠ z0 := Finset.ne_of_mem_erase hc
        have hc0 : c.1 ≠ 0 := fun h ↦ hcz0 (Fin.ext h)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _
        have hle := hubZeroSuffixLen_le f
        simp only [hubZeroSuffixLen_cons, hc0, and_false, ↓reduceIte]
        omega
      rw [hz0_sum, hother, add_zero, Nat.sub_self, pow_zero]
    · have hm' : m ≤ t := Nat.lt_succ_iff.mp (lt_of_le_of_ne hm hmt)
      have hterm :
          ∀ c : Fin z,
            #(Finset.univ.filter fun f : Fin t → Fin z ↦
                m ≤ hubZeroSuffixLen (Fin.cons c f)) = z ^ (t - m) := by
        intro c
        have hset :
            (Finset.univ.filter fun f : Fin t → Fin z ↦
                m ≤ hubZeroSuffixLen (Fin.cons c f)) =
              Finset.univ.filter fun f : Fin t → Fin z ↦ m ≤ hubZeroSuffixLen f := by
          ext f
          have h := le_hubZeroSuffixLen_succ_iff hm' (Fin.cons c f)
          simpa using h
        rw [hset, ih m hm']
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.succ_sub hm', pow_succ']

private theorem card_filter_le_bottomNonzeroSuffixLen {z : ℕ} (hz : 0 < z) (t m : ℕ) (hm : m ≤ t) :
    #(Finset.univ.filter fun f : Fin t → Fin z ↦ m ≤ bottomNonzeroSuffixLen f) =
      (z - 1) ^ m * z ^ (t - m) := by
  induction t generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  | succ t ih =>
    rw [card_fin_pi_split]
    by_cases hmt : m = t + 1
    · subst hmt
      let z0 : Fin z := ⟨0, hz⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hz0_sum :
          #(Finset.univ.filter fun f : Fin t → Fin z ↦
              t + 1 ≤ bottomNonzeroSuffixLen (Fin.cons z0 f)) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _
        have hle := bottomNonzeroSuffixLen_le f
        simp only [bottomNonzeroSuffixLen_cons, z0, ne_eq, not_true_eq_false,
          and_false, ↓reduceIte]
        omega
      have hother :
          ∀ c ∈ Finset.univ.erase z0,
            #(Finset.univ.filter fun f : Fin t → Fin z ↦
                t + 1 ≤ bottomNonzeroSuffixLen (Fin.cons c f)) = (z - 1) ^ t := by
        intro c hc
        have hc0 : c.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hc (Fin.ext h)
        have hset :
            (Finset.univ.filter fun f : Fin t → Fin z ↦
                t + 1 ≤ bottomNonzeroSuffixLen (Fin.cons c f)) =
              Finset.univ.filter fun f : Fin t → Fin z ↦ t ≤ bottomNonzeroSuffixLen f := by
          ext f
          have hle := bottomNonzeroSuffixLen_le f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bottomNonzeroSuffixLen_cons]
          split_ifs with hif
          · simp_all
          · constructor
            · omega
            · intro ht
              exact absurd ⟨le_antisymm hle ht, hc0⟩ hif
        rw [hset, ih t le_rfl, Nat.sub_self, pow_zero, mul_one]
      rw [hz0_sum, zero_add, Finset.sum_congr rfl hother, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.sub_self, pow_zero, mul_one, pow_succ']
    · have hm' : m ≤ t := Nat.lt_succ_iff.mp (lt_of_le_of_ne hm hmt)
      have hterm :
          ∀ c : Fin z,
            #(Finset.univ.filter fun f : Fin t → Fin z ↦
                m ≤ bottomNonzeroSuffixLen (Fin.cons c f)) = (z - 1) ^ m * z ^ (t - m) := by
        intro c
        have hset :
            (Finset.univ.filter fun f : Fin t → Fin z ↦
                m ≤ bottomNonzeroSuffixLen (Fin.cons c f)) =
              Finset.univ.filter fun f : Fin t → Fin z ↦ m ≤ bottomNonzeroSuffixLen f := by
          ext f
          have h := le_bottomNonzeroSuffixLen_succ_iff hm' (Fin.cons c f)
          simpa using h
        rw [hset, ih m hm']
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.succ_sub hm', pow_succ']
      ring

private theorem card_filter_eq_of_le_sub {α : Type*} [Fintype α]
    (g : α → ℕ) (m : ℕ) :
    #(Finset.univ.filter fun x : α ↦ g x = m) +
        #(Finset.univ.filter fun x : α ↦ m + 1 ≤ g x) =
      #(Finset.univ.filter fun x : α ↦ m ≤ g x) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : α ↦ m ≤ g x) (p := fun x ↦ g x = m)
  have hleft :
      ((Finset.univ.filter fun x : α ↦ m ≤ g x).filter fun x ↦ g x = m) =
        Finset.univ.filter fun x : α ↦ g x = m := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ge, h⟩⟩
  have hright :
      ((Finset.univ.filter fun x : α ↦ m ≤ g x).filter fun x ↦ ¬g x = m) =
        Finset.univ.filter fun x : α ↦ m + 1 ≤ g x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hleft, hright] at hpart
  exact hpart

private theorem card_isHub_filter_eq {z t : ℕ} (P : (Fin t → Fin z) → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isHub u ∧ P u.1) =
      #(Finset.univ.filter P) := by
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
    (fun f hf ↦ ⟨(f, (0 : Fin 3)), ?_, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHub_iff] at hu₁ hu₂
    exact Prod.ext h (hu₁.1.trans hu₂.1.symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHub_iff] at hf ⊢
    exact hf

private theorem card_isBottom_filter_eq {z t : ℕ} (P : (Fin t → Fin z) → Prop)
    [DecidablePred P] :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isBottom u ∧ P u.1) =
      2 * #(Finset.univ.filter P) := by
  let roles : Finset (Fin 3) := Finset.univ.filter fun r : Fin 3 ↦ r ≠ 0
  have hroles : #roles = 2 := by decide
  have hbij :
      #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦ isBottom u ∧ P u.1) =
        #(roles ×ˢ (Finset.univ.filter P)) := by
    refine Finset.card_bij (fun u _ ↦ (u.2, u.1)) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBottom_iff] at hu
      simp only [Finset.mem_product, roles, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    · injection h with h2 h1
      exact Prod.ext h1 h2
    · simp only [Finset.mem_product, roles, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBottom_iff]
      exact hp
  rw [hbij, Finset.card_product, hroles]

/-- Number of hub vertices in `Papers.arxiv_2203_12361.hierarchicalNet z t` with degree at least
`hubDegree z i` (`1 ≤ i ≤ t + 1`) equals $z^{t + 1 - i}$. -/
theorem card_isHub_degree_ge {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ t + 1) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isHub u ∧ hubDegree z i ≤ (hierarchicalNet z t).degree u) =
      z ^ (t + 1 - i) := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ hubDegree z i ≤ (hierarchicalNet z t).degree u) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ i - 1 ≤ hubZeroSuffixLen u.1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hdeg⟩
      refine ⟨hu, ?_⟩
      rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_le_iff hz] at hdeg
      omega
    · rintro ⟨hu, hlen⟩
      refine ⟨hu, ?_⟩
      rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_le_iff hz]
      omega
  rw [hset, card_isHub_filter_eq (fun f : Fin t → Fin z ↦ i - 1 ≤ hubZeroSuffixLen f),
    card_filter_le_hubZeroSuffixLen (by omega) t (i - 1) (by omega)]
  congr 1
  omega

/-- Number of bottom vertices in `Papers.arxiv_2203_12361.hierarchicalNet z t` with degree at least
`j` (`2 ≤ j ≤ t + 2`) equals $2 (z - 1)^{j - 2} z^{t + 2 - j}$. -/
theorem card_isBottom_degree_ge {z : ℕ} (hz : 0 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 2) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isBottom u ∧ j ≤ (hierarchicalNet z t).degree u) =
      2 * (z - 1) ^ (j - 2) * z ^ (t + 2 - j) := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ j ≤ (hierarchicalNet z t).degree u) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ j - 2 ≤ bottomNonzeroSuffixLen u.1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hdeg⟩
      rw [degree_hierarchicalNet_of_isBottom hu] at hdeg
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hlen⟩
      rw [degree_hierarchicalNet_of_isBottom hu]
      exact ⟨hu, by omega⟩
  rw [hset, card_isBottom_filter_eq (fun f : Fin t → Fin z ↦ j - 2 ≤ bottomNonzeroSuffixLen f),
    card_filter_le_bottomNonzeroSuffixLen hz t (j - 2) (by omega)]
  have hexp : t - (j - 2) = t + 2 - j := by omega
  rw [hexp]
  ring

/-- For `2 < z`, there is a unique hub vertex in `Papers.arxiv_2203_12361.hierarchicalNet z t` of
maximum hub degree `hubDegree z (t + 1)`. -/
theorem card_isHub_degree_eq_max {z : ℕ} (hz : 2 < z) (t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isHub u ∧ (hierarchicalNet z t).degree u = hubDegree z (t + 1)) = 1 := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ (hierarchicalNet z t).degree u = hubDegree z (t + 1)) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ hubDegree z (t + 1) ≤ (hierarchicalNet z t).degree u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, h.ge⟩,
      fun ⟨hu, h⟩ ↦ ⟨hu, le_antisymm (degree_hierarchicalNet_le_of_isHub hz hu) h⟩⟩
  rw [hset, card_isHub_degree_ge hz t (t + 1) (by omega) le_rfl, Nat.sub_self, pow_zero]

/-- For `2 < z` and `1 ≤ i ≤ t`, there are exactly `(z - 1) * z ^ (t - i)` hub vertices in
`Papers.arxiv_2203_12361.hierarchicalNet z t` of degree `hubDegree z i`. -/
theorem card_isHub_degree_eq_of_le {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ t) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isHub u ∧ (hierarchicalNet z t).degree u = hubDegree z i) =
      (z - 1) * z ^ (t - i) := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ (hierarchicalNet z t).degree u = hubDegree z i) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ hubZeroSuffixLen u.1 = i - 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hdeg⟩
      rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_inj hz] at hdeg
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hlen⟩
      rw [degree_hierarchicalNet_of_isHub_eq_hubDegree hz hu, hubDegree_inj hz]
      exact ⟨hu, by omega⟩
  rw [hset, card_isHub_filter_eq (fun f : Fin t → Fin z ↦ hubZeroSuffixLen f = i - 1)]
  have hsub := card_filter_eq_of_le_sub (fun f : Fin t → Fin z ↦ hubZeroSuffixLen f) (i - 1)
  have hle1 :
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ i - 1 ≤ hubZeroSuffixLen f) =
        z ^ (t - (i - 1)) :=
    card_filter_le_hubZeroSuffixLen (by omega) t (i - 1) (by omega)
  have hle2 :
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ i - 1 + 1 ≤ hubZeroSuffixLen f) =
        z ^ (t - (i - 1 + 1)) :=
    card_filter_le_hubZeroSuffixLen (by omega) t (i - 1 + 1) (by omega)
  rw [hle1, hle2] at hsub
  have hexp1 : t - (i - 1) = (t - i) + 1 := by omega
  have hexp2 : t - (i - 1 + 1) = t - i := by omega
  rw [hexp1, hexp2, pow_succ'] at hsub
  have hmul : (z - 1) * z ^ (t - i) + z ^ (t - i) = z * z ^ (t - i) := by
    have hz1 : 1 ≤ z := by omega
    zify [hz1]
    ring
  omega

/-- For `2 < z` and `1 ≤ i ≤ t + 1`, the number of hub vertices in
`Papers.arxiv_2203_12361.hierarchicalNet z t` with degree `hubDegree z i` equals `1` when
`i = t + 1`, and `(z - 1) * z ^ (t - i)` when `1 ≤ i ≤ t`. -/
theorem card_isHub_degree_eq {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ t + 1) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isHub u ∧ (hierarchicalNet z t).degree u = hubDegree z i) =
      if i = t + 1 then 1 else (z - 1) * z ^ (t - i) := by
  split_ifs with h
  · subst h
    exact card_isHub_degree_eq_max hz t
  · exact card_isHub_degree_eq_of_le hz t i hi1 (by omega)

/-- For `0 < z`, there are `2 * (z - 1) ^ t` bottom vertices in
`Papers.arxiv_2203_12361.hierarchicalNet z t` of maximum bottom degree `t + 2`. -/
theorem card_isBottom_degree_eq_max {z : ℕ} (hz : 0 < z) (t : ℕ) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isBottom u ∧ (hierarchicalNet z t).degree u = t + 2) =
      2 * (z - 1) ^ t := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ (hierarchicalNet z t).degree u = t + 2) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ t + 2 ≤ (hierarchicalNet z t).degree u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, h.ge⟩,
      fun ⟨hu, h⟩ ↦ ⟨hu, le_antisymm (degree_hierarchicalNet_le_of_isBottom hu) h⟩⟩
  rw [hset, card_isBottom_degree_ge hz t (t + 2) (by omega) le_rfl]
  simp

/-- For `0 < z` and `2 ≤ j ≤ t + 1`, there are `2 * (z - 1) ^ (j - 2) * z ^ (t + 1 - j)` bottom
vertices in `Papers.arxiv_2203_12361.hierarchicalNet z t` of degree `j`. -/
theorem card_isBottom_degree_eq_of_le {z : ℕ} (hz : 0 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 1) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isBottom u ∧ (hierarchicalNet z t).degree u = j) =
      2 * (z - 1) ^ (j - 2) * z ^ (t + 1 - j) := by
  have hset :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ (hierarchicalNet z t).degree u = j) =
        (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ bottomNonzeroSuffixLen u.1 = j - 2) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hdeg⟩
      rw [degree_hierarchicalNet_of_isBottom hu] at hdeg
      exact ⟨hu, by omega⟩
    · rintro ⟨hu, hlen⟩
      rw [degree_hierarchicalNet_of_isBottom hu]
      exact ⟨hu, by omega⟩
  rw [hset, card_isBottom_filter_eq (fun f : Fin t → Fin z ↦ bottomNonzeroSuffixLen f = j - 2)]
  have hsub := card_filter_eq_of_le_sub (fun f : Fin t → Fin z ↦ bottomNonzeroSuffixLen f) (j - 2)
  have hle1 :
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ j - 2 ≤ bottomNonzeroSuffixLen f) =
        (z - 1) ^ (j - 2) * z ^ (t - (j - 2)) :=
    card_filter_le_bottomNonzeroSuffixLen hz t (j - 2) (by omega)
  have hle2 :
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ j - 2 + 1 ≤ bottomNonzeroSuffixLen f) =
        (z - 1) ^ (j - 2 + 1) * z ^ (t - (j - 2 + 1)) :=
    card_filter_le_bottomNonzeroSuffixLen hz t (j - 2 + 1) (by omega)
  rw [hle1, hle2] at hsub
  have hexp1 : t - (j - 2) = (t + 1 - j) + 1 := by omega
  have hexp2 : t - (j - 2 + 1) = t + 1 - j := by omega
  rw [hexp1, hexp2] at hsub
  have hmul :
      (z - 1) ^ (j - 2) * z ^ (t + 1 - j) + (z - 1) ^ (j - 2 + 1) * z ^ (t + 1 - j) =
        (z - 1) ^ (j - 2) * z ^ ((t + 1 - j) + 1) := by
    have hz1 : 1 ≤ z := hz
    zify [hz1]
    rw [pow_succ, pow_succ]
    ring
  have hcnt :
      #(Finset.univ.filter fun f : Fin t → Fin z ↦ bottomNonzeroSuffixLen f = j - 2) =
        (z - 1) ^ (j - 2) * z ^ (t + 1 - j) := by
    omega
  rw [hcnt]
  ring

/-- For `0 < z` and `2 ≤ j ≤ t + 2`, the number of bottom vertices in
`Papers.arxiv_2203_12361.hierarchicalNet z t` with degree `j` equals `2 * (z - 1) ^ t` when
`j = t + 2`, and `2 * (z - 1) ^ (j - 2) * z ^ (t + 1 - j)` when `2 ≤ j ≤ t + 1`. -/
theorem card_isBottom_degree_eq {z : ℕ} (hz : 0 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 2) :
    #(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
        isBottom u ∧ (hierarchicalNet z t).degree u = j) =
      if j = t + 2 then 2 * (z - 1) ^ t else 2 * (z - 1) ^ (j - 2) * z ^ (t + 1 - j) := by
  split_ifs with h
  · subst h
    exact card_isBottom_degree_eq_max hz t
  · exact card_isBottom_degree_eq_of_le hz t j hj2 (by omega)

/-! ### Cumulative Degree Distributions -/

/-- Cumulative degree distribution $P_{\mathrm{cum}}(K \ge k)$ of a finite simple graph `G`,
defined as the fraction of vertices having degree at least `k`. -/
noncomputable def totalCumulDegreeDist {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  (#(Finset.univ.filter fun u : V ↦ k ≤ G.degree u) : ℝ) / (Fintype.card V : ℝ)

/-- Unfolding formula for `Papers.arxiv_2203_12361.totalCumulDegreeDist`. -/
theorem totalCumulDegreeDist_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (k : ℕ) :
    totalCumulDegreeDist G k =
      (#(Finset.univ.filter fun u : V ↦ k ≤ G.degree u) : ℝ) / (Fintype.card V : ℝ) :=
  rfl

/-- Role-restricted cumulative degree fraction for hub vertices of
`Papers.arxiv_2203_12361.hierarchicalNet z t`, measuring the fraction of all vertices in $G_t^z$
that are hub vertices of degree at least `k`. -/
noncomputable def hubCumulDegreeDist (z t k : ℕ) : ℝ :=
  (#(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
      isHub u ∧ k ≤ (hierarchicalNet z t).degree u) : ℝ) /
    (Fintype.card (HierarchicalNetVertex z t) : ℝ)

/-- Unfolding formula for `Papers.arxiv_2203_12361.hubCumulDegreeDist`. -/
theorem hubCumulDegreeDist_def (z t k : ℕ) :
    hubCumulDegreeDist z t k =
      (#(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ k ≤ (hierarchicalNet z t).degree u) : ℝ) /
        (Fintype.card (HierarchicalNetVertex z t) : ℝ) :=
  rfl

/-- Role-restricted cumulative degree fraction for bottom vertices of
`Papers.arxiv_2203_12361.hierarchicalNet z t`, measuring the fraction of all vertices in $G_t^z$
that are bottom vertices of degree at least `j`. -/
noncomputable def bottomCumulDegreeDist (z t j : ℕ) : ℝ :=
  (#(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
      isBottom u ∧ j ≤ (hierarchicalNet z t).degree u) : ℝ) /
    (Fintype.card (HierarchicalNetVertex z t) : ℝ)

/-- Unfolding formula for `Papers.arxiv_2203_12361.bottomCumulDegreeDist`. -/
theorem bottomCumulDegreeDist_def (z t j : ℕ) :
    bottomCumulDegreeDist z t j =
      (#(Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ j ≤ (hierarchicalNet z t).degree u) : ℝ) /
        (Fintype.card (HierarchicalNetVertex z t) : ℝ) :=
  rfl

/-- The total cumulative degree distribution of `Papers.arxiv_2203_12361.hierarchicalNet z t`
decomposes as the sum of the hub and bottom role-restricted cumulative fractions. -/
theorem totalCumulDegreeDist_hierarchicalNet_eq_add (z t k : ℕ) :
    totalCumulDegreeDist (hierarchicalNet z t) k =
      hubCumulDegreeDist z t k + bottomCumulDegreeDist z t k := by
  rw [totalCumulDegreeDist_def, hubCumulDegreeDist_def, bottomCumulDegreeDist_def, ← add_div]
  congr 1
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
      k ≤ (hierarchicalNet z t).degree u)
    (p := isHub)
  have h1 :
      ((Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          k ≤ (hierarchicalNet z t).degree u).filter isHub) =
        Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isHub u ∧ k ≤ (hierarchicalNet z t).degree u := by
    ext u
    simp [and_comm]
  have h2 :
      ((Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          k ≤ (hierarchicalNet z t).degree u).filter fun u ↦ ¬isHub u) =
        Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ k ≤ (hierarchicalNet z t).degree u := by
    ext u
    simp [and_comm]
  rw [h1, h2] at hpart
  exact_mod_cast hpart.symm

/-- For `2 < z` and `k ≤ 2`, every vertex of `Papers.arxiv_2203_12361.hierarchicalNet z t` has
degree at least `k`, so `totalCumulDegreeDist (hierarchicalNet z t) k = 1`. -/
theorem totalCumulDegreeDist_hierarchicalNet_of_le_two {z : ℕ} (hz : 2 < z) (t k : ℕ)
    (hk : k ≤ 2) :
    totalCumulDegreeDist (hierarchicalNet z t) k = 1 := by
  rw [totalCumulDegreeDist_def]
  have hall :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          k ≤ (hierarchicalNet z t).degree u) = Finset.univ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hk.trans (two_le_degree_hierarchicalNet hz u)
  rw [hall, Finset.card_univ]
  have hcard : (Fintype.card (HierarchicalNetVertex z t) : ℝ) ≠ 0 := by
    rw [card_hierarchicalNetVertex]
    positivity
  exact div_self hcard

/-- For `t + 2 < k`, no bottom vertex has degree at least `k`, so
`bottomCumulDegreeDist z t k = 0` and `totalCumulDegreeDist` equals `hubCumulDegreeDist`. -/
theorem totalCumulDegreeDist_hierarchicalNet_of_lt_degree (z t k : ℕ) (hk : t + 2 < k) :
    totalCumulDegreeDist (hierarchicalNet z t) k = hubCumulDegreeDist z t k := by
  rw [totalCumulDegreeDist_hierarchicalNet_eq_add, bottomCumulDegreeDist_def]
  have hempty :
      (Finset.univ.filter fun u : HierarchicalNetVertex z t ↦
          isBottom u ∧ k ≤ (hierarchicalNet z t).degree u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u _ h
    exact absurd (h.2.trans (degree_hierarchicalNet_le_of_isBottom h.1)) (not_le_of_gt hk)
  rw [hempty]
  simp

/-- Quotient expression for `Papers.arxiv_2203_12361.hubCumulDegreeDist`: for `2 < z` and
`1 ≤ i ≤ t + 1`, `hubCumulDegreeDist z t (hubDegree z i) = z ^ (t + 1 - i) / (3 * z ^ t)`. -/
theorem hubCumulDegreeDist_eq_div {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i)
    (hit : i ≤ t + 1) :
    hubCumulDegreeDist z t (hubDegree z i) =
      (z : ℝ) ^ (t + 1 - i) / (3 * (z : ℝ) ^ t) := by
  rw [hubCumulDegreeDist_def, card_isHub_degree_ge hz t i hi1 hit, card_hierarchicalNetVertex]
  push_cast
  rfl

/-- Integer-power expression for `Papers.arxiv_2203_12361.hubCumulDegreeDist`: for `2 < z` and
`1 ≤ i ≤ t + 1`, `hubCumulDegreeDist z t (hubDegree z i) = (z / 3) * z ^ (-i)`. -/
theorem hubCumulDegreeDist_eq_zpow {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i)
    (hit : i ≤ t + 1) :
    hubCumulDegreeDist z t (hubDegree z i) = ((z : ℝ) / 3) * (z : ℝ) ^ (-(i : ℤ)) := by
  rw [hubCumulDegreeDist_eq_div hz t i hi1 hit]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz_ne : (z : ℝ) ≠ 0 := ne_of_gt hz_pos
  have hexp : t + 1 = (t + 1 - i) + i := by omega
  have hpow : (z : ℝ) ^ t * (z : ℝ) = (z : ℝ) ^ (t + 1 - i) * (z : ℝ) ^ i := by
    rw [← pow_succ, ← pow_add]
    congr 1
  rw [zpow_neg, zpow_natCast]
  field_simp [hz_ne]
  linarith

/-- Closed-form real-power identity for `Papers.arxiv_2203_12361.hubCumulDegreeDist`: for
`2 < z` and `1 ≤ i ≤ t + 1`,
`hubCumulDegreeDist z t (hubDegree z i) = (z / 3) * ((z - 1) ^ i) ^ (-log z / log (z - 1))`. -/
theorem hubCumulDegreeDist_eq {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i)
    (hit : i ≤ t + 1) :
    hubCumulDegreeDist z t (hubDegree z i) =
      ((z : ℝ) / 3) *
        (((z : ℝ) - 1) ^ i : ℝ) ^ (-Real.log (z : ℝ) / Real.log ((z : ℝ) - 1)) := by
  rw [hubCumulDegreeDist_eq_zpow hz t i hi1 hit]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1_gt : (1 : ℝ) < (z : ℝ) - 1 := by
    have hz2 : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := zero_lt_one.trans hz1_gt
  have hlog_ne : Real.log ((z : ℝ) - 1) ≠ 0 := ne_of_gt (Real.log_pos hz1_gt)
  rw [Real.rpow_def_of_pos (pow_pos hz1_pos i), Real.log_pow]
  have hmul :
      (i : ℝ) * Real.log ((z : ℝ) - 1) * (-Real.log (z : ℝ) / Real.log ((z : ℝ) - 1)) =
        -((i : ℝ) * Real.log (z : ℝ)) := by
    field_simp [hlog_ne]
  rw [hmul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hz_pos i), zpow_neg,
    zpow_natCast]

/-- Exact affine power-law identity for `Papers.arxiv_2203_12361.hubCumulDegreeDist` directly in
terms of $k_i = \mathrm{hubDegree}\ z\ i$ and $\gamma = 1 + \frac{\ln z}{\ln(z - 1)}$:
$P_{\mathrm{cum}}^{\mathrm{hub}}(K \ge k_i) =
\frac{z}{3}\left(\frac{z - 2}{2} k_i + 1\right)^{1 - \gamma}$. -/
theorem hubCumulDegreeDist_eq_affine_rpow {z : ℕ} (hz : 2 < z) (t i : ℕ) (hi1 : 1 ≤ i)
    (hit : i ≤ t + 1) :
    hubCumulDegreeDist z t (hubDegree z i) =
      ((z : ℝ) / 3) * ((((z : ℝ) - 2) / 2) * (hubDegree z i : ℝ) + 1) ^
        (1 - (1 + Real.log (z : ℝ) / Real.log ((z : ℝ) - 1))) := by
  rw [hubCumulDegreeDist_eq hz t i hi1 hit]
  have hz2 : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_sub_ne : (z : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz2)
  have hbase : (((z : ℝ) - 2) / 2) * (hubDegree z i : ℝ) + 1 = ((z : ℝ) - 1) ^ i := by
    rw [cast_hubDegree hz i]
    field_simp [hz_sub_ne]
    ring
  have hexp :
      1 - (1 + Real.log (z : ℝ) / Real.log ((z : ℝ) - 1)) =
        -Real.log (z : ℝ) / Real.log ((z : ℝ) - 1) := by
    ring
  rw [hbase, hexp]

/-- Repaired exact power-law scaling identity for hub vertices in terms of the shifted degree
$k_i + \frac{2}{z - 2}$ and the `z`-dependent prefactor
$\frac{z}{3}\left(\frac{z - 2}{2}\right)^{1 - \gamma}$, where
$\gamma = 1 + \frac{\ln z}{\ln(z - 1)}$. -/
theorem hubCumulDegreeDist_eq_prefactor_mul_rpow {z : ℕ} (hz : 2 < z) (t i : ℕ)
    (hi1 : 1 ≤ i) (hit : i ≤ t + 1) :
    hubCumulDegreeDist z t (hubDegree z i) =
      (((z : ℝ) / 3) *
          (((z : ℝ) - 2) / 2) ^ (1 - (1 + Real.log (z : ℝ) / Real.log ((z : ℝ) - 1)))) *
        ((hubDegree z i : ℝ) + 2 / ((z : ℝ) - 2)) ^
          (1 - (1 + Real.log (z : ℝ) / Real.log ((z : ℝ) - 1))) := by
  rw [hubCumulDegreeDist_eq_affine_rpow hz t i hi1 hit]
  have hz2 : (2 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hz_sub_pos : (0 : ℝ) < (z : ℝ) - 2 := sub_pos.mpr hz2
  have ha_nonneg : (0 : ℝ) ≤ ((z : ℝ) - 2) / 2 := by positivity
  have hb_nonneg : (0 : ℝ) ≤ (hubDegree z i : ℝ) + 2 / ((z : ℝ) - 2) := by positivity
  rw [mul_assoc, ← Real.mul_rpow ha_nonneg hb_nonneg]
  have hbase :
      (((z : ℝ) - 2) / 2) * ((hubDegree z i : ℝ) + 2 / ((z : ℝ) - 2)) =
        (((z : ℝ) - 2) / 2) * (hubDegree z i : ℝ) + 1 := by
    have hz_sub_ne : (z : ℝ) - 2 ≠ 0 := ne_of_gt hz_sub_pos
    field_simp [hz_sub_ne]
  rw [hbase]

/-- Unsimplified ratio expression for `Papers.arxiv_2203_12361.bottomCumulDegreeDist`: for
`1 < z` and `2 ≤ j ≤ t + 2`,
`bottomCumulDegreeDist z t j = (2 * (z - 1)^t / (3 * z^t)) * (z / (z - 1))^(t + 2 - j)`. -/
theorem bottomCumulDegreeDist_eq_div {z : ℕ} (hz : 1 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 2) :
    bottomCumulDegreeDist z t j =
      (2 * ((z : ℝ) - 1) ^ t / (3 * (z : ℝ) ^ t)) *
        ((z : ℝ) / ((z : ℝ) - 1)) ^ (t + 2 - j) := by
  rw [bottomCumulDegreeDist_def, card_isBottom_degree_ge (by omega) t j hj2 hjt,
    card_hierarchicalNetVertex]
  have hz1 : 1 ≤ z := by omega
  push_cast [hz1]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by
    have hz1r : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  have hz_ne : (z : ℝ) ≠ 0 := ne_of_gt hz_pos
  have hz1_ne : (z : ℝ) - 1 ≠ 0 := ne_of_gt hz1_pos
  have hexp : t = (j - 2) + (t + 2 - j) := by omega
  have h1 : (z : ℝ) ^ t = (z : ℝ) ^ (j - 2) * (z : ℝ) ^ (t + 2 - j) := by
    rw [← pow_add, ← hexp]
  have h2 : ((z : ℝ) - 1) ^ t = ((z : ℝ) - 1) ^ (j - 2) * ((z : ℝ) - 1) ^ (t + 2 - j) := by
    rw [← pow_add, ← hexp]
  rw [div_pow, h1, h2]
  field_simp [hz_ne, hz1_ne]

/-- Closed-form exponential expression for `Papers.arxiv_2203_12361.bottomCumulDegreeDist`: for
`0 < z` and `2 ≤ j ≤ t + 2`, `bottomCumulDegreeDist z t j = (2 / 3) * ((z - 1) / z) ^ (j - 2)`. -/
theorem bottomCumulDegreeDist_eq {z : ℕ} (hz : 0 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 2) :
    bottomCumulDegreeDist z t j =
      (2 : ℝ) / 3 * (((z : ℝ) - 1) / (z : ℝ)) ^ (j - 2) := by
  rw [bottomCumulDegreeDist_def, card_isBottom_degree_ge hz t j hj2 hjt,
    card_hierarchicalNetVertex]
  have hz1 : 1 ≤ z := hz
  push_cast [hz1]
  have hz_ne : (z : ℝ) ≠ 0 := by positivity
  have hzt : (z : ℝ) ^ t = (z : ℝ) ^ (j - 2) * (z : ℝ) ^ (t + 2 - j) := by
    have hexp : t = (j - 2) + (t + 2 - j) := by omega
    conv_lhs => rw [hexp, pow_add]
  rw [div_pow, hzt]
  field_simp [hz_ne]

/-- Repaired exact exponential scaling theorem for bottom vertices with explicit prefactor
`2 / (3 * θ ^ 2)` where `θ = (z - 1) / z` (`1 < z`, `2 ≤ j ≤ t + 2`). -/
theorem bottomCumulDegreeDist_eq_prefactor_mul_pow {z : ℕ} (hz : 1 < z) (t j : ℕ) (hj2 : 2 ≤ j)
    (hjt : j ≤ t + 2) :
    bottomCumulDegreeDist z t j =
      (2 / (3 * (((z : ℝ) - 1) / (z : ℝ)) ^ 2)) * (((z : ℝ) - 1) / (z : ℝ)) ^ j := by
  rw [bottomCumulDegreeDist_eq (by omega) t j hj2 hjt]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by
    have hz1r : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    linarith
  have htheta_ne : (((z : ℝ) - 1) / (z : ℝ)) ≠ 0 := div_ne_zero (ne_of_gt hz1_pos) (ne_of_gt hz_pos)
  have hexp : j = (j - 2) + 2 := by omega
  conv_rhs =>
    rhs
    rw [hexp, pow_add]
  field_simp [htheta_ne]

/-! ### Discrepancy Counterexamples and Exponent Bounds -/

/-- Counterexample for $z = 4$, $t = 3$, and hub generation $i = 2$ (degree $k_2 = 8$):
both `hubCumulDegreeDist 4 3 8` and `totalCumulDegreeDist (hierarchicalNet 4 3) 8` equal `1 / 12`,
differing from $8^{1 - \gamma}$ (and even from $(4 / 3) \cdot 8^{1 - \gamma}$, since
$(z - 1)^2 = 9 \ne 8$), where $\gamma = 1 + \ln 4 / \ln 3$. -/
theorem erratum_hub_cumul_prefactor_counterexample :
    hubDegree 4 2 = 8 ∧
    hubCumulDegreeDist 4 3 8 = 1 / 12 ∧
    totalCumulDegreeDist (hierarchicalNet 4 3) 8 = 1 / 12 ∧
    hubCumulDegreeDist 4 3 8 ≠
      (8 : ℝ) ^ (1 - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1))) ∧
    hubCumulDegreeDist 4 3 8 ≠
      ((4 : ℝ) / 3) * (8 : ℝ) ^ (1 - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1))) := by
  have hk2 : hubDegree 4 2 = 8 := by
    rw [hubDegree_two (by omega)]
  have hhub : hubCumulDegreeDist 4 3 8 = 1 / 12 := by
    rw [← hk2, hubCumulDegreeDist_eq_div (by omega) 3 2 (by omega) (by omega)]
    norm_num
  have htot : totalCumulDegreeDist (hierarchicalNet 4 3) 8 = 1 / 12 := by
    rw [totalCumulDegreeDist_hierarchicalNet_of_lt_degree 4 3 8 (by omega), hhub]
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hpow_cmp : (3 : ℝ) ^ (5 : ℕ) < (4 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog_cmp : (5 : ℝ) / 4 < Real.log 4 / Real.log 3 := by
    have h1 : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((4 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow_cmp
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    rw [lt_div_iff₀ hlog3_pos]
    linarith
  have hrpow_gt_12 : (12 : ℝ) < (8 : ℝ) ^ (Real.log 4 / Real.log 3) := by
    have h8_54 : (12 : ℝ) < (8 : ℝ) ^ (5 / 4 : ℝ) := by
      have hpow12 : (12 : ℝ) ^ (4 : ℝ) < ((8 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos : (0 : ℝ) < (4 : ℝ) := by norm_num
      exact lt_of_pow_lt_pow_left₀ (n := 4) (by positivity)
        (by simpa [Real.rpow_natCast] using hpow12)
    have hrpow_mono : (8 : ℝ) ^ (5 / 4 : ℝ) < (8 : ℝ) ^ (Real.log 4 / Real.log 3) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_cmp
    exact h8_54.trans hrpow_mono
  have hne1 :
      hubCumulDegreeDist 4 3 8 ≠
        (8 : ℝ) ^ (1 - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1))) := by
    rw [hhub]
    have hexp :
        (1 : ℝ) - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1)) =
          -(Real.log 4 / Real.log 3) := by
      norm_num
    rw [hexp, Real.rpow_neg (by norm_num)]
    have hinv : ((8 : ℝ) ^ (Real.log 4 / Real.log 3))⁻¹ < (12 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hrpow_gt_12
    norm_num at hinv
    exact ne_of_gt hinv
  have hne2 :
      hubCumulDegreeDist 4 3 8 ≠
        ((4 : ℝ) / 3) * (8 : ℝ) ^ (1 - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1))) := by
    have h9 := hubCumulDegreeDist_eq (z := 4) (by omega) 3 2 (by omega) (by omega)
    rw [hk2] at h9
    norm_num at h9
    rw [h9]
    have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hpos : (0 : ℝ) < Real.log 4 / Real.log 3 := div_pos hlog4_pos hlog3_pos
    have hrpow_pos_lt :
        (8 : ℝ) ^ (Real.log 4 / Real.log 3) < (9 : ℝ) ^ (Real.log 4 / Real.log 3) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hpos
    have hrpow_lt :
        (9 : ℝ) ^ (-(Real.log 4 / Real.log 3)) < (8 : ℝ) ^ (-(Real.log 4 / Real.log 3)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      exact inv_strictAnti₀ (by positivity) hrpow_pos_lt
    have hexp1 :
        -Real.log 4 / Real.log 3 = -(Real.log 4 / Real.log 3) := neg_div _ _
    have hexp2 :
        (1 : ℝ) - (1 + Real.log 4 / Real.log ((4 : ℝ) - 1)) =
          -(Real.log 4 / Real.log 3) := by
      norm_num
    rw [hexp1, hexp2]
    exact ne_of_lt (mul_lt_mul_of_pos_left hrpow_lt (by norm_num))
  exact ⟨hk2, hhub, htot, hne1, hne2⟩

/-- Counterexample for $z = 4$, $t = 3$, and $j = 2$: `bottomCumulDegreeDist 4 3 2 = 2 / 3` and
`totalCumulDegreeDist (hierarchicalNet 4 3) 2 = 1`, whereas $\theta^2 = (3 / 4)^2 = 9 / 16$. -/
theorem erratum_bottom_cumul_prefactor_counterexample :
    bottomCumulDegreeDist 4 3 2 = 2 / 3 ∧
    bottomCumulDegreeDist 4 3 2 ≠ (((4 : ℝ) - 1) / 4) ^ (2 : ℕ) ∧
    totalCumulDegreeDist (hierarchicalNet 4 3) 2 = 1 ∧
    totalCumulDegreeDist (hierarchicalNet 4 3) 2 ≠ (((4 : ℝ) - 1) / 4) ^ (2 : ℕ) := by
  have hbot : bottomCumulDegreeDist 4 3 2 = 2 / 3 := by
    rw [bottomCumulDegreeDist_eq (by omega) 3 2 le_rfl (by omega)]
    norm_num
  have htot : totalCumulDegreeDist (hierarchicalNet 4 3) 2 = 1 :=
    totalCumulDegreeDist_hierarchicalNet_of_le_two (by omega) 3 2 le_rfl
  refine ⟨hbot, ?_, htot, ?_⟩ <;> norm_num [hbot, htot]

/-- At $z = 3$, the hub power-law exponent $1 + \frac{\ln 3}{\ln 2}$ exceeds $5 / 2$ (since
$2^3 = 8 < 9 = 3^2$). -/
theorem erratum_gamma_three_gt_five_halves :
    (2.5 : ℝ) < 1 + Real.log 3 / Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hfrac : (1.5 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  linarith

/-- At $z = 3$, the hub power-law exponent $1 + \frac{\ln 3}{\ln 2}$ strictly exceeds $2$. -/
theorem erratum_gamma_three_gt_two :
    (2 : ℝ) < 1 + Real.log 3 / Real.log 2 :=
  lt_trans (by norm_num) erratum_gamma_three_gt_five_halves

/-- At $z = 3$, $1 + \frac{\ln 3}{\ln 2} \neq 1.69$. -/
theorem erratum_gamma_three_ne_169 :
    1 + Real.log 3 / Real.log 2 ≠ 1.69 :=
  ne_of_gt (lt_trans (by norm_num) erratum_gamma_three_gt_five_halves)

end Papers.arxiv_2203_12361
