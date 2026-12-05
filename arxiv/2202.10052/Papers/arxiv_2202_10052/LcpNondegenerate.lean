module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2202_10052.SparseAffineFeasibility

/-!
# Linear Complementarity Feasibility Setup and Nondegenerate Matrices

Formalizes Section 6.2 LCP feasibility setup, Section 6.2.1 through
Theorem 6.7 (nondegenerate matrices, Lemma , Theorem
), and shared LCP linear-algebra characterizations from Jan
Harold Alcantara and Ching-pei Lee, *Global convergence and acceleration of projection methods for
feasibility problems involving union convex sets* (`arXiv:2202.10052v1`,
`pm-lcp.tex`, lines 889–918 and 4233–4419), under standard Lean
axioms.

## Main declarations & source correspondence

- , : `lcpMatrix`, `hasFullRowRank_lcpMatrix`, `lcpCompSet`,
  `mem_inter_lcp_iff_isLCPSolution`.
- : `mem_metricProjSet_lcpCompSet_iff`, `nonempty_metricProjSet_lcpCompSet`.
- , : `lcpIndexFinset`, `lcpCone`,
  `lcpCompSet_eq_iUnion_lcpCone`, `nearestPointProj_lcpCone`.
- Section 6.2.1 & : `IsNondegenerateMatrix`,
  `isNondegenerateMatrix_of_isPMatrix`, `lcpMatrix_submatrix_rank_of_isNondegenerate`,
  `lcpMatrix_lower_bound_coordSubspace_of_isNondegenerate`,
  `lcpMatrix_lower_bound_of_isNondegenerate`.
- : `lcp_global_nondegenerate`,
  `lcp_nondegenerate_nonvacuity_witness`.
- Shared linear-algebra helpers (`[ACT21, Prop. 2.11]`): `mem_range_lcpMatrix_transpose_iff`,
  `quadAffineGrad_mem_range_lcpMatrix_transpose`, `quadAffineGrad_eq_zero_iff_mem_affineSet`,
  `eq_zero_of_isNondegenerate_of_range_transpose_of_compl`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. LCP Feasibility Reformulation, Union-Convex Decomposition, and Projections -/

section LcpSetup

/-- Block matrix $A = [M, -I_n] \in \mathbb{R}^{n \times 2n}$ in the feasibility reformulation of
$\mathrm{LCP}(M, -b)$. -/
def lcpMatrix {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Matrix n (n ⊕ n) ℝ :=
  Matrix.fromCols M (-1)

/-- Definitional unfolding of `lcpMatrix`. -/
theorem lcpMatrix_def {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    lcpMatrix M = Matrix.fromCols M (-1) := by rfl

/-- Left block entry of `lcpMatrix M`. -/
@[simp, grind =]
theorem lcpMatrix_inl {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i j : n) :
    lcpMatrix M i (Sum.inl j) = M i j := by simp [lcpMatrix_def]

/-- Right block entry of `lcpMatrix M`. -/
@[simp, grind =]
theorem lcpMatrix_inr {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) (i j : n) :
    lcpMatrix M i (Sum.inr j) = -(if i = j then (1 : ℝ) else 0) := by
  simp [lcpMatrix_def, Matrix.one_apply]

/-- Action of `lcpMatrix M` on $w = (x, y) \in \mathbb{R}^{n \oplus n}$: $A w = M x - y$. -/
theorem lcpMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (w : n ⊕ n → ℝ) :
    lcpMatrix M *ᵥ w = M *ᵥ (fun j ↦ w (Sum.inl j)) - (fun j ↦ w (Sum.inr j)) := by
  rw [lcpMatrix_def, Matrix.fromCols_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, ← sub_eq_add_neg]
  rfl

/-- Left-block entries of $([M, -I_n])^\top y$ equal $M^\top y$. -/
@[simp]
theorem lcpMatrix_transpose_mulVec_inl {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (y : n → ℝ) (j : n) :
    ((lcpMatrix M)ᵀ *ᵥ y) (Sum.inl j) = (Mᵀ *ᵥ y) j := by simp [Matrix.mulVec, dotProduct]

/-- Right-block entries of $([M, -I_n])^\top y$ equal $-y$. -/
@[simp]
theorem lcpMatrix_transpose_mulVec_inr {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (y : n → ℝ) (j : n) :
    ((lcpMatrix M)ᵀ *ᵥ y) (Sum.inr j) = -y j := by simp [Matrix.mulVec, dotProduct]

/-- $A = [M, -I_n]$ has full row rank for every square matrix $M \in \mathbb{R}^{n \times n}$. -/
theorem hasFullRowRank_lcpMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (lcpMatrix M).HasFullRowRank :=
  Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨Sum.elim 0 (-y), by rw [lcpMatrix_mulVec]; ext j; simp [Matrix.mulVec, dotProduct]⟩

/-- Complementarity set $S_2 = \{w = (x, y) \in \mathbb{R}^{2n} : x_j \ge 0,\; y_j \ge 0,\;
x_j y_j = 0 \;\forall j\}$. -/
def lcpCompSet (n : Type*) : Set (EuclideanSpace ℝ (n ⊕ n)) :=
  {w | ∀ j : n, 0 ≤ w (Sum.inl j) ∧ 0 ≤ w (Sum.inr j) ∧ w (Sum.inl j) * w (Sum.inr j) = 0}

/-- Definitional unfolding of `lcpCompSet`. -/
theorem lcpCompSet_def (n : Type*) :
    lcpCompSet n =
      {w | ∀ j : n, 0 ≤ w (Sum.inl j) ∧ 0 ≤ w (Sum.inr j) ∧ w (Sum.inl j) * w (Sum.inr j) = 0} :=
  by rfl

/-- Membership characterization of `lcpCompSet`. -/
@[simp, grind =]
theorem mem_lcpCompSet_iff {n : Type*} {w : EuclideanSpace ℝ (n ⊕ n)} :
    w ∈ lcpCompSet n ↔
      ∀ j : n, 0 ≤ w (Sum.inl j) ∧ 0 ≤ w (Sum.inr j) ∧ w (Sum.inl j) * w (Sum.inr j) = 0 :=
  by rfl

/-- Zero belongs to `lcpCompSet n`. -/
theorem zero_mem_lcpCompSet (n : Type*) : (0 : EuclideanSpace ℝ (n ⊕ n)) ∈ lcpCompSet n :=
  fun _ ↦ ⟨le_rfl, le_rfl, mul_zero 0⟩

/-- `lcpCompSet n` is closed. -/
theorem isClosed_lcpCompSet (n : Type*) : IsClosed (lcpCompSet n) := by
  have heq : lcpCompSet n =
      ⋂ j : n, ({w : EuclideanSpace ℝ (n ⊕ n) | 0 ≤ w (Sum.inl j)} ∩
        {w | 0 ≤ w (Sum.inr j)} ∩ {w | w (Sum.inl j) * w (Sum.inr j) = 0}) := by
    ext w; simp [mem_lcpCompSet_iff, and_assoc]
  rw [heq]
  refine isClosed_iInter fun j ↦ ?_
  have hL := PiLp.continuous_apply 2 (fun _ : n ⊕ n ↦ ℝ) (Sum.inl j)
  have hR := PiLp.continuous_apply 2 (fun _ : n ⊕ n ↦ ℝ) (Sum.inr j)
  exact ((isClosed_le continuous_const hL).inter (isClosed_le continuous_const hR)).inter
    (isClosed_eq (hL.mul hR) continuous_const)

/-- Equivalence between $w \in S_1 \cap S_2$ and $\mathrm{LCP}(M, -b)$. -/
theorem mem_inter_lcp_iff_isLCPSolution {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ (n ⊕ n)) :
    w ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n ↔
      (∀ j, w (Sum.inr j) = (M *ᵥ (fun i ↦ w (Sum.inl i)) - b.ofLp) j) ∧
        Complementarity.IsLCPSolution M (-b.ofLp) (fun i ↦ w (Sum.inl i)) := by
  simp only [Set.mem_inter_iff, mem_affineSet_iff, mem_lcpCompSet_iff, lcpMatrix_mulVec,
    Complementarity.isLCPSolution_iff, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  constructor
  · rintro ⟨haff, hcomp⟩
    have hy : ∀ j, w (Sum.inr j) = (M *ᵥ fun i ↦ w (Sum.inl i)) j - b.ofLp j := fun j ↦ by
      have hj := congrFun haff j; simp only [Pi.sub_apply] at hj; linarith
    exact ⟨hy, fun j ↦ (hcomp j).1,
      fun j ↦ by rw [← sub_eq_add_neg, ← hy j]; exact (hcomp j).2.1,
      fun j ↦ by rw [← sub_eq_add_neg, ← hy j]; exact (hcomp j).2.2⟩
  · rintro ⟨hy, hx, hMx, hmul⟩
    exact ⟨funext fun j ↦ by simp only [Pi.sub_apply]; linarith [hy j],
      fun j ↦ ⟨hx j, by rw [hy j, sub_eq_add_neg]; exact hMx j,
        by rw [hy j, sub_eq_add_neg]; exact hmul j⟩⟩

/-- Complementary index set $\iota(\Lambda) = \mathrm{inl}(\Lambda) \cup \mathrm{inr}(\Lambda^c)
\subset n \oplus n$. -/
def lcpIndexFinset {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n) : Finset (n ⊕ n) :=
  Λ.map Function.Embedding.inl ∪ Λᶜ.map Function.Embedding.inr

/-- Definitional unfolding of `lcpIndexFinset`. -/
theorem lcpIndexFinset_def {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n) :
    lcpIndexFinset Λ = Λ.map Function.Embedding.inl ∪ Λᶜ.map Function.Embedding.inr := by rfl

/-- Left-block membership characterization of `lcpIndexFinset`. -/
@[simp, grind =]
theorem mem_lcpIndexFinset_inl {n : Type*} [Fintype n] [DecidableEq n]
    {Λ : Finset n} {j : n} : Sum.inl j ∈ lcpIndexFinset Λ ↔ j ∈ Λ := by simp [lcpIndexFinset_def]

/-- Right-block membership characterization of `lcpIndexFinset`. -/
@[simp, grind =]
theorem mem_lcpIndexFinset_inr {n : Type*} [Fintype n] [DecidableEq n]
    {Λ : Finset n} {j : n} : Sum.inr j ∈ lcpIndexFinset Λ ↔ j ∉ Λ := by simp [lcpIndexFinset_def]

/-- Cardinality of `lcpIndexFinset Λ` equals `Fintype.card n`. -/
theorem card_lcpIndexFinset {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n) :
    (lcpIndexFinset Λ).card = Fintype.card n := by
  rw [lcpIndexFinset_def, Finset.card_union_of_disjoint]
  · simp [Finset.card_add_card_compl]
  · rw [Finset.disjoint_left]
    intro k hkL hkR
    rcases Finset.mem_map.mp hkL with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hkR with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm

/-- Nonnegative orthant face $R_{\iota(\Lambda)} = \mathrm{Ran}(I_{:,\iota(\Lambda)}) \cap
\mathbb{R}^{2n}_+$. -/
def lcpCone {n : Type*} (Λ : Finset n) : Set (EuclideanSpace ℝ (n ⊕ n)) :=
  {w | (∀ j ∈ Λ, 0 ≤ w (Sum.inl j) ∧ w (Sum.inr j) = 0) ∧
    (∀ j ∉ Λ, w (Sum.inl j) = 0 ∧ 0 ≤ w (Sum.inr j))}

/-- Definitional unfolding of `lcpCone`. -/
theorem lcpCone_def {n : Type*} (Λ : Finset n) :
    lcpCone Λ =
      {w | (∀ j ∈ Λ, 0 ≤ w (Sum.inl j) ∧ w (Sum.inr j) = 0) ∧
        (∀ j ∉ Λ, w (Sum.inl j) = 0 ∧ 0 ≤ w (Sum.inr j))} := by rfl

/-- Membership characterization of `lcpCone`. -/
@[simp, grind =]
theorem mem_lcpCone_iff {n : Type*} {Λ : Finset n} {w : EuclideanSpace ℝ (n ⊕ n)} :
    w ∈ lcpCone Λ ↔
      (∀ j ∈ Λ, 0 ≤ w (Sum.inl j) ∧ w (Sum.inr j) = 0) ∧
        (∀ j ∉ Λ, w (Sum.inl j) = 0 ∧ 0 ≤ w (Sum.inr j)) := by rfl

/-- Every face `lcpCone Λ` is nonempty (contains `0`). -/
theorem nonempty_lcpCone {n : Type*} (Λ : Finset n) : (lcpCone Λ).Nonempty :=
  ⟨0, ⟨fun _ _ ↦ ⟨le_rfl, rfl⟩, fun _ _ ↦ ⟨rfl, le_rfl⟩⟩⟩

/-- Every face `lcpCone Λ` is closed. -/
theorem isClosed_lcpCone {n : Type*} (Λ : Finset n) : IsClosed (lcpCone Λ) := by
  have heq : lcpCone Λ =
      (⋂ (j : n) (_ : j ∈ Λ), {w : EuclideanSpace ℝ (n ⊕ n) | 0 ≤ w (Sum.inl j)} ∩
        {w | w (Sum.inr j) = 0}) ∩
      (⋂ (j : n) (_ : j ∉ Λ), {w : EuclideanSpace ℝ (n ⊕ n) | w (Sum.inl j) = 0} ∩
        {w | 0 ≤ w (Sum.inr j)}) := by ext w; simp [mem_lcpCone_iff]
  rw [heq]
  refine (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
  · exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Sum.inl j))).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ (Sum.inr j)) continuous_const)
  · exact (isClosed_eq (PiLp.continuous_apply 2 _ (Sum.inl j)) continuous_const).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Sum.inr j)))

/-- Every face `lcpCone Λ` is convex. -/
theorem convex_lcpCone {n : Type*} (Λ : Finset n) : Convex ℝ (lcpCone Λ) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    ⟨fun j hj ↦ ⟨add_nonneg (mul_nonneg ha (hx.1 j hj).1) (mul_nonneg hb (hy.1 j hj).1),
        by simp [(hx.1 j hj).2, (hy.1 j hj).2]⟩,
      fun j hj ↦ ⟨by simp [(hx.2 j hj).1, (hy.2 j hj).1],
        add_nonneg (mul_nonneg ha (hx.2 j hj).2) (mul_nonneg hb (hy.2 j hj).2)⟩⟩

/-- Every face `lcpCone Λ` lies in `ProperCone.coordSubspace (lcpIndexFinset Λ : Set _)`. -/
theorem lcpCone_subset_coordSubspace {n : Type*} [Fintype n] [DecidableEq n] (Λ : Finset n) :
    lcpCone Λ ⊆
      (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
        Set (EuclideanSpace ℝ (n ⊕ n))) := fun _ hw ↦
  ProperCone.mem_coordSubspace_iff.mpr fun k hk ↦ by
    rcases k with j | j
    · exact (hw.2 j (by simpa using hk)).1
    · exact (hw.1 j (by
        by_contra h; exact hk (Finset.mem_coe.mpr (mem_lcpIndexFinset_inr.mpr h)))).2

/-- Every face `lcpCone Λ` is contained in `lcpCompSet n`. -/
theorem lcpCone_subset_lcpCompSet {n : Type*} (Λ : Finset n) : lcpCone Λ ⊆ lcpCompSet n := by
  classical
  intro w hw j
  by_cases hj : j ∈ Λ
  · exact ⟨(hw.1 j hj).1, by rw [(hw.1 j hj).2], by rw [(hw.1 j hj).2, mul_zero]⟩
  · exact ⟨by rw [(hw.2 j hj).1], (hw.2 j hj).2, by rw [(hw.2 j hj).1, zero_mul]⟩

/-- Union-convex decomposition $S_2 = \bigcup_{\Lambda \subseteq n} R_{\iota(\Lambda)}$. -/
theorem lcpCompSet_eq_iUnion_lcpCone {n : Type*} [Finite n] :
    lcpCompSet n = ⋃ Λ : Finset n, lcpCone Λ := by
  classical
  cases nonempty_fintype n
  ext w; simp only [Set.mem_iUnion]
  refine ⟨fun hw ↦ ⟨Finset.univ.filter fun j : n ↦ 0 < w (Sum.inl j), fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩, fun ⟨Λ, hw⟩ ↦ lcpCone_subset_lcpCompSet Λ hw⟩
  · have hpos : 0 < w (Sum.inl j) := (Finset.mem_filter.mp hj).2
    exact ⟨hpos.le, (mul_eq_zero.mp (hw j).2.2).resolve_left hpos.ne'⟩
  · exact ⟨le_antisymm (not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      (hw j).1, (hw j).2.1⟩

private lemma sq_sub_max_zero_eq (a : ℝ) : (a - max a 0) ^ 2 = a ^ 2 - (max a 0) ^ 2 := by
  rcases le_total a 0 with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> ring

private lemma sq_sub_max_zero_le {a x : ℝ} (hx : 0 ≤ x) : (a - max a 0) ^ 2 ≤ (a - x) ^ 2 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, sub_zero]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx, sq_nonneg x]
  · rw [max_eq_left h, sub_self, zero_pow two_ne_zero]; exact sq_nonneg (a - x)

private lemma sq_sub_eq_sq_sub_max_zero_iff {a x : ℝ} (hx : 0 ≤ x) :
    (a - x) ^ 2 = (a - max a 0) ^ 2 ↔ x = max a 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases le_total a 0 with h | h
  · rw [max_eq_right h] at heq ⊢; rw [sub_zero] at heq
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg x))
  · rw [max_eq_left h] at heq ⊢; rw [sub_self, zero_pow two_ne_zero] at heq
    linarith [sq_eq_zero_iff.mp heq]

/-- Explicit nearest-point projection onto `lcpCone Λ`. -/
theorem nearestPointProj_lcpCone {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Finset n) (w : EuclideanSpace ℝ (n ⊕ n)) (j : n) :
    Metric.nearestPointProj (lcpCone Λ) w (Sum.inl j) =
        (if j ∈ Λ then max (w (Sum.inl j)) 0 else 0) ∧
      Metric.nearestPointProj (lcpCone Λ) w (Sum.inr j) =
        (if j ∈ Λ then 0 else max (w (Sum.inr j)) 0) := by
  set p : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (Sum.elim
    (fun k ↦ if k ∈ Λ then max (w (Sum.inl k)) 0 else 0)
    (fun k ↦ if k ∈ Λ then 0 else max (w (Sum.inr k)) 0))
  have hunp : w ∈ Metric.unpSet (lcpCone Λ) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_lcpCone Λ)
      (isClosed_lcpCone Λ) (convex_lcpCone Λ)]; exact Set.mem_univ w
  have hp_eq : Metric.nearestPointProj (lcpCone Λ) w = p := by
    refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp (Metric.mem_metricProjSet_iff.mpr
      ⟨⟨fun k hk ↦ by simp [p, hk], fun k hk ↦ by simp [p, hk]⟩, fun q hq ↦ ?_⟩)).symm
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ k : n ⊕ n, (w k - p k) ^ 2) ≤ ∑ k : n ⊕ n, (w k - q k) ^ 2
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases k with i | i <;> by_cases hi : i ∈ Λ
    · simpa [p, hi] using sq_sub_max_zero_le (a := w (Sum.inl i)) (hq.1 i hi).1
    · simp [p, hi, (hq.2 i hi).1]
    · simp [p, hi, (hq.1 i hi).2]
    · simpa [p, hi] using sq_sub_max_zero_le (a := w (Sum.inr i)) (hq.2 i hi).2
  rw [hp_eq]; simp [p]

/-- Left-block coordinate formula for `Metric.nearestPointProj (lcpCone Λ) w`.
-/
@[simp]
theorem nearestPointProj_lcpCone_inl {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Finset n) (w : EuclideanSpace ℝ (n ⊕ n)) (j : n) :
    Metric.nearestPointProj (lcpCone Λ) w (Sum.inl j) =
      if j ∈ Λ then max (w (Sum.inl j)) 0 else 0 := (nearestPointProj_lcpCone Λ w j).1

/-- Right-block coordinate formula for `Metric.nearestPointProj (lcpCone Λ) w`. -/
@[simp]
theorem nearestPointProj_lcpCone_inr {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Finset n) (w : EuclideanSpace ℝ (n ⊕ n)) (j : n) :
    Metric.nearestPointProj (lcpCone Λ) w (Sum.inr j) =
      if j ∈ Λ then 0 else max (w (Sum.inr j)) 0 := (nearestPointProj_lcpCone Λ w j).2

private lemma pair_compl_min_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 0) :
    a ^ 2 + b ^ 2 - (max (max a b) 0) ^ 2 ≤ (a - x) ^ 2 + (b - y) ^ 2 := by
  have ha : (max a 0) ^ 2 ≤ (max (max a b) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (le_max_left a b)) 2
  have hb : (max b 0) ^ 2 ≤ (max (max a b) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (le_max_right a b)) 2
  rcases mul_eq_zero.mp hxy with rfl | rfl
  · linarith [sq_sub_max_zero_le (a := b) hy, sq_sub_max_zero_eq b]
  · linarith [sq_sub_max_zero_le (a := a) hx, sq_sub_max_zero_eq a]

private lemma pair_compl_zero_branch {a b y : ℝ} (hy : 0 ≤ y)
    (heq : a ^ 2 + (b - y) ^ 2 = a ^ 2 + b ^ 2 - (max (max a b) 0) ^ 2) :
    y = max b 0 ∧ (b < a → (0 : ℝ) = max a 0 ∧ y = 0) := by
  have hb : (max b 0) ^ 2 ≤ (max (max a b) 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (le_max_right a b)) 2
  have hb_eq : (b - y) ^ 2 = (b - max b 0) ^ 2 := by
    linarith [sq_sub_max_zero_le (a := b) hy, sq_sub_max_zero_eq b]
  have hy_eq : y = max b 0 := (sq_sub_eq_sq_sub_max_zero_iff hy).mp hb_eq
  have hmax_eq : max b 0 = max (max a b) 0 :=
    (sq_eq_sq₀ (le_max_right _ _) (le_max_right _ _)).mp (by linarith [sq_sub_max_zero_eq b])
  refine ⟨hy_eq, fun hba ↦ ?_⟩
  rw [max_eq_left hba.le] at hmax_eq
  have ha_le : a ≤ 0 := by
    by_contra hpos; push Not at hpos
    have : max b 0 < a := max_lt hba hpos
    rw [max_eq_left hpos.le] at hmax_eq; linarith
  rw [max_eq_right ha_le, hy_eq, max_eq_right (by linarith)]; exact ⟨rfl, rfl⟩

private lemma pair_compl_min_eq_iff {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 0) :
    (a - x) ^ 2 + (b - y) ^ 2 = a ^ 2 + b ^ 2 - (max (max a b) 0) ^ 2 ↔
      (a < b → x = 0 ∧ y = max b 0) ∧
      (b < a → x = max a 0 ∧ y = 0) ∧
      (a = b → (x = 0 ∧ y = max b 0) ∨ (x = max a 0 ∧ y = 0)) := by
  constructor
  · intro heq
    rcases mul_eq_zero.mp hxy with rfl | rfl
    · obtain ⟨hy_eq, hba⟩ := pair_compl_zero_branch hy (by simpa using heq)
      exact ⟨fun _ ↦ ⟨rfl, hy_eq⟩, hba, fun _ ↦ Or.inl ⟨rfl, hy_eq⟩⟩
    · obtain ⟨hx_eq, hab⟩ := pair_compl_zero_branch (a := b) (b := a) hx
        (by rw [max_comm b a]; linarith [sub_zero b])
      exact ⟨fun h ↦ let ⟨h1, h2⟩ := hab h; ⟨h2, h1⟩,
        fun _ ↦ ⟨hx_eq, rfl⟩, fun _ ↦ Or.inr ⟨hx_eq, rfl⟩⟩
  · rintro ⟨hlt, hgt, heq⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases hlt hab with ⟨rfl, rfl⟩; rw [sub_zero, sq_sub_max_zero_eq, max_eq_right hab.le]; ring
    · rcases heq rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [sub_zero, sq_sub_max_zero_eq, max_self] <;> ring
    · rcases hgt hba with ⟨rfl, rfl⟩; rw [sub_zero, sq_sub_max_zero_eq, max_eq_left hba.le]; ring

private def lcpProjWitness {n : Type*} (w : EuclideanSpace ℝ (n ⊕ n)) :
    EuclideanSpace ℝ (n ⊕ n) :=
  WithLp.toLp 2 (Sum.elim
    (fun j ↦ if w (Sum.inl j) < w (Sum.inr j) then 0 else max (w (Sum.inl j)) 0)
    (fun j ↦ if w (Sum.inl j) < w (Sum.inr j) then max (w (Sum.inr j)) 0 else 0))

private lemma norm_sub_sq_sum_pair {n : Type*} [Fintype n] (w p : EuclideanSpace ℝ (n ⊕ n)) :
    ‖w - p‖ ^ 2 =
      ∑ j : n, ((w (Sum.inl j) - p (Sum.inl j)) ^ 2 + (w (Sum.inr j) - p (Sum.inr j)) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ k : n ⊕ n, (w k - p k) ^ 2) = _
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]

private lemma norm_sub_sq_lcpProjWitness {n : Type*} [Fintype n] (w : EuclideanSpace ℝ (n ⊕ n)) :
    ‖w - lcpProjWitness w‖ ^ 2 =
      ∑ j : n, (w (Sum.inl j) ^ 2 + w (Sum.inr j) ^ 2 -
        (max (max (w (Sum.inl j)) (w (Sum.inr j))) 0) ^ 2) := by
  rw [norm_sub_sq_sum_pair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : w (Sum.inl j) < w (Sum.inr j)
  · simp only [lcpProjWitness, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte,
      sub_zero]; rw [sq_sub_max_zero_eq, max_eq_right h.le]; ring
  · simp only [lcpProjWitness, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte,
      sub_zero]; rw [sq_sub_max_zero_eq, max_eq_left (not_lt.mp h)]; ring

private lemma lcpProjWitness_mem_metricProjSet {n : Type*} [Fintype n]
    (w : EuclideanSpace ℝ (n ⊕ n)) : lcpProjWitness w ∈ Metric.metricProjSet (lcpCompSet n) w := by
  refine Metric.mem_metricProjSet_iff.mpr ⟨fun j ↦ by
    by_cases h : w (Sum.inl j) < w (Sum.inr j) <;> simp [lcpProjWitness, h], fun q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_lcpProjWitness, norm_sub_sq_sum_pair]
  exact Finset.sum_le_sum fun j _ ↦ pair_compl_min_le (hq j).1 (hq j).2.1 (hq j).2.2

/-- Exact coordinatewise characterization of the metric projection onto $S_2$ (`[ACT21, Prop. 2.2]`,
). -/
theorem mem_metricProjSet_lcpCompSet_iff {n : Type*} [Fintype n]
    {w z : EuclideanSpace ℝ (n ⊕ n)} :
    z ∈ Metric.metricProjSet (lcpCompSet n) w ↔
      ∀ j : n,
        (w (Sum.inl j) < w (Sum.inr j) →
          z (Sum.inl j) = 0 ∧ z (Sum.inr j) = max (w (Sum.inr j)) 0) ∧
        (w (Sum.inr j) < w (Sum.inl j) →
          z (Sum.inl j) = max (w (Sum.inl j)) 0 ∧ z (Sum.inr j) = 0) ∧
        (w (Sum.inl j) = w (Sum.inr j) →
          (z (Sum.inl j) = 0 ∧ z (Sum.inr j) = max (w (Sum.inr j)) 0) ∨
          (z (Sum.inl j) = max (w (Sum.inl j)) 0 ∧ z (Sum.inr j) = 0)) := by
  constructor
  · intro hz
    obtain ⟨hz_mem, hz_min⟩ := Metric.mem_metricProjSet_iff.mp hz
    have hwp := Metric.mem_metricProjSet_iff.mp (lcpProjWitness_mem_metricProjSet w)
    have hle1 : ‖w - z‖ ^ 2 ≤ ‖w - lcpProjWitness w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hz_min _ hwp.1) 2
    have hle2 : ‖w - lcpProjWitness w‖ ^ 2 ≤ ‖w - z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hwp.2 z hz_mem) 2
    have hsum_eq :
        (∑ j : n, (w (Sum.inl j) ^ 2 + w (Sum.inr j) ^ 2 -
            (max (max (w (Sum.inl j)) (w (Sum.inr j))) 0) ^ 2)) =
          ∑ j : n, ((w (Sum.inl j) - z (Sum.inl j)) ^ 2 +
            (w (Sum.inr j) - z (Sum.inr j)) ^ 2) := by
      rw [← norm_sub_sq_lcpProjWitness, ← norm_sub_sq_sum_pair]; exact le_antisymm hle2 hle1
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
      pair_compl_min_le (hz_mem j).1 (hz_mem j).2.1 (hz_mem j).2.2).mp hsum_eq
    exact fun j ↦ (pair_compl_min_eq_iff (hz_mem j).1 (hz_mem j).2.1 (hz_mem j).2.2).mp
      (hterm_eq j (Finset.mem_univ j)).symm
  · intro hcoord
    have hz_mem : z ∈ lcpCompSet n := fun j ↦ by
      rcases lt_trichotomy (w (Sum.inl j)) (w (Sum.inr j)) with hab | hab | hba
      · rcases (hcoord j).1 hab with ⟨h1, h2⟩; simp [h1, h2]
      · rcases (hcoord j).2.2 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rcases (hcoord j).2.1 hba with ⟨h1, h2⟩; simp [h1, h2]
    refine Metric.mem_metricProjSet_iff.mpr ⟨hz_mem, fun q hq ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_sum_pair w z, norm_sub_sq_sum_pair w q]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [(pair_compl_min_eq_iff (hz_mem j).1 (hz_mem j).2.1 (hz_mem j).2.2).mpr (hcoord j)]
    exact pair_compl_min_le (hq j).1 (hq j).2.1 (hq j).2.2

/-- The metric projection set `Metric.metricProjSet (lcpCompSet n) w` is nonempty for every $w$. -/
theorem nonempty_metricProjSet_lcpCompSet {n : Type*} [Fintype n]
    (w : EuclideanSpace ℝ (n ⊕ n)) : (Metric.metricProjSet (lcpCompSet n) w).Nonempty :=
  ⟨lcpProjWitness w, lcpProjWitness_mem_metricProjSet w⟩

end LcpSetup

/-! ### 2. Nondegenerate Matrices, Lemma 6.6, Theorem 6.7, and Shared Linear-Algebra Helpers -/

section NondegenerateAndHelpers

/-- A square matrix $M \in \mathbb{R}^{n \times n}$ is **nondegenerate** if all of its principal
minors are nonzero (Section 6.2.1 Definition). -/
def IsNondegenerateMatrix {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∀ s : Finset n, M.principalMinor s ≠ 0

/-- Definitional unfolding of `IsNondegenerateMatrix`. -/
theorem isNondegenerateMatrix_def {n : Type*} [DecidableEq n] (M : Matrix n n ℝ) :
    IsNondegenerateMatrix M = (∀ s : Finset n, M.principalMinor s ≠ 0) := by rfl

/-- Characterization of `IsNondegenerateMatrix`. -/
@[simp, grind =]
theorem isNondegenerateMatrix_iff {n : Type*} [DecidableEq n] {M : Matrix n n ℝ} :
    IsNondegenerateMatrix M ↔ ∀ s : Finset n, M.principalMinor s ≠ 0 := by rfl

/-- Every $P$-matrix is nondegenerate. -/
theorem isNondegenerateMatrix_of_isPMatrix {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) : IsNondegenerateMatrix M := fun s ↦ by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Matrix.principalMinor_empty]
  · exact (hM.principalMinor_pos hs).ne'

/-- Transposition preserves and reflects nondegeneracy. -/
@[grind =]
theorem isNondegenerateMatrix_transpose_iff {n : Type*} [DecidableEq n] {M : Matrix n n ℝ} :
    IsNondegenerateMatrix Mᵀ ↔ IsNondegenerateMatrix M := by
  simp [isNondegenerateMatrix_iff, Matrix.principalMinor_transpose]

/-- **`[ACT21, Lemma 2.10]`**: if $M \in \mathbb{R}^{n \times n}$ is nondegenerate, then for every
$\Lambda \subseteq n$, the square submatrix $A_{:,\iota(\Lambda)}$ of $A = [M, -I_n]$ has full
column rank $|\iota(\Lambda)|$. -/
theorem lcpMatrix_submatrix_rank_of_isNondegenerate {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) (Λ : Finset n) :
    ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n)).rank =
      (lcpIndexFinset Λ).card := by
  suffices hinj : Function.Injective
      ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n)).mulVec by
    simpa [Fintype.card_coe] using (rank_eq_card_iff_mulVec_injective _).mpr hinj
  change Function.Injective
    ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n)).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  let w : n ⊕ n → ℝ := fun k ↦ if h : k ∈ lcpIndexFinset Λ then u ⟨k, h⟩ else 0
  have hAw : lcpMatrix M *ᵥ w = 0 := by
    ext i
    have hui : ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n) *ᵥ u) i = 0 :=
      congrFun (LinearMap.mem_ker.mp hu) i
    rw [Pi.zero_apply, ← hui]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, w]
    calc ∑ k : n ⊕ n, lcpMatrix M i k * (if h : k ∈ lcpIndexFinset Λ then u ⟨k, h⟩ else 0)
        = ∑ k ∈ lcpIndexFinset Λ,
            lcpMatrix M i k * (if h : k ∈ lcpIndexFinset Λ then u ⟨k, h⟩ else 0) :=
          (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hk]).symm
      _ = ∑ k : lcpIndexFinset Λ, lcpMatrix M i k.1 * u k := by
          rw [← Finset.sum_coe_sort (lcpIndexFinset Λ)
            (fun k ↦ lcpMatrix M i k * (if h : k ∈ lcpIndexFinset Λ then u ⟨k, h⟩ else 0))]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  have hMx : M *ᵥ (fun j ↦ w (Sum.inl j)) = fun j ↦ w (Sum.inr j) := by
    rw [lcpMatrix_mulVec] at hAw; exact sub_eq_zero.mp hAw
  have hwinl : ∀ j ∉ Λ, w (Sum.inl j) = 0 := fun j hj ↦ by simp [w, hj]
  have hwinr : ∀ j ∈ Λ, w (Sum.inr j) = 0 := fun j hj ↦ by simp [w, hj]
  let xΛ : Λ → ℝ := fun k ↦ w (Sum.inl k.1)
  have hsub : (M.submatrix (Subtype.val : Λ → n) Subtype.val) *ᵥ xΛ = 0 := by
    ext ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, xΛ]
    calc ∑ k : Λ, M i k.1 * w (Sum.inl k.1)
        = ∑ j ∈ Λ, M i j * w (Sum.inl j) := Finset.sum_coe_sort Λ (fun j ↦ M i j * w (Sum.inl j))
      _ = ∑ j : n, M i j * w (Sum.inl j) :=
          Finset.sum_subset (Finset.subset_univ Λ) fun j _ hj ↦ by simp [hwinl j hj]
      _ = w (Sum.inr i) := congrFun hMx i
      _ = 0 := hwinr i hi
  have hxΛ : xΛ = 0 := Matrix.mulVec_injective_of_det_ne_zero
    (by simpa [Matrix.principalMinor_def] using hM Λ) (hsub.trans (Matrix.mulVec_zero _).symm)
  have hx : (fun j ↦ w (Sum.inl j)) = 0 :=
    funext fun j ↦ if hj : j ∈ Λ then congrFun hxΛ ⟨j, hj⟩ else hwinl j hj
  have hy : (fun j ↦ w (Sum.inr j)) = 0 := by rw [← hMx, hx, Matrix.mulVec_zero]
  ext ⟨k, hk⟩
  have hwk : w k = 0 := match k with | Sum.inl j => congrFun hx j | Sum.inr j => congrFun hy j
  simpa [w, hk] using hwk

private lemma exists_lower_bound_of_mulVec_injective {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] {B : Matrix r c ℝ} (hinj : Function.Injective B.mulVec) :
    ∃ ν > (0 : ℝ), ∀ u : EuclideanSpace ℝ c, ν * ‖u‖ ^ 2 ≤ ‖B.toEuclideanLin u‖ ^ 2 := by
  by_cases hc : IsEmpty c
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hu : u = 0 := by ext i; exact hc.elim i
    simp [hu]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hc
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ c) 1).exists_isMinOn
      ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩
      ((B.toEuclideanLin.toContinuousLinearMap.continuous.norm).pow 2).continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀S
      rw [h0, norm_zero] at h1; norm_num at h1
    have hBu₀_ne : B.toEuclideanLin u₀ ≠ 0 := fun h0 ↦ hu₀_ne <| WithLp.ofLp_injective 2 <|
      hinj <| by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h0
    refine ⟨‖B.toEuclideanLin u₀‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hBu₀_ne), fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hvS : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ c) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hpos.ne']
      have hmin : ‖B.toEuclideanLin u₀‖ ^ 2 ≤ ‖u‖⁻¹ ^ 2 * ‖B.toEuclideanLin u‖ ^ 2 := by
        simpa [map_smul, norm_smul, mul_pow] using hu₀_min hvS
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)
      have hcancel :
          ‖u‖⁻¹ ^ 2 * ‖B.toEuclideanLin u‖ ^ 2 * ‖u‖ ^ 2 = ‖B.toEuclideanLin u‖ ^ 2 := by
        field_simp [hpos.ne']
      linarith

/-- Uniform quadratic lower bound $\nu \|w\|^2 \le \|A w\|^2$ over all coordinate subspaces
`ProperCone.coordSubspace (lcpIndexFinset Λ : Set _)` for nondegenerate $M$. -/
theorem lcpMatrix_lower_bound_coordSubspace_of_isNondegenerate {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) :
    ∃ ν > (0 : ℝ), ∀ Λ : Finset n,
      ∀ w ∈ (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
        Set (EuclideanSpace ℝ (n ⊕ n))),
      ν * ‖w‖ ^ 2 ≤ ‖(lcpMatrix M).toEuclideanLin w‖ ^ 2 := by
  have hper : ∀ Λ : Finset n, ∃ νΛ > (0 : ℝ),
      ∀ w ∈ (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
        Set (EuclideanSpace ℝ (n ⊕ n))),
      νΛ * ‖w‖ ^ 2 ≤ ‖(lcpMatrix M).toEuclideanLin w‖ ^ 2 := fun Λ ↦ by
    have hinj : Function.Injective
        ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n)).mulVec :=
      (rank_eq_card_iff_mulVec_injective _).mp (by
        simpa [Fintype.card_coe] using lcpMatrix_submatrix_rank_of_isNondegenerate hM Λ)
    obtain ⟨νΛ, hνΛ_pos, hνΛ_bd⟩ := exists_lower_bound_of_mulVec_injective hinj
    refine ⟨νΛ, hνΛ_pos, fun w hw ↦ ?_⟩
    let u : EuclideanSpace ℝ (lcpIndexFinset Λ) := WithLp.toLp 2 fun k ↦ w k.1
    have hu_norm : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change (∑ k : lcpIndexFinset Λ, w k.1 ^ 2) = ∑ k : n ⊕ n, w k ^ 2
      rw [Finset.sum_coe_sort (lcpIndexFinset Λ) (fun k ↦ w k ^ 2)]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp [ProperCone.mem_coordSubspace_iff.mp hw k (Finset.mem_coe.not.mpr hk)]
    have hAu :
        ((lcpMatrix M).submatrix id (Subtype.val : lcpIndexFinset Λ → n ⊕ n)).toEuclideanLin u =
          (lcpMatrix M).toEuclideanLin w := by
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]; ext i
      change (∑ k : lcpIndexFinset Λ, lcpMatrix M i k.1 * w k.1) =
        ∑ k : n ⊕ n, lcpMatrix M i k * w k
      rw [Finset.sum_coe_sort (lcpIndexFinset Λ) (fun k ↦ lcpMatrix M i k * w k)]
      exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        simp [ProperCone.mem_coordSubspace_iff.mp hw k (Finset.mem_coe.not.mpr hk)]
    simpa only [hu_norm, hAu] using hνΛ_bd u
  choose νFun hνFun_pos hνFun_bd using hper
  obtain ⟨Λ₀, _, hΛ₀_min⟩ := Finset.exists_min_image Finset.univ νFun Finset.univ_nonempty
  exact ⟨νFun Λ₀, hνFun_pos Λ₀, fun Λ w hw ↦
    (mul_le_mul_of_nonneg_right (hΛ₀_min Λ (Finset.mem_univ Λ)) (sq_nonneg ‖w‖)).trans
      (hνFun_bd Λ w hw)⟩

/-- **Lemma 6.6**: if $M \in \mathbb{R}^{n \times n}$ is nondegenerate
and $A = [M, -I_n]$, then there exists $\nu > 0$ such that $\nu \|w\|^2 \le \|A w\|^2$ for all
$w \in S_2 \cup (-S_2)$. -/
theorem lcpMatrix_lower_bound_of_isNondegenerate {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) :
    ∃ ν > (0 : ℝ), ∀ w ∈ lcpCompSet n ∪ (fun x ↦ -x) '' lcpCompSet n,
      ν * ‖w‖ ^ 2 ≤ ‖(lcpMatrix M).toEuclideanLin w‖ ^ 2 := by
  obtain ⟨ν, hν_pos, hbd⟩ := lcpMatrix_lower_bound_coordSubspace_of_isNondegenerate hM
  refine ⟨ν, hν_pos, fun w hw ↦ ?_⟩
  rcases hw with hw | ⟨u, hu, rfl⟩
  · rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hw
    obtain ⟨Λ, hwΛ⟩ := hw; exact hbd Λ w (lcpCone_subset_coordSubspace Λ hwΛ)
  · rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hu
    obtain ⟨Λ, huΛ⟩ := hu
    exact hbd Λ (-u) (ProperCone.mem_coordSubspace_iff.mpr fun k hk ↦ by
      simp [ProperCone.mem_coordSubspace_iff.mp (lcpCone_subset_coordSubspace Λ huΛ) k hk])

/-- **Theorem 6.7**: for any nondegenerate
$M \in \mathbb{R}^{n \times n}$, $b \in \mathbb{R}^n$, $A = [M, -I_n]$, and
$Q \in \{(A A^\top)^{-1}, I\}$, every PDMC ($\lambda \in (0, 1 / L_Q]$), FB
($\lambda \in (0, 1 / L_Q)$), and PS ($\lambda \in (0, 1 / L_Q)$) sequence on the LCP feasibility
problem is bounded, has all cluster points in the fixed-point set (and at least one cluster
point), converges globally whenever the operator is single-valued at a cluster point, and
converges locally $Q$-linearly for PS. -/
theorem lcp_global_nondegenerate {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) :
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            wStar ∈ SetValuedMap.fixedPoints
              (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints
              (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            wStar ∈ SetValuedMap.fixedPoints
              (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints
              (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar))) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Bornology.IsBounded (Set.range w) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            wStar ∈ SetValuedMap.fixedPoints
              (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∃ wStar, MapClusterPt wStar atTop w ∧
            wStar ∈ SetValuedMap.fixedPoints
              (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam)) ∧
          (∀ wStar, MapClusterPt wStar atTop w →
            (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam wStar).Subsingleton →
            Tendsto w atTop (𝓝 wStar) ∧
              ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
                ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖)) := by
  have hA := hasFullRowRank_lcpMatrix M
  have hR : ∀ Λ : Finset n,
      (lcpCone Λ).Nonempty ∧ IsClosed (lcpCone Λ) ∧ Convex ℝ (lcpCone Λ) :=
    fun Λ ↦ ⟨nonempty_lcpCone Λ, isClosed_lcpCone Λ, convex_lcpCone Λ⟩
  have hAΛ := lcpMatrix_submatrix_rank_of_isNondegenerate hM
  rw [lcpCompSet_eq_iUnion_lcpCone]
  have hpf := affineUcs_global_pdmc_fb hA hQ b hR lcpCone_subset_coordSubspace hAΛ
  exact ⟨hpf.1, hpf.2, fun lam hpos hlt w hw ↦
    affineUcs_global_ps_qLinear hA hQ b hR lcpCone_subset_coordSubspace hAΛ hpos hlt hw⟩

/-- Characterization of $\mathrm{Ran}(A^\top)$ for $A = [M, -I_n]$:
$z \in \mathrm{Ran}(A^\top)$ iff $z_j + (M^\top z_{n+\cdot})_j = 0$ for all $j$. -/
theorem mem_range_lcpMatrix_transpose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (z : EuclideanSpace ℝ (n ⊕ n)) :
    (∃ y : n → ℝ, z.ofLp = (lcpMatrix M)ᵀ *ᵥ y) ↔
      ∀ j : n, z (Sum.inl j) + (Mᵀ *ᵥ fun i ↦ z (Sum.inr i)) j = 0 := by
  constructor
  · rintro ⟨y, hy⟩ j
    have hinl : z (Sum.inl j) = (Mᵀ *ᵥ y) j := by simpa using congrFun hy (Sum.inl j)
    have hinr : (fun i ↦ z (Sum.inr i)) = -y :=
      funext fun i ↦ by simpa using congrFun hy (Sum.inr i)
    rw [hinl, hinr, Matrix.mulVec_neg, Pi.neg_apply, add_neg_cancel]
  · intro h
    refine ⟨fun i ↦ -z (Sum.inr i), funext fun k ↦ ?_⟩
    rcases k with j | j
    · simp only [lcpMatrix_transpose_mulVec_inl]
      have hneg : (Mᵀ *ᵥ fun i ↦ -z (Sum.inr i)) j = -(Mᵀ *ᵥ fun i ↦ z (Sum.inr i)) j := by
        change (Mᵀ *ᵥ (-(fun i ↦ z (Sum.inr i)))) j = _; rw [Matrix.mulVec_neg, Pi.neg_apply]
      rw [hneg]; linarith [h j]
    · simp

/-- For any $Q$, the gradient $\nabla f_Q(w) = A^\top Q (A w - b)$ lies in
$\mathrm{Ran}(A^\top)$ for $A = [M, -I_n]$. -/
theorem quadAffineGrad_mem_range_lcpMatrix_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (M Q : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ (n ⊕ n)) :
    ∃ y : n → ℝ, (quadAffineGrad (lcpMatrix M) Q b w).ofLp = (lcpMatrix M)ᵀ *ᵥ y :=
  ⟨Q *ᵥ (lcpMatrix M *ᵥ w.ofLp - b.ofLp), by simp [quadAffineGrad_def]⟩

/-- For any full-row-rank $A$ and $Q \in \{(A A^\top)^{-1}, I\}$, $\nabla f_Q(w) = 0$ if and only
if $w \in S_1 = \{w : A w = b\}$. -/
theorem quadAffineGrad_eq_zero_iff_mem_affineSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : Matrix m n ℝ} (hA : A.HasFullRowRank) {Q : Matrix m m ℝ}
    (hQ : Q = (A * Aᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ n) :
    quadAffineGrad A Q b w = 0 ↔ w ∈ affineSet A b := by
  refine ⟨fun hgrad ↦ ?_, fun hw ↦ by
    rw [quadAffineGrad_def, mem_affineSet_iff.mp hw, sub_self, Matrix.mulVec_zero,
      Matrix.mulVec_zero]; rfl⟩
  have hAt : Aᵀ *ᵥ (Q *ᵥ (A *ᵥ w.ofLp - b.ofLp)) = 0 := by
    simpa [quadAffineGrad_def] using congrArg WithLp.ofLp hgrad
  have hQr : Q *ᵥ (A *ᵥ w.ofLp - b.ofLp) = 0 :=
    hA.transpose_mulVec_injective (hAt.trans (Matrix.mulVec_zero _).symm)
  have hr : A *ᵥ w.ofLp - b.ofLp = 0 := by
    rcases hQ with rfl | rfl
    · have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit
      simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit] using
        congrArg ((A * Aᵀ) *ᵥ ·) hQr
    · simpa using hQr
  exact mem_affineSet_iff.mpr (sub_eq_zero.mp hr)

/-- **`[ACT21, Prop. 2.11]`**: if $M \in \mathbb{R}^{n \times n}$ is nondegenerate,
$z \in \mathrm{Ran}([M, -I_n]^\top)$, and $z_j z_{n+j} = 0$ for all $j$, then $z = 0$. -/
theorem eq_zero_of_isNondegenerate_of_range_transpose_of_compl {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {z : EuclideanSpace ℝ (n ⊕ n)}
    (hrange : ∀ j : n, z (Sum.inl j) + (Mᵀ *ᵥ fun i ↦ z (Sum.inr i)) j = 0)
    (hcomp : ∀ j : n, z (Sum.inl j) * z (Sum.inr j) = 0) : z = 0 := by
  classical
  let Λ : Finset n := Finset.univ.filter fun j : n ↦ z (Sum.inr j) ≠ 0
  have hzinl : ∀ j ∈ Λ, z (Sum.inl j) = 0 := fun j hj ↦
    (mul_eq_zero.mp (hcomp j)).resolve_right (Finset.mem_filter.mp hj).2
  have hzinr_off : ∀ j ∉ Λ, z (Sum.inr j) = 0 := fun j hj ↦ by
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  let v : Λ → ℝ := fun k ↦ z (Sum.inr k.1)
  have hsub : (Mᵀ.submatrix (Subtype.val : Λ → n) Subtype.val) *ᵥ v = 0 := by
    ext ⟨j, hj⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, v]
    calc ∑ k : Λ, Mᵀ j k.1 * z (Sum.inr k.1)
        = ∑ i ∈ Λ, Mᵀ j i * z (Sum.inr i) :=
          Finset.sum_coe_sort Λ (fun i ↦ Mᵀ j i * z (Sum.inr i))
      _ = ∑ i : n, Mᵀ j i * z (Sum.inr i) :=
          Finset.sum_subset (Finset.subset_univ Λ) fun i _ hi ↦ by simp [hzinr_off i hi]
      _ = (Mᵀ *ᵥ fun i ↦ z (Sum.inr i)) j := rfl
      _ = 0 := by linarith [hrange j, hzinl j hj]
  have hv : v = 0 := Matrix.mulVec_injective_of_det_ne_zero
    (by simpa [Matrix.principalMinor_def] using (isNondegenerateMatrix_transpose_iff.mpr hM) Λ)
    (hsub.trans (Matrix.mulVec_zero _).symm)
  have hzr : (fun i ↦ z (Sum.inr i)) = 0 :=
    funext fun i ↦ if hi : i ∈ Λ then congrFun hv ⟨i, hi⟩ else hzinr_off i hi
  ext k; rcases k with j | j
  · have h := hrange j; rw [hzr, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h; simpa using h
  · simpa using congrFun hzr j

/-- **Joint non-vacuity witness for Lemma 6.6 and Theorem 6.7**: the matrix
$M = \begin{bmatrix} 1 & 2 \\ 2 & 1 \end{bmatrix} \in \mathbb{R}^{2 \times 2}$ is nondegenerate
(and not a $P$-matrix), with full-row-rank $A = [M, -I_2]$, distinct weights
$(A A^\top)^{-1} \ne I_2$, and strictly positive Lipschitz constants $L_Q > 0$. -/
theorem lcp_nondegenerate_nonvacuity_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
    IsNondegenerateMatrix M ∧ ¬ M.IsPMatrix ∧
      (lcpMatrix M).HasFullRowRank ∧
      (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ≠ 1 ∧
      0 < quadAffineLip (lcpMatrix M) (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∧
      0 < quadAffineLip (lcpMatrix M) 1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
  have hdetM : M.det = -3 := by rw [Matrix.det_fin_two]; norm_num [M]
  have hM : IsNondegenerateMatrix M := fun s ↦ by
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs : s = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs, Matrix.principalMinor_univ, hdetM]; norm_num
    · have hs : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs, Matrix.principalMinor_singleton, M]
    · have hs : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs, Matrix.principalMinor_singleton, M]
    · have hs : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs, Matrix.principalMinor_empty]
  have hA := hasFullRowRank_lcpMatrix M
  have hne : (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ≠ 1 := fun h ↦ by
    have hmul : lcpMatrix M * (lcpMatrix M)ᵀ = 1 := by
      have := Matrix.mul_nonsing_inv (lcpMatrix M * (lcpMatrix M)ᵀ)
        ((Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit)
      rwa [h, Matrix.mul_one] at this
    have h00 := congrFun (congrFun hmul 0) 0
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, M] at h00; norm_num at h00
  exact ⟨hM, fun hP ↦ by linarith [hP.det_pos], hA, hne,
    quadAffineLip_pos hA (Or.inl rfl), quadAffineLip_pos hA (Or.inr rfl)⟩

end NondegenerateAndHelpers

end Papers.arxiv_2202_10052

end
