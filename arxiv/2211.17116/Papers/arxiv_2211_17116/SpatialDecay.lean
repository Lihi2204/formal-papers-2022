module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.TVRegularity

/-!
# Spatial Decay Matrices, Graph Neighborhoods, and Extension Operators

This module formalizes $(\nu, \mu)$-decay matrices with respect to an undirected graph `G`, their
closure under nonnegative linear combinations and matrix multiplication, tail decay outside
$\kappa$-hop neighborhoods, maximum $\kappa$-hop neighborhood cardinality $f(\kappa)$, and the
coordinate extension operator $\overline{x_{\mathcal{J}}}$.

## Main declarations

* `Papers.arxiv_2211_17116.IsDecayMatrix`, `Papers.arxiv_2211_17116.IsDecayMatrix.add_smul`,
  `Papers.arxiv_2211_17116.IsDecayMatrix.mul`, `Papers.arxiv_2211_17116.IsDecayMatrix.pow`,
  `Papers.arxiv_2211_17116.IsDecayMatrix.entry_le_div`,
  `Papers.arxiv_2211_17116.IsDecayMatrix.sum_notMem_hopNhd_le`: $(\nu, \mu)$-decay matrices,
  algebraic closure, entrywise decay, and tail sums outside $\kappa$-hop balls.
* `Papers.arxiv_2211_17116.hopNhd`, `Papers.arxiv_2211_17116.maxNhdSize`: $\kappa$-hop
  neighborhoods $\mathcal{N}_i^\kappa$ and maximum neighborhood size $f(\kappa)$.
* `Papers.arxiv_2211_17116.extendSub`: default-padded extension operator
  $\overline{x_{\mathcal{J}}}$.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.1: `hopNhd`, `maxNhdSize`.
* Section 2.3: `IsDecayMatrix`, `IsDecayMatrix.sum_notMem_hopNhd_le`
  (`\eqref{eq:mu_decay_imply_distance_decay}`).
* Section 3.2: `extendSub`.
* Appendix C: `IsDecayMatrix.add_smul`,
  `IsDecayMatrix.mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset

namespace Papers.arxiv_2211_17116

section DecayMatricesAndNeighborhoods

/-- A matrix $A \in \mathbb{R}^{V \times V}$ is $(\nu, \mu)$-decay with respect to graph `G` if
$A_{ij} \ge 0$, $A_{ij} = 0$ across disconnected components, and both row and column
$(\mathrm{dist}(i,j)+1)^\mu$-weighted sums are at most $\nu$. -/
def IsDecayMatrix {V : Type*} (G : SimpleGraph V) [Fintype V]
    (ν μ : ℝ) (A : Matrix V V ℝ) : Prop :=
  0 ≤ ν ∧ 0 < μ ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ¬ G.Reachable i j → A i j = 0) ∧
    (∀ i, ∑ j : V, A i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν) ∧
    (∀ j, ∑ i : V, A i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν)

lemma isDecayMatrix_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    (ν μ : ℝ) (A : Matrix V V ℝ) :
    IsDecayMatrix G ν μ A =
      (0 ≤ ν ∧ 0 < μ ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ¬ G.Reachable i j → A i j = 0) ∧
        (∀ i, ∑ j : V, A i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν) ∧
        (∀ j, ∑ i : V, A i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν)) :=
  rfl

lemma IsDecayMatrix.zero {V : Type*} (G : SimpleGraph V) [Fintype V]
    {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 < μ) :
    IsDecayMatrix G ν μ (0 : Matrix V V ℝ) :=
  ⟨hν, hμ, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simpa using hν,
    fun _ ↦ by simpa using hν⟩

lemma IsDecayMatrix.one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    {μ : ℝ} (hμ : 0 < μ) :
    IsDecayMatrix G 1 μ (1 : Matrix V V ℝ) := by
  refine ⟨zero_le_one, hμ, fun i j ↦ ?_, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · have hne : i ≠ j := fun h ↦ hnr (h ▸ SimpleGraph.Reachable.refl i)
    simp [hne]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]

lemma IsDecayMatrix.mono_nu {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν₁ ν₂ μ : ℝ} {A : Matrix V V ℝ} (hν : ν₁ ≤ ν₂) (hA : IsDecayMatrix G ν₁ μ A) :
    IsDecayMatrix G ν₂ μ A :=
  ⟨hA.1.trans hν, hA.2.1, hA.2.2.1, hA.2.2.2.1, fun i ↦ (hA.2.2.2.2.1 i).trans hν,
    fun j ↦ (hA.2.2.2.2.2 j).trans hν⟩

lemma IsDecayMatrix.le_of_entrywise {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν μ : ℝ} {A B : Matrix V V ℝ} (hB : IsDecayMatrix G ν μ B)
    (hAnn : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    IsDecayMatrix G ν μ A := by
  refine ⟨hB.1, hB.2.1, hAnn, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact le_antisymm ((hAB i j).trans_eq (hB.2.2.2.1 i j hnr)) (hAnn i j)
  · refine le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) ?_)
      (hB.2.2.2.2.1 i)
    exact Real.rpow_nonneg (by positivity) _
  · refine le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hAB i j) ?_)
      (hB.2.2.2.2.2 j)
    exact Real.rpow_nonneg (by positivity) _

/-- Closure of $(\nu, \mu)$-decay matrices under nonnegative linear combinations
(`lem:decay_matrix` part (a)). -/
lemma IsDecayMatrix.add_smul {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν₁ ν₂ μ c₁ c₂ : ℝ} {A₁ A₂ : Matrix V V ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA₁ : IsDecayMatrix G ν₁ μ A₁) (hA₂ : IsDecayMatrix G ν₂ μ A₂) :
    IsDecayMatrix G (c₁ * ν₁ + c₂ * ν₂) μ (c₁ • A₁ + c₂ • A₂) := by
  refine ⟨add_nonneg (mul_nonneg hc₁ hA₁.1) (mul_nonneg hc₂ hA₂.1), hA₁.2.1,
    fun i j ↦ add_nonneg (mul_nonneg hc₁ (hA₁.2.2.1 i j)) (mul_nonneg hc₂ (hA₂.2.2.1 i j)),
    fun i j hnr ↦ by simp [hA₁.2.2.2.1 i j hnr, hA₂.2.2.2.1 i j hnr], fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA₁.2.2.2.2.1 i) hc₁)
      (mul_le_mul_of_nonneg_left (hA₂.2.2.2.2.1 i) hc₂)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hA₁.2.2.2.2.2 j) hc₁)
      (mul_le_mul_of_nonneg_left (hA₂.2.2.2.2.2 j) hc₂)

/-- Closure of $(\nu, \mu)$-decay matrices under matrix multiplication (`lem:decay_matrix`
part (b)). -/
lemma IsDecayMatrix.mul {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν₁ ν₂ μ : ℝ} {A₁ A₂ : Matrix V V ℝ}
    (hA₁ : IsDecayMatrix G ν₁ μ A₁) (hA₂ : IsDecayMatrix G ν₂ μ A₂) :
    IsDecayMatrix G (ν₁ * ν₂) μ (A₁ * A₂) := by
  refine ⟨mul_nonneg hA₁.1 hA₂.1, hA₁.2.1, fun i j ↦ ?_, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA₁.2.2.1 i k) (hA₂.2.2.1 k j)
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hrik : G.Reachable i k
    · have hnrkj : ¬ G.Reachable k j := fun hkj ↦ hnr (hrik.trans hkj)
      rw [hA₂.2.2.2.1 k j hnrkj, mul_zero]
    · rw [hA₁.2.2.2.1 i k hrik, zero_mul]
  · have htri : ∀ j k : V,
        A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ ≤
          (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
      intro j k
      by_cases hrik : G.Reachable i k
      · have hdist : (G.dist i j : ℝ) + 1 ≤ ((G.dist i k : ℝ) + 1) * ((G.dist k j : ℝ) + 1) := by
          have hd : G.dist i j ≤ G.dist i k + G.dist k j := hrik.dist_triangle_left j
          have hd' : (G.dist i j : ℝ) ≤ (G.dist i k : ℝ) + (G.dist k j : ℝ) := by exact_mod_cast hd
          nlinarith [show (0 : ℝ) ≤ G.dist i k from Nat.cast_nonneg _,
            show (0 : ℝ) ≤ G.dist k j from Nat.cast_nonneg _]
        have hrpow : ((G.dist i j : ℝ) + 1) ^ μ ≤
            ((G.dist i k : ℝ) + 1) ^ μ * ((G.dist k j : ℝ) + 1) ^ μ := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hdist hA₁.2.1.le
        have hnn : 0 ≤ A₁ i k * A₂ k j := mul_nonneg (hA₁.2.2.1 i k) (hA₂.2.2.1 k j)
        calc A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ
            ≤ A₁ i k * A₂ k j * (((G.dist i k : ℝ) + 1) ^ μ * ((G.dist k j : ℝ) + 1) ^ μ) :=
              mul_le_mul_of_nonneg_left hrpow hnn
          _ = (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
              ring
      · rw [hA₁.2.2.2.1 i k hrik]
        simp
    calc ∑ j : V, (A₁ * A₂) i j * ((G.dist i j : ℝ) + 1) ^ μ
        = ∑ j : V, ∑ k : V, A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
      _ ≤ ∑ j : V, ∑ k : V,
            (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ htri j k
      _ = ∑ k : V, (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) *
            ∑ j : V, (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ k : V, (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * ν₂ := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hA₂.2.2.2.2.1 k) ?_
          exact mul_nonneg (hA₁.2.2.1 i k) (Real.rpow_nonneg (by positivity) _)
      _ ≤ ν₁ * ν₂ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hA₁.2.2.2.2.1 i) hA₂.1
  · have htri : ∀ i k : V,
        A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ ≤
          (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
      intro i k
      by_cases hrkj : G.Reachable k j
      · have hdist : (G.dist i j : ℝ) + 1 ≤ ((G.dist i k : ℝ) + 1) * ((G.dist k j : ℝ) + 1) := by
          have hd : G.dist i j ≤ G.dist i k + G.dist k j := hrkj.dist_triangle_right i
          have hd' : (G.dist i j : ℝ) ≤ (G.dist i k : ℝ) + (G.dist k j : ℝ) := by exact_mod_cast hd
          nlinarith [show (0 : ℝ) ≤ G.dist i k from Nat.cast_nonneg _,
            show (0 : ℝ) ≤ G.dist k j from Nat.cast_nonneg _]
        have hrpow : ((G.dist i j : ℝ) + 1) ^ μ ≤
            ((G.dist i k : ℝ) + 1) ^ μ * ((G.dist k j : ℝ) + 1) ^ μ := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hdist hA₁.2.1.le
        have hnn : 0 ≤ A₁ i k * A₂ k j := mul_nonneg (hA₁.2.2.1 i k) (hA₂.2.2.1 k j)
        calc A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ
            ≤ A₁ i k * A₂ k j * (((G.dist i k : ℝ) + 1) ^ μ * ((G.dist k j : ℝ) + 1) ^ μ) :=
              mul_le_mul_of_nonneg_left hrpow hnn
          _ = (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
              ring
      · rw [hA₂.2.2.2.1 k j hrkj]
        simp
    calc ∑ i : V, (A₁ * A₂) i j * ((G.dist i j : ℝ) + 1) ^ μ
        = ∑ i : V, ∑ k : V, A₁ i k * A₂ k j * ((G.dist i j : ℝ) + 1) ^ μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
      _ ≤ ∑ i : V, ∑ k : V,
            (A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ htri i k
      _ = ∑ k : V, (∑ i : V, A₁ i k * ((G.dist i k : ℝ) + 1) ^ μ) *
            (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ k : V, ν₁ * (A₂ k j * ((G.dist k j : ℝ) + 1) ^ μ) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hA₁.2.2.2.2.2 k) ?_
          exact mul_nonneg (hA₂.2.2.1 k j) (Real.rpow_nonneg (by positivity) _)
      _ ≤ ν₁ * ν₂ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hA₂.2.2.2.2.2 j) hA₁.1

lemma IsDecayMatrix.pow {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {ν μ : ℝ} {A : Matrix V V ℝ} (hA : IsDecayMatrix G ν μ A) (t : ℕ) :
    IsDecayMatrix G (ν ^ t) μ (A ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, _root_.pow_zero]
    exact IsDecayMatrix.one G hA.2.1
  | succ t ih =>
    rw [pow_succ, _root_.pow_succ]
    exact ih.mul hA

/-- Single-entry decay bound for a $(\nu, \mu)$-decay matrix:
$A_{ij} \le \frac{\nu}{(\mathrm{dist}(i, j) + 1)^\mu}$ (and $0$ when unreachable). -/
lemma IsDecayMatrix.entry_le_div {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν μ : ℝ} {A : Matrix V V ℝ} (hA : IsDecayMatrix G ν μ A) (i j : V) :
    A i j ≤ ν / ((G.dist i j : ℝ) + 1) ^ μ := by
  have hpos : 0 < ((G.dist i j : ℝ) + 1) ^ μ := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hpos]
  calc A i j * ((G.dist i j : ℝ) + 1) ^ μ
      ≤ ∑ k : V, A i k * ((G.dist i k : ℝ) + 1) ^ μ :=
        Finset.single_le_sum
          (f := fun k ↦ A i k * ((G.dist i k : ℝ) + 1) ^ μ)
          (fun k _ ↦ mul_nonneg (hA.2.2.1 i k) (Real.rpow_nonneg (by positivity) _))
          (Finset.mem_univ j)
    _ ≤ ν := hA.2.2.2.2.1 i

/-- $\kappa$-hop neighborhood
$\mathcal{N}_i^\kappa = \{j \in V \mid \mathrm{edist}(i, j) \le \kappa\}$
of node $i$ in graph `G`. -/
def hopNhd {V : Type*} (G : SimpleGraph V) (κ : ℕ) (i : V) : Set V :=
  {j : V | G.edist i j ≤ κ}

lemma hopNhd_def {V : Type*} (G : SimpleGraph V) (κ : ℕ) (i : V) :
    hopNhd G κ i = {j : V | G.edist i j ≤ κ} :=
  rfl

@[simp, grind =]
lemma mem_hopNhd {V : Type*} (G : SimpleGraph V) {κ : ℕ} {i j : V} :
    j ∈ hopNhd G κ i ↔ G.edist i j ≤ κ :=
  Iff.rfl

lemma self_mem_hopNhd {V : Type*} (G : SimpleGraph V) (κ : ℕ) (i : V) :
    i ∈ hopNhd G κ i := by
  simp [hopNhd_def]

lemma mem_hopNhd_comm {V : Type*} (G : SimpleGraph V) {κ : ℕ} {i j : V} :
    j ∈ hopNhd G κ i ↔ i ∈ hopNhd G κ j := by
  simp [hopNhd_def, SimpleGraph.edist_comm]

lemma reachable_of_mem_hopNhd {V : Type*} {G : SimpleGraph V} {κ : ℕ} {i j : V}
    (hj : j ∈ hopNhd G κ i) : G.Reachable i j :=
  SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top κ) hj)

lemma dist_le_of_mem_hopNhd {V : Type*} {G : SimpleGraph V} {κ : ℕ} {i j : V}
    (hj : j ∈ hopNhd G κ i) : G.dist i j ≤ κ := by
  rw [SimpleGraph.dist]
  exact ENat.toNat_le_of_le_natCast hj

lemma lt_dist_of_notMem_hopNhd {V : Type*} {G : SimpleGraph V} {κ : ℕ} {i j : V}
    (hr : G.Reachable i j) (hj : j ∉ hopNhd G κ i) : κ < G.dist i j := by
  rw [mem_hopNhd, not_le, ← hr.coe_dist_eq_edist] at hj
  exact Nat.cast_lt.mp hj

lemma hopNhd_one_eq_closedNhd {V : Type*} (G : SimpleGraph V) (i : V) :
    hopNhd G 1 i = closedNhd G i := by
  ext j
  rw [mem_hopNhd, mem_closedNhd, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  simp only [eq_comm, or_comm]

lemma hopNhd_mono {V : Type*} (G : SimpleGraph V) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (i : V) :
    hopNhd G κ₁ i ⊆ hopNhd G κ₂ i := fun _ hj ↦
  (mem_hopNhd G).mpr (le_trans ((mem_hopNhd G).mp hj) (Nat.cast_le.mpr hκ))

lemma mem_hopNhd_add {V : Type*} {G : SimpleGraph V} {κ₁ κ₂ : ℕ} {i j k : V}
    (hij : j ∈ hopNhd G κ₁ i) (hjk : k ∈ hopNhd G κ₂ j) :
    k ∈ hopNhd G (κ₁ + κ₂) i := by
  rw [mem_hopNhd] at hij hjk ⊢
  calc G.edist i k ≤ G.edist i j + G.edist j k := SimpleGraph.edist_triangle
    _ ≤ (κ₁ : ℕ∞) + (κ₂ : ℕ∞) := add_le_add hij hjk
    _ = ((κ₁ + κ₂ : ℕ) : ℕ∞) := by push_cast; rfl

/-- Tail sum decay beyond $\kappa$-hop neighborhoods (`eq:mu_decay_imply_distance_decay`):
$\sum_{j \notin \mathcal{N}_i^\kappa} A_{ij} \le \frac{\nu}{(\kappa + 1)^\mu}$. -/
lemma IsDecayMatrix.sum_notMem_hopNhd_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    {ν μ : ℝ} {A : Matrix V V ℝ} (hA : IsDecayMatrix G ν μ A) (i : V) (κ : ℕ)
    [DecidablePred (fun j : V ↦ j ∉ hopNhd G κ i)] :
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i), A i j ≤
      ν / ((κ : ℝ) + 1) ^ μ := by
  have hden_pos : 0 < ((κ : ℝ) + 1) ^ μ := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hden_pos, Finset.sum_mul]
  calc ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i), A i j * ((κ : ℝ) + 1) ^ μ
      ≤ ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i),
          A i j * ((G.dist i j : ℝ) + 1) ^ μ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ∉ hopNhd G κ i := (Finset.mem_filter.mp hj).2
        by_cases hrij : G.Reachable i j
        · refine mul_le_mul_of_nonneg_left ?_ (hA.2.2.1 i j)
          refine Real.rpow_le_rpow (by positivity) ?_ hA.2.1.le
          have hlt : (κ : ℝ) < G.dist i j := by exact_mod_cast lt_dist_of_notMem_hopNhd hrij hj'
          linarith
        · rw [hA.2.2.2.1 i j hrij, zero_mul, zero_mul]
    _ ≤ ∑ j : V, A i j * ((G.dist i j : ℝ) + 1) ^ μ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          mul_nonneg (hA.2.2.1 i j) (Real.rpow_nonneg (by positivity) _)
    _ ≤ ν := hA.2.2.2.2.1 i

/-- Maximum $\kappa$-hop neighborhood cardinality
$f(\kappa) = \max_{i \in V} |\mathcal{N}_i^\kappa|$. -/
noncomputable def maxNhdSize {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ) :
    ℕ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : V ↦ (@Finset.filter V (fun j : V ↦ j ∈ hopNhd G κ i)
      (Classical.decPred _) Finset.univ).card)

lemma card_hopNhd_le_maxNhdSize {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (κ : ℕ) (i : V) [DecidablePred (· ∈ hopNhd G κ i)] :
    (Finset.univ.filter (fun j : V ↦ j ∈ hopNhd G κ i)).card ≤ maxNhdSize G κ := by
  have heq : Finset.univ.filter (fun j : V ↦ j ∈ hopNhd G κ i) =
      @Finset.filter V (fun j : V ↦ j ∈ hopNhd G κ i) (Classical.decPred _) Finset.univ := by
    ext j
    simp
  rw [heq]
  exact Finset.le_sup' (f := fun k : V ↦
      (@Finset.filter V (fun j : V ↦ j ∈ hopNhd G κ k) (Classical.decPred _) Finset.univ).card)
    (Finset.mem_univ i)

lemma maxNhdSize_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ) :
    0 < maxNhdSize G κ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  have h1 : 0 < (Finset.univ.filter (fun j : V ↦ j ∈ hopNhd G κ i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, self_mem_hopNhd G κ i⟩⟩
  exact lt_of_lt_of_le h1 (card_hopNhd_le_maxNhdSize G κ i)

lemma maxNhdSize_le_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (κ : ℕ) :
    maxNhdSize G κ ≤ Fintype.card V := by
  classical
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  exact (@Finset.card_filter_le V Finset.univ (fun j : V ↦ j ∈ hopNhd G κ i)
    (Classical.decPred _)).trans_eq Finset.card_univ

/-- Extension operator $\overline{x_{\mathcal{J}}}$ (`def:ext_operator`): agrees with `x` on
`J : Set V` and takes the default coordinate values `x₀` outside `J`. -/
noncomputable def extendSub {V : Type*} (J : Set V) {X : V → Type*}
    (x₀ x : ∀ i : V, X i) : ∀ i : V, X i :=
  fun i ↦ @ite _ (i ∈ J) (Classical.propDecidable _) (x i) (x₀ i)

lemma extendSub_def {V : Type*} (J : Set V) {X : V → Type*} (x₀ x : ∀ i : V, X i) :
    extendSub J x₀ x = fun i ↦ @ite _ (i ∈ J) (Classical.propDecidable _) (x i) (x₀ i) :=
  rfl

@[simp, grind =]
lemma extendSub_of_mem {V : Type*} {J : Set V} {X : V → Type*} (x₀ x : ∀ i : V, X i) {i : V}
    (hi : i ∈ J) : extendSub J x₀ x i = x i := by
  simp [extendSub_def, hi]

@[simp, grind =]
lemma extendSub_of_notMem {V : Type*} {J : Set V} {X : V → Type*} (x₀ x : ∀ i : V, X i) {i : V}
    (hi : i ∉ J) : extendSub J x₀ x i = x₀ i := by
  simp [extendSub_def, hi]

lemma extendSub_congr {V : Type*} {J : Set V} {X : V → Type*} (x₀ : ∀ i : V, X i)
    {x y : ∀ i : V, X i} (h : ∀ j ∈ J, x j = y j) :
    extendSub J x₀ x = extendSub J x₀ y := by
  ext i
  by_cases hi : i ∈ J
  · simp [hi, h i hi]
  · simp [hi]

end DecayMatricesAndNeighborhoods

end Papers.arxiv_2211_17116
