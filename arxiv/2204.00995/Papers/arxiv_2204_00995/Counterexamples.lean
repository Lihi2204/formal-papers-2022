module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, Zhijian Ji, Yungang Liu, Chong
   Lin, "Controllability and observability of linear multi-agent systems over matrix-weighted
   signed networks", arXiv:2204.00995, https://arxiv.org/abs/2204.00995. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00995.SignedNetwork
public import Papers.arxiv_2204_00995.FixedTopology
public import Papers.arxiv_2204_00995.SwitchingAndUnion
public import Papers.arxiv_2204_00995.HeterogeneousAndObservability

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Counterexamples to Unqualified Statements in `arXiv:2204.00995v1`

This module provides compiling counterexamples on genuine `MatrixWeightedSignedGraph` carriers
illustrating why each structural hypothesis added in `SignedNetwork`, `FixedTopology`,
`SwitchingAndUnion`, and `HeterogeneousAndObservability` is necessary:

1. **Unsigned versus signed quotient Laplacian (`counterexample_lemma1_unsigned_quotient`,
   `NO3.tex`, lines 228–240)**: On the two-vertex graph `signedK2Neg` with negative-semidefinite
   edge weight $\mathcal{A}_{01} = \mathcal{A}_{10} = -I_1$ and single-cell equitable partition
   `univPartitionFin2`, the intertwining identity $L P_\pi = P_\pi \widehat{L}_\pi$ holds for
   the signed quotient Laplacian `quotientLaplacian`, whereas
   $L P_\pi \neq P_\pi L_\pi$ for the unsigned quotient Laplacian `quotientLaplacianUnsigned`.
2. **Leader-singleton partition necessity (`counterexample_theorem1_non_singleton_leader`,
   `NO3.tex`, lines 440–460, 507–509, 654–656, 844–855)**: On the two-vertex undirected graph
   `signedK2Pos` with positive-definite edge weight $\mathcal{A}_{01} = \mathcal{A}_{10} = I_1$,
   leader `leaderZeroFin2`, $A = 0$, $B = K = C = I_1$, and single-cell equitable partition
   `univPartitionFin2` (which contains a nontrivial cell but does not isolate the leader as a
   singleton), both primal, dual, and heterogeneous quotient system matrices exist, yet the system
   is controllable and observable and its controllable subspace is not contained in
   $\mathrm{im}(\tilde{P}_\pi)$, refuting Theorem 1, Corollaries 1–3, Theorem 3, and Theorem 6
   without `IsLeaderSingletonPartition`.
3. **Common equitable partition under switching (`counterexample_theorem2_non_common_ep`,
   `NO3.tex`, lines 551–575)**: On the four-vertex switching pair `switchingPairFin4` with leader
   `leaderZeroFin4` and $A = 0$, $B = K = C = I_1$, mode 0 has leader-singleton equitable
   partition $\{\{0\}, \{1, 2\}, \{3\}\}$ of cardinality $3$ and mode 1 has leader-singleton
   equitable partition $\{\{0\}, \{1\}, \{2, 3\}\}$ of cardinality $3$, yet the switched
   controllable subspace has dimension $4 > 3 \cdot 1$ and the switched system is controllable,
   refuting Theorem 2 when $\pi$ is not a common equitable partition of all modes.
4. **Union-graph controllability when individual modes have nontrivial cells
   (`counterexample_theorem5_non_common_ep`, `NO3.tex`, lines 742–747)**: On the same
   `switchingPairFin4`, each individual mode admits a leader-singleton equitable partition
   containing a nontrivial cell ($\{1, 2\}$ for mode 0 and $\{2, 3\}$ for mode 1), yet both the
   switched system and the union-graph system are controllable, refuting Theorem 5 without a
   common leader-singleton equitable partition.

## Main declarations

- `Papers.arxiv_2204_00995.univPartition`,
  `Papers.arxiv_2204_00995.univPartitionFin2`.
- `Papers.arxiv_2204_00995.signedK2Neg`,
  `Papers.arxiv_2204_00995.counterexample_lemma1_unsigned_quotient`.
- `Papers.arxiv_2204_00995.signedK2Pos`,
  `Papers.arxiv_2204_00995.leaderZeroFin2`,
  `Papers.arxiv_2204_00995.counterexample_theorem1_non_singleton_leader`.
- `Papers.arxiv_2204_00995.switchingGraph0`,
  `Papers.arxiv_2204_00995.switchingGraph1`,
  `Papers.arxiv_2204_00995.switchingPairFin4`,
  `Papers.arxiv_2204_00995.leaderZeroFin4`,
  `Papers.arxiv_2204_00995.partitionMode0Fin4`,
  `Papers.arxiv_2204_00995.partitionMode1Fin4`,
  `Papers.arxiv_2204_00995.switchingPairFin4_union_semidef`,
  `Papers.arxiv_2204_00995.counterexample_theorem2_non_common_ep`,
  `Papers.arxiv_2204_00995.counterexample_theorem5_non_common_ep`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

section Helpers

private lemma posSemidef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  refine ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_one, star_trivial, Matrix.one_apply, ↓reduceIte, mul_one]
  exact mul_self_nonneg (x 0)

private lemma posSemidef_two_fin1 : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = (2 : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one]
    norm_num
  rw [← h]
  exact posSemidef_one_fin1.add posSemidef_one_fin1

private lemma absWeight_one_fin1 :
    MatrixWeightedSignedGraph.absWeight (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  MatrixWeightedSignedGraph.absWeight_of_posSemidef posSemidef_one_fin1

private lemma absWeight_two_fin1 :
    MatrixWeightedSignedGraph.absWeight ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (2 : ℝ) • 1 :=
  MatrixWeightedSignedGraph.absWeight_of_posSemidef posSemidef_two_fin1

private lemma absWeight_neg_one_fin1 :
    MatrixWeightedSignedGraph.absWeight (-1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  (MatrixWeightedSignedGraph.absWeight_of_neg_posSemidef
    (fun (h : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = 0) ↦ by
      have h0 := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
      simp at h0)
    (by
      rw [neg_neg]
      exact posSemidef_one_fin1)).trans (neg_neg 1)

private lemma eq_top_of_pi_single_mem {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : Submodule ℝ (ι → ℝ)} (h : ∀ i : ι, Pi.single i (1 : ℝ) ∈ S) :
    S = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S (x i) (h i)

private lemma firstOrder_systemMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : MatrixWeightedSignedGraph V 1) (x : V × Fin 1 → ℝ) (i : V) (α : Fin 1) :
    (G.systemMatrix (p := 1) 0 1 1 *ᵥ x) (i, α) =
      ∑ j : V, (if i = j then -(G.deg i α α) else G.adj i j α α) * x (j, α) := by
  fin_cases α
  simp only [MatrixWeightedSignedGraph.systemMatrix_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.one_mul,
    MatrixWeightedSignedGraph.laplacianBlock_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

private lemma inputMatrix_prefixLeader_one_mulVec (n : ℕ) (hm : 1 ≤ n) (i : Fin n) (α : Fin 1) :
    (inputMatrix (prefixLeaderEmbedding n 1 hm) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      fun _ ↦ (1 : ℝ)) (i, α) =
      (Pi.single (M := fun _ ↦ ℝ) ((⟨0, hm⟩ : Fin n), (0 : Fin 1)) 1) (i, α) := by
  fin_cases α
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    inputMatrix_apply, prefixLeaderEmbedding_apply, Pi.single_apply, Prod.mk.injEq]
  have h0 : (⟨0, hm⟩ : Fin n) = Fin.castLE hm 0 := rfl
  rw [h0]
  by_cases hi : i = Fin.castLE hm 0 <;> simp [hi, Matrix.one_apply]

private lemma mem_reachableSubmodule_of_mem_map {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {v : n → ℝ}
    (hv : v ∈ Matrix.reachableSubmodule A B) :
    A *ᵥ v ∈ Matrix.reachableSubmodule A B :=
  Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨v, hv, rfl⟩

end Helpers

section Partitions

/-- The single-cell partition `{Finset.univ}` of a nonempty finite vertex set `V`. -/
def univPartition (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    Finpartition (Finset.univ : Finset V) where
  parts := {Finset.univ}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hA hB
    exact False.elim (hAB (hA.trans hB.symm))
  sup_parts := by simp
  bot_notMem := by
    rw [Finset.mem_singleton, Finset.bot_eq_empty]
    exact Finset.univ_nonempty.ne_empty.symm

/-- Definitional unfolding of `univPartition`. -/
theorem univPartition_def (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (univPartition V).parts = {Finset.univ} := rfl

/-- Parts of `univPartition`. -/
@[simp]
theorem univPartition_parts (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (univPartition V).parts = {Finset.univ} := rfl

/-- The single-cell partition `{Finset.univ}` on `Fin 2`. -/
def univPartitionFin2 : Finpartition (Finset.univ : Finset (Fin 2)) :=
  univPartition (Fin 2)

/-- Definitional unfolding of `univPartitionFin2`. -/
theorem univPartitionFin2_def : univPartitionFin2 = univPartition (Fin 2) := rfl

/-- Parts of `univPartitionFin2`. -/
@[simp]
theorem univPartitionFin2_parts :
    univPartitionFin2.parts = {(Finset.univ : Finset (Fin 2))} := rfl

end Partitions

section Counterexample1

/-- Two-vertex matrix-weighted signed graph with negative edge weight
$\mathcal{A}_{01} = \mathcal{A}_{10} = -I_1$. -/
def signedK2Neg : MatrixWeightedSignedGraph (Fin 2) 1 where
  adj i j := if i = j then 0 else -1
  loopless i := by simp
  symm_block i j := by
    by_cases hij : i = j <;> simp [hij]
  semidef_dichotomy i j := by
    by_cases hij : i = j
    · exact Or.inl (by simp [hij, Matrix.PosSemidef.zero])
    · exact Or.inr (by simp [hij, posSemidef_one_fin1])

/-- Definitional unfolding of `signedK2Neg`. -/
theorem signedK2Neg_def :
    signedK2Neg.adj = fun i j : Fin 2 ↦ if i = j then 0 else (-1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Edge-weight evaluation of `signedK2Neg`. -/
@[simp]
theorem signedK2Neg_adj (i j : Fin 2) :
    signedK2Neg.adj i j = if i = j then 0 else -1 := rfl

private lemma signedK2Neg_not_posEdge (r t : Fin 2) : ¬ signedK2Neg.posEdge r t := by
  rintro ⟨hne, hpos⟩
  by_cases hrt : r = t
  · exact hne (by simp [hrt])
  · have hquad : (1 : Fin 1 → ℝ) ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 1) ≥ 0 := by
      have h1 := hpos.dotProduct_mulVec_nonneg (1 : Fin 1 → ℝ)
      simpa [hrt] using h1
    simp [Matrix.mulVec, dotProduct] at hquad
    linarith

private lemma signedK2Neg_negEdge_iff (r t : Fin 2) : signedK2Neg.negEdge r t ↔ r ≠ t := by
  rw [MatrixWeightedSignedGraph.negEdge_def]
  by_cases hrt : r = t
  · simp [hrt]
  · simp [hrt, posSemidef_one_fin1]

/-- **Counterexample 1 (`NO3.tex`, lines 228–240).** On `signedK2Neg` with the single-cell
equitable partition `univPartitionFin2`, $L P_\pi = P_\pi \widehat{L}_\pi$ holds for the signed
quotient Laplacian `quotientLaplacian`, whereas $L P_\pi \neq P_\pi L_\pi$ for the paper's
unsigned quotient Laplacian `quotientLaplacianUnsigned`. -/
theorem counterexample_lemma1_unsigned_quotient :
    signedK2Neg.IsEquitablePartition univPartitionFin2 ∧
      signedK2Neg.laplacian * charMatrix univPartitionFin2 1 =
        charMatrix univPartitionFin2 1 * signedK2Neg.quotientLaplacian univPartitionFin2 ∧
      signedK2Neg.laplacian * charMatrix univPartitionFin2 1 ≠
        charMatrix univPartitionFin2 1 *
          signedK2Neg.quotientLaplacianUnsigned univPartitionFin2 := by
  classical
  have hπ : signedK2Neg.IsEquitablePartition univPartitionFin2 := by
    intro U hU W hW r _ s _
    simp only [univPartitionFin2_parts, Finset.mem_singleton] at hU hW
    subst hU hW
    refine ⟨?_, ?_⟩
    · simp [signedK2Neg_not_posEdge]
    · simp only [signedK2Neg_negEdge_iff, Finset.sum_filter, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp
  refine ⟨hπ, signedK2Neg.laplacian_mul_charMatrix hπ, ?_⟩
  intro heq
  let U₀ : ↥univPartitionFin2.parts := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  have hentry := congrFun (congrFun heq (0, 0)) (U₀, 0)
  have hdeg0 : signedK2Neg.deg 0 = 1 := by
    rw [MatrixWeightedSignedGraph.deg_def, Fin.sum_univ_two]
    simp [absWeight_neg_one_fin1]
  have hLHS :
      (signedK2Neg.laplacian * charMatrix univPartitionFin2 1) (0, 0) (U₀, 0) = 2 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      MatrixWeightedSignedGraph.laplacian_apply, charMatrix_apply, U₀, Finset.mem_univ,
      ↓reduceIte, Matrix.one_apply, mul_one, hdeg0, signedK2Neg_adj, zero_ne_one, neg_neg]
    norm_num
  have hcell : signedK2Neg.cellDegree U₀ U₀ = 1 := by
    rw [MatrixWeightedSignedGraph.cellDegree_def, Fin.sum_univ_two]
    generalize MatrixWeightedSignedGraph.cellRep U₀ = v
    fin_cases v <;> simp [absWeight_neg_one_fin1]
  have hRHS :
      (charMatrix univPartitionFin2 1 * signedK2Neg.quotientLaplacianUnsigned univPartitionFin2)
        (0, 0) (U₀, 0) = 1 := by
    have huniv_part : (Finset.univ : Finset ↥univPartitionFin2.parts) = {U₀} := by
      ext R
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext
      have hR := R.2
      simp only [univPartitionFin2_parts, Finset.mem_singleton] at hR
      simp [U₀, hR]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, huniv_part, Finset.sum_singleton,
      Fin.sum_univ_one, charMatrix_apply, U₀, Finset.mem_univ, ↓reduceIte, Matrix.one_apply,
      one_mul, MatrixWeightedSignedGraph.quotientLaplacianUnsigned_def, Matrix.comp_apply,
      MatrixWeightedSignedGraph.quotientLaplacianUnsignedBlock_def, Matrix.of_apply, hcell]
  rw [hLHS, hRHS] at hentry
  norm_num at hentry

end Counterexample1

section Counterexample2

/-- Two-vertex undirected matrix-weighted signed graph with positive-definite edge weight
$\mathcal{A}_{01} = \mathcal{A}_{10} = I_1$. -/
def signedK2Pos : MatrixWeightedSignedGraph (Fin 2) 1 where
  adj i j := if i = j then 0 else 1
  loopless i := by simp
  symm_block i j := by
    by_cases hij : i = j <;> simp [hij]
  semidef_dichotomy i j := by
    by_cases hij : i = j
    · exact Or.inl (by simp [hij, Matrix.PosSemidef.zero])
    · exact Or.inl (by simp [hij, posSemidef_one_fin1])

/-- Definitional unfolding of `signedK2Pos`. -/
theorem signedK2Pos_def :
    signedK2Pos.adj = fun i j : Fin 2 ↦ if i = j then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Edge-weight evaluation of `signedK2Pos`. -/
@[simp]
theorem signedK2Pos_adj (i j : Fin 2) :
    signedK2Pos.adj i j = if i = j then 0 else 1 := rfl

/-- Single-leader embedding selecting vertex `0` of `Fin 2`. -/
def leaderZeroFin2 : Fin 1 ↪ Fin 2 :=
  prefixLeaderEmbedding 2 1 (by omega)

/-- Definitional unfolding of `leaderZeroFin2`. -/
theorem leaderZeroFin2_def : leaderZeroFin2 = prefixLeaderEmbedding 2 1 (by omega) := rfl

private lemma signedK2Pos_not_negEdge (r t : Fin 2) : ¬ signedK2Pos.negEdge r t := by
  rintro ⟨hne, hneg⟩
  by_cases hrt : r = t
  · exact hne (by simp [hrt])
  · have hquad : (1 : Fin 1 → ℝ) ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 1) ≥ 0 := by
      have h1 := hneg.dotProduct_mulVec_nonneg (1 : Fin 1 → ℝ)
      simpa [hrt] using h1
    simp [Matrix.mulVec, dotProduct] at hquad
    linarith

private lemma signedK2Pos_posEdge_iff (r t : Fin 2) : signedK2Pos.posEdge r t ↔ r ≠ t := by
  rw [MatrixWeightedSignedGraph.posEdge_def]
  by_cases hrt : r = t
  · simp [hrt]
  · simp [hrt, posSemidef_one_fin1]

private lemma signedK2Pos_deg (i : Fin 2) : signedK2Pos.deg i = 1 := by
  rw [MatrixWeightedSignedGraph.deg_def, Fin.sum_univ_two]
  fin_cases i <;> simp [absWeight_one_fin1]

private lemma signedK2Pos_system_isControllable :
    Matrix.IsControllable (signedK2Pos.systemMatrix (p := 1) 0 1 1)
      (inputMatrix (q := 1) leaderZeroFin2 1) := by
  rw [Matrix.isControllable_iff]
  refine eq_top_of_pi_single_mem fun p ↦ ?_
  let L := signedK2Pos.systemMatrix (p := 1) 0 1 1
  let M := inputMatrix leaderZeroFin2 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have he0 : Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M := by
    have hM := Matrix.mulVec_mem_reachableSubmodule L M (fun _ ↦ (1 : ℝ))
    have heq : M *ᵥ (fun _ ↦ (1 : ℝ)) = Pi.single ((0 : Fin 2), (0 : Fin 1)) 1 := by
      ext ⟨i, α⟩
      exact inputMatrix_prefixLeader_one_mulVec 2 (by omega) i α
    rwa [heq] at hM
  have hv1 : L *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M :=
    mem_reachableSubmodule_of_mem_map he0
  have he1 : Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M := by
    have hsum :
        Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℝ) +
          L *ᵥ Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α
      · simp only [Pi.add_apply]
        rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_two]
        simp [signedK2Pos_deg]
      · simp only [Pi.add_apply]
        rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_two]
        simp [signedK2Pos_deg]
    rw [← hsum]
    exact Submodule.add_mem _ he0 hv1
  rcases p with ⟨i, α⟩
  fin_cases i <;> fin_cases α
  · exact he0
  · exact he1

/-- **Counterexample 2 (`NO3.tex`, lines 440–460, 507–509, 654–656, 844–855).** When an equitable
partition `π` contains a nontrivial cell (`univPartitionFin2`) but fails to isolate the leader as
a singleton cell (`leaderZeroFin2`), `signedK2Pos` admits primal, dual, and heterogeneous quotient
system matrices, yet the network is both controllable and observable and its controllable subspace
is not contained in $\mathrm{im}(\tilde{P}_\pi)$. -/
theorem counterexample_theorem1_non_singleton_leader :
    signedK2Pos.IsUndirected ∧
      signedK2Pos.IsEquitablePartition univPartitionFin2 ∧
      signedK2Pos.HasQuotientSystemMatrix (p := 1) (q := 1) univPartitionFin2 0 1 1 1 ∧
      signedK2Pos.HasDualQuotientSystemMatrix (p := 1) (q := 1) univPartitionFin2 0 1 1 1 ∧
      signedK2Pos.HasHeteroQuotientSystemMatrix (p := 1) (q := 1) univPartitionFin2
        (fun _ ↦ 0) (fun _ ↦ 1) 1 1 ∧
      (∃ U ∈ univPartitionFin2.parts, IsNontrivialCell U) ∧
      Matrix.IsControllable (signedK2Pos.systemMatrix (p := 1) 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin2 1) ∧
      ¬ (Matrix.controllabilitySubspace (signedK2Pos.systemMatrix (p := 1) 0 1 1)
          (inputMatrix (q := 1) leaderZeroFin2 1) ≤
        LinearMap.range
          (extCharMatrix univPartitionFin2 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVecLin) ∧
      Matrix.IsObservable (signedK2Pos.systemMatrix (p := 1) 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin2 1)ᵀ := by
  classical
  have hundir : signedK2Pos.IsUndirected := by
    intro i j
    simp [eq_comm]
  have hπ : signedK2Pos.IsEquitablePartition univPartitionFin2 := by
    intro U hU W hW r _ s _
    simp only [univPartitionFin2_parts, Finset.mem_singleton] at hU hW
    subst hU hW
    refine ⟨?_, ?_⟩
    · simp only [signedK2Pos_posEdge_iff, Finset.sum_filter, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp
    · simp [signedK2Pos_not_negEdge]
  have hhetero :
      signedK2Pos.HasHeteroQuotientSystemMatrix (p := 1) (q := 1) univPartitionFin2
        (fun _ ↦ 0) (fun _ ↦ 1) 1 1 :=
    ⟨fun _ ↦ 0, fun U W ↦ signedK2Pos.quotientLaplacianBlock univPartitionFin2 U W,
      fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hnontriv : ∃ U ∈ univPartitionFin2.parts, IsNontrivialCell U :=
    ⟨Finset.univ, Finset.mem_singleton_self _, by rw [isNontrivialCell_def]; decide⟩
  have hctrl := signedK2Pos_system_isControllable
  have hnot_sub :
      ¬ (Matrix.controllabilitySubspace (signedK2Pos.systemMatrix (p := 1) 0 1 1)
          (inputMatrix (q := 1) leaderZeroFin2 1) ≤
        LinearMap.range
          (extCharMatrix univPartitionFin2 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVecLin) := by
    intro hle
    have htop :
        Matrix.controllabilitySubspace (signedK2Pos.systemMatrix (p := 1) 0 1 1)
          (inputMatrix (q := 1) leaderZeroFin2 1) = ⊤ := by
      rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
      exact hctrl
    have hmem :
        Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℝ) ∈
          LinearMap.range
            (extCharMatrix univPartitionFin2 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVecLin :=
      hle (htop ▸ Submodule.mem_top)
    rcases hmem with ⟨w, hw⟩
    have h0 := congrFun hw (0, 0)
    have h1 := congrFun hw (1, 0)
    have hall : ∀ U : ↥univPartitionFin2.parts, U.1 = Finset.univ :=
      fun U ↦ Finset.mem_singleton.mp U.2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      extCharMatrix_apply, hall, Finset.mem_univ, ↓reduceIte, Matrix.one_apply,
      Pi.single_apply, Prod.mk.injEq, and_true, one_ne_zero] at h0 h1
    rw [h0] at h1
    exact one_ne_zero h1
  have hobs :
      Matrix.IsObservable (signedK2Pos.systemMatrix (p := 1) 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin2 1)ᵀ := by
    rw [signedK2Pos.system_isObservable_iff_dual_isControllable]
    have hT : (signedK2Pos.systemMatrix (p := 1) 0 1 1)ᵀ =
        signedK2Pos.systemMatrix (p := 1) 0 1 1 := by
      rw [signedK2Pos.systemMatrix_transpose,
        signedK2Pos.laplacian_transpose_of_isUndirected hundir,
        signedK2Pos.systemMatrix_def]
      simp
    rw [hT]
    exact hctrl
  exact ⟨hundir, hπ, signedK2Pos.hasQuotientSystemMatrix_firstOrder univPartitionFin2,
    signedK2Pos.hasDualQuotientSystemMatrix_firstOrder univPartitionFin2,
    hhetero, hnontriv, hctrl, hnot_sub, hobs⟩

end Counterexample2

section Counterexamples3And4

/-- Four-vertex graph for switching mode 0 with single positive edge `(1, 2)` of weight $I_1$. -/
def switchingGraph0 : MatrixWeightedSignedGraph (Fin 4) 1 where
  adj i j := if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  loopless i := by
    fin_cases i <;> simp
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp
  semidef_dichotomy i j := by
    by_cases h : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
    · exact Or.inl (by simp [h, posSemidef_one_fin1])
    · exact Or.inl (by simp [h, Matrix.PosSemidef.zero])

/-- Definitional unfolding of `switchingGraph0`. -/
theorem switchingGraph0_def :
    switchingGraph0.adj = fun i j : Fin 4 ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0 := rfl

/-- Edge-weight evaluation of `switchingGraph0`. -/
@[simp]
theorem switchingGraph0_adj (i j : Fin 4) :
    switchingGraph0.adj i j = if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl

/-- Four-vertex graph for switching mode 1 with positive edges `(0, 1)` and `(2, 3)` of weight
$I_1$. -/
def switchingGraph1 : MatrixWeightedSignedGraph (Fin 4) 1 where
  adj i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
  loopless i := by
    fin_cases i <;> simp
  symm_block i j := by
    fin_cases i <;> fin_cases j <;> simp
  semidef_dichotomy i j := by
    by_cases h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
    · exact Or.inl (by simp [h, posSemidef_one_fin1])
    · exact Or.inl (by simp [h, Matrix.PosSemidef.zero])

/-- Definitional unfolding of `switchingGraph1`. -/
theorem switchingGraph1_def :
    switchingGraph1.adj = fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
      else 0 := rfl

/-- Edge-weight evaluation of `switchingGraph1`. -/
@[simp]
theorem switchingGraph1_adj (i j : Fin 4) :
    switchingGraph1.adj i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
        1
      else 0 := rfl

/-- Two-mode switching family `{switchingGraph0, switchingGraph1}` on `Fin 4`. -/
def switchingPairFin4 : Fin 2 → MatrixWeightedSignedGraph (Fin 4) 1
  | 0 => switchingGraph0
  | 1 => switchingGraph1

/-- Definitional characterization of `switchingPairFin4`. -/
theorem switchingPairFin4_def :
    switchingPairFin4 = fun
      | (0 : Fin 2) => switchingGraph0
      | (1 : Fin 2) => switchingGraph1 := by
  funext r
  fin_cases r <;> rfl

/-- Mode evaluation of `switchingPairFin4` at mode `0`. -/
@[simp]
theorem switchingPairFin4_zero : switchingPairFin4 0 = switchingGraph0 := rfl

/-- Mode evaluation of `switchingPairFin4` at mode `1`. -/
@[simp]
theorem switchingPairFin4_one : switchingPairFin4 1 = switchingGraph1 := rfl

/-- Single-leader embedding selecting vertex `0` of `Fin 4`. -/
def leaderZeroFin4 : Fin 1 ↪ Fin 4 :=
  prefixLeaderEmbedding 4 1 (by omega)

/-- Definitional unfolding of `leaderZeroFin4`. -/
theorem leaderZeroFin4_def : leaderZeroFin4 = prefixLeaderEmbedding 4 1 (by omega) := rfl

/-- Leader-singleton equitable partition `{{0}, {1, 2}, {3}}` for `switchingGraph0`. -/
def partitionMode0Fin4 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {({0} : Finset (Fin 4)), {1, 2}, {3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact False.elim (hAB rfl) | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional unfolding of `partitionMode0Fin4`. -/
theorem partitionMode0Fin4_def :
    partitionMode0Fin4.parts = {({0} : Finset (Fin 4)), {1, 2}, {3}} := rfl

/-- Parts of `partitionMode0Fin4`. -/
@[simp]
theorem partitionMode0Fin4_parts :
    partitionMode0Fin4.parts = {({0} : Finset (Fin 4)), {1, 2}, {3}} := rfl

/-- Leader-singleton equitable partition `{{0}, {1}, {2, 3}}` for `switchingGraph1`. -/
def partitionMode1Fin4 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {({0} : Finset (Fin 4)), {1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact False.elim (hAB rfl) | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Definitional unfolding of `partitionMode1Fin4`. -/
theorem partitionMode1Fin4_def :
    partitionMode1Fin4.parts = {({0} : Finset (Fin 4)), {1}, {2, 3}} := rfl

/-- Parts of `partitionMode1Fin4`. -/
@[simp]
theorem partitionMode1Fin4_parts :
    partitionMode1Fin4.parts = {({0} : Finset (Fin 4)), {1}, {2, 3}} := rfl

/-- Positive-semidefiniteness of summed edge weights for `switchingPairFin4`. -/
theorem switchingPairFin4_union_semidef (i j : Fin 4) :
    (∑ r : Fin 2, (switchingPairFin4 r).adj i j).PosSemidef ∨
      (-(∑ r : Fin 2, (switchingPairFin4 r).adj i j)).PosSemidef := by
  left
  rw [Fin.sum_univ_two, switchingPairFin4_zero, switchingPairFin4_one]
  have h0 : (switchingGraph0.adj i j).PosSemidef := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.PosSemidef.zero, posSemidef_one_fin1]
  have h1 : (switchingGraph1.adj i j).PosSemidef := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.PosSemidef.zero, posSemidef_one_fin1]
  exact h0.add h1

private lemma switchingGraph0_not_negEdge (r t : Fin 4) : ¬ switchingGraph0.negEdge r t := by
  rintro ⟨hne, hneg⟩
  by_cases h : (r = 1 ∧ t = 2) ∨ (r = 2 ∧ t = 1)
  · have hquad : (1 : Fin 1 → ℝ) ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 1) ≥ 0 := by
      have h1 := hneg.dotProduct_mulVec_nonneg (1 : Fin 1 → ℝ)
      simpa [h] using h1
    simp [Matrix.mulVec, dotProduct] at hquad
    linarith
  · exact hne (by simp [h])

private lemma switchingGraph1_not_negEdge (r t : Fin 4) : ¬ switchingGraph1.negEdge r t := by
  rintro ⟨hne, hneg⟩
  by_cases h : (r = 0 ∧ t = 1) ∨ (r = 1 ∧ t = 0) ∨ (r = 2 ∧ t = 3) ∨ (r = 3 ∧ t = 2)
  · have hquad : (1 : Fin 1 → ℝ) ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 1) ≥ 0 := by
      have h1 := hneg.dotProduct_mulVec_nonneg (1 : Fin 1 → ℝ)
      simpa [h] using h1
    simp [Matrix.mulVec, dotProduct] at hquad
    linarith
  · exact hne (by simp [h])

private lemma switchingGraph0_posEdge_iff (r t : Fin 4) :
    switchingGraph0.posEdge r t ↔ (r = 1 ∧ t = 2) ∨ (r = 2 ∧ t = 1) := by
  rw [MatrixWeightedSignedGraph.posEdge_def]
  by_cases h : (r = 1 ∧ t = 2) ∨ (r = 2 ∧ t = 1)
  · simp [h, posSemidef_one_fin1]
  · simp [h]

private lemma switchingGraph1_posEdge_iff (r t : Fin 4) :
    switchingGraph1.posEdge r t ↔
      (r = 0 ∧ t = 1) ∨ (r = 1 ∧ t = 0) ∨ (r = 2 ∧ t = 3) ∨ (r = 3 ∧ t = 2) := by
  rw [MatrixWeightedSignedGraph.posEdge_def]
  by_cases h : (r = 0 ∧ t = 1) ∨ (r = 1 ∧ t = 0) ∨ (r = 2 ∧ t = 3) ∨ (r = 3 ∧ t = 2)
  · simp [h, posSemidef_one_fin1]
  · simp [h]

private lemma switchingGraph0_isEquitable :
    switchingGraph0.IsEquitablePartition partitionMode0Fin4 := by
  classical
  intro U hU W hW r hr s hs
  simp only [partitionMode0Fin4_parts, Finset.mem_insert, Finset.mem_singleton] at hU hW
  rcases hU with rfl | rfl | rfl
  · simp only [Finset.mem_singleton] at hr hs
    subst hr hs
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hW with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
        simp [switchingGraph0_posEdge_iff]
    · simp [switchingGraph0_not_negEdge]
  · simp only [Finset.mem_singleton] at hr hs
    subst hr hs
    exact ⟨rfl, rfl⟩

private lemma switchingGraph1_isEquitable :
    switchingGraph1.IsEquitablePartition partitionMode1Fin4 := by
  classical
  intro U hU W hW r hr s hs
  simp only [partitionMode1Fin4_parts, Finset.mem_insert, Finset.mem_singleton] at hU hW
  rcases hU with rfl | rfl | rfl
  · simp only [Finset.mem_singleton] at hr hs
    subst hr hs
    exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_singleton] at hr hs
    subst hr hs
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hW with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
        simp [switchingGraph1_posEdge_iff]
    · simp [switchingGraph1_not_negEdge]

private lemma switchingGraph0_deg (i : Fin 4) :
    switchingGraph0.deg i = if i = 1 ∨ i = 2 then 1 else 0 := by
  rw [MatrixWeightedSignedGraph.deg_def, Fin.sum_univ_four]
  fin_cases i <;> simp [absWeight_one_fin1]

private lemma switchingGraph1_deg (i : Fin 4) :
    switchingGraph1.deg i = 1 := by
  rw [MatrixWeightedSignedGraph.deg_def, Fin.sum_univ_four]
  fin_cases i <;> simp [absWeight_one_fin1]

private lemma switchingPairFin4_isSwitchedControllable :
    IsSwitchedControllable (switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1)
      (inputMatrix (q := 1) leaderZeroFin4 1) := by
  rw [isSwitchedControllable_def]
  set L_sys := switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1
  set M_tilde := inputMatrix leaderZeroFin4 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set W := switchedControllableSubspace L_sys M_tilde
  refine eq_top_of_pi_single_mem fun p ↦ ?_
  have he0 : Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W := by
    have hM := range_le_switchedSubspaceSeq_one (by omega) L_sys M_tilde
      ⟨fun _ ↦ (1 : ℝ), rfl⟩
    have hmono := switchedSubspaceSeq_mono (by omega) L_sys M_tilde
      (show 1 ≤ Fintype.card (Fin 4 × Fin 1) by simp) hM
    have heq : M_tilde *ᵥ (fun _ ↦ (1 : ℝ)) = Pi.single ((0 : Fin 4), (0 : Fin 1)) 1 := by
      ext ⟨i, α⟩
      exact inputMatrix_prefixLeader_one_mulVec 4 (by omega) i α
    change M_tilde *ᵥ (fun _ ↦ (1 : ℝ)) ∈ W at hmono
    rwa [heq] at hmono
  have hv1 : L_sys 1 *ᵥ Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W :=
    switchedControllableSubspace_invariant (by omega) L_sys M_tilde 1 _ he0
  have he1 : Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W := by
    have hsum :
        Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          L_sys 1 *ᵥ Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L_sys, switchedSystemMatrix_def, switchingPairFin4_one, Pi.add_apply];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [switchingGraph1_deg])
    rw [← hsum]
    exact Submodule.add_mem W he0 hv1
  have hv2 : L_sys 0 *ᵥ Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W :=
    switchedControllableSubspace_invariant (by omega) L_sys M_tilde 0 _ he1
  have he2 : Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W := by
    have hsum :
        Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          L_sys 0 *ᵥ Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L_sys, switchedSystemMatrix_def, switchingPairFin4_zero, Pi.add_apply];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [switchingGraph0_deg])
    rw [← hsum]
    exact Submodule.add_mem W he1 hv2
  have hv3 : L_sys 1 *ᵥ Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W :=
    switchedControllableSubspace_invariant (by omega) L_sys M_tilde 1 _ he2
  have he3 : Pi.single ((3 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ W := by
    have hsum :
        Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          L_sys 1 *ᵥ Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((3 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L_sys, switchedSystemMatrix_def, switchingPairFin4_one, Pi.add_apply];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [switchingGraph1_deg])
    rw [← hsum]
    exact Submodule.add_mem W he2 hv3
  rcases p with ⟨i, α⟩
  fin_cases i <;> fin_cases α
  · exact he0
  · exact he1
  · exact he2
  · exact he3

private lemma switchingPairFin4_union_deg (i : Fin 4) :
    (unionGraph switchingPairFin4 switchingPairFin4_union_semidef).deg i =
      if i = 1 ∨ i = 2 then (2 : ℝ) • 1 else 1 := by
  have h12 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = (2 : ℝ) • 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one]
    norm_num
  rw [MatrixWeightedSignedGraph.deg_def, Fin.sum_univ_four]
  fin_cases i <;>
    simp [unionGraph_adj, Fin.sum_univ_two, h12, absWeight_one_fin1]

private lemma switchingPairFin4_union_isControllable :
    Matrix.IsControllable
      (unionSystemMatrix (p := 1) switchingPairFin4 switchingPairFin4_union_semidef 0 1 1)
      (inputMatrix (q := 1) leaderZeroFin4 1) := by
  rw [Matrix.isControllable_iff]
  set G_u := unionGraph switchingPairFin4 switchingPairFin4_union_semidef
  set L_star := unionSystemMatrix (p := 1) switchingPairFin4 switchingPairFin4_union_semidef 0 1 1
  set M_tilde := inputMatrix leaderZeroFin4 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hL_eq : L_star = G_u.systemMatrix (p := 1) 0 1 1 := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp [L_star, G_u, unionSystemMatrix_apply, MatrixWeightedSignedGraph.systemMatrix_apply]
  rw [hL_eq]
  set L := G_u.systemMatrix (p := 1) 0 1 1
  refine eq_top_of_pi_single_mem fun p ↦ ?_
  have he0 :
      Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde := by
    have hM := Matrix.mulVec_mem_reachableSubmodule L M_tilde (fun _ ↦ (1 : ℝ))
    have heq : M_tilde *ᵥ (fun _ ↦ (1 : ℝ)) = Pi.single ((0 : Fin 4), (0 : Fin 1)) 1 := by
      ext ⟨i, α⟩
      exact inputMatrix_prefixLeader_one_mulVec 4 (by omega) i α
    rwa [heq] at hM
  have hw1 :
      L *ᵥ Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde :=
    mem_reachableSubmodule_of_mem_map he0
  have he1 :
      Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde := by
    have hsum :
        Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          L *ᵥ Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L, Pi.add_apply];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [G_u, switchingPairFin4_union_deg, Fin.sum_univ_two])
    rw [← hsum]
    exact Submodule.add_mem _ he0 hw1
  have hw2 :
      L *ᵥ Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde :=
    mem_reachableSubmodule_of_mem_map he1
  have he2 :
      Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde := by
    have hsum :
        L *ᵥ Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) -
          Pi.single ((0 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          (2 : ℝ) • Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [G_u, switchingPairFin4_union_deg, Fin.sum_univ_two])
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hw2 he0) (Submodule.smul_mem _ 2 he1)
  have hw3 :
      L *ᵥ Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde :=
    mem_reachableSubmodule_of_mem_map he2
  have he3 :
      Pi.single ((3 : Fin 4), (0 : Fin 1)) (1 : ℝ) ∈ Matrix.reachableSubmodule L M_tilde := by
    have hsum :
        L *ᵥ Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) -
          Pi.single ((1 : Fin 4), (0 : Fin 1)) (1 : ℝ) +
          (2 : ℝ) • Pi.single ((2 : Fin 4), (0 : Fin 1)) (1 : ℝ) =
            Pi.single ((3 : Fin 4), (0 : Fin 1)) (1 : ℝ) := by
      ext ⟨i, α⟩
      fin_cases i <;> fin_cases α <;>
        (simp only [L, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul];
         rw [firstOrder_systemMatrix_mulVec, Fin.sum_univ_four];
         simp [G_u, switchingPairFin4_union_deg, Fin.sum_univ_two])
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hw3 he1) (Submodule.smul_mem _ 2 he2)
  rcases p with ⟨i, α⟩
  fin_cases i <;> fin_cases α
  · exact he0
  · exact he1
  · exact he2
  · exact he3

/-- **Counterexample 3 (`NO3.tex`, lines 551–575).** Each switching mode of `switchingPairFin4`
admits a leader-singleton equitable partition of cardinality `3` with a quotient system matrix
(`partitionMode0Fin4` and `partitionMode1Fin4`), yet the switched controllable subspace has full
dimension `4 > 3 * 1` and `IsSwitchedControllable` holds because the two modes do not share a
common nontrivial equitable partition. -/
theorem counterexample_theorem2_non_common_ep :
    (∃ π₀ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 0).IsEquitablePartition π₀ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₀ ∧
        (switchingPairFin4 0).HasQuotientSystemMatrix (p := 1) (q := 1) π₀ 0 1 1 1 ∧
        π₀.parts.card = 3) ∧
      (∃ π₁ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 1).IsEquitablePartition π₁ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₁ ∧
        (switchingPairFin4 1).HasQuotientSystemMatrix (p := 1) (q := 1) π₁ 0 1 1 1 ∧
        π₁.parts.card = 3) ∧
      Module.finrank ℝ
        (switchedControllableSubspace (switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1)
          (inputMatrix (q := 1) leaderZeroFin4 1)) = 4 ∧
      IsSwitchedControllable (switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin4 1) := by
  have h0 :
      ∃ π₀ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 0).IsEquitablePartition π₀ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₀ ∧
        (switchingPairFin4 0).HasQuotientSystemMatrix (p := 1) (q := 1) π₀ 0 1 1 1 ∧
        π₀.parts.card = 3 :=
    ⟨partitionMode0Fin4, switchingGraph0_isEquitable, fun l ↦ by fin_cases l; decide,
      switchingGraph0.hasQuotientSystemMatrix_firstOrder partitionMode0Fin4, by decide⟩
  have h1 :
      ∃ π₁ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 1).IsEquitablePartition π₁ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₁ ∧
        (switchingPairFin4 1).HasQuotientSystemMatrix (p := 1) (q := 1) π₁ 0 1 1 1 ∧
        π₁.parts.card = 3 :=
    ⟨partitionMode1Fin4, switchingGraph1_isEquitable, fun l ↦ by fin_cases l; decide,
      switchingGraph1.hasQuotientSystemMatrix_firstOrder partitionMode1Fin4, by decide⟩
  have hsw := switchingPairFin4_isSwitchedControllable
  have hfin :
      Module.finrank ℝ
        (switchedControllableSubspace (switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1)
          (inputMatrix (q := 1) leaderZeroFin4 1)) = 4 := by
    rw [isSwitchedControllable_def] at hsw
    rw [hsw, finrank_top, Module.finrank_fintype_fun_eq_card]
    decide
  exact ⟨h0, h1, hfin, hsw⟩

/-- **Counterexample 4 (`NO3.tex`, lines 742–747).** Each individual subgraph of
`switchingPairFin4` admits a leader-singleton equitable partition containing a nontrivial cell
(`{1, 2}` for mode 0 and `{2, 3}` for mode 1), yet both the switched system and the union-graph
system are controllable. -/
theorem counterexample_theorem5_non_common_ep :
    (∃ π₀ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 0).IsEquitablePartition π₀ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₀ ∧
        (switchingPairFin4 0).HasQuotientSystemMatrix (p := 1) (q := 1) π₀ 0 1 1 1 ∧
        ∃ U ∈ π₀.parts, IsNontrivialCell U) ∧
      (∃ π₁ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 1).IsEquitablePartition π₁ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₁ ∧
        (switchingPairFin4 1).HasQuotientSystemMatrix (p := 1) (q := 1) π₁ 0 1 1 1 ∧
        ∃ U ∈ π₁.parts, IsNontrivialCell U) ∧
      IsSwitchedControllable (switchedSystemMatrix (p := 1) switchingPairFin4 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin4 1) ∧
      Matrix.IsControllable
        (unionSystemMatrix (p := 1) switchingPairFin4 switchingPairFin4_union_semidef 0 1 1)
        (inputMatrix (q := 1) leaderZeroFin4 1) := by
  have h0 :
      ∃ π₀ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 0).IsEquitablePartition π₀ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₀ ∧
        (switchingPairFin4 0).HasQuotientSystemMatrix (p := 1) (q := 1) π₀ 0 1 1 1 ∧
        ∃ U ∈ π₀.parts, IsNontrivialCell U :=
    ⟨partitionMode0Fin4, switchingGraph0_isEquitable, fun l ↦ by fin_cases l; decide,
      switchingGraph0.hasQuotientSystemMatrix_firstOrder partitionMode0Fin4,
      ⟨{1, 2}, by decide, by rw [isNontrivialCell_def]; decide⟩⟩
  have h1 :
      ∃ π₁ : Finpartition (Finset.univ : Finset (Fin 4)),
        (switchingPairFin4 1).IsEquitablePartition π₁ ∧
        IsLeaderSingletonPartition leaderZeroFin4 π₁ ∧
        (switchingPairFin4 1).HasQuotientSystemMatrix (p := 1) (q := 1) π₁ 0 1 1 1 ∧
        ∃ U ∈ π₁.parts, IsNontrivialCell U :=
    ⟨partitionMode1Fin4, switchingGraph1_isEquitable, fun l ↦ by fin_cases l; decide,
      switchingGraph1.hasQuotientSystemMatrix_firstOrder partitionMode1Fin4,
      ⟨{2, 3}, by decide, by rw [isNontrivialCell_def]; decide⟩⟩
  exact ⟨h0, h1, switchingPairFin4_isSwitchedControllable, switchingPairFin4_union_isControllable⟩

end Counterexamples3And4

end Papers.arxiv_2204_00995
