module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05622.SymbolicImage
public import PaperLib.Combinatorics.Digraph.BoxProduct
public import PaperLib.Combinatorics.Digraph.TensorProduct
public import Mathlib.Data.Matrix.Block

/-!
# System Decomposition, Graph Products, and Set Reconstruction

Formalization of Section 3 (`arXiv:2205.05622v1`): Cartesian box product of digraphs
(`Digraph.boxProd`, Definition 6, Trotter--Erdős 1978), categorical/tensor product of digraphs
(`Digraph.tensorProd`), product cell quantization (Assumption 1), parallel and series linear
systems via `Matrix.fromBlocks`, parallel invariant-set decomposition
(`parallel_largestControlInvariantSet_eq_prod`), Proposition 2 (including a non-degenerate
multi-cell counterexample to the literal Cartesian-product equality and the exact repaired
statement via `Digraph.tensorProd`), Theorem 1 (`parallel_nonLeavingCells_eq_prod`), Theorem 2
(`series_nonLeavingCells_subset_prod`, `series_nonLeavingCells_subset_prod_exact`,
`thm2_proof_tensor_equality_counterexample`, `series_nonLeavingCells_nonVacuity_witness`,
`series_prod_not_subset_nonLeavingCells_witness`), robust control invariant inner approximation
(`series_prod_robust_subset_largestControlInvariantSet`), and overlapping 3-block cascade
expansion.

## Main declarations

- `tensor_adj_gives_cartesian_two_step`, `nonLeavingCells_tensorProd_subset_boxProd`,
  `mem_nonLeavingCells_tensorProd`, `mem_nonLeavingCells_boxProd`
- `blockVecEquiv`, `parallelLinearMap`, `seriesLinearMap`, `prodCells`
- `parallel_largestControlInvariantSet_eq_prod`,
  `parallel_symbolicImage_eq_tensorProd_general`, `parallel_symbolicImage_eq_tensorProd`,
  `parallel_nonLeavingCells_eq_tensorProd`, `parallel_nonLeavingCells_subset_boxProd`,
  `prop2_cartesian_equality_counterexample`
- `parallel_nonLeavingCells_eq_prod`, `parallel_nonLeavingSet_eq_prod`
- `seriesSub2Map`, `series_nonLeavingCells_subset_prod`,
  `series_nonLeavingCells_subset_prod_exact`, `series_nonLeavingSet_subset_prod`,
  `series_prod_not_subset_nonLeavingCells_witness`, `thm2_proof_tensor_equality_counterexample`,
  `thm2_proof_box_equality_counterexample`, `series_nonLeavingCells_nonVacuity_witness`,
  `series_prod_robust_subset_largestControlInvariantSet`
- `series3DLinearMap`, `overlapLift`, `expandedSeriesLinearMap`,
  `expandedSeriesLinearMap_overlapLift`, `expandedSeriesLinearMap_preserves_overlap`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- , : `parallelLinearMap`,
  `parallelLinearMap_apply`.
- : `Digraph.boxProd`, `Digraph.boxProd_adj`.
- : `prodCells`.
- :
  - one-sided Cartesian inclusion: `parallel_nonLeavingCells_subset_boxProd`
  - repaired categorical-product identity: `parallel_symbolicImage_eq_tensorProd_general`,
    `parallel_symbolicImage_eq_tensorProd`, `parallel_nonLeavingCells_eq_tensorProd`
  - counterexample to literal Cartesian equality: `prop2_cartesian_equality_counterexample`.
-  and `main.tex:325`:
  `parallel_nonLeavingCells_eq_prod`, `parallel_nonLeavingSet_eq_prod`,
  `parallel_largestControlInvariantSet_eq_prod`.
- , : `seriesLinearMap`,
  `seriesLinearMap_apply`.
-  (`main.tex:348--366`):
  `series_nonLeavingCells_subset_prod`, `series_nonLeavingCells_subset_prod_exact`,
  `series_nonLeavingSet_subset_prod`, `series_prod_not_subset_nonLeavingCells_witness`,
  `thm2_proof_tensor_equality_counterexample`, `thm2_proof_box_equality_counterexample`,
  `series_nonLeavingCells_nonVacuity_witness`.
- Section 3.1 robust inner approximation (`main.tex:392--396`):
  `series_prod_robust_subset_largestControlInvariantSet`.
- , ,
  : `series3DLinearMap`, `overlapLift`,
  `expandedSeriesLinearMap`, `expandedSeriesLinearMap_overlapLift`,
  `expandedSeriesLinearMap_preserves_overlap`.

## Formalization notes

- **Proposition 2 (, `main.tex:253--285`)**:
  Definition 6 defines the Cartesian box product
  $G_1 \square G_2$ (`Digraph.boxProd`), whose arcs change exactly one coordinate at a time. The
  proof of Proposition 2 derives the simultaneous edge condition
  $(u_1, v_1) \in E_1 \land (u_2, v_2) \in E_2$ for $G$, which is instead the categorical/tensor
  product $G_1 \times_{\mathrm{cat}} G_2$ (`Digraph.tensorProd`). While
  $I^+(G) \subseteq I^+(G_1 \square G_2)$ holds (`parallel_nonLeavingCells_subset_boxProd`), the
  reverse inclusion $I^+(G_1 \square G_2) \subseteq I^+(G)$ fails in general
  (`prop2_cartesian_equality_counterexample`). Theorem 1 remains true directly via
  `Digraph.tensorProd`.
- **Theorem 2 (, `main.tex:350--366`)**: the prose proof
  cites Proposition 2 (`I^+(G) = I^+(G_1 \times G_2)`), whereas for coupled series systems
  $I^+(G)$ equals neither $I^+(G_1 \times_{\mathrm{cat}} G_2)$
  (`thm2_proof_tensor_equality_counterexample`) nor $I^+(G_1 \square G_2)$
  (`thm2_proof_box_equality_counterexample`); the statement requires only
  $I^+(G) \subseteq I^+(G_1) \times I^+(G_2)$, proved directly by projecting infinite paths
  provided $\tilde{X}_1$ covers $I^+(G_1)$.
-/

@[expose] public section

namespace Papers.arxiv_2205_05622

open scoped Matrix

section DigraphProducts
variable {V₁ V₂ : Type*}

/-- Any arc `(u, v)` in `G₁.tensorProd G₂` decomposes into the two-step path
`u → (u.1, v.2) → v` in `G₁.boxProd G₂`. -/
theorem tensor_adj_gives_cartesian_two_step {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {u v : V₁ × V₂} (h : (G₁.tensorProd G₂).Adj u v) :
    (G₁.boxProd G₂).Adj u (u.1, v.2) ∧
      (G₁.boxProd G₂).Adj (u.1, v.2) v :=
  ⟨.inr ⟨rfl, h.2⟩, .inl ⟨h.1, rfl⟩⟩

/-- Every vertex in `nonLeavingCells (G₁.tensorProd G₂)` has an infinite path in
`G₁.boxProd G₂` via alternating coordinate steps `(γ k) → ((γ k).1, (γ (k+1)).2) →
(γ (k+1))`. -/
theorem nonLeavingCells_tensorProd_subset_boxProd
    (G₁ : Digraph V₁) (G₂ : Digraph V₂) :
    nonLeavingCells (G₁.tensorProd G₂) ⊆ nonLeavingCells (G₁.boxProd G₂) := by
  rintro ⟨u₁, u₂⟩ ⟨γ, h0, hstep⟩
  refine ⟨fun k ↦ if k % 2 = 0 then γ (k / 2) else ((γ (k / 2)).1, (γ (k / 2 + 1)).2), ?_,
    fun k ↦ ?_⟩
  · simp [h0]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hadj := (Digraph.tensorProd_adj G₁ G₂ _ _).mp (hstep m)
      have hm0 : 2 * m % 2 = 0 := by omega
      have hm1 : ¬ (2 * m + 1) % 2 = 0 := by omega
      have hd0 : 2 * m / 2 = m := by omega
      have hd1 : (2 * m + 1) / 2 = m := by omega
      simp only [Digraph.boxProd_adj, hm0, hm1, ↓reduceIte, hd0, hd1]
      exact .inr ⟨trivial, hadj.2⟩
    · have hadj := (Digraph.tensorProd_adj G₁ G₂ _ _).mp (hstep m)
      have hm0 : ¬ (2 * m + 1) % 2 = 0 := by omega
      have hm1 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hd0 : (2 * m + 1) / 2 = m := by omega
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [Digraph.boxProd_adj, hm0, hm1, ↓reduceIte, hd0, hd1]
      exact .inl ⟨hadj.1, trivial⟩

/-- Exact characterization of `nonLeavingCells` for `Digraph.tensorProd`:
`I⁺(G₁ ×_cat G₂) = I⁺(G₁) × I⁺(G₂)`. -/
theorem mem_nonLeavingCells_tensorProd {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {u : V₁ × V₂} :
    u ∈ nonLeavingCells (G₁.tensorProd G₂) ↔
      u.1 ∈ nonLeavingCells G₁ ∧ u.2 ∈ nonLeavingCells G₂ := by
  constructor
  · rintro ⟨γ, h0, hstep⟩
    refine ⟨⟨fun k ↦ (γ k).1, congrArg Prod.fst h0, fun k ↦ (hstep k).1⟩,
      ⟨fun k ↦ (γ k).2, congrArg Prod.snd h0, fun k ↦ (hstep k).2⟩⟩
  · rintro ⟨⟨γ₁, h1, hs1⟩, ⟨γ₂, h2, hs2⟩⟩
    exact ⟨fun k ↦ (γ₁ k, γ₂ k), Prod.ext h1 h2, fun k ↦ ⟨hs1 k, hs2 k⟩⟩

private lemma infinite_proj_step_of_boxProd_path {V₁ V₂ : Type*}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {γ : ℕ → V₁ × V₂} (hstep : ∀ k, (G₁.boxProd G₂).Adj (γ k) (γ (k + 1)))
    (hinf₁ : ∀ n : ℕ, ∃ k ≥ n, G₁.Adj (γ k).1 (γ (k + 1)).1 ∧ (γ k).2 = (γ (k + 1)).2) :
    HasInfiniteAdmissiblePath G₁ (γ 0).1 := by
  classical
  let p : ℕ → ℕ → Prop := fun m k ↦
    k ≥ m ∧ G₁.Adj (γ k).1 (γ (k + 1)).1 ∧ (γ k).2 = (γ (k + 1)).2
  let f : ℕ → ℕ := fun m ↦ @Nat.find (p m) (Classical.decPred _) (hinf₁ m)
  let s : ℕ → ℕ := Nat.rec 0 fun _ m ↦ f m + 1
  have hconst_aux : ∀ m : ℕ, ∀ j, m ≤ j → j ≤ f m → (γ m).1 = (γ j).1 := by
    intro m j hmj hj_le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
    induction d with
    | zero => rfl
    | succ d ih =>
      have hd_lt : m + d < f m := by omega
      have hnot := @Nat.find_min (p m) (Classical.decPred _) (hinf₁ m) (m + d) hd_lt
      dsimp only [p] at hnot
      push Not at hnot
      have hmin := hnot (Nat.le_add_right m d)
      rcases hstep (m + d) with ⟨hadj₁, heq₂⟩ | ⟨heq₁, _⟩
      · exact False.elim (hmin hadj₁ heq₂)
      · exact (ih (by omega) (by omega)).trans heq₁
  refine ⟨fun n ↦ (γ (s n)).1, rfl, fun n ↦ ?_⟩
  dsimp only
  have hspec := @Nat.find_spec (p (s n)) (Classical.decPred _) (hinf₁ (s n))
  have hfst : (γ (s n)).1 = (γ (f (s n))).1 := hconst_aux (s n) (f (s n)) hspec.1 le_rfl
  rw [hfst]
  exact hspec.2.1

/-- Exact characterization of `nonLeavingCells` for `Digraph.boxProd` (Definition 6):
`I⁺(G₁ □ G₂) = (I⁺(G₁) × Set.univ) ∪ (Set.univ × I⁺(G₂))`. -/
theorem mem_nonLeavingCells_boxProd {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {u : V₁ × V₂} :
    u ∈ nonLeavingCells (G₁.boxProd G₂) ↔
      u.1 ∈ nonLeavingCells G₁ ∨ u.2 ∈ nonLeavingCells G₂ := by
  constructor
  · rintro ⟨γ, h0, hstep⟩
    by_cases hinf₁ :
        ∀ n : ℕ, ∃ k ≥ n, G₁.Adj (γ k).1 (γ (k + 1)).1 ∧ (γ k).2 = (γ (k + 1)).2
    · left
      rw [← h0]
      exact infinite_proj_step_of_boxProd_path hstep hinf₁
    · right
      push Not at hinf₁
      obtain ⟨N, hN⟩ := hinf₁
      have hinf₂ :
          ∀ n : ℕ, ∃ k ≥ n, G₂.Adj (γ k).2 (γ (k + 1)).2 ∧ (γ k).1 = (γ (k + 1)).1 := by
        intro n
        refine ⟨max n N, le_max_left n N, ?_⟩
        rcases hstep (max n N) with ⟨hadj₁, heq₂⟩ | ⟨heq₁, hadj₂⟩
        · exact False.elim (hN (max n N) (le_max_right n N) hadj₁ heq₂)
        · exact ⟨hadj₂, heq₁⟩
      have hswap : ∀ k, (G₂.boxProd G₁).Adj (γ k).swap (γ (k + 1)).swap := fun k ↦ by
        rcases hstep k with h₁ | h₂
        · exact .inr ⟨h₁.2, h₁.1⟩
        · exact .inl ⟨h₂.2, h₂.1⟩
      have hres := infinite_proj_step_of_boxProd_path (γ := fun k ↦ (γ k).swap) hswap
        fun n ↦ let ⟨k, hk, h1, h2⟩ := hinf₂ n; ⟨k, hk, h1, h2⟩
      simpa [h0] using hres
  · rintro (⟨γ₁, h1, hs1⟩ | ⟨γ₂, h2, hs2⟩)
    · exact ⟨fun k ↦ (γ₁ k, u.2), Prod.ext h1 rfl, fun k ↦ .inl ⟨hs1 k, rfl⟩⟩
    · exact ⟨fun k ↦ (u.1, γ₂ k), Prod.ext rfl h2, fun k ↦ .inr ⟨rfl, hs2 k⟩⟩

end DigraphProducts

section ParallelAndSeriesSystems

/-- Equivalence between product state vectors `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)` and sum-indexed
vectors `Fin n₁ ⊕ Fin n₂ → ℝ` for block-matrix dynamics. -/
def blockVecEquiv (n₁ n₂ : ℕ) : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ≃ (Fin n₁ ⊕ Fin n₂ → ℝ) :=
  (Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) ℝ).symm

@[simp] lemma blockVecEquiv_apply_inl {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ)
    (i : Fin n₁) :
    blockVecEquiv n₁ n₂ (x₁, x₂) (Sum.inl i) = x₁ i := rfl

@[simp] lemma blockVecEquiv_apply_inr {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ)
    (j : Fin n₂) :
    blockVecEquiv n₁ n₂ (x₁, x₂) (Sum.inr j) = x₂ j := rfl

@[simp] lemma blockVecEquiv_symm_apply {n₁ n₂ : ℕ} (v : Fin n₁ ⊕ Fin n₂ → ℝ) :
    (blockVecEquiv n₁ n₂).symm v = (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j)) := rfl

private lemma fromBlocks_mulVec_eq {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₁₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    (blockVecEquiv n₁ n₂).symm
        ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) *ᵥ blockVecEquiv n₁ n₂ (x₁, x₂)) =
      (A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂, A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) := by
  ext i
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- **Parallel block-diagonal linear map**:
`x⁺ = diag(A₁₁, A₂₂) x` constructed via `Matrix.fromBlocks A₁₁ 0 0 A₂₂`. -/
def parallelLinearMap {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
  (blockVecEquiv n₁ n₂).symm
    ((Matrix.fromBlocks A₁₁ 0 0 A₂₂) *ᵥ blockVecEquiv n₁ n₂ x)

/-- Evaluation of `parallelLinearMap` recovering the decoupled subsystems
`x₁⁺ = A₁₁ x₁`, `x₂⁺ = A₂₂ x₂`. -/
@[simp] theorem parallelLinearMap_apply {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    parallelLinearMap A₁₁ A₂₂ x = (A₁₁ *ᵥ x.1, A₂₂ *ᵥ x.2) := by
  unfold parallelLinearMap
  simpa using fromBlocks_mulVec_eq A₁₁ 0 0 A₂₂ x.1 x.2

/-- **Series / cascade lower-block-triangular linear map**:
`x⁺ = [[A₁₁, 0], [A₂₁, A₂₂]] x` constructed via `Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂`. -/
def seriesLinearMap {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) :=
  (blockVecEquiv n₁ n₂).symm
    ((Matrix.fromBlocks A₁₁ 0 A₂₁ A₂₂) *ᵥ blockVecEquiv n₁ n₂ x)

/-- Evaluation of `seriesLinearMap` recovering the coupled subsystems
`x₁⁺ = A₁₁ x₁`, `x₂⁺ = A₂₁ x₁ + A₂₂ x₂`. -/
@[simp] theorem seriesLinearMap_apply {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    seriesLinearMap A₁₁ A₂₁ A₂₂ x = (A₁₁ *ᵥ x.1, A₂₁ *ᵥ x.1 + A₂₂ *ᵥ x.2) := by
  unfold seriesLinearMap
  simpa using fromBlocks_mulVec_eq A₁₁ 0 A₂₁ A₂₂ x.1 x.2

/-- **Parallel largest control invariant set decomposition** (Section 3.1, `main.tex:325`):
for a decoupled parallel controlled system `x⁺ = (f₁ x₁ u₁, f₂ x₂ u₂)` subject to product
constraints `𝕏₁ ×ˢ 𝕏₂` and `𝕌₁ ×ˢ 𝕌₂`, the largest control invariant set equals the Cartesian
product of the subsystem largest control invariant sets: $R_X = R_{X_1} \times R_{X_2}$. -/
theorem parallel_largestControlInvariantSet_eq_prod {X₁ X₂ U₁ U₂ : Type*}
    (f₁ : X₁ → U₁ → X₁) (f₂ : X₂ → U₂ → X₂)
    (𝕏₁ : Set X₁) (𝕏₂ : Set X₂) (𝕌₁ : Set U₁) (𝕌₂ : Set U₂) :
    largestControlInvariantSet (fun (x : X₁ × X₂) (u : U₁ × U₂) ↦ (f₁ x.1 u.1, f₂ x.2 u.2))
        (𝕏₁ ×ˢ 𝕏₂) (𝕌₁ ×ˢ 𝕌₂) =
      largestControlInvariantSet f₁ 𝕏₁ 𝕌₁ ×ˢ largestControlInvariantSet f₂ 𝕏₂ 𝕌₂ := by
  let f : X₁ × X₂ → U₁ × U₂ → X₁ × X₂ := fun x u ↦ (f₁ x.1 u.1, f₂ x.2 u.2)
  let R := largestControlInvariantSet f (𝕏₁ ×ˢ 𝕏₂) (𝕌₁ ×ˢ 𝕌₂)
  let R₁ := largestControlInvariantSet f₁ 𝕏₁ 𝕌₁
  let R₂ := largestControlInvariantSet f₂ 𝕏₂ 𝕌₂
  apply Set.Subset.antisymm
  · have hR := isControlInvariantSet_largestControlInvariantSet f (𝕏₁ ×ˢ 𝕏₂) (𝕌₁ ×ˢ 𝕌₂)
    have hsub₁ : Prod.fst '' R ⊆ R₁ := by
      refine subset_largestControlInvariantSet ⟨?_, ?_⟩
      · rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
        exact (hR.1 hx).1
      · rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
        obtain ⟨⟨u₁, u₂⟩, ⟨hu₁, _⟩, hstep⟩ := hR.2 (x₁, x₂) hx
        exact ⟨u₁, hu₁, ⟨f (x₁, x₂) (u₁, u₂), hstep, rfl⟩⟩
    have hsub₂ : Prod.snd '' R ⊆ R₂ := by
      refine subset_largestControlInvariantSet ⟨?_, ?_⟩
      · rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
        exact (hR.1 hx).2
      · rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩
        obtain ⟨⟨u₁, u₂⟩, ⟨_, hu₂⟩, hstep⟩ := hR.2 (x₁, x₂) hx
        exact ⟨u₂, hu₂, ⟨f (x₁, x₂) (u₁, u₂), hstep, rfl⟩⟩
    rintro ⟨x₁, x₂⟩ hx
    exact ⟨hsub₁ ⟨(x₁, x₂), hx, rfl⟩, hsub₂ ⟨(x₁, x₂), hx, rfl⟩⟩
  · have hR₁ := isControlInvariantSet_largestControlInvariantSet f₁ 𝕏₁ 𝕌₁
    have hR₂ := isControlInvariantSet_largestControlInvariantSet f₂ 𝕏₂ 𝕌₂
    refine subset_largestControlInvariantSet ⟨Set.prod_mono hR₁.1 hR₂.1, ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    obtain ⟨u₁, hu₁, hstep₁⟩ := hR₁.2 x₁ hx₁
    obtain ⟨u₂, hu₂, hstep₂⟩ := hR₂.2 x₂ hx₂
    exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, ⟨hstep₁, hstep₂⟩⟩

/-- **Assumption 1**: product cell collection
$\mathcal{C} = \mathcal{C}_1 \times \mathcal{C}_2$ associating `(u₁, u₂)` to
`cells₁ u₁ ×ˢ cells₂ u₂`. -/
def prodCells {X₁ X₂ V₁ V₂ : Type*} (cells₁ : V₁ → Set X₁) (cells₂ : V₂ → Set X₂) :
    V₁ × V₂ → Set (X₁ × X₂) :=
  fun p ↦ cells₁ p.1 ×ˢ cells₂ p.2

@[simp] lemma prodCells_apply {X₁ X₂ V₁ V₂ : Type*} (cells₁ : V₁ → Set X₁)
    (cells₂ : V₂ → Set X₂) (p : V₁ × V₂) :
    prodCells cells₁ cells₂ p = cells₁ p.1 ×ˢ cells₂ p.2 := rfl

/-- General product symbolic-image isomorphism: for any decoupled maps `f₁ : X₁ → X₁`,
`f₂ : X₂ → X₂` under product cell quantization `prodCells cells₁ cells₂`, the symbolic image of
`x ↦ (f₁ x.1, f₂ x.2)` equals `G₁.tensorProd G₂`. -/
theorem parallel_symbolicImage_eq_tensorProd_general {X₁ X₂ V₁ V₂ : Type*}
    (f₁ : X₁ → X₁) (f₂ : X₂ → X₂) (cells₁ : V₁ → Set X₁) (cells₂ : V₂ → Set X₂) :
    symbolicImage (fun x : X₁ × X₂ ↦ {(f₁ x.1, f₂ x.2)}) (prodCells cells₁ cells₂) =
      (symbolicImage (fun x₁ ↦ {f₁ x₁}) cells₁).tensorProd
        (symbolicImage (fun x₂ ↦ {f₂ x₂}) cells₂) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [symbolicImage_adj, prodCells_apply, Set.mem_prod, Set.mem_singleton_iff,
    Digraph.tensorProd_adj]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, y, rfl, hy₁, hy₂⟩
    exact ⟨⟨x₁, hx₁, f₁ x₁, rfl, hy₁⟩, ⟨x₂, hx₂, f₂ x₂, rfl, hy₂⟩⟩
  · rintro ⟨⟨x₁, hx₁, y₁, rfl, hy₁⟩, ⟨x₂, hx₂, y₂, rfl, hy₂⟩⟩
    exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, (f₁ x₁, f₂ x₂), rfl, ⟨hy₁, hy₂⟩⟩

/-- **Repaired Proposition 2** (, categorical product):
for the parallel linear system `parallelLinearMap A₁₁ A₂₂` under Assumption 1, the full-system
symbolic image equals `G₁.tensorProd G₂`. -/
theorem parallel_symbolicImage_eq_tensorProd {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂) =
      (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁).tensorProd
        (symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂) := by
  have hfun : (fun x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦ {parallelLinearMap A₁₁ A₂₂ x}) =
      fun x ↦ ({(A₁₁ *ᵥ x.1, A₂₂ *ᵥ x.2)} : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) := by
    funext x; simp [parallelLinearMap_apply]
  rw [hfun]
  exact parallel_symbolicImage_eq_tensorProd_general (A₁₁ *ᵥ ·) (A₂₂ *ᵥ ·) cells₁ cells₂

/-- **Repaired Proposition 2 (non-leaving equality for categorical product)**:
$I^+(G) = I^+(G_1 \times_{\mathrm{cat}} G_2)$. -/
theorem parallel_nonLeavingCells_eq_tensorProd {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    nonLeavingCells
        (symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂)) =
      nonLeavingCells
        ((symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁).tensorProd
          (symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂)) := by
  rw [parallel_symbolicImage_eq_tensorProd]

/-- **Proposition 2 (one-sided inclusion for Cartesian product)**:
$I^+(G) \subseteq I^+(G_1 \square G_2)$ holds for Definition 6 (`Digraph.boxProd`), as proved via
the alternating two-step path `(u₁, u₂) → (u₁, v₂) → (v₁, v₂)`. -/
theorem parallel_nonLeavingCells_subset_boxProd {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    nonLeavingCells
        (symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂)) ⊆
      nonLeavingCells
        ((symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁).boxProd
          (symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂)) := by
  rw [parallel_symbolicImage_eq_tensorProd]
  exact nonLeavingCells_tensorProd_subset_boxProd _ _

/-- **Counterexample to literal Proposition 2 equality** for `Digraph.boxProd` (Definition 6):
for the
disjoint 2D linear system $x_1^+ = 3 x_1$, $x_2^+ = 0$ with $X_1 = [0, 2]$, $X_2 = [-1, 1]$ and
two-cell compact coverings $\mathcal{C}_1 = \{[0, 1], [1, 2]\}$,
$\mathcal{C}_2 = \{[-1, 0], [0, 1]\}$, `(0, 0) ∈ I⁺(G)` (so `I⁺(G)` is nonempty) and
`(1, 0) ∈ I⁺(G₁ □ G₂)`, yet cell `1` (`[1, 2]`) maps into `[3, 6]` outside `[0, 2]` so
`(1, 0) ∉ I⁺(G)` and `I⁺(G) ≠ I⁺(G₁ □ G₂)`. -/
theorem prop2_cartesian_equality_counterexample :
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
    let cells₁ : Fin 2 → Set (Fin 1 → ℝ) :=
      fun i ↦ if i = 0 then {x | 0 ≤ x 0 ∧ x 0 ≤ 1} else {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
    let cells₂ : Fin 2 → Set (Fin 1 → ℝ) :=
      fun i ↦ if i = 0 then {x | -1 ≤ x 0 ∧ x 0 ≤ 0} else {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let G₁ := symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁
    let G₂ := symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂
    let G := symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂)
    (0, 0) ∈ nonLeavingCells G ∧
      (1, 0) ∈ nonLeavingCells (G₁.boxProd G₂) ∧
      (1, 0) ∉ nonLeavingCells G ∧
      nonLeavingCells G ≠ nonLeavingCells (G₁.boxProd G₂) := by
  intro A₁₁ A₂₂ cells₁ cells₂ G₁ G₂ G
  have hloop₁ : G₁.Adj 0 0 := by
    rw [symbolicImage_adj]
    refine ⟨0, ⟨by norm_num, by norm_num⟩, 0, ?_, ⟨by norm_num, by norm_num⟩⟩
    ext i; fin_cases i; simp [A₁₁, Matrix.mulVec]
  have hloop₂ : G₂.Adj 0 0 := by
    rw [symbolicImage_adj]
    refine ⟨0, ⟨by norm_num, by norm_num⟩, 0, ?_, ⟨by norm_num, by norm_num⟩⟩
    ext i; fin_cases i; simp [A₂₂, Matrix.mulVec]
  have hmem₁_0 : (0 : Fin 2) ∈ nonLeavingCells G₁ := ⟨fun _ ↦ 0, rfl, fun _ ↦ hloop₁⟩
  have hmem₂_0 : (0 : Fin 2) ∈ nonLeavingCells G₂ := ⟨fun _ ↦ 0, rfl, fun _ ↦ hloop₂⟩
  have hmem_G : (0, 0) ∈ nonLeavingCells G := by
    rw [parallel_nonLeavingCells_eq_tensorProd]
    exact mem_nonLeavingCells_tensorProd.mpr ⟨hmem₁_0, hmem₂_0⟩
  have hmem_box : (1, 0) ∈ nonLeavingCells (G₁.boxProd G₂) :=
    mem_nonLeavingCells_boxProd.mpr (.inr hmem₂_0)
  have hnot_mem_G : (1, 0) ∉ nonLeavingCells G := by
    intro hmem
    rw [parallel_nonLeavingCells_eq_tensorProd] at hmem
    obtain ⟨γ, h0, hstep⟩ := hmem
    have hadj₁ : G₁.Adj (γ 0).1 (γ 1).1 := (hstep 0).1
    have heq0 : (γ 0).1 = 1 := congrArg Prod.fst h0
    rw [heq0, symbolicImage_adj] at hadj₁
    obtain ⟨x₁, hx₁, y, rfl, hy⟩ := hadj₁
    have hx₁_lo : 1 ≤ x₁ 0 := (by simpa [cells₁] using hx₁ : 1 ≤ x₁ 0 ∧ x₁ 0 ≤ 2).1
    have hmul : (A₁₁ *ᵥ x₁) 0 = 3 * x₁ 0 := by simp [A₁₁, Matrix.mulVec, dotProduct]
    by_cases hγ1 : (γ 1).1 = 0
    · have hy_hi : (A₁₁ *ᵥ x₁) 0 ≤ 1 :=
        (by simpa [cells₁, hγ1] using hy : 0 ≤ (A₁₁ *ᵥ x₁) 0 ∧ (A₁₁ *ᵥ x₁) 0 ≤ 1).2
      linarith
    · have hy_hi : (A₁₁ *ᵥ x₁) 0 ≤ 2 :=
        (by simpa [cells₁, hγ1] using hy : 1 ≤ (A₁₁ *ᵥ x₁) 0 ∧ (A₁₁ *ᵥ x₁) 0 ≤ 2).2
      linarith
  refine ⟨hmem_G, hmem_box, hnot_mem_G, fun hEq ↦ hnot_mem_G (hEq ▸ hmem_box)⟩

/-- **Theorem 1** (, vertex-level):
for the parallel linear system `parallelLinearMap A₁₁ A₂₂` under Assumption 1,
$I^+(G) = I^+(G_1) \times I^+(G_2)$. -/
theorem parallel_nonLeavingCells_eq_prod {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    nonLeavingCells
        (symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂)) =
      nonLeavingCells (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) ×ˢ
        nonLeavingCells (symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂) := by
  rw [parallel_symbolicImage_eq_tensorProd]
  ext p
  exact mem_nonLeavingCells_tensorProd

/-- **Theorem 1** (, state-space union):
the non-leaving region of the full parallel system equals the Cartesian product of the subsystem
non-leaving regions. -/
theorem parallel_nonLeavingSet_eq_prod {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    nonLeavingSet
        (symbolicImage (fun x ↦ {parallelLinearMap A₁₁ A₂₂ x}) (prodCells cells₁ cells₂))
        (prodCells cells₁ cells₂) =
      nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁ ×ˢ
        nonLeavingSet (symbolicImage (fun x₂ ↦ {A₂₂ *ᵥ x₂}) cells₂) cells₂ := by
  ext ⟨x₁, x₂⟩
  simp only [mem_nonLeavingSet_iff, parallel_nonLeavingCells_eq_prod, Set.mem_prod,
    prodCells_apply, Prod.exists]
  constructor
  · rintro ⟨v₁, v₂, ⟨hv₁, hv₂⟩, hx₁, hx₂⟩
    exact ⟨⟨v₁, hv₁, hx₁⟩, ⟨v₂, hv₂, hx₂⟩⟩
  · rintro ⟨⟨v₁, hv₁, hx₁⟩, ⟨v₂, hv₂, hx₂⟩⟩
    exact ⟨v₁, v₂, ⟨hv₁, hv₂⟩, hx₁, hx₂⟩

/-- Set-valued transition map for subsystem `S₂` of a series/cascade linear system when the
missing upstream state `x̃₁` ranges over `X₁_tilde`. -/
def seriesSub2Map {n₁ n₂ : ℕ}
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (X₁_tilde : Set (Fin n₁ → ℝ)) (x₂ : Fin n₂ → ℝ) : Set (Fin n₂ → ℝ) :=
  {y₂ | ∃ x₁_tilde ∈ X₁_tilde, y₂ = A₂₂ *ᵥ x₂ + A₂₁ *ᵥ x₁_tilde}

@[simp] lemma mem_seriesSub2Map_iff {n₁ n₂ : ℕ}
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (X₁_tilde : Set (Fin n₁ → ℝ)) (x₂ y₂ : Fin n₂ → ℝ) :
    y₂ ∈ seriesSub2Map A₂₁ A₂₂ X₁_tilde x₂ ↔
      ∃ x₁_tilde ∈ X₁_tilde, y₂ = A₂₂ *ᵥ x₂ + A₂₁ *ᵥ x₁_tilde := .rfl

/-- **Theorem 2** (, vertex-level):
for the coupled cascade linear system `seriesLinearMap A₁₁ A₂₁ A₂₂` under Assumption 1, if the
missing-state input set `X₁_tilde` used for `G₂` contains `nonLeavingSet G₁ cells₁` (for example
`X₁_tilde = nonLeavingSet G₁ cells₁` or `X₁_tilde = ⋃ i, cells₁ i`), then
$I^+(G) \subseteq I^+(G_1) \times I^+(G_2)$. -/
theorem series_nonLeavingCells_subset_prod {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ))
    {X₁_tilde : Set (Fin n₁ → ℝ)}
    (hX₁ : nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁ ⊆ X₁_tilde) :
    nonLeavingCells
        (symbolicImage (fun x ↦ {seriesLinearMap A₁₁ A₂₁ A₂₂ x}) (prodCells cells₁ cells₂)) ⊆
      nonLeavingCells (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) ×ˢ
        nonLeavingCells (symbolicImage (seriesSub2Map A₂₁ A₂₂ X₁_tilde) cells₂) := by
  let G₁ := symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁
  let G₂ := symbolicImage (seriesSub2Map A₂₁ A₂₂ X₁_tilde) cells₂
  rintro ⟨u₁, u₂⟩ ⟨γ, h0, hstep⟩
  have hG₁ : ∀ k, G₁.Adj (γ k).1 (γ (k + 1)).1 := by
    intro k
    have hk := hstep k
    rw [symbolicImage_adj] at hk ⊢
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, y, rfl, hy₁, _⟩ := hk
    refine ⟨x₁, hx₁, A₁₁ *ᵥ x₁, rfl, ?_⟩
    simpa [seriesLinearMap_apply] using hy₁
  have hmem₁ : ∀ k, (γ k).1 ∈ nonLeavingCells G₁ := fun k ↦
    ⟨fun m ↦ (γ (k + m)).1, rfl, fun m ↦ hG₁ (k + m)⟩
  have hG₂ : ∀ k, G₂.Adj (γ k).2 (γ (k + 1)).2 := by
    intro k
    have hk := hstep k
    rw [symbolicImage_adj] at hk ⊢
    obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, y, rfl, _, hy₂⟩ := hk
    have hx₁_tilde : x₁ ∈ X₁_tilde := hX₁ (mem_nonLeavingSet_iff.mpr ⟨(γ k).1, hmem₁ k, hx₁⟩)
    refine ⟨x₂, hx₂, A₂₂ *ᵥ x₂ + A₂₁ *ᵥ x₁, ⟨x₁, hx₁_tilde, rfl⟩, ?_⟩
    simpa [seriesLinearMap_apply, add_comm] using hy₂
  exact ⟨⟨fun k ↦ (γ k).1, congrArg Prod.fst h0, hG₁⟩,
    ⟨fun k ↦ (γ k).2, congrArg Prod.snd h0, hG₂⟩⟩

/-- **Theorem 2 (exact $\tilde{X}_1 = I^+(G_1)$ specialization)**
(, `main.tex:348--356`): specialization of
`series_nonLeavingCells_subset_prod` with `X₁_tilde := nonLeavingSet G₁ cells₁` and zero extra
hypotheses. -/
theorem series_nonLeavingCells_subset_prod_exact {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ)) :
    nonLeavingCells
        (symbolicImage (fun x ↦ {seriesLinearMap A₁₁ A₂₁ A₂₂ x}) (prodCells cells₁ cells₂)) ⊆
      nonLeavingCells (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) ×ˢ
        nonLeavingCells
          (symbolicImage
            (seriesSub2Map A₂₁ A₂₂
              (nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁))
            cells₂) :=
  series_nonLeavingCells_subset_prod A₁₁ A₂₁ A₂₂ cells₁ cells₂ Set.Subset.rfl

/-- **Theorem 2** (, state-space union):
under the hypotheses of `series_nonLeavingCells_subset_prod`, the non-leaving state region of the
cascade system is contained in the Cartesian product of the subsystem non-leaving regions. -/
theorem series_nonLeavingSet_subset_prod {n₁ n₂ : ℕ} {V₁ V₂ : Type*}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (cells₁ : V₁ → Set (Fin n₁ → ℝ)) (cells₂ : V₂ → Set (Fin n₂ → ℝ))
    {X₁_tilde : Set (Fin n₁ → ℝ)}
    (hX₁ : nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁ ⊆ X₁_tilde) :
    nonLeavingSet
        (symbolicImage (fun x ↦ {seriesLinearMap A₁₁ A₂₁ A₂₂ x}) (prodCells cells₁ cells₂))
        (prodCells cells₁ cells₂) ⊆
      nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁ ×ˢ
        nonLeavingSet (symbolicImage (seriesSub2Map A₂₁ A₂₂ X₁_tilde) cells₂) cells₂ := by
  rintro ⟨x₁, x₂⟩ hx
  rw [mem_nonLeavingSet_iff] at hx
  obtain ⟨⟨u₁, u₂⟩, hu, hx₁, hx₂⟩ := hx
  have hsub := series_nonLeavingCells_subset_prod A₁₁ A₂₁ A₂₂ cells₁ cells₂ hX₁ hu
  exact ⟨mem_nonLeavingSet_iff.mpr ⟨u₁, hsub.1, hx₁⟩,
    mem_nonLeavingSet_iff.mpr ⟨u₂, hsub.2, hx₂⟩⟩

private def discreteCounterexampleCells₁ : Fin 2 → Set (Fin 1 → ℝ) :=
  fun i ↦ if i = 0 then {fun _ ↦ 1} else {fun _ ↦ -1}

private def discreteCounterexampleCells₂ : Fin 2 → Set (Fin 1 → ℝ) :=
  fun i ↦ if i = 0 then {fun _ ↦ 0} else {fun _ ↦ 1}

private lemma discreteCounterexample_nonLeavingCells :
    let G₁ :=
      symbolicImage (fun x₁ ↦ {(1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x₁})
        discreteCounterexampleCells₁
    let G₂ := symbolicImage
      (seriesSub2Map (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (nonLeavingSet G₁ discreteCounterexampleCells₁))
      discreteCounterexampleCells₂
    let G := symbolicImage
      (fun x ↦ {seriesLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 x})
      (prodCells discreteCounterexampleCells₁ discreteCounterexampleCells₂)
    (0, 1) ∈ nonLeavingCells G₁ ×ˢ nonLeavingCells G₂ ∧
      (0, 1) ∉ nonLeavingCells G := by
  intro G₁ G₂ G
  have hx₁0 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ discreteCounterexampleCells₁ 0 := by
    simp [discreteCounterexampleCells₁]
  have hx₁1 : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ discreteCounterexampleCells₁ 1 := by
    simp [discreteCounterexampleCells₁]
  have hloop0 : G₁.Adj 0 0 := by
    rw [symbolicImage_adj]
    refine ⟨_, hx₁0, _, rfl, ?_⟩
    simpa using hx₁0
  have hloop1 : G₁.Adj 1 1 := by
    rw [symbolicImage_adj]
    refine ⟨_, hx₁1, _, rfl, ?_⟩
    simpa using hx₁1
  have hmem1_0 : (0 : Fin 2) ∈ nonLeavingCells G₁ := ⟨fun _ ↦ 0, rfl, fun _ ↦ hloop0⟩
  have hmem1_1 : (1 : Fin 2) ∈ nonLeavingCells G₁ := ⟨fun _ ↦ 1, rfl, fun _ ↦ hloop1⟩
  have hx_pos : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ nonLeavingSet G₁ discreteCounterexampleCells₁ :=
    mem_nonLeavingSet_iff.mpr ⟨0, hmem1_0, hx₁0⟩
  have hx_neg : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ nonLeavingSet G₁ discreteCounterexampleCells₁ :=
    mem_nonLeavingSet_iff.mpr ⟨1, hmem1_1, hx₁1⟩
  have h2_01 : G₂.Adj 0 1 := by
    rw [symbolicImage_adj]
    refine ⟨fun _ ↦ 0, by simp [discreteCounterexampleCells₂], fun _ ↦ 1, ⟨_, hx_pos, ?_⟩,
      by simp [discreteCounterexampleCells₂]⟩
    ext i; fin_cases i; simp
  have h2_10 : G₂.Adj 1 0 := by
    rw [symbolicImage_adj]
    refine ⟨fun _ ↦ 1, by simp [discreteCounterexampleCells₂], fun _ ↦ 0, ⟨_, hx_neg, ?_⟩,
      by simp [discreteCounterexampleCells₂]⟩
    ext i; fin_cases i; simp
  have hmem2_1 : (1 : Fin 2) ∈ nonLeavingCells G₂ := by
    refine ⟨fun k ↦ if k % 2 = 0 then 1 else 0, rfl, fun k ↦ ?_⟩
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, hk1, ↓reduceIte]
      exact h2_10
    · have hk0 : k % 2 ≠ 0 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk0, hk1, ↓reduceIte]
      exact h2_01
  refine ⟨⟨hmem1_0, hmem2_1⟩, ?_⟩
  rintro ⟨γ, h0, hstep⟩
  have hadj0 := hstep 0
  rw [symbolicImage_adj] at hadj0
  obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, y, rfl, _, hy₂⟩ := hadj0
  have hγ0 : γ 0 = (0, 1) := h0
  rw [hγ0] at hx₁ hx₂
  have hx₁_eq : x₁ = fun _ ↦ 1 := by simpa [discreteCounterexampleCells₁] using hx₁
  have hx₂_eq : x₂ = fun _ ↦ 1 := by simpa [discreteCounterexampleCells₂] using hx₂
  have hy₂_val :
      (seriesLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (x₁, x₂)).2 0 = 2 := by
    simp only [seriesLinearMap_apply, Matrix.one_mulVec, Pi.add_apply]
    rw [congrFun hx₁_eq 0, congrFun hx₂_eq 0]
    norm_num
  have hy_mem := hy₂
  dsimp only [discreteCounterexampleCells₂] at hy_mem
  split_ifs at hy_mem
  · have h0' := congrFun hy_mem 0
    rw [hy₂_val] at h0'
    norm_num at h0'
  · have h0' := congrFun hy_mem 0
    rw [hy₂_val] at h0'
    norm_num at h0'

/-- **Strictness of Theorem 2**: the reverse inclusion $I^+(G_1) \times I^+(G_2) \subseteq I^+(G)$
does not hold in general. Witnessed on $x_1^+ = x_1$, $x_2^+ = x_2 + x_1$ with
$\mathcal{C}_1 = \{\{1\}, \{-1\}\}$, $\mathcal{C}_2 = \{\{0\}, \{1\}\}$, and
$\tilde{X}_1 = \{1, -1\} = I^+(G_1)$, where `(0, 1) ∈ I⁺(G₁) × I⁺(G₂)` yet `(0, 1) ∉ I⁺(G)`
(indeed `I⁺(G) = ∅`). -/
theorem series_prod_not_subset_nonLeavingCells_witness :
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cells₁ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 1} else {fun _ ↦ -1}
    let cells₂ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 0} else {fun _ ↦ 1}
    let X₁_tilde : Set (Fin 1 → ℝ) :=
      nonLeavingSet (symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁) cells₁
    let G₁ := symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁
    let G₂ := symbolicImage (seriesSub2Map A₂₁ A₂₂ X₁_tilde) cells₂
    let G := symbolicImage (fun x ↦ {seriesLinearMap A₁₁ A₂₁ A₂₂ x}) (prodCells cells₁ cells₂)
    (0, 1) ∈ nonLeavingCells G₁ ×ˢ nonLeavingCells G₂ ∧
      (0, 1) ∉ nonLeavingCells G :=
  discreteCounterexample_nonLeavingCells

/-- **Counterexample to the intermediate claim $I^+(G) = I^+(G_1 \times_{\mathrm{cat}} G_2)$
in the prose proof of Theorem 2** (, `main.tex:361`):
for the coupled series witness of `series_prod_not_subset_nonLeavingCells_witness`,
$I^+(G_1 \times_{\mathrm{cat}} G_2) = I^+(G_1) \times I^+(G_2)$ contains `(0, 1)` whereas
$I^+(G)$ does not, so `nonLeavingCells G ≠ nonLeavingCells (G₁.tensorProd G₂)`. -/
theorem thm2_proof_tensor_equality_counterexample :
    let cells₁ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 1} else {fun _ ↦ -1}
    let cells₂ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 0} else {fun _ ↦ 1}
    let G₁ := symbolicImage (fun x₁ ↦ {(1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x₁}) cells₁
    let G₂ := symbolicImage
      (seriesSub2Map (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (nonLeavingSet G₁ cells₁)) cells₂
    let G := symbolicImage
      (fun x ↦ {seriesLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 x}) (prodCells cells₁ cells₂)
    nonLeavingCells G ≠ nonLeavingCells (G₁.tensorProd G₂) := by
  intro cells₁ cells₂ G₁ G₂ G hEq
  obtain ⟨hmem_prod, hnot_mem_G⟩ := discreteCounterexample_nonLeavingCells
  exact hnot_mem_G (hEq ▸ mem_nonLeavingCells_tensorProd.mpr hmem_prod)

/-- **Counterexample to the Cartesian-product equality $I^+(G) = I^+(G_1 \square G_2)$
in the prose proof of Theorem 2** (, `main.tex:361`):
on the same coupled series witness, `(0, 1) ∈ I⁺(G₁ □ G₂)` while `(0, 1) ∉ I⁺(G)`, so
`nonLeavingCells G ≠ nonLeavingCells (G₁.boxProd G₂)`. -/
theorem thm2_proof_box_equality_counterexample :
    let cells₁ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 1} else {fun _ ↦ -1}
    let cells₂ : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {fun _ ↦ 0} else {fun _ ↦ 1}
    let G₁ := symbolicImage (fun x₁ ↦ {(1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x₁}) cells₁
    let G₂ := symbolicImage
      (seriesSub2Map (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (nonLeavingSet G₁ cells₁)) cells₂
    let G := symbolicImage
      (fun x ↦ {seriesLinearMap (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 x}) (prodCells cells₁ cells₂)
    nonLeavingCells G ≠ nonLeavingCells (G₁.boxProd G₂) := by
  intro cells₁ cells₂ G₁ G₂ G hEq
  obtain ⟨hmem_prod, hnot_mem_G⟩ := discreteCounterexample_nonLeavingCells
  exact hnot_mem_G (hEq ▸ mem_nonLeavingCells_boxProd.mpr (.inl hmem_prod.1))

/-- **Non-vacuity witness for Theorem 2 (`series_nonLeavingCells_subset_prod`)**:
for the coupled cascade system $x_1^+ = x_1$, $x_2^+ = x_1 + x_2$ with two-cell compact box
coverings $\mathcal{C}_1 = \mathcal{C}_2 = \{[-1, 0], [0, 1]\}$ and $\tilde{X}_1 = I^+(G_1)$,
`(0, 0) ∈ nonLeavingCells G` (so `nonLeavingCells G` is nonempty) and
`series_nonLeavingCells_subset_prod` holds nontrivially. -/
theorem series_nonLeavingCells_nonVacuity_witness :
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cells₁ : Fin 2 → Set (Fin 1 → ℝ) :=
      fun i ↦ if i = 0 then {x | -1 ≤ x 0 ∧ x 0 ≤ 0} else {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let cells₂ : Fin 2 → Set (Fin 1 → ℝ) :=
      fun i ↦ if i = 0 then {x | -1 ≤ x 0 ∧ x 0 ≤ 0} else {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let G₁ := symbolicImage (fun x₁ ↦ {A₁₁ *ᵥ x₁}) cells₁
    let X₁_tilde : Set (Fin 1 → ℝ) := nonLeavingSet G₁ cells₁
    let G₂ := symbolicImage (seriesSub2Map A₂₁ A₂₂ X₁_tilde) cells₂
    let G := symbolicImage (fun x ↦ {seriesLinearMap A₁₁ A₂₁ A₂₂ x}) (prodCells cells₁ cells₂)
    nonLeavingSet G₁ cells₁ ⊆ X₁_tilde ∧
      (0, 0) ∈ nonLeavingCells G ∧
      (nonLeavingCells G).Nonempty ∧
      nonLeavingCells G ⊆ nonLeavingCells G₁ ×ˢ nonLeavingCells G₂ := by
  intro A₁₁ A₂₁ A₂₂ cells₁ cells₂ G₁ X₁_tilde G₂ G
  have hsub : nonLeavingSet G₁ cells₁ ⊆ X₁_tilde := Set.Subset.rfl
  have hloop : G.Adj (0, 0) (0, 0) := by
    rw [symbolicImage_adj]
    refine ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, (0, 0), ?_,
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    ext i
    · simp [seriesLinearMap_apply]
    · simp [seriesLinearMap_apply]
  have hmem : (0, 0) ∈ nonLeavingCells G := ⟨fun _ ↦ (0, 0), rfl, fun _ ↦ hloop⟩
  exact ⟨hsub, hmem, ⟨(0, 0), hmem⟩,
    series_nonLeavingCells_subset_prod A₁₁ A₂₁ A₂₂ cells₁ cells₂ hsub⟩

/-- **Conservative robust control invariant set inner approximation for cascade systems**
(Section 3.1, `main.tex:396`): treating the upstream state $x_1 \in R_{X_1}$ as an uncertain
disturbance in subsystem 2 yields a conservative inner approximation
$R_{X_1} \times R_{X_2}^{\mathrm{rob}} \subseteq R_X$ of the full cascade system's largest control
invariant set. -/
theorem series_prod_robust_subset_largestControlInvariantSet {X₁ X₂ U₁ U₂ : Type*}
    (f₁ : X₁ → U₁ → X₁) (f₂ : X₂ → U₂ → X₁ → X₂)
    (𝕏₁ : Set X₁) (𝕏₂ : Set X₂) (𝕌₁ : Set U₁) (𝕌₂ : Set U₂) :
    largestControlInvariantSet f₁ 𝕏₁ 𝕌₁ ×ˢ
      largestRobustControlInvariantSet f₂ 𝕏₂ 𝕌₂ (largestControlInvariantSet f₁ 𝕏₁ 𝕌₁) ⊆
      largestControlInvariantSet
        (fun (x : X₁ × X₂) (u : U₁ × U₂) ↦ (f₁ x.1 u.1, f₂ x.2 u.2 x.1))
        (𝕏₁ ×ˢ 𝕏₂) (𝕌₁ ×ˢ 𝕌₂) := by
  let R₁ := largestControlInvariantSet f₁ 𝕏₁ 𝕌₁
  let R₂ := largestRobustControlInvariantSet f₂ 𝕏₂ 𝕌₂ R₁
  have hR₁ := isControlInvariantSet_largestControlInvariantSet f₁ 𝕏₁ 𝕌₁
  have hR₂ := (isGreatest_largestRobustControlInvariantSet f₂ 𝕏₂ 𝕌₂ R₁).1
  refine subset_largestControlInvariantSet ⟨Set.prod_mono hR₁.1 hR₂.1, ?_⟩
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  obtain ⟨u₁, hu₁, hstep₁⟩ := hR₁.2 x₁ hx₁
  obtain ⟨u₂, hu₂, hstep₂⟩ := hR₂.2 x₂ hx₂
  exact ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, ⟨hstep₁, hstep₂ x₁ hx₁⟩⟩

end ParallelAndSeriesSystems

section OverlappingDecomposition

/-- **3-block cascade linear system**:
$x_1^+ = A_{11} x_1$, $x_2^+ = A_{21} x_1 + A_{22} x_2$, $x_3^+ = A_{32} x_2 + A_{33} x_3$. -/
def series3DLinearMap {n₁ n₂ n₃ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (A₃₂ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₃₃ : Matrix (Fin n₃) (Fin n₃) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ)) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ) :=
  (A₁₁ *ᵥ x.1, (A₂₁ *ᵥ x.1 + A₂₂ *ᵥ x.2.1, A₃₂ *ᵥ x.2.1 + A₃₃ *ᵥ x.2.2))

/-- Overlapping state expansion lift:
$(x_1, x_2, x_3) \mapsto ((x_1, x_2), (x_2, x_3)) \in \mathbb{R}^{n_1 + n_2} \times
\mathbb{R}^{n_2 + n_3}$ duplicating the shared state `x₂`. -/
def overlapLift {X₁ X₂ X₃ : Type*} (x : X₁ × X₂ × X₃) : (X₁ × X₂) × (X₂ × X₃) :=
  ((x.1, x.2.1), (x.2.1, x.2.2))

@[simp] lemma overlapLift_apply {X₁ X₂ X₃ : Type*} (x : X₁ × X₂ × X₃) :
    overlapLift x = ((x.1, x.2.1), (x.2.1, x.2.2)) := rfl

/-- Expanded 4-block cascade linear map decomposed into overlapping
subsystems `S₁` on `(x₁, x₂)` and `S₂` on `(x₂, x₃)` with missing-state coupling `A₂₁ x₁`. -/
def expandedSeriesLinearMap {n₁ n₂ n₃ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (A₃₂ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₃₃ : Matrix (Fin n₃) (Fin n₃) ℝ)
    (z : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ((Fin n₂ → ℝ) × (Fin n₃ → ℝ))) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ((Fin n₂ → ℝ) × (Fin n₃ → ℝ)) :=
  ((A₁₁ *ᵥ z.1.1, A₂₁ *ᵥ z.1.1 + A₂₂ *ᵥ z.1.2),
    (A₂₁ *ᵥ z.1.1 + A₂₂ *ᵥ z.2.1, A₃₂ *ᵥ z.2.1 + A₃₃ *ᵥ z.2.2))

/-- Semiconjugacy between the original 3-block cascade system and its overlapping expansion:
lifting and stepping commutes with stepping and lifting. -/
theorem expandedSeriesLinearMap_overlapLift {n₁ n₂ n₃ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (A₃₂ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₃₃ : Matrix (Fin n₃) (Fin n₃) ℝ)
    (x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ)) :
    expandedSeriesLinearMap A₁₁ A₂₁ A₂₂ A₃₂ A₃₃ (overlapLift x) =
      overlapLift (series3DLinearMap A₁₁ A₂₁ A₂₂ A₃₂ A₃₃ x) := rfl

/-- The overlapping diagonal subspace `{z | z.1.2 = z.2.1}` is forward invariant under
`expandedSeriesLinearMap`. -/
theorem expandedSeriesLinearMap_preserves_overlap {n₁ n₂ n₃ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (A₃₂ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₃₃ : Matrix (Fin n₃) (Fin n₃) ℝ)
    {z : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × ((Fin n₂ → ℝ) × (Fin n₃ → ℝ))}
    (h : z.1.2 = z.2.1) :
    (expandedSeriesLinearMap A₁₁ A₂₁ A₂₂ A₃₂ A₃₃ z).1.2 =
      (expandedSeriesLinearMap A₁₁ A₂₁ A₂₂ A₃₂ A₃₃ z).2.1 := by
  simp [expandedSeriesLinearMap, h]

end OverlappingDecomposition

end Papers.arxiv_2205_05622
