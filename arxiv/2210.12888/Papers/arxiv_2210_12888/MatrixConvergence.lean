module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.MixedAdjMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Mixed Matrix Graphs, Convergence, and Lagrangian Bounds

This module formalizes exact degrees and weighted edge counts of mixed matrix graphs, maximal
matrix graphs, asymptotic density limits, Zykov symmetrization, convergence of normalized
maximizing allocations to unique strictly positive optimal vectors, eventual balanced-blowup
containment, and Lagrangian off-diagonal lower bounds from Section 4.1 and Appendix A.1 of Mani
and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under standard Lean axioms:

1. **Exact degrees, weighted edge counts, maximal allocations, and Zykov symmetrization**:
   `undirDegree_matrixGraph`, `dirDegree_matrixGraph`, `weightedDegree_matrixGraph`,
   `weightedEdgeCount_matrixGraph`, quadratic-form sandwich inequalities, maximal allocations
   `IsMaxVec`, `maxWeightedEdgeCount`, `maxVec`, `maxMatrixGraph`, asymptotic density limits
   (`tendsto_weightedEdgeCount_maxMatrixGraph_div_sq`, `tendsto_weightedDensity_maxMatrixGraph`),
   and Zykov symmetrization (`abs_weightedDegree_sub_le_of_isMaxVec`).
2. **Convergence to optimal vectors, balanced-blowup containment, and Lagrangian bounds**:
   strict positivity and stationarity of simplex maximizers for condensed matrices, uniqueness
   and convergence of `(1 / n) • x n` to `optVec`, eventual balanced-blowup containment
   (`eventually_matrixGraph_const_isContained_maxMatrixGraph`), and Lagrangian off-diagonal
   inequalities (`avg_diag_lt_symWeightedMat`, `diag_lt_symWeightedMat_of_eq`,
   `pos_sum_entries_of_diag_zero`).

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888.MixedAdjMatrix`:

- `MixedAdjMatrix.undirDegree_matrixGraph`, `MixedAdjMatrix.dirDegree_matrixGraph`,
  `MixedAdjMatrix.weightedDegree_matrixGraph`, `MixedAdjMatrix.weightedEdgeCount_matrixGraph`,
  `MixedAdjMatrix.IsMaxVec`, `MixedAdjMatrix.maxWeightedEdgeCount`, `MixedAdjMatrix.maxVec`,
  `MixedAdjMatrix.maxMatrixGraph`
- `MixedAdjMatrix.tendsto_weightedEdgeCount_div_sq_of_isMaxVec`,
  `MixedAdjMatrix.tendsto_weightedEdgeCount_maxMatrixGraph_div_sq`,
  `MixedAdjMatrix.tendsto_weightedDensity_maxMatrixGraph`,
  `MixedAdjMatrix.abs_weightedDegree_sub_le_of_isMaxVec`,
  `MixedAdjMatrix.abs_weightedDegree_sub_le_maxMatrixGraph`
- `MixedAdjMatrix.optVec`, `MixedAdjMatrix.symWeightedMat_mulVec_of_quadForm_eq_density`,
  `MixedAdjMatrix.eq_of_symWeightedMat_mulVec`,
  `MixedAdjMatrix.symWeightedMat_mulVec_of_mapClusterPt`, `MixedAdjMatrix.tendsto_div_optVec`,
  `MixedAdjMatrix.eventually_matrixGraph_const_isContained_maxMatrixGraph`,
  `MixedAdjMatrix.avg_diag_lt_symWeightedMat`, `MixedAdjMatrix.diag_lt_symWeightedMat_of_eq`,
  `MixedAdjMatrix.pos_sum_entries_of_diag_zero`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{lem.convergence}`, `\label{def.opt-vec}`: `optVec`, `optVec_pos`, `tendsto_div_optVec`,
    `symWeightedMat_mulVec_optVec`, `eq_optVec_of_symWeightedMat_mulVec`,
    `eq_optVec_of_quadForm_eq_density`.
  - `\label{prop.matrix-uau}`: `weightedEdgeCount_matrixGraph`,
    `weightedEdgeCount_matrixGraph_ge`, `weightedEdgeCount_matrixGraph_le`.
  - `\label{def.max-mat}`, `\label{prop.fin_inf_eq}`: `IsMaxVec`, `maxWeightedEdgeCount`,
    `maxVec`, `maxMatrixGraph`, `tendsto_weightedEdgeCount_div_sq_of_isMaxVec`,
    `tendsto_weightedEdgeCount_maxMatrixGraph_div_sq`, `tendsto_weightedDensity_maxMatrixGraph`.
  - `\label{prop.mat-zykov}`: `abs_weightedDegree_sub_le_of_isMaxVec`,
    `abs_weightedDegree_sub_le_maxMatrixGraph`.
  - `\label{claim.convergence1}`–`\label{claim.convergence3}`:
    `symWeightedMat_mulVec_of_quadForm_eq_density`, `pos_of_symWeightedMat_mulVec`,
    `eq_of_symWeightedMat_mulVec`, `symWeightedMat_mulVec_of_mapClusterPt`.
  - `\label{prop.mat-blowup}`: `eventually_matrixGraph_const_isContained_of_isMaxVec`,
    `eventually_matrixGraph_const_isContained_maxMatrixGraph`.
  - `\label{prop.lagrangians}`: `avg_diag_lt_symWeightedMat`, `diag_lt_symWeightedMat_of_eq`,
    `pos_sum_entries_of_diag_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph Topology

namespace MixedAdjMatrix

section PerturbationHelpers
variable {r s : ℕ}

private lemma sum_single_sub_single (i j : Fin r) :
    ∑ k : Fin r, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin r → ℝ) k = 0 := by
  simp [Finset.sum_sub_distrib, Pi.single_apply]

private lemma dotProduct_single_sub_single (w : Fin r → ℝ) (i j : Fin r) :
    dotProduct (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) w = w i - w j := by
  simp [dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

private lemma quadForm_single_sub_single (A : MixedAdjMatrix r) (ρ : ℝ) (i j : Fin r) :
    A.quadForm ρ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) =
      (A.U i i : ℝ) - 2 * A.symWeightedMat ρ i j + (A.U j j : ℝ) := by
  rw [quadForm_eq_symWeightedMat, dotProduct_single_sub_single]
  have hmv : ∀ a : Fin r, (A.symWeightedMat ρ *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) a =
      A.symWeightedMat ρ a i - A.symWeightedMat ρ a j := fun a ↦ by
    simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  rw [hmv i, hmv j, symWeightedMat_diag, symWeightedMat_diag, A.symWeightedMat_symm ρ j i]; ring

private lemma add_smul_single_sub_mem_simplex {y : Fin r → ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hysum : ∑ k, y k = 1) {i j : Fin r} (hij : i ≠ j) {t : ℝ} (hti : -y i ≤ t) (htj : t ≤ y j) :
    (∀ k, 0 ≤ (y + t • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin r → ℝ)) k) ∧
      ∑ k, (y + t • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin r → ℝ)) k = 1 := by
  refine ⟨fun k ↦ ?_, by simp [Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hysum]⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases hki : k = i
  · rw [hki]; simp [hij]; linarith
  · by_cases hkj : k = j
    · rw [hkj]; simp [Ne.symm hij]; linarith
    · simp [hki, hkj, hy0 k]

private lemma sum_extend_zero (f : Fin s ↪ Fin r) (y : Fin s → ℝ) :
    ∑ j : Fin r, Function.extend f y 0 j = ∑ i : Fin s, y i := by
  classical
  have hsupp : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      j ∉ Finset.univ.map f → Function.extend f y 0 j = 0 := fun j _ hj ↦
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ f.injective.extend_apply y 0 i

end PerturbationHelpers

section DegreesAndMaximal
variable {r : ℕ}

/-- Exact undirected degree of a vertex `u` in `A.matrixGraph x`. -/
theorem undirDegree_matrixGraph (A : MixedAdjMatrix r) (x : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (x i)) :
    ((A.matrixGraph x).undirDegree u : ℝ) =
      (∑ j : Fin r, (A.U u.1 j : ℝ) * (x j : ℝ)) - (A.U u.1 u.1 : ℝ) := by
  classical
  rw [undirDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (A.matrixGraph x).undir.neighborFinset u =
      Finset.univ.filter (fun v ↦ (A.matrixGraph x).undir.Adj u v) := by ext v; simp
  rw [hnb, Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma]
  have hinner : ∀ j : Fin r,
      (∑ b : Fin (x j), ((if (A.matrixGraph x).undir.Adj u ⟨j, b⟩ then 1 else 0 : ℕ) : ℝ)) =
        (A.U u.1 j : ℝ) * (x j : ℝ) - if j = u.1 then (A.U u.1 u.1 : ℝ) else 0 := fun j ↦ by
    rcases A.U_mem u.1 j with hU | hU
    · have h0 : ∀ b : Fin (x j), ¬ (A.matrixGraph x).undir.Adj u ⟨j, b⟩ := fun b h ↦ by
        simp only [matrixGraph_undir_adj] at h; omega
      simp only [h0, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero, hU, zero_mul]
      split_ifs with hj <;> [subst hj; skip] <;> simp [hU]
    · by_cases hj : j = u.1
      · subst hj
        have hsum : (∑ b : Fin (x u.1),
            ((if (A.matrixGraph x).undir.Adj u ⟨u.1, b⟩ then 1 else 0 : ℕ) : ℝ)) =
            ∑ b : Fin (x u.1), ((1 : ℝ) - if b = u.2 then 1 else 0) :=
          Finset.sum_congr rfl fun b _ ↦ by
            rcases u with ⟨i, a⟩
            by_cases hba : a = b <;> simp [hba, eq_comm, hU]
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp [hU]
      · have hne : ∀ b : Fin (x j), u ≠ ⟨j, b⟩ := fun b h ↦ hj (congrArg Sigma.fst h).symm
        simp [hne, hU, hj]
  simp_rw [hinner]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp

/-- Exact directed degree of a vertex `u` in `A.matrixGraph x`. -/
theorem dirDegree_matrixGraph (A : MixedAdjMatrix r) (x : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (x i)) :
    ((A.matrixGraph x).dirDegree u : ℝ) =
      ∑ j : Fin r, (((A.D u.1 j : ℝ) + (A.D j u.1 : ℝ)) / 2) * (x j : ℝ) := by
  classical
  have hout : ((A.matrixGraph x).outDegree u : ℝ) =
      ∑ j : Fin r, ((A.D u.1 j : ℝ) / 2) * (x j : ℝ) := by
    rw [outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases A.D_mem u.1 j with hD | hD <;> simp [hD]
  have hin : ((A.matrixGraph x).inDegree u : ℝ) =
      ∑ j : Fin r, ((A.D j u.1 : ℝ) / 2) * (x j : ℝ) := by
    rw [inDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases A.D_mem j u.1 with hD | hD <;> simp [hD]
  rw [dirDegree_def, Nat.cast_add, hout, hin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact `ρ`-weighted degree of a vertex `u` in `A.matrixGraph x`. -/
theorem weightedDegree_matrixGraph (A : MixedAdjMatrix r) (ρ : ℝ) (x : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (x i)) :
    weightedDegree ρ (A.matrixGraph x) u =
      (A.symWeightedMat ρ *ᵥ (fun j ↦ (x j : ℝ))) u.1 - (A.U u.1 u.1 : ℝ) := by
  rw [weightedDegree_def, undirDegree_matrixGraph, dirDegree_matrixGraph, Finset.mul_sum]
  have hsum : (∑ j : Fin r, (A.U u.1 j : ℝ) * (x j : ℝ)) +
      ∑ j : Fin r, ρ * ((((A.D u.1 j : ℝ) + (A.D j u.1 : ℝ)) / 2) * (x j : ℝ)) =
      (A.symWeightedMat ρ *ᵥ (fun j ↦ (x j : ℝ))) u.1 := by
    dsimp only [mulVec, dotProduct]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [symWeightedMat_apply]; ring
  linarith

/-- Exact `ρ`-weighted edge count of `A.matrixGraph x`. -/
theorem weightedEdgeCount_matrixGraph (A : MixedAdjMatrix r) (ρ : ℝ) (x : Fin r → ℕ) :
    weightedEdgeCount ρ (A.matrixGraph x) =
      (1 / 2 : ℝ) * A.quadForm ρ (fun i ↦ (x i : ℝ)) -
        (1 / 2 : ℝ) * ∑ i : Fin r, (A.U i i : ℝ) * (x i : ℝ) := by
  have hhand := sum_weightedDegree ρ (A.matrixGraph x)
  have hsum : ∑ u : Σ i : Fin r, Fin (x i), weightedDegree ρ (A.matrixGraph x) u =
      A.quadForm ρ (fun i ↦ (x i : ℝ)) - ∑ i : Fin r, (A.U i i : ℝ) * (x i : ℝ) := by
    rw [Fintype.sum_sigma]
    simp_rw [weightedDegree_matrixGraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [quadForm_eq_symWeightedMat]; simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Lower bound of the quadratic-form sandwich for `w_ρ(A⟦x⟧)`. -/
theorem weightedEdgeCount_matrixGraph_ge (A : MixedAdjMatrix r) (ρ : ℝ) (x : Fin r → ℕ) :
    (1 / 2 : ℝ) * A.quadForm ρ (fun i ↦ (x i : ℝ)) - (1 / 2 : ℝ) * (∑ i : Fin r, (x i : ℝ)) ≤
      weightedEdgeCount ρ (A.matrixGraph x) := by
  rw [weightedEdgeCount_matrixGraph]
  have hle : ∑ i : Fin r, (A.U i i : ℝ) * (x i : ℝ) ≤ ∑ i : Fin r, (x i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hU : (A.U i i : ℝ) ≤ 1 := by exact_mod_cast A.U_le_one i i
      nlinarith [Nat.cast_nonneg (α := ℝ) (x i)]
  linarith

/-- Upper bound of the quadratic-form sandwich for `w_ρ(A⟦x⟧)`. -/
theorem weightedEdgeCount_matrixGraph_le (A : MixedAdjMatrix r) (ρ : ℝ) (x : Fin r → ℕ) :
    weightedEdgeCount ρ (A.matrixGraph x) ≤ (1 / 2 : ℝ) * A.quadForm ρ (fun i ↦ (x i : ℝ)) := by
  rw [weightedEdgeCount_matrixGraph]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.U i i)) (Nat.cast_nonneg (α := ℝ) (x i))]

/-- Predicate asserting that `x : Fin r → ℕ` maximizes `w_ρ(A⟦x⟧)` over nonnegative integer
allocations summing to `n`. -/
def IsMaxVec (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) (x : Fin r → ℕ) : Prop :=
  (∑ i, x i = n) ∧ ∀ y : Fin r → ℕ, ∑ i, y i = n →
    weightedEdgeCount ρ (A.matrixGraph y) ≤ weightedEdgeCount ρ (A.matrixGraph x)

lemma isMaxVec_def (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) (x : Fin r → ℕ) :
    A.IsMaxVec ρ n x = ((∑ i, x i = n) ∧ ∀ y : Fin r → ℕ, ∑ i, y i = n →
      weightedEdgeCount ρ (A.matrixGraph y) ≤ weightedEdgeCount ρ (A.matrixGraph x)) := rfl

/-- For `0 < r`, every `n : ℕ` admits a maximizing allocation `x : Fin r → ℕ`. -/
theorem exists_isMaxVec (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    ∃ x : Fin r → ℕ, A.IsMaxVec ρ n x := by
  let S : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (n + 1)).filter (fun x ↦ ∑ i, x i = n)
  have hmem : ∀ x : Fin r → ℕ, x ∈ S ↔ ∑ i, x i = n := fun x ↦ by
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum i
    have hle : x i ≤ ∑ j, x j := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S
    (fun y ↦ weightedEdgeCount ρ (A.matrixGraph y)) ⟨Pi.single ⟨0, hr⟩ n, (hmem _).mpr (by simp)⟩
  exact ⟨x, (hmem x).mp hxS, fun y hy ↦ hmax y ((hmem y).mpr hy)⟩

/-- Maximum `ρ`-weighted edge count over all `n`-vertex mixed matrix graphs `A⟦x⟧`. -/
noncomputable def maxWeightedEdgeCount (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x ↦ weightedEdgeCount ρ (A.matrixGraph x)) '' {x : Fin r → ℕ | ∑ i, x i = n})

lemma maxWeightedEdgeCount_def (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    A.maxWeightedEdgeCount ρ n =
      sSup ((fun x ↦ weightedEdgeCount ρ (A.matrixGraph x)) '' {x : Fin r → ℕ | ∑ i, x i = n}) :=
  rfl

/-- Every maximizing vector `x` attains `A.maxWeightedEdgeCount ρ n`. -/
theorem weightedEdgeCount_eq_maxWeightedEdgeCount (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ)
    {x : Fin r → ℕ} (hx : A.IsMaxVec ρ n x) :
    weightedEdgeCount ρ (A.matrixGraph x) = A.maxWeightedEdgeCount ρ n := by
  rw [maxWeightedEdgeCount_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨weightedEdgeCount ρ (A.matrixGraph x), ?_⟩ ⟨x, hx.1, rfl⟩
    rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy
  · refine csSup_le ⟨_, ⟨x, hx.1, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy

/-- Chosen maximizing integer allocation `x^(n)_{ρ, A}` for `A` on `n` vertices. -/
noncomputable def maxVec (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) : Fin r → ℕ := by
  classical exact if h : ∃ x, A.IsMaxVec ρ n x then Classical.choose h else 0

/-- For `0 < r`, `A.maxVec ρ n` satisfies `A.IsMaxVec ρ n`. -/
theorem isMaxVec_maxVec (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    A.IsMaxVec ρ n (A.maxVec ρ n) := by
  classical
  have hex := A.exists_isMaxVec hr ρ n
  simpa [maxVec, hex] using Classical.choose_spec hex

/-- For `0 < r`, the coordinates of `A.maxVec ρ n` sum to `n`. -/
theorem sum_maxVec (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    ∑ i, A.maxVec ρ n i = n := (A.isMaxVec_maxVec hr ρ n).1

/-- The **maximal mixed matrix graph** `A_ρ^(n) := A⟦x^(n)_{ρ, A}⟧`. -/
noncomputable def maxMatrixGraph (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    MixedGraph (Σ i : Fin r, Fin (A.maxVec ρ n i)) := A.matrixGraph (A.maxVec ρ n)

lemma maxMatrixGraph_def (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    A.maxMatrixGraph ρ n = A.matrixGraph (A.maxVec ρ n) := rfl

/-- The `ρ`-weighted edge count of `A.maxMatrixGraph ρ n` equals `A.maxWeightedEdgeCount ρ n`. -/
theorem weightedEdgeCount_maxMatrixGraph (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    weightedEdgeCount ρ (A.maxMatrixGraph ρ n) = A.maxWeightedEdgeCount ρ n :=
  A.weightedEdgeCount_eq_maxWeightedEdgeCount ρ n (A.isMaxVec_maxVec hr ρ n)

/-- For `0 < r`, `A.maxMatrixGraph ρ n` has `n` vertices. -/
theorem card_maxMatrixGraph (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) (n : ℕ) :
    Fintype.card (Σ i : Fin r, Fin (A.maxVec ρ n i)) = n := by
  simp [Fintype.card_sigma, A.sum_maxVec hr ρ n]

private lemma quadForm_scale_nat (A : MixedAdjMatrix r) (ρ : ℝ) (x : Fin r → ℕ) {n : ℕ}
    (hn : 0 < n) :
    A.quadForm ρ (fun i ↦ (x i : ℝ)) =
      (n : ℝ) ^ 2 * A.quadForm ρ (fun i ↦ (x i : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : (fun i ↦ (x i : ℝ)) = (n : ℝ) • (fun i ↦ (x i : ℝ) / (n : ℝ)) := by
    ext i; simp [mul_div_cancel₀ _ hn_pos.ne']
  rw [heq, A.quadForm_smul]

private lemma normalized_mem_simplex {x : Fin r → ℕ} {n : ℕ} (hn : 0 < n) (hx : ∑ i, x i = n) :
    (∀ i, 0 ≤ (x i : ℝ) / (n : ℝ)) ∧ ∑ i, (x i : ℝ) / (n : ℝ) = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun i ↦ by positivity, ?_⟩
  simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Nat.cast_sum, hx, mul_inv_cancel₀ hn_pos.ne']

private lemma exists_nat_approx (hr : 0 < r) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i)
    (hysum : ∑ i, y i = 1) (n : ℕ) :
    ∃ z : Fin r → ℕ, (∑ i, z i = n) ∧ ∀ i, |(z i : ℝ) - (n : ℝ) * y i| ≤ (r : ℝ) := by
  let i₀ : Fin r := ⟨0, hr⟩; let z₀ : Fin r → ℕ := fun i ↦ ⌊(n : ℝ) * y i⌋₊
  let z : Fin r → ℕ := Function.update z₀ i₀ (z₀ i₀ + (n - ∑ i, z₀ i))
  have hz₀_le : ∑ i : Fin r, z₀ i ≤ n := by
    have hreal : (∑ i : Fin r, (z₀ i : ℝ)) ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hy0 i))).trans
        (by rw [← Finset.mul_sum, hysum, mul_one])
    exact_mod_cast hreal
  have hz_rem : (n : ℝ) - ∑ i : Fin r, (z₀ i : ℝ) ≤ (r : ℝ) := by
    have hlt : (n : ℝ) < ∑ i : Fin r, ((z₀ i : ℝ) + 1) :=
      (by rw [← Finset.mul_sum, hysum, mul_one] : (n : ℝ) = ∑ i : Fin r, (n : ℝ) * y i).trans_lt
        (Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩ fun i _ ↦ Nat.lt_floor_add_one _)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hlt; linarith
  refine ⟨z, ?_, fun i ↦ ?_⟩
  · have h1 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase Finset.univ z₀ (Finset.mem_univ i₀)
    have heq : ∑ i ∈ Finset.univ.erase i₀, z i = ∑ i ∈ Finset.univ.erase i₀, z₀ i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hzi : z i₀ = z₀ i₀ + (n - ∑ i, z₀ i) := Function.update_self ..
    omega
  · have hlo : (n : ℝ) * y i - 1 ≤ (z₀ i : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) * y i)]
    have hhi : (z₀ i : ℝ) ≤ (n : ℝ) * y i := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hy0 i))
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    by_cases hi : i = i₀
    · subst hi
      have hzi : (z i₀ : ℝ) = (z₀ i₀ : ℝ) + ((n : ℝ) - ∑ j : Fin r, (z₀ j : ℝ)) := by
        dsimp only [z]; rw [Function.update_self, Nat.cast_add, Nat.cast_sub hz₀_le, Nat.cast_sum]
      have hle_r : (∑ j : Fin r, (z₀ j : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hz₀_le
      rw [hzi, abs_le]; constructor <;> linarith
    · rw [show (z i : ℝ) = (z₀ i : ℝ) by dsimp only [z]; rw [Function.update_of_ne hi], abs_le]
      constructor <;> linarith

/-- **Asymptotic edge-count limit** for any sequence of maximizing allocations `x n`:
`w_ρ(A⟦x n⟧) / n^2 → g_ρ(A) / 2`. -/
theorem tendsto_weightedEdgeCount_div_sq_of_isMaxVec (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ)
    {x : ℕ → Fin r → ℕ} (hx : ∀ n, A.IsMaxVec ρ n (x n)) :
    Tendsto (fun n : ℕ ↦ weightedEdgeCount ρ (A.matrixGraph (x n)) / (n : ℝ) ^ 2)
      atTop (𝓝 (A.density ρ / 2)) := by
  obtain ⟨y, hy0, hysum, hy⟩ := A.exists_quadForm_eq_density hr ρ
  choose z hz_sum hz_diff using fun n ↦ exists_nat_approx hr hy0 hysum n
  have hz_tend : Tendsto (fun n : ℕ ↦ fun i : Fin r ↦ (z n i : ℝ) / (n : ℝ)) atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]; intro i
    have hzero : Tendsto (fun n : ℕ ↦ (r : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [Metric.tendsto_atTop] at hzero ⊢; intro ε hε; obtain ⟨N, hN⟩ := hzero ε hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
    have h2 := hN n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ))] at h2
    have hdiv : |(z n i : ℝ) / (n : ℝ) - y i| ≤ (r : ℝ) / (n : ℝ) := by
      rw [show (z n i : ℝ) / (n : ℝ) - y i = ((z n i : ℝ) - (n : ℝ) * y i) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (hz_diff n i) hn_pos.le
    rw [Real.dist_eq]; linarith
  have hlower_tend :
      Tendsto (fun n : ℕ ↦
          (1 / 2 : ℝ) * A.quadForm ρ (fun i ↦ (z n i : ℝ) / (n : ℝ)) - 1 / (2 * (n : ℝ)))
        atTop (𝓝 (A.density ρ / 2)) := by
    have hq : Tendsto (fun n : ℕ ↦ A.quadForm ρ (fun i ↦ (z n i : ℝ) / (n : ℝ)))
        atTop (𝓝 (A.density ρ)) := by
      have hc := ((A.continuous_quadForm ρ).tendsto y).comp hz_tend; rwa [hy] at hc
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div] using
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, mul_comm] using (hq.const_mul (1 / 2 : ℝ)).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hsand := A.weightedEdgeCount_matrixGraph_ge ρ (z n)
    have hz_sum_r : ∑ i : Fin r, (z n i : ℝ) = (n : ℝ) := by exact_mod_cast hz_sum n
    rw [hz_sum_r, A.quadForm_scale_nat ρ (z n) hn] at hsand
    have hstep : (1 / 2 : ℝ) * A.quadForm ρ (fun i ↦ (z n i : ℝ) / (n : ℝ)) - 1 / (2 * (n : ℝ)) =
        ((1 / 2 : ℝ) * ((n : ℝ) ^ 2 * A.quadForm ρ (fun i ↦ (z n i : ℝ) / (n : ℝ))) -
          (1 / 2 : ℝ) * (n : ℝ)) / (n : ℝ) ^ 2 := by field_simp
    rw [hstep]
    exact div_le_div_of_nonneg_right (hsand.trans ((hx n).2 (z n) (hz_sum n))) hsq_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hle := A.weightedEdgeCount_matrixGraph_le ρ (x n)
    rw [A.quadForm_scale_nat ρ (x n) hn] at hle
    obtain ⟨h0, h1⟩ := normalized_mem_simplex hn (hx n).1
    rw [div_le_iff₀ hsq_pos]; nlinarith [A.quadForm_le_density ρ h0 h1]

/-- Asymptotic edge-count limit for `A.maxMatrixGraph ρ n`: `w_ρ(A_ρ^(n)) / n^2 → g_ρ(A) / 2`. -/
theorem tendsto_weightedEdgeCount_maxMatrixGraph_div_sq (hr : 0 < r) (A : MixedAdjMatrix r)
    (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ weightedEdgeCount ρ (A.maxMatrixGraph ρ n) / (n : ℝ) ^ 2)
      atTop (𝓝 (A.density ρ / 2)) :=
  A.tendsto_weightedEdgeCount_div_sq_of_isMaxVec hr ρ (A.isMaxVec_maxVec hr ρ)

/-- Asymptotic weighted-density limit for `A.maxMatrixGraph ρ n`:
`w_ρ(A_ρ^(n)) / (n.choose 2) → g_ρ(A)`. -/
theorem tendsto_weightedDensity_maxMatrixGraph (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ weightedDensity ρ (A.maxMatrixGraph ρ n)) atTop (𝓝 (A.density ρ)) := by
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n.choose 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 2 / ((n.choose 2 : ℕ) : ℝ) = 2 / (1 - (1 : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hch : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast; linarith
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [hch]; field_simp
    have hdenom : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 - (1 : ℝ) / (n : ℝ))) atTop (𝓝 2) := by
      simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div hdenom (by norm_num)
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hprod := (A.tendsto_weightedEdgeCount_maxMatrixGraph_div_sq hr ρ).mul h2
  rw [show A.density ρ / 2 * 2 = A.density ρ by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hsq : (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [weightedDensity_def, A.card_maxMatrixGraph hr ρ n]; field_simp

/-- **Zykov symmetrization**: for `1 ≤ ρ` and any maximizing allocation `x` (`A.IsMaxVec ρ n x`),
the `ρ`-weighted degrees of any two vertices of `A⟦x⟧` differ by at most `ρ`. -/
theorem abs_weightedDegree_sub_le_of_isMaxVec (A : MixedAdjMatrix r) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {n : ℕ} {x : Fin r → ℕ} (hx : A.IsMaxVec ρ n x) (v₁ v₂ : Σ i : Fin r, Fin (x i)) :
    |weightedDegree ρ (A.matrixGraph x) v₁ - weightedDegree ρ (A.matrixGraph x) v₂| ≤ ρ := by
  have hstep : ∀ u₁ u₂ : Σ i : Fin r, Fin (x i),
      weightedDegree ρ (A.matrixGraph x) u₁ - weightedDegree ρ (A.matrixGraph x) u₂ ≤ ρ := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; rw [weightedDegree_matrixGraph, weightedDegree_matrixGraph, sub_self]; linarith
    · have hj_pos : 1 ≤ x j := by have := b.isLt; omega
      let x' : Fin r → ℕ := Function.update (Function.update x i (x i + 1)) j (x j - 1)
      let v : Fin r → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
      have hx'_vec : (fun k : Fin r ↦ (x' k : ℝ)) = (fun k : Fin r ↦ (x k : ℝ)) + v := by
        ext k; simp only [Pi.add_apply, v, Pi.sub_apply, Pi.single_apply, x']
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self, Nat.cast_sub hj_pos, Nat.cast_one]
          simp [Ne.symm hij]; ring
        · rw [Function.update_of_ne hkj]
          by_cases hki : k = i
          · subst hki; rw [Function.update_self, Nat.cast_add, Nat.cast_one]; simp [hij]
          · rw [Function.update_of_ne hki]; simp [hki, hkj]
      have hx'_sum : ∑ k : Fin r, x' k = n := by
        have hreal : (∑ k : Fin r, (x' k : ℝ)) = (n : ℝ) := by
          calc
            ∑ k : Fin r, (x' k : ℝ) = ∑ k : Fin r, ((x k : ℝ) + v k) :=
              Finset.sum_congr rfl fun k _ ↦ congr_fun hx'_vec k
            _ = (n : ℝ) := by
              rw [Finset.sum_add_distrib, sum_single_sub_single, add_zero, ← Nat.cast_sum, hx.1]
        exact_mod_cast hreal
      have hdiag_diff : ∑ k : Fin r, (A.U k k : ℝ) * (x' k : ℝ) -
          ∑ k : Fin r, (A.U k k : ℝ) * (x k : ℝ) = (A.U i i : ℝ) - (A.U j j : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin r, (A.U k k : ℝ) * (x' k : ℝ) - (A.U k k : ℝ) * (x k : ℝ) =
            v k * (A.U k k : ℝ) := fun k ↦ by
          have hk := congr_fun hx'_vec k; dsimp only [Pi.add_apply] at hk; rw [hk]; ring
        simp_rw [hterm]; exact dotProduct_single_sub_single (fun k ↦ (A.U k k : ℝ)) i j
      have hmax := hx.2 x' hx'_sum
      rw [weightedEdgeCount_matrixGraph, weightedEdgeCount_matrixGraph, hx'_vec,
        A.quadForm_add, A.quadForm_single_sub_single ρ i j,
        dotProduct_single_sub_single] at hmax
      rw [weightedDegree_matrixGraph, weightedDegree_matrixGraph]
      linarith [A.symWeightedMat_le hρ i j, Nat.cast_nonneg (α := ℝ) (A.U i i)]
  exact abs_le.mpr ⟨by linarith [hstep v₂ v₁], hstep v₁ v₂⟩

/-- Zykov symmetrization specialized to `A.maxMatrixGraph ρ n`. -/
theorem abs_weightedDegree_sub_le_maxMatrixGraph (hr : 0 < r) (A : MixedAdjMatrix r) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (n : ℕ) (v₁ v₂ : Σ i : Fin r, Fin (A.maxVec ρ n i)) :
    |weightedDegree ρ (A.maxMatrixGraph ρ n) v₁ - weightedDegree ρ (A.maxMatrixGraph ρ n) v₂| ≤
      ρ :=
  A.abs_weightedDegree_sub_le_of_isMaxVec hρ (A.isMaxVec_maxVec hr ρ n) v₁ v₂

end DegreesAndMaximal

section ConvergenceAndLagrangians
variable {r : ℕ}

/-- Every simplex maximizer of `A.quadForm ρ` for a condensed matrix `A` has strictly positive
coordinates. -/
theorem pos_of_quadForm_eq_density {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1)
    (hmax : A.quadForm ρ y = A.density ρ) (i : Fin r) : 0 < y i := by
  by_contra hle
  have hyi : y i = 0 := le_antisymm (not_lt.mp hle) (hy0 i)
  by_cases hr1 : r = 1
  · subst hr1; rw [Fin.sum_univ_one] at hysum
    have : i = 0 := Subsingleton.elim i 0; subst this; linarith
  · have hr2 : 2 ≤ r := by have := hA.1; omega
    let s : ℕ := r - 1
    have hcard : (Finset.univ.erase i).card = s := by simp [s, Finset.card_erase_of_mem]
    let f : Fin s ↪o Fin r := (Finset.univ.erase i).orderEmbOfFin hcard
    have hrange : Set.range f = (Finset.univ.erase i : Set (Fin r)) :=
      Finset.range_orderEmbOfFin (Finset.univ.erase i) hcard
    let y' : Fin s → ℝ := y ∘ f
    have hext : Function.extend f.toEmbedding y' 0 = y := by
      ext j; by_cases hji : j = i
      · subst hji
        have hnot : ¬ ∃ k : Fin s, f k = j := fun ⟨k, hk⟩ ↦ by
          have : j ∈ Set.range f := ⟨k, hk⟩; rw [hrange] at this; simp at this
        change Function.extend f y' 0 j = y j
        rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, hyi]
      · obtain ⟨k, rfl⟩ : j ∈ Set.range f := by rw [hrange]; simp [hji]
        exact f.toEmbedding.injective.extend_apply y' 0 k
    have hge : A.density ρ ≤ (A.restrict f.toEmbedding).density ρ := by
      rw [← hmax, ← hext, ← A.quadForm_restrict f.toEmbedding ρ y']
      exact (A.restrict f.toEmbedding).quadForm_le_density ρ (fun k ↦ hy0 (f k))
        (by rw [← sum_extend_zero f.toEmbedding y', hext, hysum])
    linarith [hA.2 s f (by omega) (by omega)]

/-- Every simplex maximizer `y` of `A.quadForm ρ` for a condensed matrix `A` satisfies
`A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ`. -/
theorem symWeightedMat_mulVec_of_quadForm_eq_density {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1)
    (hmax : A.quadForm ρ y = A.density ρ) :
    A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ := by
  have hpos : ∀ i, 0 < y i := pos_of_quadForm_eq_density hA hy0 hysum hmax
  let w : Fin r → ℝ := A.symWeightedMat ρ *ᵥ y
  have heq : ∀ i j : Fin r, w i = w j := fun i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    · let v : Fin r → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
      let a : ℝ := w i - w j; let b : ℝ := A.quadForm ρ v; let δ : ℝ := min (y i) (y j)
      have hδ : 0 < δ := lt_min (hpos i) (hpos j)
      have hquad : ∀ t : ℝ, |t| ≤ δ → 2 * t * a + t ^ 2 * b ≤ 0 := fun t ht ↦ by
        obtain ⟨h0, h1⟩ := add_smul_single_sub_mem_simplex hy0 hysum hij
          (abs_le.mp (ht.trans (min_le_left _ _))).1 (abs_le.mp (ht.trans (min_le_right _ _))).2
        have hle := A.quadForm_le_density ρ h0 h1
        rw [A.quadForm_add, A.quadForm_smul, smul_dotProduct, smul_eq_mul, hmax,
          dotProduct_single_sub_single] at hle
        change A.density ρ + 2 * (t * a) + t ^ 2 * b ≤ A.density ρ at hle; linarith
      by_contra hne
      have ha_pos : 0 < |a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let s : ℝ := min δ (|a| / (|b| + 1))
      have hs_pos : 0 < s := lt_min hδ (div_pos ha_pos (by positivity))
      let t : ℝ := if 0 < a then s else -s
      have ht_abs : |t| = s := by dsimp only [t]; split_ifs <;> simp [abs_of_pos hs_pos]
      have hta : t * a = s * |a| := by
        dsimp only [t]; split_ifs with ha
        · rw [abs_of_pos ha]
        · rw [abs_of_nonpos (not_lt.mp ha)]; ring
      have ht_sq : t ^ 2 = s ^ 2 := by dsimp only [t]; split_ifs <;> ring
      have hstep := hquad t (ht_abs.le.trans (min_le_left _ _))
      have hsb : s * |b| < |a| := by
        have h1 : s * (|b| + 1) ≤ |a| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        linarith
      have htb : -(|b| * s ^ 2) ≤ t ^ 2 * b := by
        rw [ht_sq]; nlinarith [neg_abs_le b, sq_nonneg s]
      nlinarith
  ext i
  exact (calc
    A.density ρ = dotProduct y w := hmax.symm.trans (A.quadForm_eq_symWeightedMat ρ y)
    _ = ∑ j : Fin r, y j * w i := Finset.sum_congr rfl fun j _ ↦ by rw [heq j i]
    _ = w i := by rw [← Finset.sum_mul, hysum, one_mul]).symm

/-- Any simplex solution to `A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ` for a condensed
matrix `A` has strictly positive coordinates. -/
theorem pos_of_symWeightedMat_mulVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1)
    (heq : A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ) (i : Fin r) : 0 < y i := by
  have hmax : A.quadForm ρ y = A.density ρ := by
    rw [quadForm_eq_symWeightedMat, heq]; simp [dotProduct, ← Finset.sum_mul, hysum]
  exact pos_of_quadForm_eq_density hA hy0 hysum hmax i

/-- For a condensed matrix `A`, the solution to `A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ`
on `{y | ∑ i, y i = 1}` is unique (given one nonnegative solution `y₁`). -/
theorem eq_of_symWeightedMat_mulVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {y₁ y₂ : Fin r → ℝ} (hy₁0 : ∀ i, 0 ≤ y₁ i) (hy₁sum : ∑ i, y₁ i = 1)
    (heq₁ : A.symWeightedMat ρ *ᵥ y₁ = fun _ ↦ A.density ρ)
    (hy₂sum : ∑ i, y₂ i = 1) (heq₂ : A.symWeightedMat ρ *ᵥ y₂ = fun _ ↦ A.density ρ) :
    y₁ = y₂ := by
  classical
  by_contra hne
  have hpos₁ : ∀ i, 0 < y₁ i := pos_of_symWeightedMat_mulVec hA hy₁0 hy₁sum heq₁
  let S : Finset (Fin r) := Finset.univ.filter (fun i ↦ y₁ i < y₂ i)
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ i : Fin r, 0 ≤ y₁ i - y₂ i := fun i ↦ by
      have hnot : ¬ y₁ i < y₂ i := fun hlt ↦ by
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hge i)).mp
      (by rw [Finset.sum_sub_distrib, hy₁sum, hy₂sum, sub_self])
    exact hne (funext fun i ↦ sub_eq_zero.mp (hall i (Finset.mem_univ i)))
  obtain ⟨i₀, hi₀S, hi₀min⟩ := Finset.exists_min_image S (fun i ↦ y₁ i / (y₂ i - y₁ i)) hSne
  have hi₀_lt : y₁ i₀ < y₂ i₀ := (Finset.mem_filter.mp hi₀S).2
  let τ : ℝ := y₁ i₀ / (y₂ i₀ - y₁ i₀)
  have hτ_pos : 0 < τ := div_pos (hpos₁ i₀) (sub_pos.mpr hi₀_lt)
  let z : Fin r → ℝ := (1 + τ) • y₁ - τ • y₂
  have hz0 : ∀ i : Fin r, 0 ≤ z i := fun i ↦ by
    dsimp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlt : y₁ i < y₂ i
    · have hmul : τ * (y₂ i - y₁ i) ≤ y₁ i := (le_div_iff₀ (sub_pos.mpr hlt)).mp
        (hi₀min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      linarith
    · nlinarith [hpos₁ i]
  have hzsum : ∑ i : Fin r, z i = 1 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hy₁sum, hy₂sum]; ring
  have hzeq : A.symWeightedMat ρ *ᵥ z = fun _ ↦ A.density ρ := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, heq₁, heq₂]; ext i; simp; ring
  have hzi₀ : z i₀ = 0 := by
    dsimp only [z, τ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hne0 : y₂ i₀ - y₁ i₀ ≠ 0 := (sub_pos.mpr hi₀_lt).ne'
    field_simp; ring
  linarith [pos_of_symWeightedMat_mulVec hA hz0 hzsum hzeq i₀]

private lemma normalized_eventually_mem_simplex {x : ℕ → Fin r → ℕ}
    (hx : ∀ n, ∑ i, x n i = n) :
    ∀ᶠ n : ℕ in atTop, (fun i : Fin r ↦ (x n i : ℝ) / (n : ℝ)) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin r) ↦ ⇑t.weights) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    (normalized_mem_simplex hn (hx n))

/-- Every cluster point `yhat` of normalized maximizing allocations `(1 / n) • x n` attains
`A.quadForm ρ yhat = A.density ρ`. -/
theorem quadForm_eq_density_of_mapClusterPt (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ)
    {x : ℕ → Fin r → ℕ} (hx : ∀ n, A.IsMaxVec ρ n (x n)) {yhat : Fin r → ℝ}
    (hcl : MapClusterPt yhat atTop (fun n : ℕ ↦ fun i ↦ (x n i : ℝ) / (n : ℝ))) :
    A.quadForm ρ yhat = A.density ρ := by
  let f : ℕ → Fin r → ℝ := fun n i ↦ (x n i : ℝ) / (n : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ A.quadForm ρ (f n)) atTop (𝓝 (A.density ρ)) := by
    have hlow : Tendsto (fun n : ℕ ↦ 2 * (weightedEdgeCount ρ (A.matrixGraph (x n)) / (n : ℝ) ^ 2))
        atTop (𝓝 (A.density ρ)) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
        (A.tendsto_weightedEdgeCount_div_sq_of_isMaxVec hr ρ hx).const_mul 2
    have hhigh : Tendsto (fun n : ℕ ↦
        2 * (weightedEdgeCount ρ (A.matrixGraph (x n)) / (n : ℝ) ^ 2) + (1 : ℝ) / (n : ℝ))
        atTop (𝓝 (A.density ρ)) := by
      simpa using hlow.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hle := A.weightedEdgeCount_matrixGraph_le ρ (x n)
      rw [A.quadForm_scale_nat ρ (x n) hn] at hle
      linarith [(div_le_div_iff₀ hsq two_pos).mpr (by linarith :
        weightedEdgeCount ρ (A.matrixGraph (x n)) * 2 ≤ A.quadForm ρ (f n) * (n : ℝ) ^ 2)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hge := A.weightedEdgeCount_matrixGraph_ge ρ (x n)
      have hsum : ∑ i : Fin r, (x n i : ℝ) = (n : ℝ) := by exact_mod_cast (hx n).1
      rw [hsum, A.quadForm_scale_nat ρ (x n) hn] at hge
      have hmul : (n : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ)) = (n : ℝ) := by field_simp
      linarith [(div_le_div_iff₀ two_pos hsq).mpr (by nlinarith :
        (A.quadForm ρ (f n) - 1 / (n : ℝ)) * (n : ℝ) ^ 2 ≤
          weightedEdgeCount ρ (A.matrixGraph (x n)) * 2)]
  have hcl_q : ClusterPt (A.quadForm ρ yhat) (map (fun n ↦ A.quadForm ρ (f n)) atTop) := by
    simpa [Filter.map_map, Function.comp_def] using
      hcl.map (A.continuous_quadForm ρ).continuousAt tendsto_map
  exact eq_of_nhds_neBot (hcl_q.mono hlim)

/-- For a condensed matrix `A`, every cluster point `yhat` of `(1 / n) • x n` lies in the standard
simplex and solves `A.symWeightedMat ρ *ᵥ yhat = fun _ ↦ A.density ρ`. -/
theorem symWeightedMat_mulVec_of_mapClusterPt {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {x : ℕ → Fin r → ℕ} (hx : ∀ n, A.IsMaxVec ρ n (x n)) {yhat : Fin r → ℝ}
    (hcl : MapClusterPt yhat atTop (fun n : ℕ ↦ fun i ↦ (x n i : ℝ) / (n : ℝ))) :
    (∀ i, 0 ≤ yhat i) ∧ (∑ i, yhat i = 1) ∧ A.symWeightedMat ρ *ᵥ yhat = fun _ ↦ A.density ρ := by
  have hclosed :=
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin r)).isClosed_range
  obtain ⟨hy0, hysum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp
    (hclosed.mem_of_mapClusterPt hcl (normalized_eventually_mem_simplex fun n ↦ (hx n).1))
  exact ⟨hy0, hysum, symWeightedMat_mulVec_of_quadForm_eq_density hA hy0 hysum
    (A.quadForm_eq_density_of_mapClusterPt hA.1 ρ hx hcl)⟩

/-- The **optimal vector** `y*(A, ρ)` of a condensed mixed adjacency matrix `A` with respect to
`ρ`: the unique probability vector solving `A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ`
(defaulting to `0` when no such vector exists). -/
noncomputable def optVec (A : MixedAdjMatrix r) (ρ : ℝ) : Fin r → ℝ := by
  classical
  exact if h : ∃ y : Fin r → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ then Classical.choose h else 0

private lemma optVec_spec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) :
    (∀ i, 0 ≤ A.optVec ρ i) ∧ (∑ i, A.optVec ρ i = 1) ∧
      A.symWeightedMat ρ *ᵥ A.optVec ρ = fun _ ↦ A.density ρ := by
  classical
  have hex : ∃ y : Fin r → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i = 1) ∧
      A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ :=
    let ⟨y, hy0, hysum, hmax⟩ := A.exists_quadForm_eq_density hA.1 ρ
    ⟨y, hy0, hysum, symWeightedMat_mulVec_of_quadForm_eq_density hA hy0 hysum hmax⟩
  simpa [optVec, hex] using Classical.choose_spec hex

/-- Every coordinate of `A.optVec ρ` is nonnegative when `A` is condensed. -/
theorem optVec_nonneg {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) (i : Fin r) :
    0 ≤ A.optVec ρ i := (optVec_spec hA).1 i

/-- The coordinates of `A.optVec ρ` sum to `1` when `A` is condensed. -/
theorem sum_optVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) :
    ∑ i, A.optVec ρ i = 1 := (optVec_spec hA).2.1

/-- For condensed `A`, `A.optVec ρ` solves `A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ`. -/
theorem symWeightedMat_mulVec_optVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) :
    A.symWeightedMat ρ *ᵥ A.optVec ρ = fun _ ↦ A.density ρ := (optVec_spec hA).2.2

/-- Every coordinate of `A.optVec ρ` is strictly positive when `A` is condensed. -/
theorem optVec_pos {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) (i : Fin r) :
    0 < A.optVec ρ i :=
  pos_of_symWeightedMat_mulVec hA (optVec_nonneg hA) (sum_optVec hA)
    (symWeightedMat_mulVec_optVec hA) i

/-- For condensed `A`, `A.optVec ρ` attains `A.density ρ`. -/
theorem quadForm_optVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) :
    A.quadForm ρ (A.optVec ρ) = A.density ρ := by
  rw [quadForm_eq_symWeightedMat, symWeightedMat_mulVec_optVec hA]
  simp [dotProduct, ← Finset.sum_mul, sum_optVec hA]

/-- Uniqueness of the stationarity solution: any vector summing to `1` and solving
`A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ` equals `A.optVec ρ`. -/
theorem eq_optVec_of_symWeightedMat_mulVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {y : Fin r → ℝ} (hysum : ∑ i, y i = 1)
    (heq : A.symWeightedMat ρ *ᵥ y = fun _ ↦ A.density ρ) : y = A.optVec ρ :=
  (eq_of_symWeightedMat_mulVec hA (optVec_nonneg hA) (sum_optVec hA)
    (symWeightedMat_mulVec_optVec hA) hysum heq).symm

/-- Uniqueness of the simplex maximizer: any probability vector attaining `A.density ρ` equals
`A.optVec ρ`. -/
theorem eq_optVec_of_quadForm_eq_density {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {y : Fin r → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1)
    (hmax : A.quadForm ρ y = A.density ρ) : y = A.optVec ρ :=
  eq_optVec_of_symWeightedMat_mulVec hA hysum
    (symWeightedMat_mulVec_of_quadForm_eq_density hA hy0 hysum hmax)

/-- **Convergence of normalized maximal allocations**: for condensed `A` and any sequence `x n`
satisfying `A.IsMaxVec ρ n (x n)`, `(1 / n) • x n → A.optVec ρ`. -/
theorem tendsto_div_optVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {x : ℕ → Fin r → ℕ} (hx : ∀ n, A.IsMaxVec ρ n (x n)) :
    Tendsto (fun n : ℕ ↦ fun i : Fin r ↦ (x n i : ℝ) / (n : ℝ)) atTop (𝓝 (A.optVec ρ)) := by
  have hcomp := isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin r)).continuous
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (normalized_eventually_mem_simplex fun n ↦ (hx n).1) fun yhat _ hcl ↦ ?_
  obtain ⟨_, hysum, heq⟩ := symWeightedMat_mulVec_of_mapClusterPt hA hx hcl
  exact eq_optVec_of_symWeightedMat_mulVec hA hysum heq

/-- Convergence of normalized `A.maxVec ρ n` to `A.optVec ρ` for condensed `A`. -/
theorem tendsto_maxVec_div_optVec {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) :
    Tendsto (fun n : ℕ ↦ fun i : Fin r ↦ (A.maxVec ρ n i : ℝ) / (n : ℝ))
      atTop (𝓝 (A.optVec ρ)) :=
  tendsto_div_optVec hA (A.isMaxVec_maxVec hA.1 ρ)

/-- **Eventual balanced-blowup containment**: for condensed `A`, any maximizing sequence `x n`,
and any `t : ℕ`, eventually `A⟦t · 1⟧ ⊑ₘ A⟦x n⟧`. -/
theorem eventually_matrixGraph_const_isContained_of_isMaxVec {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {x : ℕ → Fin r → ℕ} (hx : ∀ n, A.IsMaxVec ρ n (x n)) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, A.matrixGraph (fun _ ↦ t) ⊑ₘ A.matrixGraph (x n) := by
  have hcoord : ∀ i : Fin r, ∀ᶠ n : ℕ in atTop, t ≤ x n i := fun i ↦ by
    have hti := (tendsto_pi_nhds.mp (tendsto_div_optVec hA hx)) i
    have hpos : 0 < A.optVec ρ i := optVec_pos hA i
    have h1 := hti.eventually (Ioi_mem_nhds (by linarith : A.optVec ρ i / 2 < A.optVec ρ i))
    have h2 : ∀ᶠ n : ℕ in atTop, (2 * (t : ℝ) / A.optVec ρ i) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn_pos
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hmul : (t : ℝ) ≤ (x n i : ℝ) := by
      linarith [(lt_div_iff₀ hnp).mp hn1, (div_le_iff₀ hpos).mp hn2]
    exact_mod_cast hmul
  filter_upwards [Filter.eventually_all.mpr hcoord] with n hn
  exact A.matrixGraph_isContained_of_le hn

/-- Eventual balanced-blowup containment specialized to `A.maxMatrixGraph ρ n`. -/
theorem eventually_matrixGraph_const_isContained_maxMatrixGraph {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, A.matrixGraph (fun _ ↦ t) ⊑ₘ A.maxMatrixGraph ρ n :=
  eventually_matrixGraph_const_isContained_of_isMaxVec hA (A.isMaxVec_maxVec hA.1 ρ) t

/-- **Strong Lagrangian inequality**: for condensed `A` and any distinct `i ≠ j`,
`(U_{ii} + U_{jj}) / 2 < (sym A_ρ)_{ij}`. -/
theorem avg_diag_lt_symWeightedMat {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {i j : Fin r} (hij : i ≠ j) :
    ((A.U i i : ℝ) + (A.U j j : ℝ)) / 2 < A.symWeightedMat ρ i j := by
  let y := A.optVec ρ; let v : Fin r → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
  let y' : Fin r → ℝ := y + y j • v
  have hypos : ∀ k, 0 < y k := optVec_pos hA
  obtain ⟨hy'0, hy'sum⟩ := add_smul_single_sub_mem_simplex (optVec_nonneg hA) (sum_optVec hA) hij
    (by linarith [optVec_nonneg hA i, optVec_nonneg hA j]) le_rfl
  have hy'_ne : y' ≠ y := fun h ↦ by
    have hj := congr_fun h j
    simp only [y', v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Ne.symm hij, ↓reduceIte, zero_sub] at hj
    linarith [hypos j]
  have hlt : A.quadForm ρ y' < A.quadForm ρ y :=
    lt_of_le_of_ne (quadForm_optVec hA ▸ A.quadForm_le_density ρ hy'0 hy'sum) fun heq ↦
      hy'_ne (eq_optVec_of_quadForm_eq_density hA hy'0 hy'sum (quadForm_optVec hA ▸ heq))
  have hdot : dotProduct v (A.symWeightedMat ρ *ᵥ y) = 0 := by
    rw [symWeightedMat_mulVec_optVec hA, dotProduct_single_sub_single]; ring
  have hexp : A.quadForm ρ y' = A.quadForm ρ y + (y j) ^ 2 * A.quadForm ρ v := by
    dsimp only [y']
    rw [A.quadForm_add, A.quadForm_smul, smul_dotProduct, hdot, smul_zero, mul_zero, add_zero]
  rw [A.quadForm_single_sub_single ρ i j] at hexp
  nlinarith [sq_pos_of_pos (hypos j)]

/-- **Lagrangian inequality**: for condensed `A` and distinct `i ≠ j` with `A.U i i = A.U j j`,
`A.U i i < A.symWeightedMat ρ i j`. -/
theorem diag_lt_symWeightedMat_of_eq {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {i j : Fin r} (hij : i ≠ j) (heq : A.U i i = A.U j j) :
    (A.U i i : ℝ) < A.symWeightedMat ρ i j := by
  have h := avg_diag_lt_symWeightedMat hA hij; rw [← heq] at h; linarith

/-- If `A` is condensed with respect to `ρ` and has zero diagonal (`∀ i, A.U i i = 0`), then
every pair of distinct parts `i ≠ j` is joined by an edge (`U_{ij} + U_{ji} + D_{ij} + D_{ji} > 0`).
-/
theorem pos_sum_entries_of_diag_zero {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    (hdiag : ∀ i, A.U i i = 0) {i j : Fin r} (hij : i ≠ j) :
    0 < A.U i j + A.U j i + A.D i j + A.D j i := by
  have hpos : (0 : ℝ) < A.symWeightedMat ρ i j := by
    simpa [hdiag i] using diag_lt_symWeightedMat_of_eq hA hij (by rw [hdiag i, hdiag j])
  by_contra hle
  have h0 : A.U i j = 0 ∧ A.D i j = 0 ∧ A.D j i = 0 := by omega
  rw [A.symWeightedMat_eq_zero ρ h0.1 h0.2.1 h0.2.2] at hpos
  exact lt_irrefl 0 hpos

end ConvergenceAndLagrangians

end MixedAdjMatrix

end Papers.arxiv_2210_12888
