module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v2),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.Defs

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dominating Vertex Constructions and Subspace-Avoidance Orthogonal Bases

This module formalizes Section 2.2 ($\mathrm{M}_0(G)$ and $\mathrm{MM}_0(G)$) of
`arXiv:2202.02633v2` together with a reusable subspace-avoidance orthonormal basis theorem used in
the tripartite and complete-bipartite constructions.

## Main declarations

- `Papers.«arxiv-2202.02633».matrixGraph`: the simple graph $\mathcal{G}(A)$ of off-diagonal
  nonzero entries of `A`.
- `Papers.«arxiv-2202.02633».exists_mulVec_dotProduct_eq_zero_join_top`: Lemma 2.14, bordering a
  hollow symmetric matrix by `A *ᵥ v` in $\mathcal{S}_0(\mathcal{G}(A) \vee K_1)$ while preserving
  rank.
- `Papers.«arxiv-2202.02633».exists_mem_hollowSymmPattern_join_top_head_eq`: Lemma 2.15, extending
  an ordered multiplicity list `(m, ...)` of a graph without isolated vertices to `G ∨ K₁` with
  leading multiplicity `m + 1`.
- `Papers.«arxiv-2202.02633».maxHollowMultiplicity_join_top_eq_add_one`: repaired Corollary 2.16,
  establishing $\mathrm{MM}_0(G \vee K_1) = \mathrm{MM}_0(G) + 1$ when `G ≠ ⊥` and
  $\mathrm{MM}_0(G)$ is realized at $\mu_1(A)$.
- `Papers.«arxiv-2202.02633».bot_fin3_counterexample_maxHollowMultiplicity_join_top`: explicit
  counterexample on `(⊥ : SimpleGraph (Fin 3))` showing why `G ≠ ⊥` is required in Corollary 2.16.
- `Papers.«arxiv-2202.02633».exists_orthogonal_dotProduct_ne_zero`,
  `Papers.«arxiv-2202.02633».exists_orthogonal_all_ne_zero`, and
  `Papers.«arxiv-2202.02633».exists_orthogonal_pair_all_ne_zero`: subspace-avoidance orthonormal
  basis lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v2`), Section 2.2
(lines 383--407): Lemma 2.14 (`\label{l:Zm-domvtx}`), Lemma 2.15 (`\label{l:MMo-domvtx}`), and
Corollary 2.16 (`\label{c:domvtx}`).

## Formalization notes

In `main.tex` (line 403), Corollary 2.16 omits the hypothesis that `G` has at least one edge
(`G ≠ ⊥`, or no isolated vertices); on `G = (⊥ : SimpleGraph (Fin 3))`, $\mathrm{MM}_0(G) = 3$ is
attained at $\mu_1(0) = 0$ while $\mathrm{MM}_0(G \vee K_1) = 2 \neq 4$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Matrix Graph Pattern $\mathcal{G}(A)$ -/

section MatrixGraph

/-- The simple graph $\mathcal{G}(A)$ whose edges join distinct vertices `i ≠ j` with both
`A i j ≠ 0` and `A j i ≠ 0` (which agrees with `i ≠ j ∧ A i j ≠ 0` whenever `A.IsSymm`). -/
def matrixGraph {V K : Type*} [Zero K] (A : Matrix V V K) : SimpleGraph V where
  Adj i j := i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem matrixGraph_def {V K : Type*} [Zero K] (A : Matrix V V K) :
    (matrixGraph A).Adj = fun i j ↦ i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0 := by
  rfl

@[simp, grind =]
theorem matrixGraph_adj {V K : Type*} [Zero K] (A : Matrix V V K) (i j : V) :
    (matrixGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0 :=
  Iff.rfl

theorem matrixGraph_adj_of_isSymm {V K : Type*} [Zero K] {A : Matrix V V K} (hA : A.IsSymm)
    {i j : V} : (matrixGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  rw [matrixGraph_adj, hA.apply i j, and_self]

theorem mem_symmPattern_matrixGraph {V K : Type*} [Zero K] {A : Matrix V V K} (hA : A.IsSymm) :
    A ∈ (matrixGraph A).symmPattern K := by
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨hA, fun i j hij ↦ ?_⟩
  rw [matrixGraph_adj_of_isSymm hA]
  exact ⟨fun h ↦ ⟨hij, h⟩, fun h ↦ h.2⟩

theorem mem_hollowSymmPattern_matrixGraph {V K : Type*} [Zero K] {A : Matrix V V K}
    (hsym : A.IsSymm) (hhol : IsHollow A) : A ∈ hollowSymmPattern (matrixGraph A) K := by
  rw [mem_hollowSymmPattern_iff]
  exact ⟨mem_symmPattern_matrixGraph hsym, hhol⟩

theorem matrixGraph_eq_of_mem_symmPattern {V K : Type*} [Zero K] {G : SimpleGraph V}
    {A : Matrix V V K} (hA : A ∈ G.symmPattern K) : matrixGraph A = G := by
  ext i j
  rw [matrixGraph_adj_of_isSymm hA.1]
  exact ⟨fun ⟨hij, hnz⟩ ↦ (hA.2 i j hij).mp hnz,
    fun hadj ↦ ⟨G.ne_of_adj hadj, (hA.2 i j (G.ne_of_adj hadj)).mpr hadj⟩⟩

theorem matrixGraph_eq_of_mem_hollowSymmPattern {V K : Type*} [Zero K] {G : SimpleGraph V}
    {A : Matrix V V K} (hA : A ∈ hollowSymmPattern G K) : matrixGraph A = G :=
  matrixGraph_eq_of_mem_symmPattern (mem_hollowSymmPattern_iff.mp hA).1

end MatrixGraph

/-! ### 2. Block Bordering Factorization and Congruence Helpers -/

section BorderHelpers

private lemma fromBlocks_border_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ x))
        (Matrix.replicateRow (Fin 1) (A *ᵥ x)) (Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x)) =
      (Matrix.fromCols (1 : Matrix V V ℝ) (Matrix.replicateCol (Fin 1) x))ᵀ * A *
        (Matrix.fromCols (1 : Matrix V V ℝ) (Matrix.replicateCol (Fin 1) x)) := by
  let K : Matrix V (V ⊕ Fin 1) ℝ :=
    Matrix.fromCols (1 : Matrix V V ℝ) (Matrix.replicateCol (Fin 1) x)
  change Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ x))
      (Matrix.replicateRow (Fin 1) (A *ᵥ x)) (Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x)) =
    Kᵀ * A * K
  rw [Matrix.transpose_fromCols, Matrix.transpose_one, Matrix.transpose_replicateCol]
  rw [Matrix.fromRows_mul, Matrix.one_mul]
  dsimp [K]
  rw [Matrix.fromRows_mul_fromCols]
  have h11 : A * (1 : Matrix V V ℝ) = A := Matrix.mul_one A
  have h12 : A * Matrix.replicateCol (Fin 1) x = Matrix.replicateCol (Fin 1) (A *ᵥ x) :=
    (Matrix.replicateCol_mulVec A x).symm
  have h21 : (Matrix.replicateRow (Fin 1) x * A) * (1 : Matrix V V ℝ) =
      Matrix.replicateRow (Fin 1) (A *ᵥ x) := by
    rw [Matrix.mul_one, ← Matrix.replicateRow_vecMul]
    have hvec : x ᵥ* A = A *ᵥ x := by
      calc x ᵥ* A = Aᵀ *ᵥ x := (Matrix.mulVec_transpose A x).symm
        _ = A *ᵥ x := by rw [hA.eq]
    rw [hvec]
  have h22 : (Matrix.replicateRow (Fin 1) x * A) * Matrix.replicateCol (Fin 1) x =
      Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol]
  rw [h11, h12, h21, h22]

private lemma rank_fromBlocks_border {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ x))
      (Matrix.replicateRow (Fin 1) (A *ᵥ x))
      (Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x))).rank = A.rank := by
  classical
  let K : Matrix V (V ⊕ Fin 1) ℝ :=
    Matrix.fromCols (1 : Matrix V V ℝ) (Matrix.replicateCol (Fin 1) x)
  let P : Matrix (V ⊕ Fin 1) V ℝ :=
    Matrix.fromRows (1 : Matrix V V ℝ) (0 : Matrix (Fin 1) V ℝ)
  have hKP : K * P = (1 : Matrix V V ℝ) := by
    dsimp [K, P]
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero]
  have hfac : Kᵀ * A * K =
      Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ x))
        (Matrix.replicateRow (Fin 1) (A *ᵥ x))
        (Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x)) :=
    (fromBlocks_border_eq_mul hA x).symm
  have hle₁ : (Kᵀ * A * K).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hAeq : Pᵀ * (Kᵀ * A * K) * P = A := by
    calc Pᵀ * (Kᵀ * A * K) * P = (Pᵀ * Kᵀ) * A * (K * P) := by
          simp only [Matrix.mul_assoc]
      _ = (K * P)ᵀ * A * (K * P) := by rw [← Matrix.transpose_mul]
      _ = A := by rw [hKP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hle₂ : A.rank ≤ (Kᵀ * A * K).rank := by
    conv_lhs => rw [← hAeq]
    exact (Matrix.rank_mul_le_left _ P).trans (Matrix.rank_mul_le_right Pᵀ _)
  rw [← hfac]
  exact le_antisymm hle₁ hle₂

private lemma posSemidef_fromBlocks_border {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) (x : V → ℝ) :
    (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ x))
      (Matrix.replicateRow (Fin 1) (A *ᵥ x))
      (Matrix.of fun _ _ ↦ x ⬝ᵥ (A *ᵥ x))).PosSemidef := by
  classical
  let K : Matrix V (V ⊕ Fin 1) ℝ :=
    Matrix.fromCols (1 : Matrix V V ℝ) (Matrix.replicateCol (Fin 1) x)
  rw [fromBlocks_border_eq_mul hA.1.isSymm x]
  have hK : Kᴴ = Kᵀ := Matrix.conjTranspose_eq_transpose_of_trivial K
  rw [← hK]
  exact hA.conjTranspose_mul_mul_same K

private lemma zero_mem_hollowSymmPattern_top_fin_one :
    (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ hollowSymmPattern (⊤ : SimpleGraph (Fin 1)) ℝ := by
  rw [mem_hollowSymmPattern_top_iff]
  refine ⟨Matrix.isSymm_zero, IsHollow.zero, fun i j hij ↦ ?_⟩
  exact (hij (Subsingleton.elim i j)).elim

private lemma fromBlocks_mem_hollowSymmPattern_join_top {V : Type*} {G : SimpleGraph V}
    {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) {u : V → ℝ} (hu : ∀ i, u i ≠ 0) :
    Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) u)
        (Matrix.replicateRow (Fin 1) u) (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ := by
  have hT : (Matrix.replicateCol (Fin 1) u)ᵀ = Matrix.replicateRow (Fin 1) u :=
    Matrix.transpose_replicateCol u
  rw [← hT]
  exact fromBlocks_mem_hollowSymmPattern_join hA zero_mem_hollowSymmPattern_top_fin_one
    (fun i _ ↦ hu i)

end BorderHelpers

/-! ### 3. Lemma 2.14 (`\label{l:Zm-domvtx}`) -/

section Lemma214

/-- **Lemma 2.14** (`\label{l:Zm-domvtx}`): Let `A` be a hollow real symmetric matrix with a
nonzero eigenvalue `lam` of multiplicity at least `2` and an eigenvector `w` for `lam` with all
entries nonzero. Then there exists `v` such that `v ⬝ᵥ (A *ᵥ v) = 0` and `(A *ᵥ v) i ≠ 0` for
every `i`; consequently the bordered matrix belongs to
`hollowSymmPattern ((matrixGraph A).join (⊤ : SimpleGraph (Fin 1))) ℝ` and has rank equal to
`A.rank`. -/
theorem exists_mulVec_dotProduct_eq_zero_join_top {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hhol : IsHollow A)
    {lam : ℝ} (hlam : lam ≠ 0) (hmul : 2 ≤ eigenvalueMultiplicity A lam)
    {w : V → ℝ} (hw : A *ᵥ w = lam • w) (hw_ne : ∀ i, w i ≠ 0) :
    ∃ v : V → ℝ, v ⬝ᵥ (A *ᵥ v) = 0 ∧ (∀ i, (A *ᵥ v) i ≠ 0) ∧
      let B : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ :=
        Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A *ᵥ v))
          (Matrix.replicateRow (Fin 1) (A *ᵥ v)) 0
      B ∈ hollowSymmPattern ((matrixGraph A).join (⊤ : SimpleGraph (Fin 1))) ℝ ∧
        B.rank = A.rank := by
  classical
  let hH : A.IsHermitian := isHermitian_of_isSymm hA
  let b := hH.eigenvectorBasis
  let S : Finset V := Finset.univ.filter fun k : V ↦ lam = hH.eigenvalues k
  have hS_card : 2 ≤ S.card := by
    have hcount : eigenvalueMultiplicity A lam = S.card := by
      rw [eigenvalueMultiplicity_def, symmSpectrum_eq_map_eigenvalues hA, Multiset.count_map]
      rfl
    omega
  have hneV : Nonempty V := by
    rw [← Fintype.card_pos_iff]
    have : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  let K : Submodule ℝ (EuclideanSpace ℝ V) :=
    Submodule.span ℝ (Set.range fun k : S ↦ b k.1)
  have hbS_ortho : Orthonormal ℝ (fun k : S ↦ b k.1) :=
    b.orthonormal.comp _ Subtype.coe_injective
  have hK_finrank : Module.finrank ℝ K = S.card := by
    rw [finrank_span_eq_card hbS_ortho.linearIndependent, Fintype.card_coe]
  have hT_K : ∀ x ∈ K, A.toEuclideanLin x = lam • x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨k, hk⟩, rfl⟩ := hy
      have hkeq : hH.eigenvalues k = lam := (Finset.mem_filter.mp hk).2.symm
      ext i
      have hmv := congrFun (hH.mulVec_eigenvectorBasis k) i
      simpa [hkeq] using hmv
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add]
    | smul c _ _ ih => rw [map_smul, ih, smul_comm]
  let we : EuclideanSpace ℝ V := WithLp.toLp 2 w
  have hwe_ortho : ∀ k ∉ S, ⟪b k, we⟫_ℝ = 0 := by
    intro k hk
    have hne : hH.eigenvalues k ≠ lam :=
      fun heq ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm⟩)
    have hsym := isSymmetric_toEuclideanLin_iff.mpr hH
    have hTb : A.toEuclideanLin (b k) = hH.eigenvalues k • b k := by
      ext i
      exact congrFun (hH.mulVec_eigenvectorBasis k) i
    have hTwe : A.toEuclideanLin we = lam • we := by
      ext i
      exact congrFun hw i
    have hEq : hH.eigenvalues k * ⟪b k, we⟫_ℝ = lam * ⟪b k, we⟫_ℝ := by
      calc hH.eigenvalues k * ⟪b k, we⟫_ℝ
          = ⟪hH.eigenvalues k • b k, we⟫_ℝ := by rw [real_inner_smul_left]
        _ = ⟪A.toEuclideanLin (b k), we⟫_ℝ := by rw [hTb]
        _ = ⟪b k, A.toEuclideanLin we⟫_ℝ := hsym (b k) we
        _ = ⟪b k, lam • we⟫_ℝ := by rw [hTwe]
        _ = lam * ⟪b k, we⟫_ℝ := by rw [real_inner_smul_right]
    have hmul0 : (hH.eigenvalues k - lam) * ⟪b k, we⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)
  have hwe_K : we ∈ K := by
    rw [← b.sum_repr' we]
    have hsum : ∑ k : V, ⟪b k, we⟫_ℝ • b k = ∑ k ∈ S, ⟪b k, we⟫_ℝ • b k := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk
      simp [hwe_ortho k hk]
    rw [hsum, ← Finset.sum_coe_sort S]
    exact Submodule.sum_mem K fun k _ ↦
      K.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  have hwe_ne : we ≠ 0 := by
    obtain ⟨i₀⟩ := hneV
    intro h0
    have hwi : w i₀ = 0 := by
      simpa [we] using congrFun (congrArg WithLp.ofLp h0) i₀
    exact hw_ne i₀ hwi
  have hnorm_ne : ‖we‖ ≠ 0 := norm_ne_zero_iff.mpr hwe_ne
  let u₁ : EuclideanSpace ℝ V := ‖we‖⁻¹ • we
  have hu₁_K : u₁ ∈ K := K.smul_mem _ hwe_K
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
  have hu₁_ne : ∀ i, u₁.ofLp i ≠ 0 := fun i ↦ by
    change ‖we‖⁻¹ * w i ≠ 0
    exact mul_ne_zero (inv_ne_zero hnorm_ne) (hw_ne i)
  let j₀ : Fin S.card := ⟨0, by omega⟩
  let c₀ : Fin S.card → K := fun j ↦ if j.1 = 0 then ⟨u₁, hu₁_K⟩ else 0
  have hc₀_ortho : Orthonormal ℝ (({j₀} : Set (Fin S.card)).domRestrict c₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    simp only [Set.mem_singleton_iff] at hj₁ hj₂
    subst hj₁ hj₂
    simp only [Set.domRestrict_apply]
    dsimp [c₀, j₀]
    change ⟪u₁, u₁⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow]
  obtain ⟨c, hc0⟩ := hc₀_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [hK_finrank, Fintype.card_fin])
  have hc_zero : (c j₀ : EuclideanSpace ℝ V) = u₁ := by
    have h0 := hc0 j₀ (Set.mem_singleton j₀)
    change c j₀ = c₀ j₀ at h0
    simpa [c₀, j₀] using congrArg Subtype.val h0
  let u₂ : EuclideanSpace ℝ V := (c ⟨1, by omega⟩ : EuclideanSpace ℝ V)
  have hu₂_K : u₂ ∈ K := (c ⟨1, by omega⟩).2
  have hK_ortho : ∀ x ∈ K, ∀ k ∉ S, ⟪x, b k⟫_ℝ = 0 := by
    intro x hx k hk
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨s, hs⟩, rfl⟩ := hy
      have hsk : s ≠ k := fun h ↦ hk (h ▸ hs)
      exact b.orthonormal.2 hsk
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul r _ _ ih => rw [real_inner_smul_left, ih, mul_zero]
  let idx := Fin S.card ⊕ {k : V // k ∉ S}
  let f : idx → EuclideanSpace ℝ V :=
    Sum.elim (fun j ↦ (c j : EuclideanSpace ℝ V)) (fun k ↦ b k.1)
  have hf_ortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (j₁ | k₁) (j₂ | k₂)
    · have hc := (orthonormal_iff_ite.mp c.orthonormal) j₁ j₂
      have h1 : (Sum.inl j₁ : idx) = Sum.inl j₂ ↔ j₁ = j₂ :=
        ⟨fun h ↦ Sum.inl.inj h, congrArg Sum.inl⟩
      rw [if_congr h1 rfl rfl]
      simpa [f] using hc
    · simp only [f, Sum.elim_inl, Sum.elim_inr]
      rw [ite_eq_right_iff.mpr fun h ↦ (Sum.inl_ne_inr h).elim]
      exact hK_ortho (c j₁) (c j₁).2 k₂.1 k₂.2
    · simp only [f, Sum.elim_inr, Sum.elim_inl]
      rw [ite_eq_right_iff.mpr fun h ↦ (Sum.inr_ne_inl h).elim, real_inner_comm]
      exact hK_ortho (c j₂) (c j₂).2 k₁.1 k₁.2
    · have hb := (orthonormal_iff_ite.mp b.orthonormal) k₁.1 k₂.1
      have h2 : (Sum.inr k₁ : idx) = Sum.inr k₂ ↔ k₁.1 = k₂.1 :=
        ⟨fun h ↦ congrArg Subtype.val (Sum.inr.inj h), fun h ↦ congrArg Sum.inr (Subtype.ext h)⟩
      rw [if_congr h2 rfl rfl]
      simpa [f] using hb
  have hf_eig : ∀ x : idx, A.toEuclideanLin (f x) =
      (Sum.elim (fun _ ↦ lam) (fun k : {k : V // k ∉ S} ↦ hH.eigenvalues k.1) x) • f x := by
    rintro (j | k)
    · exact hT_K (c j) (c j).2
    · ext i
      exact congrFun (hH.mulVec_eigenvectorBasis k.1) i
  let a : ℝ → ℝ := fun t ↦ 2 * Real.sqrt 2 * t / (1 + t ^ 2)
  let d : ℝ → ℝ := fun t ↦ Real.sqrt 2 * (1 - t ^ 2) / (1 + t ^ 2)
  have had_sq : ∀ t : ℝ, a t ^ 2 + d t ^ 2 = 2 := fun t ↦ by
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [a, d]
    rw [div_pow, div_pow, ← add_div]
    rw [div_eq_iff (pow_ne_zero 2 hpos)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 * Real.sqrt 2 * t) ^ 2 + (Real.sqrt 2 * (1 - t ^ 2)) ^ 2
        = 4 * Real.sqrt 2 ^ 2 * t ^ 2 + Real.sqrt 2 ^ 2 * (1 - t ^ 2) ^ 2 := by ring
      _ = 4 * 2 * t ^ 2 + 2 * (1 - t ^ 2) ^ 2 := by rw [hsq2]
      _ = 2 * (1 + t ^ 2) ^ 2 := by ring
  let restK : EuclideanSpace ℝ V :=
    ∑ j : Fin (S.card - 2), (c ⟨j.1 + 2, by omega⟩ : EuclideanSpace ℝ V)
  let restO : EuclideanSpace ℝ V := ∑ k : {k : V // k ∉ S}, b k.1
  let rest : EuclideanSpace ℝ V := restK + restO
  let vE : ℝ → EuclideanSpace ℝ V := fun t ↦ a t • u₁ + d t • u₂ + rest
  let v : ℝ → V → ℝ := fun t ↦ (vE t).ofLp
  let μ : idx → ℝ := Sum.elim (fun _ ↦ lam) (fun k : {k : V // k ∉ S} ↦ hH.eigenvalues k.1)
  let α : ℝ → idx → ℝ := fun t ↦
    Sum.elim
      (fun j : Fin S.card ↦ if j.1 = 0 then a t else if j.1 = 1 then d t else 1)
      (fun _ ↦ 1)
  have hvE_sum : ∀ t : ℝ, vE t = ∑ x : idx, α t x • f x := fun t ↦ by
    rw [Fintype.sum_sum_type]
    have hL : (∑ j : Fin S.card, α t (Sum.inl j) • f (Sum.inl j)) =
        a t • u₁ + d t • u₂ + restK := by
      let e : Fin (2 + (S.card - 2)) ≃ Fin S.card := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_two]
      have h0 : e (Fin.castAdd (S.card - 2) 0) = j₀ := Fin.ext rfl
      have h1 : e (Fin.castAdd (S.card - 2) 1) = ⟨1, by omega⟩ := Fin.ext rfl
      have h0' : α t (Sum.inl (e (Fin.castAdd (S.card - 2) 0))) •
          f (Sum.inl (e (Fin.castAdd (S.card - 2) 0))) = a t • u₁ := by
        rw [h0]
        simp [α, f, j₀, hc_zero]
      have h1' : α t (Sum.inl (e (Fin.castAdd (S.card - 2) 1))) •
          f (Sum.inl (e (Fin.castAdd (S.card - 2) 1))) = d t • u₂ := by
        rw [h1]
        simp [α, f, u₂]
      have htail : (∑ j : Fin (S.card - 2),
          α t (Sum.inl (e (Fin.natAdd 2 j))) • f (Sum.inl (e (Fin.natAdd 2 j)))) = restK := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hval : (e (Fin.natAdd 2 j)).1 = j.1 + 2 := by simp [e, Nat.add_comm]
        have heq : e (Fin.natAdd 2 j) = ⟨j.1 + 2, by omega⟩ := Fin.ext hval
        simp [α, f, heq]
      rw [h0', h1', htail, add_assoc]
    have hR : (∑ k : {k : V // k ∉ S}, α t (Sum.inr k) • f (Sum.inr k)) = restO := by
      simp [α, f, restO]
    rw [hL, hR]
    dsimp [vE, rest]
    abel
  have hv_dot : ∀ t : ℝ, v t ⬝ᵥ (A *ᵥ v t) = 0 := fun t ↦ by
    have hdot_inner : v t ⬝ᵥ (A *ᵥ v t) = ⟪vE t, A.toEuclideanLin (vE t)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toLpLin_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact mul_comm _ _
    have hTv : A.toEuclideanLin (vE t) = ∑ x : idx, (α t x * μ x) • f x := by
      rw [hvE_sum t, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, hf_eig x, smul_smul]
    rw [hdot_inner, hTv, hvE_sum t, hf_ortho.inner_sum]
    simp only [starRingEnd_apply, star_trivial]
    rw [Fintype.sum_sum_type]
    have hL : (∑ j : Fin S.card, α t (Sum.inl j) * (α t (Sum.inl j) * μ (Sum.inl j))) =
        ∑ k ∈ S, hH.eigenvalues k := by
      let e : Fin (2 + (S.card - 2)) ≃ Fin S.card := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_two]
      have h0 : e (Fin.castAdd (S.card - 2) 0) = ⟨0, by omega⟩ := Fin.ext rfl
      have h1 : e (Fin.castAdd (S.card - 2) 1) = ⟨1, by omega⟩ := Fin.ext rfl
      have htail : (∑ j : Fin (S.card - 2),
          α t (Sum.inl (e (Fin.natAdd 2 j))) *
            (α t (Sum.inl (e (Fin.natAdd 2 j))) * μ (Sum.inl (e (Fin.natAdd 2 j))))) =
          ((S.card : ℝ) - 2) * lam := by
        have hterm : ∀ j : Fin (S.card - 2),
            α t (Sum.inl (e (Fin.natAdd 2 j))) *
              (α t (Sum.inl (e (Fin.natAdd 2 j))) * μ (Sum.inl (e (Fin.natAdd 2 j)))) = lam := by
          intro j
          have hval : (e (Fin.natAdd 2 j)).1 = j.1 + 2 := by simp [e, Nat.add_comm]
          simp [α, μ, hval]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub hS_card]
        norm_num
      have h01 : α t (Sum.inl (e (Fin.castAdd (S.card - 2) 0))) *
            (α t (Sum.inl (e (Fin.castAdd (S.card - 2) 0))) *
              μ (Sum.inl (e (Fin.castAdd (S.card - 2) 0)))) +
          α t (Sum.inl (e (Fin.castAdd (S.card - 2) 1))) *
            (α t (Sum.inl (e (Fin.castAdd (S.card - 2) 1))) *
              μ (Sum.inl (e (Fin.castAdd (S.card - 2) 1)))) =
          (a t ^ 2 + d t ^ 2) * lam := by
        rw [h0, h1]
        simp only [α, μ, Sum.elim_inl, ↓reduceIte, one_ne_zero]
        ring
      rw [h01, had_sq t, htail]
      have hS_sum : (∑ k ∈ S, hH.eigenvalues k) = (S.card : ℝ) * lam := by
        calc ∑ k ∈ S, hH.eigenvalues k = ∑ _ ∈ S, lam :=
              Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2.symm
          _ = (S.card : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hS_sum]
      ring
    have hR : (∑ k : {k : V // k ∉ S}, α t (Sum.inr k) * (α t (Sum.inr k) * μ (Sum.inr k))) =
        ∑ k ∈ Finset.univ \ S, hH.eigenvalues k := by
      have heq : (∑ k : {k : V // k ∉ S},
          α t (Sum.inr k) * (α t (Sum.inr k) * μ (Sum.inr k))) =
          ∑ k : {k : V // k ∉ S}, hH.eigenvalues k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [α, μ]
      rw [heq, ← Finset.sum_subtype (Finset.univ \ S) (fun x ↦ by simp) hH.eigenvalues]
    rw [hL, hR, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
    have htr : (∑ k : V, hH.eigenvalues k) = (symmSpectrum A).sum := by
      have htr' : A.trace = ∑ k : V, hH.eigenvalues k := by
        simpa using hH.trace_eq_sum_eigenvalues
      rw [← htr', ← sum_symmSpectrum hA]
    rw [htr, sum_symmSpectrum_eq_zero_of_isHollow hA hhol]
  let r₀ : V → ℝ := A *ᵥ rest.ofLp
  let P : V → ℝ[X] := fun i ↦
    C (r₀ i - Real.sqrt 2 * lam * u₂.ofLp i) * X ^ 2 +
      C (2 * Real.sqrt 2 * lam * u₁.ofLp i) * X +
      C (r₀ i + Real.sqrt 2 * lam * u₂.ofLp i)
  have hP_ne : ∀ i : V, P i ≠ 0 := fun i h0 ↦ by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hcoeff
    norm_num at hcoeff
    rcases hcoeff with rfl | h0
    · exact hlam rfl
    · exact hu₁_ne i h0
  have hP_eval : ∀ (i : V) (t : ℝ), (P i).eval t = (1 + t ^ 2) * (A *ᵥ v t) i := fun i t ↦ by
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hAu₁ : A *ᵥ u₁.ofLp = lam • u₁.ofLp := by
      have := hT_K u₁ hu₁_K
      exact congrArg WithLp.ofLp this
    have hAu₂ : A *ᵥ u₂.ofLp = lam • u₂.ofLp := by
      have := hT_K u₂ hu₂_K
      exact congrArg WithLp.ofLp this
    have hAv : (A *ᵥ v t) i = a t * (lam * u₁.ofLp i) + d t * (lam * u₂.ofLp i) + r₀ i := by
      have hvec : A *ᵥ v t = a t • (A *ᵥ u₁.ofLp) + d t • (A *ᵥ u₂.ofLp) + r₀ := by
        dsimp [v, vE, r₀]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [congrFun hvec i, hAu₁, hAu₂]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hAv]
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    dsimp [a, d]
    field_simp [hpos]
    ring
  let bad : Finset ℝ := Finset.univ.biUnion fun i : V ↦ (P i).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hAv_ne : ∀ i : V, (A *ᵥ v t) i ≠ 0 := fun i hzero ↦ by
    have hroot : (P i).IsRoot t := by rw [Polynomial.IsRoot, hP_eval i t, hzero, mul_zero]
    have hmem : t ∈ bad := by
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr ?_⟩
      exact (Polynomial.mem_roots (hP_ne i)).mpr hroot
    exact ht hmem
  refine ⟨v t, hv_dot t, hAv_ne, ?_, ?_⟩
  · exact fromBlocks_mem_hollowSymmPattern_join_top (mem_hollowSymmPattern_matrixGraph hA hhol)
      hAv_ne
  · have hbr : (0 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of fun _ _ ↦ v t ⬝ᵥ (A *ᵥ v t) := by
      ext _ _; exact (hv_dot t).symm
    rw [hbr]
    exact rank_fromBlocks_border hA (v t)

end Lemma214

/-! ### 4. Lemma 2.15, Repaired Corollary 2.16, and Errata #2 Counterexample -/

section Lemma215AndCor216

private lemma posSemidef_add_neg_head_of_ne_bot {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {μ₁ : ℝ} {μs : List ℝ}
    (hdist : distinctEigenvalues A = μ₁ :: μs) :
    0 < -μ₁ ∧ (A + (-μ₁) • (1 : Matrix V V ℝ)).PosSemidef := by
  have ⟨hApat, hAhol⟩ := mem_hollowSymmPattern_iff.mp hA
  have hAne : A ≠ 0 := by
    intro h0
    apply hG
    ext u v
    rw [SimpleGraph.bot_adj, iff_false]
    intro huv
    have hne : u ≠ v := G.ne_of_adj huv
    have hnz : A u v ≠ 0 := (hApat.2 u v hne).mpr huv
    simp [h0] at hnz
  have hμ₁_le : ∀ lam ∈ symmSpectrum A, μ₁ ≤ lam := fun lam hlam ↦ by
    rw [← mem_distinctEigenvalues_iff, hdist, List.mem_cons] at hlam
    rcases hlam with rfl | hmem
    · exact le_rfl
    · have hp := pairwise_lt_distinctEigenvalues A
      rw [hdist, List.pairwise_cons] at hp
      exact (hp.1 lam hmem).le
  have hμ₁_neg : μ₁ < 0 := by
    by_contra! hnonneg
    have hH := isHermitian_of_isSymm hApat.1
    have hsum_eig : ∑ i : V, hH.eigenvalues i = 0 := by
      have htr' : A.trace = ∑ k : V, hH.eigenvalues k := by
        simpa using hH.trace_eq_sum_eigenvalues
      rw [← htr', ← sum_symmSpectrum hApat.1,
        sum_symmSpectrum_eq_zero_of_isHollow hApat.1 hAhol]
    have heig_nonneg : ∀ i ∈ (Finset.univ : Finset V), 0 ≤ hH.eigenvalues i := fun i _ ↦ by
      refine hnonneg.trans (hμ₁_le (hH.eigenvalues i) ?_)
      rw [symmSpectrum_eq_map_eigenvalues hApat.1]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    have heig0 : ∀ i : V, hH.eigenvalues i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg heig_nonneg).mp hsum_eig i (Finset.mem_univ i)
    exact hAne (hH.eigenvalues_eq_zero_iff.mp (funext heig0))
  have hμ_pos : 0 < -μ₁ := neg_pos.mpr hμ₁_neg
  have hshift_symm : (A + (-μ₁) • (1 : Matrix V V ℝ)).IsSymm :=
    hApat.1.add (Matrix.isSymm_one.smul (-μ₁))
  have hH' := isHermitian_of_isSymm hshift_symm
  have hpsd : (A + (-μ₁) • (1 : Matrix V V ℝ)).PosSemidef := by
    rw [hH'.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
    intro i
    simp only [Pi.zero_apply]
    have hmem : hH'.eigenvalues i ∈ symmSpectrum (A + (-μ₁) • (1 : Matrix V V ℝ)) := by
      rw [symmSpectrum_eq_map_eigenvalues hshift_symm]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [symmSpectrum_add_smul_one hApat.1 (-μ₁), Multiset.mem_map] at hmem
    obtain ⟨lam, hlam, hlameq⟩ := hmem
    have hle := hμ₁_le lam hlam
    linarith
  exact ⟨hμ_pos, hpsd⟩

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {x : V → ℝ} (hx : x ⬝ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  by_contra hne
  let y : V → ℝ := A *ᵥ x
  have hyy : 0 < y ⬝ᵥ y := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) fun h ↦
      hne (funext fun i ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (y j)).mp h.symm i
      (Finset.mem_univ i)
  have hyAy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by simpa using hA.dotProduct_mulVec_nonneg y
  let c : ℝ := y ⬝ᵥ (A *ᵥ y)
  let t : ℝ := -(y ⬝ᵥ y) / (c + 1)
  have hquad : 0 ≤ (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) := by
    simpa using hA.dotProduct_mulVec_nonneg (x + t • y)
  have hyAx : y ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ y := rfl
  have hxAy : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := by
    calc x ⬝ᵥ (A *ᵥ y) = (x ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec x A y
      _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ x) ⬝ᵥ y := by rw [hA.1.isSymm.eq]
      _ = y ⬝ᵥ y := rfl
  have hexp : (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) =
      2 * t * (y ⬝ᵥ y) + t ^ 2 * c := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hyAx, hxAy]
    dsimp [c]
    ring
  rw [hexp] at hquad
  have hc1 : 0 < c + 1 := by linarith
  have hneg : 2 * t * (y ⬝ᵥ y) + t ^ 2 * c < 0 := by
    dsimp [t]
    have hcalc : 2 * (-(y ⬝ᵥ y) / (c + 1)) * (y ⬝ᵥ y) +
        (-(y ⬝ᵥ y) / (c + 1)) ^ 2 * c =
        -((y ⬝ᵥ y) ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
      field_simp [hc1.ne']
      ring
    rw [hcalc]
    have hnum : 0 < (y ⬝ᵥ y) ^ 2 * (c + 2) := mul_pos (sq_pos_of_pos hyy) (by linarith)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hc1)
  linarith

private lemma head?_orderedMultiplicityList_eq_some {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (μ : ℝ) (hhead : (distinctEigenvalues A).head? = some μ) :
    (orderedMultiplicityList A).head? = some (eigenvalueMultiplicity A μ) := by
  rw [orderedMultiplicityList_def, List.head?_map, hhead, Option.map_some]

private lemma exists_mem_hollowSymmPattern_join_top_of_ne_bot {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    {μ₁ : ℝ} (hhead : (distinctEigenvalues A).head? = some μ₁) :
    ∃ B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ,
      (orderedMultiplicityList B).head? = some (eigenvalueMultiplicity A μ₁ + 1) ∧
        eigenvalueMultiplicity A μ₁ + 1 ≤
          maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) := by
  classical
  have ⟨hApat, hAhol⟩ := mem_hollowSymmPattern_iff.mp hA
  cases hdist : distinctEigenvalues A with
  | nil =>
    rw [hdist] at hhead
    simp at hhead
  | cons μ₀ μs =>
    rw [hdist, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hμ_pos, hpsd'⟩ := posSemidef_add_neg_head_of_ne_bot hG hA hdist
    let μ : ℝ := -μ₀
    let A' : Matrix V V ℝ := A + μ • (1 : Matrix V V ℝ)
    have hA'_diag : ∀ i : V, A' i i = μ := fun i ↦ by
      simp [A', isHollow_iff.mp hAhol i]
    have hdual : ∀ i : V, ∃ x : V → ℝ, (A' *ᵥ x) i ≠ 0 := fun i ↦ by
      refine ⟨Pi.single i 1, ?_⟩
      have hmv : (A' *ᵥ Pi.single i (1 : ℝ)) i = μ := by
        rw [Matrix.mulVec_single_one]
        exact hA'_diag i
      rw [hmv]
      exact hμ_pos.ne'
    let f : V → Module.Dual ℝ (V → ℝ) := fun i ↦
      { toFun := fun x ↦ (A' *ᵥ x) i
        map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
    obtain ⟨x₀, hx₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hdual
    have hx₀_ne : ∀ i : V, (A' *ᵥ x₀) i ≠ 0 := hx₀
    have hA'x₀_ne : A' *ᵥ x₀ ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      intro h0
      exact hx₀_ne i₀ (congrFun h0 i₀)
    have hdot_nonneg : 0 ≤ x₀ ⬝ᵥ (A' *ᵥ x₀) := by
      dsimp [A', μ]
      simpa using hpsd'.dotProduct_mulVec_nonneg x₀
    have hdot_pos : 0 < x₀ ⬝ᵥ (A' *ᵥ x₀) := by
      refine lt_of_le_of_ne hdot_nonneg fun h0 ↦ ?_
      exact hA'x₀_ne (posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hpsd' h0.symm)
    let c : ℝ := Real.sqrt (μ / (x₀ ⬝ᵥ (A' *ᵥ x₀)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hμ_pos hdot_pos)
    let x : V → ℝ := c • x₀
    have hx_ne : ∀ i : V, (A' *ᵥ x) i ≠ 0 := fun i ↦ by
      rw [Matrix.mulVec_smul]
      exact mul_ne_zero hc_pos.ne' (hx₀_ne i)
    have hx_dot : x ⬝ᵥ (A' *ᵥ x) = μ := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, Real.sq_sqrt (div_pos hμ_pos hdot_pos).le,
        div_mul_cancel₀ _ hdot_pos.ne']
    let B' : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks A' (Matrix.replicateCol (Fin 1) (A' *ᵥ x))
        (Matrix.replicateRow (Fin 1) (A' *ᵥ x)) (Matrix.of fun _ _ ↦ x ⬝ᵥ (A' *ᵥ x))
    let B : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ := B' - μ • (1 : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ)
    have hB_block : B = Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) (A' *ᵥ x))
        (Matrix.replicateRow (Fin 1) (A' *ᵥ x)) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext (i | i) (j | j)
      · simp [B, B', A', Matrix.one_apply, Sum.inl.injEq]
      · simp [B, B']
      · simp [B, B']
      · have hij : i = j := Subsingleton.elim i j
        subst hij
        simp [B, B', hx_dot]
    have hB_mem : B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ := by
      rw [hB_block]
      exact fromBlocks_mem_hollowSymmPattern_join_top hA hx_ne
    have hB'_psd : B'.PosSemidef := posSemidef_fromBlocks_border hpsd' x
    have hB'_rank : B'.rank = A'.rank := rank_fromBlocks_border hpsd'.1.isSymm x
    have hmult_B : eigenvalueMultiplicity B (-μ) = eigenvalueMultiplicity A μ₀ + 1 := by
      have hB_neg : B = B' - μ • (1 : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ) := rfl
      have h1 : eigenvalueMultiplicity B (-μ) = eigenvalueMultiplicity B' 0 := by
        calc eigenvalueMultiplicity B (-μ)
            = eigenvalueMultiplicity (B' - μ • 1) (0 - μ) := by simp [hB_neg]
          _ = eigenvalueMultiplicity B' 0 :=
              eigenvalueMultiplicity_sub_smul_one hB'_psd.1.isSymm μ 0
      have h2 : eigenvalueMultiplicity B' 0 = Fintype.card (V ⊕ Fin 1) - B'.rank :=
        eigenvalueMultiplicity_zero hB'_psd.1.isSymm
      have h3 : eigenvalueMultiplicity A μ₀ = Fintype.card V - A'.rank := by
        calc eigenvalueMultiplicity A μ₀
            = eigenvalueMultiplicity (A + μ • 1) (μ₀ + μ) :=
              (eigenvalueMultiplicity_add_smul_one hApat.1 μ μ₀).symm
          _ = eigenvalueMultiplicity A' 0 := by simp [A', μ]
          _ = Fintype.card V - A'.rank := eigenvalueMultiplicity_zero hpsd'.1.isSymm
      have hrank_le : A'.rank ≤ Fintype.card V := A'.rank_le_card_width
      rw [h1, h2, hB'_rank, Fintype.card_sum, Fintype.card_fin]
      omega
    have hB_le : ∀ lam ∈ symmSpectrum B, -μ ≤ lam := fun lam hlam ↦ by
      rw [show B = B' - μ • (1 : Matrix (V ⊕ Fin 1) (V ⊕ Fin 1) ℝ) from rfl,
        symmSpectrum_sub_smul_one hB'_psd.1.isSymm μ, Multiset.mem_map] at hlam
      obtain ⟨lam', hlam', rfl⟩ := hlam
      rw [symmSpectrum_eq_map_eigenvalues hB'_psd.1.isSymm, Multiset.mem_map] at hlam'
      obtain ⟨i, _, rfl⟩ := hlam'
      have hnn := hB'_psd.eigenvalues_nonneg i
      linarith
    have hB_head : (distinctEigenvalues B).head? = some (-μ) := by
      have hmem : -μ ∈ distinctEigenvalues B := by
        rw [mem_distinctEigenvalues_iff, ← eigenvalueMultiplicity_pos_iff, hmult_B]
        omega
      cases hdB : distinctEigenvalues B with
      | nil => simp [hdB] at hmem
      | cons b₀ bs =>
        rw [List.head?_cons, Option.some.injEq]
        rw [hdB, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · rfl
        · have hp := pairwise_lt_distinctEigenvalues B
          rw [hdB, List.pairwise_cons] at hp
          have hlt : b₀ < -μ := hp.1 (-μ) hmem'
          have hb₀_ge : -μ ≤ b₀ := hB_le b₀ (mem_distinctEigenvalues_iff.mp (by rw [hdB]; simp))
          linarith
    refine ⟨B, hB_mem, ?_, ?_⟩
    · rw [head?_orderedMultiplicityList_eq_some B (-μ) hB_head, hmult_B]
    · rw [← hmult_B]
      exact eigenvalueMultiplicity_le_maxHollowMultiplicity hB_mem (-μ)

/-- **Lemma 2.15** (`\label{l:MMo-domvtx}`): If `G` has no isolated vertices and
`m :: ms ∈ hollowOrderedMultiplicityLists G`, then there exists
`B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ` whose ordered multiplicity list starts
with `m + 1`, and consequently `m + 1 ≤ maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1)))`.
-/
theorem exists_mem_hollowSymmPattern_join_top_head_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v)
    {m : ℕ} {ms : List ℕ} (hm : m :: ms ∈ hollowOrderedMultiplicityLists G) :
    ∃ B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ,
      (orderedMultiplicityList B).head? = some (m + 1) ∧
        m + 1 ≤ maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) := by
  have hG : G ≠ ⊥ := by
    intro hbot
    obtain ⟨v⟩ := ‹Nonempty V›
    exact hiso v (hbot ▸ SimpleGraph.IsIsolated.bot)
  rw [mem_hollowOrderedMultiplicityLists_iff] at hm
  obtain ⟨A, hA, homl⟩ := hm
  have hne_dist : distinctEigenvalues A ≠ [] := by
    intro hnil
    have hnil' : orderedMultiplicityList A = [] := by
      rw [orderedMultiplicityList_def, hnil, List.map_nil]
    rw [homl] at hnil'
    simp at hnil'
  cases hd : distinctEigenvalues A with
  | nil => exact (hne_dist hd).elim
  | cons μ₀ μs =>
    have hhead_oml : (orderedMultiplicityList A).head? = some (eigenvalueMultiplicity A μ₀) :=
      head?_orderedMultiplicityList_eq_some A μ₀ (by rw [hd]; rfl)
    rw [homl, List.head?_cons, Option.some.injEq] at hhead_oml
    have hres := exists_mem_hollowSymmPattern_join_top_of_ne_bot hG hA (by rw [hd]; rfl)
    simpa [← hhead_oml] using hres

private lemma eigenvalueMultiplicity_le_submatrix_add_one {V W : Type*} [Fintype V] [Fintype W]
    (f : V ↪ W) (hcard : Fintype.card V + 1 = Fintype.card W) {B : Matrix W W ℝ}
    (hB : B.IsSymm) (μ : ℝ) :
    eigenvalueMultiplicity B μ ≤ eigenvalueMultiplicity (B.submatrix f f) μ + 1 := by
  classical
  let hBH : B.IsHermitian := isHermitian_of_isSymm hB
  let hAH : (B.submatrix f f).IsHermitian := hBH.submatrix f
  have hinter : Matrix.Interlaces hAH hBH := Matrix.Interlaces.submatrix hBH f
  let SB : Finset (Fin (Fintype.card W)) :=
    Finset.univ.filter fun j ↦ μ = hBH.eigenvaluesInc j
  let SA : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ μ = hAH.eigenvaluesInc i
  have hcardB : eigenvalueMultiplicity B μ = SB.card := by
    rw [eigenvalueMultiplicity_def, symmSpectrum_eq_map_eigenvaluesInc hB, Multiset.count_map]
    rfl
  have hcardA : eigenvalueMultiplicity (B.submatrix f f) μ = SA.card := by
    rw [eigenvalueMultiplicity_def, symmSpectrum_eq_map_eigenvaluesInc (hB.submatrix f),
      Multiset.count_map]
    have heq : (isHermitian_of_isSymm (hB.submatrix f)).eigenvaluesInc = hAH.eigenvaluesInc :=
      Matrix.IsHermitian.eigenvaluesInc_congr rfl _ _
    simp only [heq]
    rfl
  rw [hcardB, hcardA]
  by_cases h1 : SB.card ≤ 1
  · omega
  · have hne : SB.Nonempty := Finset.card_pos.mp (by omega)
    have hV_pos : 1 ≤ Fintype.card V := by
      have : SB.card ≤ Fintype.card W := by simpa [Fintype.card_fin] using Finset.card_le_univ SB
      omega
    let jmax := SB.max' hne
    let T := SB.erase jmax
    have hT_card : T.card + 1 = SB.card := Finset.card_erase_add_one (SB.max'_mem hne)
    have hlt_max : ∀ j ∈ T, j < jmax := fun j hj ↦
      lt_of_le_of_ne (SB.le_max' j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
    have hT_le : T.card ≤ SA.card := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ ⟨min j.1 (Fintype.card V - 1), by omega⟩)
        (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      · have hjlt : j < jmax := hlt_max j hj
        have hjV : j.1 < Fintype.card V := by
          have hjmax : jmax.1 < Fintype.card W := jmax.2
          have : j.1 < jmax.1 := hjlt
          omega
        let i : Fin (Fintype.card V) := ⟨j.1, hjV⟩
        have hieq : (⟨min j.1 (Fintype.card V - 1), by omega⟩ : Fin (Fintype.card V)) = i := by
          ext; dsimp [i]; omega
        dsimp only
        rw [Finset.mem_coe, hieq, Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        have hj_mem : j ∈ SB := Finset.mem_of_mem_erase hj
        have hlow : hBH.eigenvaluesInc (Fin.castLE hinter.card_le i) = μ := by
          have hcast : Fin.castLE hinter.card_le i = j := by ext; rfl
          rw [hcast]
          exact (Finset.mem_filter.mp hj_mem).2.symm
        have hj1_le : (⟨i.1 + (Fintype.card W - Fintype.card V), by
            have := i.2; omega⟩ : Fin (Fintype.card W)) ≤ jmax := by
          simp only [Fin.le_def, i]
          have : j.1 < jmax.1 := hjlt
          omega
        have hup : hBH.eigenvaluesInc ⟨i.1 + (Fintype.card W - Fintype.card V), by
            have := i.2; omega⟩ ≤ μ := by
          calc hBH.eigenvaluesInc ⟨i.1 + (Fintype.card W - Fintype.card V), by
                have := i.2; omega⟩
              ≤ hBH.eigenvaluesInc jmax := hBH.eigenvaluesInc_mono hj1_le
            _ = μ := (Finset.mem_filter.mp (SB.max'_mem hne)).2.symm
        exact (le_antisymm ((hinter.eigenvaluesInc_le i).trans hup)
          (hlow ▸ hinter.le_eigenvaluesInc i)).symm
      · have hj₁_lt : j₁.1 < Fintype.card V := by
          have := (hlt_max j₁ hj₁ : j₁ < jmax); have := jmax.2; omega
        have hj₂_lt : j₂.1 < Fintype.card V := by
          have := (hlt_max j₂ hj₂ : j₂ < jmax); have := jmax.2; omega
        have hval := congrArg Fin.val heq
        dsimp at hval
        ext; omega
    omega

/-- **Repaired Corollary 2.16** (`\label{c:domvtx}`): Suppose `G ≠ ⊥` on a finite nonempty vertex
type `V`, and suppose `maxHollowMultiplicity G` is attained at the smallest eigenvalue `μ₁(A)` of
some `A ∈ hollowSymmPattern G ℝ`. Then
`maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) = maxHollowMultiplicity G + 1`. -/
theorem maxHollowMultiplicity_join_top_eq_add_one {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G ≠ ⊥)
    (hmax : ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ,
      (distinctEigenvalues A).head? = some μ ∧
        maxHollowMultiplicity G = eigenvalueMultiplicity A μ) :
    maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) = maxHollowMultiplicity G + 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxHollowMultiplicity_le_iff]
    intro B hB lam
    have ⟨hBpat, hBhol⟩ := mem_hollowSymmPattern_iff.mp hB
    let f : V ↪ V ⊕ Fin 1 := ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : B.submatrix f f ∈ hollowSymmPattern G ℝ := by
      rw [mem_hollowSymmPattern_iff, SimpleGraph.mem_symmPattern_iff]
      refine ⟨⟨hBpat.1.submatrix f, fun i j hij ↦ ?_⟩, hBhol.submatrix f⟩
      simpa [f] using hBpat.2 (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)
    have hcard : Fintype.card V + 1 = Fintype.card (V ⊕ Fin 1) := by
      rw [Fintype.card_sum, Fintype.card_fin]
    have hle₁ := eigenvalueMultiplicity_le_submatrix_add_one f hcard hBpat.1 lam
    have hle₂ := eigenvalueMultiplicity_le_maxHollowMultiplicity hsub lam
    omega
  · obtain ⟨A, hA, μ, hhead, hmult⟩ := hmax
    obtain ⟨_, _, _, hge⟩ := exists_mem_hollowSymmPattern_join_top_of_ne_bot hG hA hhead
    omega

/-- **Errata #2 Counterexample**: For `G = (⊥ : SimpleGraph (Fin 3))`, there exists
`A ∈ hollowSymmPattern G ℝ` (`A = 0`) attaining `maxHollowMultiplicity G = 3` at its smallest
eigenvalue `μ = 0`, yet `maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) = 2 ≠ 4`,
showing that the hypothesis `G ≠ ⊥` in Corollary 2.16 is essential. -/
theorem bot_fin3_counterexample_maxHollowMultiplicity_join_top :
    let G : SimpleGraph (Fin 3) := ⊥
    (∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ,
      (distinctEigenvalues A).head? = some μ ∧
        maxHollowMultiplicity G = eigenvalueMultiplicity A μ) ∧
      maxHollowMultiplicity G = 3 ∧
      maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) = 2 ∧
      maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) ≠
        maxHollowMultiplicity G + 1 := by
  intro G
  have h0_mem : (0 : Matrix (Fin 3) (Fin 3) ℝ) ∈ hollowSymmPattern G ℝ := by
    rw [mem_hollowSymmPattern_bot_iff]
  have h0_dist : distinctEigenvalues (0 : Matrix (Fin 3) (Fin 3) ℝ) = [0] := by
    rw [distinctEigenvalues_def, symmSpectrum_zero]
    have hfin : (Multiset.replicate (Fintype.card (Fin 3)) (0 : ℝ)).toFinset = {(0 : ℝ)} := by
      ext x; simp
    rw [hfin, Finset.sort_singleton]
  have h0_mult : eigenvalueMultiplicity (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 3 := by
    rw [eigenvalueMultiplicity_def, symmSpectrum_zero, Multiset.count_replicate_self,
      Fintype.card_fin]
  have hmaxG : maxHollowMultiplicity G = 3 := by
    refine le_antisymm ?_ ?_
    · simpa using maxHollowMultiplicity_le_card G
    · calc 3 = eigenvalueMultiplicity (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 := h0_mult.symm
        _ ≤ maxHollowMultiplicity G := eigenvalueMultiplicity_le_maxHollowMultiplicity h0_mem 0
  have hwitG : ∃ A ∈ hollowSymmPattern G ℝ, ∃ μ : ℝ,
      (distinctEigenvalues A).head? = some μ ∧
        maxHollowMultiplicity G = eigenvalueMultiplicity A μ :=
    ⟨0, h0_mem, 0, by rw [h0_dist]; rfl, by rw [hmaxG, h0_mult]⟩
  have hrank_le : ∀ B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ,
      B.rank ≤ 2 := fun B hB ↦ by
    have ⟨hBpat, hBhol⟩ := mem_hollowSymmPattern_iff.mp hB
    let b : Fin 3 → ℝ := fun i ↦ B (Sum.inl i) (Sum.inr 0)
    let u₁ : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim b 0
    let u₂ : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim 0 1
    let L : Matrix (Fin 3 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromCols (Matrix.replicateCol (Fin 1) u₁) (Matrix.replicateCol (Fin 1) u₂)
    let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
      Matrix.fromRows (Matrix.replicateRow (Fin 1) u₂) (Matrix.replicateRow (Fin 1) u₁)
    have hBeq : B = L * R := by
      rw [show L * R = Matrix.replicateCol (Fin 1) u₁ * Matrix.replicateRow (Fin 1) u₂ +
          Matrix.replicateCol (Fin 1) u₂ * Matrix.replicateRow (Fin 1) u₁ from
        Matrix.fromCols_mul_fromRows _ _ _ _]
      ext (i | i) (j | j)
      · have h0 : B (Sum.inl i) (Sum.inl j) = 0 := by
          rcases eq_or_ne i j with rfl | hij
          · exact isHollow_iff.mp hBhol (Sum.inl i)
          · exact not_ne_iff.mp ((hBpat.2 (Sum.inl i) (Sum.inl j)
              (Sum.inl_injective.ne hij)).not.mpr (by simp [G]))
        simp [h0, Matrix.mul_apply, u₁, u₂]
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp [Matrix.mul_apply, u₁, u₂, b]
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hsym := hBpat.1.apply (Sum.inl j) (Sum.inr 0)
        simp [Matrix.mul_apply, u₁, u₂, b, hsym]
      · have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi hj
        have h0 : B (Sum.inr 0) (Sum.inr 0) = 0 := isHollow_iff.mp hBhol (Sum.inr 0)
        simp [h0, Matrix.mul_apply, u₁, u₂]
    rw [hBeq]
    have hL := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
    simpa using hL
  have hmult_le : ∀ B ∈ hollowSymmPattern (G.join (⊤ : SimpleGraph (Fin 1))) ℝ,
      ∀ μ : ℝ, eigenvalueMultiplicity B μ ≤ 2 := fun B hB μ ↦ by
    have ⟨hBpat, hBhol⟩ := mem_hollowSymmPattern_iff.mp hB
    let b : Fin 3 → ℝ := fun i ↦ B (Sum.inl i) (Sum.inr 0)
    have hb0 : b 0 ≠ 0 := (hBpat.2 (Sum.inl 0) (Sum.inr 0) Sum.inl_ne_inr).mpr (by simp)
    have hs_pos : 0 < ∑ i : Fin 3, b i ^ 2 := by
      have h0 : 0 < b 0 ^ 2 := sq_pos_of_ne_zero hb0
      have hrest : ∀ i : Fin 3, 0 ≤ b i ^ 2 := fun i ↦ sq_nonneg (b i)
      rw [Fin.sum_univ_three]
      linarith [hrest 1, hrest 2]
    let r : ℝ := Real.sqrt (∑ i : Fin 3, b i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    let vpos : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim b (fun _ ↦ r)
    let vneg : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim b (fun _ ↦ -r)
    have hvpos_ne : vpos ≠ 0 := fun h ↦ hr_pos.ne' (congrFun h (Sum.inr 0))
    have hvneg_ne : vneg ≠ 0 := fun h ↦ hr_pos.ne' (neg_eq_zero.mp (congrFun h (Sum.inr 0)))
    have hB_inl : ∀ i j : Fin 3, B (Sum.inl i) (Sum.inl j) = 0 := fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · exact isHollow_iff.mp hBhol (Sum.inl i)
      · exact not_ne_iff.mp ((hBpat.2 (Sum.inl i) (Sum.inl j)
          (Sum.inl_injective.ne hij)).not.mpr (by simp [G]))
    have hvpos_eig : B *ᵥ vpos = r • vpos := by
      ext (i | i)
      · simp [Matrix.mulVec, dotProduct, vpos, hB_inl, b, mul_comm]
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h00 : B (Sum.inr 0) (Sum.inr 0) = 0 := isHollow_iff.mp hBhol (Sum.inr 0)
        have hrow : ∀ j : Fin 3, B (Sum.inr 0) (Sum.inl j) = b j := fun j ↦
          hBpat.1.apply (Sum.inl j) (Sum.inr 0)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Fin.default_eq_zero, hrow, vpos, Sum.elim_inl, h00, Sum.elim_inr, zero_mul, add_zero,
          Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin 3, b j * b j = ∑ j : Fin 3, b j ^ 2 := by simp [sq]
          _ = r * r := (Real.mul_self_sqrt hs_pos.le).symm
    have hvneg_eig : B *ᵥ vneg = (-r) • vneg := by
      ext (i | i)
      · simp [Matrix.mulVec, dotProduct, vneg, hB_inl, b, mul_comm]
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h00 : B (Sum.inr 0) (Sum.inr 0) = 0 := isHollow_iff.mp hBhol (Sum.inr 0)
        have hrow : ∀ j : Fin 3, B (Sum.inr 0) (Sum.inl j) = b j := fun j ↦
          hBpat.1.apply (Sum.inl j) (Sum.inr 0)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Fin.default_eq_zero, hrow, vneg, Sum.elim_inl, h00, Sum.elim_inr, zero_mul, add_zero,
          Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin 3, b j * b j = ∑ j : Fin 3, b j ^ 2 := by simp [sq]
          _ = r ^ 2 := (Real.sq_sqrt hs_pos.le).symm
          _ = -r * -r := by ring
    have hr_mem : r ∈ symmSpectrum B :=
      (mem_symmSpectrum_iff hBpat.1).mpr ⟨vpos, hvpos_ne, hvpos_eig⟩
    have hnr_mem : -r ∈ symmSpectrum B :=
      (mem_symmSpectrum_iff hBpat.1).mpr ⟨vneg, hvneg_ne, hvneg_eig⟩
    have hcnt_r : 1 ≤ (symmSpectrum B).count r := Multiset.count_pos.mpr hr_mem
    have hcnt_nr : 1 ≤ (symmSpectrum B).count (-r) := Multiset.count_pos.mpr hnr_mem
    have hcnt_0 : 2 ≤ (symmSpectrum B).count 0 := by
      rw [← eigenvalueMultiplicity_def, eigenvalueMultiplicity_zero hBpat.1, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
      have := hrank_le B hB
      omega
    have hcard : (symmSpectrum B).card = 4 := by
      rw [card_symmSpectrum hBpat.1, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    let m : Multiset ℝ := 0 ::ₘ 0 ::ₘ r ::ₘ {-r}
    have hm_le : m ≤ symmSpectrum B := by
      rw [Multiset.le_iff_count]
      intro x
      have h0r : (0 : ℝ) ≠ r := hr_pos.ne
      have h0nr : (0 : ℝ) ≠ -r := (neg_lt_zero.mpr hr_pos).ne'
      have hrnr : r ≠ -r := by linarith
      dsimp [m]
      simp only [Multiset.count_cons, Multiset.count_singleton]
      by_cases hx0 : x = 0
      · subst hx0; simp only [↓reduceIte, h0r, h0nr]; omega
      · by_cases hxr : x = r
        · subst hxr; simp only [↓reduceIte, h0r.symm, hrnr]; omega
        · by_cases hxnr : x = -r
          · subst hxnr; simp only [↓reduceIte, h0nr.symm, hrnr.symm]; omega
          · simp [hx0, hxr, hxnr]
    have hspec_eq : symmSpectrum B = m :=
      (Multiset.eq_of_le_of_card_le hm_le (by simp [m, hcard])).symm
    rw [eigenvalueMultiplicity_def, hspec_eq]
    have h0r : (0 : ℝ) ≠ r := hr_pos.ne
    have h0nr : (0 : ℝ) ≠ -r := (neg_lt_zero.mpr hr_pos).ne'
    have hrnr : r ≠ -r := by linarith
    dsimp [m]
    simp only [Multiset.count_cons, Multiset.count_singleton]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [h0r, h0nr]
    · by_cases hμr : μ = r
      · subst hμr; simp [h0r.symm, hrnr]
      · by_cases hμnr : μ = -r
        · subst hμnr; simp [h0nr.symm, hrnr.symm]
        · simp [hμ0, hμr, hμnr]
  have hmaxH : maxHollowMultiplicity (G.join (⊤ : SimpleGraph (Fin 1))) = 2 := by
    refine le_antisymm (maxHollowMultiplicity_le_iff.mpr hmult_le) ?_
    let H := G.join (⊤ : SimpleGraph (Fin 1))
    let B₀ : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := H.adjMatrix ℝ
    have hB₀_mem : B₀ ∈ hollowSymmPattern H ℝ := adjMatrix_mem_hollowSymmPattern H ℝ
    have hB₀_0 : 2 ≤ eigenvalueMultiplicity B₀ 0 := by
      have ⟨hB₀pat, _⟩ := mem_hollowSymmPattern_iff.mp hB₀_mem
      rw [eigenvalueMultiplicity_zero hB₀pat.1, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      have := hrank_le B₀ hB₀_mem
      omega
    exact hB₀_0.trans (eigenvalueMultiplicity_le_maxHollowMultiplicity hB₀_mem 0)
  refine ⟨hwitG, hmaxG, hmaxH, ?_⟩
  omega

end Lemma215AndCor216

/-! ### 5. Subspace-Avoidance Orthonormal Basis Lemmas -/

section SubspaceAvoidance

private lemma exists_orthonormal_prefix_avoiding {ι : Type*} [Finite ι] (n : ℕ)
    {v : ι → Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    ∀ k : ℕ, k ≤ n - 1 →
      ∃ u : Fin k → EuclideanSpace ℝ (Fin n),
        Orthonormal ℝ u ∧
        (∀ i : ι, ∀ j : Fin k, ⟪WithLp.toLp 2 (v i), u j⟫_ℝ ≠ 0) ∧
        (∀ i : ι, WithLp.toLp 2 (v i) ∉ Submodule.span ℝ (Set.range u)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun _ j ↦ Fin.elim0 j, fun i hmem ↦ ?_⟩
    · rw [orthonormal_iff_ite]; intro j; exact Fin.elim0 j
    · have hbot : Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n))) =
          ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv i (congrArg WithLp.ofLp hmem)
  | succ k ih =>
    obtain ⟨u, hu_ortho, hu_dot, hu_not⟩ := ih (by omega)
    let E := EuclideanSpace ℝ (Fin n)
    let vE : ι → E := fun i ↦ WithLp.toLp 2 (v i)
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    let W : Submodule ℝ E := Sᗮ
    have hS_dim : Module.finrank ℝ S = k := by
      rw [finrank_span_eq_card hu_ortho.linearIndependent, Fintype.card_fin]
    have hE_dim : Module.finrank ℝ E = n := by simp [E]
    have hkn : k ≤ n := by omega
    have hW_dim : Module.finrank ℝ W = n - k := by
      have hadd := S.finrank_add_finrank_orthogonal
      rw [hS_dim, hE_dim] at hadd
      exact Nat.eq_sub_of_add_eq' hadd
    have hW_ge2 : 2 ≤ Module.finrank ℝ W := by omega
    let P₁ : ι → Submodule ℝ W := fun i ↦
      LinearMap.ker ((innerSL ℝ (vE i)).toLinearMap.domRestrict W)
    let P₂ : ι → Submodule ℝ W := fun i ↦ (S ⊔ ℝ ∙ vE i).comap W.subtype
    let P : Option (ι ⊕ ι) → Submodule ℝ W
      | none => ⊥
      | some (Sum.inl i) => P₁ i
      | some (Sum.inr i) => P₂ i
    have hP_ne_top : ∀ idx : Option (ι ⊕ ι), P idx ≠ ⊤ := by
      rintro (_ | (i | i))
      · intro htop
        have h0 : Module.finrank ℝ (P none) = Module.finrank ℝ (⊤ : Submodule ℝ W) := by
          rw [htop]
        dsimp [P] at h0
        rw [finrank_bot, finrank_top, hW_dim] at h0
        omega
      · intro htop
        have hvW : vE i ∈ Wᗮ := fun w hw ↦ by
          have hmem : (⟨w, hw⟩ : W) ∈ P (some (Sum.inl i)) := by rw [htop]; trivial
          simpa [P, P₁, real_inner_comm] using hmem
        have hvS : vE i ∈ S := by
          rwa [Submodule.orthogonal_orthogonal] at hvW
        exact hu_not i hvS
      · intro htop
        let M : Submodule ℝ E := S ⊔ ℝ ∙ vE i
        have hvE_ne : vE i ≠ 0 := fun h0 ↦ hv i (congrArg WithLp.ofLp h0)
        have hM_le : Module.finrank ℝ M ≤ k + 1 := by
          have h1 := Submodule.finrank_add_le_finrank_add_finrank S (ℝ ∙ vE i)
          have h2 : Module.finrank ℝ (ℝ ∙ vE i) = 1 := finrank_span_singleton hvE_ne
          change Module.finrank ℝ ↥(S ⊔ ℝ ∙ vE i) ≤ k + 1
          omega
        have hMW_top : M ⊔ W = ⊤ := by
          rw [eq_top_iff, ← S.sup_orthogonal_of_hasOrthogonalProjection]
          exact sup_le (le_trans le_sup_left le_sup_left) le_sup_right
        have hinf_dim : Module.finrank ℝ ↥(M ⊓ W) ≤ 1 := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq M W
          rw [hMW_top, finrank_top, hE_dim, hW_dim] at hadd
          omega
        have hP₂_dim : Module.finrank ℝ (P₂ i) ≤ 1 := by
          have hmap_eq : (P₂ i).map W.subtype = W ⊓ M := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype]
          rw [(Submodule.equivMapOfInjective W.subtype Subtype.coe_injective (P₂ i)).finrank_eq,
            hmap_eq, inf_comm]
          exact hinf_dim
        have hfull : Module.finrank ℝ (P (some (Sum.inr i))) =
            Module.finrank ℝ (⊤ : Submodule ℝ W) := by
          rw [htop]
        dsimp [P] at hfull
        rw [finrank_top] at hfull
        omega
    obtain ⟨x₀, hx₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP_ne_top
    have hx₀_ne : (x₀ : E) ≠ 0 := fun h0 ↦ by
      have : x₀ = 0 := Subtype.ext h0
      exact hx₀ none (by simp [P, this])
    have hx₀_dot : ∀ i : ι, ⟪vE i, (x₀ : E)⟫_ℝ ≠ 0 := fun i h0 ↦
      hx₀ (some (Sum.inl i)) (by simpa [P, P₁] using h0)
    have hx₀_not_sup : ∀ i : ι, (x₀ : E) ∉ S ⊔ ℝ ∙ vE i := fun i hmem ↦
      hx₀ (some (Sum.inr i)) hmem
    have hnorm_ne : ‖(x₀ : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀_ne
    let uk : E := ‖(x₀ : E)‖⁻¹ • (x₀ : E)
    have huk_W : uk ∈ W := W.smul_mem _ x₀.2
    have huk_norm : ‖uk‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
    let u' : Fin (k + 1) → E := Fin.snoc u uk
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro j₁ j₂
      refine Fin.lastCases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · simp [u', huk_norm]
      · have hj₂_S : u j₂' ∈ S := Submodule.subset_span ⟨j₂', rfl⟩
        have hne : (Fin.last k : Fin (k + 1)) ≠ j₂'.castSucc := (Fin.castSucc_lt_last j₂').ne'
        have hzero : ⟪uk, u j₂'⟫_ℝ = 0 := by rw [real_inner_comm]; exact huk_W _ hj₂_S
        simpa [u', hne] using hzero
      · have hj₁_S : u j₁' ∈ S := Submodule.subset_span ⟨j₁', rfl⟩
        have hne : j₁'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j₁').ne
        have hzero : ⟪u j₁', uk⟫_ℝ = 0 := huk_W _ hj₁_S
        simpa [u', hne] using hzero
      · have horth := (orthonormal_iff_ite.mp hu_ortho) j₁' j₂'
        simpa [u', Fin.castSucc_inj] using horth
    · intro i j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [u', uk, real_inner_smul_right] using mul_ne_zero (inv_ne_zero hnorm_ne) (hx₀_dot i)
      · simpa [u'] using hu_dot i j'
    · intro i hmem
      have hspan : Submodule.span ℝ (Set.range u') = S ⊔ ℝ ∙ uk := by
        have hrange : Set.range u' = Set.range u ∪ {uk} := by
          ext y
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, rfl⟩
            refine Fin.lastCases (Or.inr (by simp [u'])) (fun j' ↦ Or.inl ⟨j', by simp [u']⟩) j
          · rintro (⟨j', rfl⟩ | rfl)
            · exact ⟨j'.castSucc, by simp [u']⟩
            · exact ⟨Fin.last k, by simp [u']⟩
        rw [hrange, Submodule.span_union]
      rw [hspan, Submodule.mem_sup] at hmem
      obtain ⟨s, hs, w', hw', hsum⟩ := hmem
      rw [Submodule.mem_span_singleton] at hw'
      obtain ⟨c, rfl⟩ := hw'
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [zero_smul, add_zero] at hsum
        exact hu_not i (hsum ▸ hs)
      · have huk_in : uk ∈ S ⊔ ℝ ∙ vE i := by
          have heq : uk = c⁻¹ • vE i + (-c⁻¹) • s := by
            dsimp [vE]
            rw [← hsum, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_smul]
            abel
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left hs))
        have hx₀_in : (x₀ : E) ∈ S ⊔ ℝ ∙ vE i := by
          have heq : (x₀ : E) = ‖(x₀ : E)‖ • uk := by
            dsimp [uk]; rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
          rw [heq]
          exact Submodule.smul_mem _ _ huk_in
        exact hx₀_not_sup i hx₀_in

/-- Given a finite family of nonzero vectors `v : ι → Fin n → ℝ`, there exists an orthogonal
`n × n` matrix `U` (`Uᵀ * U = 1`) such that every `v i` has nonzero dot product with every column
of `U`. -/
theorem exists_orthogonal_dotProduct_ne_zero {ι : Type*} [Finite ι] (n : ℕ)
    {v : ι → Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧ ∀ i : ι, ∀ j : Fin n, (∑ k : Fin n, v i k * U k j) ≠ 0 := by
  cases n with
  | zero =>
    refine ⟨1, by simp, fun _ j ↦ Fin.elim0 j⟩
  | succ m =>
    obtain ⟨u, hu_ortho, hu_dot, hu_not⟩ :=
      exists_orthonormal_prefix_avoiding (m + 1) hv m (by omega)
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let vE : ι → E := fun i ↦ WithLp.toLp 2 (v i)
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    have hS_dim : Module.finrank ℝ S = m := by
      rw [finrank_span_eq_card hu_ortho.linearIndependent, Fintype.card_fin]
    have hE_dim : Module.finrank ℝ E = m + 1 := by simp [E]
    have hW_dim : Module.finrank ℝ Sᗮ = 1 := by
      have hadd := S.finrank_add_finrank_orthogonal
      rw [hS_dim, hE_dim] at hadd
      omega
    have hW_ne_bot : Sᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hW_dim
      omega
    obtain ⟨x₀, hx₀_W, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
    have hnorm_ne : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀_ne
    let ulast : E := ‖x₀‖⁻¹ • x₀
    have hulast_W : ulast ∈ Sᗮ := Sᗮ.smul_mem _ hx₀_W
    have hulast_norm : ‖ulast‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne]
    have hulast_ne : ulast ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hulast_norm
      norm_num at hulast_norm
    have hW_span : (ℝ ∙ ulast) = Sᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hulast_W)) ?_
      rw [finrank_span_singleton hulast_ne, hW_dim]
    have hulast_dot : ∀ i : ι, ⟪vE i, ulast⟫_ℝ ≠ 0 := fun i h0 ↦ by
      have hvW : vE i ∈ Sᗮᗮ := fun w hw ↦ by
        rw [← hW_span, Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]
      rw [Submodule.orthogonal_orthogonal] at hvW
      exact hu_not i hvW
    let u' : Fin (m + 1) → E := Fin.snoc u ulast
    have hu'_ortho : Orthonormal ℝ u' := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      refine Fin.lastCases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · simp [u', hulast_norm]
      · have hj₂_S : u j₂' ∈ S := Submodule.subset_span ⟨j₂', rfl⟩
        have hne : (Fin.last m : Fin (m + 1)) ≠ j₂'.castSucc := (Fin.castSucc_lt_last j₂').ne'
        have hzero : ⟪ulast, u j₂'⟫_ℝ = 0 := by rw [real_inner_comm]; exact hulast_W _ hj₂_S
        simpa [u', hne] using hzero
      · have hj₁_S : u j₁' ∈ S := Submodule.subset_span ⟨j₁', rfl⟩
        have hne : j₁'.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j₁').ne
        have hzero : ⟪u j₁', ulast⟫_ℝ = 0 := hulast_W _ hj₁_S
        simpa [u', hne] using hzero
      · have horth := (orthonormal_iff_ite.mp hu_ortho) j₁' j₂'
        simpa [u', Fin.castSucc_inj] using horth
    have hu'_dot : ∀ i : ι, ∀ j : Fin (m + 1), ⟪vE i, u' j⟫_ℝ ≠ 0 := fun i j ↦ by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [u'] using hulast_dot i
      · simpa [u'] using hu_dot i j'
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k j ↦ (u' j).ofLp k
    refine ⟨U, ?_, ?_⟩
    · ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner := (orthonormal_iff_ite.mp hu'_ortho) j₁ j₂
      have heq : (∑ k : Fin (m + 1), Uᵀ j₁ k * U k j₂) = ⟪u' j₁, u' j₂⟫_ℝ := by
        simp only [U, Matrix.transpose_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact mul_comm _ _
      rw [heq, hinner]
    · intro i j
      have heq : (∑ k : Fin (m + 1), v i k * U k j) = ⟪vE i, u' j⟫_ℝ := by
        simp only [U, Matrix.of_apply, vE]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact mul_comm _ _
      rw [heq]
      exact hu'_dot i j

/-- There exists an `n × n` real orthogonal matrix `U` (`Uᵀ * U = 1`) with every entry nonzero. -/
theorem exists_orthogonal_all_ne_zero (n : ℕ) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ ∀ i j, U i j ≠ 0 := by
  let v : Fin n → Fin n → ℝ := fun i ↦ Pi.single i (1 : ℝ)
  have hv : ∀ i : Fin n, v i ≠ 0 := fun i h ↦ by
    have hi := congrFun h i
    simp [v] at hi
  obtain ⟨U, hU, hdot⟩ := exists_orthogonal_dotProduct_ne_zero n hv
  refine ⟨U, hU, fun i j ↦ ?_⟩
  simpa [v, Pi.single_apply] using hdot i j

/-- There exist `r × r` real orthogonal matrices `V` and `W` (`Vᵀ * V = 1`, `Wᵀ * W = 1`) such
that `V`, `W`, and `V * Wᵀ` all have every entry nonzero. -/
theorem exists_orthogonal_pair_all_ne_zero (r : ℕ) :
    ∃ V W : Matrix (Fin r) (Fin r) ℝ,
      Vᵀ * V = 1 ∧ Wᵀ * W = 1 ∧
        (∀ i j, V i j ≠ 0) ∧ (∀ i j, W i j ≠ 0) ∧ (∀ i j, (V * Wᵀ) i j ≠ 0) := by
  obtain ⟨V, hV, hV_ne⟩ := exists_orthogonal_all_ne_zero r
  cases r with
  | zero =>
    exact ⟨V, V, hV, hV, hV_ne, hV_ne, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    let v : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 1) → ℝ :=
      Sum.elim (fun i ↦ Pi.single i (1 : ℝ)) (fun i ↦ V i)
    have hv : ∀ a : Fin (m + 1) ⊕ Fin (m + 1), v a ≠ 0 := by
      rintro (i | i) h
      · have hi := congrFun h i; simp [v] at hi
      · exact hV_ne i 0 (congrFun h 0)
    obtain ⟨W₀, hW₀, hdot⟩ := exists_orthogonal_dotProduct_ne_zero (m + 1) hv
    let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := W₀ᵀ
    refine ⟨V, W, hV, ?_, hV_ne, ?_, ?_⟩
    · rw [show Wᵀ = W₀ from Matrix.transpose_transpose W₀]
      exact mul_eq_one_comm.mp hW₀
    · intro i j
      simpa [W, v, Pi.single_apply] using hdot (Sum.inl j) i
    · intro i j
      have hvw : (V * Wᵀ) i j = ∑ k : Fin (m + 1), v (Sum.inr i) k * W₀ k j := by
        simp [W, Matrix.mul_apply, v]
      rw [hvw]
      exact hdot (Sum.inr i) j

end SubspaceAvoidance

end Papers.arxiv_2202_02633
