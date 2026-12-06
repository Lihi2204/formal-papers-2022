module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunyo Moon, Hyungkee Yoo, "On the Laplacian
   spectrum of k-symmetric graphs", arXiv:2211.11164, https://arxiv.org/abs/2211.11164, DOI:
   https://doi.org/10.1016/j.disc.2023.113681. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianIntegral
public import Papers.arxiv_2211_11164.SymmetricGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.LinearAlgebra.Charpoly.RowConstant

/-!
# $2$-Connected $k$-Symmetric Graphs with Laplacian Eigenvalue $1$

Section 4 and Theorem 1.1 of Sunyo Moon and Hyungkee Yoo,
*On the Laplacian spectrum of $k$-symmetric graphs* (`arXiv:2211.11164`), formalized under standard
Lean axioms.

## Main declarations

- **Graph equitable partitions and divisor matrices**:
  `IsGraphEquitablePartition`, `isGraphEquitablePartition_def`, `isGraphEquitablePartition_iff`,
  `lapDivisorMatrix`, `lapDivisorMatrix_def`, `lapDivisorMatrix_apply`,
  `isEquitablePartition_lapMatrix_of_offDiag_deg`,
  `IsGraphEquitablePartition.isEquitablePartition_lapMatrix`,
  `IsGraphEquitablePartition.charpoly_dvd_lapMatrix`,
  `IsGraphEquitablePartition.isRoot_charpoly_lapMatrix`,
  `IsGraphEquitablePartition.le_lapMultiplicity`.
- **Multiplicity of $n = |V(G)|/k$ in $k$-symmetric joins and $K_m \square G$**:
  `lapMultiplicity_kSymmJoinFamily_ge`, `lapMultiplicity_nSymmJoinFamily_ge`,
  `kSymmJoinFamilyConstIsoBoxProd`, `kSymmJoinFamilyConstIsoBoxProd_apply`,
  `kSymmJoinFamilyConstIsoBoxProd_symm_apply`, `lapMultiplicity_completeGraph_boxProd_ge`.
- **Orbit joins $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$, $2$-connectivity, Cartesian
  primality, sharpness, and unbounded multiplicity of Laplacian eigenvalue $1$**:
  `orbitJoinGraph`, `orbitJoinGraph_def`, `orbitJoinGraph_not_adj_inl_inl`,
  `orbitJoinGraph_adj_inr_inr_same`, `orbitJoinGraph_not_adj_inr_inr_of_ne`,
  `orbitJoinGraph_adj_inl_inr`, `orbitJoinGraph_adj_inr_inl`, `orbitJoinAut`, `orbitJoinAut_def`,
  `orbitJoinBase`, `orbitJoinBase_def`, `mem_orbitJoinBase_inl_zero`,
  `isKSymmetric_orbitJoinGraph`, `isSymmBase_orbitJoinBase`,
  `isCutVertex_induce_orbitJoinBase_inl_zero`, `lapMultiplicity_one_orbitJoinGraph_ge`,
  `isVertexConnected_two_and_isBoxProdPrime_orbitJoinGraph`,
  `isCutVertex_orbitJoinGraph_of_eq_bot`,
  `isCutVertex_and_not_isVertexConnected_two_orbitJoinGraph_bot`,
  `mainEigenvalueOneGraph`, `mainEigenvalueOneGraph_def`, `mainEigenvalueOneGraph_spec`,
  `exists_two_connected_boxProdPrime_lapMultiplicity_one_ge`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2211.11164`):
- Theorem 1.1 (lines 118–123 & 617): `mainEigenvalueOneGraph`,
  `mainEigenvalueOneGraph_spec`, `exists_two_connected_boxProdPrime_lapMultiplicity_one_ge`.
- Equitable partitions, divisor matrix $L^\pi(G)$, and Lemma 4.1 (lines 443–458):
  `IsGraphEquitablePartition`, `lapDivisorMatrix`,
  `isEquitablePartition_lapMatrix_of_offDiag_deg`,
  `IsGraphEquitablePartition.isEquitablePartition_lapMatrix`,
  `IsGraphEquitablePartition.charpoly_dvd_lapMatrix`,
  `IsGraphEquitablePartition.isRoot_charpoly_lapMatrix`,
  `IsGraphEquitablePartition.le_lapMultiplicity`.
- Theorem 4.2 (lines 463–486): `lapMultiplicity_kSymmJoinFamily_ge`.
- Corollary 4.3 (lines 491–497): `lapMultiplicity_nSymmJoinFamily_ge`.
- Isomorphism with $K_m \square G$ and Corollary 4.4 (lines 499–514):
  `kSymmJoinFamilyConstIsoBoxProd`, `lapMultiplicity_completeGraph_boxProd_ge`.
- Orbit join $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ and Figure 3 (lines 520–539):
  `orbitJoinGraph`, `orbitJoinAut`, `orbitJoinBase`,
  `isKSymmetric_orbitJoinGraph`, `isSymmBase_orbitJoinBase`,
  `isCutVertex_induce_orbitJoinBase_inl_zero`.
- Theorem 4.5 (lines 541–583): `lapMultiplicity_one_orbitJoinGraph_ge`.
- Theorem 4.6 (lines 586–615):
  `isVertexConnected_two_and_isBoxProdPrime_orbitJoinGraph`.
- Disconnectedness counterexample remark (lines 618–620): `isCutVertex_orbitJoinGraph_of_eq_bot`,
  `isCutVertex_and_not_isVertexConnected_two_orbitJoinGraph_bot`.

## Formalization Notes

- Theorems 4.2 and 4.5 (`main_arxiv.tex` lines 463–468 and 541–548) make the paper's implicit
  graph-nonemptiness convention explicit via `[∀ i, Nonempty (V i)]` in
  `lapMultiplicity_kSymmJoinFamily_ge` and `lapMultiplicity_one_orbitJoinGraph_ge`. When $k \ge 2$,
  nonemptiness follows from `IsKSymmetricAut`; when $k = 1$, empty components would make the
  equitable partition non-surjective and falsify the $l - 1$ multiplicity lower bound.
-/

public section

namespace Papers.arxiv_2211_11164

open SimpleGraph Matrix
open scoped Matrix Polynomial

/-! ### 1. Graph Equitable Partitions, Divisor Matrix $L^\pi(G)$, and Quotient Eigenvalues -/

section GraphEquitablePartition

/-- A surjective vertex partition $\pi : V \to \kappa$ of a finite simple graph $G$ is an
*equitable partition* with degree-count matrix $d : \mathrm{Matrix}\,\kappa\,\kappa\,\mathbb{N}$
if for all cells $i, j \in \kappa$ and every $v \in V$ with $\pi(v) = i$, the number of neighbors
$w$ of $v$ in $G$ satisfying $\pi(w) = j$ equals $d_{i, j}$. -/
def IsGraphEquitablePartition {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (d : Matrix κ κ ℕ) : Prop :=
  Function.Surjective π ∧
    ∀ (i j : κ) (v : V), π v = i →
      (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ π w = j).card = d i j

theorem isGraphEquitablePartition_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (d : Matrix κ κ ℕ) :
    IsGraphEquitablePartition G π d =
      (Function.Surjective π ∧
        ∀ (i j : κ) (v : V), π v = i →
          (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ π w = j).card = d i j) := by
  rfl

@[simp]
theorem isGraphEquitablePartition_iff {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → κ} {d : Matrix κ κ ℕ} :
    IsGraphEquitablePartition G π d ↔
      Function.Surjective π ∧
        ∀ (i j : κ) (v : V), π v = i →
          (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ π w = j).card = d i j := by
  rfl

/-- The Laplacian *divisor matrix* $L^\pi(G)$ associated with an inter-cell neighbor-count matrix
$d : \mathrm{Matrix}\,\kappa\,\kappa\,\mathbb{N}$, having off-diagonal entries $-d_{i, j}$ for
$i \ne j$ and diagonal entries $\sum_{s} d_{i, s} - d_{i, i}$. -/
def lapDivisorMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (d : Matrix κ κ ℕ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    if i = j then (∑ s : κ, (d i s : ℝ)) - (d i j : ℝ) else -(d i j : ℝ)

theorem lapDivisorMatrix_def {κ : Type*} [Fintype κ] [DecidableEq κ] (d : Matrix κ κ ℕ) :
    lapDivisorMatrix d =
      Matrix.of fun i j ↦
        if i = j then (∑ s : κ, (d i s : ℝ)) - (d i j : ℝ) else -(d i j : ℝ) := by
  rfl

@[simp]
theorem lapDivisorMatrix_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : Matrix κ κ ℕ) (i j : κ) :
    lapDivisorMatrix d i j =
      if i = j then (∑ s : κ, (d i s : ℝ)) - (d i j : ℝ) else -(d i j : ℝ) := by
  rfl

/-- Off-diagonal block-equitability criterion for the combinatorial Laplacian: if
$\pi : V \to \kappa$ has constant inter-cell neighbor counts
$c_{i, j} = |N_G(v) \cap \pi^{-1}(j)|$ for all distinct $i \ne j$ and $v \in \pi^{-1}(i)$, then
$\pi$ is an equitable partition of $G.\mathrm{lapMatrix}\,\mathbb{R}$ with quotient matrix
$M_{i, j} = -c_{i, j}$ ($i \ne j$) and $M_{i, i} = \sum_{s \ne i} c_{i, s}$ (without requiring
internal regularity within cells). -/
theorem isEquitablePartition_lapMatrix_of_offDiag_deg
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (c : Matrix κ κ ℕ)
    (hoff : ∀ (i j : κ), i ≠ j → ∀ v : V, π v = i →
      (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ π w = j).card = c i j) :
    Matrix.IsEquitablePartition π
      (Matrix.of fun i j ↦ if i = j then ∑ s ∈ Finset.univ.erase i, (c i s : ℝ) else -(c i j : ℝ))
      (G.lapMatrix ℝ) := by
  have hoff_sum : ∀ (v : V) (b : κ), π v ≠ b →
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = b), G.lapMatrix ℝ v w = -(c (π v) b : ℝ) := by
    intro v b hne
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : V ↦ π w = b),
        G.lapMatrix ℝ v w = -(if G.Adj v w then (1 : ℝ) else 0) := by
      intro w hw
      have hvw : v ≠ w := fun h ↦ hne (h ▸ (Finset.mem_filter.mp hw).2)
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hvw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_inj]
    have hcard := hoff (π v) b hne v rfl
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : π w = b <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]
  rw [Matrix.isEquitablePartition_iff]
  intro v b
  by_cases hvb : π v = b
  · subst hvb
    have hrow : ∑ w : V, G.lapMatrix ℝ v w = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ G) v
    have hfib : (∑ s : κ, ∑ w ∈ Finset.univ.filter (fun w ↦ π w = s), G.lapMatrix ℝ v w) = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun w _ ↦ Finset.mem_univ (π w))]
      exact hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (π v))] at hfib
    have herase : ∑ s ∈ Finset.univ.erase (π v),
        ∑ w ∈ Finset.univ.filter (fun w ↦ π w = s), G.lapMatrix ℝ v w =
        - ∑ s ∈ Finset.univ.erase (π v), (c (π v) s : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact hoff_sum v s (Finset.ne_of_mem_erase hs).symm
    rw [herase] at hfib
    simp only [Matrix.of_apply, ite_true]
    linarith
  · simp only [Matrix.of_apply, hvb, ite_false]
    exact hoff_sum v b hvb

/-- Every graph equitable partition $\pi : V \to \kappa$ of $G$ with degree-count matrix $d$ induces
a matrix equitable partition of $G.\mathrm{lapMatrix}\,\mathbb{R}$ with quotient matrix
`lapDivisorMatrix d`. -/
theorem IsGraphEquitablePartition.isEquitablePartition_lapMatrix
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {d : Matrix κ κ ℕ}
    (h : IsGraphEquitablePartition G π d) :
    Matrix.IsEquitablePartition π (lapDivisorMatrix d) (G.lapMatrix ℝ) := by
  have heq : (Matrix.of fun i j : κ ↦
      if i = j then ∑ s ∈ Finset.univ.erase i, (d i s : ℝ) else -(d i j : ℝ)) =
      lapDivisorMatrix d := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [← heq]
  exact isEquitablePartition_lapMatrix_of_offDiag_deg G π d (fun i j _ v hv ↦ h.2 i j v hv)

/-- The characteristic polynomial of the divisor matrix $L^\pi(G)$ divides the Laplacian
characteristic polynomial of $G$. -/
theorem IsGraphEquitablePartition.charpoly_dvd_lapMatrix
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {d : Matrix κ κ ℕ}
    (h : IsGraphEquitablePartition G π d) :
    (lapDivisorMatrix d).charpoly ∣ (G.lapMatrix ℝ).charpoly :=
  SimpleGraph.charpoly_dvd_lapMatrix_of_isEquitablePartition h.1 h.isEquitablePartition_lapMatrix

/-- Every real eigenvalue of the divisor matrix $L^\pi(G)$ of an equitable partition $\pi$ of $G$
is also a Laplacian eigenvalue of $G$. -/
theorem IsGraphEquitablePartition.isRoot_charpoly_lapMatrix
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {d : Matrix κ κ ℕ}
    (h : IsGraphEquitablePartition G π d) {μ : ℝ}
    (hμ : ((lapDivisorMatrix d).charpoly).IsRoot μ) :
    ((G.lapMatrix ℝ).charpoly).IsRoot μ :=
  SimpleGraph.isRoot_charpoly_lapMatrix_of_isEquitablePartition h.1
    h.isEquitablePartition_lapMatrix hμ

/-- The root multiplicity of $\mu \in \mathbb{R}$ in the characteristic polynomial of the divisor
matrix $L^\pi(G)$ is bounded above by the Laplacian eigenvalue multiplicity $m_G(\mu)$. -/
theorem IsGraphEquitablePartition.le_lapMultiplicity
    {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {d : Matrix κ κ ℕ}
    (h : IsGraphEquitablePartition G π d) (μ : ℝ) :
    ((lapDivisorMatrix d).charpoly).rootMultiplicity μ ≤ G.lapMultiplicity μ := by
  classical
  exact SimpleGraph.le_lapMultiplicity_of_isEquitablePartition h.1
    h.isEquitablePartition_lapMatrix μ

end GraphEquitablePartition

/-! ### 2. Multiplicity of $n = |V(G)|/k$ in $k$-Symmetric Joins and $K_m \square G$ -/

section JoinMultiplicity

private lemma card_orbit_slice_eq_div {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k : ℕ} {ψ : H ≃g H} {S : Set W} (r : Fin k)
    [DecidablePred (fun w : W ↦ w ∈ (⇑(ψ ^ (r : ℕ))) '' S)]
    (hψ : IsKSymmetricAut H k ψ) (hS : IsSymmBase H k ψ S) :
    (Finset.univ.filter fun w : W ↦ w ∈ (⇑(ψ ^ (r : ℕ))) '' S).card = Fintype.card W / k := by
  have hncard : ((⇑(ψ ^ (r : ℕ))) '' S).ncard = Fintype.card W / k := by
    rw [Set.ncard_image_of_injective S (ψ ^ (r : ℕ)).injective, hψ.ncard_base_eq_div hS]
  rw [← hncard, Set.ncard_eq_toFinset_card']
  congr 1
  ext w
  simp

private lemma charpoly_smul_one_sub_transpose_rowConstant {l : ℕ} (hl : 0 < l)
    (m : Fin l → ℝ) (c : ℝ) (hc : ∑ j : Fin l, m j = c) :
    (c • (1 : Matrix (Fin l) (Fin l) ℝ) - (Matrix.rowConstant m)ᵀ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C c) ^ (l - 1) := by
  have hne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let A : Matrix (Fin l) (Fin l) ℝ := Matrix.rowConstant m
  let B : Matrix (Fin l) (Fin l) ℝ := c • (1 : Matrix (Fin l) (Fin l) ℝ) - A
  have hBT : (c • (1 : Matrix (Fin l) (Fin l) ℝ) - Aᵀ)ᵀ = B := by
    refine Matrix.ext fun i j ↦ ?_
    simp [B, Matrix.one_apply, eq_comm]
  rw [← Matrix.charpoly_transpose, hBT]
  let q : ℝ[X] := Polynomial.C c - Polynomial.X
  let N : Matrix (Fin l) (Fin l) ℝ[X] := A.charmatrix.map (fun p : ℝ[X] ↦ p.comp q)
  have hcm : B.charmatrix = -N := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [B, N, Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, map_sub, Matrix.neg_apply, Matrix.map_apply,
        q, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    · simp only [B, N, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_sub, map_neg, Matrix.neg_apply,
        Matrix.map_apply, Polynomial.neg_comp, Polynomial.C_comp]
  have hdet_map : N.det = A.charpoly.comp q := by
    have hrm : (Polynomial.compRingHom q).mapMatrix A.charmatrix = N := by
      refine Matrix.ext fun i j ↦ rfl
    have hev : A.charpoly.comp q = (Polynomial.compRingHom q) A.charmatrix.det := rfl
    rw [hev, RingHom.map_det, hrm]
  rw [Matrix.charpoly, hcm, Matrix.det_neg, Fintype.card_fin, hdet_map,
    Matrix.charpoly_rowConstant, Fintype.card_fin, hc]
  simp only [q, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have hsub1 : Polynomial.C c - Polynomial.X = (-1 : ℝ[X]) * (Polynomial.X - Polynomial.C c) := by
    ring
  have hsub2 : Polynomial.C c - Polynomial.X - Polynomial.C c = (-1 : ℝ[X]) * Polynomial.X := by
    ring
  rw [hsub2, hsub1, mul_pow]
  have hpow : (-1 : ℝ[X]) ^ l * ((-1 : ℝ[X]) ^ (l - 1) * (-1 : ℝ[X])) = 1 := by
    have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl
    calc
      (-1 : ℝ[X]) ^ l * ((-1 : ℝ[X]) ^ (l - 1) * (-1 : ℝ[X]))
          = (-1 : ℝ[X]) ^ l * (-1 : ℝ[X]) ^ (l - 1 + 1) := by rw [pow_succ]
      _ = (-1 : ℝ[X]) ^ l * (-1 : ℝ[X]) ^ l := by rw [hl1]
      _ = ((-1 : ℝ[X]) * (-1 : ℝ[X])) ^ l := by rw [← mul_pow]
      _ = 1 := by norm_num
  calc
    (-1 : ℝ[X]) ^ l *
        (((-1 : ℝ[X]) ^ (l - 1) * (Polynomial.X - Polynomial.C c) ^ (l - 1)) *
          ((-1 : ℝ[X]) * Polynomial.X))
        = ((-1 : ℝ[X]) ^ l * ((-1 : ℝ[X]) ^ (l - 1) * (-1 : ℝ[X]))) *
            (Polynomial.X * (Polynomial.X - Polynomial.C c) ^ (l - 1)) := by ring
    _ = Polynomial.X * (Polynomial.X - Polynomial.C c) ^ (l - 1) := by rw [hpow, one_mul]

/-- For any family $G_1, \dots, G_l$ of finite nonempty $k$-symmetric graphs with $k$-symmetric
automorphisms $\varphi_i$ and bases $B_i$, the $k$-symmetric join
$J = G_1 \vee_k \cdots \vee_k G_l$ satisfies $m_J(n) \ge l - 1$, where $n = |V(J)| / k$. -/
theorem lapMultiplicity_kSymmJoinFamily_ge {l k : ℕ} {V : Fin l → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i))
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i)) :
    l - 1 ≤ (kSymmJoinFamily k G φ B).lapMultiplicity
      ((Fintype.card (Σ i : Fin l, V i) / k : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  classical
  let i₀ : Fin l := ⟨0, hl⟩
  have hk : 0 < k := (isKSymmetricAut_iff.mp (hφ i₀)).1
  let J := kSymmJoinFamily k G φ B
  let nVec : Fin l → ℕ := fun i ↦ Fintype.card (V i) / k
  let n : ℕ := Fintype.card (Σ i : Fin l, V i) / k
  have hcard_mul : ∀ i : Fin l, Fintype.card (V i) = k * nVec i := fun i ↦ by
    dsimp [nVec]
    rw [← (hφ i).ncard_base_eq_div (hB i), (hφ i).mul_ncard_base_eq (hB i)]
  have hn_sum : ∑ j : Fin l, nVec j = n := by
    dsimp [n]
    rw [Fintype.card_sigma]
    have hsum : ∑ i : Fin l, Fintype.card (V i) = k * ∑ i : Fin l, nVec i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hcard_mul i
    rw [hsum, Nat.mul_div_right _ hk]
  let c : Matrix (Fin l) (Fin l) ℕ := Matrix.of fun _ j ↦ nVec j
  have hoff : ∀ (i j : Fin l), i ≠ j → ∀ x : Σ s : Fin l, V s, x.1 = i →
      (Finset.univ.filter fun y : Σ s : Fin l, V s ↦ J.Adj x y ∧ y.1 = j).card = c i j := by
    rintro i j hij ⟨i', u⟩ hxi
    cases hxi
    obtain ⟨r, hr, _⟩ := (hφ i').existsUnique_mem_orbit_of_isSymmBase (hB i') u
    have hbij : (Finset.univ.filter fun y : Σ s : Fin l, V s ↦ J.Adj ⟨i', u⟩ y ∧ y.1 = j).card =
        (Finset.univ.filter fun w : V j ↦ w ∈ (⇑((φ j) ^ (r : ℕ))) '' (B j)).card := by
      refine (Finset.card_bij (fun (w : V j) _ ↦ (⟨j, w⟩ : Σ s : Fin l, V s)) ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hw ⊢
        exact (kSymmJoinFamily_adj_mk_of_ne_of_mem_orbit hij (hφ i') (hB i') hr).mpr hw
      · intro w₁ _ w₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · rintro ⟨j', w⟩ hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨hadj, rfl⟩
        refine ⟨w, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (kSymmJoinFamily_adj_mk_of_ne_of_mem_orbit hij (hφ i') (hB i') hr).mp hadj
    rw [hbij, card_orbit_slice_eq_div r (hφ j) (hB j)]
    rfl
  let M : Matrix (Fin l) (Fin l) ℝ :=
    Matrix.of fun i j ↦ if i = j then ∑ s ∈ Finset.univ.erase i, (c i s : ℝ) else -(c i j : ℝ)
  have heq_part : Matrix.IsEquitablePartition Sigma.fst M (J.lapMatrix ℝ) :=
    isEquitablePartition_lapMatrix_of_offDiag_deg J Sigma.fst c hoff
  have hπ_surj : Function.Surjective (Sigma.fst : (Σ i : Fin l, V i) → Fin l) := fun i ↦
    let ⟨v⟩ := (inferInstance : Nonempty (V i))
    ⟨⟨i, v⟩, rfl⟩
  have hM_eq : M = (n : ℝ) • (1 : Matrix (Fin l) (Fin l) ℝ) -
      (Matrix.rowConstant (fun j : Fin l ↦ (nVec j : ℝ)))ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    have hsum_cast : (∑ s : Fin l, (nVec s : ℝ)) = (n : ℝ) := by exact_mod_cast hn_sum
    by_cases hij : i = j
    · subst hij
      simp [M, c, hsum_cast]
    · simp [M, c, hij]
  have hcp : M.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ)) ^ (l - 1) := by
    rw [hM_eq]
    exact charpoly_smul_one_sub_transpose_rowConstant hl (fun j ↦ (nVec j : ℝ)) (n : ℝ)
      (by exact_mod_cast hn_sum)
  have hmult : l - 1 ≤ M.charpoly.rootMultiplicity (n : ℝ) := by
    rw [Polynomial.le_rootMultiplicity_iff M.charpoly_monic.ne_zero]
    exact ⟨Polynomial.X, by rw [hcp, mul_comm]⟩
  exact hmult.trans
    (SimpleGraph.le_lapMultiplicity_of_isEquitablePartition hπ_surj heq_part (n : ℝ))

/-- If $G_1, \dots, G_l$ are $n$-symmetric graphs on $n$ vertices with $n$-symmetric automorphisms
$\varphi_i$ and bases $B_i$, then their $n$-symmetric join $J$ satisfies $m_J(l) \ge l - 1$. -/
theorem lapMultiplicity_nSymmJoinFamily_ge {l n : ℕ} {V : Fin l → Type*}
    [∀ i, Fintype (V i)]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i))
    (hcard : ∀ i : Fin l, Fintype.card (V i) = n)
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) n (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) n (φ i) (B i)) :
    l - 1 ≤ (kSymmJoinFamily n G φ B).lapMultiplicity (l : ℝ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hn : 0 < n := (isKSymmetricAut_iff.mp (hφ ⟨0, hl⟩)).1
  have hne : ∀ i : Fin l, Nonempty (V i) := fun i ↦
    Fintype.card_pos_iff.mp (by rw [hcard i]; exact hn)
  have hdiv : Fintype.card (Σ i : Fin l, V i) / n = l := by
    rw [Fintype.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_left l hn
  have hmain := lapMultiplicity_kSymmJoinFamily_ge G φ B hφ hB
  rwa [hdiv] at hmain

/-- The $n$-symmetric join of $m$ copies of a finite $n$-vertex graph $G$ along the same
$n$-symmetric automorphism $\varphi$ and singleton base $\{v_0\}$ is canonically isomorphic to
$K_m \square G$. -/
def kSymmJoinFamilyConstIsoBoxProd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} {φ : G ≃g G} (m : ℕ) (hcard : Fintype.card V = n)
    (hφ : IsKSymmetricAut G n φ) (v₀ : V) :
    kSymmJoinFamily n (fun _ : Fin m ↦ G) (fun _ ↦ φ) (fun _ ↦ ({v₀} : Set V)) ≃g
      completeGraph (Fin m) □ G where
  toFun x := (x.1, x.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by rcases x with ⟨i, u⟩; rfl
  right_inv p := by rcases p with ⟨i, u⟩; rfl
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨i', w⟩
    by_cases hij : i = i'
    · subst hij
      simp [SimpleGraph.boxProd_adj]
    · change (completeGraph (Fin m) □ G).Adj (i, u) (i', w) ↔
        (kSymmJoinFamily n (fun _ : Fin m ↦ G) (fun _ ↦ φ) (fun _ ↦ ({v₀} : Set V))).Adj
          ⟨i, u⟩ ⟨i', w⟩
      rw [kSymmJoinFamily_adj_mk_of_ne hij]
      simp only [SimpleGraph.boxProd_adj, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
        ne_eq, hij, not_false_eq_true, true_and, and_false, or_false, Set.mem_image,
        Set.mem_singleton_iff, exists_eq_left]
      refine ⟨?_, fun ⟨j, hju, hjw⟩ ↦ hju.symm.trans hjw⟩
      rintro rfl
      have hB : IsSymmBase G n φ {v₀} := hφ.isSymmBase_singleton hcard v₀
      have hcov : orbitUnion φ n ({v₀} : Set V) = Set.univ := (isSymmBase_iff.mp hB).1
      rcases mem_orbitUnion.mp (hcov ▸ Set.mem_univ u) with ⟨j, b, hb, hjb⟩
      rw [Set.mem_singleton_iff] at hb
      subst hb
      exact ⟨j, hjb, hjb⟩

@[simp]
theorem kSymmJoinFamilyConstIsoBoxProd_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} {φ : G ≃g G} (m : ℕ) (hcard : Fintype.card V = n)
    (hφ : IsKSymmetricAut G n φ) (v₀ : V) (x : Σ _ : Fin m, V) :
    kSymmJoinFamilyConstIsoBoxProd m hcard hφ v₀ x = (x.1, x.2) := by
  rfl

@[simp]
theorem kSymmJoinFamilyConstIsoBoxProd_symm_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} {φ : G ≃g G} (m : ℕ) (hcard : Fintype.card V = n)
    (hφ : IsKSymmetricAut G n φ) (v₀ : V) (p : Fin m × V) :
    (kSymmJoinFamilyConstIsoBoxProd m hcard hφ v₀).symm p = ⟨p.1, p.2⟩ := by
  rfl

/-- If $G$ is a finite $n$-symmetric graph on $n = |V|$ vertices, then for every $m : \mathbb{N}$,
the Cartesian product $K_m \square G$ satisfies $m_{K_m \square G}(m) \ge m - 1$. -/
theorem lapMultiplicity_completeGraph_boxProd_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsKSymmetric G (Fintype.card V)) (m : ℕ) :
    m - 1 ≤ (completeGraph (Fin m) □ G).lapMultiplicity (m : ℝ) := by
  obtain ⟨φ, hφ⟩ := isKSymmetric_iff_exists_aut.mp hG
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (isKSymmetricAut_iff.mp hφ).1
  have hB : IsSymmBase G (Fintype.card V) φ {v₀} := hφ.isSymmBase_singleton rfl v₀
  rw [← (kSymmJoinFamilyConstIsoBoxProd m rfl hφ v₀).lapMultiplicity_eq (m : ℝ)]
  exact lapMultiplicity_nSymmJoinFamily_ge
    (fun _ : Fin m ↦ G) (fun _ ↦ φ) (fun _ ↦ {v₀}) (fun _ ↦ rfl) (fun _ ↦ hφ) (fun _ ↦ hB)

end JoinMultiplicity

/-! ### 3. Orbit Join $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$, Eigenvalue $1$, and
$2$-Connected Cartesian Primality -/

section OrbitJoin

/-- The $k$-symmetric join $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ on
$\mathrm{Fin}\,k \oplus \Sigma i : \mathrm{Fin}\,l, V_i$, joining vertex $r \in \mathrm{Fin}\,k$ of
$\overline{K}_k$ to the $r$-th orbit translate $\varphi_i^r(B_i)$ in each component $G_i$. -/
def orbitJoinGraph {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i)) : SimpleGraph (Fin k ⊕ (Σ i : Fin l, V i)) :=
  kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
    (SimpleGraph.sigmaGraph G) (sigmaAut G φ) {x : Σ i : Fin l, V i | x.2 ∈ B x.1}

theorem orbitJoinGraph_def {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i)) :
    orbitJoinGraph k G φ B =
      kSymmJoin k (⊥ : SimpleGraph (Fin k)) (botFinRot k) {0}
        (SimpleGraph.sigmaGraph G) (sigmaAut G φ) {x : Σ i : Fin l, V i | x.2 ∈ B x.1} := by
  rfl

@[simp]
theorem orbitJoinGraph_not_adj_inl_inl {l : ℕ} {V : Fin l → Type*} {k : ℕ} [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} (r₁ r₂ : Fin k) :
    ¬ (orbitJoinGraph k G φ B).Adj (.inl r₁) (.inl r₂) := by
  simp [orbitJoinGraph_def]

@[simp]
theorem orbitJoinGraph_adj_inr_inr_same {l : ℕ} {V : Fin l → Type*} {k : ℕ} [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} {i : Fin l} {u v : V i} :
    (orbitJoinGraph k G φ B).Adj (.inr ⟨i, u⟩) (.inr ⟨i, v⟩) ↔ (G i).Adj u v := by
  simp [orbitJoinGraph_def]

@[simp]
theorem orbitJoinGraph_not_adj_inr_inr_of_ne {l : ℕ} {V : Fin l → Type*} {k : ℕ} [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} {i j : Fin l} (hij : i ≠ j) (u : V i) (v : V j) :
    ¬ (orbitJoinGraph k G φ B).Adj (.inr ⟨i, u⟩) (.inr ⟨j, v⟩) := by
  rw [orbitJoinGraph_def, kSymmJoin_adj_inr]
  exact SimpleGraph.sigmaGraph_adj_of_fst_ne G hij

@[simp]
theorem orbitJoinGraph_adj_inl_inr {l : ℕ} {V : Fin l → Type*} {k : ℕ} [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} {r : Fin k} {i : Fin l} {v : V i} :
    (orbitJoinGraph k G φ B).Adj (.inl r) (.inr ⟨i, v⟩) ↔
      v ∈ (⇑((φ i) ^ (r : ℕ))) '' (B i) := by
  rw [orbitJoinGraph_def]
  have hr_mem : r ∈ (⇑((botFinRot k) ^ (r : ℕ))) '' ({0} : Set (Fin k)) := by
    refine ⟨0, rfl, ?_⟩
    rw [botFinRot_pow_apply, zero_add]
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt r.isLt]
  rw [kSymmJoin_adj_inl_inr_of_mem_orbit (isKSymmetricAut_botFinRot k)
    (isSymmBase_botFinRot_singleton_zero k) hr_mem]
  constructor
  · rintro ⟨⟨j, b⟩, hb, heq⟩
    rw [sigmaAut_pow_apply, Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, hval⟩
    rw [heq_eq_eq] at hval
    exact ⟨b, hb, hval⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨i, b⟩, hb, sigmaAut_pow_apply G φ (r : ℕ) i b⟩

@[simp]
theorem orbitJoinGraph_adj_inr_inl {l : ℕ} {V : Fin l → Type*} {k : ℕ} [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} {i : Fin l} {v : V i} {r : Fin k} :
    (orbitJoinGraph k G φ B).Adj (.inr ⟨i, v⟩) (.inl r) ↔
      v ∈ (⇑((φ i) ^ (r : ℕ))) '' (B i) := by
  rw [SimpleGraph.adj_comm, orbitJoinGraph_adj_inl_inr]

/-- The canonical $k$-symmetric sum automorphism on `orbitJoinGraph k G φ B`. -/
def orbitJoinAut {l k : ℕ} [NeZero k] (hl : 0 < l)
    {V : Fin l → Type*} {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} (B : ∀ i : Fin l, Set (V i))
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i)) :
    orbitJoinGraph k G φ B ≃g orbitJoinGraph k G φ B :=
  have _hne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  kSymmJoinAut {0} {x : Σ i : Fin l, V i | x.2 ∈ B x.1}
    (isKSymmetricAut_botFinRot k).pow_eq_one
    (IsKSymmetricAut.sigmaAut hφ).pow_eq_one

theorem orbitJoinAut_def {l k : ℕ} [NeZero k] (hl : 0 < l)
    {V : Fin l → Type*} {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} (B : ∀ i : Fin l, Set (V i))
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i)) :
    (orbitJoinAut hl B hφ).toEquiv =
      (botFinRot k).toEquiv.sumCongr (sigmaAut G φ).toEquiv := by
  have _hne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact kSymmJoinAut_def {0} {x : Σ i : Fin l, V i | x.2 ∈ B x.1}
    (isKSymmetricAut_botFinRot k).pow_eq_one
    (IsKSymmetricAut.sigmaAut hφ).pow_eq_one

/-- The canonical base $\{0\} \sqcup \bigsqcup_{i=1}^l B_i$ of
`orbitJoinGraph k G φ B`. -/
def orbitJoinBase {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (B : ∀ i : Fin l, Set (V i)) : Set (Fin k ⊕ (Σ i : Fin l, V i)) :=
  (Sum.inl '' ({0} : Set (Fin k))) ∪ (Sum.inr '' {x : Σ i : Fin l, V i | x.2 ∈ B x.1})

theorem orbitJoinBase_def {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (B : ∀ i : Fin l, Set (V i)) :
    orbitJoinBase k B =
      (Sum.inl '' ({0} : Set (Fin k))) ∪
        (Sum.inr '' {x : Σ i : Fin l, V i | x.2 ∈ B x.1}) := by
  rfl

theorem mem_orbitJoinBase_inl_zero {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (B : ∀ i : Fin l, Set (V i)) :
    (.inl 0 : Fin k ⊕ (Σ i : Fin l, V i)) ∈ orbitJoinBase k B :=
  Or.inl ⟨0, rfl, rfl⟩

/-- For $l \ge 1$ and $k$-symmetric components $(G_i, \varphi_i)$, the orbit join
$\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ is $k$-symmetric. -/
theorem isKSymmetric_orbitJoinGraph {l k : ℕ} [NeZero k] (hl : 0 < l)
    {V : Fin l → Type*} {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} (B : ∀ i : Fin l, Set (V i))
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i)) :
    IsKSymmetric (orbitJoinGraph k G φ B) k := by
  have hne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  rw [orbitJoinGraph_def]
  exact IsKSymmetric.kSymmJoin {0} {x : Σ i : Fin l, V i | x.2 ∈ B x.1}
    (isKSymmetricAut_botFinRot k) (IsKSymmetricAut.sigmaAut hφ)

/-- For $l \ge 1$, `orbitJoinBase k B` is a base of `orbitJoinGraph k G φ B` under
`orbitJoinAut`. -/
theorem isSymmBase_orbitJoinBase {l k : ℕ} [NeZero k] (hl : 0 < l)
    {V : Fin l → Type*} {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} {B : ∀ i : Fin l, Set (V i)}
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i)) :
    IsSymmBase (orbitJoinGraph k G φ B) k (orbitJoinAut hl B hφ) (orbitJoinBase k B) := by
  have hne : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact IsSymmBase.kSymmJoin
    (isKSymmetricAut_botFinRot k) (isSymmBase_botFinRot_singleton_zero k)
    (IsKSymmetricAut.sigmaAut hφ) (IsSymmBase.sigmaGraph hφ hB)

private lemma exists_mem_base_of_nonempty {W : Type*} [Nonempty W] {H : SimpleGraph W}
    {k : ℕ} {ψ : H ≃g H} {S : Set W} (hS : IsSymmBase H k ψ S) : ∃ b : W, b ∈ S := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  have hcov : orbitUnion ψ k S = Set.univ := (isSymmBase_iff.mp hS).1
  rcases mem_orbitUnion.mp (hcov ▸ Set.mem_univ w₀) with ⟨_, b, hb, _⟩
  exact ⟨b, hb⟩

/-- In the subgraph of $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ induced by the canonical
base `orbitJoinBase k B`, the unique $\overline{K}_k$-base vertex `Sum.inl 0` is a cut-vertex
whenever $l \ge 2$ and each $G_i$ is nonempty. -/
theorem isCutVertex_induce_orbitJoinBase_inl_zero {l k : ℕ} [NeZero k] (hl : 2 ≤ l)
    {V : Fin l → Type*} [∀ i, Nonempty (V i)] {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} {B : ∀ i : Fin l, Set (V i)}
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i)) :
    ((orbitJoinGraph k G φ B).induce (orbitJoinBase k B)).IsCutVertex
      ⟨.inl 0, mem_orbitJoinBase_inl_zero k B⟩ := by
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨b₀, hb₀⟩ := exists_mem_base_of_nonempty (hB i₀)
  obtain ⟨b₁, hb₁⟩ := exists_mem_base_of_nonempty (hB i₁)
  let H := (orbitJoinGraph k G φ B).induce (orbitJoinBase k B)
  let c : orbitJoinBase k B := ⟨.inl 0, mem_orbitJoinBase_inl_zero k B⟩
  let u : orbitJoinBase k B := ⟨.inr ⟨i₀, b₀⟩, Or.inr ⟨⟨i₀, b₀⟩, hb₀, rfl⟩⟩
  let w : orbitJoinBase k B := ⟨.inr ⟨i₁, b₁⟩, Or.inr ⟨⟨i₁, b₁⟩, hb₁, rfl⟩⟩
  have huc_adj : H.Adj u c := by
    change (orbitJoinGraph k G φ B).Adj (.inr ⟨i₀, b₀⟩) (.inl 0)
    rw [orbitJoinGraph_adj_inr_inl]
    exact ⟨b₀, hb₀, by simp⟩
  have hcw_adj : H.Adj c w := by
    change (orbitJoinGraph k G φ B).Adj (.inl 0) (.inr ⟨i₁, b₁⟩)
    rw [orbitJoinGraph_adj_inl_inr]
    exact ⟨b₁, hb₁, by simp⟩
  have huc_ne : u ≠ c := by simp [u, c, Subtype.ext_iff]
  have hwc_ne : w ≠ c := by simp [w, c, Subtype.ext_iff]
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨u, w, huc_ne, hwc_ne, huc_adj.reachable.trans hcw_adj.reachable, ?_⟩
  intro p
  by_contra hnot
  have hcomp : ∀ {x y : orbitJoinBase k B} (q : H.Walk x y), c ∉ q.support →
      ∀ (i : Fin l) (vx : V i), x.1 = .inr ⟨i, vx⟩ → ∃ vy : V i, y.1 = .inr ⟨i, vy⟩ := by
    intro x y q
    induction q with
    | nil =>
      intro _ i vx hx
      exact ⟨vx, hx⟩
    | @cons x z y hxz q ih =>
      intro hnot_q i vx hx
      have hnot_tail : c ∉ q.support := fun h ↦ hnot_q (by simp [h])
      have hzc : z ≠ c := fun h ↦ hnot_tail (h ▸ q.start_mem_support)
      rcases z with ⟨r | ⟨j, vz⟩, hz_mem⟩
      · rcases hz_mem with ⟨r', hr'0, hr'eq⟩ | ⟨_, _, hcontra⟩
        · rw [Set.mem_singleton_iff] at hr'0
          subst hr'0
          cases Sum.inl.inj hr'eq
          exact False.elim (hzc rfl)
        · cases hcontra
      · have hij : i = j := by
          by_contra hij_ne
          have hadj_raw : (orbitJoinGraph k G φ B).Adj x.1 (.inr ⟨j, vz⟩) := hxz
          rw [hx] at hadj_raw
          exact orbitJoinGraph_not_adj_inr_inr_of_ne hij_ne vx vz hadj_raw
        subst hij
        exact ih hnot_tail i vz rfl
  obtain ⟨vy, hvy⟩ := hcomp p hnot i₀ b₀ rfl
  have heq : (⟨i₁, b₁⟩ : Σ i : Fin l, V i) = ⟨i₀, vy⟩ := Sum.inr.inj hvy
  exact hi01 (Sigma.mk.inj_iff.mp heq).1.symm

private lemma det_orbitJoin_charmatrix {l : ℕ} (hl : 0 < l) (u : Fin l → ℝ) (n : ℝ)
    (hn : ∑ j : Fin l, u j = n) :
    (Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ Polynomial.X - Polynomial.C n)
      (Matrix.of fun (_ : Unit) (j : Fin l) ↦ Polynomial.C (u j))
      (Matrix.of fun (_ : Fin l) (_ : Unit) ↦ (1 : ℝ[X]))
      ((Polynomial.X - 1 : ℝ[X]) • (1 : Matrix (Fin l) (Fin l) ℝ[X]))).det =
      (Polynomial.X - 1) ^ (l - 1) * Polynomial.X *
        (Polynomial.X - Polynomial.C (n + 1)) := by
  let d : ℝ[X] := Polynomial.X - 1
  let A : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ[X] :=
    Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ Polynomial.X - Polynomial.C n)
      (Matrix.of fun (_ : Unit) (j : Fin l) ↦ Polynomial.C (u j))
      (Matrix.of fun (_ : Fin l) (_ : Unit) ↦ (1 : ℝ[X]))
      (d • (1 : Matrix (Fin l) (Fin l) ℝ[X]))
  let E : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ[X] :=
    Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) ↦ d)
      (Matrix.of fun (_ : Unit) (j : Fin l) ↦ -Polynomial.C (u j))
      0
      (1 : Matrix (Fin l) (Fin l) ℝ[X])
  have hE_det : E.det = d := by
    dsimp [E]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_unique]
    rfl
  have hEA : E * A =
      Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦
          d * (Polynomial.X - Polynomial.C n) - Polynomial.C n)
        0
        (Matrix.of fun (_ : Fin l) (_ : Unit) ↦ (1 : ℝ[X]))
        (d • (1 : Matrix (Fin l) (Fin l) ℝ[X])) := by
    dsimp [E, A]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · refine Matrix.ext fun _ _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
        Matrix.of_apply, mul_one, Finset.sum_neg_distrib, ← map_sum, hn]
      ring
    · refine Matrix.ext fun _ j ↦ ?_
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
        Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply]
      ring
    · simp
    · simp
  have hd_ne : d ≠ 0 := by
    simpa [d] using Polynomial.X_sub_C_ne_zero (1 : ℝ)
  apply mul_left_cancel₀ hd_ne
  calc
    d * A.det = E.det * A.det := by rw [hE_det]
    _ = (E * A).det := (Matrix.det_mul E A).symm
    _ = (d * (Polynomial.X - Polynomial.C n) - Polynomial.C n) * (d ^ l) := by
      rw [hEA, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_smul,
        Fintype.card_fin, Matrix.det_one, mul_one]
      rfl
    _ = d * (d ^ (l - 1) * (d * (Polynomial.X - Polynomial.C n) - Polynomial.C n)) := by
      have hpow : d ^ l = d * d ^ (l - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hl]
      rw [hpow]
      ring
    _ = d * ((Polynomial.X - 1) ^ (l - 1) * Polynomial.X *
          (Polynomial.X - Polynomial.C (n + 1))) := by
      congr 1
      simp only [d, map_add, map_one]
      ring

/-- For any positive integers $l$ and $k$ and any family $G_1, \dots, G_l$ of finite nonempty
$k$-symmetric graphs with $k$-symmetric automorphisms $\varphi_i$ and bases $B_i$, the orbit join
$G = \overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ satisfies $m_G(1) \ge l - 1$. -/
theorem lapMultiplicity_one_orbitJoinGraph_ge {l k : ℕ} [NeZero k] (hl : 0 < l)
    {V : Fin l → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i))
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i)) :
    l - 1 ≤ (orbitJoinGraph k G φ B).lapMultiplicity 1 := by
  classical
  let Γ := orbitJoinGraph k G φ B
  let π : Fin k ⊕ (Σ i : Fin l, V i) → Unit ⊕ Fin l
    | .inl _ => .inl ()
    | .inr x => .inr x.1
  have hπ_surj : Function.Surjective π := by
    rintro (⟨⟩ | i)
    · exact ⟨.inl 0, rfl⟩
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty (V i))
      exact ⟨.inr ⟨i, v₀⟩, rfl⟩
  let nVec : Fin l → ℕ := fun i ↦ Fintype.card (V i) / k
  let n : ℝ := ∑ j : Fin l, (nVec j : ℝ)
  let c : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℕ :=
    Matrix.of fun a b ↦
      match a, b with
      | .inl _, .inl _ => 0
      | .inl _, .inr j => nVec j
      | .inr _, .inl _ => 1
      | .inr _, .inr _ => 0
  have hoff : ∀ (a b : Unit ⊕ Fin l), a ≠ b →
      ∀ x : Fin k ⊕ (Σ i : Fin l, V i), π x = a →
        (Finset.univ.filter fun y ↦ Γ.Adj x y ∧ π y = b).card = c a b := by
    intro a b hab x hπx
    rcases x with r | ⟨i, u⟩
    · cases hπx
      rcases b with ⟨⟩ | j
      · exact False.elim (hab rfl)
      · have hbij :
            (Finset.univ.filter fun y : Fin k ⊕ (Σ s : Fin l, V s) ↦
              Γ.Adj (.inl r) y ∧ π y = .inr j).card =
            (Finset.univ.filter fun w : V j ↦ w ∈ (⇑((φ j) ^ (r : ℕ))) '' (B j)).card := by
          refine (Finset.card_bij
            (fun (w : V j) _ ↦ (.inr ⟨j, w⟩ : Fin k ⊕ (Σ s : Fin l, V s))) ?_ ?_ ?_).symm
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨orbitJoinGraph_adj_inl_inr.mpr hw, rfl⟩
          · intro w₁ _ w₂ _ h
            exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
          · rintro (r' | ⟨j', w⟩) hy
            · simp [π] at hy
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Sum.inr.injEq] at hy
              rcases hy with ⟨hadj, rfl⟩
              refine ⟨w, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact orbitJoinGraph_adj_inl_inr.mp hadj
        rw [hbij, card_orbit_slice_eq_div r (hφ j) (hB j)]
        rfl
    · cases hπx
      rcases b with ⟨⟩ | j
      · obtain ⟨r₀, hr₀, hr₀_uniq⟩ := (hφ i).existsUnique_mem_orbit_of_isSymmBase (hB i) u
        have hsingleton :
            (Finset.univ.filter fun y : Fin k ⊕ (Σ s : Fin l, V s) ↦
              Γ.Adj (.inr ⟨i, u⟩) y ∧ π y = .inl ()) = {.inl r₀} := by
          ext y
          rcases y with r | ⟨j', w⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Finset.mem_singleton,
              Sum.inl.injEq, Γ, orbitJoinGraph_adj_inr_inl, and_true]
            exact ⟨fun hr ↦ hr₀_uniq r hr, fun h ↦ h ▸ hr₀⟩
          · simp [π]
        rw [hsingleton, Finset.card_singleton]
        rfl
      · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inr h)
        have hempty :
            (Finset.univ.filter fun y : Fin k ⊕ (Σ s : Fin l, V s) ↦
              Γ.Adj (.inr ⟨i, u⟩) y ∧ π y = .inr j) = ∅ := by
          ext y
          rcases y with r | ⟨j', w⟩
          · simp [π]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Sum.inr.injEq,
              Finset.notMem_empty, iff_false, not_and]
            rintro hadj rfl
            exact orbitJoinGraph_not_adj_inr_inr_of_ne hij u w hadj
        rw [hempty, Finset.card_empty]
        rfl
  let M : Matrix (Unit ⊕ Fin l) (Unit ⊕ Fin l) ℝ :=
    Matrix.of fun a b ↦ if a = b then ∑ s ∈ Finset.univ.erase a, (c a s : ℝ) else -(c a b : ℝ)
  have heq_part : Matrix.IsEquitablePartition π M (Γ.lapMatrix ℝ) :=
    isEquitablePartition_lapMatrix_of_offDiag_deg Γ π c hoff
  have hM_cm : M.charmatrix =
      Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ Polynomial.X - Polynomial.C n)
        (Matrix.of fun (_ : Unit) (j : Fin l) ↦ Polynomial.C (nVec j : ℝ))
        (Matrix.of fun (_ : Fin l) (_ : Unit) ↦ (1 : ℝ[X]))
        ((Polynomial.X - 1 : ℝ[X]) • (1 : Matrix (Fin l) (Fin l) ℝ[X])) := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · have hsum0 :
          ∑ s ∈ Finset.univ.erase (Sum.inl () : Unit ⊕ Fin l), (c (.inl ()) s : ℝ) = n := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_sum_type]
        simp [c, n]
      simp only [Matrix.charmatrix_apply_eq, M, Matrix.of_apply, ite_true, hsum0,
        Matrix.fromBlocks_apply₁₁]
    · simp [M, c]
    · simp [M, c]
    · by_cases hij : i = j
      · subst hij
        have hsum_i :
            ∑ s ∈ Finset.univ.erase (Sum.inr i : Unit ⊕ Fin l), (c (.inr i) s : ℝ) = 1 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_sum_type]
          simp [c]
        simp only [Matrix.charmatrix_apply_eq, M, Matrix.of_apply, ite_true, hsum_i, map_one,
          Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · simp [M, c, hij]
  have hcp : M.charpoly =
      (Polynomial.X - 1) ^ (l - 1) * Polynomial.X * (Polynomial.X - Polynomial.C (n + 1)) := by
    rw [Matrix.charpoly, hM_cm]
    exact det_orbitJoin_charmatrix hl (fun j ↦ (nVec j : ℝ)) n rfl
  have hmult : l - 1 ≤ M.charpoly.rootMultiplicity 1 := by
    rw [Polynomial.le_rootMultiplicity_iff M.charpoly_monic.ne_zero]
    refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C (n + 1)), ?_⟩
    rw [hcp, map_one, mul_assoc]
  exact hmult.trans (SimpleGraph.le_lapMultiplicity_of_isEquitablePartition hπ_surj heq_part 1)

private def orbitJoinInrHom {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    (G : ∀ i : Fin l, SimpleGraph (V i)) (φ : ∀ i : Fin l, G i ≃g G i)
    (B : ∀ i : Fin l, Set (V i)) (i : Fin l) : G i →g orbitJoinGraph k G φ B where
  toFun u := .inr ⟨i, u⟩
  map_rel' h := orbitJoinGraph_adj_inr_inr_same.mpr h

private lemma exists_walk_inr_avoid {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} {i : Fin l} (hconn : (G i).Connected) (u w : V i) :
    ∃ p : (orbitJoinGraph k G φ B).Walk (.inr ⟨i, u⟩) (.inr ⟨i, w⟩),
      ∀ z ∈ p.support, ∃ y : V i, z = .inr ⟨i, y⟩ := by
  obtain ⟨q⟩ := hconn u w
  let q' := q.map (orbitJoinInrHom k G φ B i)
  have hsupp : q'.support = List.map (orbitJoinInrHom k G φ B i) q.support :=
    SimpleGraph.Walk.support_map (orbitJoinInrHom k G φ B i) q
  refine ⟨q', fun z hz ↦ ?_⟩
  have hz' : z ∈ q'.support := hz
  rw [hsupp, List.mem_map] at hz'
  rcases hz' with ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

private lemma exists_walk_inl_via_comp {l : ℕ} {V : Fin l → Type*} (k : ℕ) [NeZero k]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)} (i : Fin l) (hconn : (G i).Connected)
    (hB : IsSymmBase (G i) k (φ i) (B i)) (r₁ r₂ : Fin k) :
    ∃ p : (orbitJoinGraph k G φ B).Walk (.inl r₁) (.inl r₂),
      ∀ z ∈ p.support, z = .inl r₁ ∨ z = .inl r₂ ∨ ∃ y : V i, z = .inr ⟨i, y⟩ := by
  have hne : Nonempty (V i) := hconn.nonempty
  obtain ⟨b, hb⟩ := exists_mem_base_of_nonempty hB
  let u₁ : V i := ((φ i) ^ (r₁ : ℕ)) b
  let u₂ : V i := ((φ i) ^ (r₂ : ℕ)) b
  have hadj₁ : (orbitJoinGraph k G φ B).Adj (.inl r₁) (.inr ⟨i, u₁⟩) :=
    orbitJoinGraph_adj_inl_inr.mpr ⟨b, hb, rfl⟩
  have hadj₂ : (orbitJoinGraph k G φ B).Adj (.inr ⟨i, u₂⟩) (.inl r₂) :=
    orbitJoinGraph_adj_inr_inl.mpr ⟨b, hb, rfl⟩
  obtain ⟨q, hq⟩ := exists_walk_inr_avoid k (φ := φ) (B := B) hconn u₁ u₂
  refine ⟨SimpleGraph.Walk.cons hadj₁
    (q.append (SimpleGraph.Walk.cons hadj₂ SimpleGraph.Walk.nil)), ?_⟩
  intro z hz
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons,
    SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_nil] at hz
  rcases hz with rfl | hzq | rfl | rfl | hnil
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (hq z hzq))
  · exact Or.inr (Or.inr ⟨u₂, rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · cases hnil

/-- If $l, k \ge 2$ and $G_1, \dots, G_l$ are connected $k$-symmetric graphs with $k$-symmetric
automorphisms $\varphi_i$ and bases $B_i$, then the orbit join
$G = \overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ is both $2$-vertex-connected and
Cartesian-product prime. -/
theorem isVertexConnected_two_and_isBoxProdPrime_orbitJoinGraph
    {l k : ℕ} [NeZero k] (hl : 2 ≤ l) (hk : 2 ≤ k)
    {V : Fin l → Type*} {G : ∀ i : Fin l, SimpleGraph (V i)}
    {φ : ∀ i : Fin l, G i ≃g G i} {B : ∀ i : Fin l, Set (V i)}
    (hconn : ∀ i : Fin l, (G i).Connected)
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i)) :
    (orbitJoinGraph k G φ B).IsVertexConnected 2 ∧
      (orbitJoinGraph k G φ B).IsBoxProdPrime := by
  let Γ := orbitJoinGraph k G φ B
  let r₀_def : Fin k := ⟨0, by omega⟩
  let r₁_def : Fin k := ⟨1, by omega⟩
  let i₀_def : Fin l := ⟨0, by omega⟩
  let i₁_def : Fin l := ⟨1, by omega⟩
  have hr01 : r₀_def ≠ r₁_def := by simp [r₀_def, r₁_def, Fin.ext_iff]
  have hi01 : i₀_def ≠ i₁_def := by simp [i₀_def, i₁_def, Fin.ext_iff]
  have hne_V : ∀ i : Fin l, Nonempty (V i) := fun i ↦ (hconn i).nonempty
  obtain ⟨v₀_wit⟩ := hne_V i₀_def
  have hcard3 : 3 ≤ ENat.card (Fin k ⊕ (Σ i : Fin l, V i)) := by
    let f : Fin 3 → Fin k ⊕ (Σ i : Fin l, V i)
      | 0 => .inl r₀_def
      | 1 => .inl r₁_def
      | 2 => .inr ⟨i₀_def, v₀_wit⟩
    have hf : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, hr01.symm]
    calc
      (3 : ℕ∞) = ENat.card (Fin 3) := by simp [ENat.card_eq_coe_fintype_card]
      _ ≤ ENat.card (Fin k ⊕ (Σ i : Fin l, V i)) := ENat.card_le_card_of_injective hf
  have hreach_inl0 : ∀ x : Fin k ⊕ (Σ i : Fin l, V i), Γ.Reachable x (.inl r₀_def) := by
    rintro (r | ⟨i, u⟩)
    · obtain ⟨p, _⟩ := exists_walk_inl_via_comp k (φ := φ) i₀_def (hconn i₀_def) (hB i₀_def)
        r r₀_def
      exact ⟨p⟩
    · have hcov : orbitUnion (φ i) k (B i) = Set.univ := (isSymmBase_iff.mp (hB i)).1
      rcases mem_orbitUnion.mp (hcov ▸ Set.mem_univ u) with ⟨r, b, hb, hrb⟩
      have hadj : Γ.Adj (.inr ⟨i, u⟩) (.inl r) := orbitJoinGraph_adj_inr_inl.mpr ⟨b, hb, hrb⟩
      obtain ⟨p, _⟩ := exists_walk_inl_via_comp k (φ := φ) i₀_def (hconn i₀_def) (hB i₀_def)
        r r₀_def
      exact hadj.reachable.trans ⟨p⟩
  have hΓ_conn : Γ.Connected :=
    SimpleGraph.Connected.mk fun x y ↦ (hreach_inl0 x).trans (hreach_inl0 y).symm
  have hno_cut : ∀ v : Fin k ⊕ (Σ i : Fin l, V i), ¬ Γ.IsCutVertex v := by
    intro v hcut
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨u, w, huv, hwv, _, hall⟩ := hcut
    have hex_hub : ∃ h : Fin k ⊕ (Σ i : Fin l, V i),
        ∀ x : Fin k ⊕ (Σ i : Fin l, V i), x ≠ v →
          ∃ p : Γ.Walk x h, v ∉ p.support := by
      rcases v with r_cut | ⟨i_cut, x_cut⟩
      · let r_hub : Fin k := if r_cut = r₀_def then r₁_def else r₀_def
        have hhub_ne : r_hub ≠ r_cut := by
          dsimp [r_hub]
          split_ifs with h
          · exact h ▸ hr01.symm
          · exact Ne.symm h
        refine ⟨.inl r_hub, fun x hxv ↦ ?_⟩
        rcases x with r | ⟨i, y⟩
        · have hrc : r ≠ r_cut := fun h ↦ hxv (congrArg Sum.inl h)
          obtain ⟨p, hp⟩ := exists_walk_inl_via_comp k (φ := φ) i₀_def (hconn i₀_def) (hB i₀_def)
            r r_hub
          refine ⟨p, fun hmem ↦ ?_⟩
          rcases hp (.inl r_cut) hmem with heq | heq | ⟨_, hcontra⟩
          · exact hrc (Sum.inl.inj heq).symm
          · exact hhub_ne (Sum.inl.inj heq).symm
          · cases hcontra
        · obtain ⟨b, hb⟩ := exists_mem_base_of_nonempty (hB i)
          obtain ⟨q, hq⟩ := exists_walk_inr_avoid k (φ := φ) (B := B) (hconn i) y
            (((φ i) ^ (r_hub : ℕ)) b)
          have hadj_end : Γ.Adj (.inr ⟨i, ((φ i) ^ (r_hub : ℕ)) b⟩) (.inl r_hub) :=
            orbitJoinGraph_adj_inr_inl.mpr ⟨b, hb, rfl⟩
          refine ⟨q.append (SimpleGraph.Walk.cons hadj_end SimpleGraph.Walk.nil), fun hmem ↦ ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff] at hmem
          rcases hmem with hmq | hmc
          · obtain ⟨_, hcontra⟩ := hq (.inl r_cut) hmq
            cases hcontra
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hmc
            rcases hmc with hcontra | heq
            · cases hcontra
            · exact hhub_ne (Sum.inl.inj heq).symm
      · let i_alt : Fin l := if i_cut = i₀_def then i₁_def else i₀_def
        have hialt_ne : i_alt ≠ i_cut := by
          dsimp [i_alt]
          split_ifs with h
          · exact h ▸ hi01.symm
          · exact Ne.symm h
        have hinl_avoid : ∀ r : Fin k, ∃ p : Γ.Walk (.inl r) (.inl r₀_def),
            (.inr ⟨i_cut, x_cut⟩ : Fin k ⊕ (Σ s : Fin l, V s)) ∉ p.support := by
          intro r
          obtain ⟨p, hp⟩ := exists_walk_inl_via_comp k (φ := φ) i_alt (hconn i_alt) (hB i_alt)
            r r₀_def
          refine ⟨p, fun hmem ↦ ?_⟩
          rcases hp (.inr ⟨i_cut, x_cut⟩) hmem with hcontra | hcontra | ⟨y, heq⟩
          · cases hcontra
          · cases hcontra
          · exact hialt_ne (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1.symm
        refine ⟨.inl r₀_def, fun x hxv ↦ ?_⟩
        rcases x with r | ⟨i, y⟩
        · exact hinl_avoid r
        · have hcov : orbitUnion (φ i) k (B i) = Set.univ := (isSymmBase_iff.mp (hB i)).1
          rcases mem_orbitUnion.mp (hcov ▸ Set.mem_univ y) with ⟨r, b, hb, hrb⟩
          have hadj : Γ.Adj (.inr ⟨i, y⟩) (.inl r) := orbitJoinGraph_adj_inr_inl.mpr ⟨b, hb, hrb⟩
          obtain ⟨p, hp⟩ := hinl_avoid r
          refine ⟨SimpleGraph.Walk.cons hadj p, fun hmem ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmp
          · exact hxv heq.symm
          · exact hp hmp
    obtain ⟨h, hhub⟩ := hex_hub
    obtain ⟨pu, hpu⟩ := hhub u huv
    obtain ⟨pw, hpw⟩ := hhub w hwv
    have hmem := hall (pu.append pw.reverse)
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    exact hmem.elim hpu hpw
  have h2conn : Γ.IsVertexConnected 2 :=
    SimpleGraph.isVertexConnected_two_iff.mpr ⟨hcard3, hΓ_conn, hno_cut⟩
  have hprime : Γ.IsBoxProdPrime := by
    have hnt : Nontrivial (Fin k ⊕ (Σ i : Fin l, V i)) :=
      ⟨.inl r₀_def, .inl r₁_def, fun h ↦ hr01 (Sum.inl.inj h)⟩
    let π_fib : Fin k ⊕ (Σ i : Fin l, V i) → Option (Fin l)
      | .inl _ => none
      | .inr x => some x.1
    obtain ⟨b₀, hb₀⟩ := exists_mem_base_of_nonempty (hB i₀_def)
    obtain ⟨b₁, hb₁⟩ := exists_mem_base_of_nonempty (hB i₁_def)
    refine SimpleGraph.isBoxProdPrime_of_no_cross_common_neighbor hΓ_conn hnt (.inl r₀_def) π_fib
      ⟨.inr ⟨i₀_def, b₀⟩, .inr ⟨i₁_def, b₁⟩, ?_, ?_, ?_⟩ ?_
    · exact orbitJoinGraph_adj_inl_inr.mpr ⟨b₀, hb₀, by simp [r₀_def]⟩
    · exact orbitJoinGraph_adj_inl_inr.mpr ⟨b₁, hb₁, by simp [r₀_def]⟩
    · simp [π_fib, hi01]
    · intro x y z hux huy hzu hxz hyz
      rcases x with rx | ⟨i, vx⟩
      · exact False.elim (orbitJoinGraph_not_adj_inl_inl r₀_def rx hux)
      rcases y with ry | ⟨j, vy⟩
      · exact False.elim (orbitJoinGraph_not_adj_inl_inl r₀_def ry huy)
      rcases z with rz | ⟨s, vz⟩
      · have hrz : rz ≠ r₀_def := fun h ↦ hzu (congrArg Sum.inl h)
        have hvx0 : vx ∈ (⇑((φ i) ^ (r₀_def : ℕ))) '' (B i) :=
          orbitJoinGraph_adj_inl_inr.mp hux
        have hvxr : vx ∈ (⇑((φ i) ^ (rz : ℕ))) '' (B i) :=
          orbitJoinGraph_adj_inr_inl.mp hxz
        exact False.elim
          (Set.disjoint_left.mp ((hφ i).pairwise_disjoint_of_isSymmBase (hB i) hrz) hvxr hvx0)
      · have his : i = s := by
          by_contra his_ne
          exact orbitJoinGraph_not_adj_inr_inr_of_ne his_ne vx vz hxz
        have hjs : j = s := by
          by_contra hjs_ne
          exact orbitJoinGraph_not_adj_inr_inr_of_ne hjs_ne vy vz hyz
        simp [π_fib, his, hjs]
  exact ⟨h2conn, hprime⟩

/-- **Sharpness of component connectedness**: if $l, k \ge 2$ and one component $G_{i_0}$ is
edgeless ($G_{i_0} = \perp$, e.g. $G_1 = \overline{K}_k$), then `Sum.inl 0` is a cut-vertex of
$\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ (separating the leaf vertex in $B_{i_0}$ from
the remaining components). -/
theorem isCutVertex_orbitJoinGraph_of_eq_bot
    {l k : ℕ} [NeZero k] (hl : 2 ≤ l)
    {V : Fin l → Type*} [∀ i, Nonempty (V i)]
    {G : ∀ i : Fin l, SimpleGraph (V i)} {φ : ∀ i : Fin l, G i ≃g G i}
    {B : ∀ i : Fin l, Set (V i)}
    (hφ : ∀ i : Fin l, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : Fin l, IsSymmBase (G i) k (φ i) (B i))
    {i₀ : Fin l} (hbot : G i₀ = ⊥) :
    (orbitJoinGraph k G φ B).IsCutVertex (.inl 0) := by
  let Γ := orbitJoinGraph k G φ B
  let idx₀ : Fin l := ⟨0, by omega⟩
  let idx₁ : Fin l := ⟨1, by omega⟩
  have hidx01 : idx₀ ≠ idx₁ := by simp [idx₀, idx₁, Fin.ext_iff]
  let i₁ : Fin l := if i₀ = idx₀ then idx₁ else idx₀
  have hi01 : i₁ ≠ i₀ := by
    dsimp [i₁]
    split_ifs with h
    · exact h ▸ hidx01.symm
    · exact Ne.symm h
  obtain ⟨b₀, hb₀⟩ := exists_mem_base_of_nonempty (hB i₀)
  obtain ⟨b₁, hb₁⟩ := exists_mem_base_of_nonempty (hB i₁)
  let u : Fin k ⊕ (Σ i : Fin l, V i) := .inr ⟨i₀, b₀⟩
  let w : Fin k ⊕ (Σ i : Fin l, V i) := .inr ⟨i₁, b₁⟩
  have hu0 : Γ.Adj u (.inl 0) :=
    orbitJoinGraph_adj_inr_inl.mpr ⟨b₀, hb₀, by simp⟩
  have h0w : Γ.Adj (.inl 0) w :=
    orbitJoinGraph_adj_inl_inr.mpr ⟨b₁, hb₁, by simp⟩
  have huw_ne : u ≠ w := fun h ↦
    hi01.symm (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1
  have hleaf : ∀ z : Fin k ⊕ (Σ i : Fin l, V i), Γ.Adj u z → z = .inl 0 := by
    rintro (r | ⟨j, vz⟩) huz
    · congr 1
      by_contra hr0
      have hb0_zero : b₀ ∈ (⇑((φ i₀) ^ (0 : ℕ))) '' (B i₀) := ⟨b₀, hb₀, by simp⟩
      have hb0_r : b₀ ∈ (⇑((φ i₀) ^ (r : ℕ))) '' (B i₀) :=
        orbitJoinGraph_adj_inr_inl.mp huz
      exact Set.disjoint_left.mp
        ((hφ i₀).pairwise_disjoint_of_isSymmBase (hB i₀) hr0) hb0_r hb0_zero
    · by_cases hij : i₀ = j
      · subst hij
        have hadj_i0 : (G i₀).Adj b₀ vz := orbitJoinGraph_adj_inr_inr_same.mp huz
        rw [hbot] at hadj_i0
        exact False.elim hadj_i0
      · exact False.elim (orbitJoinGraph_not_adj_inr_inr_of_ne hij b₀ vz huz)
  have hwalk : ∀ {x y : Fin k ⊕ (Σ i : Fin l, V i)} (q : Γ.Walk x y),
      x = u → x ≠ y → (.inl 0 : Fin k ⊕ (Σ i : Fin l, V i)) ∈ q.support := by
    intro x y q hxu hxy
    cases q with
    | nil => exact False.elim (hxy rfl)
    | @cons _ z _ hxz q' =>
      have hz0 : z = .inl 0 := hleaf z (hxu ▸ hxz)
      subst hz0
      exact List.mem_cons_of_mem _ q'.start_mem_support
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨u, w, by simp [u], by simp [w], hu0.reachable.trans h0w.reachable,
    fun p ↦ hwalk p rfl huw_ne⟩

private def botFirstGraph (m k : ℕ) : Fin (m + 2) → SimpleGraph (Fin k) :=
  Fin.cases (⊥ : SimpleGraph (Fin k)) (fun _ ↦ completeGraph (Fin k))

private def botFirstAut (m k : ℕ) [NeZero k] :
    ∀ i : Fin (m + 2), botFirstGraph m k i ≃g botFirstGraph m k i :=
  Fin.cases (botFinRot k) (fun _ ↦ completeGraphFinRot k)

/-- Concrete counterexample with $G_1 = \overline{K}_k$ and $G_i = K_k$ ($i \ge 2$) on $l = m + 2$
components ($k \ge 1$): there exist $k$-symmetric components $(G_i, \varphi_i, B_i)$ with
$G_0 = \overline{K}_k$ such that $\overline{K}_k \vee_k (G_1 \cup \cdots \cup G_l)$ has cut-vertex
`Sum.inl 0` and is not $2$-vertex-connected. -/
theorem isCutVertex_and_not_isVertexConnected_two_orbitJoinGraph_bot
    (m : ℕ) (k : ℕ) [NeZero k] :
    ∃ (G : Fin (m + 2) → SimpleGraph (Fin k)) (φ : ∀ i, G i ≃g G i)
      (B : Fin (m + 2) → Set (Fin k)),
      G 0 = ⊥ ∧
      (∀ i, IsKSymmetricAut (G i) k (φ i)) ∧
      (∀ i, IsSymmBase (G i) k (φ i) (B i)) ∧
      (orbitJoinGraph k G φ B).IsCutVertex (.inl 0) ∧
      ¬ (orbitJoinGraph k G φ B).IsVertexConnected 2 := by
  have hne : ∀ _ : Fin (m + 2), Nonempty (Fin k) := fun _ ↦ ⟨0⟩
  let G := botFirstGraph m k
  let φ := botFirstAut m k
  let B : Fin (m + 2) → Set (Fin k) := fun _ ↦ {0}
  have hφ : ∀ i : Fin (m + 2), IsKSymmetricAut (G i) k (φ i) :=
    Fin.cases (isKSymmetricAut_botFinRot k) (fun _ ↦ isKSymmetricAut_completeGraphFinRot k)
  have hB : ∀ i : Fin (m + 2), IsSymmBase (G i) k (φ i) (B i) := fun i ↦
    (hφ i).isSymmBase_singleton (Fintype.card_fin k) 0
  have hcut : (orbitJoinGraph k G φ B).IsCutVertex (.inl 0) :=
    isCutVertex_orbitJoinGraph_of_eq_bot (by omega) hφ hB (i₀ := 0) rfl
  exact ⟨G, φ, B, rfl, hφ, hB, hcut,
    fun h2 ↦ (SimpleGraph.isVertexConnected_two_iff.mp h2).2.2 (.inl 0) hcut⟩

/-! ### 4. Unbounded Multiplicity of Laplacian Eigenvalue $1$ -/

/-- Explicit $2$-connected Cartesian-product prime graph
$\overline{K}_2 \vee_2 ((n + 1) K_2)$ on $2n + 4$ vertices whose Laplacian eigenvalue $1$ has
multiplicity at least $n$. -/
def mainEigenvalueOneGraph (n : ℕ) :
    SimpleGraph (Fin 2 ⊕ (Σ _ : Fin (n + 1), Fin 2)) :=
  orbitJoinGraph 2 (fun _ : Fin (n + 1) ↦ completeGraph (Fin 2))
    (fun _ ↦ completeGraphFinRot 2) (fun _ ↦ {0})

theorem mainEigenvalueOneGraph_def (n : ℕ) :
    mainEigenvalueOneGraph n =
      orbitJoinGraph 2 (fun _ : Fin (n + 1) ↦ completeGraph (Fin 2))
        (fun _ ↦ completeGraphFinRot 2) (fun _ ↦ {0}) := by
  rfl

/-- For every positive integer $n$, `mainEigenvalueOneGraph n` is $2$-vertex-connected,
Cartesian-product prime, and satisfies $m_G(1) \ge n$. -/
theorem mainEigenvalueOneGraph_spec {n : ℕ} (hn : 0 < n) :
    (mainEigenvalueOneGraph n).IsVertexConnected 2 ∧
      (mainEigenvalueOneGraph n).IsBoxProdPrime ∧
      n ≤ (mainEigenvalueOneGraph n).lapMultiplicity 1 := by
  have hconn : ∀ _ : Fin (n + 1), (completeGraph (Fin 2)).Connected := fun _ ↦
    SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable huv
  have hφ : ∀ _ : Fin (n + 1), IsKSymmetricAut (completeGraph (Fin 2)) 2 (completeGraphFinRot 2) :=
    fun _ ↦ isKSymmetricAut_completeGraphFinRot 2
  have hB : ∀ _ : Fin (n + 1),
      IsSymmBase (completeGraph (Fin 2)) 2 (completeGraphFinRot 2) {0} :=
    fun _ ↦ isSymmBase_completeGraphFinRot_singleton_zero 2
  rw [mainEigenvalueOneGraph_def]
  obtain ⟨h2conn, hprime⟩ :=
    isVertexConnected_two_and_isBoxProdPrime_orbitJoinGraph (by omega) (by decide) hconn hφ hB
  have hmult := lapMultiplicity_one_orbitJoinGraph_ge (Nat.succ_pos n)
    (fun _ : Fin (n + 1) ↦ completeGraph (Fin 2))
    (fun _ ↦ completeGraphFinRot 2) (fun _ ↦ {0}) hφ hB
  exact ⟨h2conn, hprime, by simpa using hmult⟩

/-- For every positive integer $n$, there exists a finite $2$-vertex-connected Cartesian-product
prime simple graph $G$ whose Laplacian eigenvalue $1$ has multiplicity $m_G(1) \ge n$. -/
theorem exists_two_connected_boxProdPrime_lapMultiplicity_one_ge (n : ℕ) (hn : 0 < n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected 2 ∧ G.IsBoxProdPrime ∧ n ≤ G.lapMultiplicity 1 :=
  ⟨Fin 2 ⊕ (Σ _ : Fin (n + 1), Fin 2), inferInstance, mainEigenvalueOneGraph n,
    mainEigenvalueOneGraph_spec hn⟩

end OrbitJoin

end Papers.arxiv_2211_11164
