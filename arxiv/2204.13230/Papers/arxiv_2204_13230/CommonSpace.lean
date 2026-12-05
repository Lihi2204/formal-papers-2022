module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Saari, "Connecting Arrow's
   Theorem, Voting Theory, and the Traveling Salesperson Problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald G. Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Prod

/-!
# Common Asymmetric Pair Space, Orthogonal Decomposition, and Transitive Rankings

This module formalizes the common Euclidean space $\mathbb{R}_A^{\binom{n}{2}}$ of skew-symmetric
pairwise differences shared by pairwise majority voting and the asymmetric Traveling Salesperson
Problem, together with its orthogonal decomposition into strongly transitive and cyclic subspaces,
explicit vertex-sum projection formulas, and ranking comparisons, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13230.OrderedPair`, `Papers.arxiv_2204_13230.AsymPairSpace`:
  strictly ordered pairs $(i, j)$ on `Fin n` and the Euclidean space $\mathbb{R}_A^{\binom{n}{2}}$
  of dimension $\binom{n}{2}$.
* `Papers.arxiv_2204_13230.asymEntry`, `Papers.arxiv_2204_13230.ofSkewFun`,
  `Papers.arxiv_2204_13230.skewMatrixSubspace`, `Papers.arxiv_2204_13230.asymSkewMatrixEquiv`:
  skew-symmetric entry evaluation $d_{i, j} = -d_{j, i}$, constructor from skew-symmetric functions,
  half-sum inner product formula, and linear equivalence with $n \times n$ skew-symmetric matrices.
* `Papers.arxiv_2204_13230.IsStronglyTransitive`,
  `Papers.arxiv_2204_13230.stronglyTransitiveSubspace`,
  `Papers.arxiv_2204_13230.stronglyTransitiveFirstRowEquiv`,
  `Papers.arxiv_2204_13230.finrank_stronglyTransitiveSubspace`:
  strong transitivity $d_{i, j} + d_{j, k} = d_{i, k}$, potential characterization, the subspace
  $\mathbb{ST}_A^n$, first-row coordinate equivalence, and dimension $n - 1$.
* `Papers.arxiv_2204_13230.cyclicSubspace`, `Papers.arxiv_2204_13230.CycleTripleIndex`,
  `Papers.arxiv_2204_13230.threeCycleVec`, `Papers.arxiv_2204_13230.threeCycleBasis`,
  `Papers.arxiv_2204_13230.finrank_cyclicSubspace`:
  orthogonal complement $\mathbb{C}_A^n = (\mathbb{ST}_A^n)^\perp$, anchored three-cycle vectors
  $\mathbf{d}^n_{1, j, k}$, explicit basis of $\mathbb{C}_A^n$, and dimension $\binom{n - 1}{2}$.
* `Papers.arxiv_2204_13230.stProj`, `Papers.arxiv_2204_13230.cyclicProj`,
  `Papers.arxiv_2204_13230.existsUnique_stronglyTransitive_add_cyclic`:
  orthogonal projections onto $\mathbb{ST}_A^n$ and $\mathbb{C}_A^n$ and unique orthogonal
  decomposition.
* `Papers.arxiv_2204_13230.asymVertexSum`, `Papers.arxiv_2204_13230.asymEntry_stProj`,
  `Papers.arxiv_2204_13230.norm_sub_stProj_le`:
  vertex sums $\mathcal{S}_A(A_j) = \sum_k d_{j, k}$, closed-form orthogonal projection formula
  $\frac{1}{n}[\mathcal{S}_A(A_i) - \mathcal{S}_A(A_j)]$, vanishing vertex-sum characterization of
  $\mathbb{C}_A^n$, and best Euclidean approximation in $\mathbb{ST}_A^n$.
* `Papers.arxiv_2204_13230.IsTransitivePairVec`,
  `Papers.arxiv_2204_13230.stProj_ne_zero_and_cyclicProj_ne_zero_of_transitive`,
  `Papers.arxiv_2204_13230.IsCondorcetWinner`, `Papers.arxiv_2204_13230.IsCondorcetLoser`,
  `Papers.arxiv_2204_13230.asymEntry_stProj_pos_of_condorcet`,
  `Papers.arxiv_2204_13230.asymEntry_pos_of_stProj_top_bot_fin3`,
  `Papers.arxiv_2204_13230.asymEntry_pos_of_stProj_top_bot_fin4`:
  transitive pairwise vectors, hybrid decomposition of non-strongly-transitive transitive vectors,
  failure of subspace closure, preservation of Condorcet winner over Condorcet loser under
  orthogonal projection, explicit $n = 4$ three-cycle coordinate formula, and top-over-bottom
  preservation from $\mathbf{d}^n_{A, \mathrm{st}}$ to transitive $\mathbf{d}_A^n$ for $n = 3, 4$.

## Source correspondence

* Pairwise skew-symmetric space:
  `OrderedPair`, `AsymPairSpace`, `asymEntry`, `ofSkewFun`, `inner_asymPairSpace_eq_half_sum`,
  `skewMatrixSubspace`, `asymSkewMatrixEquiv`.
* Strong transitivity and $\mathbb{ST}_A^n$: `IsStronglyTransitive`, `stronglyTransitiveSubspace`,
  `stronglyTransitiveFirstRowEquiv`, `finrank_stronglyTransitiveSubspace`.
* Cyclic subspace, three-cycle basis, and orthogonal decomposition: `cyclicSubspace`,
  `CycleTripleIndex`,
  `threeCycleVec`, `threeCycleBasis`, `finrank_cyclicSubspace`, `stProj`, `cyclicProj`,
  `eq_stProj_add_cyclicProj`, `existsUnique_stronglyTransitive_add_cyclic`.
* Vertex sums and orthogonal projection formula: `asymVertexSum`,
  `mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero`, `asymEntry_stProj`,
  `norm_sub_stProj_le`, `norm_sub_stProj_lt_of_ne`.
* Transitive vectors, hybrid corollary, Condorcet winner/loser ranking, and converse proofs:
  `IsTransitivePairVec`,
  `stProj_ne_zero_and_cyclicProj_ne_zero_of_transitive`,
  `existsUnique_nonzero_stronglyTransitive_add_cyclic`,
  `not_isTransitivePairVec_nonSubspaceSum`, `IsCondorcetWinner`, `IsCondorcetLoser`,
  `asymEntry_stProj_pos_of_condorcet`, `asymEntry_eq_stProj_add_threeCycleCoords_fin4`,
  `asymEntry_pos_of_stProj_top_bot_fin3`, `asymEntry_pos_of_stProj_top_bot_fin4`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Finset

namespace Papers.arxiv_2204_13230

/-! ### 1. Asymmetric Pair Space $\mathbb{R}_A^{\binom{n}{2}}$ -/

/-- Strictly ordered index pairs `(i, j)` in `Fin n` with `i < j`. -/
abbrev OrderedPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- There are $\binom{n}{2}$ strictly ordered pairs in `Fin n`. -/
theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  let s : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun x : Fin n × Fin n => x.1 < x.2
  have h : Fintype.card (OrderedPair n) = s.card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext x; simp [s])
  have hs : s.card = (#(Finset.univ : Finset (Fin n))).choose 2 :=
    Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  rw [h, hs, Finset.card_univ, Fintype.card_fin]

/-- The Euclidean space $\mathbb{R}_A^{\binom{n}{2}}$ of asymmetric pairwise comparison vectors. -/
abbrev AsymPairSpace (n : ℕ) : Type := EuclideanSpace ℝ (OrderedPair n)

/-- The dimension of $\mathbb{R}_A^{\binom{n}{2}}$ over $\mathbb{R}$ is $\binom{n}{2}$. -/
theorem finrank_asymPairSpace (n : ℕ) : Module.finrank ℝ (AsymPairSpace n) = n.choose 2 := by
  rw [finrank_euclideanSpace, card_orderedPair]

/-- Skew-symmetric pairwise entry $d_{i, j}$ of $d \in \mathbb{R}_A^{\binom{n}{2}}$. -/
def asymEntry {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) : ℝ :=
  if hij : i < j then d ⟨(i, j), hij⟩ else if hji : j < i then -d ⟨(j, i), hji⟩ else 0

theorem asymEntry_def {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry d i j =
      if hij : i < j then d ⟨(i, j), hij⟩
      else if hji : j < i then -d ⟨(j, i), hji⟩ else 0 := by
  rfl

@[simp, grind =]
theorem asymEntry_self {n : ℕ} (d : AsymPairSpace n) (i : Fin n) : asymEntry d i i = 0 := by
  simp [asymEntry]

@[simp, grind =]
theorem asymEntry_of_lt {n : ℕ} (d : AsymPairSpace n) {i j : Fin n} (hij : i < j) :
    asymEntry d i j = d ⟨(i, j), hij⟩ := by simp [asymEntry, hij]

@[simp, grind =]
theorem asymEntry_of_gt {n : ℕ} (d : AsymPairSpace n) {i j : Fin n} (hji : j < i) :
    asymEntry d i j = -d ⟨(j, i), hji⟩ := by simp [asymEntry, lt_asymm hji, hji]

/-- Skew-symmetry of pairwise entries: $d_{j, i} = -d_{i, j}$. -/
theorem asymEntry_swap {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry d j i = -asymEntry d i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [asymEntry_of_gt d hij, asymEntry_of_lt d hij]
  · simp
  · rw [asymEntry_of_lt d hji, asymEntry_of_gt d hji, neg_neg]

@[simp, grind =]
theorem asymEntry_zero {n : ℕ} (i j : Fin n) : asymEntry (0 : AsymPairSpace n) i j = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

@[simp, grind =]
theorem asymEntry_add {n : ℕ} (d₁ d₂ : AsymPairSpace n) (i j : Fin n) :
    asymEntry (d₁ + d₂) i j = asymEntry d₁ i j + asymEntry d₂ i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]; ring

@[simp, grind =]
theorem asymEntry_neg {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry (-d) i j = -asymEntry d i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

@[simp, grind =]
theorem asymEntry_sub {n : ℕ} (d₁ d₂ : AsymPairSpace n) (i j : Fin n) :
    asymEntry (d₁ - d₂) i j = asymEntry d₁ i j - asymEntry d₂ i j := by
  rw [sub_eq_add_neg, asymEntry_add, asymEntry_neg, sub_eq_add_neg]

@[simp, grind =]
theorem asymEntry_smul {n : ℕ} (c : ℝ) (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry (c • d) i j = c * asymEntry d i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Linear map evaluating the `(i, j)` skew-symmetric entry of a vector in `AsymPairSpace n`. -/
def asymEntryLinearMap (n : ℕ) (i j : Fin n) : AsymPairSpace n →ₗ[ℝ] ℝ where
  toFun d := asymEntry d i j
  map_add' d₁ d₂ := asymEntry_add d₁ d₂ i j
  map_smul' c d := by simp [asymEntry_smul]

@[simp, grind =]
theorem asymEntryLinearMap_apply {n : ℕ} (i j : Fin n) (d : AsymPairSpace n) :
    asymEntryLinearMap n i j d = asymEntry d i j := by rfl

@[simp, grind =]
theorem asymEntry_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → AsymPairSpace n)
    (i j : Fin n) :
    asymEntry (∑ x ∈ s, f x) i j = ∑ x ∈ s, asymEntry (f x) i j :=
  map_sum (asymEntryLinearMap n i j) f s

/-- Two vectors in $\mathbb{R}_A^{\binom{n}{2}}$ are equal iff all pairwise entries agree. -/
theorem ext_asymEntry {n : ℕ} {d₁ d₂ : AsymPairSpace n} :
    d₁ = d₂ ↔ ∀ i j : Fin n, asymEntry d₁ i j = asymEntry d₂ i j :=
  ⟨fun h _ _ => h ▸ rfl, fun h => by
    ext ⟨⟨i, j⟩, hij⟩; simpa [asymEntry_of_lt _ hij] using h i j⟩

/-- Construct $d \in \mathbb{R}_A^{\binom{n}{2}}$ from skew-symmetric `f : Fin n → Fin n → ℝ`. -/
def ofSkewFun {n : ℕ} (f : Fin n → Fin n → ℝ) (_hf : ∀ i j : Fin n, f j i = -f i j) :
    AsymPairSpace n := WithLp.toLp 2 fun p : OrderedPair n => f p.1.1 p.1.2

theorem ofSkewFun_def {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j : Fin n, f j i = -f i j) :
    ofSkewFun f hf = WithLp.toLp 2 fun p : OrderedPair n => f p.1.1 p.1.2 := by rfl

@[grind =]
theorem asymEntry_ofSkewFun {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j : Fin n, f j i = -f i j) (i j : Fin n) :
    asymEntry (ofSkewFun f hf) i j = f i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ofSkewFun, hij]
  · have h0 : f i i = 0 := by linarith [hf i i]
    simp [h0]
  · rw [asymEntry_of_gt _ hji]; simp [ofSkewFun]; linarith [hf i j]

/-- Euclidean inner product on $\mathbb{R}_A^{\binom{n}{2}}$ as half the sum over all pairs. -/
theorem inner_asymPairSpace_eq_half_sum {n : ℕ} (d₁ d₂ : AsymPairSpace n) :
    ⟪d₁, d₂⟫_ℝ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, asymEntry d₁ i j * asymEntry d₂ i j := by
  rw [PiLp.inner_apply, ← Finset.sum_product']
  set S : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  set U : Finset (Fin n × Fin n) := {x ∈ S | x.1 < x.2}
  set L : Finset (Fin n × Fin n) := {x ∈ S | x.2 < x.1}
  set D : Finset (Fin n × Fin n) := {x ∈ S | x.1 = x.2}
  have hdisjUL : Disjoint U L := Finset.disjoint_left.mpr fun x hxU hxL => by
    simp only [U, L, Finset.mem_filter] at hxU hxL; exact lt_asymm hxU.2 hxL.2
  have hdisjULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun x hxUL hxD => by
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter] at hxUL hxD
    exact hxUL.elim (fun h => ne_of_lt h.2 hxD.2) (fun h => ne_of_gt h.2 hxD.2)
  have hS : S = (U ∪ L) ∪ D := by
    ext x; simp only [S, U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt]
    · simp [heq]
    · simp [hgt]
  have hsumD : ∑ x ∈ D, asymEntry d₁ x.1 x.2 * asymEntry d₂ x.1 x.2 = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp only [D, Finset.mem_filter] at hx; rw [hx.2, asymEntry_self, zero_mul]
  have hsumL : ∑ x ∈ L, asymEntry d₁ x.1 x.2 * asymEntry d₂ x.1 x.2 =
      ∑ x ∈ U, asymEntry d₁ x.1 x.2 * asymEntry d₂ x.1 x.2 :=
    Finset.sum_bij (fun x _ => (x.2, x.1))
      (fun x hx => by simp only [L, U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hx ⊢; exact hx)
      (fun x₁ _ x₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun y hy => ⟨(y.2, y.1), by simp only [L, U, S, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at hy ⊢; exact hy, rfl⟩)
      (fun x _ => by rw [asymEntry_swap d₁ x.1 x.2, asymEntry_swap d₂ x.1 x.2, neg_mul_neg])
  have hsumU : ∑ p : OrderedPair n, ⟪d₁ p, d₂ p⟫_ℝ =
      ∑ x ∈ U, asymEntry d₁ x.1 x.2 * asymEntry d₂ x.1 x.2 :=
    Finset.sum_bij (fun p _ => p.1)
      (fun p _ => by simp [U, S, p.2])
      (fun p₁ _ p₂ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ => by
        rcases p with ⟨⟨a, b⟩, hab⟩
        simp [asymEntry_of_lt _ hab, mul_comm])
  rw [hS, Finset.sum_union hdisjULD, Finset.sum_union hdisjUL, hsumD, add_zero, hsumL, hsumU]; ring

/-- Submodule of $n \times n$ real skew-symmetric matrices $\{M \mid M^{\mathsf{T}} = -M\}$. -/
def skewMatrixSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {M | Mᵀ = -M}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add_rev, add_comm]
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

@[simp, grind =]
theorem mem_skewMatrixSubspace_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ skewMatrixSubspace n ↔ Mᵀ = -M := Iff.rfl

private theorem skewMatrixSubspace_entry_swap {n : ℕ} (M : skewMatrixSubspace n) (i j : Fin n) :
    M.1 j i = -M.1 i j := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun M.2 i) j

/-- Linear equivalence between $\mathbb{R}_A^{\binom{n}{2}}$ and $n \times n$ skew-symmetric
matrices $\{M \in \mathrm{Mat}_{n \times n}(\mathbb{R}) \mid M^{\mathsf{T}} = -M\}$. -/
def asymSkewMatrixEquiv (n : ℕ) : AsymPairSpace n ≃ₗ[ℝ] skewMatrixSubspace n where
  toFun d := ⟨Matrix.of (asymEntry d), by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    exact asymEntry_swap d i j⟩
  map_add' d₁ d₂ := by ext i j; simp
  map_smul' c d := by ext i j; simp
  invFun M := ofSkewFun (fun i j => M.1 i j) (skewMatrixSubspace_entry_swap M)
  left_inv d := ext_asymEntry.mpr fun i j => asymEntry_ofSkewFun _ _ i j
  right_inv M := by
    ext i j
    exact asymEntry_ofSkewFun (fun a b => M.1 a b) (skewMatrixSubspace_entry_swap M) i j

@[simp, grind =]
theorem asymSkewMatrixEquiv_apply_entry {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) :
    (asymSkewMatrixEquiv n d).1 i j = asymEntry d i j := by rfl

@[simp, grind =]
theorem asymEntry_asymSkewMatrixEquiv_symm {n : ℕ} (M : skewMatrixSubspace n) (i j : Fin n) :
    asymEntry ((asymSkewMatrixEquiv n).symm M) i j = M.1 i j :=
  asymEntry_ofSkewFun (fun a b => M.1 a b) (skewMatrixSubspace_entry_swap M) i j

/-! ### 2. Strongly Transitive Subspace $\mathbb{ST}_A^n$ -/

/-- Strong transitivity: $d_{i, j} + d_{j, k} = d_{i, k}$ for every triple `(i, j, k)`. -/
def IsStronglyTransitive {n : ℕ} (d : AsymPairSpace n) : Prop :=
  ∀ i j k : Fin n, asymEntry d i j + asymEntry d j k = asymEntry d i k

theorem isStronglyTransitive_def {n : ℕ} (d : AsymPairSpace n) :
    IsStronglyTransitive d ↔
      ∀ i j k : Fin n, asymEntry d i j + asymEntry d j k = asymEntry d i k := Iff.rfl

/-- Strong transitivity holds iff entries arise as potential differences $p_i - p_j$. -/
theorem isStronglyTransitive_iff_exists_potential {n : ℕ} (d : AsymPairSpace n) :
    IsStronglyTransitive d ↔ ∃ p : Fin n → ℝ, ∀ i j : Fin n, asymEntry d i j = p i - p j := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => asymEntry d i ⟨0, hn⟩, fun i j => ?_⟩
      linarith [h i ⟨0, hn⟩ j, asymEntry_swap d j ⟨0, hn⟩]
  · rintro ⟨p, hp⟩ i j k; rw [hp i j, hp j k, hp i k]; ring

/-- Linear subspace $\mathbb{ST}_A^n \le \mathbb{R}_A^{\binom{n}{2}}$ of strongly transitive
vectors. -/
def stronglyTransitiveSubspace (n : ℕ) : Submodule ℝ (AsymPairSpace n) where
  carrier := {d | IsStronglyTransitive d}
  zero_mem' i j k := by simp
  add_mem' {d₁ d₂} hd₁ hd₂ i j k := by simp only [asymEntry_add]; linarith [hd₁ i j k, hd₂ i j k]
  smul_mem' c {d} hd i j k := by simp only [asymEntry_smul]; linarith [congrArg (c * ·) (hd i j k)]

@[simp, grind =]
theorem mem_stronglyTransitiveSubspace_iff {n : ℕ} (d : AsymPairSpace n) :
    d ∈ stronglyTransitiveSubspace n ↔ IsStronglyTransitive d := Iff.rfl

private def firstRowPotential {n : ℕ} (v : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 = 0 then 0 else -v ⟨i.1 - 1, by omega⟩

/-- Explicit linear equivalence identifying $\mathbb{ST}_A^n$ ($n \ge 1$) with its $(n - 1)$
first-row entries $\{d_{0, s + 1}\}_{0 \le s < n - 1}$. -/
def stronglyTransitiveFirstRowEquiv {n : ℕ} (hn : 1 ≤ n) :
    stronglyTransitiveSubspace n ≃ₗ[ℝ] (Fin (n - 1) → ℝ) where
  toFun d s := asymEntry d.1 ⟨0, hn⟩ ⟨s.1 + 1, by omega⟩
  map_add' d₁ d₂ := by ext s; simp
  map_smul' c d := by ext s; simp
  invFun v := ⟨ofSkewFun (fun i j => firstRowPotential v i - firstRowPotential v j)
    (fun i j => by ring), fun i j k => by simp only [asymEntry_ofSkewFun]; ring⟩
  left_inv d := by
    ext1; rw [ext_asymEntry]; intro i j; simp only [asymEntry_ofSkewFun]
    have hpot : ∀ u : Fin n,
        firstRowPotential (fun s : Fin (n - 1) => asymEntry d.1 ⟨0, hn⟩ ⟨s.1 + 1, by omega⟩) u =
          -asymEntry d.1 ⟨0, hn⟩ u := fun u => by
      by_cases hu : u.1 = 0
      · have hu0 : u = ⟨0, hn⟩ := Fin.ext hu
        subst hu0; simp [firstRowPotential]
      · simp only [firstRowPotential, hu, dite_false, neg_inj]
        congr 1; ext; dsimp; omega
    rw [hpot i, hpot j]; linarith [d.2 i ⟨0, hn⟩ j, asymEntry_swap d.1 ⟨0, hn⟩ i]
  right_inv v := by
    ext s; dsimp only
    rw [asymEntry_ofSkewFun]
    simp [firstRowPotential]

@[simp, grind =]
theorem stronglyTransitiveFirstRowEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (d : stronglyTransitiveSubspace n) (s : Fin (n - 1)) :
    stronglyTransitiveFirstRowEquiv hn d s = asymEntry d.1 ⟨0, hn⟩ ⟨s.1 + 1, by omega⟩ := by rfl

/-- The strongly transitive subspace $\mathbb{ST}_A^n$ has dimension $n - 1$ for $n \ge 1$. -/
theorem finrank_stronglyTransitiveSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (stronglyTransitiveSubspace n) = n - 1 := by
  rw [(stronglyTransitiveFirstRowEquiv hn).finrank_eq, Module.finrank_fin_fun]

@[simp]
theorem stronglyTransitiveSubspace_zero : stronglyTransitiveSubspace 0 = ⊥ := Subsingleton.elim _ _

/-! ### 3. Cyclic Orthogonal Complement $\mathbb{C}_A^n$ and Three-Cycle Basis -/

/-- The cyclic subspace $\mathbb{C}_A^n := (\mathbb{ST}_A^n)^\perp$. -/
noncomputable def cyclicSubspace (n : ℕ) : Submodule ℝ (AsymPairSpace n) :=
  (stronglyTransitiveSubspace n)ᗮ

theorem cyclicSubspace_def (n : ℕ) : cyclicSubspace n = (stronglyTransitiveSubspace n)ᗮ := by rfl

@[simp, grind =]
theorem mem_cyclicSubspace_iff {n : ℕ} (c : AsymPairSpace n) :
    c ∈ cyclicSubspace n ↔ ∀ d ∈ stronglyTransitiveSubspace n, ⟪d, c⟫_ℝ = 0 :=
  Submodule.mem_orthogonal (stronglyTransitiveSubspace n) c

/-- Index type for anchored three-cycles $(0, j, k)$ in `Fin n` with $0 < j < k < n$. -/
abbrev CycleTripleIndex (n : ℕ) : Type :=
  {jk : Fin n × Fin n // (0 : ℕ) < (jk.1 : ℕ) ∧ jk.1 < jk.2}

/-- Equivalence between `CycleTripleIndex n` and `OrderedPair (n - 1)` by shifting down by $1$. -/
def cycleTripleIndexEquivOrderedPair (n : ℕ) :
    CycleTripleIndex n ≃ OrderedPair (n - 1) where
  toFun idx :=
    ⟨(⟨idx.1.1.1 - 1, by have := idx.2.1; have := idx.1.1.2; omega⟩,
      ⟨idx.1.2.1 - 1, by have := lt_trans idx.2.1 idx.2.2; have := idx.1.2.2; omega⟩), by
      have := idx.2.1; have : idx.1.1.1 < idx.1.2.1 := idx.2.2
      change idx.1.1.1 - 1 < idx.1.2.1 - 1; omega⟩
  invFun p :=
    ⟨(⟨p.1.1.1 + 1, by
        have hlt : p.1.1.1 < p.1.2.1 := p.2
        have hk : p.1.2.1 < n - 1 := p.1.2.2
        omega⟩,
      ⟨p.1.2.1 + 1, by have hk : p.1.2.1 < n - 1 := p.1.2.2; omega⟩), by
      have hlt : p.1.1.1 < p.1.2.1 := p.2
      refine ⟨Nat.succ_pos _, ?_⟩
      change p.1.1.1 + 1 < p.1.2.1 + 1; omega⟩
  left_inv idx := by
    rcases idx with ⟨⟨⟨j, hj_lt⟩, ⟨k, hk_lt⟩⟩, hj, hjk⟩
    have hj_pos : 0 < j := hj
    have hjk_lt : j < k := hjk
    ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨⟨⟨j, hj_lt⟩, ⟨k, hk_lt⟩⟩, hjk⟩
    ext <;> dsimp

theorem card_cycleTripleIndex (n : ℕ) :
    Fintype.card (CycleTripleIndex n) = (n - 1).choose 2 := by
  rw [Fintype.card_congr (cycleTripleIndexEquivOrderedPair n), card_orderedPair]

private def threeCycleFun {n : ℕ} (idx : CycleTripleIndex n) (a b : Fin n) : ℝ :=
  let i0 : Fin n := ⟨0, lt_trans idx.2.1 idx.1.1.2⟩
  if (a = i0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨ (a = idx.1.2 ∧ b = i0) then 1
  else if (a = idx.1.1 ∧ b = i0) ∨ (a = idx.1.2 ∧ b = idx.1.1) ∨ (a = i0 ∧ b = idx.1.2) then -1
  else 0

private theorem threeCycleFun_swap {n : ℕ} (idx : CycleTripleIndex n) (a b : Fin n) :
    threeCycleFun idx b a = -threeCycleFun idx a b := by
  dsimp only [threeCycleFun]
  let i0 : Fin n := ⟨0, lt_trans idx.2.1 idx.1.1.2⟩
  have hj0 : idx.1.1 ≠ i0 := fun h => Nat.ne_of_gt idx.2.1 (congrArg Fin.val h)
  have hjk : idx.1.1 ≠ idx.1.2 := ne_of_lt idx.2.2
  have hk0 : idx.1.2 ≠ i0 := fun h => Nat.ne_of_gt (lt_trans idx.2.1 idx.2.2) (congrArg Fin.val h)
  by_cases hp_ba : (b = i0 ∧ a = idx.1.1) ∨ (b = idx.1.1 ∧ a = idx.1.2) ∨ (b = idx.1.2 ∧ a = i0)
  · have hn_ab : (a = idx.1.1 ∧ b = i0) ∨ (a = idx.1.2 ∧ b = idx.1.1) ∨ (a = i0 ∧ b = idx.1.2) := by
      tauto
    have hnp_ab : ¬ ((a = i0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨
        (a = idx.1.2 ∧ b = i0)) := by
      rcases hp_ba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    change (if _ then (1 : ℝ) else _) = -(if _ then (1 : ℝ) else _)
    rw [ite_eq_left hp_ba, ite_eq_right hnp_ab, ite_eq_left hn_ab]; ring
  · by_cases hn_ba : (b = idx.1.1 ∧ a = i0) ∨ (b = idx.1.2 ∧ a = idx.1.1) ∨ (b = i0 ∧ a = idx.1.2)
    · have hp_ab : (a = i0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨
          (a = idx.1.2 ∧ b = i0) := by tauto
      change (if _ then (1 : ℝ) else _) = -(if _ then (1 : ℝ) else _)
      rw [ite_eq_right hp_ba, ite_eq_left hn_ba, ite_eq_left hp_ab]
    · have hnp_ab : ¬ ((a = i0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨
          (a = idx.1.2 ∧ b = i0)) := by tauto
      have hnn_ab : ¬ ((a = idx.1.1 ∧ b = i0) ∨ (a = idx.1.2 ∧ b = idx.1.1) ∨
          (a = i0 ∧ b = idx.1.2)) := by tauto
      change (if _ then (1 : ℝ) else _) = -(if _ then (1 : ℝ) else _)
      rw [ite_eq_right hp_ba, ite_eq_right hn_ba, ite_eq_right hnp_ab, ite_eq_right hnn_ab,
        neg_zero]

/-- Anchored three-cycle vector $\mathbf{d}^n_{1, j, k} \in \mathbb{R}_A^{\binom{n}{2}}$ with
non-zero entries $d_{0, j} = d_{j, k} = d_{k, 0} = 1$ and skew-symmetric negatives $-1$. -/
def threeCycleVec {n : ℕ} (idx : CycleTripleIndex n) : AsymPairSpace n :=
  ofSkewFun (threeCycleFun idx) (threeCycleFun_swap idx)

theorem asymEntry_threeCycleVec {n : ℕ} (idx : CycleTripleIndex n) (a b : Fin n) :
    asymEntry (threeCycleVec idx) a b =
      let i0 : Fin n := ⟨0, lt_trans idx.2.1 idx.1.1.2⟩
      if (a = i0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨ (a = idx.1.2 ∧ b = i0) then 1
      else if (a = idx.1.1 ∧ b = i0) ∨ (a = idx.1.2 ∧ b = idx.1.1) ∨ (a = i0 ∧ b = idx.1.2)
      then -1 else 0 := by rw [threeCycleVec, asymEntry_ofSkewFun]; rfl

@[simp, grind =]
theorem asymEntry_threeCycleVec_zero_first {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ idx.1.1 = 1 := by
  rw [asymEntry_threeCycleVec]; simp

@[simp, grind =]
theorem asymEntry_threeCycleVec_first_second {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) idx.1.1 idx.1.2 = 1 := by rw [asymEntry_threeCycleVec]; simp

@[simp, grind =]
theorem asymEntry_threeCycleVec_second_zero {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) idx.1.2 ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ = 1 := by
  rw [asymEntry_threeCycleVec]; simp

@[simp, grind =]
theorem asymEntry_threeCycleVec_zero_second {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ idx.1.2 = -1 := by
  rw [asymEntry_swap, asymEntry_threeCycleVec_second_zero]

@[simp, grind =]
theorem asymEntry_threeCycleVec_first_zero {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) idx.1.1 ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ = -1 := by
  rw [asymEntry_swap, asymEntry_threeCycleVec_zero_first]

@[simp, grind =]
theorem asymEntry_threeCycleVec_second_first {n : ℕ} (idx : CycleTripleIndex n) :
    asymEntry (threeCycleVec idx) idx.1.2 idx.1.1 = -1 := by
  rw [asymEntry_swap, asymEntry_threeCycleVec_first_second]

/-- On non-zero pairs $0 < j' < k'$, `asymEntry (threeCycleVec idx) j' k'` equals $1$ at
`idx.1 = (j', k')` and $0$ otherwise. -/
@[grind =]
theorem asymEntry_threeCycleVec_of_pos_lt {n : ℕ} (idx : CycleTripleIndex n) {j' k' : Fin n}
    (hj' : (0 : ℕ) < (j' : ℕ)) (hjk' : j' < k') :
    asymEntry (threeCycleVec idx) j' k' = if idx.1 = (j', k') then 1 else 0 := by
  rw [asymEntry_threeCycleVec]; dsimp only
  have hj'0 : j' ≠ ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ :=
    fun h => Nat.ne_of_gt hj' (congrArg Fin.val h)
  have hk'0 : k' ≠ ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ :=
    fun h => Nat.ne_of_gt (lt_trans hj' hjk') (congrArg Fin.val h)
  by_cases hidx : idx.1 = (j', k')
  · have hj_eq : j' = idx.1.1 := (congrArg Prod.fst hidx).symm
    have hk_eq : k' = idx.1.2 := (congrArg Prod.snd hidx).symm
    rw [ite_eq_left hidx, ite_eq_left (Or.inr (Or.inl ⟨hj_eq, hk_eq⟩))]
  · have hnot1 : ¬ ((j' = ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ ∧ k' = idx.1.1) ∨
        (j' = idx.1.1 ∧ k' = idx.1.2) ∨
        (j' = idx.1.2 ∧ k' = ⟨0, lt_trans idx.2.1 idx.1.1.2⟩)) := by
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact hj'0 h1
      · exact hidx (Prod.ext h1.symm h2.symm)
      · exact hk'0 h2
    have hnot2 : ¬ ((j' = idx.1.1 ∧ k' = ⟨0, lt_trans idx.2.1 idx.1.1.2⟩) ∨
        (j' = idx.1.2 ∧ k' = idx.1.1) ∨
        (j' = ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ ∧ k' = idx.1.2)) := by
      rintro (⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact hk'0 h2
      · subst h1 h2; exact lt_asymm idx.2.2 hjk'
      · exact hj'0 h1
    rw [ite_eq_right hidx, ite_eq_right hnot1, ite_eq_right hnot2]

/-- Inner product $\langle d, \mathbf{d}^n_{1, j, k}\rangle = d_{0, j} + d_{j, k} - d_{0, k}$. -/
theorem inner_threeCycleVec {n : ℕ} (d : AsymPairSpace n) (idx : CycleTripleIndex n) :
    ⟪d, threeCycleVec idx⟫_ℝ =
      asymEntry d ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ idx.1.1 +
        asymEntry d idx.1.1 idx.1.2 -
        asymEntry d ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ idx.1.2 := by
  let i0 : Fin n := ⟨0, lt_trans idx.2.1 idx.1.1.2⟩
  let j : Fin n := idx.1.1; let k : Fin n := idx.1.2
  have hi0j : i0 < j := idx.2.1; have hjk : j < k := idx.2.2
  have hi0k : i0 < k := lt_trans hi0j hjk
  let p1 : OrderedPair n := ⟨(i0, j), hi0j⟩
  let p2 : OrderedPair n := ⟨(j, k), hjk⟩
  let p3 : OrderedPair n := ⟨(i0, k), hi0k⟩
  have hp12 : p1 ≠ p2 := fun h => ne_of_lt hi0j (congrArg (fun p : OrderedPair n => p.1.1) h)
  have hp13 : p1 ≠ p3 := fun h => ne_of_lt hjk (congrArg (fun p : OrderedPair n => p.1.2) h)
  have hp23 : p2 ≠ p3 := fun h => ne_of_gt hi0j (congrArg (fun p : OrderedPair n => p.1.1) h)
  rw [PiLp.inner_apply]
  have hsupp : ∀ p : OrderedPair n, p ∉ ({p1, p2, p3} : Finset (OrderedPair n)) →
      ⟪d p, threeCycleVec idx p⟫_ℝ = 0 := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rcases hp with ⟨hne1, hne2, hne3⟩
    have hval : threeCycleVec idx p = 0 := by
      rw [← asymEntry_of_lt (threeCycleVec idx) p.2, asymEntry_threeCycleVec]; dsimp only
      rcases p with ⟨⟨a, b⟩, hab⟩
      have hnot1 : ¬ ((a = i0 ∧ b = j) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = i0)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne1 rfl
        · exact hne2 rfl
        · exact not_lt_of_gt hi0k hab
      have hnot2 : ¬ ((a = j ∧ b = i0) ∨ (a = k ∧ b = j) ∨ (a = i0 ∧ b = k)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact not_lt_of_gt hi0j hab
        · exact not_lt_of_gt hjk hab
        · exact hne3 rfl
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
    simp [hval]
  rw [← Finset.sum_subset (Finset.subset_univ ({p1, p2, p3} : Finset (OrderedPair n)))
    (fun p _ hp => hsupp p hp), Finset.sum_insert (by simp [hp12, hp13]),
    Finset.sum_insert (by simp [hp23]), Finset.sum_singleton]
  have hv1 : threeCycleVec idx p1 = 1 := by
    rw [← asymEntry_of_lt (threeCycleVec idx) p1.2]; exact asymEntry_threeCycleVec_zero_first idx
  have hv2 : threeCycleVec idx p2 = 1 := by
    rw [← asymEntry_of_lt (threeCycleVec idx) p2.2]; exact asymEntry_threeCycleVec_first_second idx
  have hv3 : threeCycleVec idx p3 = -1 := by
    rw [← asymEntry_of_lt (threeCycleVec idx) p3.2]; exact asymEntry_threeCycleVec_zero_second idx
  rw [hv1, hv2, hv3, ← asymEntry_of_lt d hi0j, ← asymEntry_of_lt d hjk, ← asymEntry_of_lt d hi0k]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Every anchored three-cycle vector $\mathbf{d}^n_{1, j, k}$ belongs to $\mathbb{C}_A^n$. -/
theorem threeCycleVec_mem_cyclicSubspace {n : ℕ} (idx : CycleTripleIndex n) :
    threeCycleVec idx ∈ cyclicSubspace n := by
  rw [mem_cyclicSubspace_iff]; intro d hd; rw [inner_threeCycleVec]
  linarith [hd ⟨0, lt_trans idx.2.1 idx.1.1.2⟩ idx.1.1 idx.1.2]

/-- Strong transitivity holds iff $d$ is orthogonal to every $\mathbf{d}^n_{1, j, k}$. -/
theorem isStronglyTransitive_iff_forall_inner_threeCycleVec_eq_zero {n : ℕ}
    (d : AsymPairSpace n) :
    IsStronglyTransitive d ↔ ∀ idx : CycleTripleIndex n, ⟪d, threeCycleVec idx⟫_ℝ = 0 := by
  refine ⟨fun hd idx => threeCycleVec_mem_cyclicSubspace idx d hd, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun i => Fin.elim0 i
  · let i0 : Fin n := ⟨0, hn⟩
    have hbase : ∀ a b : Fin n, asymEntry d i0 a + asymEntry d a b = asymEntry d i0 b := by
      intro a b
      by_cases ha0 : a = i0
      · subst ha0; simp
      · by_cases hb0 : b = i0
        · subst hb0; rw [asymEntry_self, asymEntry_swap d a i0]; ring
        · have ha_pos : (0 : ℕ) < (a : ℕ) := Nat.pos_of_ne_zero fun hz => ha0 (Fin.ext hz)
          have hb_pos : (0 : ℕ) < (b : ℕ) := Nat.pos_of_ne_zero fun hz => hb0 (Fin.ext hz)
          rcases lt_trichotomy a b with hab | rfl | hba
          · have hidx := h ⟨(a, b), ha_pos, hab⟩; rw [inner_threeCycleVec] at hidx
            change asymEntry d i0 a + asymEntry d a b - asymEntry d i0 b = 0 at hidx; linarith
          · simp
          · have hidx := h ⟨(b, a), hb_pos, hba⟩; rw [inner_threeCycleVec] at hidx
            change asymEntry d i0 b + asymEntry d b a - asymEntry d i0 a = 0 at hidx
            linarith [asymEntry_swap d a b]
    rw [isStronglyTransitive_iff_exists_potential]
    exact ⟨fun u => -asymEntry d i0 u, fun i j => by linarith [hbase i j]⟩

/-- The cyclic subspace $\mathbb{C}_A^n$ has dimension $\binom{n - 1}{2}$ for $n \ge 1$. -/
theorem finrank_cyclicSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (cyclicSubspace n) = (n - 1).choose 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (stronglyTransitiveSubspace n)
  rw [finrank_stronglyTransitiveSubspace hn, finrank_asymPairSpace] at hsum
  change (n - 1) + Module.finrank ℝ (cyclicSubspace n) = n.choose 2 at hsum
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel] at hsum ⊢
    have hpascal : (m + 1).choose 2 = m + m.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    omega

@[simp]
theorem cyclicSubspace_zero : cyclicSubspace 0 = ⊥ := Subsingleton.elim _ _

private theorem sum_mul_threeCycleVec_entry {n : ℕ} (g : CycleTripleIndex n → ℝ)
    (idx : CycleTripleIndex n) :
    (∑ i : CycleTripleIndex n, g i * asymEntry (threeCycleVec i) idx.1.1 idx.1.2) = g idx := by
  have hcongr :
      (∑ i : CycleTripleIndex n, g i * asymEntry (threeCycleVec i) idx.1.1 idx.1.2) =
        ∑ i : CycleTripleIndex n, if i = idx then g i else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [asymEntry_threeCycleVec_of_pos_lt i idx.2.1 idx.2.2]
      by_cases h : i = idx
      · subst h; simp
      · have h1 : i.1 ≠ idx.1 := fun hp => h (Subtype.ext hp)
        rw [ite_eq_right h1, ite_eq_right h, mul_zero]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ idx]; simp

/-- Linear independence of the anchored three-cycle vectors $\{\mathbf{d}^n_{1, j, k}\}$. -/
theorem linearIndependent_threeCycleVec (n : ℕ) :
    LinearIndependent ℝ (threeCycleVec (n := n)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg idx
  have heval := congrArg (fun v => asymEntry v idx.1.1 idx.1.2) hg
  simp only [asymEntry_sum, asymEntry_smul, asymEntry_zero,
    sum_mul_threeCycleVec_entry] at heval
  exact heval

/-- Explicit basis of $\mathbb{C}_A^n$ consisting of the $\binom{n - 1}{2}$ anchored three-cycle
vectors $\mathbf{d}^n_{1, j, k}$ ($0 < j < k < n$). -/
noncomputable def threeCycleBasis (n : ℕ) :
    Module.Basis (CycleTripleIndex n) ℝ (cyclicSubspace n) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun idx => ⟨threeCycleVec idx, threeCycleVec_mem_cyclicSubspace idx⟩)
    (LinearIndependent.of_comp (cyclicSubspace n).subtype (linearIndependent_threeCycleVec n))
    (by rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [card_cycleTripleIndex, Module.finrank_zero_of_subsingleton]; rfl
        · rw [card_cycleTripleIndex, finrank_cyclicSubspace hn])

@[simp, grind =]
theorem coe_threeCycleBasis_apply {n : ℕ} (idx : CycleTripleIndex n) :
    ((threeCycleBasis n idx : cyclicSubspace n) : AsymPairSpace n) = threeCycleVec idx := by
  simp [threeCycleBasis]

/-- Coordinates of $c \in \mathbb{C}_A^n$ in `threeCycleBasis n` equal $c_{j, k}$ ($0 < j < k$). -/
@[simp, grind =]
theorem threeCycleBasis_repr_apply {n : ℕ} (c : cyclicSubspace n) (idx : CycleTripleIndex n) :
    (threeCycleBasis n).repr c idx = asymEntry c.1 idx.1.1 idx.1.2 := by
  have heval := congrArg (fun x : cyclicSubspace n => asymEntry x.1 idx.1.1 idx.1.2)
    ((threeCycleBasis n).sum_repr c)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, asymEntry_sum, asymEntry_smul,
    coe_threeCycleBasis_apply, sum_mul_threeCycleVec_entry] using heval

/-! ### Orthogonal Projections and Unique Decomposition -/

/-- Orthogonal projection onto the strongly transitive subspace $\mathbb{ST}_A^n$. -/
noncomputable def stProj (n : ℕ) : AsymPairSpace n →L[ℝ] AsymPairSpace n :=
  (stronglyTransitiveSubspace n).starProjection

/-- Orthogonal projection onto the cyclic subspace $\mathbb{C}_A^n = (\mathbb{ST}_A^n)^\perp$. -/
noncomputable def cyclicProj (n : ℕ) : AsymPairSpace n →L[ℝ] AsymPairSpace n :=
  (cyclicSubspace n).starProjection

theorem stProj_def (n : ℕ) : stProj n = (stronglyTransitiveSubspace n).starProjection := by rfl

theorem cyclicProj_def (n : ℕ) : cyclicProj n = (cyclicSubspace n).starProjection := by rfl

@[grind =]
theorem stProj_mem_stronglyTransitiveSubspace {n : ℕ} (d : AsymPairSpace n) :
    stProj n d ∈ stronglyTransitiveSubspace n :=
  Submodule.starProjection_apply_mem (stronglyTransitiveSubspace n) d

@[grind =]
theorem cyclicProj_mem_cyclicSubspace {n : ℕ} (d : AsymPairSpace n) :
    cyclicProj n d ∈ cyclicSubspace n := Submodule.starProjection_apply_mem (cyclicSubspace n) d

theorem isStronglyTransitive_stProj {n : ℕ} (d : AsymPairSpace n) :
    IsStronglyTransitive (stProj n d) := stProj_mem_stronglyTransitiveSubspace d

theorem cyclicProj_eq_sub_stProj {n : ℕ} (d : AsymPairSpace n) :
    cyclicProj n d = d - stProj n d :=
  Submodule.starProjection_orthogonal_val (K := stronglyTransitiveSubspace n) d

/-- Orthogonal decomposition $\mathbf{d}_A^n = \mathbf{d}^n_{A, \mathrm{st}} +
\mathbf{d}^n_{A, \mathrm{cyclic}}$. -/
theorem eq_stProj_add_cyclicProj {n : ℕ} (d : AsymPairSpace n) :
    d = stProj n d + cyclicProj n d := by rw [cyclicProj_eq_sub_stProj]; abel

@[simp]
theorem stProj_eq_self_iff {n : ℕ} {d : AsymPairSpace n} :
    stProj n d = d ↔ d ∈ stronglyTransitiveSubspace n := Submodule.starProjection_eq_self_iff

@[simp]
theorem cyclicProj_eq_self_iff {n : ℕ} {d : AsymPairSpace n} :
    cyclicProj n d = d ↔ d ∈ cyclicSubspace n := Submodule.starProjection_eq_self_iff

@[simp, grind =]
theorem stProj_eq_zero_iff {n : ℕ} {d : AsymPairSpace n} :
    stProj n d = 0 ↔ d ∈ cyclicSubspace n :=
  Submodule.starProjection_apply_eq_zero_iff (K := stronglyTransitiveSubspace n)

@[simp, grind =]
theorem cyclicProj_eq_zero_iff {n : ℕ} {d : AsymPairSpace n} :
    cyclicProj n d = 0 ↔ d ∈ stronglyTransitiveSubspace n := by
  rw [cyclicProj_eq_sub_stProj, sub_eq_zero, eq_comm, stProj_eq_self_iff]

@[simp, grind =]
theorem inner_stProj_cyclicProj_eq_zero {n : ℕ} (d : AsymPairSpace n) :
    ⟪stProj n d, cyclicProj n d⟫_ℝ = 0 :=
  (cyclicProj_mem_cyclicSubspace d) (stProj n d) (stProj_mem_stronglyTransitiveSubspace d)

theorem norm_sq_eq_stProj_add_cyclicProj {n : ℕ} (d : AsymPairSpace n) :
    ‖d‖ ^ 2 = ‖stProj n d‖ ^ 2 + ‖cyclicProj n d‖ ^ 2 := by
  conv_lhs => rw [eq_stProj_add_cyclicProj d]
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_stProj_cyclicProj_eq_zero d)

/-- Unique orthogonal decomposition into strongly transitive and cyclic components. -/
theorem existsUnique_stronglyTransitive_add_cyclic {n : ℕ} (d : AsymPairSpace n) :
    ∃! p : AsymPairSpace n × AsymPairSpace n,
      p.1 ∈ stronglyTransitiveSubspace n ∧ p.2 ∈ cyclicSubspace n ∧ d = p.1 + p.2 := by
  refine ⟨(stProj n d, cyclicProj n d), ⟨stProj_mem_stronglyTransitiveSubspace d,
    cyclicProj_mem_cyclicSubspace d, eq_stProj_add_cyclicProj d⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, hsum⟩
  have hst : stProj n d = u := Submodule.eq_starProjection_of_mem_orthogonal' hu hv hsum
  have hcyc : cyclicProj n d = v := by rw [cyclicProj_eq_sub_stProj, hst, hsum, add_sub_cancel_left]
  exact Prod.ext hst.symm hcyc.symm

/-! ### 4. Vertex Sums $\mathcal{S}_A(A_j)$ and Orthogonal Projection Formula -/

/-- Weighted vertex sum $\mathcal{S}_A(A_j) = \sum_{k=1}^n d_{j, k}$ of alternative $j$. -/
def asymVertexSum {n : ℕ} (d : AsymPairSpace n) (j : Fin n) : ℝ := ∑ k : Fin n, asymEntry d j k

theorem asymVertexSum_def {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    asymVertexSum d j = ∑ k : Fin n, asymEntry d j k := by rfl

@[simp, grind =]
theorem asymVertexSum_zero {n : ℕ} (j : Fin n) : asymVertexSum (0 : AsymPairSpace n) j = 0 := by
  simp [asymVertexSum]

@[simp, grind =]
theorem asymVertexSum_add {n : ℕ} (d₁ d₂ : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (d₁ + d₂) j = asymVertexSum d₁ j + asymVertexSum d₂ j := by
  simp [asymVertexSum, Finset.sum_add_distrib]

@[simp, grind =]
theorem asymVertexSum_neg {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (-d) j = -asymVertexSum d j := by simp [asymVertexSum]

@[simp, grind =]
theorem asymVertexSum_sub {n : ℕ} (d₁ d₂ : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (d₁ - d₂) j = asymVertexSum d₁ j - asymVertexSum d₂ j := by
  simp [asymVertexSum, Finset.sum_sub_distrib]

@[simp, grind =]
theorem asymVertexSum_smul {n : ℕ} (c : ℝ) (d : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (c • d) j = c * asymVertexSum d j := by simp [asymVertexSum, Finset.mul_sum]

/-- Linear map evaluating the vertex sum $\mathcal{S}_A(A_j)$. -/
def asymVertexSumLinearMap (n : ℕ) (j : Fin n) : AsymPairSpace n →ₗ[ℝ] ℝ where
  toFun d := asymVertexSum d j
  map_add' d₁ d₂ := asymVertexSum_add d₁ d₂ j
  map_smul' c d := by simp [asymVertexSum_smul]

@[simp, grind =]
theorem asymVertexSum_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → AsymPairSpace n)
    (j : Fin n) :
    asymVertexSum (∑ x ∈ s, f x) j = ∑ x ∈ s, asymVertexSum (f x) j :=
  map_sum (asymVertexSumLinearMap n j) f s

/-- The sum of $\mathcal{S}_A(A_j)$ over all alternatives $j$ vanishes by skew-symmetry. -/
@[simp, grind =]
theorem sum_asymVertexSum_eq_zero {n : ℕ} (d : AsymPairSpace n) :
    ∑ j : Fin n, asymVertexSum d j = 0 := by
  simp only [asymVertexSum]
  have hswap : (∑ j : Fin n, ∑ k : Fin n, asymEntry d j k) =
      -(∑ j : Fin n, ∑ k : Fin n, asymEntry d j k) := by
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext k; arg 2; ext j; rw [asymEntry_swap d k j]
    simp [Finset.sum_neg_distrib]
  linarith

/-- Inner product of $d$ with a potential-difference vector $w_{i, j} = p_i - p_j$. -/
theorem inner_potential_eq_sum_mul_asymVertexSum {n : ℕ} (d : AsymPairSpace n)
    (p : Fin n → ℝ) :
    ⟪ofSkewFun (fun i j => p i - p j) (fun i j => by ring), d⟫_ℝ =
      ∑ i : Fin n, p i * asymVertexSum d i := by
  rw [inner_asymPairSpace_eq_half_sum]
  simp only [asymEntry_ofSkewFun, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsecond : (∑ i : Fin n, ∑ x : Fin n, p x * asymEntry d i x) =
      -(∑ i : Fin n, p i * asymVertexSum d i) := by
    rw [Finset.sum_comm]
    have hcongr : (∑ x : Fin n, ∑ i : Fin n, p x * asymEntry d i x) =
        ∑ x : Fin n, -(p x * asymVertexSum d x) :=
      Finset.sum_congr rfl fun x _ => by
        rw [asymVertexSum]
        have h1 : ∀ i : Fin n, p x * asymEntry d i x = -(p x * asymEntry d x i) := fun i => by
          rw [asymEntry_swap d i x]; ring
        simp [h1, ← Finset.mul_sum]
    rw [hcongr, Finset.sum_neg_distrib]
  simp only [asymVertexSum] at hsecond ⊢; linarith

/-- Membership in $\mathbb{C}_A^n$ is equivalent to vanishing vertex sums $\mathcal{S}_A(A_j)$. -/
theorem mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero {n : ℕ} (d : AsymPairSpace n) :
    d ∈ cyclicSubspace n ↔ ∀ j : Fin n, asymVertexSum d j = 0 := by
  rw [mem_cyclicSubspace_iff]
  constructor
  · intro hd j
    let p : Fin n → ℝ := fun i => if i = j then 1 else 0
    let w : AsymPairSpace n := ofSkewFun (fun i k => p i - p k) (fun i k => by ring)
    have hw : w ∈ stronglyTransitiveSubspace n := by
      rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
      exact ⟨p, fun i k => asymEntry_ofSkewFun _ _ i k⟩
    have h0 := hd w hw; rw [inner_potential_eq_sum_mul_asymVertexSum] at h0; simpa [p] using h0
  · intro h w hw
    rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential] at hw
    rcases hw with ⟨p, hp⟩
    have hw_eq : w = ofSkewFun (fun i k => p i - p k) (fun i k => by ring) :=
      ext_asymEntry.mpr fun i k => by rw [hp i k, asymEntry_ofSkewFun]
    rw [hw_eq, inner_potential_eq_sum_mul_asymVertexSum]; simp [h]

@[simp, grind =]
theorem asymVertexSum_threeCycleVec {n : ℕ} (idx : CycleTripleIndex n) (j : Fin n) :
    asymVertexSum (threeCycleVec idx) j = 0 :=
  (mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero _).mp
    (threeCycleVec_mem_cyclicSubspace idx) j

/-- Closed-form entry formula for the orthogonal projection onto $\mathbb{ST}_A^n$:
$(\mathbf{d}^n_{A, \mathrm{st}})_{i, j} = \frac{1}{n} [\mathcal{S}_A(A_i) - \mathcal{S}_A(A_j)]$. -/
@[simp, grind =]
theorem asymEntry_stProj {n : ℕ} (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry (stProj n d) i j = (asymVertexSum d i - asymVertexSum d j) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    let v : AsymPairSpace n :=
      ofSkewFun (fun a b => (asymVertexSum d a - asymVertexSum d b) / (n : ℝ)) (fun a b => by ring)
    have hv_mem : v ∈ stronglyTransitiveSubspace n := by
      rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
      exact ⟨fun a => asymVertexSum d a / (n : ℝ), fun a b => by rw [asymEntry_ofSkewFun]; ring⟩
    have hv_orth : d - v ∈ cyclicSubspace n := by
      rw [mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero]; intro a; rw [asymVertexSum_sub]
      have hv_sum : asymVertexSum v a = asymVertexSum d a := by
        rw [asymVertexSum]
        simp only [v, asymEntry_ofSkewFun, sub_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
          sum_asymVertexSum_eq_zero, zero_div, sub_zero]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hn_ne]
      linarith
    have hproj : stProj n d = v :=
      Submodule.eq_starProjection_of_mem_orthogonal hv_mem hv_orth
    rw [hproj, asymEntry_ofSkewFun]

@[simp, grind =]
theorem asymVertexSum_stProj {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (stProj n d) j = asymVertexSum d j := by
  have h0 : asymVertexSum (cyclicProj n d) j = 0 :=
    (mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero _).mp
      (cyclicProj_mem_cyclicSubspace d) j
  have hd := congrArg (fun x => asymVertexSum x j) (eq_stProj_add_cyclicProj d)
  rw [asymVertexSum_add, h0, add_zero] at hd; exact hd.symm

@[simp, grind =]
theorem asymVertexSum_cyclicProj {n : ℕ} (d : AsymPairSpace n) (j : Fin n) :
    asymVertexSum (cyclicProj n d) j = 0 :=
  (mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero _).mp
    (cyclicProj_mem_cyclicSubspace d) j

/-- Best Euclidean approximation property of $\mathbf{d}^n_{A, \mathrm{st}}$ in
$\mathbb{ST}_A^n$. -/
theorem norm_sub_stProj_le {n : ℕ} (d : AsymPairSpace n) {x : AsymPairSpace n}
    (hx : x ∈ stronglyTransitiveSubspace n) : ‖d - stProj n d‖ ≤ ‖d - x‖ := by
  have hdecomp : d - x = (d - stProj n d) + (stProj n d - x) := by abel
  have hmem : stProj n d - x ∈ stronglyTransitiveSubspace n :=
    Submodule.sub_mem _ (stProj_mem_stronglyTransitiveSubspace d) hx
  have horth : ⟪d - stProj n d, stProj n d - x⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := stronglyTransitiveSubspace n) d _ hmem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hdecomp] at hpyth
  nlinarith [hpyth, sq_nonneg ‖stProj n d - x‖, norm_nonneg (d - stProj n d), norm_nonneg (d - x)]

/-- Strict uniqueness of the best Euclidean approximation in $\mathbb{ST}_A^n$. -/
theorem norm_sub_stProj_lt_of_ne {n : ℕ} (d : AsymPairSpace n) {x : AsymPairSpace n}
    (hx : x ∈ stronglyTransitiveSubspace n) (hne : x ≠ stProj n d) :
    ‖d - stProj n d‖ < ‖d - x‖ := by
  have hdecomp : d - x = (d - stProj n d) + (stProj n d - x) := by abel
  have hmem : stProj n d - x ∈ stronglyTransitiveSubspace n :=
    Submodule.sub_mem _ (stProj_mem_stronglyTransitiveSubspace d) hx
  have horth : ⟪d - stProj n d, stProj n d - x⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := stronglyTransitiveSubspace n) d _ hmem
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hdecomp] at hpyth
  have hpos : 0 < ‖stProj n d - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  nlinarith [hpyth, mul_pos hpos hpos, norm_nonneg (d - stProj n d), norm_nonneg (d - x)]

/-! ### 5. Transitive Pairwise Vectors, Hybrid Decomposition, Condorcet Winners, and Converse -/

/-- Transitivity of the weak pairwise preference ($A_i \succsim A_j \iff 0 \le d_{i, j}$). -/
def IsTransitivePairVec {n : ℕ} (d : AsymPairSpace n) : Prop :=
  ∀ i j k : Fin n, 0 ≤ asymEntry d i j → 0 ≤ asymEntry d j k → 0 ≤ asymEntry d i k

theorem isTransitivePairVec_def {n : ℕ} (d : AsymPairSpace n) :
    IsTransitivePairVec d ↔
      ∀ i j k : Fin n, 0 ≤ asymEntry d i j → 0 ≤ asymEntry d j k → 0 ≤ asymEntry d i k := Iff.rfl

theorem IsStronglyTransitive.isTransitivePairVec {n : ℕ} {d : AsymPairSpace n}
    (hd : IsStronglyTransitive d) : IsTransitivePairVec d :=
  fun i j k hij hjk => by linarith [hd i j k]

theorem IsTransitivePairVec.pos_of_pos_of_nonneg {n : ℕ} {d : AsymPairSpace n}
    (hd : IsTransitivePairVec d) {i j k : Fin n}
    (hij : 0 < asymEntry d i j) (hjk : 0 ≤ asymEntry d j k) : 0 < asymEntry d i k := by
  by_contra hle; push Not at hle
  have hji := hd j k i hjk (by rw [asymEntry_swap]; linarith)
  rw [asymEntry_swap] at hji; linarith

theorem IsTransitivePairVec.pos_of_nonneg_of_pos {n : ℕ} {d : AsymPairSpace n}
    (hd : IsTransitivePairVec d) {i j k : Fin n}
    (hij : 0 ≤ asymEntry d i j) (hjk : 0 < asymEntry d j k) : 0 < asymEntry d i k := by
  by_contra hle; push Not at hle
  have hkj := hd k i j (by rw [asymEntry_swap]; linarith) hij
  rw [asymEntry_swap] at hkj; linarith

/-- Strict preference transitivity under `IsTransitivePairVec`. -/
theorem IsTransitivePairVec.pos_trans {n : ℕ} {d : AsymPairSpace n}
    (hd : IsTransitivePairVec d) {i j k : Fin n}
    (hij : 0 < asymEntry d i j) (hjk : 0 < asymEntry d j k) : 0 < asymEntry d i k :=
  hd.pos_of_pos_of_nonneg hij (le_of_lt hjk)

/-- Existence of a weak Condorcet maximum on nonempty `Fin n` under `IsTransitivePairVec`. -/
theorem IsTransitivePairVec.exists_max_elem {n : ℕ} {d : AsymPairSpace n}
    (hd : IsTransitivePairVec d) (hn : 1 ≤ n) :
    ∃ m : Fin n, ∀ k : Fin n, 0 ≤ asymEntry d m k := by
  suffices ∀ (s : Finset (Fin n)), s.Nonempty → ∃ m ∈ s, ∀ k ∈ s, 0 ≤ asymEntry d m k by
    obtain ⟨m, _, hm⟩ := this Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨m, fun k => hm k (Finset.mem_univ k)⟩
  intro s hs; classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun k hk => by
        rw [Finset.mem_singleton.mp hk, asymEntry_self]⟩
    · obtain ⟨m, hmt, hm⟩ := ih ht
      by_cases ham : 0 ≤ asymEntry d a m
      · refine ⟨a, Finset.mem_insert_self a t, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkt
        · simp
        · exact hd a m k ham (hm k hkt)
      · push Not at ham
        refine ⟨m, Finset.mem_insert_of_mem hmt, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkt
        · rw [asymEntry_swap]; linarith
        · exact hm k hkt

/-- Any transitive pairwise vector $d$ that is not strongly transitive has non-zero strongly
transitive and cyclic projections. -/
theorem stProj_ne_zero_and_cyclicProj_ne_zero_of_transitive {n : ℕ} {d : AsymPairSpace n}
    (htrans : IsTransitivePairVec d) (hnst : ¬ IsStronglyTransitive d) :
    stProj n d ≠ 0 ∧ cyclicProj n d ≠ 0 := by
  refine ⟨?_, fun hc0 => hnst (cyclicProj_eq_zero_iff.mp hc0)⟩
  intro hst0
  have hvsum := (mem_cyclicSubspace_iff_forall_asymVertexSum_eq_zero d).mp
    (stProj_eq_zero_iff.mp hst0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hnst fun i => Fin.elim0 i
  · obtain ⟨m, hm⟩ := htrans.exists_max_elem hn
    have hm_zero : ∀ k : Fin n, asymEntry d m k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hm x)).mp (hvsum m) k (Finset.mem_univ k)
    have hd_zero : d = 0 := ext_asymEntry.mpr fun i j => by
      rw [asymEntry_zero]
      have hmi : 0 ≤ asymEntry d m i := by rw [hm_zero i]
      have him : 0 ≤ asymEntry d i m := by rw [asymEntry_swap, hm_zero i, neg_zero]
      have hmj : 0 ≤ asymEntry d m j := by rw [hm_zero j]
      have hjm : 0 ≤ asymEntry d j m := by rw [asymEntry_swap, hm_zero j, neg_zero]
      have hij := htrans i m j him hmj; have hji := htrans j m i hjm hmi
      rw [asymEntry_swap] at hji; linarith
    subst hd_zero; exact hnst (stronglyTransitiveSubspace n).zero_mem

/-- Hybrid decomposition corollary: if $d$ is transitive but not strongly transitive, there exist
unique non-zero $u \in \mathbb{ST}_A^n$ and $v \in \mathbb{C}_A^n$ with $d = u + v$. -/
theorem existsUnique_nonzero_stronglyTransitive_add_cyclic {n : ℕ} {d : AsymPairSpace n}
    (htrans : IsTransitivePairVec d) (hnst : ¬ IsStronglyTransitive d) :
    ∃! p : AsymPairSpace n × AsymPairSpace n,
      p.1 ∈ stronglyTransitiveSubspace n ∧ p.2 ∈ cyclicSubspace n ∧
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ d = p.1 + p.2 := by
  obtain ⟨hst_ne, hcyc_ne⟩ := stProj_ne_zero_and_cyclicProj_ne_zero_of_transitive htrans hnst
  refine ⟨(stProj n d, cyclicProj n d),
    ⟨stProj_mem_stronglyTransitiveSubspace d, cyclicProj_mem_cyclicSubspace d,
      hst_ne, hcyc_ne, eq_stProj_add_cyclicProj d⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, _, _, hsum⟩
  exact (existsUnique_stronglyTransitive_add_cyclic d).unique ⟨hu, hv, hsum⟩
    ⟨stProj_mem_stronglyTransitiveSubspace d, cyclicProj_mem_cyclicSubspace d,
      eq_stProj_add_cyclicProj d⟩

/-- First transitive witness $d = (2, 1; 2) \in \mathbb{R}_A^{\binom{3}{2}}$. -/
def nonSubspaceWitness₁ : AsymPairSpace 3 :=
  WithLp.toLp 2 fun p : OrderedPair 3 =>
    if p.1 = (0, 1) then 2 else if p.1 = (0, 2) then 1 else 2

/-- Second transitive witness $d^* = (-1, -2; -1) \in \mathbb{R}_A^{\binom{3}{2}}$. -/
def nonSubspaceWitness₂ : AsymPairSpace 3 :=
  WithLp.toLp 2 fun p : OrderedPair 3 =>
    if p.1 = (0, 1) then -1 else if p.1 = (0, 2) then -2 else -1

theorem isTransitivePairVec_nonSubspaceWitness₁ : IsTransitivePairVec nonSubspaceWitness₁ := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [nonSubspaceWitness₁, asymEntry] at hij hjk ⊢ <;> linarith

theorem isTransitivePairVec_nonSubspaceWitness₂ : IsTransitivePairVec nonSubspaceWitness₂ := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [nonSubspaceWitness₂, asymEntry] at hij hjk ⊢ <;> linarith

/-- The sum `nonSubspaceWitness₁ + nonSubspaceWitness₂` equals $(1, -1; 1)$ and fails
transitivity. -/
theorem not_isTransitivePairVec_nonSubspaceSum :
    ¬ IsTransitivePairVec (nonSubspaceWitness₁ + nonSubspaceWitness₂) := by
  intro h
  have h01 : (0 : ℝ) ≤ asymEntry (nonSubspaceWitness₁ + nonSubspaceWitness₂) 0 1 := by
    simp [nonSubspaceWitness₁, nonSubspaceWitness₂, asymEntry]
  have h12 : (0 : ℝ) ≤ asymEntry (nonSubspaceWitness₁ + nonSubspaceWitness₂) 1 2 := by
    simp [nonSubspaceWitness₁, nonSubspaceWitness₂, asymEntry]
  have h02 := h 0 1 2 h01 h12
  have h02_val : asymEntry (nonSubspaceWitness₁ + nonSubspaceWitness₂) 0 2 = -1 := by
    simp [nonSubspaceWitness₁, nonSubspaceWitness₂, asymEntry]; norm_num
  linarith

/-! ### Condorcet Winner and Loser and Orthogonal Projection Ranking -/

/-- Alternative `i` is a Condorcet winner if $d_{i, k} > 0$ for all $k \ne i$. -/
def IsCondorcetWinner {n : ℕ} (d : AsymPairSpace n) (i : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ i → 0 < asymEntry d i k

/-- Alternative `i` is a Condorcet loser if $d_{i, k} < 0$ for all $k \ne i$. -/
def IsCondorcetLoser {n : ℕ} (d : AsymPairSpace n) (i : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ i → asymEntry d i k < 0

theorem isCondorcetWinner_def {n : ℕ} (d : AsymPairSpace n) (i : Fin n) :
    IsCondorcetWinner d i ↔ ∀ k : Fin n, k ≠ i → 0 < asymEntry d i k := Iff.rfl

theorem isCondorcetLoser_def {n : ℕ} (d : AsymPairSpace n) (i : Fin n) :
    IsCondorcetLoser d i ↔ ∀ k : Fin n, k ≠ i → asymEntry d i k < 0 := Iff.rfl

theorem IsCondorcetWinner.eq {n : ℕ} {d : AsymPairSpace n} {i j : Fin n}
    (hi : IsCondorcetWinner d i) (hj : IsCondorcetWinner d j) : i = j := by
  by_contra hij
  have h2 := hj i hij; rw [asymEntry_swap] at h2; linarith [hi j (Ne.symm hij)]

theorem IsCondorcetLoser.eq {n : ℕ} {d : AsymPairSpace n} {i j : Fin n}
    (hi : IsCondorcetLoser d i) (hj : IsCondorcetLoser d j) : i = j := by
  by_contra hij
  have h2 := hj i hij; rw [asymEntry_swap] at h2; linarith [hi j (Ne.symm hij)]

theorem IsCondorcetWinner.asymVertexSum_pos {n : ℕ} {d : AsymPairSpace n} {w : Fin n}
    (hn : 2 ≤ n) (hw : IsCondorcetWinner d w) : 0 < asymVertexSum d w := by
  rw [asymVertexSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w), asymEntry_self, zero_add]
  refine Finset.sum_pos (fun k hk => hw k (Finset.ne_of_mem_erase hk)) (Finset.card_pos.mp ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]; omega

theorem IsCondorcetLoser.asymVertexSum_neg {n : ℕ} {d : AsymPairSpace n} {l : Fin n}
    (hn : 2 ≤ n) (hl : IsCondorcetLoser d l) : asymVertexSum d l < 0 := by
  rw [asymVertexSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), asymEntry_self, zero_add]
  refine Finset.sum_neg (fun k hk => hl k (Finset.ne_of_mem_erase hk)) (Finset.card_pos.mp ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]; omega

/-- If $d \in \mathbb{R}_A^{\binom{n}{2}}$ ($n \ge 2$) has a Condorcet winner $w$ and a Condorcet
loser $l$, then $w$ is strictly ranked above $l$ in $\mathbf{d}^n_{A, \mathrm{st}}$. -/
theorem asymEntry_stProj_pos_of_condorcet {n : ℕ} {d : AsymPairSpace n} {w l : Fin n}
    (hn : 2 ≤ n) (hw : IsCondorcetWinner d w) (hl : IsCondorcetLoser d l) :
    0 < asymEntry (stProj n d) w l := by
  rw [asymEntry_stProj]
  exact div_pos (by linarith [hw.asymVertexSum_pos hn, hl.asymVertexSum_neg hn])
    (Nat.cast_pos.mpr (by omega))

/-- Specialization of `asymEntry_stProj_pos_of_condorcet` to $A_1$ (`0`) and $A_n$ (`n - 1`). -/
theorem asymEntry_stProj_first_last_pos_of_condorcet {n : ℕ} {d : AsymPairSpace n}
    (hn : 2 ≤ n) (hw : IsCondorcetWinner d ⟨0, by omega⟩)
    (hl : IsCondorcetLoser d ⟨n - 1, by omega⟩) :
    0 < asymEntry (stProj n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
  asymEntry_stProj_pos_of_condorcet hn hw hl

/-! ### Explicit Three-Cycle Coordinate Formulas and Top-Over-Bottom Converse ($n = 3, 4$) -/

/-- The unique anchored three-cycle index `(1, 2)` in `Fin 3`. -/
def cycleIdx3 : CycleTripleIndex 3 := ⟨(1, 2), by decide, by decide⟩

/-- Explicit coordinate decomposition on $\mathbb{R}_A^{\binom{3}{2}}$. -/
theorem asymEntry_eq_stProj_add_threeCycleCoord_fin3 (d : AsymPairSpace 3) :
    let α : ℝ := asymEntry (cyclicProj 3 d) 1 2
    asymEntry d 0 1 = asymEntry (stProj 3 d) 0 1 + α ∧
      asymEntry d 0 2 = asymEntry (stProj 3 d) 0 2 - α ∧
      asymEntry d 1 2 = asymEntry (stProj 3 d) 1 2 + α := by
  intro α
  let c : cyclicSubspace 3 := ⟨cyclicProj 3 d, cyclicProj_mem_cyclicSubspace d⟩
  have hrepr := congrArg Subtype.val ((threeCycleBasis 3).sum_repr c)
  have huniv : (Finset.univ : Finset (CycleTripleIndex 3)) = {cycleIdx3} := by
    ext ⟨⟨j, k⟩, hj, hjk⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    change (0 : ℕ) < j.1 at hj; change j.1 < k.1 at hjk
    have hj3 : j.1 < 3 := j.2; have hk3 : k.1 < 3 := k.2
    ext <;> dsimp [cycleIdx3] <;> omega
  rw [huniv, Finset.sum_singleton] at hrepr
  simp only [Submodule.coe_smul_of_tower, coe_threeCycleBasis_apply,
    threeCycleBasis_repr_apply] at hrepr
  change α • threeCycleVec cycleIdx3 = cyclicProj 3 d at hrepr
  have hd := eq_stProj_add_cyclicProj d; rw [← hrepr] at hd
  have evalPair : ∀ a b : Fin 3,
      asymEntry d a b =
        asymEntry (stProj 3 d) a b + α * asymEntry (threeCycleVec cycleIdx3) a b := fun a b => by
    simpa only [asymEntry_add, asymEntry_smul] using congrArg (fun x => asymEntry x a b) hd
  have hv01 : asymEntry (threeCycleVec cycleIdx3) 0 1 = 1 :=
    asymEntry_threeCycleVec_zero_first cycleIdx3
  have hv02 : asymEntry (threeCycleVec cycleIdx3) 0 2 = -1 :=
    asymEntry_threeCycleVec_zero_second cycleIdx3
  have hv12 : asymEntry (threeCycleVec cycleIdx3) 1 2 = 1 :=
    asymEntry_threeCycleVec_first_second cycleIdx3
  have h01 := evalPair 0 1; rw [hv01] at h01
  have h02 := evalPair 0 2; rw [hv02] at h02
  have h12 := evalPair 1 2; rw [hv12] at h12
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Anchored three-cycle index `(1, 2)` in `Fin 4` (corresponding to $\alpha_{2, 3}$). -/
def cycleIdx4_23 : CycleTripleIndex 4 := ⟨(1, 2), by decide, by decide⟩

/-- Anchored three-cycle index `(1, 3)` in `Fin 4` (corresponding to $\alpha_{2, 4}$). -/
def cycleIdx4_24 : CycleTripleIndex 4 := ⟨(1, 3), by decide, by decide⟩

/-- Anchored three-cycle index `(2, 3)` in `Fin 4` (corresponding to $\alpha_{3, 4}$). -/
def cycleIdx4_34 : CycleTripleIndex 4 := ⟨(2, 3), by decide, by decide⟩

/-- Explicit coordinate representation of $d = \mathbf{d}^4_{A, \mathrm{st}} +
\mathbf{d}^4_{A, \mathrm{cyclic}}$ on `Fin 4` in terms of $\alpha_{2, 3}, \alpha_{2, 4},
\alpha_{3, 4}$. -/
theorem asymEntry_eq_stProj_add_threeCycleCoords_fin4 (d : AsymPairSpace 4) :
    let c : cyclicSubspace 4 := ⟨cyclicProj 4 d, cyclicProj_mem_cyclicSubspace d⟩
    let α23 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_23
    let α24 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_24
    let α34 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_34
    asymEntry d 0 1 = asymEntry (stProj 4 d) 0 1 + α23 + α24 ∧
      asymEntry d 0 2 = asymEntry (stProj 4 d) 0 2 - α23 + α34 ∧
      asymEntry d 0 3 = asymEntry (stProj 4 d) 0 3 - α24 - α34 ∧
      asymEntry d 1 2 = asymEntry (stProj 4 d) 1 2 + α23 ∧
      asymEntry d 1 3 = asymEntry (stProj 4 d) 1 3 + α24 ∧
      asymEntry d 2 3 = asymEntry (stProj 4 d) 2 3 + α34 := by
  intro c α23 α24 α34
  have hrepr := congrArg Subtype.val ((threeCycleBasis 4).sum_repr c)
  have huniv : (Finset.univ : Finset (CycleTripleIndex 4)) =
      {cycleIdx4_23, cycleIdx4_24, cycleIdx4_34} := by
    ext ⟨⟨j, k⟩, hj, hjk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    change (0 : ℕ) < j.1 at hj; change j.1 < k.1 at hjk
    have hj4 : j.1 < 4 := j.2; have hk4 : k.1 < 4 := k.2
    have hcases : (j.1 = 1 ∧ k.1 = 2) ∨ (j.1 = 1 ∧ k.1 = 3) ∨ (j.1 = 2 ∧ k.1 = 3) := by omega
    rcases hcases with ⟨hj1, hk2⟩ | ⟨hj1, hk3⟩ | ⟨hj2, hk3⟩
    · left; ext <;> dsimp [cycleIdx4_23] <;> omega
    · right; left; ext <;> dsimp [cycleIdx4_24] <;> omega
    · right; right; ext <;> dsimp [cycleIdx4_34] <;> omega
  have hne1 : cycleIdx4_23 ∉ ({cycleIdx4_24, cycleIdx4_34} : Finset (CycleTripleIndex 4)) := by
    decide
  have hne2 : cycleIdx4_24 ∉ ({cycleIdx4_34} : Finset (CycleTripleIndex 4)) := by decide
  rw [huniv, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hrepr
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, coe_threeCycleBasis_apply] at hrepr
  change α23 • threeCycleVec cycleIdx4_23 +
      (α24 • threeCycleVec cycleIdx4_24 + α34 • threeCycleVec cycleIdx4_34) =
      cyclicProj 4 d at hrepr
  have hd := eq_stProj_add_cyclicProj d; rw [← hrepr] at hd
  have evalPair : ∀ a b : Fin 4,
      asymEntry d a b = asymEntry (stProj 4 d) a b +
        α23 * asymEntry (threeCycleVec cycleIdx4_23) a b +
        α24 * asymEntry (threeCycleVec cycleIdx4_24) a b +
        α34 * asymEntry (threeCycleVec cycleIdx4_34) a b := fun a b => by
    have hab := congrArg (fun x => asymEntry x a b) hd
    simp only [asymEntry_add, asymEntry_smul] at hab; linarith
  have eVec : ∀ (idx : CycleTripleIndex 4) (a b : Fin 4),
      asymEntry (threeCycleVec idx) a b =
        if (a = 0 ∧ b = idx.1.1) ∨ (a = idx.1.1 ∧ b = idx.1.2) ∨ (a = idx.1.2 ∧ b = 0) then 1
        else if (a = idx.1.1 ∧ b = 0) ∨ (a = idx.1.2 ∧ b = idx.1.1) ∨ (a = 0 ∧ b = idx.1.2)
        then -1 else 0 := fun idx a b => asymEntry_threeCycleVec idx a b
  have h23_01 : asymEntry (threeCycleVec cycleIdx4_23) 0 1 = 1 :=
    asymEntry_threeCycleVec_zero_first cycleIdx4_23
  have h24_01 : asymEntry (threeCycleVec cycleIdx4_24) 0 1 = 1 :=
    asymEntry_threeCycleVec_zero_first cycleIdx4_24
  have h34_01 : asymEntry (threeCycleVec cycleIdx4_34) 0 1 = 0 := by
    rw [eVec]; simp [cycleIdx4_34]
  have h23_02 : asymEntry (threeCycleVec cycleIdx4_23) 0 2 = -1 :=
    asymEntry_threeCycleVec_zero_second cycleIdx4_23
  have h24_02 : asymEntry (threeCycleVec cycleIdx4_24) 0 2 = 0 := by
    rw [eVec]; simp [cycleIdx4_24]
  have h34_02 : asymEntry (threeCycleVec cycleIdx4_34) 0 2 = 1 :=
    asymEntry_threeCycleVec_zero_first cycleIdx4_34
  have h23_03 : asymEntry (threeCycleVec cycleIdx4_23) 0 3 = 0 := by
    rw [eVec]; simp [cycleIdx4_23]
  have h24_03 : asymEntry (threeCycleVec cycleIdx4_24) 0 3 = -1 :=
    asymEntry_threeCycleVec_zero_second cycleIdx4_24
  have h34_03 : asymEntry (threeCycleVec cycleIdx4_34) 0 3 = -1 :=
    asymEntry_threeCycleVec_zero_second cycleIdx4_34
  have h23_12 : asymEntry (threeCycleVec cycleIdx4_23) 1 2 = 1 :=
    asymEntry_threeCycleVec_first_second cycleIdx4_23
  have h24_12 : asymEntry (threeCycleVec cycleIdx4_24) 1 2 = 0 := by
    rw [eVec]; simp [cycleIdx4_24]
  have h34_12 : asymEntry (threeCycleVec cycleIdx4_34) 1 2 = 0 := by
    rw [eVec]; simp [cycleIdx4_34]
  have h23_13 : asymEntry (threeCycleVec cycleIdx4_23) 1 3 = 0 := by
    rw [eVec]; simp [cycleIdx4_23]
  have h24_13 : asymEntry (threeCycleVec cycleIdx4_24) 1 3 = 1 :=
    asymEntry_threeCycleVec_first_second cycleIdx4_24
  have h34_13 : asymEntry (threeCycleVec cycleIdx4_34) 1 3 = 0 := by
    rw [eVec]; simp [cycleIdx4_34]
  have h23_23 : asymEntry (threeCycleVec cycleIdx4_23) 2 3 = 0 := by
    rw [eVec]; simp [cycleIdx4_23]
  have h24_23 : asymEntry (threeCycleVec cycleIdx4_24) 2 3 = 0 := by
    rw [eVec]; simp [cycleIdx4_24]
  have h34_23 : asymEntry (threeCycleVec cycleIdx4_34) 2 3 = 1 :=
    asymEntry_threeCycleVec_first_second cycleIdx4_34
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := evalPair 0 1; rw [h23_01, h24_01, h34_01] at h; linarith
  · have h := evalPair 0 2; rw [h23_02, h24_02, h34_02] at h; linarith
  · have h := evalPair 0 3; rw [h23_03, h24_03, h34_03] at h; linarith
  · have h := evalPair 1 2; rw [h23_12, h24_12, h34_12] at h; linarith
  · have h := evalPair 1 3; rw [h23_13, h24_13, h34_13] at h; linarith
  · have h := evalPair 2 3; rw [h23_23, h24_23, h34_23] at h; linarith

private def permuteAsymPairSpace {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : AsymPairSpace n) :
    AsymPairSpace n :=
  ofSkewFun (fun i j => asymEntry d (σ i) (σ j)) (fun i j => asymEntry_swap d (σ i) (σ j))

@[simp]
private theorem asymEntry_permuteAsymPairSpace {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry (permuteAsymPairSpace σ d) i j = asymEntry d (σ i) (σ j) :=
  asymEntry_ofSkewFun _ _ i j

@[simp]
private theorem asymVertexSum_permuteAsymPairSpace {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : AsymPairSpace n) (i : Fin n) :
    asymVertexSum (permuteAsymPairSpace σ d) i = asymVertexSum d (σ i) := by
  simp only [asymVertexSum, asymEntry_permuteAsymPairSpace]
  exact Equiv.sum_comp σ (fun k => asymEntry d (σ i) k)

private theorem asymEntry_stProj_permuteAsymPairSpace {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : AsymPairSpace n) (i j : Fin n) :
    asymEntry (stProj n (permuteAsymPairSpace σ d)) i j =
      asymEntry (stProj n d) (σ i) (σ j) := by
  simp [asymEntry_stProj, asymVertexSum_permuteAsymPairSpace]

private theorem isTransitivePairVec_permuteAsymPairSpace {n : ℕ} (σ : Equiv.Perm (Fin n))
    {d : AsymPairSpace n} (hd : IsTransitivePairVec d) :
    IsTransitivePairVec (permuteAsymPairSpace σ d) := by
  intro i j k hij hjk
  rw [asymEntry_permuteAsymPairSpace] at hij hjk ⊢
  exact hd (σ i) (σ j) (σ k) hij hjk

/-- Converse ranking theorem for $n = 3$: if `top` is strictly top-ranked and `bot` is strictly
bottom-ranked in `stProj 3 d`, and $d$ is transitive, then $0 < d_{\mathrm{top}, \mathrm{bot}}$. -/
theorem asymEntry_pos_of_stProj_top_bot_fin3 {d : AsymPairSpace 3} {top bot : Fin 3}
    (htop : ∀ k : Fin 3, k ≠ top → 0 < asymEntry (stProj 3 d) top k)
    (hbot : ∀ k : Fin 3, k ≠ bot → 0 < asymEntry (stProj 3 d) k bot)
    (htrans : IsTransitivePairVec d) : 0 < asymEntry d top bot := by
  have htb_ne : top ≠ bot := fun h => by
    subst h
    rcases (by omega : (0 : Fin 3) ≠ top ∨ (1 : Fin 3) ≠ top) with hne | hne
    · have h2 := hbot 0 hne; rw [asymEntry_swap] at h2; linarith [htop 0 hne]
    · have h2 := hbot 1 hne; rw [asymEntry_swap] at h2; linarith [htop 1 hne]
  have hrem_card : ((Finset.univ.erase top).erase bot).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb_ne.symm, Finset.mem_univ bot⟩),
      Finset.card_erase_of_mem (Finset.mem_univ top), Finset.card_univ, Fintype.card_fin]
  obtain ⟨mid, hrem_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hmid_mem : mid ∈ (Finset.univ.erase top).erase bot := by rw [hrem_eq]; simp
  have hmid_bot : mid ≠ bot := (Finset.mem_erase.mp hmid_mem).1
  have hmid_top : mid ≠ top := (Finset.mem_erase.mp (Finset.mem_erase.mp hmid_mem).2).1
  let f : Fin 3 → Fin 3 := ![top, mid, bot]
  have hf_inj : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [f, htb_ne, htb_ne.symm, hmid_top, hmid_top.symm, hmid_bot, hmid_bot.symm] at hab ⊢
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = top := rfl; have hσ1 : σ 1 = mid := rfl; have hσ2 : σ 2 = bot := rfl
  let d' : AsymPairSpace 3 := permuteAsymPairSpace σ d
  have htrans' : IsTransitivePairVec d' := isTransitivePairVec_permuteAsymPairSpace σ htrans
  obtain ⟨h01, h02, h12⟩ := asymEntry_eq_stProj_add_threeCycleCoord_fin3 d'
  set α : ℝ := asymEntry (cyclicProj 3 d') 1 2
  have hst01 : 0 < asymEntry (stProj 3 d') 0 1 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ0, hσ1]; exact htop mid hmid_top
  have hst12 : 0 < asymEntry (stProj 3 d') 1 2 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ1, hσ2]; exact hbot mid hmid_bot
  have hst02 : 0 < asymEntry (stProj 3 d') 0 2 := by linarith [isStronglyTransitive_stProj d' 0 1 2]
  suffices 0 < asymEntry d' 0 2 by
    have heq : asymEntry d' 0 2 = asymEntry d top bot := by
      rw [asymEntry_permuteAsymPairSpace σ d 0 2, hσ0, hσ2]
    rwa [heq] at this
  by_cases hα : 0 ≤ α
  · have hd01 : 0 < asymEntry d' 0 1 := by linarith
    have hd12 : 0 < asymEntry d' 1 2 := by linarith
    exact htrans'.pos_trans hd01 hd12
  · linarith

/-- Converse ranking theorem for $n = 4$: if `top` is strictly top-ranked and `bot` is strictly
bottom-ranked in `stProj 4 d`, and $d$ is transitive, then $0 < d_{\mathrm{top}, \mathrm{bot}}$. -/
theorem asymEntry_pos_of_stProj_top_bot_fin4 {d : AsymPairSpace 4} {top bot : Fin 4}
    (htop : ∀ k : Fin 4, k ≠ top → 0 < asymEntry (stProj 4 d) top k)
    (hbot : ∀ k : Fin 4, k ≠ bot → 0 < asymEntry (stProj 4 d) k bot)
    (htrans : IsTransitivePairVec d) : 0 < asymEntry d top bot := by
  have htb_ne : top ≠ bot := fun h => by
    subst h
    rcases (by omega : (0 : Fin 4) ≠ top ∨ (1 : Fin 4) ≠ top) with hne | hne
    · have h2 := hbot 0 hne; rw [asymEntry_swap] at h2; linarith [htop 0 hne]
    · have h2 := hbot 1 hne; rw [asymEntry_swap] at h2; linarith [htop 1 hne]
  have hrem_card : ((Finset.univ.erase top).erase bot).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htb_ne.symm, Finset.mem_univ bot⟩),
      Finset.card_erase_of_mem (Finset.mem_univ top), Finset.card_univ, Fintype.card_fin]
  obtain ⟨u, v, huv_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have hu_mem : u ∈ (Finset.univ.erase top).erase bot := by rw [hrem_eq]; simp
  have hv_mem : v ∈ (Finset.univ.erase top).erase bot := by rw [hrem_eq]; simp
  have hu_bot : u ≠ bot := (Finset.mem_erase.mp hu_mem).1
  have hu_top : u ≠ top := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
  have hv_bot : v ≠ bot := (Finset.mem_erase.mp hv_mem).1
  have hv_top : v ≠ top := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
  obtain ⟨m1, m2, hm12_ne, hm1_top, hm1_bot, hm2_top, hm2_bot, hm12_st⟩ :
      ∃ m1 m2 : Fin 4, m1 ≠ m2 ∧ m1 ≠ top ∧ m1 ≠ bot ∧ m2 ≠ top ∧ m2 ≠ bot ∧
        0 ≤ asymEntry (stProj 4 d) m1 m2 := by
    by_cases huv : 0 ≤ asymEntry (stProj 4 d) u v
    · exact ⟨u, v, huv_ne, hu_top, hu_bot, hv_top, hv_bot, huv⟩
    · exact ⟨v, u, huv_ne.symm, hv_top, hv_bot, hu_top, hu_bot, by rw [asymEntry_swap]; linarith⟩
  let f : Fin 4 → Fin 4 := ![top, m1, m2, bot]
  have hf_inj : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [f, htb_ne, htb_ne.symm, hm1_top, hm1_top.symm, hm1_bot, hm1_bot.symm,
        hm2_top, hm2_top.symm, hm2_bot, hm2_bot.symm, hm12_ne, hm12_ne.symm] at hab ⊢
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = top := rfl; have hσ1 : σ 1 = m1 := rfl
  have hσ2 : σ 2 = m2 := rfl; have hσ3 : σ 3 = bot := rfl
  let d' : AsymPairSpace 4 := permuteAsymPairSpace σ d
  have htrans' : IsTransitivePairVec d' := isTransitivePairVec_permuteAsymPairSpace σ htrans
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := asymEntry_eq_stProj_add_threeCycleCoords_fin4 d'
  let c : cyclicSubspace 4 := ⟨cyclicProj 4 d', cyclicProj_mem_cyclicSubspace d'⟩
  set α23 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_23
  set α24 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_24
  set α34 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_34
  have hst01 : 0 < asymEntry (stProj 4 d') 0 1 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ0, hσ1]; exact htop m1 hm1_top
  have hst02 : 0 < asymEntry (stProj 4 d') 0 2 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ0, hσ2]; exact htop m2 hm2_top
  have hst03 : 0 < asymEntry (stProj 4 d') 0 3 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ0, hσ3]; exact htop bot htb_ne.symm
  have hst12 : 0 ≤ asymEntry (stProj 4 d') 1 2 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ1, hσ2]; exact hm12_st
  have hst13 : 0 < asymEntry (stProj 4 d') 1 3 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ1, hσ3]; exact hbot m1 hm1_bot
  have hst23 : 0 < asymEntry (stProj 4 d') 2 3 := by
    rw [asymEntry_stProj_permuteAsymPairSpace, hσ2, hσ3]; exact hbot m2 hm2_bot
  have hcocycle := isStronglyTransitive_stProj d'
  have hst_bound12 : asymEntry (stProj 4 d') 1 2 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hcocycle 0 1 2, hcocycle 0 2 3]
  have hst_bound13 : asymEntry (stProj 4 d') 1 3 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hcocycle 0 1 3]
  have hst_bound23 : asymEntry (stProj 4 d') 2 3 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hcocycle 0 2 3]
  suffices 0 < asymEntry d' 0 3 by
    have heq : asymEntry d' 0 3 = asymEntry d top bot := by
      rw [asymEntry_permuteAsymPairSpace σ d 0 3, hσ0, hσ3]
    rwa [heq] at this
  by_contra hd03_le; push Not at hd03_le
  have hd30 : 0 ≤ asymEntry d' 3 0 := by rw [asymEntry_swap]; linarith
  by_cases hα34 : 0 < α34
  · have hd23_pos : 0 < asymEntry d' 2 3 := by linarith
    have hd20_pos : 0 < asymEntry d' 2 0 := htrans'.pos_of_pos_of_nonneg hd23_pos hd30
    have hd02_neg : asymEntry d' 0 2 < 0 := by rw [asymEntry_swap] at hd20_pos; linarith
    have hd12_pos : 0 < asymEntry d' 1 2 := by linarith
    have hd13_pos : 0 < asymEntry d' 1 3 := htrans'.pos_trans hd12_pos hd23_pos
    have hd10_pos : 0 < asymEntry d' 1 0 := htrans'.pos_trans hd12_pos hd20_pos
    have hd01_neg : asymEntry d' 0 1 < 0 := by rw [asymEntry_swap] at hd10_pos; linarith
    linarith
  · push Not at hα34
    have hd13_pos : 0 < asymEntry d' 1 3 := by linarith
    have hd10_pos : 0 < asymEntry d' 1 0 := htrans'.pos_of_pos_of_nonneg hd13_pos hd30
    have hd01_neg : asymEntry d' 0 1 < 0 := by rw [asymEntry_swap] at hd10_pos; linarith
    have hd12_neg : asymEntry d' 1 2 < 0 := by linarith
    have hd21_pos : 0 < asymEntry d' 2 1 := by rw [asymEntry_swap]; linarith
    have hd23_pos : 0 < asymEntry d' 2 3 := htrans'.pos_trans hd21_pos hd13_pos
    have hd20_pos : 0 < asymEntry d' 2 0 := htrans'.pos_trans hd21_pos hd10_pos
    have hd02_neg : asymEntry d' 0 2 < 0 := by rw [asymEntry_swap] at hd20_pos; linarith
    linarith

end Papers.arxiv_2204_13230
