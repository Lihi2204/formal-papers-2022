module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Jakob Moosbauer, "Flip
   Graphs for Matrix Multiplication", arXiv:2212.01175, https://arxiv.org/abs/2212.01175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2212_01175.Defs
public import Papers.arxiv_2212_01175.Reduction
public import Papers.arxiv_2212_01175.Symmetry

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# The Flip Graph and Weak Connectedness (Definition 8 and Theorem 9)

This module formalizes the flip graph on symmetry orbits and its weak connectedness from Section 3
of Manuel Kauers and Jakob Moosbauer, *"Flip Graphs for Matrix Multiplication"*
(`arXiv:2212.01175`).

## Main definitions

- `Papers.arxiv_2212_01175.SchemeOrbit`: orbits of `(n, m, p)`-matrix multiplication schemes
  under `symmetryGroup K n m p` (Definition 8).
- `Papers.arxiv_2212_01175.FlipEdge`, `Papers.arxiv_2212_01175.ReductionEdge`, and
  `Papers.arxiv_2212_01175.FlipGraphAdj`: the directed flip graph `G = (V, E₁ ∪ E₂)` on
  symmetry orbits (Definition 8, item 1).
- `Papers.arxiv_2212_01175.undirectedFlipGraph`: the underlying simple undirected flip graph
  obtained by replacing reductions by undirected edges.
- `Papers.arxiv_2212_01175.boundedFlipGraph` and `Papers.arxiv_2212_01175.flipGraphLevel`:
  the flip graph of rank at most `r` and the `r`-th level (Definition 8, items 2 and 3).

## Main results

- `Papers.arxiv_2212_01175.flipEdge_symm`, `Papers.arxiv_2212_01175.flipEdge_rank_eq`,
  `Papers.arxiv_2212_01175.reductionEdge_rank_lt`: basic structural properties of flip and
  reduction edges.
- `Papers.arxiv_2212_01175.flipGraph_weaklyConnected`: **Theorem 9**,
  proving that for every field `K` and all `n, m, p : ℕ`, the `(n, m, p)`-flip graph is weakly
  connected.
-/

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

public section

/-! ### Definition 8: The Flip Graph on Symmetry Orbits -/

section FlipGraphDef

variable (K : Type*) [Field K]

/-- Vertices of the `(n, m, p)`-flip graph: orbits of `(n, m, p)`-matrix multiplication schemes
under `symmetryGroup K n m p` (Definition 8 of `arXiv:2212.01175`). -/
abbrev SchemeOrbit (n m p : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (symmetryGroup K n m p) (MatrixMulScheme K n m p)

variable {K}

/-- Canonical projection sending a matrix multiplication scheme to its symmetry orbit. -/
def toSchemeOrbit {n m p : ℕ} (S : MatrixMulScheme K n m p) : SchemeOrbit K n m p :=
  Quotient.mk'' S

/-- Every symmetry orbit is represented by a matrix multiplication scheme. -/
theorem toSchemeOrbit_surjective {n m p : ℕ} :
    Function.Surjective (toSchemeOrbit (K := K) (n := n) (m := m) (p := p)) := by
  intro q
  exact Quotient.inductionOn' q fun S ↦ ⟨S, rfl⟩

/-- Two schemes map to the same orbit iff they differ by an element of `symmetryGroup K n m p`. -/
theorem toSchemeOrbit_eq_iff {n m p : ℕ} (S S' : MatrixMulScheme K n m p) :
    toSchemeOrbit S = toSchemeOrbit S' ↔ ∃ g : symmetryGroup K n m p, g • S' = S := by
  change Quotient.mk'' S = Quotient.mk'' S' ↔ _
  rw [Quotient.eq'']
  exact Iff.rfl

/-- Rank of an orbit of matrix multiplication schemes (well-defined since symmetries preserve
rank). -/
def SchemeOrbit.rank {n m p : ℕ} : SchemeOrbit K n m p → ℕ :=
  Quotient.lift MatrixMulScheme.rank fun _ S₂ h ↦ by
    rcases h with ⟨g, rfl⟩
    exact rank_smul g S₂

/-- The rank of `toSchemeOrbit S` equals `S.rank`. -/
@[simp]
theorem SchemeOrbit.rank_mk {n m p : ℕ} (S : MatrixMulScheme K n m p) :
    (toSchemeOrbit S).rank = S.rank := by
  rfl

/-- Reducibility of an orbit of matrix multiplication schemes (well-defined since symmetries
preserve reducibility). -/
def SchemeOrbit.IsReducible {n m p : ℕ} : SchemeOrbit K n m p → Prop :=
  Quotient.lift (Papers.arxiv_2212_01175.IsReducible (K := K)) fun _ S₂ h ↦ by
    rcases h with ⟨g, rfl⟩
    exact propext (isReducible_smul_iff g S₂)

/-- `toSchemeOrbit S` is reducible iff `S` is reducible. -/
@[simp]
theorem SchemeOrbit.isReducible_mk {n m p : ℕ} (S : MatrixMulScheme K n m p) :
    (toSchemeOrbit S).IsReducible ↔ Papers.arxiv_2212_01175.IsReducible S := by
  rfl

/-- Flip edge relation `E₁` on symmetry orbits (Definition 8 of `arXiv:2212.01175`):
`(u, v) ∈ E₁` if there are representatives `S ∈ u` and `S' ∈ v` such that `IsFlip S S'`. -/
def FlipEdge {n m p : ℕ} (u v : SchemeOrbit K n m p) : Prop :=
  ∃ S S' : MatrixMulScheme K n m p, toSchemeOrbit S = u ∧ toSchemeOrbit S' = v ∧ IsFlip S S'

/-- Reduction edge relation `E₂` on symmetry orbits (Definition 8 of `arXiv:2212.01175`):
`(u, v) ∈ E₂` if there are representatives `S ∈ u` and `S' ∈ v` such that `IsReduction S S'`. -/
def ReductionEdge {n m p : ℕ} (u v : SchemeOrbit K n m p) : Prop :=
  ∃ S S' : MatrixMulScheme K n m p, toSchemeOrbit S = u ∧ toSchemeOrbit S' = v ∧ IsReduction S S'

/-- Characterization of `FlipEdge` on orbit representatives. -/
theorem flipEdge_mk_iff {n m p : ℕ} (S S' : MatrixMulScheme K n m p) :
    FlipEdge (toSchemeOrbit S) (toSchemeOrbit S') ↔
      ∃ g : symmetryGroup K n m p, IsFlip S (g • S') := by
  constructor
  · rintro ⟨T, T', hT, hT', hflip⟩
    obtain ⟨g₁, rfl⟩ := (toSchemeOrbit_eq_iff T S).mp hT
    obtain ⟨g₂, rfl⟩ := (toSchemeOrbit_eq_iff T' S').mp hT'
    refine ⟨g₁⁻¹ * g₂, ?_⟩
    have h1 := (isFlip_smul_iff g₁⁻¹ (g₁ • S) (g₂ • S')).mpr hflip
    simpa [inv_mul_cancel_left, mul_smul] using h1
  · rintro ⟨g, hflip⟩
    exact ⟨S, g • S', rfl, (toSchemeOrbit_eq_iff (g • S') S').mpr ⟨g, rfl⟩, hflip⟩

/-- Characterization of `ReductionEdge` on orbit representatives. -/
theorem reductionEdge_mk_iff {n m p : ℕ} (S S' : MatrixMulScheme K n m p) :
    ReductionEdge (toSchemeOrbit S) (toSchemeOrbit S') ↔
      ∃ g : symmetryGroup K n m p, IsReduction S (g • S') := by
  constructor
  · rintro ⟨T, T', hT, hT', hred⟩
    obtain ⟨g₁, rfl⟩ := (toSchemeOrbit_eq_iff T S).mp hT
    obtain ⟨g₂, rfl⟩ := (toSchemeOrbit_eq_iff T' S').mp hT'
    refine ⟨g₁⁻¹ * g₂, ?_⟩
    have h1 := (isReduction_smul_iff g₁⁻¹ (g₁ • S) (g₂ • S')).mpr hred
    simpa [inv_mul_cancel_left, mul_smul] using h1
  · rintro ⟨g, hred⟩
    exact ⟨S, g • S', rfl, (toSchemeOrbit_eq_iff (g • S') S').mpr ⟨g, rfl⟩, hred⟩

/-- **Definition 8 (item 1)** of `arXiv:2212.01175`: directed adjacency relation `E₁ ∪ E₂` of the
`(n, m, p)`-flip graph on symmetry orbits (allowing flip self-loops). -/
def FlipGraphAdj {n m p : ℕ} (u v : SchemeOrbit K n m p) : Prop :=
  FlipEdge u v ∨ ReductionEdge u v

/-- Characterization of directed adjacency `FlipGraphAdj` as flip or reduction edges. -/
theorem flipGraphAdj_iff {n m p : ℕ} (u v : SchemeOrbit K n m p) :
    FlipGraphAdj u v ↔ FlipEdge u v ∨ ReductionEdge u v := by
  rfl

/-- Flip edges are symmetric (Section 3, lines 508–509 of `arXiv:2212.01175`). -/
theorem flipEdge_symm {n m p : ℕ} {u v : SchemeOrbit K n m p} (h : FlipEdge u v) :
    FlipEdge v u := by
  rcases h with ⟨S, S', rfl, rfl, hflip⟩
  exact ⟨S', S, rfl, rfl, isFlip_symm hflip⟩

/-- Flip edges stay within the same rank level (Section 3, line 507 of `arXiv:2212.01175`). -/
theorem flipEdge_rank_eq {n m p : ℕ} {u v : SchemeOrbit K n m p} (h : FlipEdge u v) :
    u.rank = v.rank := by
  rcases h with ⟨S, S', rfl, rfl, hflip⟩
  exact rank_eq_of_isFlip hflip

/-- Reduction edges strictly decrease rank (Section 3, lines 507–508 of `arXiv:2212.01175`). -/
theorem reductionEdge_rank_lt {n m p : ℕ} {u v : SchemeOrbit K n m p} (h : ReductionEdge u v) :
    v.rank < u.rank := by
  rcases h with ⟨S, S', rfl, rfl, hred⟩
  exact rank_lt_of_isReduction hred

/-- Every directed edge of the flip graph is rank-nonincreasing. -/
theorem flipGraphAdj_rank_le {n m p : ℕ} {u v : SchemeOrbit K n m p} (h : FlipGraphAdj u v) :
    v.rank ≤ u.rank := by
  rcases h with hf | hr
  · exact (flipEdge_rank_eq hf).ge
  · exact (reductionEdge_rank_lt hr).le

end FlipGraphDef

/-- Underlying simple undirected graph of the `(n, m, p)`-flip graph obtained by replacing
directed reductions with bidirectional edges (Definition 8 / Theorem 9 of `arXiv:2212.01175`). -/
def undirectedFlipGraph (K : Type*) [Field K] (n m p : ℕ) :
    SimpleGraph (SchemeOrbit K n m p) :=
  SimpleGraph.fromRel (FlipGraphAdj (K := K) (n := n) (m := m) (p := p))

/-- **Definition 8 (item 2)** of `arXiv:2212.01175`: the `(n, m, p)`-flip graph of rank at most
`r`, defined as the induced subgraph on orbits of rank at most `r`. -/
def boundedFlipGraph (K : Type*) [Field K] (n m p r : ℕ) :
    SimpleGraph { v : SchemeOrbit K n m p // v.rank ≤ r } :=
  (undirectedFlipGraph K n m p).induce { v : SchemeOrbit K n m p | v.rank ≤ r }

/-- **Definition 8 (item 3)** of `arXiv:2212.01175`: the `r`-th level of the `(n, m, p)`-flip
graph, consisting of all orbits of rank `r`. -/
def flipGraphLevel (K : Type*) [Field K] (n m p r : ℕ) : Set (SchemeOrbit K n m p) :=
  { v | v.rank = r }

section FlipGraphDefAPI

variable {K : Type*} [Field K]

/-- Adjacency characterization in `undirectedFlipGraph`. -/
theorem undirectedFlipGraph_adj_iff {n m p : ℕ} (u v : SchemeOrbit K n m p) :
    (undirectedFlipGraph K n m p).Adj u v ↔
      u ≠ v ∧ (FlipGraphAdj u v ∨ FlipGraphAdj v u) := by
  rfl

/-- Adjacency characterization in `boundedFlipGraph`. -/
theorem boundedFlipGraph_adj_iff {n m p r : ℕ}
    (u v : { v : SchemeOrbit K n m p // v.rank ≤ r }) :
    (boundedFlipGraph K n m p r).Adj u v ↔
      (undirectedFlipGraph K n m p).Adj u.1 v.1 := by
  rfl

/-- A reduction `IsReduction S S'` makes `toSchemeOrbit S` and `toSchemeOrbit S'` reachable in
`undirectedFlipGraph`. -/
theorem reachable_of_isReduction {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsReduction S S') :
    (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S) (toSchemeOrbit S') := by
  by_cases hEq : toSchemeOrbit S = toSchemeOrbit S'
  · rw [hEq]
  · exact SimpleGraph.Adj.reachable
      ⟨hEq, Or.inl (Or.inr ⟨S, S', rfl, rfl, h⟩)⟩

/-- A reverse reduction (split) also induces reachability in `undirectedFlipGraph`. -/
theorem reachable_of_isReduction_symm {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsReduction S S') :
    (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S') (toSchemeOrbit S) :=
  (reachable_of_isReduction h).symm

/-- A flip `IsFlip S S'` makes `toSchemeOrbit S` and `toSchemeOrbit S'` reachable in
`undirectedFlipGraph`. -/
theorem reachable_of_isFlip {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsFlip S S') :
    (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S) (toSchemeOrbit S') := by
  by_cases hEq : toSchemeOrbit S = toSchemeOrbit S'
  · rw [hEq]
  · exact SimpleGraph.Adj.reachable
      ⟨hEq, Or.inl (Or.inl ⟨S, S', rfl, rfl, h⟩)⟩

/-- Helper: a slot-`(1, 2)` reduction from a set of nonzero tensors implies slot-`(1, 2)`
reducibility. -/
private lemma isReducibleAB_of_isReductionAB {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {S S' : Finset (U ⊗[K] V ⊗[K] W)} (h0 : ∀ x ∈ S, x ≠ 0)
    (hred : IsReductionAB (K := K) S S') :
    IsReducibleAB (K := K) S := by
  classical
  rw [isReductionAB_iff] at hred
  rcases hred with ⟨I, hIS, t, htI, A, B, Γ, α, β, hfac, hA, hB, _⟩
  have ht_ne : A t ⊗ₜ[K] B t ⊗ₜ[K] Γ t ≠ 0 := (hfac t htI) ▸ h0 t (hIS htI)
  have hAt : A t ≠ 0 := (tmul3_ne_zero_iff.mp ht_ne).1
  rw [isReducibleAB_iff]
  refine ⟨I, hIS, ⟨t, htI⟩, fun x ↦ A x.1, fun x ↦ B x.1, fun x ↦ Γ x.1,
    fun x ↦ hfac x.1 x.2, ?_, ?_⟩
  · have hspan : Submodule.span K (Set.range (fun x : ↥I ↦ A x.1)) =
        Submodule.span K ({A t} : Set U) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        by_cases hxt : x.1 = t
        · dsimp only
          rw [hxt]
          exact Submodule.subset_span (Set.mem_singleton _)
        · have hx_er : x.1 ∈ I.erase t := Finset.mem_erase.mpr ⟨hxt, x.2⟩
          have hAx := hA x.1 hx_er
          have hα0 : α x.1 ≠ 0 := fun hzero ↦ by rw [hzero, zero_smul] at hAx; exact hAt hAx
          rw [SetLike.mem_coe, Submodule.mem_span_singleton]
          exact ⟨(α x.1)⁻¹, by rw [hAx, inv_smul_smul₀ hα0]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨⟨t, htI⟩, rfl⟩
    rw [hspan, finrank_span_singleton hAt]
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun x ↦ if x.1 = t then -1 else β x.1, ?_, ⟨t, htI⟩, by simp⟩
    rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x ↦ (if x = t then -1 else β x) • B x),
      ← Finset.add_sum_erase I (fun x ↦ (if x = t then -1 else β x) • B x) htI]
    simp only [↓reduceIte, neg_one_smul]
    have her : ∑ x ∈ I.erase t, (if x = t then (-1 : K) else β x) • B x =
        ∑ x ∈ I.erase t, β x • B x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_erase.mp hx).1]
    rw [her, ← hB, neg_add_cancel]

/-- Helper: linear equivalence maps preserve nonzeroness on a finset. -/
private lemma map_ne_zero_of_ne_zero {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {S : Finset M₁} (h0 : ∀ x ∈ S, x ≠ 0) (E : M₁ ≃ₗ[K] M₂) :
    ∀ y ∈ S.map E.toEquiv.toEmbedding, y ≠ 0 := by
  intro y hy hzero
  rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h0 x hx (E.injective (by simpa using hzero))

/-- Any scheme admitting a reduction is reducible. -/
theorem isReducible_of_isReduction {n m p : ℕ} {S S' : MatrixMulScheme K n m p}
    (h : IsReduction S S') : IsReducible S := by
  have h0 : ∀ x ∈ S.tensors, x ≠ 0 := fun x hx ↦ (S.rankOne_mem x hx).ne_zero K
  rw [isReduction_iff] at h
  rw [isReducible_iff]
  rcases h with h | h | h | h | h | h
  · exact Or.inl (isReducibleAB_of_isReductionAB h0 h)
  · exact Or.inr (Or.inl (isReducibleAB_of_isReductionAB (map_ne_zero_of_ne_zero h0 swapAB) h))
  · exact Or.inr (Or.inr (Or.inl
      (isReducibleAB_of_isReductionAB (map_ne_zero_of_ne_zero h0 swapBC) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (isReducibleAB_of_isReductionAB (map_ne_zero_of_ne_zero h0 rotRight) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (isReducibleAB_of_isReductionAB (map_ne_zero_of_ne_zero h0 rotLeft) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (isReducibleAB_of_isReductionAB (map_ne_zero_of_ne_zero h0 swapAC) h)))))

end FlipGraphDefAPI

/-! ### Theorem 9: Weak Connectedness of the Flip Graph -/

section WeakConnectedness

variable {K : Type*} [Field K]

/-- Set of nonzero entry coordinates `(i, j)` of a matrix `M`. -/
private noncomputable def matSupport {a b : ℕ} (M : Matrix (Fin a) (Fin b) K) :
    Finset (Fin a × Fin b) := by
  classical
  exact Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0

private lemma mem_matSupport {a b : ℕ} {M : Matrix (Fin a) (Fin b) K} {p : Fin a × Fin b} :
    p ∈ matSupport M ↔ M p.1 p.2 ≠ 0 := by
  classical
  unfold matSupport
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

private lemma matSupport_smul {a b : ℕ} {c : K} (hc : c ≠ 0) (M : Matrix (Fin a) (Fin b) K) :
    matSupport (c • M) = matSupport M := by
  ext p
  simp [mem_matSupport, hc]

private lemma matSupport_nonempty_iff {a b : ℕ} {M : Matrix (Fin a) (Fin b) K} :
    (matSupport M).Nonempty ↔ M ≠ 0 := by
  constructor
  · rintro ⟨⟨i, j⟩, hp⟩ h0
    rw [mem_matSupport, h0, Matrix.zero_apply] at hp
    exact hp rfl
  · intro hne
    by_contra hempty
    apply hne
    ext i j
    by_contra hij
    exact hempty ⟨(i, j), mem_matSupport.mpr hij⟩

private lemma matSupport_single {a b : ℕ} (i : Fin a) (j : Fin b) {c : K} (hc : c ≠ 0) :
    matSupport (Matrix.single i j c) = {(i, j)} := by
  ext ⟨u, v⟩
  simp only [mem_matSupport, Matrix.single_apply, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    by_contra hne
    have hne' : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ hne ⟨h1.symm, h2.symm⟩
    exact h (by simp [hne'])
  · rintro ⟨rfl, rfl⟩
    simpa using hc

private lemma matSupport_sub_single {a b : ℕ} (M : Matrix (Fin a) (Fin b) K)
    (i : Fin a) (j : Fin b) :
    matSupport (M - Matrix.single i j (M i j)) = (matSupport M).erase (i, j) := by
  ext ⟨u, v⟩
  simp only [mem_matSupport, Matrix.sub_apply, Matrix.single_apply, Finset.mem_erase]
  by_cases hu : i = u ∧ j = v
  · rcases hu with ⟨rfl, rfl⟩
    simp
  · have hne : ¬ (u = i ∧ v = j) := fun ⟨h1, h2⟩ ↦ hu ⟨h1.symm, h2.symm⟩
    simp [hu, hne]

private lemma eq_smul_single_of_matSupport_card_one {a b : ℕ} {M : Matrix (Fin a) (Fin b) K}
    (h1 : (matSupport M).card = 1) :
    ∃ (i : Fin a) (j : Fin b) (c : K), c ≠ 0 ∧ M = Matrix.single i j c := by
  rcases Finset.card_eq_one.mp h1 with ⟨⟨i, j⟩, hEq⟩
  have hMij : M i j ≠ 0 := mem_matSupport.mp (hEq.symm ▸ Finset.mem_singleton_self _)
  refine ⟨i, j, M i j, hMij, ?_⟩
  ext u v
  rw [Matrix.single_apply]
  by_cases huv : i = u ∧ j = v
  · rcases huv with ⟨rfl, rfl⟩; simp
  · simp only [huv, ↓reduceIte]
    by_contra hne
    have hmem : (u, v) ∈ matSupport M := mem_matSupport.mpr hne
    rw [hEq, Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact huv ⟨hmem.1.symm, hmem.2.symm⟩

private lemma exists_smul_ne_zero_of_tmul3_eq {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {a₁ a₂ : U} {b₁ b₂ : V} {c₁ c₂ : W}
    (h : a₁ ⊗ₜ[K] b₁ ⊗ₜ[K] c₁ = a₂ ⊗ₜ[K] b₂ ⊗ₜ[K] c₂) (h₁ : a₁ ⊗ₜ[K] b₁ ⊗ₜ[K] c₁ ≠ 0) :
    ∃ α β γ : K, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ a₂ = α • a₁ ∧ b₂ = β • b₁ ∧ c₂ = γ • c₁ := by
  obtain ⟨α, β, γ, hprod, ha, hb, hc⟩ := exists_smul_of_tmul3_eq h h₁
  have h1 : α * β * γ ≠ 0 := hprod.symm ▸ one_ne_zero
  exact ⟨α, β, γ, left_ne_zero_of_mul (left_ne_zero_of_mul h1),
    right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, ha, hb, hc⟩

/-- Well-defined support of the third (`Γ`) matrix factor of a rank-one tensor. -/
private noncomputable def tensorSupportC {n m p : ℕ}
    (t : MatrixMulTensorSpace K n m p) : Finset (Fin p × Fin n) := by
  classical
  exact if ht : IsRankOne K t then
    matSupport (IsRankOne.exists_tmul K ht).choose_spec.choose_spec.choose
  else ∅

private lemma tensorSupportC_tmul {n m p : ℕ}
    {A : Matrix (Fin n) (Fin m) K} {B : Matrix (Fin m) (Fin p) K} {Γ : Matrix (Fin p) (Fin n) K}
    (hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ ≠ 0) :
    tensorSupportC (A ⊗ₜ[K] B ⊗ₜ[K] Γ) = matSupport Γ := by
  classical
  have hr1 : IsRankOne K (A ⊗ₜ[K] B ⊗ₜ[K] Γ) := IsRankOne.of_tmul_ne_zero K hne
  unfold tensorSupportC
  simp only [hr1, ↓reduceDIte]
  have hEq := (IsRankOne.exists_tmul K hr1).choose_spec.choose_spec.choose_spec
  obtain ⟨_, _, c₃, _, _, hc₃, _, _, hΓ⟩ := exists_smul_ne_zero_of_tmul3_eq hEq hne
  rw [hΓ, matSupport_smul hc₃]

/-- Well-defined support of the second (`B`) matrix factor of a rank-one tensor. -/
private noncomputable def tensorSupportB {n m p : ℕ}
    (t : MatrixMulTensorSpace K n m p) : Finset (Fin m × Fin p) := by
  classical
  exact if ht : IsRankOne K t then
    matSupport (IsRankOne.exists_tmul K ht).choose_spec.choose
  else ∅

private lemma tensorSupportB_tmul {n m p : ℕ}
    {A : Matrix (Fin n) (Fin m) K} {B : Matrix (Fin m) (Fin p) K} {Γ : Matrix (Fin p) (Fin n) K}
    (hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ ≠ 0) :
    tensorSupportB (A ⊗ₜ[K] B ⊗ₜ[K] Γ) = matSupport B := by
  classical
  have hr1 : IsRankOne K (A ⊗ₜ[K] B ⊗ₜ[K] Γ) := IsRankOne.of_tmul_ne_zero K hne
  unfold tensorSupportB
  simp only [hr1, ↓reduceDIte]
  have hEq := (IsRankOne.exists_tmul K hr1).choose_spec.choose_spec.choose_spec
  obtain ⟨_, c₂, _, _, hc₂, _, _, hB, _⟩ := exists_smul_ne_zero_of_tmul3_eq hEq hne
  rw [hB, matSupport_smul hc₂]

/-- A rank-one tensor whose third factor is a single elementary basis matrix `E_{k, i}`. -/
private def HasSingleC {n m p : ℕ} (t : MatrixMulTensorSpace K n m p) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin m) (Fin p) K) (k : Fin p) (i : Fin n),
    t = A ⊗ₜ[K] B ⊗ₜ[K] Matrix.single k i (1 : K)

/-- A rank-one tensor whose second and third factors are elementary basis matrices. -/
private def HasSingleBC {n m p : ℕ} (t : MatrixMulTensorSpace K n m p) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin m) K) (j : Fin m) (k₁ k₂ : Fin p) (i : Fin n),
    t = A ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K)

private lemma hasSingleC_smul {n m p : ℕ} {t : MatrixMulTensorSpace K n m p} (c : K)
    (h : HasSingleC t) : HasSingleC (c • t) := by
  rcases h with ⟨A, B, k, i, rfl⟩
  refine ⟨c • A, B, k, i, ?_⟩
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']

private lemma hasSingleBC_smul {n m p : ℕ} {t : MatrixMulTensorSpace K n m p} (c : K)
    (h : HasSingleBC t) : HasSingleBC (c • t) := by
  rcases h with ⟨A, j, k₁, k₂, i, rfl⟩
  refine ⟨c • A, j, k₁, k₂, i, ?_⟩
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']

private lemma multisetCollapse_preserves_pred {X : Type*} [AddCommGroup X] [Module K X]
    {P : X → Prop} (hsmul : ∀ (c : K) (x : X), P x → P (c • x))
    {M : Multiset X} {S : Finset X} (hcol : MultisetCollapse (K := K) M S)
    (hM : ∀ x ∈ M, x = 0 ∨ P x) : ∀ x ∈ S, P x := by
  induction hcol with
  | of_finset S h0 =>
    intro x hx
    exact (hM x hx).resolve_left (h0 x hx)
  | drop_zero _ ih =>
    exact ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
  | @merge_dup a M S _ ih =>
    refine ih fun x hx ↦ ?_
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · rcases hM a (Multiset.mem_cons_self a _) with rfl | hPa
      · exact Or.inl (smul_zero _)
      · exact Or.inr (hsmul (2 : K) a hPa)
    · exact hM x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))

/-- Step 1 of Theorem 9: every scheme is reachable via reductions from an irreducible scheme. -/
private lemma exists_irreducible_reachable {n m p : ℕ} (S₀ : MatrixMulScheme K n m p) :
    ∃ S₁ : MatrixMulScheme K n m p,
      ¬ IsReducible S₁ ∧
      (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S₀) (toSchemeOrbit S₁) := by
  induction hrank : S₀.rank using Nat.strong_induction_on generalizing S₀ with
  | ind r ih =>
    by_cases hred : IsReducible S₀
    · obtain ⟨S', hRed, hlt⟩ := exists_isReduction_of_isReducible hred
      obtain ⟨S₁, hirr, hreach⟩ := ih S'.rank (hrank ▸ hlt) S' rfl
      exact ⟨S₁, hirr, (reachable_of_isReduction hRed).trans hreach⟩
    · exact ⟨S₀, hred, SimpleGraph.Reachable.refl _⟩

/-- In an irreducible scheme, no two distinct tensors have proportional `(A ⊗ B)` factors. -/
private lemma not_smul_ab_of_not_isReducible {n m p : ℕ} {S : MatrixMulScheme K n m p}
    (hirr : ¬ IsReducible S)
    {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
    {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K}
    (h1 : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S.tensors) (h2 : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S.tensors)
    (hne : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂) (c : K) :
    A₁ ⊗ₜ[K] B₁ ≠ c • (A₂ ⊗ₜ[K] B₂) := by
  classical
  intro hEq
  have h1ne : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ 0 := (S.rankOne_mem _ h1).ne_zero K
  have h2ne : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ≠ 0 := (S.rankOne_mem _ h2).ne_zero K
  have hAB1 : A₁ ⊗ₜ[K] B₁ ≠ 0 := (tmul_ne_zero_iff.mp h1ne).1
  have hEq' : A₁ ⊗ₜ[K] B₁ = (c • A₂) ⊗ₜ[K] B₂ := by
    rw [← TensorProduct.smul_tmul', hEq]
  obtain ⟨d, hd0, hA, hB⟩ := exists_smul_of_tmul_eq hEq' hAB1
  set t₁ := A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁
  set t₂ := A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂
  apply hirr
  rw [isReducible_iff]
  left
  rw [isReducibleAB_iff]
  refine ⟨{t₁, t₂}, ?_, ⟨t₁, by simp⟩,
    fun x ↦ if x.1 = t₁ then A₁ else A₂,
    fun x ↦ if x.1 = t₁ then B₁ else B₂,
    fun x ↦ if x.1 = t₁ then Γ₁ else Γ₂, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro x
    have hx := x.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · simp [h, t₁]
    · simp [h, Ne.symm hne, t₂]
  · have hA2ne : A₂ ≠ 0 := (tmul3_ne_zero_iff.mp h2ne).1
    have hspan : Submodule.span K (Set.range (fun x : ↥({t₁, t₂} : Finset _) ↦
        if x.1 = t₁ then A₁ else A₂)) = Submodule.span K ({A₂} : Set _) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        by_cases hx : x.1 = t₁
        · simp only [hx, ↓reduceIte, SetLike.mem_coe, Submodule.mem_span_singleton]
          exact ⟨d⁻¹ * c, by rw [mul_smul, hA, inv_smul_smul₀ hd0]⟩
        · simp only [hx, ↓reduceIte, SetLike.mem_coe]
          exact Submodule.subset_span (Set.mem_singleton _)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem : A₂ ∈ Set.range (fun x : ↥({t₁, t₂} : Finset _) ↦
            if x.1 = t₁ then A₁ else A₂) :=
          ⟨⟨t₂, by simp⟩, by simp [Ne.symm hne]⟩
        exact Submodule.subset_span hmem
    rw [hspan, finrank_span_singleton hA2ne]
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun x ↦ if x.1 = t₁ then d⁻¹ else -1, ?_, ⟨t₁, by simp⟩,
      by simp [inv_ne_zero hd0]⟩
    have hsum : ∑ x : ↥({t₁, t₂} : Finset _),
        (if x.1 = t₁ then d⁻¹ else -1) • (if x.1 = t₁ then B₁ else B₂) =
        d⁻¹ • B₁ + (-1 : K) • B₂ := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun x ↦
        (if x = t₁ then d⁻¹ else -1) • (if x = t₁ then B₁ else B₂)),
        Finset.sum_pair hne]
      simp [Ne.symm hne]
    rw [hsum, ← hB, neg_one_smul, add_neg_cancel]

/-- Step 2 of Theorem 9: starting from an irreducible scheme `S₁`, split third factors until every
tensor has `HasSingleC`. -/
private lemma exists_hasSingleC_reachable {n m p : ℕ} {S₁ : MatrixMulScheme K n m p}
    (hirr : ¬ IsReducible S₁) :
    ∃ S₂ : MatrixMulScheme K n m p,
      (∀ t ∈ S₂.tensors, HasSingleC t) ∧
      (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S₁) (toSchemeOrbit S₂) := by
  classical
  let Inv₂ : MatrixMulScheme K n m p → Prop := fun S ↦
    ∀ {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
      {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K},
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S.tensors → A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S.tensors →
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ →
      (∀ c : K, A₁ ⊗ₜ[K] B₁ ≠ c • (A₂ ⊗ₜ[K] B₂)) ∨ Disjoint (matSupport Γ₁) (matSupport Γ₂)
  let meas : MatrixMulScheme K n m p → ℕ := fun S ↦
    ∑ t ∈ S.tensors, ((tensorSupportC t).card - 1)
  have hInv1 : Inv₂ S₁ := fun h1 h2 hne ↦ Or.inl (not_smul_ab_of_not_isReducible hirr h1 h2 hne)
  suffices hmain : ∀ k : ℕ, ∀ S : MatrixMulScheme K n m p,
      meas S = k → Inv₂ S →
      ∃ S₂ : MatrixMulScheme K n m p,
        (∀ t ∈ S₂.tensors, HasSingleC t) ∧
        (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S) (toSchemeOrbit S₂) from
    hmain (meas S₁) S₁ rfl hInv1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hmeas hInv
    by_cases hm0 : k = 0
    · refine ⟨S, ?_, SimpleGraph.Reachable.refl _⟩
      intro t ht
      obtain ⟨hne, A, B, Γ, rfl⟩ := (isRankOne_iff K).mp (S.rankOne_mem t ht)
      have hterm0 : (tensorSupportC (A ⊗ₜ[K] B ⊗ₜ[K] Γ)).card - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp (hmeas.trans hm0) _ ht
      rw [tensorSupportC_tmul hne] at hterm0
      have hpos : 1 ≤ (matSupport Γ).card :=
        Finset.card_pos.mpr (matSupport_nonempty_iff.mpr (tmul3_ne_zero_iff.mp hne).2.2)
      have hcard1 : (matSupport Γ).card = 1 := by omega
      obtain ⟨k, i, c, hc0, rfl⟩ := eq_smul_single_of_matSupport_card_one hcard1
      refine ⟨c • A, B, k, i, ?_⟩
      have hsc : Matrix.single k i c = c • Matrix.single k i (1 : K) := by
        ext u v; simp [Matrix.single_apply]
      rw [hsc, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
    · have hex : ∃ t ∈ S.tensors, 2 ≤ (tensorSupportC t).card := by
        by_contra hall
        push Not at hall
        have hz : meas S = 0 := Finset.sum_eq_zero fun t ht ↦ by have := hall t ht; omega
        omega
      rcases hex with ⟨t, htS, hcard2⟩
      obtain ⟨hne, A, B, Γ, rfl⟩ := (isRankOne_iff K).mp (S.rankOne_mem t htS)
      rw [tensorSupportC_tmul hne] at hcard2
      rcases Finset.card_pos.mp (by omega : 0 < (matSupport Γ).card) with ⟨⟨k₀, i₀⟩, hki⟩
      have hΓki : Γ k₀ i₀ ≠ 0 := mem_matSupport.mp hki
      let Γ₁ : Matrix (Fin p) (Fin n) K := Matrix.single k₀ i₀ (Γ k₀ i₀)
      let Γ₂ : Matrix (Fin p) (Fin n) K := Γ - Γ₁
      have hadd : Γ₁ + Γ₂ = Γ := add_sub_cancel Γ₁ Γ
      have hsupp1 : matSupport Γ₁ = {(k₀, i₀)} := matSupport_single k₀ i₀ hΓki
      have hsupp2 : matSupport Γ₂ = (matSupport Γ).erase (k₀, i₀) := matSupport_sub_single Γ k₀ i₀
      have hΓ1_ne : Γ₁ ≠ 0 := matSupport_nonempty_iff.mp (by rw [hsupp1]; simp)
      have hΓ2_ne : Γ₂ ≠ 0 := by
        apply matSupport_nonempty_iff.mp
        rw [hsupp2, ← Finset.card_pos, Finset.card_erase_of_mem hki]
        omega
      have hAB := tmul3_ne_zero_iff.mp hne
      have h1ne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ≠ 0 := tmul3_ne_zero_iff.mpr ⟨hAB.1, hAB.2.1, hΓ1_ne⟩
      have h2ne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ≠ 0 := tmul3_ne_zero_iff.mpr ⟨hAB.1, hAB.2.1, hΓ2_ne⟩
      have hdisj12 : Disjoint (matSupport Γ₁) (matSupport Γ₂) := by
        rw [hsupp1, hsupp2, Finset.disjoint_singleton_left]
        exact Finset.notMem_erase _ _
      have hne12 : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ≠ A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ := by
        intro hEq
        have hs := congrArg tensorSupportC hEq
        rw [tensorSupportC_tmul h1ne, tensorSupportC_tmul h2ne] at hs
        have hmem1 : (k₀, i₀) ∈ matSupport Γ₁ := by rw [hsupp1]; simp
        rw [hs] at hmem1
        exact Finset.disjoint_left.mp hdisj12 (by rw [hsupp1]; simp) hmem1
      have h1not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)) := by
        intro hIn
        rw [Finset.mem_erase] at hIn
        rcases hInv (hadd.symm ▸ htS) hIn.2 hIn.1.symm with hAB' | hdisj
        · exact hAB' 1 (by simp)
        · exact Finset.disjoint_left.mp hdisj (hadd.symm ▸ hki) (by rw [hsupp1]; simp)
      have h2not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)) := by
        intro hIn
        rw [Finset.mem_erase] at hIn
        rcases hInv (hadd.symm ▸ htS) hIn.2 hIn.1.symm with hAB' | hdisj
        · exact hAB' 1 (by simp)
        · rcases matSupport_nonempty_iff.mpr hΓ2_ne with ⟨q, hq⟩
          have hqΓ : q ∈ matSupport Γ := (Finset.mem_erase.mp (hsupp2 ▸ hq)).2
          exact Finset.disjoint_left.mp hdisj (hadd.symm ▸ hqΓ) hq
      obtain ⟨S', hS'_tensors, hRed⟩ :=
        isReduction_of_splitC S (hadd.symm ▸ htS) h1ne h2ne hne12 h1not h2not
      -- Verify `Inv₂ S'`.
      have hInv' : Inv₂ S' := by
        intro A₁ A₂ B₁ B₂ Γ₁' Γ₂' hx hy hxy
        have hsub1 : matSupport Γ₁ ⊆ matSupport Γ := by
          rw [hsupp1, Finset.singleton_subset_iff]; exact hki
        have hsub2 : matSupport Γ₂ ⊆ matSupport Γ := by
          rw [hsupp2]; exact Finset.erase_subset _ _
        have hfrom_orig : ∀ {A' : Matrix (Fin n) (Fin m) K} {B' : Matrix (Fin m) (Fin p) K}
            {Γ' : Matrix (Fin p) (Fin n) K} {Γ₀ : Matrix (Fin p) (Fin n) K},
            A' ⊗ₜ[K] B' ⊗ₜ[K] Γ' ∈ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ) →
            A ⊗ₜ[K] B ⊗ₜ[K] Γ₀ ≠ 0 →
            matSupport Γ₀ ⊆ matSupport Γ →
            (∀ c : K, A ⊗ₜ[K] B ≠ c • (A' ⊗ₜ[K] B')) ∨
              Disjoint (matSupport Γ₀) (matSupport Γ') := by
          intro A' B' Γ' Γ₀ hmem' _ hsub
          rw [Finset.mem_erase] at hmem'
          rcases hInv htS hmem'.2 hmem'.1.symm with h | hd
          · exact Or.inl h
          · exact Or.inr (hd.mono_left hsub)
        have hfac_transfer : ∀ {X : Matrix (Fin n) (Fin m) K} {Y : Matrix (Fin m) (Fin p) K}
            {Z : Matrix (Fin p) (Fin n) K} {Γ₀ : Matrix (Fin p) (Fin n) K},
            X ⊗ₜ[K] Y ⊗ₜ[K] Z = A ⊗ₜ[K] B ⊗ₜ[K] Γ₀ → A ⊗ₜ[K] B ⊗ₜ[K] Γ₀ ≠ 0 →
            (∃ c : K, c ≠ 0 ∧ X ⊗ₜ[K] Y = c • (A ⊗ₜ[K] B)) ∧ matSupport Z = matSupport Γ₀ := by
          intro X Y Z Γ₀ hEq hne0
          obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hX, hY, hZ⟩ :=
            exists_smul_ne_zero_of_tmul3_eq hEq.symm hne0
          refine ⟨⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩, ?_⟩
          · rw [hX, hY, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
          · rw [hZ, matSupport_smul hc₃]
        rw [hS'_tensors, hadd] at hx hy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with hx1 | hx2 | hxS <;> rcases hy with hy1 | hy2 | hyS
        · exact absurd (hx1.trans hy1.symm) hxy
        · obtain ⟨_, hZ1⟩ := hfac_transfer hx1 h1ne
          obtain ⟨_, hZ2⟩ := hfac_transfer hy2 h2ne
          exact Or.inr (by rw [hZ1, hZ2]; exact hdisj12)
        · obtain ⟨⟨c₀, hc₀, hXY⟩, hZ⟩ := hfac_transfer hx1 h1ne
          rcases hfrom_orig hyS h1ne hsub1 with hAB' | hd
          · left; intro c hc
            apply hAB' (c₀⁻¹ * c)
            rw [mul_smul, ← hc, hXY, inv_smul_smul₀ hc₀]
          · exact Or.inr (hZ ▸ hd)
        · obtain ⟨_, hZ1⟩ := hfac_transfer hx2 h2ne
          obtain ⟨_, hZ2⟩ := hfac_transfer hy1 h1ne
          exact Or.inr (by rw [hZ1, hZ2]; exact hdisj12.symm)
        · exact absurd (hx2.trans hy2.symm) hxy
        · obtain ⟨⟨c₀, hc₀, hXY⟩, hZ⟩ := hfac_transfer hx2 h2ne
          rcases hfrom_orig hyS h2ne hsub2 with hAB' | hd
          · left; intro c hc
            apply hAB' (c₀⁻¹ * c)
            rw [mul_smul, ← hc, hXY, inv_smul_smul₀ hc₀]
          · exact Or.inr (hZ ▸ hd)
        · obtain ⟨⟨c₀, hc₀, hXY⟩, hZ⟩ := hfac_transfer hy1 h1ne
          rcases hfrom_orig hxS h1ne hsub1 with hAB' | hd
          · left; intro c hc
            apply hAB' (c₀⁻¹ * c⁻¹)
            have hc0 : c ≠ 0 := fun h0 ↦ by
              rw [h0, zero_smul] at hc
              exact (tmul_ne_zero_iff.mp
                ((S.rankOne_mem _ (Finset.mem_of_mem_erase hxS)).ne_zero K)).1 hc
            rw [mul_smul, hc, inv_smul_smul₀ hc0, hXY, inv_smul_smul₀ hc₀]
          · exact Or.inr (hZ ▸ hd.symm)
        · obtain ⟨⟨c₀, hc₀, hXY⟩, hZ⟩ := hfac_transfer hy2 h2ne
          rcases hfrom_orig hxS h2ne hsub2 with hAB' | hd
          · left; intro c hc
            apply hAB' (c₀⁻¹ * c⁻¹)
            have hc0 : c ≠ 0 := fun h0 ↦ by
              rw [h0, zero_smul] at hc
              exact (tmul_ne_zero_iff.mp
                ((S.rankOne_mem _ (Finset.mem_of_mem_erase hxS)).ne_zero K)).1 hc
            rw [mul_smul, hc, inv_smul_smul₀ hc0, hXY, inv_smul_smul₀ hc₀]
          · exact Or.inr (hZ ▸ hd.symm)
        · exact hInv (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) hxy
      -- Verify measure strictly decreases.
      have hmeas_lt : meas S' < k := by
        dsimp only [meas]
        rw [hS'_tensors, hadd]
        have h1not' : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ∉
            insert (A ⊗ₜ[K] B ⊗ₜ[K] Γ₂) (S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ)) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne12, hadd ▸ h1not⟩
        have h2not' : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ) := hadd ▸ h2not
        rw [Finset.sum_insert h1not', Finset.sum_insert h2not', tensorSupportC_tmul h1ne,
          tensorSupportC_tmul h2ne, hsupp1, hsupp2, Finset.card_singleton,
          Finset.card_erase_of_mem hki]
        have horig := Finset.add_sum_erase S.tensors (fun x ↦ (tensorSupportC x).card - 1) htS
        rw [tensorSupportC_tmul hne] at horig
        have hk : (matSupport Γ).card - 1 +
            ∑ x ∈ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ), ((tensorSupportC x).card - 1) = k :=
          horig.trans hmeas
        rw [← hk, Nat.sub_self, zero_add]
        exact Nat.add_lt_add_right (Nat.sub_lt (by omega) Nat.one_pos) _
      obtain ⟨S₂, hS₂, hreach⟩ := ih (meas S') hmeas_lt S' rfl hInv'
      exact ⟨S₂, hS₂, (reachable_of_isReduction_symm hRed).trans hreach⟩

/-- Step 3 of Theorem 9: starting from `S₂` (all `HasSingleC`), apply 2-element `(A, Γ)`
reductions until all distinct tensors have non-proportional `A ⊗ Γ` factors while preserving
`HasSingleC`. -/
private lemma exists_hasSingleC_indepAG_reachable {n m p : ℕ} {S₂ : MatrixMulScheme K n m p}
    (hC : ∀ t ∈ S₂.tensors, HasSingleC t) :
    ∃ S₃ : MatrixMulScheme K n m p,
      (∀ t ∈ S₃.tensors, HasSingleC t) ∧
      (∀ {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
        {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K},
        A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S₃.tensors → A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S₃.tensors →
        A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ →
        ∀ c : K, A₁ ⊗ₜ[K] Γ₁ ≠ c • (A₂ ⊗ₜ[K] Γ₂)) ∧
      (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S₂) (toSchemeOrbit S₃) := by
  classical
  induction hrank : S₂.rank using Nat.strong_induction_on generalizing S₂ with
  | ind r ih =>
    by_cases hpair : ∃ (A₁ A₂ : Matrix (Fin n) (Fin m) K) (B₁ B₂ : Matrix (Fin m) (Fin p) K)
        (Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K) (c : K),
        A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S₂.tensors ∧ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S₂.tensors ∧
        A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∧
        A₁ ⊗ₜ[K] Γ₁ = c • (A₂ ⊗ₜ[K] Γ₂)
    · rcases hpair with ⟨A₁, A₂, B₁, B₂, Γ₁, Γ₂, c, h1, h2, hne, hAG⟩
      rcases hC _ h1 with ⟨A₁', B₁', k₁, i₁, ht1⟩
      rcases hC _ h2 with ⟨A₂', B₂', k₂, i₂, ht2⟩
      have h1ne : A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ 0 := (S₂.rankOne_mem _ h1).ne_zero K
      have h2ne : A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ≠ 0 := (S₂.rankOne_mem _ h2).ne_zero K
      obtain ⟨c₁, _, c₃, hc₁, _, hc₃, hA1', _, hΓ1'⟩ :=
        exists_smul_ne_zero_of_tmul3_eq ht1.symm (ht1 ▸ h1ne)
      obtain ⟨d₁, _, d₃, hd₁, _, hd₃, hA2', _, hΓ2'⟩ :=
        exists_smul_ne_zero_of_tmul3_eq ht2.symm (ht2 ▸ h2ne)
      have hAG1ne : A₁ ⊗ₜ[K] Γ₁ ≠ 0 :=
        tmul_ne_zero_iff.mpr ⟨(tmul3_ne_zero_iff.mp h1ne).1, (tmul3_ne_zero_iff.mp h1ne).2.2⟩
      have hAG' : A₁ ⊗ₜ[K] Γ₁ = (c • A₂) ⊗ₜ[K] Γ₂ := by rw [← TensorProduct.smul_tmul', hAG]
      obtain ⟨e, he0, hA12, hΓ21⟩ := exists_smul_of_tmul_eq hAG' hAG1ne
      have hΓeq : Matrix.single k₂ i₂ (1 : K) =
          (d₃⁻¹ * (e⁻¹ * c₃)) • Matrix.single k₁ i₁ (1 : K) := by
        rw [← inv_smul_smul₀ hd₃ (Matrix.single k₂ i₂ (1 : K)), ← hΓ2', hΓ21, hΓ1', smul_smul,
          smul_smul, mul_assoc]
      have hki : k₂ = k₁ ∧ i₂ = i₁ := by
        have hv := congrArg (fun M : Matrix (Fin p) (Fin n) K ↦ M k₂ i₂) hΓeq
        simp only [Matrix.single_apply, Matrix.smul_apply, and_self, ↓reduceIte, smul_eq_mul] at hv
        by_contra hneki
        have : ¬ (k₁ = k₂ ∧ i₁ = i₂) := fun ⟨hk, hi⟩ ↦ hneki ⟨hk.symm, hi.symm⟩
        simp [this] at hv
      rcases hki with ⟨rfl, rfl⟩
      have hA2'eq : A₂' = ((d₁⁻¹ * (c⁻¹ * e) * c₁) • A₁') := by
        have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hAG; exact hAG1ne hAG
        have hA2_1 : A₂ = (c⁻¹ * e) • A₁ := by
          rw [mul_smul, ← hA12, inv_smul_smul₀ hc0]
        rw [← inv_smul_smul₀ hd₁ A₂', ← hA2', hA2_1, hA1', smul_smul, smul_smul, mul_assoc]
      let α : K := d₁⁻¹ * (c⁻¹ * e) * c₁
      set t₁ := A₁' ⊗ₜ[K] B₁' ⊗ₜ[K] Matrix.single k₂ i₂ (1 : K)
      set t₂ := A₂' ⊗ₜ[K] B₂' ⊗ₜ[K] Matrix.single k₂ i₂ (1 : K)
      have ht1S : t₁ ∈ S₂.tensors := ht1 ▸ h1
      have ht2S : t₂ ∈ S₂.tensors := ht2 ▸ h2
      have ht12 : t₁ ≠ t₂ := ht1 ▸ ht2 ▸ hne
      -- Apply MultisetCollapse to `(S₂ \ {t₁, t₂}) + {A₁' ⊗ (B₁' + α • B₂') ⊗ E_{k₂,i₂}}`.
      let E := swapBC (K := K) (U := Matrix (Fin n) (Fin m) K)
        (V := Matrix (Fin m) (Fin p) K) (W := Matrix (Fin p) (Fin n) K)
      let tnew : MatrixMulTensorSpace K n m p :=
        A₁' ⊗ₜ[K] (B₁' + α • B₂') ⊗ₜ[K] Matrix.single k₂ i₂ (1 : K)
      let M : Multiset (MatrixMulTensorSpace K n m p) :=
        (S₂.tensors \ {t₁, t₂}).val + {tnew}
      obtain ⟨T', hcol⟩ := exists_multisetCollapse (K := K) M
      have htnew_sum : tnew = t₁ + t₂ := by
        simp only [tnew, t₁, t₂, hA2'eq, TensorProduct.tmul_add, TensorProduct.add_tmul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', α]
      have hM_sum : M.sum = matrixMulTensor K n m p := by
        rw [Multiset.sum_add, Multiset.sum_singleton, htnew_sum,
          show (S₂.tensors \ {t₁, t₂}).val.sum = ∑ x ∈ S₂.tensors \ {t₁, t₂}, x from by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id']]
        have hsub : ({t₁, t₂} : Finset _) ⊆ S₂.tensors := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hs := Finset.sum_sdiff hsub (f := fun x ↦ x)
        rw [Finset.sum_pair ht12] at hs
        exact hs.trans S₂.sum_eq
      have hT'_r1 : ∀ x ∈ T', IsRankOne K x := by
        refine hcol.isRankOne_of_mem fun x hx ↦ ?_
        rw [Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (S₂.rankOne_mem x (Finset.sdiff_subset hx))
        · by_cases h0 : tnew = 0
          · exact Or.inl h0
          · exact Or.inr (IsRankOne.of_tmul_ne_zero K h0)
      have hT'_C : ∀ x ∈ T', HasSingleC x := by
        refine multisetCollapse_preserves_pred
          (fun c x hx ↦ hasSingleC_smul c hx) hcol fun x hx ↦ ?_
        rw [Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hC x (Finset.sdiff_subset hx))
        · exact Or.inr ⟨A₁', B₁' + α • B₂', k₂, i₂, rfl⟩
      let S' : MatrixMulScheme K n m p :=
        { tensors := T'
          rankOne_mem := hT'_r1
          sum_eq := hcol.sum_eq.trans hM_sum }
      -- Verify `IsReduction S₂ S'` via the `swapBC` branch.
      have hRed : IsReduction S₂ S' := by
        rw [isReduction_iff]
        right; right; left
        rw [isReductionAB_iff]
        let I := ({t₁, t₂} : Finset _).map E.toEquiv.toEmbedding
        have hsub : ({t₁, t₂} : Finset _) ⊆ S₂.tensors := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hE12 : E t₁ ≠ E t₂ := fun h ↦ ht12 (E.injective h)
        have hI_eq : I = {E t₁, E t₂} := by simp [I]
        have hI_er : I.erase (E t₂) = {E t₁} := by
          rw [hI_eq]
          ext y
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, h'⟩ ↦ h'.resolve_right h, fun hy ↦ ⟨hy ▸ hE12, Or.inl hy⟩⟩
        refine ⟨I, Finset.map_subset_map.mpr hsub, E t₂, by rw [hI_eq]; simp,
          fun y ↦ if y = E t₁ then A₁' else A₂',
          fun _ ↦ Matrix.single k₂ i₂ (1 : K),
          fun y ↦ if y = E t₁ then B₁' else B₂',
          fun _ ↦ α, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp only [↓reduceIte]
            exact swapBC_tmul A₁' B₁' (Matrix.single k₂ i₂ (1 : K))
          · simp only [Ne.symm hE12, ↓reduceIte]
            exact swapBC_tmul A₂' B₂' (Matrix.single k₂ i₂ (1 : K))
        · intro y hy
          rw [hI_er, Finset.mem_singleton] at hy
          subst hy
          simp [Ne.symm hE12, hA2'eq, α]
        · rw [hI_er, Finset.sum_singleton, one_smul]
        · have hsdiff : ((S₂.tensors.map E.toEquiv.toEmbedding) \ I).val =
              (S₂.tensors \ {t₁, t₂}).val.map E := by
            have h1 : (S₂.tensors.map E.toEquiv.toEmbedding) \ I =
                (S₂.tensors \ {t₁, t₂}).map E.toEquiv.toEmbedding := by
              ext y
              simp only [I, Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding,
                LinearEquiv.coe_toEquiv]
              constructor
              · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
                exact ⟨x, ⟨hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
              · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
                exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hEq⟩ ↦ hnot (E.injective hEq ▸ hz)⟩
            rw [h1]; rfl
          rw [hsdiff, hI_er, Finset.singleton_val, Multiset.map_singleton]
          simp only [↓reduceIte, mul_one, Ne.symm hE12]
          have hEtnew : A₁' ⊗ₜ[K] Matrix.single k₂ i₂ (1 : K) ⊗ₜ[K] (B₁' + α • B₂') = E tnew :=
            (swapBC_tmul A₁' (B₁' + α • B₂') (Matrix.single k₂ i₂ (1 : K))).symm
          rw [hEtnew, ← Multiset.map_singleton E tnew, ← Multiset.map_add]
          exact hcol.map E
      have hlt : S'.rank < S₂.rank := rank_lt_of_isReduction hRed
      obtain ⟨S₃, hS₃_C, hS₃_AG, hreach⟩ := ih S'.rank (hrank ▸ hlt) hT'_C rfl
      exact ⟨S₃, hS₃_C, hS₃_AG, (reachable_of_isReduction hRed).trans hreach⟩
    · refine ⟨S₂, hC, ?_, SimpleGraph.Reachable.refl _⟩
      intro A₁ A₂ B₁ B₂ Γ₁ Γ₂ h1 h2 hne c hc
      exact hpair ⟨A₁, A₂, B₁, B₂, Γ₁, Γ₂, c, h1, h2, hne, hc⟩

/-- Step 4 of Theorem 9: starting from `S₃` (all `HasSingleC` and pairwise non-proportional
`A ⊗ Γ`), split second factors until every tensor has `HasSingleBC`. -/
private lemma exists_hasSingleBC_reachable {n m p : ℕ} {S₃ : MatrixMulScheme K n m p}
    (hC : ∀ t ∈ S₃.tensors, HasSingleC t)
    (hAG : ∀ {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
      {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K},
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S₃.tensors → A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S₃.tensors →
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ →
      ∀ c : K, A₁ ⊗ₜ[K] Γ₁ ≠ c • (A₂ ⊗ₜ[K] Γ₂)) :
    ∃ S₄ : MatrixMulScheme K n m p,
      (∀ t ∈ S₄.tensors, HasSingleBC t) ∧
      (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S₃) (toSchemeOrbit S₄) := by
  classical
  let Inv₄ : MatrixMulScheme K n m p → Prop := fun S ↦
    (∀ t ∈ S.tensors, HasSingleC t) ∧
    ∀ {A₁ A₂ : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
      {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K},
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ∈ S.tensors → A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ ∈ S.tensors →
      A₁ ⊗ₜ[K] B₁ ⊗ₜ[K] Γ₁ ≠ A₂ ⊗ₜ[K] B₂ ⊗ₜ[K] Γ₂ →
      (∀ c : K, A₁ ⊗ₜ[K] Γ₁ ≠ c • (A₂ ⊗ₜ[K] Γ₂)) ∨ Disjoint (matSupport B₁) (matSupport B₂)
  let meas : MatrixMulScheme K n m p → ℕ := fun S ↦
    ∑ t ∈ S.tensors, ((tensorSupportB t).card - 1)
  have hInv3 : Inv₄ S₃ := ⟨hC, fun h1 h2 hne ↦ Or.inl (hAG h1 h2 hne)⟩
  suffices hmain : ∀ k : ℕ, ∀ S : MatrixMulScheme K n m p,
      meas S = k → Inv₄ S →
      ∃ S₄ : MatrixMulScheme K n m p,
        (∀ t ∈ S₄.tensors, HasSingleBC t) ∧
        (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S) (toSchemeOrbit S₄) from
    hmain (meas S₃) S₃ rfl hInv3
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hmeas hInv
    by_cases hm0 : k = 0
    · refine ⟨S, ?_, SimpleGraph.Reachable.refl _⟩
      intro t ht
      rcases hInv.1 t ht with ⟨A, B, k₂, i, rfl⟩
      have hne : A ⊗ₜ[K] B ⊗ₜ[K] Matrix.single k₂ i (1 : K) ≠ 0 := (S.rankOne_mem _ ht).ne_zero K
      have hterm0 : (tensorSupportB (A ⊗ₜ[K] B ⊗ₜ[K] Matrix.single k₂ i (1 : K))).card - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp (hmeas.trans hm0) _ ht
      rw [tensorSupportB_tmul hne] at hterm0
      have hpos : 1 ≤ (matSupport B).card :=
        Finset.card_pos.mpr (matSupport_nonempty_iff.mpr (tmul3_ne_zero_iff.mp hne).2.1)
      have hcard1 : (matSupport B).card = 1 := by omega
      obtain ⟨j, k₁, c, hc0, rfl⟩ := eq_smul_single_of_matSupport_card_one hcard1
      refine ⟨c • A, j, k₁, k₂, i, ?_⟩
      have hsc : Matrix.single j k₁ c = c • Matrix.single j k₁ (1 : K) := by
        ext u v; simp [Matrix.single_apply]
      rw [hsc, ← TensorProduct.smul_tmul]
    · have hex : ∃ t ∈ S.tensors, 2 ≤ (tensorSupportB t).card := by
        by_contra hall
        push Not at hall
        have hz : meas S = 0 := Finset.sum_eq_zero fun t ht ↦ by have := hall t ht; omega
        omega
      rcases hex with ⟨t, htS, hcard2⟩
      rcases hInv.1 t htS with ⟨A, B, k₂, i, rfl⟩
      set Γ := Matrix.single k₂ i (1 : K)
      have hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ ≠ 0 := (S.rankOne_mem _ htS).ne_zero K
      rw [tensorSupportB_tmul hne] at hcard2
      rcases Finset.card_pos.mp (by omega : 0 < (matSupport B).card) with ⟨⟨j₀, k₀⟩, hjk⟩
      have hBjk : B j₀ k₀ ≠ 0 := mem_matSupport.mp hjk
      let B₁ : Matrix (Fin m) (Fin p) K := Matrix.single j₀ k₀ (B j₀ k₀)
      let B₂ : Matrix (Fin m) (Fin p) K := B - B₁
      have hadd : B₁ + B₂ = B := add_sub_cancel B₁ B
      have hsupp1 : matSupport B₁ = {(j₀, k₀)} := matSupport_single j₀ k₀ hBjk
      have hsupp2 : matSupport B₂ = (matSupport B).erase (j₀, k₀) := matSupport_sub_single B j₀ k₀
      have hB1_ne : B₁ ≠ 0 := matSupport_nonempty_iff.mp (by rw [hsupp1]; simp)
      have hB2_ne : B₂ ≠ 0 := by
        apply matSupport_nonempty_iff.mp
        rw [hsupp2, ← Finset.card_pos, Finset.card_erase_of_mem hjk]
        omega
      have hAG' := tmul3_ne_zero_iff.mp hne
      have h1ne : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ≠ 0 := tmul3_ne_zero_iff.mpr ⟨hAG'.1, hB1_ne, hAG'.2.2⟩
      have h2ne : A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ ≠ 0 := tmul3_ne_zero_iff.mpr ⟨hAG'.1, hB2_ne, hAG'.2.2⟩
      have hdisj12 : Disjoint (matSupport B₁) (matSupport B₂) := by
        rw [hsupp1, hsupp2, Finset.disjoint_singleton_left]
        exact Finset.notMem_erase _ _
      have hne12 : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ≠ A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ := by
        intro hEq
        have hs := congrArg tensorSupportB hEq
        rw [tensorSupportB_tmul h1ne, tensorSupportB_tmul h2ne] at hs
        have hmem1 : (j₀, k₀) ∈ matSupport B₁ := by rw [hsupp1]; simp
        rw [hs] at hmem1
        exact Finset.disjoint_left.mp hdisj12 (by rw [hsupp1]; simp) hmem1
      have h1not : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ∉ S.tensors.erase (A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ) := by
        intro hIn
        rw [Finset.mem_erase] at hIn
        rcases hInv.2 (hadd.symm ▸ htS) hIn.2 hIn.1.symm with hAG'' | hdisj
        · exact hAG'' 1 (by simp)
        · exact Finset.disjoint_left.mp hdisj (hadd.symm ▸ hjk) (by rw [hsupp1]; simp)
      have h2not : A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ ∉ S.tensors.erase (A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ) := by
        intro hIn
        rw [Finset.mem_erase] at hIn
        rcases hInv.2 (hadd.symm ▸ htS) hIn.2 hIn.1.symm with hAG'' | hdisj
        · exact hAG'' 1 (by simp)
        · rcases matSupport_nonempty_iff.mpr hB2_ne with ⟨q, hq⟩
          have hqB : q ∈ matSupport B := (Finset.mem_erase.mp (hsupp2 ▸ hq)).2
          exact Finset.disjoint_left.mp hdisj (hadd.symm ▸ hqB) hq
      obtain ⟨S', hS'_tensors, hRed⟩ :=
        isReduction_of_splitB S (hadd.symm ▸ htS) h1ne h2ne hne12 h1not h2not
      have hInv' : Inv₄ S' := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [hS'_tensors, hadd] at hx
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨A, B₁, k₂, i, rfl⟩
          · exact ⟨A, B₂, k₂, i, rfl⟩
          · exact hInv.1 x (Finset.mem_of_mem_erase hx)
        · intro A₁ A₂ B₁' B₂' Γ₁ Γ₂ hx hy hxy
          have hsub1 : matSupport B₁ ⊆ matSupport B := by
            rw [hsupp1, Finset.singleton_subset_iff]; exact hjk
          have hsub2 : matSupport B₂ ⊆ matSupport B := by
            rw [hsupp2]; exact Finset.erase_subset _ _
          have hfrom_orig : ∀ {A' : Matrix (Fin n) (Fin m) K} {B' : Matrix (Fin m) (Fin p) K}
              {Γ' : Matrix (Fin p) (Fin n) K} {B₀ : Matrix (Fin m) (Fin p) K},
              A' ⊗ₜ[K] B' ⊗ₜ[K] Γ' ∈ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ) →
              matSupport B₀ ⊆ matSupport B →
              (∀ c : K, A ⊗ₜ[K] Γ ≠ c • (A' ⊗ₜ[K] Γ')) ∨
                Disjoint (matSupport B₀) (matSupport B') := by
            intro A' B' Γ' B₀ hmem' hsub
            rw [Finset.mem_erase] at hmem'
            rcases hInv.2 htS hmem'.2 hmem'.1.symm with h | hd
            · exact Or.inl h
            · exact Or.inr (hd.mono_left hsub)
          have hfac_transfer : ∀ {X : Matrix (Fin n) (Fin m) K} {Y : Matrix (Fin m) (Fin p) K}
              {Z : Matrix (Fin p) (Fin n) K} {B₀ : Matrix (Fin m) (Fin p) K},
              X ⊗ₜ[K] Y ⊗ₜ[K] Z = A ⊗ₜ[K] B₀ ⊗ₜ[K] Γ → A ⊗ₜ[K] B₀ ⊗ₜ[K] Γ ≠ 0 →
              (∃ c : K, c ≠ 0 ∧ X ⊗ₜ[K] Z = c • (A ⊗ₜ[K] Γ)) ∧ matSupport Y = matSupport B₀ := by
            intro X Y Z B₀ hEq hne0
            obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hX, hY, hZ⟩ :=
              exists_smul_ne_zero_of_tmul3_eq hEq.symm hne0
            refine ⟨⟨c₁ * c₃, mul_ne_zero hc₁ hc₃, ?_⟩, ?_⟩
            · rw [hX, hZ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
            · rw [hY, matSupport_smul hc₂]
          rw [hS'_tensors, hadd] at hx hy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with hx1 | hx2 | hxS <;> rcases hy with hy1 | hy2 | hyS
          · exact absurd (hx1.trans hy1.symm) hxy
          · obtain ⟨_, hY1⟩ := hfac_transfer hx1 h1ne
            obtain ⟨_, hY2⟩ := hfac_transfer hy2 h2ne
            exact Or.inr (by rw [hY1, hY2]; exact hdisj12)
          · obtain ⟨⟨c₀, hc₀, hXZ⟩, hY⟩ := hfac_transfer hx1 h1ne
            rcases hfrom_orig hyS hsub1 with hAG'' | hd
            · left; intro c hc
              apply hAG'' (c₀⁻¹ * c)
              rw [mul_smul, ← hc, hXZ, inv_smul_smul₀ hc₀]
            · exact Or.inr (hY ▸ hd)
          · obtain ⟨_, hY1⟩ := hfac_transfer hx2 h2ne
            obtain ⟨_, hY2⟩ := hfac_transfer hy1 h1ne
            exact Or.inr (by rw [hY1, hY2]; exact hdisj12.symm)
          · exact absurd (hx2.trans hy2.symm) hxy
          · obtain ⟨⟨c₀, hc₀, hXZ⟩, hY⟩ := hfac_transfer hx2 h2ne
            rcases hfrom_orig hyS hsub2 with hAG'' | hd
            · left; intro c hc
              apply hAG'' (c₀⁻¹ * c)
              rw [mul_smul, ← hc, hXZ, inv_smul_smul₀ hc₀]
            · exact Or.inr (hY ▸ hd)
          · obtain ⟨⟨c₀, hc₀, hXZ⟩, hY⟩ := hfac_transfer hy1 h1ne
            rcases hfrom_orig hxS hsub1 with hAG'' | hd
            · left; intro c hc
              apply hAG'' (c₀⁻¹ * c⁻¹)
              have hc0 : c ≠ 0 := fun h0 ↦ by
                rw [h0, zero_smul] at hc
                have hxne := (S.rankOne_mem _ (Finset.mem_of_mem_erase hxS)).ne_zero K
                have h3 := tmul3_ne_zero_iff.mp hxne
                exact tmul_ne_zero_iff.mpr ⟨h3.1, h3.2.2⟩ hc
              rw [mul_smul, hc, inv_smul_smul₀ hc0, hXZ, inv_smul_smul₀ hc₀]
            · exact Or.inr (hY ▸ hd.symm)
          · obtain ⟨⟨c₀, hc₀, hXZ⟩, hY⟩ := hfac_transfer hy2 h2ne
            rcases hfrom_orig hxS hsub2 with hAG'' | hd
            · left; intro c hc
              apply hAG'' (c₀⁻¹ * c⁻¹)
              have hc0 : c ≠ 0 := fun h0 ↦ by
                rw [h0, zero_smul] at hc
                have hxne := (S.rankOne_mem _ (Finset.mem_of_mem_erase hxS)).ne_zero K
                have h3 := tmul3_ne_zero_iff.mp hxne
                exact tmul_ne_zero_iff.mpr ⟨h3.1, h3.2.2⟩ hc
              rw [mul_smul, hc, inv_smul_smul₀ hc0, hXZ, inv_smul_smul₀ hc₀]
            · exact Or.inr (hY ▸ hd.symm)
          · exact hInv.2 (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) hxy
      have hmeas_lt : meas S' < k := by
        dsimp only [meas]
        rw [hS'_tensors, hadd]
        have h1not' : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ∉
            insert (A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ) (S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ)) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne12, hadd ▸ h1not⟩
        have h2not' : A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ) := hadd ▸ h2not
        rw [Finset.sum_insert h1not', Finset.sum_insert h2not', tensorSupportB_tmul h1ne,
          tensorSupportB_tmul h2ne, hsupp1, hsupp2, Finset.card_singleton,
          Finset.card_erase_of_mem hjk]
        have horig := Finset.add_sum_erase S.tensors (fun x ↦ (tensorSupportB x).card - 1) htS
        rw [tensorSupportB_tmul hne] at horig
        have hk : (matSupport B).card - 1 +
            ∑ x ∈ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] Γ), ((tensorSupportB x).card - 1) = k :=
          horig.trans hmeas
        rw [← hk, Nat.sub_self, zero_add]
        exact Nat.add_lt_add_right (Nat.sub_lt (by omega) Nat.one_pos) _
      obtain ⟨S₄, hS₄, hreach⟩ := ih (meas S') hmeas_lt S' rfl hInv'
      exact ⟨S₄, hS₄, (reachable_of_isReduction_symm hRed).trans hreach⟩

/-- Step 5 of Theorem 9: starting from `S₄` (all `HasSingleBC`), combine tensors with matching
`B` and `Γ` elementary matrices via 2-element `(B, Γ)` reductions until reaching
`standardScheme K n m p`. -/
private lemma reachable_standardScheme_of_hasSingleBC {n m p : ℕ} {S₄ : MatrixMulScheme K n m p}
    (hBC : ∀ t ∈ S₄.tensors, HasSingleBC t) :
    (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S₄)
      (toSchemeOrbit (standardScheme K n m p)) := by
  classical
  induction hrank : S₄.rank using Nat.strong_induction_on generalizing S₄ with
  | ind r ih =>
    by_cases hpair : ∃ (A₁ A₂ : Matrix (Fin n) (Fin m) K) (j : Fin m) (k₁ k₂ : Fin p) (i : Fin n),
        A₁ ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K) ∈ S₄.tensors ∧
        A₂ ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K) ∈ S₄.tensors ∧
        A₁ ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K) ≠
        A₂ ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K)
    · rcases hpair with ⟨A₁, A₂, j, k₁, k₂, i, h1, h2, hne⟩
      set B₀ := Matrix.single j k₁ (1 : K)
      set Γ₀ := Matrix.single k₂ i (1 : K)
      set t₁ := A₁ ⊗ₜ[K] B₀ ⊗ₜ[K] Γ₀
      set t₂ := A₂ ⊗ₜ[K] B₀ ⊗ₜ[K] Γ₀
      let tnew : MatrixMulTensorSpace K n m p := (A₁ + A₂) ⊗ₜ[K] B₀ ⊗ₜ[K] Γ₀
      let M : Multiset (MatrixMulTensorSpace K n m p) := (S₄.tensors \ {t₁, t₂}).val + {tnew}
      obtain ⟨T', hcol⟩ := exists_multisetCollapse (K := K) M
      have htnew_sum : tnew = t₁ + t₂ := by
        simp only [tnew, t₁, t₂, TensorProduct.add_tmul]
      have hsub : ({t₁, t₂} : Finset _) ⊆ S₄.tensors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hM_sum : M.sum = matrixMulTensor K n m p := by
        rw [Multiset.sum_add, Multiset.sum_singleton, htnew_sum,
          show (S₄.tensors \ {t₁, t₂}).val.sum = ∑ x ∈ S₄.tensors \ {t₁, t₂}, x from by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id']]
        have hs := Finset.sum_sdiff hsub (f := fun x ↦ x)
        rw [Finset.sum_pair hne] at hs
        exact hs.trans S₄.sum_eq
      have hT'_r1 : ∀ x ∈ T', IsRankOne K x := by
        refine hcol.isRankOne_of_mem fun x hx ↦ ?_
        rw [Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (S₄.rankOne_mem x (Finset.sdiff_subset hx))
        · by_cases h0 : tnew = 0
          · exact Or.inl h0
          · exact Or.inr (IsRankOne.of_tmul_ne_zero K h0)
      have hT'_BC : ∀ x ∈ T', HasSingleBC x := by
        refine multisetCollapse_preserves_pred
          (fun c x hx ↦ hasSingleBC_smul c hx) hcol fun x hx ↦ ?_
        rw [Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hBC x (Finset.sdiff_subset hx))
        · exact Or.inr ⟨A₁ + A₂, j, k₁, k₂, i, rfl⟩
      let S' : MatrixMulScheme K n m p :=
        { tensors := T'
          rankOne_mem := hT'_r1
          sum_eq := hcol.sum_eq.trans hM_sum }
      -- Verify `IsReduction S₄ S'` via the `rotLeft` branch.
      have hRed : IsReduction S₄ S' := by
        rw [isReduction_iff]
        right; right; right; right; left
        rw [isReductionAB_iff]
        let E := rotLeft (K := K) (U := Matrix (Fin n) (Fin m) K)
          (V := Matrix (Fin m) (Fin p) K) (W := Matrix (Fin p) (Fin n) K)
        let I := ({t₁, t₂} : Finset _).map E.toEquiv.toEmbedding
        have hE12 : E t₁ ≠ E t₂ := fun h ↦ hne (E.injective h)
        have hI_eq : I = {E t₁, E t₂} := by simp [I]
        have hI_er : I.erase (E t₂) = {E t₁} := by
          rw [hI_eq]
          ext y
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, h'⟩ ↦ h'.resolve_right h, fun hy ↦ ⟨hy ▸ hE12, Or.inl hy⟩⟩
        refine ⟨I, Finset.map_subset_map.mpr hsub, E t₂, by rw [hI_eq]; simp,
          fun _ ↦ B₀, fun _ ↦ Γ₀, fun y ↦ if y = E t₁ then A₁ else A₂,
          fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp only [↓reduceIte]
            exact rotLeft_tmul A₁ B₀ Γ₀
          · simp only [Ne.symm hE12, ↓reduceIte]
            exact rotLeft_tmul A₂ B₀ Γ₀
        · intro _ _; simp
        · rw [hI_er, Finset.sum_singleton, one_smul]
        · have hsdiff : ((S₄.tensors.map E.toEquiv.toEmbedding) \ I).val =
              (S₄.tensors \ {t₁, t₂}).val.map E := by
            have h1 : (S₄.tensors.map E.toEquiv.toEmbedding) \ I =
                (S₄.tensors \ {t₁, t₂}).map E.toEquiv.toEmbedding := by
              ext y
              simp only [I, Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding,
                LinearEquiv.coe_toEquiv]
              constructor
              · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
                exact ⟨x, ⟨hx, fun h ↦ hnot ⟨x, h, rfl⟩⟩, rfl⟩
              · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
                exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hEq⟩ ↦ hnot (E.injective hEq ▸ hz)⟩
            rw [h1]; rfl
          rw [hsdiff, hI_er, Finset.singleton_val, Multiset.map_singleton]
          simp only [↓reduceIte, mul_one, one_smul, Ne.symm hE12]
          have hEtnew : B₀ ⊗ₜ[K] Γ₀ ⊗ₜ[K] (A₁ + A₂) = E tnew :=
            (rotLeft_tmul (A₁ + A₂) B₀ Γ₀).symm
          rw [hEtnew, ← Multiset.map_singleton E tnew, ← Multiset.map_add]
          exact hcol.map E
      have hlt : S'.rank < S₄.rank := rank_lt_of_isReduction hRed
      exact (reachable_of_isReduction hRed).trans (ih S'.rank (hrank ▸ hlt) hT'_BC rfl)
    · -- At most one tensor per `(j, k₁, k₂, i)`: equating coordinates forces `S₄ = standardScheme`.
      have hEq : S₄ = standardScheme K n m p := by
        apply MatrixMulScheme.ext
        have hsub : S₄.tensors ⊆ (standardScheme K n m p).tensors := by
          intro t ht
          rcases hBC t ht with ⟨A, j, k₁, k₂, i, rfl⟩
          have hA_coord : ∀ (i₁ : Fin n) (i₂ : Fin m),
              A i₁ i₂ = if i₂ = j ∧ k₁ = k₂ ∧ i = i₁ then 1 else 0 := by
            intro i₁ i₂
            have hsum := congrArg (tensorCoord K i₁ i₂ j k₁ k₂ i) S₄.sum_eq
            rw [map_sum, tensorCoord_matrixMulTensor] at hsum
            have honly : ∑ x ∈ S₄.tensors, tensorCoord K i₁ i₂ j k₁ k₂ i x =
                tensorCoord K i₁ i₂ j k₁ k₂ i
                  (A ⊗ₜ[K] Matrix.single j k₁ (1 : K) ⊗ₜ[K] Matrix.single k₂ i (1 : K)) := by
              refine Finset.sum_eq_single _ ?_ (fun h ↦ absurd ht h)
              intro x hx hxt
              rcases hBC x hx with ⟨A', j', k₁', k₂', i', rfl⟩
              rw [tensorCoord_tmul, Matrix.single_apply, Matrix.single_apply]
              by_cases hmatch : j' = j ∧ k₁' = k₁ ∧ k₂' = k₂ ∧ i' = i
              · rcases hmatch with ⟨rfl, rfl, rfl, rfl⟩
                exact absurd ⟨A, A', j', k₁', k₂', i', ht, hx, hxt.symm⟩ hpair
              · by_cases h1 : j' = j ∧ k₁' = k₁
                · have h2 : ¬ (k₂' = k₂ ∧ i' = i) := fun h ↦ hmatch ⟨h1.1, h1.2, h.1, h.2⟩
                  simp [h2]
                · simp [h1]
            rw [honly, tensorCoord_tmul, Matrix.single_apply, Matrix.single_apply] at hsum
            simpa using hsum
          have hAne : A ≠ 0 := (tmul3_ne_zero_iff.mp ((S₄.rankOne_mem _ ht).ne_zero K)).1
          rcases matSupport_nonempty_iff.mpr hAne with ⟨⟨i₁, i₂⟩, hi12⟩
          have hnz : A i₁ i₂ ≠ 0 := mem_matSupport.mp hi12
          rw [hA_coord i₁ i₂] at hnz
          have hk12 : k₁ = k₂ := by
            by_contra hne
            simp [hne] at hnz
          subst hk12
          have hAeq : A = Matrix.single i j (1 : K) := by
            ext u v
            rw [hA_coord u v, Matrix.single_apply]
            by_cases huv : i = u ∧ j = v
            · rcases huv with ⟨rfl, rfl⟩; simp
            · have : ¬ (v = j ∧ i = u) := fun ⟨hv, hu⟩ ↦ huv ⟨hu, hv.symm⟩
              simp [huv, this]
          rw [hAeq, mem_standardScheme_tensors]
          exact ⟨i, j, k₁, stdBasisTensor_eq K i j k₁⟩
        apply Finset.Subset.antisymm hsub
        intro t ht
        rw [mem_standardScheme_tensors] at ht
        rcases ht with ⟨i, j, k, rfl⟩
        have hsum := congrArg (tensorCoord K i j j k k i) S₄.sum_eq
        rw [map_sum, tensorCoord_matrixMulTensor] at hsum
        simp only [and_self, ↓reduceIte] at hsum
        have hex : ∃ x ∈ S₄.tensors, tensorCoord K i j j k k i x ≠ 0 := by
          by_contra hall
          push Not at hall
          rw [Finset.sum_eq_zero hall] at hsum
          exact zero_ne_one hsum
        rcases hex with ⟨x, hxS, hxnz⟩
        rcases (mem_standardScheme_tensors K).mp (hsub hxS) with ⟨i', j', k', rfl⟩
        rw [stdBasisTensor_eq, tensorCoord_tmul, Matrix.single_apply, Matrix.single_apply,
          Matrix.single_apply] at hxnz
        have hijk : i' = i ∧ j' = j ∧ k' = k := by
          by_contra hne
          have : ¬ (i' = i ∧ j' = j) ∨ ¬ (j' = j ∧ k' = k) ∨ ¬ (k' = k ∧ i' = i) := by tauto
          rcases this with h | h | h <;> simp [h] at hxnz
        rcases hijk with ⟨rfl, rfl, rfl⟩
        exact hxS
      rw [hEq]

end WeakConnectedness

/-- **Theorem 9** ( of `arXiv:2212.01175`):
For every field `K` and all `n, m, p : ℕ`, the `(n, m, p)`-flip graph is weakly connected, i.e.,
its underlying undirected graph `undirectedFlipGraph K n m p` is connected. -/
theorem flipGraph_weaklyConnected (K : Type*) [Field K] (n m p : ℕ) :
    (undirectedFlipGraph K n m p).Connected := by
  have _ : Nonempty (SchemeOrbit K n m p) := ⟨toSchemeOrbit (standardScheme K n m p)⟩
  have htoStd : ∀ S : MatrixMulScheme K n m p,
      (undirectedFlipGraph K n m p).Reachable (toSchemeOrbit S)
        (toSchemeOrbit (standardScheme K n m p)) := fun S₀ ↦ by
    obtain ⟨S₁, hirr, h01⟩ := exists_irreducible_reachable S₀
    obtain ⟨S₂, hC, h12⟩ := exists_hasSingleC_reachable hirr
    obtain ⟨S₃, hC₃, hAG₃, h23⟩ := exists_hasSingleC_indepAG_reachable hC
    obtain ⟨S₄, hBC₄, h34⟩ := exists_hasSingleBC_reachable hC₃ hAG₃
    have h45 := reachable_standardScheme_of_hasSingleBC hBC₄
    exact h01.trans (h12.trans (h23.trans (h34.trans h45)))
  refine ⟨fun u v ↦ ?_⟩
  refine Quotient.inductionOn₂' u v fun S T ↦ ?_
  exact (htoStd S).trans (htoStd T).symm

end

end Papers.arxiv_2212_01175
