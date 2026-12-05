module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Papers.arxiv_2201_01224.MatchingDouble
public import Papers.arxiv_2201_01224.TightECPBounds

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matching-Double Families, Least-Eigenvalue Invariance, and Non-Cospectrality

This module formalizes the general Section 5 spectral properties of matching-double graph families
`matchingDouble` and `iteratedMatchingGraph` constructed from graphs admitting tight edge clique
partitions (`IsTightECP`), proved under standard Lean axioms:
1. **Least-eigenvalue attainment under fiber-preserving matching permutations**: for any ECP `P`
   of `G`, nonzero vector `X` with zero clique sums on `P` supported on maximum-clique-degree
   vertices, and `X`-preserving permutation `π` (`∀ v, X (π v) = X v`), `matchingDoubleSignVec X =
   Sum.elim X (-X)` witnesses tightness of `matchingDoubleECP P π` on `matchingDouble G π`, giving
   `(matchingDouble G π).adjMinEigenvalue = -(maxEcpCliqueDegree P + 1 : ℝ)` and inductively
   `(iteratedMatchingGraph H π n).adjMinEigenvalue = -(maxEcpCliqueDegree P + n : ℝ)`.
2. **Identity matching permutation, `σ(G) ± 1` spectrum, and integral preservation**: when
   `π = Equiv.refl V`, `(matchingDouble G (Equiv.refl V)).adjMatrix R` is
   `fromBlocks (G.adjMatrix R) 1 1 (G.adjMatrix R)` with characteristic polynomial
   `χ_G(X - 1) * χ_G(X + 1)` and spectrum multiset `σ(G).map (· + 1) + σ(G).map (· - 1)`,
   preserving `SimpleGraph.IsIntegral` across `matchingDouble` and `iteratedMatchingGraph`.
3. **Fourth-moment non-cospectrality criterion**: if `π` maps some edge of `G` to a non-edge,
   comparing `4`-th moments proves `(matchingDouble G π).spectrumMultiset ≠ σ(G) ± 1`.

## Main declarations

* **Fiber-preserving matching permutations and iterated families**: `matchingDoubleSignVec`,
  `matchingDoubleSignVec_def`, `matchingDoubleSignVec_inl`, `matchingDoubleSignVec_inr`,
  `matchingDoubleSignVec_eq_zero_iff`, `matchingDoubleSignVec_ne_zero`,
  `matchingDoubleSignVec_mem_neg_one_zero_one`, `matchingDoubleSignVec_inr_eq_neg_iff`,
  `sum_edgeEndVerts_matchingDoubleECP_matchingDoubleSignVec`,
  `matchingDoubleSignVec_eq_zero_of_ecpCliqueDegree_ne`,
  `IsEdgeCliquePartition.matchingDoubleSignVec_mem_eigenspace`,
  `IsEdgeCliquePartition.isTightECP_matchingDoubleECP`,
  `IsEdgeCliquePartition.adjMinEigenvalue_matchingDouble_eq`, `IsTightECP.matchingDoubleECP_refl`,
  `IsTightECP.adjMinEigenvalue_matchingDouble_refl`, `iteratedMatchingSignVec`,
  `iteratedMatchingSignVec_zero`, `iteratedMatchingSignVec_succ`,
  `iteratedMatchingSignVec_ne_zero`, `iteratedMatchingSignVec_mem_neg_one_zero_one`,
  `IsEdgeCliquePartition.isTightECP_iteratedMatchingECP`,
  `IsEdgeCliquePartition.adjMinEigenvalue_iteratedMatchingGraph`,
  `IsTightECP.iteratedMatchingECP_refl`, `IsTightECP.adjMinEigenvalue_iteratedMatchingGraph_refl`.
* **Identity matching spectrum, integral preservation, and non-cospectrality**:
  `adjMatrix_matchingDouble`, `adjMatrix_matchingDouble_refl`,
  `adjMatrix_matchingDouble_refl_mulVec_sumElim_self`,
  `sumElim_self_mem_eigenspace_matchingDouble_refl`,
  `adjMatrix_matchingDouble_refl_mulVec_matchingDoubleSignVec`,
  `matchingDoubleSignVec_mem_eigenspace_matchingDouble_refl`,
  `charpoly_adjMatrix_matchingDouble_refl`, `spectrumMultiset_matchingDouble_refl`,
  `isIntegral_matchingDouble_refl`, `isIntegral_iteratedMatchingGraph_refl`,
  `spectrumMultiset_matchingDouble_ne_pm_one_of_adj_not_adj`.

## Source correspondence

Corresponds to the general Section 5 theory (`main.tex:591-627`, `733-737`) of Domingos M.
Cardoso, Inês Serôdio Costa, and Rui Duarte, *Sharp bounds on the least eigenvalue of a graph
determined from edge clique partitions* (`arXiv:2201.01224`):
*  and inductive attainment (`main.tex:591-597`, `733-734`):
  `matchingDoubleSignVec`, `IsEdgeCliquePartition.matchingDoubleSignVec_mem_eigenspace` and
  `IsEdgeCliquePartition.isTightECP_iteratedMatchingECP` (generalizing `{-1, 0, 1}` vectors to
  `V → ℝ`), `IsEdgeCliquePartition.isTightECP_matchingDoubleECP`,
  `IsEdgeCliquePartition.adjMinEigenvalue_matchingDouble_eq`, `IsTightECP.matchingDoubleECP_refl`,
  `IsTightECP.adjMinEigenvalue_matchingDouble_refl`, `iteratedMatchingSignVec`,
  `IsEdgeCliquePartition.adjMinEigenvalue_iteratedMatchingGraph`,
  `IsTightECP.iteratedMatchingECP_refl`, `IsTightECP.adjMinEigenvalue_iteratedMatchingGraph_refl`.
* Case (i), `σ(G_k) ± 1`, and integral preservation (`main.tex:600-617`, `736`):
  `adjMatrix_matchingDouble`, `adjMatrix_matchingDouble_refl`,
  `adjMatrix_matchingDouble_refl_mulVec_sumElim_self`,
  `sumElim_self_mem_eigenspace_matchingDouble_refl`,
  `adjMatrix_matchingDouble_refl_mulVec_matchingDoubleSignVec`,
  `matchingDoubleSignVec_mem_eigenspace_matchingDouble_refl`,
  `charpoly_adjMatrix_matchingDouble_refl`, `spectrumMultiset_matchingDouble_refl`,
  `isIntegral_matchingDouble_refl`, `isIntegral_iteratedMatchingGraph_refl`.
* Case (ii) fourth-moment non-cospectrality criterion (`main.tex:623-627`):
  `spectrumMultiset_matchingDouble_ne_pm_one_of_adj_not_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Fiber-Preserving Matching Permutations and Iterated Matching Families -/

section FiberPreservingPermutations

/-- Signed duplication `Sum.elim X (-X)` of a vector `X : V → ℝ` onto the doubled vertex set
`V ⊕ V`, assigning `X v` to `Sum.inl v` and `-X v` to `Sum.inr v`. -/
@[expose] def matchingDoubleSignVec {V : Type*} (X : V → ℝ) : V ⊕ V → ℝ :=
  Sum.elim X (-X)

/-- Definitional expansion of `matchingDoubleSignVec`. -/
theorem matchingDoubleSignVec_def {V : Type*} (X : V → ℝ) :
    matchingDoubleSignVec X = Sum.elim X (-X) := by rfl

@[simp, grind =]
theorem matchingDoubleSignVec_inl {V : Type*} (X : V → ℝ) (v : V) :
    matchingDoubleSignVec X (Sum.inl v) = X v := by rfl

@[simp, grind =]
theorem matchingDoubleSignVec_inr {V : Type*} (X : V → ℝ) (v : V) :
    matchingDoubleSignVec X (Sum.inr v) = -X v := by rfl

/-- `matchingDoubleSignVec X` equals `0` if and only if `X = 0`. -/
@[simp]
theorem matchingDoubleSignVec_eq_zero_iff {V : Type*} {X : V → ℝ} :
    matchingDoubleSignVec X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ funext fun v ↦ congrFun h (Sum.inl v), fun h ↦ ?_⟩
  subst h; ext (v | v) <;> simp

/-- If `X ≠ 0`, then `matchingDoubleSignVec X ≠ 0`. -/
theorem matchingDoubleSignVec_ne_zero {V : Type*} {X : V → ℝ} (hX : X ≠ 0) :
    matchingDoubleSignVec X ≠ 0 :=
  mt matchingDoubleSignVec_eq_zero_iff.mp hX

/-- `matchingDoubleSignVec` preserves membership in `{-1, 0, 1}` coordinatewise. -/
theorem matchingDoubleSignVec_mem_neg_one_zero_one {V : Type*} {X : V → ℝ}
    (hX : ∀ v : V, X v ∈ ({-1, 0, 1} : Set ℝ)) (w : V ⊕ V) :
    matchingDoubleSignVec X w ∈ ({-1, 0, 1} : Set ℝ) := by
  cases w with
  | inl v => exact hX v
  | inr v => rcases hX v with h | h | h <;> simp [Set.mem_singleton_iff.mp h]

/-- A permutation `π : Equiv.Perm V` pairs every vertex `v` with a right-copy vertex
`Sum.inr (π v)` satisfying `matchingDoubleSignVec X (Sum.inr (π v)) = -X v` if and only if `π`
preserves the fibers of `X` (`∀ v, X (π v) = X v`). -/
theorem matchingDoubleSignVec_inr_eq_neg_iff {V : Type*} (X : V → ℝ) (π : Equiv.Perm V) :
    (∀ v : V, matchingDoubleSignVec X (Sum.inr (π v)) = -X v) ↔ ∀ v : V, X (π v) = X v :=
  forall_congr' fun _ ↦ by simp [neg_inj]

/-- If `X` sums to `0` on `edgeEndVerts E'` for every `E' ∈ P` and `π` preserves `X`
(`∀ v, X (π v) = X v`), then `matchingDoubleSignVec X` sums to `0` on `edgeEndVerts F` for every
`F ∈ matchingDoubleECP P π`. -/
theorem sum_edgeEndVerts_matchingDoubleECP_matchingDoubleSignVec {V : Type*} [Fintype V]
    [DecidableEq V] {P : Finset (Finset (Sym2 V))} {π : Equiv.Perm V} {X : V → ℝ}
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) (hπ : ∀ v : V, X (π v) = X v) :
    ∀ F ∈ matchingDoubleECP P π, ∑ w ∈ edgeEndVerts F, matchingDoubleSignVec X w = 0 := by
  intro F hF
  rw [matchingDoubleECP_def] at hF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hF
  rcases hF with (⟨E', hE', rfl⟩ | ⟨E', hE', rfl⟩) | ⟨v, rfl⟩
  · rw [edgeEndVerts_image_sym2Map, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    simp [hsum E' hE']
  · rw [edgeEndVerts_image_sym2Map, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    simp [Finset.sum_neg_distrib, hsum E' hE']
  · rw [edgeEndVerts_singleton_mk, Finset.sum_pair (by simp)]
    simp [hπ v]

/-- On a nonempty finite vertex type `V`, if `X` vanishes off vertices of maximum clique degree
for `P`, then `matchingDoubleSignVec X` vanishes off vertices of maximum clique degree for
`matchingDoubleECP P π`. -/
theorem matchingDoubleSignVec_eq_zero_of_ecpCliqueDegree_ne {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {P : Finset (Finset (Sym2 V))} (π : Equiv.Perm V) {X : V → ℝ}
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0)
    (w : V ⊕ V)
    (hw : ecpCliqueDegree (matchingDoubleECP P π) w ≠
      maxEcpCliqueDegree (matchingDoubleECP P π)) :
    matchingDoubleSignVec X w = 0 := by
  rw [maxEcpCliqueDegree_matchingDoubleECP] at hw
  cases w with
  | inl v =>
    rw [ecpCliqueDegree_matchingDoubleECP_inl] at hw
    exact hsupp v fun hEq ↦ hw (congrArg (· + 1) hEq)
  | inr v =>
    rw [ecpCliqueDegree_matchingDoubleECP_inr] at hw
    simp [hsupp v fun hEq ↦ hw (congrArg (· + 1) hEq)]

/-- Under an `X`-preserving permutation `π`, if `X` satisfies the zero-clique-sum and
maximum-clique-degree support conditions on an edge clique partition `P` of `G` on a nonempty
vertex type `V`, then `matchingDoubleSignVec X` lies in
`(matchingDouble G π).eigenspace (-(maxEcpCliqueDegree P + 1 : ℝ))`. -/
theorem IsEdgeCliquePartition.matchingDoubleSignVec_mem_eigenspace {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) {π : Equiv.Perm V}
    {X : V → ℝ} (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0)
    (hπ : ∀ v : V, X (π v) = X v) :
    matchingDoubleSignVec X ∈
      (matchingDouble G π).eigenspace (-(maxEcpCliqueDegree P + 1 : ℝ)) := by
  have heig := (hP.matchingDoubleECP π).mem_eigenspace_neg_maxEcpCliqueDegree_of_cond
    (sum_edgeEndVerts_matchingDoubleECP_matchingDoubleSignVec hsum hπ)
    (matchingDoubleSignVec_eq_zero_of_ecpCliqueDegree_ne π hsupp)
  rwa [maxEcpCliqueDegree_matchingDoubleECP, Nat.cast_add, Nat.cast_one] at heig

/-- If `P` is an edge clique partition of `G`, `X ≠ 0` satisfies the zero-clique-sum and
maximum-clique-degree support conditions for `P`, and `π` preserves `X` (`∀ v, X (π v) = X v`),
then `matchingDoubleECP P π` is a tight edge clique partition of `matchingDouble G π`. -/
theorem IsEdgeCliquePartition.isTightECP_matchingDoubleECP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) {π : Equiv.Perm V} {X : V → ℝ} (hX : X ≠ 0)
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0)
    (hπ : ∀ v : V, X (π v) = X v) :
    IsTightECP (matchingDouble G π) (arxiv_2201_01224.matchingDoubleECP P π) := by
  have : Nonempty V := (IsTightECP.of_cond hP hX hsum hsupp).nonempty
  exact IsTightECP.of_cond (hP.matchingDoubleECP π) (matchingDoubleSignVec_ne_zero hX)
    (sum_edgeEndVerts_matchingDoubleECP_matchingDoubleSignVec hsum hπ)
    (matchingDoubleSignVec_eq_zero_of_ecpCliqueDegree_ne π hsupp)

/-- Under the hypotheses of `IsEdgeCliquePartition.isTightECP_matchingDoubleECP`, the adjacency
least eigenvalue of `matchingDouble G π` equals `-(maxEcpCliqueDegree P + 1 : ℝ)`. -/
theorem IsEdgeCliquePartition.adjMinEigenvalue_matchingDouble_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) {π : Equiv.Perm V} {X : V → ℝ} (hX : X ≠ 0)
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0)
    (hπ : ∀ v : V, X (π v) = X v) :
    (matchingDouble G π).adjMinEigenvalue = -(maxEcpCliqueDegree P + 1 : ℝ) := by
  have htight := hP.isTightECP_matchingDoubleECP hX hsum hsupp hπ
  have : Nonempty V := (IsTightECP.of_cond hP hX hsum hsupp).nonempty
  rw [htight.adjMinEigenvalue_eq, maxEcpCliqueDegree_matchingDoubleECP,
    Nat.cast_add, Nat.cast_one]

/-- Choosing the identity permutation `Equiv.refl V` preserves tightness of any tight edge clique
partition `P` of `G`. -/
theorem IsTightECP.matchingDoubleECP_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) :
    IsTightECP (matchingDouble G (Equiv.refl V)) (matchingDoubleECP P (Equiv.refl V)) :=
  let ⟨hECP, _, hX, hsum, hsupp⟩ := isTightECP_def.mp hP
  hECP.isTightECP_matchingDoubleECP hX hsum hsupp fun _ ↦ rfl

/-- If `IsTightECP G P`, then `(matchingDouble G (Equiv.refl V)).adjMinEigenvalue =
-(maxEcpCliqueDegree P + 1 : ℝ)`. -/
theorem IsTightECP.adjMinEigenvalue_matchingDouble_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP G P) :
    (matchingDouble G (Equiv.refl V)).adjMinEigenvalue = -(maxEcpCliqueDegree P + 1 : ℝ) := by
  have : Nonempty V := hP.nonempty
  rw [hP.matchingDoubleECP_refl.adjMinEigenvalue_eq, maxEcpCliqueDegree_matchingDoubleECP,
    Nat.cast_add, Nat.cast_one]

/-- Iterated signed eigenvector `iteratedMatchingSignVec X₀ n` on `iteratedMatchingVerts V n`
obtained by applying `matchingDoubleSignVec` `n` times starting from `X₀ : V → ℝ`. -/
def iteratedMatchingSignVec {V : Type*} (X₀ : V → ℝ) :
    ∀ n : ℕ, iteratedMatchingVerts V n → ℝ
  | 0 => X₀
  | n + 1 => matchingDoubleSignVec (iteratedMatchingSignVec X₀ n)

@[simp]
theorem iteratedMatchingSignVec_zero {V : Type*} (X₀ : V → ℝ) :
    iteratedMatchingSignVec X₀ 0 = X₀ := by rfl

@[simp]
theorem iteratedMatchingSignVec_succ {V : Type*} (X₀ : V → ℝ) (n : ℕ) :
    iteratedMatchingSignVec X₀ (n + 1) =
      matchingDoubleSignVec (iteratedMatchingSignVec X₀ n) := by rfl

/-- If `X₀ ≠ 0`, then `iteratedMatchingSignVec X₀ n ≠ 0` for every `n : ℕ`. -/
theorem iteratedMatchingSignVec_ne_zero {V : Type*} {X₀ : V → ℝ} (hX₀ : X₀ ≠ 0) :
    ∀ n : ℕ, iteratedMatchingSignVec X₀ n ≠ 0
  | 0 => hX₀
  | n + 1 => matchingDoubleSignVec_ne_zero (iteratedMatchingSignVec_ne_zero hX₀ n)

/-- If every entry of `X₀` lies in `{-1, 0, 1}`, then every entry of
`iteratedMatchingSignVec X₀ n` lies in `{-1, 0, 1}` for all `n : ℕ`. -/
theorem iteratedMatchingSignVec_mem_neg_one_zero_one {V : Type*} {X₀ : V → ℝ}
    (hX₀ : ∀ v : V, X₀ v ∈ ({-1, 0, 1} : Set ℝ)) :
    ∀ (n : ℕ) (w : iteratedMatchingVerts V n),
      iteratedMatchingSignVec X₀ n w ∈ ({-1, 0, 1} : Set ℝ)
  | 0, v => hX₀ v
  | n + 1, w =>
    matchingDoubleSignVec_mem_neg_one_zero_one
      (iteratedMatchingSignVec_mem_neg_one_zero_one hX₀ n) w

private lemma matchingDoubleSignVec_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : Equiv.Perm V} {X : V → ℝ} {μ : ℝ}
    (hX : G.adjMatrix ℝ *ᵥ X = μ • X) (hπ : ∀ v : V, X (π v) = X v) :
    (matchingDouble G π).adjMatrix ℝ *ᵥ matchingDoubleSignVec X =
      (μ - 1) • matchingDoubleSignVec X := by
  ext (u | w)
  · have hu : ((G.adjMatrix ℝ) *ᵥ X) u = μ * X u := congrFun hX u
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      matchingDouble_adj_inl_inl, matchingDouble_adj_inl_inr, matchingDoubleSignVec_inl,
      matchingDoubleSignVec_inr, Pi.smul_apply, smul_eq_mul] at hu ⊢
    have hcross : (∑ v : V, (if π u = v then (1 : ℝ) else 0) * -X v) = -X (π u) := by simp
    rw [hcross, hπ u]; linarith
  · have hw : ((G.adjMatrix ℝ) *ᵥ X) w = μ * X w := congrFun hX w
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply,
      matchingDouble_adj_inr_inl, matchingDouble_adj_inr_inr, matchingDoubleSignVec_inl,
      matchingDoubleSignVec_inr, Pi.smul_apply, smul_eq_mul] at hw ⊢
    have hcross : (∑ u : V, (if π u = w then (1 : ℝ) else 0) * X u) = X (π.symm w) := by
      rw [Finset.sum_eq_single (π.symm w)]
      · simp
      · intro u _ hne
        rw [ite_eq_right_iff.mpr (fun hEq ↦ absurd (π.eq_symm_apply.mpr hEq) hne), zero_mul]
      · intro habs; exact absurd (Finset.mem_univ (π.symm w)) habs
    have hneg : (∑ v : V, (if G.Adj w v then (1 : ℝ) else 0) * -X v) =
        -(∑ v : V, (if G.Adj w v then (1 : ℝ) else 0) * X v) := by
      simp [Finset.sum_neg_distrib]
    have hπsymm : X (π.symm w) = X w :=
      (hπ (π.symm w)).symm.trans (congrArg X (π.apply_symm_apply w))
    rw [hcross, hneg, hπsymm]; linarith

private lemma iteratedMatchingSignVec_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition H P) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m))
    {X₀ : V → ℝ} (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X₀ j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X₀ v = 0)
    (hπ : ∀ (m : ℕ) (v : iteratedMatchingVerts V m),
      iteratedMatchingSignVec X₀ m (π m v) = iteratedMatchingSignVec X₀ m v) :
    ∀ n : ℕ, (iteratedMatchingGraph H π n).adjMatrix ℝ *ᵥ iteratedMatchingSignVec X₀ n =
      -(maxEcpCliqueDegree P + n : ℝ) • iteratedMatchingSignVec X₀ n
  | 0 => by
    have h0 := (mem_eigenspace_iff _ _ _).mp
      (hP.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond hsum hsupp)
    rw [Nat.cast_zero, add_zero]
    exact h0
  | n + 1 => by
    have heig := matchingDoubleSignVec_mulVec
      (iteratedMatchingSignVec_mulVec hP π hsum hsupp hπ n) (hπ n)
    have hmu : -(maxEcpCliqueDegree P + (n : ℝ)) - 1 =
        -(maxEcpCliqueDegree P + ((n + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hmu] at heig
    exact heig

/-- **Inductive tightness for matching-double families**: if `P` is an edge clique partition of
`H`, `X₀ ≠ 0` satisfies the zero-clique-sum and maximum-clique-degree support conditions on `P`,
and each permutation `π m` preserves `iteratedMatchingSignVec X₀ m`, then
`iteratedMatchingECP P π n` is a tight edge clique partition of `iteratedMatchingGraph H π n` for
every `n : ℕ`. -/
theorem IsEdgeCliquePartition.isTightECP_iteratedMatchingECP {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition H P) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m))
    {X₀ : V → ℝ} (hX₀ : X₀ ≠ 0)
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X₀ j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X₀ v = 0)
    (hπ : ∀ (m : ℕ) (v : iteratedMatchingVerts V m),
      iteratedMatchingSignVec X₀ m (π m v) = iteratedMatchingSignVec X₀ m v) (n : ℕ) :
    IsTightECP (iteratedMatchingGraph H π n) (arxiv_2201_01224.iteratedMatchingECP P π n) := by
  have : Nonempty V := (IsTightECP.of_cond hP hX₀ hsum hsupp).nonempty
  have hmem :
      -(maxEcpCliqueDegree (arxiv_2201_01224.iteratedMatchingECP P π n) : ℝ) ∈
        (iteratedMatchingGraph H π n).spectrumMultiset := by
    rw [maxEcpCliqueDegree_iteratedMatchingECP, Nat.cast_add]
    exact ((iteratedMatchingGraph H π n).mem_spectrumMultiset_iff_exists_eigenvector _).mpr
      ⟨iteratedMatchingSignVec X₀ n, iteratedMatchingSignVec_ne_zero hX₀ n,
        (mem_eigenspace_iff _ _ _).mpr (iteratedMatchingSignVec_mulVec hP π hsum hsupp hπ n)⟩
  exact isTightECP_iff.mpr ⟨hP.iteratedMatchingECP π n, hmem⟩

/-- Under the hypotheses of `IsEdgeCliquePartition.isTightECP_iteratedMatchingECP`, the adjacency
least eigenvalue of `iteratedMatchingGraph H π n` equals `-(maxEcpCliqueDegree P + n : ℝ)` for
every `n : ℕ`. -/
theorem IsEdgeCliquePartition.adjMinEigenvalue_iteratedMatchingGraph {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition H P) (π : ∀ m : ℕ, Equiv.Perm (iteratedMatchingVerts V m))
    {X₀ : V → ℝ} (hX₀ : X₀ ≠ 0)
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X₀ j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X₀ v = 0)
    (hπ : ∀ (m : ℕ) (v : iteratedMatchingVerts V m),
      iteratedMatchingSignVec X₀ m (π m v) = iteratedMatchingSignVec X₀ m v) (n : ℕ) :
    (iteratedMatchingGraph H π n).adjMinEigenvalue = -(maxEcpCliqueDegree P + n : ℝ) := by
  have : Nonempty V := (IsTightECP.of_cond hP hX₀ hsum hsupp).nonempty
  have htight := hP.isTightECP_iteratedMatchingECP π hX₀ hsum hsupp hπ n
  rw [htight.adjMinEigenvalue_eq, maxEcpCliqueDegree_iteratedMatchingECP, Nat.cast_add]

/-- Using identity permutations at every step preserves tightness across the entire iterated
matching-double family of any tight edge clique partition `(H, P)`. -/
theorem IsTightECP.iteratedMatchingECP_refl {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP H P) (n : ℕ) :
    IsTightECP (iteratedMatchingGraph H (fun _ ↦ Equiv.refl _) n)
      (iteratedMatchingECP P (fun _ ↦ Equiv.refl _) n) :=
  let ⟨hECP, _, hX₀, hsum, hsupp⟩ := isTightECP_def.mp hP
  hECP.isTightECP_iteratedMatchingECP (fun _ ↦ Equiv.refl _) hX₀ hsum hsupp (fun _ _ ↦ rfl) n

/-- If `IsTightECP H P`, then `(iteratedMatchingGraph H (fun _ ↦ Equiv.refl _) n).adjMinEigenvalue
= -(maxEcpCliqueDegree P + n : ℝ)` for every `n : ℕ`. -/
theorem IsTightECP.adjMinEigenvalue_iteratedMatchingGraph_refl {V : Type*} [Fintype V]
    [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsTightECP H P) (n : ℕ) :
    (iteratedMatchingGraph H (fun _ ↦ Equiv.refl _) n).adjMinEigenvalue =
      -(maxEcpCliqueDegree P + n : ℝ) := by
  have : Nonempty V := hP.nonempty
  rw [(hP.iteratedMatchingECP_refl n).adjMinEigenvalue_eq,
    maxEcpCliqueDegree_iteratedMatchingECP, Nat.cast_add]

end FiberPreservingPermutations

/-! ### 2. Identity Matching Permutation (`σ(G) ± 1`) and Integral Graph Preservation -/

section IdentityMatchingSpectrum

/-- Block matrix decomposition of `(matchingDouble G π).adjMatrix R` over any semiring `R`. -/
theorem adjMatrix_matchingDouble {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Equiv.Perm V) (R : Type*) [Semiring R] :
    (matchingDouble G π).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) ((1 : Matrix V V R).submatrix π id)
        ((1 : Matrix V V R).submatrix id π) (G.adjMatrix R) := by
  ext (u | u) (v | v) <;> simp [adjMatrix_apply, Matrix.one_apply, eq_comm]

/-- For the identity matching permutation `Equiv.refl V`, the adjacency matrix
`(matchingDouble G (Equiv.refl V)).adjMatrix R` equals
`Matrix.fromBlocks (G.adjMatrix R) 1 1 (G.adjMatrix R)`. -/
theorem adjMatrix_matchingDouble_refl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    (matchingDouble G (Equiv.refl V)).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) 1 1 (G.adjMatrix R) := by
  rw [adjMatrix_matchingDouble]
  simp

/-- Symmetric block eigenvector equation: if `G.adjMatrix ℝ *ᵥ X = μ • X`, then `Sum.elim X X` is
an eigenvector of `matchingDouble G (Equiv.refl V)` for eigenvalue `μ + 1`. -/
theorem adjMatrix_matchingDouble_refl_mulVec_sumElim_self {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {μ : ℝ}
    (hX : G.adjMatrix ℝ *ᵥ X = μ • X) :
    (matchingDouble G (Equiv.refl V)).adjMatrix ℝ *ᵥ Sum.elim X X =
      (μ + 1) • Sum.elim X X := by
  rw [adjMatrix_matchingDouble_refl, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hX, Matrix.one_mulVec]
  ext (v | v)
  · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Eigenspace form of `adjMatrix_matchingDouble_refl_mulVec_sumElim_self`: if
`X ∈ G.eigenspace μ`, then `Sum.elim X X ∈ (matchingDouble G (Equiv.refl V)).eigenspace (μ + 1)`.
-/
theorem sumElim_self_mem_eigenspace_matchingDouble_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {μ : ℝ} (hX : X ∈ G.eigenspace μ) :
    Sum.elim X X ∈ (matchingDouble G (Equiv.refl V)).eigenspace (μ + 1) :=
  (mem_eigenspace_iff _ _ _).mpr
    (adjMatrix_matchingDouble_refl_mulVec_sumElim_self ((mem_eigenspace_iff _ _ _).mp hX))

/-- Antisymmetric block eigenvector equation: if `G.adjMatrix ℝ *ᵥ X = μ • X`, then
`matchingDoubleSignVec X = Sum.elim X (-X)` is an eigenvector of `matchingDouble G (Equiv.refl V)`
for eigenvalue `μ - 1`. -/
theorem adjMatrix_matchingDouble_refl_mulVec_matchingDoubleSignVec {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {μ : ℝ}
    (hX : G.adjMatrix ℝ *ᵥ X = μ • X) :
    (matchingDouble G (Equiv.refl V)).adjMatrix ℝ *ᵥ matchingDoubleSignVec X =
      (μ - 1) • matchingDoubleSignVec X :=
  matchingDoubleSignVec_mulVec hX fun _ ↦ rfl

/-- Eigenspace form of `adjMatrix_matchingDouble_refl_mulVec_matchingDoubleSignVec`: if
`X ∈ G.eigenspace μ`, then
`matchingDoubleSignVec X ∈ (matchingDouble G (Equiv.refl V)).eigenspace (μ - 1)`. -/
theorem matchingDoubleSignVec_mem_eigenspace_matchingDouble_refl {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {X : V → ℝ} {μ : ℝ}
    (hX : X ∈ G.eigenspace μ) :
    matchingDoubleSignVec X ∈ (matchingDouble G (Equiv.refl V)).eigenspace (μ - 1) :=
  (mem_eigenspace_iff _ _ _).mpr
    (adjMatrix_matchingDouble_refl_mulVec_matchingDoubleSignVec
      ((mem_eigenspace_iff _ _ _).mp hX))

/-- Over any commutative ring `R`, the characteristic polynomial of
`(matchingDouble G (Equiv.refl V)).adjMatrix R` factors as
`(G.adjMatrix R).charpoly.comp (X - 1) * (G.adjMatrix R).charpoly.comp (X + 1)`. -/
theorem charpoly_adjMatrix_matchingDouble_refl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] [DecidableRel G.Adj] :
    ((matchingDouble G (Equiv.refl V)).adjMatrix R).charpoly =
      (G.adjMatrix R).charpoly.comp (Polynomial.X - 1) *
        (G.adjMatrix R).charpoly.comp (Polynomial.X + 1) := by
  let A := G.adjMatrix R
  have hcm :
      (Matrix.fromBlocks A (1 : Matrix V V R) 1 A).charmatrix =
        Matrix.fromBlocks A.charmatrix (-1) (-1) A.charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;>
        simp [hij, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr]
      by_cases hij : i = j <;> simp [hij]
    · rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl]
      by_cases hij : i = j <;> simp [hij]
    · by_cases hij : i = j <;>
        simp [hij, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  have hfac :
      A.charmatrix * A.charmatrix - (-1) * (-1) = (A.charmatrix - 1) * (A.charmatrix + 1) := by
    simp [mul_add, sub_mul]
  have hsub : A.charmatrix - 1 = (A - Matrix.scalar V (-1 : R)).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij,
        Matrix.diagonal_apply_ne _ hij]
  have hadd : A.charmatrix + 1 = (A - Matrix.scalar V (1 : R)).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
  rw [adjMatrix_matchingDouble_refl, Matrix.charpoly, hcm,
    Matrix.det_fromBlocks_of_commute_bottom (Commute.one_left A.charmatrix).neg_left,
    hfac, Matrix.det_mul, hsub, hadd, ← Matrix.charpoly, ← Matrix.charpoly,
    Matrix.charpoly_sub_scalar, Matrix.charpoly_sub_scalar]
  simp [A, sub_eq_add_neg]

/-- **Identity matching-double spectrum theorem**: the real adjacency spectrum multiset of
`matchingDouble G (Equiv.refl V)` equals
`G.spectrumMultiset.map (· + 1) + G.spectrumMultiset.map (· - 1)`. -/
theorem spectrumMultiset_matchingDouble_refl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (matchingDouble G (Equiv.refl V)).spectrumMultiset =
      G.spectrumMultiset.map (· + 1) + G.spectrumMultiset.map (· - 1) := by
  have hcomp_sub :
      (G.adjMatrix ℝ).charpoly.comp (Polynomial.X - 1) =
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i + 1)) := by
    rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]; ring
  have hcomp_add :
      (G.adjMatrix ℝ).charpoly.comp (Polynomial.X + 1) =
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i - 1)) := by
    rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]; ring
  have hne1 :
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i + 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hne2 :
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [spectrumMultiset_def, charpoly_adjMatrix_matchingDouble_refl, hcomp_sub, hcomp_add,
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_prod _ _ hne1,
    Polynomial.roots_prod _ _ hne2, G.spectrumMultiset_eq_map_adjEigenvalues]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def]

/-- **Integral graph preservation under identity matching double**: if `G` is an integral graph
(`G.IsIntegral`), then `matchingDouble G (Equiv.refl V)` is also an integral graph. -/
theorem isIntegral_matchingDouble_refl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsIntegral) :
    (matchingDouble G (Equiv.refl V)).IsIntegral := by
  rw [isIntegral_iff, ← spectrumMultiset_def] at hG ⊢
  rw [spectrumMultiset_matchingDouble_refl]
  intro r hr
  rcases Multiset.mem_add.mp hr with hr1 | hr2
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hr1
    obtain ⟨k, rfl⟩ := hG s hs
    exact ⟨k + 1, by push_cast; rfl⟩
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hr2
    obtain ⟨k, rfl⟩ := hG s hs
    exact ⟨k - 1, by push_cast; rfl⟩

/-- **Integral graph preservation across iterated identity matching families**: if `H` is an
integral graph, then every member `iteratedMatchingGraph H (fun _ ↦ Equiv.refl _) n` of the
identity-permutation family is an integral graph. -/
theorem isIntegral_iteratedMatchingGraph_refl {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsIntegral) :
    ∀ n : ℕ, (iteratedMatchingGraph H (fun _ ↦ Equiv.refl _) n).IsIntegral
  | 0 => hH
  | n + 1 => isIntegral_matchingDouble_refl (isIntegral_iteratedMatchingGraph_refl hH n)

end IdentityMatchingSpectrum

/-! ### 3. Fourth-Moment Non-Cospectrality Criterion -/

section NonCospectrality

private lemma sum_spectrumMultiset_pow_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (G.spectrumMultiset.map (· ^ k)).sum = ((G.adjMatrix ℝ) ^ k).trace := by
  rw [G.spectrumMultiset_def, G.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues,
    Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum,
    G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow k]
  simp

private lemma trace_adjMatrix_matchingDouble_pow_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Equiv.Perm V) :
    (((matchingDouble G π).adjMatrix ℝ) ^ 4).trace =
      2 * ((G.adjMatrix ℝ * G.adjMatrix ℝ + 1) * (G.adjMatrix ℝ * G.adjMatrix ℝ + 1)).trace +
        4 * (G.adjMatrix ℝ * G.adjMatrix ℝ).trace +
        4 * ∑ u : V, ∑ v : V, if G.Adj u v ∧ G.Adj (π u) (π v) then (1 : ℝ) else 0 := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let P : Matrix V V ℝ := (1 : Matrix V V ℝ).submatrix π id
  have hPT : Pᵀ = (1 : Matrix V V ℝ).submatrix id π := by
    ext u v; simp [P, Matrix.one_apply, eq_comm]
  have hPPT : P * Pᵀ = 1 := by
    ext u v
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (π u)]
    · simp [π.injective.eq_iff, eq_comm]
    · intro w _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_univ (π u)) habs
  have hPTP : Pᵀ * P = 1 := by
    ext u v
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (π.symm u)]
    · simp
    · intro w _ hne
      simp [show π w ≠ u from fun hEq ↦ hne (by rw [← hEq, Equiv.symm_apply_apply])]
    · intro habs; exact absurd (Finset.mem_univ (π.symm u)) habs
  have hPAPT (u v : V) : (P * A * Pᵀ) u v = A (π u) (π v) := by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (π v)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (π u)]
      · simp
      · intro w _ hne; simp [Ne.symm hne]
      · intro habs; exact absurd (Finset.mem_univ (π u)) habs
    · intro w _ hne; simp [Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_univ (π v)) habs
  have hB : (matchingDouble G π).adjMatrix ℝ = Matrix.fromBlocks A P Pᵀ A := by
    rw [adjMatrix_matchingDouble, hPT]
  have hB2 : ((matchingDouble G π).adjMatrix ℝ) ^ 2 =
      Matrix.fromBlocks (A * A + 1) (A * P + P * A) (Pᵀ * A + A * Pᵀ) (A * A + 1) := by
    rw [sq, hB, Matrix.fromBlocks_multiply, hPPT, hPTP, add_comm 1 (A * A)]
  have hB4 : ((matchingDouble G π).adjMatrix ℝ) ^ 4 =
      ((matchingDouble G π).adjMatrix ℝ) ^ 2 * ((matchingDouble G π).adjMatrix ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
  have hcross :
      ((A * P + P * A) * (Pᵀ * A + A * Pᵀ)).trace =
        2 * (A * A).trace + 2 * ((P * A * Pᵀ) * A).trace := by
    have hexp : (A * P + P * A) * (Pᵀ * A + A * Pᵀ) =
        A * (P * Pᵀ) * A + A * (P * A * Pᵀ) + (P * A * Pᵀ) * A + P * (A * A * Pᵀ) := by
      noncomm_ring
    have ht1 : (A * (P * Pᵀ) * A).trace = (A * A).trace := by rw [hPPT, Matrix.mul_one]
    have ht2 : (A * (P * A * Pᵀ)).trace = ((P * A * Pᵀ) * A).trace := Matrix.trace_mul_comm _ _
    have ht4 : (P * (A * A * Pᵀ)).trace = (A * A).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc (A * A) Pᵀ P, hPTP, Matrix.mul_one]
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ht1, ht2, ht4]; ring
  have htr_pair : ((P * A * Pᵀ) * A).trace =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ G.Adj (π u) (π v) then (1 : ℝ) else 0 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hPAPT u v]; simp only [A, adjMatrix_apply, G.adj_comm v u]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj (π u) (π v) <;> simp [h1, h2]
  have htr_fb (W X Y Z : Matrix V V ℝ) :
      (Matrix.fromBlocks W X Y Z).trace = W.trace + Z.trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [hB4, hB2, Matrix.fromBlocks_multiply, htr_fb, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm (Pᵀ * A + A * Pᵀ) (A * P + P * A), hcross, htr_pair]
  dsimp only [A]; ring

/-- **Non-cospectrality criterion for matching doubles**: if `π : Equiv.Perm V` sends at least one
adjacent pair `G.Adj u v` to a non-adjacent pair `¬ G.Adj (π u) (π v)`, then the spectrum multiset
of `matchingDouble G π` is not equal to
`G.spectrumMultiset.map (· + 1) + G.spectrumMultiset.map (· - 1)`. -/
theorem spectrumMultiset_matchingDouble_ne_pm_one_of_adj_not_adj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {π : Equiv.Perm V}
    {u v : V} (hadj : G.Adj u v) (hnadj : ¬ G.Adj (π u) (π v)) :
    (matchingDouble G π).spectrumMultiset ≠
      G.spectrumMultiset.map (· + 1) + G.spectrumMultiset.map (· - 1) := by
  rw [← spectrumMultiset_matchingDouble_refl]
  intro hEq
  have htrEq :
      (((matchingDouble G π).adjMatrix ℝ) ^ 4).trace =
        (((matchingDouble G (Equiv.refl V)).adjMatrix ℝ) ^ 4).trace := by
    rw [← sum_spectrumMultiset_pow_eq_trace, ← sum_spectrumMultiset_pow_eq_trace, hEq]
  rw [trace_adjMatrix_matchingDouble_pow_four, trace_adjMatrix_matchingDouble_pow_four] at htrEq
  have hsum_lt :
      (∑ x : V, ∑ y : V, if G.Adj x y ∧ G.Adj (π x) (π y) then (1 : ℝ) else 0) <
        ∑ x : V, ∑ y : V,
          if G.Adj x y ∧ G.Adj ((Equiv.refl V) x) ((Equiv.refl V) y) then (1 : ℝ) else 0 := by
    refine Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
      ⟨u, Finset.mem_univ u, Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩⟩
    · by_cases hxy : G.Adj x y <;> by_cases hπ : G.Adj (π x) (π y) <;> simp [hxy, hπ]
    · by_cases huy : G.Adj u y <;> by_cases hπ : G.Adj (π u) (π y) <;> simp [huy, hπ]
    · simp [hadj, hnadj]
  linarith

end NonCospectrality

end Papers.arxiv_2201_01224
