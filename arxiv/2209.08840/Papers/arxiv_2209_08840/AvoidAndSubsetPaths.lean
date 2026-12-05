module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.SubsetMasking
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Walks Avoiding Vertices, Bax's Formula, and Subset Inclusion-Exclusion

Formalization of Sections 5, 5.1, and 5.2 of Ivan Jokić and Piet Van Mieghem,
*Number of paths in a graph* (`arXiv:2209.08840v1`).

## Main declarations

- **Walks avoiding a vertex**:
  `Papers.arxiv_2209_08840.avoidWalkFinset`,
  `Papers.arxiv_2209_08840.avoidWalkFinset_def`,
  `Papers.arxiv_2209_08840.mem_avoidWalkFinset_iff`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix_def`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix_apply`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix_eq_inducedAdjMatrix_compl_pow`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix_eq_vecMulVec_pow`,
  `Papers.arxiv_2209_08840.avoidWalkMatrix_card_sub_one`.
- **Hamiltonian path matrix via inclusion-exclusion (Bax's formula)**:
  `Papers.arxiv_2209_08840.finsetWalkLength_card_sub_one_eq_biUnion_avoid_union_path`,
  `Papers.arxiv_2209_08840.disjoint_biUnion_avoidWalkFinset_pathFinset`,
  `Papers.arxiv_2209_08840.pathMatrix_card_sub_one_eq_adjMatrix_pow_sub_avoidUnion`,
  `Papers.arxiv_2209_08840.walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powerset`,
  `Papers.arxiv_2209_08840.walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powersetCard`,
  `Papers.arxiv_2209_08840.avoidInterMatrix_eq`,
  `Papers.arxiv_2209_08840.avoidInterMatrix_inf'_eq`,
  `Papers.arxiv_2209_08840.pathMatrix_card_sub_one_eq_bax`,
  `Papers.arxiv_2209_08840.pathMatrix_card_sub_one_eq_bax_powersetCard`.
- **General path matrices `P_k` via `(k + 1)`-subset inclusion-exclusion**:
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion_lt`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_strictMono_sub_inclusion_exclusion`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Section 5:
- Section 5:
  `avoidWalkFinset`, `avoidWalkMatrix`, `avoidWalkMatrix_eq_inducedAdjMatrix_compl_pow`,
  `avoidWalkMatrix_eq_vecMulVec_pow`, `avoidWalkMatrix_card_sub_one`.
- Section 5.1:
  `finsetWalkLength_card_sub_one_eq_biUnion_avoid_union_path`,
  `disjoint_biUnion_avoidWalkFinset_pathFinset`,
  `pathMatrix_card_sub_one_eq_adjMatrix_pow_sub_avoidUnion`,
  `walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powerset`,
  `walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powersetCard`,
  `avoidInterMatrix_eq`, `avoidInterMatrix_inf'_eq`,
  `pathMatrix_card_sub_one_eq_bax`, `pathMatrix_card_sub_one_eq_bax_powersetCard`.
- Section 5.2:
  `pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion`,
  `pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion_lt`,
  `pathMatrix_eq_sum_strictMono_sub_inclusion_exclusion`.

## Formalization Notes

- In , the upper summation limit on `i_k` is printed as `N`
  under `0`-based indexing `0 ≤ i_0 < i_1 < ⋯ < i_k`; on `Fin N` the valid range is
  `0 ≤ i_0 < i_1 < ⋯ < i_k ≤ N - 1` (`StrictMono (f : Fin (k + 1) → Fin N)`), and the sign on the
  final `r = k` inclusion-exclusion term is `(-1)^k` rather than `(-1)^{k-2}` (moreover that `r = k`
  term vanishes identically because a single remaining vertex supports no walks of length `k ≥ 1`).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Walks Not Traversing a Vertex and Bax's Formula -/

section AvoidNodeAndHamiltonian

variable {V : Type*}

/-- The finset of length-`k` walks from `u` to `v` that avoid vertex `m`. -/
def avoidWalkFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (m u v : V) : Finset (G.Walk u v) :=
  subsetWalkFinset G k {m}ᶜ u v

/-- Definitional unfolding of `avoidWalkFinset`. -/
theorem avoidWalkFinset_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (m u v : V) :
    avoidWalkFinset G k m u v = subsetWalkFinset G k {m}ᶜ u v := by
  simp only [avoidWalkFinset]

/-- Membership characterization for `avoidWalkFinset`. -/
@[simp, grind =]
theorem mem_avoidWalkFinset_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {m u v : V} {w : G.Walk u v} :
    w ∈ avoidWalkFinset G k m u v ↔ w.length = k ∧ m ∉ w.support := by
  simp only [avoidWalkFinset_def, mem_subsetWalkFinset_iff, Finset.mem_compl, Finset.mem_singleton]
  exact ⟨fun ⟨hl, hs⟩ ↦ ⟨hl, fun hm ↦ hs m hm rfl⟩,
    fun ⟨hl, hm⟩ ↦ ⟨hl, fun x hx hxm ↦ hm (hxm ▸ hx)⟩⟩

/-- The walk matrix counting length-`k` walks that avoid vertex `m`. -/
def avoidWalkMatrix (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m : V) : Matrix V V R :=
  walkSetMatrix G R (avoidWalkFinset G k m)

/-- Definitional unfolding of `avoidWalkMatrix`. -/
theorem avoidWalkMatrix_def (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m : V) :
    avoidWalkMatrix G R k m = walkSetMatrix G R (avoidWalkFinset G k m) := by
  simp only [avoidWalkMatrix]

/-- Entrywise evaluation of `avoidWalkMatrix`. -/
@[simp, grind =]
theorem avoidWalkMatrix_apply (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [NatCast R] (k : ℕ) (m u v : V) :
    avoidWalkMatrix G R k m u v = ((avoidWalkFinset G k m u v).card : R) := by
  simp only [avoidWalkMatrix, walkSetMatrix_apply]

/-- For `k ≥ 1`, `avoidWalkMatrix G R k m` equals `inducedAdjMatrix G R {m}ᶜ ^ k`. -/
theorem avoidWalkMatrix_eq_inducedAdjMatrix_compl_pow (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] {k : ℕ} (hk : 1 ≤ k) (m : V) :
    avoidWalkMatrix G R k m = inducedAdjMatrix G R {m}ᶜ ^ k := by
  have hfun : avoidWalkFinset G k m = subsetWalkFinset G k {m}ᶜ := by
    ext u v w
    rw [avoidWalkFinset_def]
  rw [avoidWalkMatrix_def, hfun, walkSetMatrix_subsetWalkFinset_eq_pow G R hk {m}ᶜ]

/-- For `k ≥ 1`, `avoidWalkMatrix G R k m` equals the `k`-th power of the Hadamard product of
`Matrix.vecMulVec (allOnesVec V R - basisVec R m) (allOnesVec V R - basisVec R m)` with
`G.adjMatrix R`. -/
theorem avoidWalkMatrix_eq_vecMulVec_pow (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) (m : V) :
    avoidWalkMatrix G R k m =
      (Matrix.vecMulVec (allOnesVec V R - basisVec R m) (allOnesVec V R - basisVec R m) ⊙
        G.adjMatrix R) ^ k := by
  rw [avoidWalkMatrix_eq_inducedAdjMatrix_compl_pow G R hk m, inducedAdjMatrix_def,
    subsetMaskVec_compl_singleton]

/-- Matrix formula for walks of length `Fintype.card V - 1` avoiding vertex `m`, expressed via the
rank-one Hadamard mask of `allOnesVec V R - basisVec R m` when `2 ≤ Fintype.card V`. -/
theorem avoidWalkMatrix_card_sub_one (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] (hN : 2 ≤ Fintype.card V) (m : V) :
    avoidWalkMatrix G R (Fintype.card V - 1) m =
      (Matrix.vecMulVec (allOnesVec V R - basisVec R m) (allOnesVec V R - basisVec R m) ⊙
        G.adjMatrix R) ^ (Fintype.card V - 1) :=
  avoidWalkMatrix_eq_vecMulVec_pow G R (by omega) m

/-- Every walk from `u` to `v` of length `Fintype.card V - 1` either avoids at least one vertex in
`V` or is a Hamiltonian path of length `Fintype.card V - 1`. -/
theorem finsetWalkLength_card_sub_one_eq_biUnion_avoid_union_path (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    G.finsetWalkLength (Fintype.card V - 1) u v =
      ((Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v) ∪
        pathFinset G (Fintype.card V - 1) u v := by
  ext w
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_avoidWalkFinset_iff, mem_pathFinset_iff, mem_finsetWalkLength_iff]
  refine ⟨fun hlen ↦ ?_, ?_⟩
  · by_cases hall : ∀ m : V, m ∈ w.support
    · refine Or.inr ⟨Walk.IsPath.mk' ?_, hlen⟩
      have hsub : Finset.univ ⊆ w.support.toFinset := fun m _ ↦ List.mem_toFinset.mpr (hall m)
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      have hlen_supp : w.support.length = Fintype.card V := by rw [Walk.length_support, hlen]; omega
      have hcard' : w.support.length ≤ w.support.toFinset.card :=
        hlen_supp ▸ by simpa using Finset.card_le_card hsub
      rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
      simpa using le_antisymm (List.toFinset_card_le w.support) hcard'
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      exact Or.inl ⟨m, hlen, hm⟩
  · rintro (⟨_, hlen, _⟩ | ⟨_, hlen⟩) <;> exact hlen

/-- No Hamiltonian path of length `|V| - 1` can avoid any vertex in `V`. -/
theorem disjoint_biUnion_avoidWalkFinset_pathFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    Disjoint
      ((Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v)
      (pathFinset G (Fintype.card V - 1) u v) := by
  rw [Finset.disjoint_left]
  intro w havoid hpath
  obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp havoid
  have hm' := (mem_avoidWalkFinset_iff G).mp hm
  have hp' := (mem_pathFinset_iff G).mp hpath
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hcard : w.support.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup hp'.1.support_nodup, Walk.length_support, hp'.2]; omega
  exact hm'.2 (List.mem_toFinset.mp
    ((Finset.eq_univ_of_card w.support.toFinset hcard) ▸ Finset.mem_univ m))

/-- Set-difference formula expressing `pathMatrix G R (Fintype.card V - 1)` as
`G.adjMatrix R ^ (Fintype.card V - 1)` minus the matrix of walks avoiding some vertex. -/
theorem pathMatrix_card_sub_one_eq_adjMatrix_pow_sub_avoidUnion (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] :
    pathMatrix G R (Fintype.card V - 1) =
      G.adjMatrix R ^ (Fintype.card V - 1) -
        walkSetMatrix G R
          (fun u v ↦ (Finset.univ : Finset V).biUnion
            fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v) := by
  rw [← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow]
  have hsub : ∀ u v : V,
      ((Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v) ⊆
        G.finsetWalkLength (Fintype.card V - 1) u v := fun u v w hw ↦ by
    rw [finsetWalkLength_card_sub_one_eq_biUnion_avoid_union_path]
    exact Finset.mem_union_left _ hw
  rw [walkSetMatrix_sub G R hsub, pathMatrix_def]
  congr 1; ext u v w
  rw [Finset.mem_sdiff, finsetWalkLength_card_sub_one_eq_biUnion_avoid_union_path,
    Finset.mem_union]
  refine ⟨fun hw_path ↦ ⟨Or.inr hw_path,
    Finset.disjoint_right.mp (disjoint_biUnion_avoidWalkFinset_pathFinset G u v) hw_path⟩, ?_⟩
  rintro ⟨hw_in | hw_path, hw_not⟩
  · exact (hw_not hw_in).elim
  · exact hw_path

private lemma inf'_avoidWalkFinset_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) {S : Finset V} (hS : S.Nonempty) (u v : V) :
    S.inf' hS (fun m ↦ avoidWalkFinset G k m u v) = subsetWalkFinset G k Sᶜ u v := by
  ext w
  rw [Finset.mem_inf', mem_subsetWalkFinset_iff]
  simp only [mem_avoidWalkFinset_iff, Finset.mem_compl]
  obtain ⟨m₀, hm₀⟩ := hS
  exact ⟨fun h ↦ ⟨(h m₀ hm₀).1, fun x hx hxS ↦ (h x hxS).2 hx⟩,
    fun ⟨hl, hs⟩ m hm ↦ ⟨hl, fun hm' ↦ hs m hm' hm⟩⟩

/-- Inclusion-exclusion expansion of the walk-set matrix for length-`k` walks avoiding at least
one vertex, summed over all nonempty subsets `S ⊆ Finset.univ`. -/
theorem walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powerset (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    walkSetMatrix G R
        (fun u v ↦ (Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G k m u v) =
      ∑ S ∈ (Finset.univ : Finset V).powerset with S.Nonempty,
        (-1 : R) ^ (S.card + 1) • walkSetMatrix G R (subsetWalkFinset G k Sᶜ) := by
  ext u v
  rw [walkSetMatrix_apply, Matrix.sum_apply]
  have hcast :
      ((((Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G k m u v).card : ℤ) : R) =
        (((Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G k m u v).card : R) := by
    simp
  rw [← hcast, Finset.inclusion_exclusion_card_biUnion]
  push_cast
  simp_rw [fun (S : {x ∈ (Finset.univ : Finset V).powerset | x.Nonempty}) ↦
    inf'_avoidWalkFinset_eq G k (Finset.mem_filter.mp S.2).2 u v]
  rw [Finset.sum_coe_sort ((Finset.univ : Finset V).powerset.filter (·.Nonempty))
    (fun S ↦ (-1 : R) ^ (S.card + 1) * ((subsetWalkFinset G k Sᶜ u v).card : R))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, walkSetMatrix_apply]

/-- Inclusion-exclusion expansion of the walk-set matrix for length-`k` walks avoiding at least
one vertex, grouped by subset cardinality `r ∈ Finset.Ico 1 (Fintype.card V + 1)`. -/
theorem walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powersetCard (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] (k : ℕ) :
    walkSetMatrix G R
        (fun u v ↦ (Finset.univ : Finset V).biUnion fun m ↦ avoidWalkFinset G k m u v) =
      ∑ r ∈ Finset.Ico 1 (Fintype.card V + 1), (-1 : R) ^ (r + 1) •
        ∑ S ∈ (Finset.univ : Finset V).powersetCard r,
          walkSetMatrix G R (subsetWalkFinset G k Sᶜ) := by
  rw [walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powerset]
  have hmap : ∀ S ∈ (Finset.univ : Finset V).powerset.filter (·.Nonempty),
      S.card ∈ Finset.Ico 1 (Fintype.card V + 1) := fun S hS ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.mem_Ico.mpr
      ⟨Finset.one_le_card.mpr hS.2, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  rw [Finset.smul_sum]
  have hfilt : ((Finset.univ : Finset V).powerset.filter (·.Nonempty)).filter (·.card = r) =
      (Finset.univ : Finset V).powersetCard r := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, Finset.card_pos.mp (by omega)⟩, hc⟩⟩
  rw [hfilt]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- Matrix representation of walks of length `Fintype.card V - 1` supported on `Sᶜ` (avoiding
every vertex in `S`) as a masked adjacency power, valid when `2 ≤ Fintype.card V`. -/
theorem avoidInterMatrix_eq (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] (hN : 2 ≤ Fintype.card V) (S : Finset V) :
    walkSetMatrix G R (subsetWalkFinset G (Fintype.card V - 1) Sᶜ) =
      (Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m) * G.adjMatrix R *
        Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m)) ^ (Fintype.card V - 1) := by
  have hmask : allOnesVec V R - ∑ m ∈ S, basisVec R m = subsetMaskVec Sᶜ R := by
    rw [← subsetMaskVec_univ, ← subsetMaskVec_eq_sum_basisVec,
      ← subsetMaskVec_sdiff R (Finset.subset_univ S), Finset.compl_eq_univ_sdiff]
  rw [hmask, ← inducedAdjMatrix_eq_diagonal_mul,
    walkSetMatrix_subsetWalkFinset_eq_pow G R (by omega) Sᶜ]

/-- Indexed-intersection formulation of `avoidInterMatrix_eq` for a nonempty finset `S`, valid
when `2 ≤ Fintype.card V`. -/
theorem avoidInterMatrix_inf'_eq (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] (hN : 2 ≤ Fintype.card V) {S : Finset V} (hS : S.Nonempty) :
    walkSetMatrix G R (fun u v ↦ S.inf' hS fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v) =
      (Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m) * G.adjMatrix R *
        Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m)) ^ (Fintype.card V - 1) := by
  have hfun : (fun u v ↦ S.inf' hS fun m ↦ avoidWalkFinset G (Fintype.card V - 1) m u v) =
      subsetWalkFinset G (Fintype.card V - 1) Sᶜ := by
    ext u v w; rw [inf'_avoidWalkFinset_eq G (Fintype.card V - 1) hS u v]
  rw [hfun, avoidInterMatrix_eq G R hN S]

/-- Bax's inclusion-exclusion formula for `pathMatrix G R (Fintype.card V - 1)` over all
subsets `S ⊆ Finset.univ`, valid when `2 ≤ Fintype.card V`. -/
theorem pathMatrix_card_sub_one_eq_bax (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] (hN : 2 ≤ Fintype.card V) :
    pathMatrix G R (Fintype.card V - 1) =
      ∑ S ∈ (Finset.univ : Finset V).powerset, (-1 : R) ^ S.card •
        (Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m) * G.adjMatrix R *
          Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m)) ^ (Fintype.card V - 1) := by
  rw [pathMatrix_card_sub_one_eq_adjMatrix_pow_sub_avoidUnion,
    walkSetMatrix_biUnion_avoidWalkFinset_eq_sum_powerset]
  have hneg :
      -(∑ S ∈ (Finset.univ : Finset V).powerset with S.Nonempty,
          (-1 : R) ^ (S.card + 1) •
            walkSetMatrix G R (subsetWalkFinset G (Fintype.card V - 1) Sᶜ)) =
        ∑ S ∈ (Finset.univ : Finset V).powerset with S.Nonempty,
          (-1 : R) ^ S.card •
            walkSetMatrix G R (subsetWalkFinset G (Fintype.card V - 1) Sᶜ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [← neg_smul, pow_succ, mul_neg_one, neg_neg]
  have hbase :
      G.adjMatrix R ^ (Fintype.card V - 1) =
        ∑ S ∈ (Finset.univ : Finset V).powerset with ¬ S.Nonempty,
          (-1 : R) ^ S.card •
            walkSetMatrix G R (subsetWalkFinset G (Fintype.card V - 1) Sᶜ) := by
    have hfilt : (Finset.univ : Finset V).powerset.filter (¬ ·.Nonempty) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul, Finset.compl_empty,
      ← walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow]
    congr 1; ext u v w; simp [mem_finsetWalkLength_iff]
  rw [sub_eq_add_neg, hneg, hbase, Finset.sum_filter_not_add_sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [avoidInterMatrix_eq G R hN S]

/-- Bax's inclusion-exclusion formula for `pathMatrix G R (Fintype.card V - 1)` grouped by
subset cardinality `m ∈ Finset.range (Fintype.card V)`, valid when `2 ≤ Fintype.card V`. -/
theorem pathMatrix_card_sub_one_eq_bax_powersetCard (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] (hN : 2 ≤ Fintype.card V) :
    pathMatrix G R (Fintype.card V - 1) =
      ∑ m ∈ Finset.range (Fintype.card V), (-1 : R) ^ m •
        ∑ S ∈ (Finset.univ : Finset V).powersetCard m,
          (Matrix.diagonal (allOnesVec V R - ∑ v ∈ S, basisVec R v) * G.adjMatrix R *
            Matrix.diagonal (allOnesVec V R - ∑ v ∈ S, basisVec R v)) ^ (Fintype.card V - 1) := by
  rw [pathMatrix_card_sub_one_eq_bax G R hN]
  have hmap : ∀ S ∈ (Finset.univ : Finset V).powerset,
      S.card ∈ Finset.range (Fintype.card V + 1) :=
    fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_range_succ]
  have hlast :
      ∑ S ∈ (Finset.univ : Finset V).powerset with S.card = Fintype.card V,
        (-1 : R) ^ S.card •
          (Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m) * G.adjMatrix R *
            Matrix.diagonal (allOnesVec V R - ∑ m ∈ S, basisVec R m)) ^
              (Fintype.card V - 1) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (Finset.mem_filter.mp hS).2
    have hpow : (0 : Matrix V V R) ^ (Fintype.card V - 1) = 0 := zero_pow (by omega)
    rw [hSuniv, ← subsetMaskVec_eq_sum_basisVec, subsetMaskVec_univ, sub_self]
    simp [hpow]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  have hfilt : (Finset.univ : Finset V).powerset.filter (·.card = m) =
      (Finset.univ : Finset V).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
  rw [hfilt]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

end AvoidNodeAndHamiltonian

/-! ### 2. Subset Inclusion-Exclusion for General Path Matrices -/

section SubsetInclusionExclusion

variable {V : Type*}

private lemma sum_powerset_neg_one_pow (R : Type*) [DecidableEq V] [Ring R] (T : Finset V) :
    ∑ J ∈ T.powerset, (-1 : R) ^ J.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s has _ =>
    simp only [Finset.insert_ne_empty, ↓reduceIte, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro J hJ1 hJ2
      obtain ⟨J', _, rfl⟩ := Finset.mem_image.mp hJ2
      exact has ((Finset.mem_powerset.mp hJ1) (Finset.mem_insert_self a J'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset V)) := fun J₁ hJ₁ J₂ hJ₂ hEq ↦ by
      have h1 : a ∉ J₁ := fun h ↦ has ((Finset.mem_powerset.mp hJ₁) h)
      have h2 : a ∉ J₂ := fun h ↦ has ((Finset.mem_powerset.mp hJ₂) h)
      exact (Finset.erase_insert h1).symm.trans (hEq ▸ Finset.erase_insert h2)
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have haJ : a ∉ J := fun h ↦ has ((Finset.mem_powerset.mp hJ) h)
    rw [Finset.card_insert_of_notMem haJ, pow_succ, mul_neg_one, add_neg_cancel]

private lemma subset_sum_inclusion_exclusion_entry (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (hScard : S.card = k + 1) (u v : V) :
    (∑ r ∈ Finset.range (k + 1), (-1 : R) ^ r • ∑ J ∈ S.powersetCard r,
      (Matrix.vecMulVec (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x)
        (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x) ⊙ G.adjMatrix R) ^ k) u v =
      (({w ∈ pathFinset G k u v | w.support.toFinset = S}).card : R) := by
  have hterm : ∀ r ∈ Finset.range (k + 1),
      ((-1 : R) ^ r • ∑ J ∈ S.powersetCard r,
        (Matrix.vecMulVec (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x)
          (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x) ⊙ G.adjMatrix R) ^ k) u v =
        ∑ J ∈ S.powersetCard r, (-1 : R) ^ J.card * ((subsetWalkFinset G k (S \ J) u v).card : R) :=
    fun r _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJS := (Finset.mem_powersetCard.mp hJ).1
      rw [← subsetMaskVec_eq_sum_basisVec, ← subsetMaskVec_eq_sum_basisVec,
        ← subsetMaskVec_sdiff R hJS, ← inducedAdjMatrix_def,
        ← walkSetMatrix_subsetWalkFinset_eq_pow G R hk (S \ J), walkSetMatrix_apply,
        (Finset.mem_powersetCard.mp hJ).2]
  rw [Matrix.sum_apply, Finset.sum_congr rfl hterm]
  have hpow :
      (∑ r ∈ Finset.range (k + 1), ∑ J ∈ S.powersetCard r,
          (-1 : R) ^ J.card * ((subsetWalkFinset G k (S \ J) u v).card : R)) =
        ∑ J ∈ S.powerset, (-1 : R) ^ J.card * ((subsetWalkFinset G k (S \ J) u v).card : R) := by
    have hmap : ∀ J ∈ S.powerset, J.card ∈ Finset.range (k + 2) := fun J hJ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hScard ▸ Finset.card_le_card (Finset.mem_powerset.mp hJ)))
    have hlast :
        ∑ J ∈ S.powerset with J.card = k + 1,
          (-1 : R) ^ J.card * ((subsetWalkFinset G k (S \ J) u v).card : R) = 0 :=
      Finset.sum_eq_zero fun J hJ ↦ by
        rw [Finset.mem_filter, Finset.mem_powerset] at hJ
        have hJS : J = S := Finset.eq_of_subset_of_card_le hJ.1 (by omega)
        have hempty : subsetWalkFinset G k (S \ J) u v = ∅ := by
          rw [hJS, Finset.sdiff_self, Finset.eq_empty_iff_forall_notMem]
          exact fun w hw ↦
            Finset.notMem_empty u (((mem_subsetWalkFinset_iff G).mp hw).2 u w.start_mem_support)
        simp [hempty]
    have hfib := (Finset.sum_fiberwise_of_maps_to hmap
      (fun J ↦ (-1 : R) ^ J.card * ((subsetWalkFinset G k (S \ J) u v).card : R))).symm
    rw [Finset.sum_range_succ, hlast, add_zero] at hfib
    rw [hfib]
    exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr (by ext J; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
  rw [hpow]
  have hsub : ∀ J ∈ S.powerset,
      ((subsetWalkFinset G k (S \ J) u v).card : R) =
        ∑ w ∈ subsetWalkFinset G k S u v,
          if J ⊆ S \ w.support.toFinset then (1 : R) else 0 := fun J hJ ↦ by
    rw [← Finset.sum_filter]
    have hfilt : (subsetWalkFinset G k S u v).filter (fun w ↦ J ⊆ S \ w.support.toFinset) =
        subsetWalkFinset G k (S \ J) u v := by
      ext w; rw [Finset.mem_filter, mem_subsetWalkFinset_iff, mem_subsetWalkFinset_iff]
      exact ⟨fun ⟨⟨hl, hwS⟩, hJsub⟩ ↦ ⟨hl, fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨hwS x hx, fun hxJ ↦ (Finset.mem_sdiff.mp (hJsub hxJ)).2 (List.mem_toFinset.mpr hx)⟩⟩,
        fun ⟨hl, hwSJ⟩ ↦ ⟨⟨hl, fun x hx ↦ (Finset.mem_sdiff.mp (hwSJ x hx)).1⟩, fun x hxJ ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hJ) hxJ, fun hxw ↦
            (Finset.mem_sdiff.mp (hwSJ x (List.mem_toFinset.mp hxw))).2 hxJ⟩⟩⟩
    rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  trans ∑ J ∈ S.powerset, (-1 : R) ^ J.card * ∑ w ∈ subsetWalkFinset G k S u v,
      if J ⊆ S \ w.support.toFinset then (1 : R) else 0
  · exact Finset.sum_congr rfl fun J hJ ↦ by rw [hsub J hJ]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ w ∈ subsetWalkFinset G k S u v,
      (∑ J ∈ S.powerset, (-1 : R) ^ J.card *
          if J ⊆ S \ w.support.toFinset then (1 : R) else 0) =
        if w.support.toFinset = S then (1 : R) else 0 := fun w hw ↦ by
    have hwS : w.support.toFinset ⊆ S :=
      fun x hx ↦ ((mem_subsetWalkFinset_iff G).mp hw).2 x (List.mem_toFinset.mp hx)
    have hfilt_pow : S.powerset.filter (fun J ↦ J ⊆ S \ w.support.toFinset) =
        (S \ w.support.toFinset).powerset := by
      ext J; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.trans Finset.sdiff_subset, h⟩⟩
    have hsplit : (∑ J ∈ S.powerset, (-1 : R) ^ J.card *
          if J ⊆ S \ w.support.toFinset then (1 : R) else 0) =
        ∑ J ∈ (S \ w.support.toFinset).powerset, (-1 : R) ^ J.card := by
      rw [← hfilt_pow, Finset.sum_filter]
      exact Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp
    rw [hsplit, sum_powerset_neg_one_pow]; simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases heq : S ⊆ w.support.toFinset
    · simp [Finset.Subset.antisymm hwS heq]
    · simp [heq, show w.support.toFinset ≠ S from fun h ↦ heq (h ▸ Finset.Subset.refl S)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext w
  simp only [Finset.mem_filter, mem_subsetWalkFinset_iff, mem_pathFinset_iff]
  refine ⟨fun ⟨⟨hl, _⟩, heq⟩ ↦ ⟨⟨Walk.IsPath.mk' ?_, hl⟩, heq⟩,
    fun ⟨⟨_, hl⟩, heq⟩ ↦ ⟨⟨hl, fun x hx ↦ heq ▸ List.mem_toFinset.mpr hx⟩, heq⟩⟩
  have hcard : w.support.toFinset.card = w.support.length := by
    rw [heq, hScard, Walk.length_support, hl]
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  simpa using hcard

/-- General inclusion-exclusion formula for `pathMatrix G R k` (`1 ≤ k`) over all
`(k + 1)`-subsets `S ⊆ Finset.univ` and deleted subsets `J ⊆ S` of cardinality `r ≤ k`. -/
theorem pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard (k + 1),
        ∑ r ∈ Finset.range (k + 1), (-1 : R) ^ r • ∑ J ∈ S.powersetCard r,
          (Matrix.vecMulVec (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v)
            (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v) ⊙ G.adjMatrix R) ^ k := by
  ext u v
  rw [pathMatrix_apply, Matrix.sum_apply]
  have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard (k + 1),
      (∑ r ∈ Finset.range (k + 1), (-1 : R) ^ r • ∑ J ∈ S.powersetCard r,
        (Matrix.vecMulVec (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x)
          (∑ x ∈ S, basisVec R x - ∑ x ∈ J, basisVec R x) ⊙ G.adjMatrix R) ^ k) u v =
        (({w ∈ pathFinset G k u v | w.support.toFinset = S}).card : R) :=
    fun S hS ↦ subset_sum_inclusion_exclusion_entry G R hk (Finset.mem_powersetCard.mp hS).2 u v
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  have hpart : pathFinset G k u v =
      ((Finset.univ : Finset V).powersetCard (k + 1)).biUnion
        fun S ↦ {w ∈ pathFinset G k u v | w.support.toFinset = S} := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun ⟨S, _, hw, _⟩ ↦ hw⟩
    have hw' := (mem_pathFinset_iff G).mp hw
    exact ⟨w.support.toFinset,
      by rw [List.toFinset_card_of_nodup hw'.1.support_nodup, Walk.length_support, hw'.2], hw, rfl⟩
  have hdisj :
      (((Finset.univ : Finset V).powersetCard (k + 1) : Finset (Finset V)) :
          Set (Finset V)).PairwiseDisjoint
        fun S ↦ {w ∈ pathFinset G k u v | w.support.toFinset = S} :=
    fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  nth_rw 1 [hpart]
  rw [Finset.card_biUnion hdisj]

/-- Truncated variant of `pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion` omitting `r = k`,
where the `(|S \ J| = 1)` masked adjacency power vanishes for `1 ≤ k`. -/
theorem pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion_lt (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard (k + 1),
        ∑ r ∈ Finset.range k, (-1 : R) ^ r • ∑ J ∈ S.powersetCard r,
          (Matrix.vecMulVec (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v)
            (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v) ⊙ G.adjMatrix R) ^ k := by
  rw [pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion G R hk]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.sum_range_succ]
  have hScard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
  have hzero :
      (-1 : R) ^ k • ∑ J ∈ S.powersetCard k,
        (Matrix.vecMulVec (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v)
          (∑ v ∈ S, basisVec R v - ∑ v ∈ J, basisVec R v) ⊙ G.adjMatrix R) ^ k = 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hJS : J ⊆ S := (Finset.mem_powersetCard.mp hJ).1
    have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
    rw [← subsetMaskVec_eq_sum_basisVec, ← subsetMaskVec_eq_sum_basisVec,
      ← subsetMaskVec_sdiff R hJS, ← inducedAdjMatrix_def,
      inducedAdjMatrix_pow_eq_zero_of_card_le_one G R hk
        (by rw [Finset.card_sdiff_of_subset hJS]; omega),
      smul_zero]
  rw [hzero, add_zero]

private lemma strictMono_eq_of_range_eq {m N : ℕ} {g₁ g₂ : Fin m → Fin N}
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (hrange : Set.range g₁ = Set.range g₂) :
    g₁ = g₂ := by
  ext ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let i : Fin m := ⟨n, hn⟩
    suffices h : g₁ i = g₂ i from congrArg Fin.val h
    have hi₁ : g₁ i ∈ Set.range g₂ := hrange ▸ Set.mem_range_self i
    obtain ⟨j₂, hj₂⟩ := hi₁
    have hnot_lt : ¬ j₂ < i := fun hlt ↦
      (ne_of_lt hlt) (hg₁.injective ((Fin.ext (ih j₂.1 hlt j₂.2)).trans hj₂))
    have hi₂ : g₂ i ∈ Set.range g₁ := hrange.symm ▸ Set.mem_range_self i
    obtain ⟨j₁, hj₁⟩ := hi₂
    have hnot_lt₁ : ¬ j₁ < i := fun hlt ↦
      (ne_of_lt hlt) (hg₂.injective ((Fin.ext (ih j₁.1 hlt j₁.2)).symm.trans hj₁))
    have hnot_gt : ¬ i < j₂ := by
      intro hgt
      have hle₁ : i ≤ j₁ := Nat.not_lt.mp hnot_lt₁
      rcases eq_or_lt_of_le hle₁ with rfl | hgt₁
      · exact (ne_of_gt hgt) (hg₂.injective (hj₂.trans hj₁))
      · have hlt_val : g₁ i < g₂ j₂ := calc
          g₁ i < g₁ j₁ := hg₁ hgt₁
          _ = g₂ i := hj₁
          _ < g₂ j₂ := hg₂ hgt
        exact lt_irrefl _ (hj₂ ▸ hlt_val)
    have hjeq : j₂ = i := le_antisymm (Nat.not_lt.mp hnot_gt) (Nat.not_lt.mp hnot_lt)
    exact (hjeq ▸ hj₂).symm

private lemma orderEmbOfFin_image_eq {N k : ℕ} {f : Fin (k + 1) → Fin N} (hf : StrictMono f)
    (hcard : (Finset.univ.image f).card = k + 1) :
    ((Finset.univ.image f).orderEmbOfFin hcard : Fin (k + 1) → Fin N) = f := by
  let e : Fin (k + 1) ↪o Fin N := (Finset.univ.image f).orderEmbOfFin hcard
  refine strictMono_eq_of_range_eq e.strictMono hf ?_
  rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Reformulation of `pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion` on `Fin N` indexed
by strictly increasing `(k + 1)`-tuples `f : Fin (k + 1) → Fin N` (`0 ≤ f 0 < ⋯ < f k ≤ N - 1`)
and index subsets `J ⊆ Fin (k + 1)` of cardinality `r ≤ k`, repairing the mixed `0`/`1`-based
upper bound `N` in  to `N - 1`. -/
theorem pathMatrix_eq_sum_strictMono_sub_inclusion_exclusion {N : ℕ} (G : SimpleGraph (Fin N))
    (R : Type*) [DecidableRel G.Adj] [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    pathMatrix G R k =
      ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Fin N)).filter StrictMono,
        ∑ r ∈ Finset.range (k + 1), (-1 : R) ^ r •
          ∑ J ∈ (Finset.univ : Finset (Fin (k + 1))).powersetCard r,
            (Matrix.vecMulVec
                (∑ z : Fin (k + 1), basisVec R (f z) - ∑ q ∈ J, basisVec R (f q))
                (∑ z : Fin (k + 1), basisVec R (f z) - ∑ q ∈ J, basisVec R (f q)) ⊙
              G.adjMatrix R) ^ k := by
  rw [pathMatrix_eq_sum_powersetCard_sub_inclusion_exclusion G R hk]
  refine Finset.sum_bij
    (fun S hS ↦ (S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2 : Fin (k + 1) → Fin N))
    ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.orderEmbOfFin _).strictMono⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    apply Finset.coe_injective
    rw [← Finset.range_orderEmbOfFin S₁ (Finset.mem_powersetCard.mp hS₁).2,
      ← Finset.range_orderEmbOfFin S₂ (Finset.mem_powersetCard.mp hS₂).2, hEq]
  · intro f hf
    have hmono : StrictMono f := (Finset.mem_filter.mp hf).2
    let S : Finset (Fin N) := Finset.univ.image f
    have hScard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
      orderEmbOfFin_image_eq hmono hScard⟩
  · intro S hS
    have hScard : S.card = k + 1 := (Finset.mem_powersetCard.mp hS).2
    let e : Fin (k + 1) ↪o Fin N := S.orderEmbOfFin hScard
    have hS_img : Finset.univ.image (e : Fin (k + 1) → Fin N) = S := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact Finset.range_orderEmbOfFin S hScard
    have hsumS : ∑ v ∈ S, basisVec R v = ∑ z : Fin (k + 1), basisVec R (e z) := by
      rw [← hS_img, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    symm
    refine Finset.sum_bij (fun J _ ↦ J.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_powersetCard] at hJ ⊢
      refine ⟨?_, by rw [Finset.card_map, hJ.2]⟩
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hx
      rw [← hS_img]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
    · intro J₁ _ J₂ _ hEq
      exact Finset.map_injective e.toEmbedding hEq
    · intro J' hJ'
      rw [Finset.mem_powersetCard] at hJ'
      let J : Finset (Fin (k + 1)) := Finset.univ.filter fun q ↦ e q ∈ J'
      have hmap : J.map e.toEmbedding = J' := by
        ext x
        simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro ⟨q, hq, rfl⟩
          exact hq
        · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hS_img.symm ▸ hJ'.1 hx)
          exact ⟨q, hx, rfl⟩
      exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J,
        by rw [← Finset.card_map e.toEmbedding, hmap, hJ'.2]⟩, hmap⟩
    · intro J _
      rw [hsumS, Finset.sum_map]
      rfl

end SubsetInclusionExclusion

end Papers.arxiv_2209_08840
