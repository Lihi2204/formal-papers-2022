module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Simplicial Homology, Clique Complexes, and the Euler-Poincaré Formula

Foundations for Section 2 and Section 3 (Theorem 3, Euler-Poincaré) of
Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data
Analysis* (`arXiv:2209.14286`).

## Main definitions

* `Papers.arxiv_2209_14286.cliqueComplex`: the clique (flag / Vietoris-Rips) simplicial complex
  `Cl(G)` of a simple graph `G`.
* `Papers.arxiv_2209_14286.kSimplices`, `Papers.arxiv_2209_14286.simplexCount`: the finite set
  and count `|S_k|` of `k`-simplices (`(k + 1)`-element faces) of a finite simplicial complex.
* `Papers.arxiv_2209_14286.eulerChar`: the Euler characteristic `χ(S) = ∑ (-1)^k |S_k|`.
* `Papers.arxiv_2209_14286.simplicialBettiNumber`: the `k`-th Betti number `β_k(S)` defined as
  the vector-space dimension of the `k`-th homology of `TauCeti.orderedSimplicialChainComplex`.

## Main results

* `Papers.arxiv_2209_14286.simplicialBettiNumber_eq_tauCeti_bettiNumber`: equality with the
  singular Betti number `TauCeti.bettiNumber` of the geometric realization (yielding vertex-order
  invariance `simplicialBettiNumber_congr_order`).
* `Papers.arxiv_2209_14286.simplicialBettiNumber_zero_eq` and
  `Papers.arxiv_2209_14286.simplicialBettiNumber_succ_eq`: explicit rank-nullity formulas for
  `β_k`.
* `Papers.arxiv_2209_14286.euler_poincare`: Theorem 3 (Euler-Poincaré formula)
  `χ(S) = ∑_{k=0}^{n-1} (-1)^k β_k`.
* `Papers.arxiv_2209_14286.eulerChar_eq_sum_faces` and `Papers.arxiv_2209_14286.eulerChar_top`:
  face-sum identity and `χ(Δ^{n-1}) = 1`.
-/

public section

namespace Papers.arxiv_2209_14286

open CategoryTheory

section CliqueComplex

variable {V : Type*}

/-- The clique (flag) complex `Cl(G)` of a simple graph `G`: its faces are the nonempty finite
cliques of `G` (identifying `(k + 1)`-cliques with `k`-simplices). -/
def cliqueComplex (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ G.IsClique (s : Set V)}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun b hbs hb => ⟨hb, hs.2.subset (Finset.coe_subset.mpr hbs)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp [SimpleGraph.isClique_iff]⟩

/-- Membership in the clique complex `Cl(G)` is equivalent to being a nonempty clique of `G`. -/
theorem mem_cliqueComplex_iff {G : SimpleGraph V} {s : Finset V} :
    s ∈ cliqueComplex G ↔ s.Nonempty ∧ G.IsClique (s : Set V) :=
  Iff.rfl

/-- The clique complex of the complete graph is the full simplex `⊤`. -/
@[simp]
theorem cliqueComplex_top : cliqueComplex (⊤ : SimpleGraph V) = ⊤ := by
  refine SetLike.ext fun s => ?_
  rw [mem_cliqueComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  refine ⟨And.left, fun hs => ⟨hs, fun x _ y _ hxy => hxy⟩⟩

/-- The clique complex of the edgeless graph is the discrete `0`-dimensional complex `⊥`. -/
@[simp]
theorem cliqueComplex_bot : cliqueComplex (⊥ : SimpleGraph V) = ⊥ := by
  refine SetLike.ext fun s => ?_
  rw [mem_cliqueComplex_iff, TauCeti.AbstractSimplicialComplex.mem_bot]
  constructor
  · rintro ⟨⟨v, hv⟩, hcl⟩
    refine ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => ?_⟩⟩
    by_contra hne
    exact hcl hw hv hne
  · rintro ⟨v, rfl⟩
    exact ⟨Finset.singleton_nonempty v, by simp [SimpleGraph.isClique_iff]⟩

end CliqueComplex

section SimplexCounts

variable {V : Type*} [Fintype V]

/-- The finite set `S_k` of `k`-simplices (`(k + 1)`-element faces) of a finite simplicial
complex `K`. -/
noncomputable def kSimplices (K : PreAbstractSimplicialComplex V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun s : Finset V => s ∈ K ∧ s.card = k + 1

/-- Membership in `kSimplices K k`. -/
theorem mem_kSimplices_iff {K : PreAbstractSimplicialComplex V} {k : ℕ} {s : Finset V} :
    s ∈ kSimplices K k ↔ s ∈ K ∧ s.card = k + 1 := by
  classical
  simp [kSimplices]

/-- The number `|S_k|` of `k`-simplices of a finite simplicial complex `K`. -/
@[expose] noncomputable def simplexCount (K : PreAbstractSimplicialComplex V) (k : ℕ) : ℕ :=
  (kSimplices K k).card

/-- Characterization of `simplexCount K k` as the cardinality of `kSimplices K k`. -/
theorem simplexCount_eq_card_kSimplices (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    simplexCount K k = (kSimplices K k).card :=
  rfl

/-- The `k`-simplices of a complex form a subset of all `(k + 1)`-element subsets of `V`, so
`|S_k| ≤ choose |V| (k + 1)`. -/
theorem simplexCount_le_choose (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    simplexCount K k ≤ Nat.choose (Fintype.card V) (k + 1) := by
  classical
  calc simplexCount K k
      = (kSimplices K k).card := rfl
    _ ≤ (Finset.powersetCard (k + 1) (Finset.univ : Finset V)).card := by
        refine Finset.card_le_card fun s hs => ?_
        rw [mem_kSimplices_iff] at hs
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.2⟩
    _ = Nat.choose (Fintype.card V) (k + 1) := by simp

/-- There are no `k`-simplices when `k ≥ |V|`. -/
theorem simplexCount_eq_zero_of_card_le (K : PreAbstractSimplicialComplex V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : simplexCount K k = 0 := by
  have hle := simplexCount_le_choose K k
  rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
  omega

/-- The full simplex `⊤` on `V` has `choose |V| (k + 1)` `k`-simplices. -/
theorem simplexCount_top (k : ℕ) :
    simplexCount (⊤ : PreAbstractSimplicialComplex V) k =
      Nat.choose (Fintype.card V) (k + 1) := by
  classical
  have hEq : kSimplices (⊤ : PreAbstractSimplicialComplex V) k =
      Finset.powersetCard (k + 1) (Finset.univ : Finset V) := by
    ext s
    rw [mem_kSimplices_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, hcard⟩
      exact ⟨Finset.subset_univ s, hcard⟩
    · rintro ⟨_, hcard⟩
      exact ⟨Finset.card_pos.mp (by omega), hcard⟩
  rw [simplexCount, hEq, Finset.card_powersetCard, Finset.card_univ]

/-- Bijection between `AbstractSimplicialComplex.RealizationCell K k` and `kSimplices K k`. -/
noncomputable def realizationCellEquivKSimplices (K : AbstractSimplicialComplex V) (k : ℕ) :
    AbstractSimplicialComplex.RealizationCell K k ≃
      kSimplices K.toPreAbstractSimplicialComplex k where
  toFun c := ⟨c.1.1, mem_kSimplices_iff.mpr ⟨c.1.2, c.2⟩⟩
  invFun s :=
    let hs := mem_kSimplices_iff.mp s.2
    ⟨⟨s.1, hs.1⟩, hs.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of `k`-cells of `K` equals `simplexCount K k`. -/
theorem card_realizationCell_eq_simplexCount (K : AbstractSimplicialComplex V) (k : ℕ) :
    Nat.card (AbstractSimplicialComplex.RealizationCell K k) =
      simplexCount K.toPreAbstractSimplicialComplex k := by
  classical
  rw [Nat.card_congr (realizationCellEquivKSimplices K k), Nat.card_eq_fintype_card,
    Fintype.card_coe, simplexCount]

/-- The Euler characteristic `χ(S) = ∑_{k=0}^{n-1} (-1)^k |S_k|` of a finite simplicial complex
`S` on `n = |V|` vertices. -/
@[expose] noncomputable def eulerChar (K : PreAbstractSimplicialComplex V) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card V), (-1 : ℤ) ^ k * (simplexCount K k : ℤ)

/-- Expansion of `eulerChar K` as the alternating sum of `simplexCount K k`. -/
theorem eulerChar_eq_sum_simplexCount (K : PreAbstractSimplicialComplex V) :
    eulerChar K =
      ∑ k ∈ Finset.range (Fintype.card V), (-1 : ℤ) ^ k * (simplexCount K k : ℤ) :=
  rfl

/-- The finite set of all faces of a finite simplicial complex `K`. -/
noncomputable def allFaces (K : PreAbstractSimplicialComplex V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun s : Finset V => s ∈ K

/-- Membership in `allFaces K`. -/
theorem mem_allFaces_iff {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    s ∈ allFaces K ↔ s ∈ K := by
  classical
  simp [allFaces]

/-- Equivalent face-sum representation `χ(S) = ∑_{s ∈ S} (-1)^{|s| - 1}`. -/
theorem eulerChar_eq_sum_faces (K : PreAbstractSimplicialComplex V) :
    eulerChar K = ∑ s ∈ allFaces K, (-1 : ℤ) ^ (s.card - 1) := by
  classical
  unfold eulerChar simplexCount
  have hpart :
      allFaces K =
        (Finset.range (Fintype.card V)).biUnion (fun k => kSimplices K k) := by
    ext s
    simp only [mem_allFaces_iff, Finset.mem_biUnion, Finset.mem_range, mem_kSimplices_iff]
    constructor
    · intro hs
      have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
      have hpos : 0 < s.card := Finset.card_pos.mpr hne
      have hle : s.card ≤ Fintype.card V := Finset.card_le_univ s
      exact ⟨s.card - 1, by omega, hs, by omega⟩
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Fintype.card V)) : Set ℕ)
      (fun k => kSimplices K k) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun s hsi hsj => hij ?_
    have hi := (mem_kSimplices_iff.mp hsi).2
    have hj := (mem_kSimplices_iff.mp hsj).2
    omega
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ s ∈ kSimplices K k, (-1 : ℤ) ^ (s.card - 1) = (-1 : ℤ) ^ k := fun s hs => by
    rw [(mem_kSimplices_iff.mp hs).2]
    simp
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The Euler characteristic of the full simplex on a nonempty finite vertex set equals `1`. -/
theorem eulerChar_top [Nonempty V] :
    eulerChar (⊤ : PreAbstractSimplicialComplex V) = 1 := by
  unfold eulerChar
  simp_rw [simplexCount_top]
  set n := Fintype.card V with hn_def
  have hn : 0 < n := Fintype.card_pos
  have hbinom : ∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) = 0 := by
    have h := add_pow (-1 : ℤ) (1 : ℤ) n
    simp only [neg_add_cancel, zero_pow (Nat.ne_of_gt hn), one_pow, mul_one] at h
    exact h.symm
  rw [Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbinom
  have hshift :
      ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) * (Nat.choose n (k + 1) : ℤ) =
        - ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (Nat.choose n (k + 1) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring
  rw [hshift] at hbinom
  omega

/-- The clique complex of a nonempty finite complete graph has Euler characteristic `1`. -/
theorem eulerChar_cliqueComplex_top [Nonempty V] :
    eulerChar (cliqueComplex (⊤ : SimpleGraph V)).toPreAbstractSimplicialComplex = 1 := by
  rw [cliqueComplex_top, AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
  exact eulerChar_top

end SimplexCounts

section BettiAndEulerPoincare

universe u v

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
variable (𝕜 : Type v) [Field 𝕜]

/-- The `k`-th simplicial Betti number `β_k(K)` over a field `𝕜`, defined as the dimension of the
`k`-th homology space of `TauCeti.orderedSimplicialChainComplex K 𝕜`. -/
noncomputable def simplicialBettiNumber (k : ℕ) : ℕ :=
  Module.finrank 𝕜 ((TauCeti.orderedSimplicialChainComplex K 𝕜).homology k)

end BettiAndEulerPoincare

section SameUniverseBetti

universe u

/-- Over a field in the same universe as the vertices, `simplicialBettiNumber` agrees with the
singular Betti number `TauCeti.bettiNumber` of the geometric realization `K.Realization`. -/
theorem simplicialBettiNumber_eq_tauCeti_bettiNumber {V : Type u} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    simplicialBettiNumber K 𝕜 k = TauCeti.bettiNumber 𝕜 (K.Realization) k := by
  rw [simplicialBettiNumber, TauCeti.bettiNumber_def]
  exact LinearEquiv.finrank_eq
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology (K := K) (R := 𝕜) k).toLinearEquiv

/-- Simplicial Betti numbers are independent of the linear ordering chosen on the vertex set. -/
theorem simplicialBettiNumber_congr_order {V : Type u} (o₁ o₂ : LinearOrder V)
    (K : AbstractSimplicialComplex V) (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    @simplicialBettiNumber V o₁ K 𝕜 _ k = @simplicialBettiNumber V o₂ K 𝕜 _ k := by
  rw [@simplicialBettiNumber_eq_tauCeti_bettiNumber V o₁ K 𝕜 _ k,
    @simplicialBettiNumber_eq_tauCeti_bettiNumber V o₂ K 𝕜 _ k]

end SameUniverseBetti

section BettiAndEulerPoincare

universe u v

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
variable (𝕜 : Type v) [Field 𝕜]

/-- Explicit linear-algebraic rank-nullity formula for `β_0(K)` on a finite vertex set:
`β_0(K) = |S_0| - rank(∂_1)`. -/
theorem simplicialBettiNumber_zero_eq [Fintype V] :
    simplicialBettiNumber K 𝕜 0 =
      simplexCount K.toPreAbstractSimplicialComplex 0 -
        Module.finrank 𝕜
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)) := by
  classical
  let C := TauCeti.orderedSimplicialChainComplex K 𝕜
  have hfin_cell : Fintype (AbstractSimplicialComplex.RealizationCell K 0) :=
    Fintype.ofEquiv _ (realizationCellEquivKSimplices K 0).symm
  have hfin_X0 : Module.Finite 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 0) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne)
  let S : ShortComplex (ModuleCat.{max u v} 𝕜) :=
    ShortComplex.moduleCatMk (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)
      (0 : TauCeti.OrderedSimplicialChain K 𝕜 0 →ₗ[𝕜] TauCeti.OrderedSimplicialChain K 𝕜 0)
      (by simp)
  have hisoS : C.sc' 1 0 0 ≅ S :=
    ShortComplex.isoMk
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 1))
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 0))
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 0))
      (by
        change (eqToIso _).hom ≫ S.f = (C.d 1 0) ≫ (eqToIso _).hom
        simp only [C, S, TauCeti.orderedSimplicialChainComplex_d, eqToIso, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id, ShortComplex.moduleCatMk])
      (by
        change (eqToIso _).hom ≫ S.g = (C.d 0 0) ≫ (eqToIso _).hom
        rw [C.shape 0 0 (by simp), Limits.zero_comp]
        have hg0 : S.g = 0 := rfl
        rw [hg0, Limits.comp_zero])
  have hiso : C.homology 0 ≅ S.moduleCatLeftHomologyData.H :=
    (C.homologyIsoSc' 1 0 0 (by simp) (by simp)).trans
      ((ShortComplex.homologyMapIso hisoS).trans S.moduleCatHomologyIso)
  have hdim_eq : simplicialBettiNumber K 𝕜 0 =
      Module.finrank 𝕜 (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) := by
    rw [simplicialBettiNumber]
    exact LinearEquiv.finrank_eq hiso.toLinearEquiv
  have hker_top : LinearMap.ker S.g.hom = ⊤ := LinearMap.ker_zero
  have hdim_X0 : Module.finrank 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 0) =
      simplexCount K.toPreAbstractSimplicialComplex 0 := by
    rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
      card_realizationCell_eq_simplexCount]
  have hdim_ker : Module.finrank 𝕜 (LinearMap.ker S.g.hom) =
      simplexCount K.toPreAbstractSimplicialComplex 0 := by
    rw [hker_top, finrank_top]
    exact hdim_X0
  have hrange_eq : Module.finrank 𝕜 (LinearMap.range S.moduleCatToCycles) =
      Module.finrank 𝕜
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)) := by
    have hcomp : (LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles = S.f.hom := rfl
    have hmap : LinearMap.range S.f.hom =
        Submodule.map (LinearMap.ker S.g.hom).subtype (LinearMap.range S.moduleCatToCycles) := by
      rw [← hcomp, LinearMap.range_comp]
    rw [← Submodule.finrank_map_subtype_eq, ← hmap]
    rfl
  have : Module.Finite 𝕜 S.X₂ := hfin_X0
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  rw [hdim_eq]
  omega

/-- Explicit linear-algebraic rank-nullity formula for `β_{k+1}(K)` on a finite vertex set:
`β_{k+1}(K) = nullity(∂_{k+1}) - rank(∂_{k+2})`. -/
theorem simplicialBettiNumber_succ_eq [Finite V] (k : ℕ) :
    simplicialBettiNumber K 𝕜 (k + 1) =
      Module.finrank 𝕜 (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k)) -
        Module.finrank 𝕜
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let C := TauCeti.orderedSimplicialChainComplex K 𝕜
  have hfin_cell : Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1)) :=
    Fintype.ofEquiv _ (realizationCellEquivKSimplices K (k + 1)).symm
  have hfin_Xk : Module.Finite 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 (k + 1)) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne)
  let S : ShortComplex (ModuleCat.{max u v} 𝕜) :=
    ShortComplex.moduleCatMk
      (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1))
      (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k)
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) 𝕜 k)
  have hisoS : C.sc' (k + 2) (k + 1) k ≅ S :=
    ShortComplex.isoMk
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 (k + 2)))
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 (k + 1)))
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) 𝕜 k))
      (by
        change (eqToIso _).hom ≫ S.f = (C.d (k + 2) (k + 1)) ≫ (eqToIso _).hom
        simp only [C, S, TauCeti.orderedSimplicialChainComplex_d, eqToIso, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id, ShortComplex.moduleCatMk])
      (by
        change (eqToIso _).hom ≫ S.g = (C.d (k + 1) k) ≫ (eqToIso _).hom
        simp only [C, S, TauCeti.orderedSimplicialChainComplex_d, eqToIso, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id, ShortComplex.moduleCatMk])
  have hiso : C.homology (k + 1) ≅ S.moduleCatLeftHomologyData.H :=
    (C.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)).trans
      ((ShortComplex.homologyMapIso hisoS).trans S.moduleCatHomologyIso)
  have hdim_eq : simplicialBettiNumber K 𝕜 (k + 1) =
      Module.finrank 𝕜 (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) := by
    rw [simplicialBettiNumber]
    exact LinearEquiv.finrank_eq hiso.toLinearEquiv
  have hrange_eq : Module.finrank 𝕜 (LinearMap.range S.moduleCatToCycles) =
      Module.finrank 𝕜
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1))) := by
    have hcomp : (LinearMap.ker S.g.hom).subtype.comp S.moduleCatToCycles = S.f.hom := rfl
    have hmap : LinearMap.range S.f.hom =
        Submodule.map (LinearMap.ker S.g.hom).subtype (LinearMap.range S.moduleCatToCycles) := by
      rw [← hcomp, LinearMap.range_comp]
    rw [← Submodule.finrank_map_subtype_eq, ← hmap]
    rfl
  have : Module.Finite 𝕜 S.X₂ := hfin_Xk
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  rw [hdim_eq]
  change Module.finrank 𝕜 _ =
    Module.finrank 𝕜 (LinearMap.ker S.g.hom) -
      Module.finrank 𝕜
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (k + 1)))
  omega

/-- Every Betti number is bounded above by the number of `k`-simplices: `β_k(K) ≤ |S_k|`. -/
theorem simplicialBettiNumber_le_simplexCount [Fintype V] (k : ℕ) :
    simplicialBettiNumber K 𝕜 k ≤ simplexCount K.toPreAbstractSimplicialComplex k := by
  classical
  cases k with
  | zero =>
    rw [simplicialBettiNumber_zero_eq]
    exact Nat.sub_le _ _
  | succ k =>
    rw [simplicialBettiNumber_succ_eq]
    have hfin_cell : Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1)) :=
      Fintype.ofEquiv _ (realizationCellEquivKSimplices K (k + 1)).symm
    have hfin_Xk : Module.Finite 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 (k + 1)) :=
      Module.Finite.of_basis (Finsupp.basisSingleOne)
    have hker_le :
        Module.finrank 𝕜 (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 k)) ≤
          Module.finrank 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 (k + 1)) :=
      Submodule.finrank_le _
    rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
      card_realizationCell_eq_simplexCount] at hker_le
    omega

/-- All Betti numbers vanish in degrees `k ≥ |V|`. -/
theorem simplicialBettiNumber_eq_zero_of_card_le [Fintype V] {k : ℕ}
    (hk : Fintype.card V ≤ k) : simplicialBettiNumber K 𝕜 k = 0 := by
  have hle := simplicialBettiNumber_le_simplexCount K 𝕜 k
  rw [simplexCount_eq_zero_of_card_le _ hk] at hle
  omega

/-- **Theorem 3 (Euler-Poincaré formula)** (`main.tex:349-357`):
for any finite abstract simplicial complex `K` on `n = |V|` vertices and any coefficient field `𝕜`,
`χ(K) = ∑_{k=0}^{n-1} (-1)^k β_k(K)`. -/
theorem euler_poincare [Fintype V] :
    eulerChar K.toPreAbstractSimplicialComplex =
      ∑ k ∈ Finset.range (Fintype.card V),
        (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ) := by
  classical
  let n := Fintype.card V
  let r : ℕ → ℤ := fun k =>
    match k with
    | 0 => 0
    | m + 1 =>
      (Module.finrank 𝕜
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 m)) : ℤ)
  have hr_eq : ∀ k : ℕ,
      (simplexCount K.toPreAbstractSimplicialComplex k : ℤ) -
        (simplicialBettiNumber K 𝕜 k : ℤ) = r k + r (k + 1) := by
    intro k
    have hfin_cell : Fintype (AbstractSimplicialComplex.RealizationCell K k) :=
      Fintype.ofEquiv _ (realizationCellEquivKSimplices K k).symm
    have hfin_Xk : Module.Finite 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 k) :=
      Module.Finite.of_basis (Finsupp.basisSingleOne)
    have hdim_Xk : Module.finrank 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 k) =
        simplexCount K.toPreAbstractSimplicialComplex k := by
      rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
        card_realizationCell_eq_simplexCount]
    cases k with
    | zero =>
      have h0 := simplicialBettiNumber_zero_eq K 𝕜
      have hle :
          Module.finrank 𝕜
            (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 0)) ≤
          simplexCount K.toPreAbstractSimplicialComplex 0 := by
        rw [← hdim_Xk]
        exact Submodule.finrank_le _
      simp only [r, zero_add]
      omega
    | succ m =>
      have hsucc := simplicialBettiNumber_succ_eq K 𝕜 m
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 m)
      have hsub : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (m + 1)) ≤
          LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 m) := by
        rw [LinearMap.range_le_ker_iff]
        exact TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) 𝕜 m
      have hle :
          Module.finrank 𝕜
            (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 (m + 1))) ≤
          Module.finrank 𝕜
            (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 m)) :=
        Submodule.finrank_mono hsub
      simp only [r]
      omega
  have hr_top : r n = 0 := by
    cases hn : n with
    | zero => rfl
    | succ m =>
      simp only [r, Nat.cast_eq_zero]
      have hcard_zero : simplexCount K.toPreAbstractSimplicialComplex (m + 1) = 0 :=
        simplexCount_eq_zero_of_card_le _ (by omega)
      have hfin_cell : Fintype (AbstractSimplicialComplex.RealizationCell K (m + 1)) :=
        Fintype.ofEquiv _ (realizationCellEquivKSimplices K (m + 1)).symm
      have hdim_zero : Module.finrank 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 (m + 1)) = 0 := by
        rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
          card_realizationCell_eq_simplexCount, hcard_zero]
      have hfin_Xm : Module.Finite 𝕜 (TauCeti.OrderedSimplicialChain K 𝕜 (m + 1)) :=
        Module.Finite.of_basis (Finsupp.basisSingleOne)
      have hle := LinearMap.finrank_range_le
        (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝕜 m)
      omega
  have hdiff :
      eulerChar K.toPreAbstractSimplicialComplex -
        ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ) = 0 := by
    unfold eulerChar
    rw [← Finset.sum_sub_distrib]
    have hrew :
        ∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ k * (simplexCount K.toPreAbstractSimplicialComplex k : ℤ) -
              (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ)) =
          ∑ k ∈ Finset.range n, ((-1 : ℤ) ^ k * r k - (-1 : ℤ) ^ (k + 1) * r (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := hr_eq k
      rw [pow_succ]
      linear_combination (-1 : ℤ) ^ k * h
    rw [hrew, Finset.sum_range_sub' (fun k => (-1 : ℤ) ^ k * r k) n]
    simp [r, hr_top]
  dsimp only [n] at hdiff
  omega

end BettiAndEulerPoincare

end Papers.arxiv_2209_14286
