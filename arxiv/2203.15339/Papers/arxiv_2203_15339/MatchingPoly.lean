module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2203_15339.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Weighted, Unweighted, Clark–Cooper, and Laplacian Matching Polynomials

Finite matching counts, the univariate weighted matching polynomial `μ(H, w, x)`, monicity and
exact degree `|V(H)|`, the unweighted matching polynomial `μ(H, x)`, the Clark–Cooper polynomial
`φ(H, x)` and factorization `μ(H, x) = x^{n - k m(H)} φ(H, x)`, and the Laplacian and signless
Laplacian matching polynomials (`arXiv:2203.15339`, Section 1, proved under standard Lean axioms).

## Main declarations
- **Matching counts and bounds**: `finMatchingNum`, `matchingCount`, `finite_of_isMatching`,
  `finite_setOf_isMatching`, `exists_isMatching_ncard_eq_finMatchingNum`,
  `mul_finMatchingNum_le_order`.
- **Weighted matching polynomial**: `weightedMatchingPoly`, `eval_weightedMatchingPoly`,
  `map_weightedMatchingPoly`, `monic_weightedMatchingPoly`, `degree_weightedMatchingPoly`,
  `natDegree_weightedMatchingPoly`, `map_ofReal_weightedMatchingPoly`.
- **Unweighted, Clark–Cooper, and Laplacian specializations**: `unweightedMatchingPoly`,
  `clarkCooperPoly`, `unweightedMatchingPoly_eq_X_pow_mul_clarkCooperPoly`, `lapMatchingPoly`,
  `lapMatchingPoly_eq`, `signlessLapMatchingPoly`, `signlessLapMatchingPoly_eq`.

## Source correspondence
`main.tex`: Section 1 (lines 181–183, 203–215, 255–266).

## Formalization Notes
None.
-/

public section
open scoped Finset Polynomial

namespace Papers.arxiv_2203_15339

open Hypergraph

section WeightedMatchingPoly
variable {V : Type*}

/-- Natural matching number `m(H) : ℕ` (`ENat.toNat H.matchingNum`). -/
noncomputable def finMatchingNum (H : Hypergraph V) : ℕ := ENat.toNat H.matchingNum

lemma finMatchingNum_def (H : Hypergraph V) : finMatchingNum H = ENat.toNat H.matchingNum := by rfl

/-- Number `p(H, i)` of finite `i`-matchings in `H`. -/
noncomputable def matchingCount (H : Hypergraph V) (i : ℕ) : ℕ :=
  {M : Set (Set V) | H.IsMatching M ∧ M.Finite ∧ M.ncard = i}.ncard

lemma matchingCount_def (H : Hypergraph V) (i : ℕ) :
    matchingCount H i = {M : Set (Set V) | H.IsMatching M ∧ M.Finite ∧ M.ncard = i}.ncard := by rfl

@[simp] theorem matchingCount_zero (H : Hypergraph V) : matchingCount H 0 = 1 := by
  have heq : {M : Set (Set V) | H.IsMatching M ∧ M.Finite ∧ M.ncard = 0} = {∅} := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hMf, h0⟩ ↦ (Set.ncard_eq_zero hMf).mp h0, ?_⟩
    rintro rfl; exact ⟨H.isMatching_empty, Set.finite_empty, Set.ncard_empty _⟩
  rw [matchingCount_def, heq, Set.ncard_singleton]

/-- Every matching in a vertex-finite hypergraph is finite. -/
theorem finite_of_isMatching {H : Hypergraph V} (hV : V(H).Finite) {M : Set (Set V)}
    (hM : H.IsMatching M) : M.Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).subset (isMatching_iff.mp hM).1

/-- The set of matchings of a vertex-finite hypergraph is finite. -/
theorem finite_setOf_isMatching {H : Hypergraph V} (hV : V(H).Finite) :
    {M : Set (Set V) | H.IsMatching M}.Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).powerset.subset fun _ hM ↦ (isMatching_iff.mp hM).1

/-- The matching number of a vertex-finite hypergraph is finite (`≠ ⊤`). -/
theorem matchingNum_ne_top {H : Hypergraph V} (hV : V(H).Finite) : H.matchingNum ≠ ⊤ := by
  rw [matchingNum_def]
  have hle : sSup (Set.encard '' {M : Set (Set V) | H.IsMatching M}) ≤ E(H).encard :=
    sSup_le fun _ ⟨_, hM, hm⟩ ↦ hm ▸ Set.encard_le_encard (isMatching_iff.mp hM).1
  exact (lt_of_le_of_lt hle (H.finite_edgeSet_of_finite_vertexSet hV).encard_lt_top).ne

/-- Coercing `finMatchingNum H` to `ℕ∞` recovers `H.matchingNum` when `V(H)` is finite. -/
theorem coe_finMatchingNum {H : Hypergraph V} (hV : V(H).Finite) :
    (finMatchingNum H : ℕ∞) = H.matchingNum := ENat.natCast_toNat (matchingNum_ne_top hV)

/-- Every matching of a vertex-finite hypergraph has size at most `finMatchingNum H`. -/
theorem ncard_le_finMatchingNum_of_isMatching {H : Hypergraph V} (hV : V(H).Finite)
    {M : Set (Set V)} (hM : H.IsMatching M) : M.ncard ≤ finMatchingNum H := by
  have hle : (M.ncard : ℕ∞) ≤ (finMatchingNum H : ℕ∞) := by
    rw [(finite_of_isMatching hV hM).cast_ncard_eq, coe_finMatchingNum hV]
    exact hM.encard_le_matchingNum
  exact Nat.cast_le.mp hle

/-- Every vertex-finite hypergraph admits a matching `M` attaining `M.ncard = finMatchingNum H`. -/
theorem exists_isMatching_ncard_eq_finMatchingNum {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ M : Set (Set V), H.IsMatching M ∧ M.ncard = finMatchingNum H := by
  classical
  let s : Finset (Set (Set V)) := (finite_setOf_isMatching hV).toFinset
  obtain ⟨M₀, hM₀_mem, hmax⟩ :=
    Finset.exists_max_image s Set.ncard ⟨∅, (Set.Finite.mem_toFinset _).mpr H.isMatching_empty⟩
  have hM₀ : H.IsMatching M₀ := (Set.Finite.mem_toFinset _).mp hM₀_mem
  refine ⟨M₀, hM₀, le_antisymm (ncard_le_finMatchingNum_of_isMatching hV hM₀) ?_⟩
  have hsup : H.matchingNum ≤ (M₀.ncard : ℕ∞) := by
    rw [matchingNum_def]; refine sSup_le ?_; rintro _ ⟨M, hM, rfl⟩
    rw [← (finite_of_isMatching hV hM).cast_ncard_eq]
    exact Nat.cast_le.mpr (hmax M ((Set.Finite.mem_toFinset _).mpr hM))
  rw [← coe_finMatchingNum hV] at hsup; exact Nat.cast_le.mp hsup

/-- The union of hyperedges in a matching of `H` is contained in `V(H)`. -/
theorem sUnion_subset_vertexSet_of_isMatching {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMatching M) : ⋃₀ M ⊆ V(H) :=
  (Set.sUnion_mono (isMatching_iff.mp hM).1).trans H.sUnion_edgeSet_subset_vertexSet

/-- A finite matching `M` in a `k`-uniform hypergraph covers `k * M.ncard` vertices. -/
theorem ncard_sUnion_eq_of_isMatching {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    {M : Set (Set V)} (hM : H.IsMatching M) (hMf : M.Finite) : (⋃₀ M).ncard = k * M.ncard := by
  rw [Set.sUnion_eq_biUnion,
    hMf.ncard_biUnion (fun e he ↦ hu.finite_of_mem ((isMatching_iff.mp hM).1 he))
      (isMatching_iff.mp hM).2,
    finsum_mem_congr rfl fun e he ↦ hu.ncard_eq ((isMatching_iff.mp hM).1 he),
    finsum_mem_eq_finite_toFinset_sum _ hMf, Finset.sum_const, smul_eq_mul, mul_comm,
    Set.ncard_eq_toFinset_card M hMf]

/-- For a vertex-finite `k`-uniform hypergraph `H`, `k * finMatchingNum H ≤ H.order`. -/
theorem mul_finMatchingNum_le_order {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform k) : k * finMatchingNum H ≤ H.order := by
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_ncard_eq_finMatchingNum hV
  rw [← hMcard, ← ncard_sUnion_eq_of_isMatching hu hM (finite_of_isMatching hV hM), order_def]
  exact Set.ncard_le_ncard (sUnion_subset_vertexSet_of_isMatching hM) hV

/-- Number of uncovered vertices `|V(H) \ V(M)| = H.order - k * |M|` for a matching `M`. -/
theorem ncard_vertexSet_sdiff_sUnion_of_isMatching {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform k) {M : Set (Set V)} (hM : H.IsMatching M) :
    (V(H) \ ⋃₀ M).ncard = H.order - k * M.ncard := by
  rw [Set.ncard_sdiff' (sUnion_subset_vertexSet_of_isMatching hM) hV, order_def,
    ncard_sUnion_eq_of_isMatching hu hM (finite_of_isMatching hV hM)]

section PolyAPI
variable {R : Type*} [CommRing R]

/-- The *weighted matching polynomial* `μ(H, w, x)` of `(H, w)`. -/
noncomputable def weightedMatchingPoly (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    Polynomial R :=
  ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
    (-1 : Polynomial R) ^ M.ncard * (∏ᶠ e ∈ M, Polynomial.C (w.edge e ^ k)) *
      (∏ᶠ v ∈ V(H) \ ⋃₀ M, (Polynomial.X - Polynomial.C (w.vertex v)))

lemma weightedMatchingPoly_def (H : Hypergraph V) (k : ℕ) (w : Weighting V R) :
    weightedMatchingPoly H k w = ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
      (-1 : Polynomial R) ^ M.ncard * (∏ᶠ e ∈ M, Polynomial.C (w.edge e ^ k)) *
        (∏ᶠ v ∈ V(H) \ ⋃₀ M, (Polynomial.X - Polynomial.C (w.vertex v))) := by rfl

/-- `weightedMatchingPoly H k w` depends only on `w.vertex` on `V(H)` and `w.edge` on `E(H)`. -/
theorem weightedMatchingPoly_congr {H : Hypergraph V} {k : ℕ} {w₁ w₂ : Weighting V R}
    (hv : ∀ v ∈ V(H), w₁.vertex v = w₂.vertex v) (he : ∀ e ∈ E(H), w₁.edge e = w₂.edge e) :
    weightedMatchingPoly H k w₁ = weightedMatchingPoly H k w₂ := by
  rw [weightedMatchingPoly_def, weightedMatchingPoly_def]; refine finsum_mem_congr rfl fun M hM ↦ ?_
  have hMsub : M ⊆ E(H) := (isMatching_iff.mp hM).1
  have hedge : (∏ᶠ e ∈ M, Polynomial.C (w₁.edge e ^ k)) =
      ∏ᶠ e ∈ M, Polynomial.C (w₂.edge e ^ k) :=
    finprod_mem_congr rfl fun e heM ↦ by rw [he e (hMsub heM)]
  have hvert : (∏ᶠ v ∈ V(H) \ ⋃₀ M, (Polynomial.X - Polynomial.C (w₁.vertex v))) =
      ∏ᶠ v ∈ V(H) \ ⋃₀ M, (Polynomial.X - Polynomial.C (w₂.vertex v)) :=
    finprod_mem_congr rfl fun v hvM ↦ by rw [hv v hvM.1]
  rw [hedge, hvert]

private lemma weightedMatchingPoly_eq_finset_sum {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ)
    (w : Weighting V R) :
    weightedMatchingPoly H k w = ∑ M ∈ (finite_setOf_isMatching hV).toFinset,
      (-1 : Polynomial R) ^ M.ncard *
        (∏ e ∈ ((H.finite_edgeSet_of_finite_vertexSet hV).inter_of_left M).toFinset,
          Polynomial.C (w.edge e ^ k)) *
        (∏ v ∈ (hV.sdiff (t := ⋃₀ M)).toFinset, (Polynomial.X - Polynomial.C (w.vertex v))) := by
  rw [weightedMatchingPoly_def, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV)]
  refine Finset.sum_congr rfl fun M hM_fin ↦ ?_
  have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_fin
  have hs : ((H.finite_edgeSet_of_finite_vertexSet hV).inter_of_left M).toFinset =
      (finite_of_isMatching hV hM).toFinset := by
    ext e; simp [Set.inter_eq_self_of_subset_right (isMatching_iff.mp hM).1]
  rw [hs, finprod_mem_eq_finite_toFinset_prod _ (finite_of_isMatching hV hM),
    finprod_mem_eq_finite_toFinset_prod _ hV.sdiff]

/-- Evaluation of `weightedMatchingPoly H k w` at `x : R` when `V(H)` is finite. -/
theorem eval_weightedMatchingPoly {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ)
    (w : Weighting V R) (x : R) :
    (weightedMatchingPoly H k w).eval x = ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
      (-1 : R) ^ M.ncard * (∏ᶠ e ∈ M, w.edge e ^ k) * (∏ᶠ v ∈ V(H) \ ⋃₀ M, (x - w.vertex v)) := by
  rw [weightedMatchingPoly_eq_finset_sum hV k w,
    show Polynomial.eval x _ = (Polynomial.evalRingHom x) _ from rfl, map_sum,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV)]
  refine Finset.sum_congr rfl fun M hM_fin ↦ ?_
  have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_fin
  have hs : ((H.finite_edgeSet_of_finite_vertexSet hV).inter_of_left M).toFinset =
      (finite_of_isMatching hV hM).toFinset := by
    ext e; simp [Set.inter_eq_self_of_subset_right (isMatching_iff.mp hM).1]
  rw [hs, finprod_mem_eq_finite_toFinset_prod _ (finite_of_isMatching hV hM),
    finprod_mem_eq_finite_toFinset_prod _ hV.sdiff]; simp [map_mul, map_pow, map_prod]

/-- Ring homomorphisms commute with `weightedMatchingPoly` when `V(H)` is finite. -/
theorem map_weightedMatchingPoly {S : Type*} [CommRing S] {H : Hypergraph V} (hV : V(H).Finite)
    (f : R →+* S) (k : ℕ) (w : Weighting V R) :
    (weightedMatchingPoly H k w).map f = weightedMatchingPoly H k (w.map f) := by
  rw [weightedMatchingPoly_eq_finset_sum hV k w,
    weightedMatchingPoly_eq_finset_sum hV k (w.map f), Polynomial.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_prod]

private lemma weightedMatchingPoly_split_empty {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ)
    (w : Weighting V R) :
    ∃ Q : Polynomial R,
      weightedMatchingPoly H k w =
        (∏ v ∈ hV.toFinset, (Polynomial.X - Polynomial.C (w.vertex v))) + Q ∧
      (∀ [Nontrivial R], 1 ≤ k → H.IsUniform k →
        Q.degree < (∏ v ∈ hV.toFinset, (Polynomial.X - Polynomial.C (w.vertex v))).degree) := by
  classical
  let s : Finset (Set (Set V)) := (finite_setOf_isMatching hV).toFinset
  let eFin := H.finite_edgeSet_of_finite_vertexSet hV
  let term : Set (Set V) → Polynomial R := fun M ↦ (-1 : Polynomial R) ^ M.ncard *
    (∏ e ∈ (eFin.inter_of_left M).toFinset, Polynomial.C (w.edge e ^ k)) *
    (∏ v ∈ (hV.sdiff (t := ⋃₀ M)).toFinset, (Polynomial.X - Polynomial.C (w.vertex v)))
  have hemp_mem : (∅ : Set (Set V)) ∈ s := (Set.Finite.mem_toFinset _).mpr H.isMatching_empty
  have hterm_emp : term ∅ = ∏ v ∈ hV.toFinset, (Polynomial.X - Polynomial.C (w.vertex v)) := by
    have hv_eq : (hV.sdiff (t := ⋃₀ (∅ : Set (Set V)))).toFinset = hV.toFinset := by ext v; simp
    have he_eq : (eFin.inter_of_left (∅ : Set (Set V))).toFinset = ∅ := by ext e; simp
    dsimp only [term]; rw [hv_eq, he_eq]; simp
  refine ⟨∑ M ∈ s.erase ∅, term M, ?_, ?_⟩
  · rw [weightedMatchingPoly_eq_finset_sum hV k w, ← Finset.add_sum_erase s term hemp_mem,
      hterm_emp]
  · intro _ hk hu
    have hP₀_deg : (∏ v ∈ hV.toFinset, (Polynomial.X - Polynomial.C (w.vertex v))).degree =
        (H.order : WithBot ℕ) := by
      rw [Polynomial.degree_prod_of_monic (s := hV.toFinset)
        (f := fun v ↦ Polynomial.X - Polynomial.C (w.vertex v))
        (fun v _ ↦ Polynomial.monic_X_sub_C _)]
      simp [Polynomial.degree_X_sub_C, order_def, Set.ncard_eq_toFinset_card V(H) hV]
    rw [hP₀_deg]
    refine (Polynomial.degree_sum_le (s.erase ∅) term).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe H.order)).mpr fun M hM_er ↦ ?_)
    rcases Finset.mem_erase.mp hM_er with ⟨hM_ne, hM_mem⟩
    have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_mem
    have hMf : M.Finite := finite_of_isMatching hV hM
    have hkm_pos : 1 ≤ k * M.ncard :=
      Nat.mul_pos hk ((Set.ncard_pos hMf).mpr (Set.nonempty_iff_ne_empty.mpr hM_ne))
    have hkm_le : k * M.ncard ≤ H.order := by
      rw [← ncard_sUnion_eq_of_isMatching hu hM hMf, order_def]
      exact Set.ncard_le_ncard (sUnion_subset_vertexSet_of_isMatching hM) hV
    let vs := (hV.sdiff (t := ⋃₀ M)).toFinset
    have hPM_deg : (∏ v ∈ vs, (Polynomial.X - Polynomial.C (w.vertex v))).degree =
        ((H.order - k * M.ncard : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_prod_of_monic (s := vs)
        (f := fun v ↦ Polynomial.X - Polynomial.C (w.vertex v))
        (fun v _ ↦ Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.degree_X_sub_C, Finset.sum_const, nsmul_one,
        ← Set.ncard_eq_toFinset_card _ (hV.sdiff (t := ⋃₀ M)),
        ncard_vertexSet_sdiff_sUnion_of_isMatching hV hu hM, vs]
    have hterm_eq : term M = Polynomial.C ((-1 : R) ^ M.ncard *
        ∏ e ∈ (eFin.inter_of_left M).toFinset, w.edge e ^ k) *
        ∏ v ∈ vs, (Polynomial.X - Polynomial.C (w.vertex v)) := by
      simp [term, vs, map_mul, map_pow, map_prod]
    rw [hterm_eq]; refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    have hle : (Polynomial.C ((-1 : R) ^ M.ncard *
        ∏ e ∈ (eFin.inter_of_left M).toFinset, w.edge e ^ k)).degree +
        (∏ v ∈ vs, (Polynomial.X - Polynomial.C (w.vertex v))).degree ≤
        0 + ((H.order - k * M.ncard : ℕ) : WithBot ℕ) := by
      rw [← hPM_deg]; exact add_le_add_left Polynomial.degree_C_le _
    exact hle.trans_lt (by
      rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.sub_lt_of_pos_le hkm_pos hkm_le))

/-- For vertex-finite `k`-uniform `H` (`1 ≤ k`), `weightedMatchingPoly H k w` is monic. -/
theorem monic_weightedMatchingPoly {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ} (hk : 1 ≤ k)
    (hu : H.IsUniform k) (w : Weighting V R) : (weightedMatchingPoly H k w).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨Q, hsplit, hQ⟩ := weightedMatchingPoly_split_empty hV k w; rw [hsplit]
    exact (Polynomial.monic_prod_of_monic _ _ fun v _ ↦
      Polynomial.monic_X_sub_C (w.vertex v)).add_of_left (hQ hk hu)

/-- Over nontrivial `R`, `(weightedMatchingPoly H k w).degree = H.order` when `V(H)` is finite,
`1 ≤ k`, and `H` is `k`-uniform. -/
theorem degree_weightedMatchingPoly [Nontrivial R] {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : 1 ≤ k) (hu : H.IsUniform k) (w : Weighting V R) :
    (weightedMatchingPoly H k w).degree = (H.order : WithBot ℕ) := by
  obtain ⟨Q, hsplit, hQ⟩ := weightedMatchingPoly_split_empty hV k w
  rw [hsplit, Polynomial.degree_add_eq_left_of_degree_lt (hQ hk hu),
    Polynomial.degree_prod_of_monic (s := hV.toFinset)
      (f := fun v ↦ Polynomial.X - Polynomial.C (w.vertex v))
      (fun v _ ↦ Polynomial.monic_X_sub_C _)]
  simp [Polynomial.degree_X_sub_C, order_def, Set.ncard_eq_toFinset_card V(H) hV]

/-- Over nontrivial `R`, `(weightedMatchingPoly H k w).natDegree = H.order` when `V(H)` is finite,
`1 ≤ k`, and `H` is `k`-uniform. -/
theorem natDegree_weightedMatchingPoly [Nontrivial R] {H : Hypergraph V} (hV : V(H).Finite)
    {k : ℕ} (hk : 1 ≤ k) (hu : H.IsUniform k) (w : Weighting V R) :
    (weightedMatchingPoly H k w).natDegree = H.order :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_weightedMatchingPoly hV hk hu w)

end PolyAPI

/-- Mapping `weightedMatchingPoly H k w` along `Complex.ofRealHom` yields `w.toComplex`. -/
theorem map_ofReal_weightedMatchingPoly {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ)
    (w : Weighting V ℝ) :
    (weightedMatchingPoly H k w).map Complex.ofRealHom = weightedMatchingPoly H k w.toComplex := by
  rw [map_weightedMatchingPoly hV Complex.ofRealHom k w, Weighting.toComplex_def]; rfl

/-- The unweighted matching polynomial `μ(H, x)` of `H` over `R`. -/
noncomputable def unweightedMatchingPoly (H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R := weightedMatchingPoly H k (unweightedWeighting V R)

lemma unweightedMatchingPoly_def (H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    unweightedMatchingPoly H R k = weightedMatchingPoly H k (unweightedWeighting V R) := by rfl

/-- The Clark–Cooper matching polynomial `φ(H, x) = ∑_{i=0}^{m(H)} (-1)^i p(H, i) X^{(m(H)-i)k}`. -/
noncomputable def clarkCooperPoly (H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R :=
  ∑ i ∈ Finset.range (finMatchingNum H + 1),
    (-1 : Polynomial R) ^ i * (matchingCount H i : Polynomial R) *
      Polynomial.X ^ ((finMatchingNum H - i) * k)

lemma clarkCooperPoly_def (H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    clarkCooperPoly H R k = ∑ i ∈ Finset.range (finMatchingNum H + 1),
      (-1 : Polynomial R) ^ i * (matchingCount H i : Polynomial R) *
        Polynomial.X ^ ((finMatchingNum H - i) * k) := by rfl

/-- Factorization `μ(H, x) = X^{H.order - k * m(H)} φ(H, x)` for vertex-finite `k`-uniform `H`. -/
theorem unweightedMatchingPoly_eq_X_pow_mul_clarkCooperPoly {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (R : Type*) [CommRing R] :
    unweightedMatchingPoly H R k =
      Polynomial.X ^ (H.order - k * finMatchingNum H) * clarkCooperPoly H R k := by
  classical
  rw [unweightedMatchingPoly_def, weightedMatchingPoly_eq_finset_sum hV k _, clarkCooperPoly_def]
  let s : Finset (Set (Set V)) := (finite_setOf_isMatching hV).toFinset
  have hterm : ∀ M ∈ s,
      (-1 : Polynomial R) ^ M.ncard *
        (∏ e ∈ ((H.finite_edgeSet_of_finite_vertexSet hV).inter_of_left M).toFinset,
          Polynomial.C ((unweightedWeighting V R).edge e ^ k)) *
        (∏ v ∈ (hV.sdiff (t := ⋃₀ M)).toFinset,
          (Polynomial.X - Polynomial.C ((unweightedWeighting V R).vertex v))) =
        (-1 : Polynomial R) ^ M.ncard * Polynomial.X ^ (H.order - k * M.ncard) := fun M hM_mem ↦ by
    have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_mem
    simp only [unweightedWeighting_edge, one_pow, map_one, Finset.prod_const_one, mul_one,
      unweightedWeighting_vertex, map_zero, sub_zero, Finset.prod_const,
      ← Set.ncard_eq_toFinset_card _ (hV.sdiff (t := ⋃₀ M)),
      ncard_vertexSet_sdiff_sUnion_of_isMatching hV hu hM]
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ M ∈ s, M.ncard ∈ Finset.range (finMatchingNum H + 1) := fun M hM_mem ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (ncard_le_finMatchingNum_of_isMatching hV ((Set.Finite.mem_toFinset _).mp hM_mem)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ finMatchingNum H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hhm : k * finMatchingNum H ≤ H.order := mul_finMatchingNum_le_order hV hu
  have hki : k * i ≤ k * finMatchingNum H := Nat.mul_le_mul_left k hi_le
  have hexp : (H.order - k * finMatchingNum H) + (finMatchingNum H - i) * k = H.order - k * i := by
    rw [Nat.sub_mul, mul_comm (finMatchingNum H) k, mul_comm i k]; omega
  have hcard_fiber : #(s.filter fun M ↦ M.ncard = i) = matchingCount H i := by
    have hfin_i : {M : Set (Set V) | H.IsMatching M ∧ M.Finite ∧ M.ncard = i}.Finite :=
      (finite_setOf_isMatching hV).subset fun _ h ↦ h.1
    rw [matchingCount_def, Set.ncard_eq_toFinset_card _ hfin_i]; congr 1; ext M
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨hM, hc⟩ ↦ ⟨hM, finite_of_isMatching hV hM, hc⟩, fun ⟨hM, _, hc⟩ ↦ ⟨hM, hc⟩⟩
  have hsum_fiber : (∑ M ∈ s.filter (fun M ↦ M.ncard = i),
      (-1 : Polynomial R) ^ M.ncard * Polynomial.X ^ (H.order - k * M.ncard)) =
      (matchingCount H i : Polynomial R) *
        ((-1 : Polynomial R) ^ i * Polynomial.X ^ (H.order - k * i)) := by
    rw [Finset.sum_congr rfl (fun M hM ↦ by rw [(Finset.mem_filter.mp hM).2]),
      Finset.sum_const, nsmul_eq_mul, hcard_fiber]
  rw [hsum_fiber, ← hexp, pow_add]; ring

/-- The *Laplacian matching polynomial* of `H'` with respect to `H` over `R`. -/
noncomputable def lapMatchingPoly (H' H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R := weightedMatchingPoly H' k (lapWeighting H R)

lemma lapMatchingPoly_def (H' H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    lapMatchingPoly H' H R k = weightedMatchingPoly H' k (lapWeighting H R) := by rfl

/-- Explicit expansion of `lapMatchingPoly H' H R k` when `V(H')` is finite. -/
theorem lapMatchingPoly_eq {H' H : Hypergraph V} (hV' : V(H').Finite) (R : Type*) [CommRing R]
    (k : ℕ) : lapMatchingPoly H' H R k = ∑ᶠ M ∈ {M : Set (Set V) | H'.IsMatching M},
      (-1 : Polynomial R) ^ ((k + 1) * M.ncard) *
        ∏ᶠ v ∈ V(H') \ ⋃₀ M, (Polynomial.X - Polynomial.C (H.degree v : R)) := by
  rw [lapMatchingPoly_def, weightedMatchingPoly_def]; refine finsum_mem_congr rfl fun M hM ↦ ?_
  have hMf : M.Finite := finite_of_isMatching hV' hM
  have hedge : (∏ᶠ e ∈ M, Polynomial.C ((lapWeighting H R).edge e ^ k)) =
      (-1 : Polynomial R) ^ (k * M.ncard) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hMf]
    simp [Finset.prod_const, ← Set.ncard_eq_toFinset_card M hMf, ← pow_mul]
  rw [hedge, ← pow_add, show M.ncard + k * M.ncard = (k + 1) * M.ncard by ring]
  simp only [lapWeighting_vertex]

/-- The *signless Laplacian matching polynomial* of `H'` with respect to `H` over `R`. -/
noncomputable def signlessLapMatchingPoly (H' H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial R := weightedMatchingPoly H' k (signlessLapWeighting H R)

lemma signlessLapMatchingPoly_def (H' H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    signlessLapMatchingPoly H' H R k =
      weightedMatchingPoly H' k (signlessLapWeighting H R) := by rfl

/-- Explicit expansion of `signlessLapMatchingPoly H' H R k`. -/
theorem signlessLapMatchingPoly_eq (H' H : Hypergraph V) (R : Type*) [CommRing R] (k : ℕ) :
    signlessLapMatchingPoly H' H R k = ∑ᶠ M ∈ {M : Set (Set V) | H'.IsMatching M},
      (-1 : Polynomial R) ^ M.ncard *
        ∏ᶠ v ∈ V(H') \ ⋃₀ M, (Polynomial.X - Polynomial.C (H.degree v : R)) := by
  rw [signlessLapMatchingPoly_def, weightedMatchingPoly_def]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

end WeightedMatchingPoly

end Papers.arxiv_2203_15339
