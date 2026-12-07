module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.Combinatorics.Hypergraph.Complex.TwoComplex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Pure Weighted Simplicial Complexes, Links, and Isomorphisms

Formalizes Section 2.1 (`subsec:simplicial-complexes`) and Appendix C (`sec:combinatorial-bounds`)
of Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `PureComplex V d`: a finite pure `d`-dimensional abstract simplicial complex over Mathlib's
  `PreAbstractSimplicialComplex V`.
* `PureComplex.facesOfCard`, `PureComplex.facesOfDim`, `PureComplex.topFaces`,
  `PureComplex.toTwoComplex`: graded faces and the 2-skeleton bridging to `TauCeti.TwoComplex`.
* `PureComplex.weight`, `PureComplex.faceNorm`, `PureComplex.containment`: the canonical
  top-face-induced probability distribution on faces, norm on face sets, and containment operator.
* `PureComplex.link`: the pure `(d - |σ|)`-dimensional link subcomplex via
  `PreAbstractSimplicialComplex.link`.
* `PureComplex.SimplicialIso`: face-poset isomorphism between simplicial complexes.

## Main results

* `choose_sub_mul_choose`, `choose_rep_weight_identity`, `combinatorial_bounds_1_literal_false`:
  subset-inclusion binomial identity, repaired Appendix C identity (`combinatorial-bounds-1`),
  and counterexample to the literal printed statement.
* `PureComplex.sum_weight_filter_subset`: exact double-counting identity for face weights.
* `PureComplex.faceNorm_containment_bounds`: Section 2.1 Fact `‖S‖ ≤ ‖Γ^j(S)‖ ≤ C(j+1, i+1) ‖S‖`.
* `PureComplex.weight_link_eq`: Section 2.1 Lemma relating link weights to ambient weights.
* `PureComplex.weight_simplicialIso`: simplicial isomorphisms preserve face weights.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

/-! ### Appendix C: Combinatorial Binomial Identities -/

/-- Standard subset-inclusion binomial identity:
`C(d + 1 - m, n - m) * C(d + 1, m) = C(n, m) * C(d + 1, n)` for `m ≤ n ≤ d + 1`. -/
theorem choose_sub_mul_choose {d m n : ℕ} (hmn : m ≤ n) (hnd : n ≤ d + 1) :
    (d + 1 - m).choose (n - m) * (d + 1).choose m = n.choose m * (d + 1).choose n := by
  have hmd : m ≤ d + 1 := hmn.trans hnd
  have hnm : n - m ≤ d + 1 - m := Nat.sub_le_sub_right hnd m
  have hsub : d + 1 - m - (n - m) = d + 1 - n := by omega
  have e1 := Nat.choose_mul_factorial_mul_factorial hnd
  have e2 := Nat.choose_mul_factorial_mul_factorial hmn
  have e3 := Nat.choose_mul_factorial_mul_factorial hmd
  have e4 := Nat.choose_mul_factorial_mul_factorial hnm
  rw [hsub] at e4
  have hpos : 0 < n.factorial * (d + 1 - n).factorial * m.factorial * (n - m).factorial := by
    positivity
  have hkey :
      (d + 1 - m).choose (n - m) * (d + 1).choose m *
        (n.factorial * (d + 1 - n).factorial * m.factorial * (n - m).factorial) =
      n.choose m * (d + 1).choose n *
        (n.factorial * (d + 1 - n).factorial * m.factorial * (n - m).factorial) := by
    calc (d + 1 - m).choose (n - m) * (d + 1).choose m *
          (n.factorial * (d + 1 - n).factorial * m.factorial * (n - m).factorial)
        = (d + 1).choose m * m.factorial *
          ((d + 1 - m).choose (n - m) * (n - m).factorial * (d + 1 - n).factorial) *
          n.factorial := by ring
      _ = (d + 1).choose m * m.factorial * (d + 1 - m).factorial * n.factorial := by rw [e4]
      _ = (d + 1).factorial * n.factorial := by rw [e3]
      _ = ((d + 1).choose n * n.factorial * (d + 1 - n).factorial) *
          (n.choose m * m.factorial * (n - m).factorial) := by rw [e1, e2]
      _ = n.choose m * (d + 1).choose n *
          (n.factorial * (d + 1 - n).factorial * m.factorial * (n - m).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hkey

/-- Repaired binomial identity of Appendix C (`combinatorial-bounds-1`, `main.tex:2719`):
`C(d - k + 1, i + 1) * C(d + 1, k) = C(k + i + 1, k) * C(d + 1, k + i + 1)` for `k + i ≤ d`.
The paper's proof (`main.tex:2724`) and application (`main.tex:993`) both use `i + 1`. -/
theorem choose_rep_weight_identity {d k i : ℕ} (h : k + i ≤ d) :
    (d - k + 1).choose (i + 1) * (d + 1).choose k =
      (k + i + 1).choose k * (d + 1).choose (k + i + 1) := by
  have hsub1 : d + 1 - k = d - k + 1 := by omega
  have hsub2 : k + i + 1 - k = i + 1 := by omega
  have hmain := choose_sub_mul_choose (d := d) (m := k) (n := k + i + 1) (by omega) (by omega)
  rwa [hsub1, hsub2] at hmain

/-- Counterexample refuting the literal statement of Appendix C (`combinatorial-bounds-1`,
`main.tex:2719`), which prints `i` instead of `i + 1` on the left-hand side: for
`d = 4, k = 1, i = 1`, `C(4, 1) * C(5, 1) = 20 ≠ 30 = C(3, 1) * C(5, 3)`. -/
theorem combinatorial_bounds_1_literal_false :
    ¬ ∀ d k i : ℕ, k + i ≤ d →
      (d - k + 1).choose i * (d + 1).choose k =
        (k + i + 1).choose k * (d + 1).choose (k + i + 1) := by
  intro h
  have h411 := h 4 1 1 (by omega)
  norm_num [Nat.choose] at h411

/-! ### Pure Finite Weighted Simplicial Complexes -/

/-- A finite pure `d`-dimensional simplicial complex over `V`, built on Mathlib's
`PreAbstractSimplicialComplex V` (whose faces are the nonempty faces, with `∅` as the unique
`(-1)`-dimensional face). -/
@[ext]
structure PureComplex (V : Type*) (d : ℕ) where
  /-- The underlying Mathlib pre-abstract simplicial complex of nonempty faces. -/
  toComplex : PreAbstractSimplicialComplex V
  /-- The complex has finitely many faces. -/
  finite_faces : toComplex.faces.Finite
  /-- Every face has cardinality at most `d + 1` (dimension at most `d`). -/
  card_le : ∀ σ ∈ toComplex, σ.card ≤ d + 1
  /-- Purity: every face is contained in a `d`-dimensional (top) face. -/
  exists_top_superset : ∀ σ ∈ toComplex, ∃ τ ∈ toComplex, τ.card = d + 1 ∧ σ ⊆ τ
  /-- Nonemptiness: the complex has at least one `d`-dimensional face. -/
  exists_top : ∃ τ ∈ toComplex, τ.card = d + 1

namespace PureComplex

variable {V W : Type*} {d : ℕ}

/-- The finite set of faces of cardinality `m` (i.e. dimension `m - 1`, with `{∅}` at `m = 0`). -/
noncomputable def facesOfCard (K : PureComplex V d) (m : ℕ) : Finset (Finset V) := by
  classical
  exact if m = 0 then {∅} else K.finite_faces.toFinset.filter (fun σ => σ.card = m)

/-- The finite set of `i`-dimensional faces (cardinality `i + 1`) of `K`, denoted `X(i)`. -/
noncomputable def facesOfDim (K : PureComplex V d) (i : ℕ) : Finset (Finset V) :=
  K.facesOfCard (i + 1)

/-- The finite set of top (`d`-dimensional) faces `X(d)` of `K`. -/
noncomputable def topFaces (K : PureComplex V d) : Finset (Finset V) :=
  K.facesOfDim d

/-- Membership in `facesOfCard K 0`. -/
@[simp]
theorem mem_facesOfCard_zero (K : PureComplex V d) {σ : Finset V} :
    σ ∈ K.facesOfCard 0 ↔ σ = ∅ := by
  classical
  have h0 : K.facesOfCard 0 = {∅} := by simp [facesOfCard]
  rw [h0, mem_singleton]

/-- Membership in `facesOfCard K m` for positive cardinality `m`. -/
theorem mem_facesOfCard_of_pos (K : PureComplex V d) {m : ℕ} (hm : 0 < m) {σ : Finset V} :
    σ ∈ K.facesOfCard m ↔ σ ∈ K.toComplex ∧ σ.card = m := by
  classical
  simp only [facesOfCard, hm.ne', ↓reduceIte, mem_filter]
  exact and_congr_left fun _ => K.finite_faces.mem_toFinset

/-- Membership in `facesOfDim K i`. -/
theorem mem_facesOfDim (K : PureComplex V d) (i : ℕ) {σ : Finset V} :
    σ ∈ K.facesOfDim i ↔ σ ∈ K.toComplex ∧ σ.card = i + 1 :=
  K.mem_facesOfCard_of_pos (Nat.succ_pos i)

/-- Membership in `topFaces K`. -/
theorem mem_topFaces (K : PureComplex V d) {τ : Finset V} :
    τ ∈ K.topFaces ↔ τ ∈ K.toComplex ∧ τ.card = d + 1 :=
  K.mem_facesOfDim d

/-- `K.facesOfDim i` coincides with `K.facesOfCard (i + 1)`. -/
theorem facesOfDim_eq_facesOfCard (K : PureComplex V d) (i : ℕ) :
    K.facesOfDim i = K.facesOfCard (i + 1) := by rfl

/-- `K.topFaces` coincides with `K.facesOfDim d`. -/
theorem topFaces_eq_facesOfDim (K : PureComplex V d) : K.topFaces = K.facesOfDim d := by rfl

/-- Every face in `facesOfCard K m` has cardinality `m`. -/
theorem card_of_mem_facesOfCard (K : PureComplex V d) {m : ℕ} {σ : Finset V}
    (hσ : σ ∈ K.facesOfCard m) : σ.card = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(K.mem_facesOfCard_zero).mp hσ, card_empty]
  · exact ((K.mem_facesOfCard_of_pos hm).mp hσ).2

/-- Every face in `facesOfCard K m` is contained in some top face. -/
theorem exists_topFaces_superset (K : PureComplex V d) {m : ℕ} {σ : Finset V}
    (hσ : σ ∈ K.facesOfCard m) : ∃ τ ∈ K.topFaces, σ ⊆ τ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨τ, hτK, hτcard⟩ := K.exists_top
    rw [(K.mem_facesOfCard_zero).mp hσ]
    exact ⟨τ, (K.mem_topFaces).mpr ⟨hτK, hτcard⟩, empty_subset τ⟩
  · obtain ⟨hσK, _⟩ := (K.mem_facesOfCard_of_pos hm).mp hσ
    obtain ⟨τ, hτK, hτcard, hστ⟩ := K.exists_top_superset σ hσK
    exact ⟨τ, (K.mem_topFaces).mpr ⟨hτK, hτcard⟩, hστ⟩

/-- A pure complex has a nonempty set of top faces. -/
theorem topFaces_nonempty (K : PureComplex V d) : K.topFaces.Nonempty := by
  obtain ⟨τ, hτK, hτcard⟩ := K.exists_top
  exact ⟨τ, (K.mem_topFaces).mpr ⟨hτK, hτcard⟩⟩

/-- The cardinality of `topFaces K` is strictly positive. -/
theorem topFaces_card_pos (K : PureComplex V d) : 0 < K.topFaces.card :=
  Finset.card_pos.mpr K.topFaces_nonempty

/-- Every subset of a face in `facesOfCard K n` lies in `facesOfCard K m` for its cardinality. -/
theorem subset_mem_facesOfCard (K : PureComplex V d) {n : ℕ} {τ σ : Finset V}
    (hτ : τ ∈ K.facesOfCard n) (hστ : σ ⊆ τ) : σ ∈ K.facesOfCard σ.card := by
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hm : 0 < σ.card := Finset.card_pos.mpr hne
    have hn : 0 < n := by
      have hcard := K.card_of_mem_facesOfCard hτ
      have := Finset.card_le_card hστ
      omega
    have hτK := ((K.mem_facesOfCard_of_pos hn).mp hτ).1
    exact (K.mem_facesOfCard_of_pos hm).mpr ⟨(K.toComplex.isRelLowerSet_faces hτK).2 hστ hne, rfl⟩

/-- The finite set of vertices occurring in faces of `K`. -/
noncomputable def vertices [DecidableEq V] (K : PureComplex V d) : Finset V :=
  PreAbstractSimplicialComplex.faceUnion K.finite_faces

/-- A vertex belongs to `K.vertices` iff its singleton is a face of `K`. -/
@[simp]
theorem mem_vertices [DecidableEq V] (K : PureComplex V d) {v : V} :
    v ∈ K.vertices ↔ ({v} : Finset V) ∈ K.toComplex :=
  PreAbstractSimplicialComplex.mem_faceUnion K.finite_faces

/-- Every vertex of a face belongs to `K.vertices`. -/
theorem mem_vertices_of_mem_face [DecidableEq V] (K : PureComplex V d) {σ : Finset V}
    (hσ : σ ∈ K.toComplex) {v : V} (hv : v ∈ σ) : v ∈ K.vertices :=
  (K.mem_vertices).mpr (PreAbstractSimplicialComplex.singleton_mem_of_mem hσ hv)

/-- The 2-skeleton of `K` packaged as a `TauCeti.TwoComplex V`. -/
noncomputable def toTwoComplex (K : PureComplex V d) : TauCeti.TwoComplex V where
  edges := K.facesOfDim 1
  triangles := K.facesOfDim 2
  edge_card e he := ((K.mem_facesOfDim 1).mp he).2
  triangle_card t ht := ((K.mem_facesOfDim 2).mp ht).2
  edge_mem_of_subset t ht e het hecard := by
    have htK := ((K.mem_facesOfDim 2).mp ht).1
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    exact (K.mem_facesOfDim 1).mpr ⟨(K.toComplex.isRelLowerSet_faces htK).2 het hne, hecard⟩

@[simp]
theorem toTwoComplex_edges (K : PureComplex V d) : K.toTwoComplex.edges = K.facesOfDim 1 := by rfl

@[simp]
theorem toTwoComplex_triangles (K : PureComplex V d) :
    K.toTwoComplex.triangles = K.facesOfDim 2 := by rfl

/-- The `i`-skeleton of `K`, reusing `PreAbstractSimplicialComplex.skeleton`. -/
def skeleton (K : PureComplex V d) (i : ℕ) : PreAbstractSimplicialComplex V :=
  K.toComplex.skeleton i

/-! ### Weight Function, Face Norm, and Containment Operator -/

/-- The canonical weight `w_K(σ)` of a face `σ` in a pure `d`-dimensional complex `K`:
`w_K(σ) = |{τ ∈ K(d) | σ ⊆ τ}| / (C(d + 1, |σ|) * |K(d)|)`. -/
noncomputable def weight (K : PureComplex V d) (σ : Finset V) : ℝ := by
  classical
  exact ((K.topFaces.filter (fun τ => σ ⊆ τ)).card : ℝ) /
    (((d + 1).choose σ.card : ℝ) * (K.topFaces.card : ℝ))

/-- Express `weight K σ` using any `DecidablePred (σ ⊆ ·)` instance. -/
theorem weight_eq_div (K : PureComplex V d) (σ : Finset V) [DecidablePred (fun τ => σ ⊆ τ)] :
    K.weight σ =
      ((K.topFaces.filter (fun τ => σ ⊆ τ)).card : ℝ) /
        (((d + 1).choose σ.card : ℝ) * (K.topFaces.card : ℝ)) := by
  unfold weight
  refine congrArg (fun n : ℕ =>
      (n : ℝ) / (((d + 1).choose σ.card : ℝ) * (K.topFaces.card : ℝ))) ?_
  refine congrArg Finset.card ?_
  ext τ
  simp

/-- Weights are nonnegative. -/
theorem weight_nonneg (K : PureComplex V d) (σ : Finset V) : 0 ≤ K.weight σ := by
  classical
  rw [K.weight_eq_div]
  positivity

/-- The empty face has weight `1`. -/
@[simp]
theorem weight_empty (K : PureComplex V d) : K.weight ∅ = 1 := by
  classical
  have hpos : (K.topFaces.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.topFaces_card_pos.ne'
  rw [K.weight_eq_div]
  simp [hpos]

/-- Every face of cardinality `m` in `K` has strictly positive weight. -/
theorem weight_pos_of_mem_facesOfCard (K : PureComplex V d) {m : ℕ} {σ : Finset V}
    (hσ : σ ∈ K.facesOfCard m) : 0 < K.weight σ := by
  classical
  obtain ⟨τ, hτ, hστ⟩ := K.exists_topFaces_superset hσ
  have hcard : σ.card ≤ d + 1 := by
    have := Finset.card_le_card hστ
    have hτc := ((K.mem_topFaces).mp hτ).2
    omega
  have hnum : 0 < (K.topFaces.filter (fun τ => σ ⊆ τ)).card :=
    Finset.card_pos.mpr ⟨τ, mem_filter.mpr ⟨hτ, hστ⟩⟩
  have hch : 0 < (d + 1).choose σ.card := Nat.choose_pos hcard
  have htop : 0 < K.topFaces.card := K.topFaces_card_pos
  rw [K.weight_eq_div]
  positivity

/-- Every nonempty face of `K` has strictly positive weight. -/
theorem weight_pos_of_mem (K : PureComplex V d) {σ : Finset V} (hσ : σ ∈ K.toComplex) :
    0 < K.weight σ := by
  have hne : σ.Nonempty := (K.toComplex.isRelLowerSet_faces hσ).1
  exact K.weight_pos_of_mem_facesOfCard
    ((K.mem_facesOfCard_of_pos (Finset.card_pos.mpr hne)).mpr ⟨hσ, rfl⟩)

/-- Every top face has weight `1 / |K(d)|`. -/
theorem weight_of_mem_topFaces (K : PureComplex V d) {τ : Finset V} (hτ : τ ∈ K.topFaces) :
    K.weight τ = 1 / (K.topFaces.card : ℝ) := by
  classical
  have hcard : τ.card = d + 1 := ((K.mem_topFaces).mp hτ).2
  have hfilt : K.topFaces.filter (fun η => τ ⊆ η) = {τ} := by
    ext η
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hη, hτη⟩
      have hηc : η.card = d + 1 := ((K.mem_topFaces).mp hη).2
      exact (Finset.eq_of_subset_of_card_le hτη (by omega)).symm
    · rintro rfl
      exact ⟨hτ, Subset.rfl⟩
  rw [K.weight_eq_div, hfilt, card_singleton, hcard, Nat.choose_self]
  simp

/-- Exact double-counting identity: for any face `σ ∈ facesOfCard K m` and `m ≤ n ≤ d + 1`,
the sum of `K.weight τ` over all `n`-element faces `τ` containing `σ` equals `C(n, m) * K.weight σ`.
-/
theorem sum_weight_filter_subset [DecidableEq V] (K : PureComplex V d) {m n : ℕ} (hmn : m ≤ n)
    (hnd : n ≤ d + 1) {σ : Finset V} (hσ : σ ∈ K.facesOfCard m) :
    ∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ), K.weight τ =
      (n.choose m : ℝ) * K.weight σ := by
  classical
  have hσcard : σ.card = m := K.card_of_mem_facesOfCard hσ
  have htop_ne : (K.topFaces.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.topFaces_card_pos.ne'
  have hcn_ne : ((d + 1).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnd).ne'
  have hcm_ne : ((d + 1).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (hmn.trans hnd)).ne'
  -- Step 1: Rewrite the sum of weights in terms of double-counted pairs `(τ, η)`.
  have hsum_eq :
      ∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ), K.weight τ =
        ((∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ),
            (K.topFaces.filter (fun η => τ ⊆ η)).card : ℕ) : ℝ) /
          (((d + 1).choose n : ℝ) * (K.topFaces.card : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτcard : τ.card = n := K.card_of_mem_facesOfCard (mem_filter.mp hτ).1
    rw [K.weight_eq_div, hτcard]
  -- Step 2: Swap summation order between `τ` and top faces `η`.
  have hdouble :
      ∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ),
          (K.topFaces.filter (fun η => τ ⊆ η)).card =
        (K.topFaces.filter (fun η => σ ⊆ η)).card * (d + 1 - m).choose (n - m) := by
    have hswap :
        ∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ),
            (K.topFaces.filter (fun η => τ ⊆ η)).card =
          ∑ η ∈ K.topFaces.filter (fun η => σ ⊆ η),
            ((K.facesOfCard n).filter (fun τ => σ ⊆ τ ∧ τ ⊆ η)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      calc ∑ τ ∈ K.facesOfCard n,
              (if σ ⊆ τ then ∑ η ∈ K.topFaces, if τ ⊆ η then 1 else 0 else 0)
          = ∑ τ ∈ K.facesOfCard n,
              ∑ η ∈ K.topFaces, (if σ ⊆ τ ∧ τ ⊆ η then 1 else 0) := by
              refine Finset.sum_congr rfl fun τ _ => ?_
              by_cases hστ : σ ⊆ τ <;> simp [hστ]
        _ = ∑ η ∈ K.topFaces,
              ∑ τ ∈ K.facesOfCard n, (if σ ⊆ τ ∧ τ ⊆ η then 1 else 0) := Finset.sum_comm
        _ = ∑ η ∈ K.topFaces,
              (if σ ⊆ η then ∑ τ ∈ K.facesOfCard n, if σ ⊆ τ ∧ τ ⊆ η then 1 else 0 else 0) := by
              refine Finset.sum_congr rfl fun η _ => ?_
              by_cases hση : σ ⊆ η
              · simp [hση]
              · simp only [hση, ↓reduceIte]
                refine Finset.sum_eq_zero fun τ _ => ?_
                have hnot : ¬ (σ ⊆ τ ∧ τ ⊆ η) := fun ⟨h1, h2⟩ => hση (h1.trans h2)
                simp [hnot]
    rw [hswap, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun η hη => ?_
    obtain ⟨hηtop, hση⟩ := mem_filter.mp hη
    have hηcard : η.card = d + 1 := ((K.mem_topFaces).mp hηtop).2
    have hbij :
        (K.facesOfCard n).filter (fun τ => σ ⊆ τ ∧ τ ⊆ η) =
          ((η \ σ).powersetCard (n - m)).image (fun s => σ ∪ s) := by
      ext τ
      simp only [mem_filter, mem_image, mem_powersetCard]
      constructor
      · rintro ⟨hτn, hστ, hτη⟩
        have hτcard : τ.card = n := K.card_of_mem_facesOfCard hτn
        refine ⟨τ \ σ, ⟨sdiff_subset_sdiff hτη Subset.rfl, ?_⟩, union_sdiff_of_subset hστ⟩
        rw [card_sdiff_of_subset hστ, hτcard, hσcard]
      · rintro ⟨s, ⟨hs, hscard⟩, rfl⟩
        have hdis : Disjoint σ s := disjoint_sdiff.mono_right hs
        have hsubη : σ ∪ s ⊆ η := union_subset hση (hs.trans sdiff_subset)
        have hcard : (σ ∪ s).card = n := by
          rw [card_union_of_disjoint hdis, hσcard, hscard]
          omega
        refine ⟨?_, subset_union_left, hsubη⟩
        have hmem := K.subset_mem_facesOfCard hηtop hsubη
        rwa [hcard] at hmem
    rw [hbij, card_image_of_injOn, card_powersetCard, card_sdiff_of_subset hση, hηcard, hσcard]
    intro s₁ hs₁ s₂ hs₂ heq
    have hd₁ : Disjoint σ s₁ := disjoint_sdiff.mono_right (mem_powersetCard.mp hs₁).1
    have hd₂ : Disjoint σ s₂ := disjoint_sdiff.mono_right (mem_powersetCard.mp hs₂).1
    have := congrArg (fun u => u \ σ) heq
    simpa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] using this
  -- Step 3: Substitute the binomial identity `choose_sub_mul_choose`.
  rw [hsum_eq, hdouble, Nat.cast_mul, K.weight_eq_div, hσcard]
  have hbinom : ((d + 1 - m).choose (n - m) : ℝ) * ((d + 1).choose m : ℝ) =
      (n.choose m : ℝ) * ((d + 1).choose n : ℝ) := by
    exact_mod_cast choose_sub_mul_choose hmn hnd
  field_simp [htop_ne, hcn_ne, hcm_ne]
  linear_combination ((K.topFaces.filter (fun τ => σ ⊆ τ)).card : ℝ) * hbinom

/-- The face weights at any fixed cardinality `m ≤ d + 1` sum to `1`. -/
theorem sum_weight_facesOfCard (K : PureComplex V d) {m : ℕ} (hm : m ≤ d + 1) :
    ∑ σ ∈ K.facesOfCard m, K.weight σ = 1 := by
  classical
  have h := K.sum_weight_filter_subset (m := 0) (n := m) (Nat.zero_le m) hm
    (σ := ∅) (by simp)
  simpa using h

/-- The face weights at any fixed dimension `i ≤ d` sum to `1`. -/
theorem sum_weight_facesOfDim (K : PureComplex V d) {i : ℕ} (hi : i ≤ d) :
    ∑ σ ∈ K.facesOfDim i, K.weight σ = 1 :=
  K.sum_weight_facesOfCard (Nat.add_le_add_right hi 1)

/-- The norm `‖S‖_K = ∑ σ ∈ S, w_K(σ)` of a finite set of faces (Definition `def:norm-on-faces`). -/
noncomputable def faceNorm (K : PureComplex V d) (S : Finset (Finset V)) : ℝ :=
  ∑ σ ∈ S, K.weight σ

/-- Unfolding lemma for `faceNorm` as a finite sum of face weights. -/
theorem faceNorm_eq_sum (K : PureComplex V d) (S : Finset (Finset V)) :
    K.faceNorm S = ∑ σ ∈ S, K.weight σ := by rfl

/-- Face norm is nonnegative. -/
theorem faceNorm_nonneg (K : PureComplex V d) (S : Finset (Finset V)) : 0 ≤ K.faceNorm S :=
  Finset.sum_nonneg fun σ _ => K.weight_nonneg σ

@[simp]
theorem faceNorm_empty (K : PureComplex V d) : K.faceNorm ∅ = 0 := by
  rw [K.faceNorm_eq_sum, Finset.sum_empty]

/-- Face norm is monotone under subset inclusion. -/
@[gcongr]
theorem faceNorm_mono (K : PureComplex V d) {S T : Finset (Finset V)} (hST : S ⊆ T) :
    K.faceNorm S ≤ K.faceNorm T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun σ _ _ => K.weight_nonneg σ

/-- Union bound for face norms. -/
theorem faceNorm_union_le [DecidableEq V] (K : PureComplex V d) (S T : Finset (Finset V)) :
    K.faceNorm (S ∪ T) ≤ K.faceNorm S + K.faceNorm T := by
  unfold faceNorm
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := K.weight)
  have hnonneg : 0 ≤ ∑ σ ∈ S ∩ T, K.weight σ := Finset.sum_nonneg fun σ _ => K.weight_nonneg σ
  linarith

/-- Finite union bound for face norms over a `biUnion`. -/
theorem faceNorm_biUnion_le [DecidableEq V] {ι : Type*} (K : PureComplex V d) (s : Finset ι)
    (f : ι → Finset (Finset V)) :
    K.faceNorm (s.biUnion f) ≤ ∑ i ∈ s, K.faceNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (K.faceNorm_union_le (f a) (s.biUnion f)).trans (add_le_add le_rfl ih)

/-- Face norm of `facesOfCard K m` is `1` for `m ≤ d + 1`. -/
theorem faceNorm_facesOfCard (K : PureComplex V d) {m : ℕ} (hm : m ≤ d + 1) :
    K.faceNorm (K.facesOfCard m) = 1 :=
  K.sum_weight_facesOfCard hm

/-- Face norm of a subset of `facesOfCard K m` is at most `1`. -/
theorem faceNorm_le_one_of_subset (K : PureComplex V d) {m : ℕ} (hm : m ≤ d + 1)
    {S : Finset (Finset V)} (hS : S ⊆ K.facesOfCard m) : K.faceNorm S ≤ 1 :=
  (K.faceNorm_mono hS).trans_eq (K.faceNorm_facesOfCard hm)

/-- The containment operator `Γ^j(S)` targeting cardinality `n = j + 1`. -/
noncomputable def containmentCard (K : PureComplex V d) (n : ℕ) (S : Finset (Finset V)) :
    Finset (Finset V) := by
  classical
  exact (K.facesOfCard n).filter (fun τ => ∃ σ ∈ S, σ ⊆ τ)

/-- The containment operator `Γ^j(S)` targeting dimension `j` (`cardinality = j + 1`). -/
noncomputable def containment (K : PureComplex V d) (j : ℕ) (S : Finset (Finset V)) :
    Finset (Finset V) :=
  K.containmentCard (j + 1) S

/-- Membership in `containmentCard K n S`. -/
theorem mem_containmentCard (K : PureComplex V d) (n : ℕ) (S : Finset (Finset V))
    {τ : Finset V} :
    τ ∈ K.containmentCard n S ↔ τ ∈ K.facesOfCard n ∧ ∃ σ ∈ S, σ ⊆ τ := by
  classical
  exact mem_filter (s := K.facesOfCard n)

/-- Helper double-sum identity relating sums over `σ ∈ S` and `τ ∈ containmentCard K n S`. -/
private theorem sum_containment_count_mul_weight [DecidableEq V] (K : PureComplex V d) {m n : ℕ}
    (hmn : m ≤ n) (hnd : n ≤ d + 1) {S : Finset (Finset V)} (hS : S ⊆ K.facesOfCard m) :
    ∑ τ ∈ K.containmentCard n S,
        ((S.filter (fun σ => σ ⊆ τ)).card : ℝ) * K.weight τ =
      (n.choose m : ℝ) * K.faceNorm S := by
  classical
  calc ∑ τ ∈ K.containmentCard n S,
          ((S.filter (fun σ => σ ⊆ τ)).card : ℝ) * K.weight τ
      = ∑ τ ∈ K.containmentCard n S,
          ∑ σ ∈ S, (if σ ⊆ τ then K.weight τ else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp
    _ = ∑ τ ∈ K.facesOfCard n,
          ∑ σ ∈ S, (if σ ⊆ τ then K.weight τ else 0) := by
          unfold containmentCard
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ => ?_
          by_cases hex : ∃ σ ∈ S, σ ⊆ τ
          · simp [hex]
          · simp only [hex, ↓reduceIte]
            refine (Finset.sum_eq_zero fun σ hσ => ?_).symm
            have hnot : ¬ σ ⊆ τ := fun h => hex ⟨σ, hσ, h⟩
            simp [hnot]
    _ = ∑ σ ∈ S, ∑ τ ∈ K.facesOfCard n, (if σ ⊆ τ then K.weight τ else 0) := Finset.sum_comm
    _ = ∑ σ ∈ S, ∑ τ ∈ (K.facesOfCard n).filter (fun τ => σ ⊆ τ), K.weight τ := by
          refine Finset.sum_congr rfl fun σ _ => (Finset.sum_filter _ _).symm
    _ = ∑ σ ∈ S, (n.choose m : ℝ) * K.weight σ := by
          refine Finset.sum_congr rfl fun σ hσ => K.sum_weight_filter_subset hmn hnd (hS hσ)
    _ = (n.choose m : ℝ) * K.faceNorm S := by rw [faceNorm, Finset.mul_sum]

/-- Lower bound of Section 2.1 Fact (`main.tex:524-529`): `‖S‖ ≤ ‖Γ^j(S)‖`. -/
theorem faceNorm_le_containmentCard (K : PureComplex V d) {m n : ℕ} (hmn : m ≤ n) (hnd : n ≤ d + 1)
    {S : Finset (Finset V)} (hS : S ⊆ K.facesOfCard m) :
    K.faceNorm S ≤ K.faceNorm (K.containmentCard n S) := by
  classical
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hmul : (n.choose m : ℝ) * K.faceNorm S ≤
      (n.choose m : ℝ) * K.faceNorm (K.containmentCard n S) := by
    rw [← K.sum_containment_count_mul_weight hmn hnd hS, faceNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    have hτcard : τ.card = n :=
      K.card_of_mem_facesOfCard ((K.mem_containmentCard n S).mp hτ).1
    have hsub : S.filter (fun σ => σ ⊆ τ) ⊆ τ.powersetCard m := by
      intro σ hσ
      obtain ⟨hσS, hστ⟩ := mem_filter.mp hσ
      exact mem_powersetCard.mpr ⟨hστ, K.card_of_mem_facesOfCard (hS hσS)⟩
    have hle : (S.filter (fun σ => σ ⊆ τ)).card ≤ n.choose m := by
      have := Finset.card_le_card hsub
      rwa [card_powersetCard, hτcard] at this
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (K.weight_nonneg τ)
  exact le_of_mul_le_mul_left hmul hch_pos

/-- Upper bound of Section 2.1 Fact (`main.tex:524-529`): `‖Γ^j(S)‖ ≤ C(j + 1, i + 1) ‖S‖`. -/
theorem containmentCard_le_choose_mul_faceNorm (K : PureComplex V d) {m n : ℕ} (hmn : m ≤ n)
    (hnd : n ≤ d + 1) {S : Finset (Finset V)} (hS : S ⊆ K.facesOfCard m) :
    K.faceNorm (K.containmentCard n S) ≤ (n.choose m : ℝ) * K.faceNorm S := by
  classical
  rw [← K.sum_containment_count_mul_weight hmn hnd hS, faceNorm]
  refine Finset.sum_le_sum fun τ hτ => ?_
  obtain ⟨_, σ, hσS, hστ⟩ := (K.mem_containmentCard n S).mp hτ
  have hpos : (1 : ℝ) ≤ ((S.filter (fun σ => σ ⊆ τ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ, mem_filter.mpr ⟨hσS, hστ⟩⟩
  calc K.weight τ = 1 * K.weight τ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hpos (K.weight_nonneg τ)

/-- Combined statement of Section 2.1 Fact (`main.tex:524-529`) for dimension-indexed
containment `Γ^j(S)`. -/
theorem faceNorm_containment_bounds (K : PureComplex V d) {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d)
    {S : Finset (Finset V)} (hS : S ⊆ K.facesOfDim i) :
    K.faceNorm S ≤ K.faceNorm (K.containment j S) ∧
      K.faceNorm (K.containment j S) ≤ ((j + 1).choose (i + 1) : ℝ) * K.faceNorm S :=
  ⟨K.faceNorm_le_containmentCard (Nat.add_le_add_right hij 1) (Nat.add_le_add_right hjd 1) hS,
   K.containmentCard_le_choose_mul_faceNorm (Nat.add_le_add_right hij 1)
     (Nat.add_le_add_right hjd 1) hS⟩

/-! ### Link of a Face and Link Weights -/

/-- The link of a face `σ` (either `∅` or a face of `K` with `σ.card ≤ d`) as a pure
`(d - σ.card)`-dimensional simplicial complex, wrapping `PreAbstractSimplicialComplex.link`. -/
def link [DecidableEq V] (K : PureComplex V d) (σ : Finset V)
    (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card ≤ d) :
    PureComplex V (d - σ.card) where
  toComplex := PreAbstractSimplicialComplex.link K.toComplex σ
  finite_faces := K.finite_faces.subset PreAbstractSimplicialComplex.link_le
  card_le ρ hρ := by
    obtain ⟨_, hdis, hρσ⟩ := PreAbstractSimplicialComplex.mem_link.mp hρ
    have hle := K.card_le (ρ ∪ σ) hρσ
    rw [card_union_of_disjoint hdis] at hle
    omega
  exists_top_superset ρ hρ := by
    obtain ⟨_, hdis, hρσ⟩ := PreAbstractSimplicialComplex.mem_link.mp hρ
    obtain ⟨η, hηK, hηcard, hsub⟩ := K.exists_top_superset (ρ ∪ σ) hρσ
    have hσsub : σ ⊆ η := subset_union_right.trans hsub
    refine ⟨η \ σ, ?_, ?_, ?_⟩
    · have hne : (η \ σ).Nonempty := by
        rw [← Finset.card_pos, card_sdiff_of_subset hσsub, hηcard]
        omega
      refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr ⟨hne, sdiff_disjoint, ?_⟩
      rwa [sdiff_union_of_subset hσsub]
    · rw [card_sdiff_of_subset hσsub, hηcard]
      omega
    · intro x hx
      exact mem_sdiff.mpr ⟨hsub (mem_union_left σ hx), Finset.disjoint_left.mp hdis hx⟩
  exists_top := by
    have ⟨η, hηK, hηcard, hση⟩ : ∃ η ∈ K.toComplex, η.card = d + 1 ∧ σ ⊆ η := by
      rcases hσ with rfl | hσK
      · obtain ⟨η, hηK, hηcard⟩ := K.exists_top
        exact ⟨η, hηK, hηcard, empty_subset η⟩
      · exact K.exists_top_superset σ hσK
    refine ⟨η \ σ, ?_, ?_⟩
    · have hne : (η \ σ).Nonempty := by
        rw [← Finset.card_pos, card_sdiff_of_subset hση, hηcard]
        omega
      refine PreAbstractSimplicialComplex.mem_link_nonempty.mpr ⟨hne, sdiff_disjoint, ?_⟩
      rwa [sdiff_union_of_subset hση]
    · rw [card_sdiff_of_subset hση, hηcard]
      omega

/-- Membership characterization for faces of `K.link σ`. -/
theorem mem_link_iff [DecidableEq V] (K : PureComplex V d) {σ ρ : Finset V}
    (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card ≤ d) :
    ρ ∈ (K.link σ hσ hcard).toComplex ↔ ρ.Nonempty ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K.toComplex :=
  PreAbstractSimplicialComplex.mem_link_nonempty (K := K.toComplex)

/-- The top faces of `K.link σ` are in bijection with the top faces of `K` containing `σ`. -/
theorem topFaces_link_eq [DecidableEq V] (K : PureComplex V d) {σ : Finset V}
    (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card ≤ d) :
    (K.link σ hσ hcard).topFaces =
      (K.topFaces.filter (fun η => σ ⊆ η)).image (fun η => η \ σ) := by
  ext ρ
  simp only [mem_topFaces, link, PreAbstractSimplicialComplex.mem_link_nonempty, mem_image,
    mem_filter]
  constructor
  · rintro ⟨⟨hne, hdis, hρσ⟩, hρcard⟩
    refine ⟨ρ ∪ σ, ⟨⟨hρσ, ?_⟩, subset_union_right⟩, union_sdiff_cancel_right hdis⟩
    rw [card_union_of_disjoint hdis, hρcard]
    omega
  · rintro ⟨η, ⟨⟨hηK, hηcard⟩, hση⟩, rfl⟩
    have hcard' : (η \ σ).card = d - σ.card + 1 := by
      rw [card_sdiff_of_subset hση, hηcard]
      omega
    refine ⟨⟨Finset.card_pos.mp (by omega), sdiff_disjoint, ?_⟩, hcard'⟩
    rwa [sdiff_union_of_subset hση]

/-- Lemma (Section 2.1, `main.tex:617-623`): the weight of a face `τ` in the link `K_σ` satisfies
`w_{K_σ}(τ) = w_K(τ ∪ σ) / (C(|σ| + |τ|, |τ|) * w_K(σ))`. -/
theorem weight_link_eq [DecidableEq V] (K : PureComplex V d) {σ τ : Finset V}
    (hσ : σ = ∅ ∨ σ ∈ K.toComplex) (hcard : σ.card ≤ d)
    (hτ : τ ∈ (K.link σ hσ hcard).toComplex) :
    (K.link σ hσ hcard).weight τ =
      K.weight (τ ∪ σ) / (((σ.card + τ.card).choose τ.card : ℝ) * K.weight σ) := by
  classical
  obtain ⟨_, hdis, _⟩ := PreAbstractSimplicialComplex.mem_link.mp hτ
  have hτcard_le : τ.card ≤ d - σ.card + 1 := (K.link σ hσ hcard).card_le τ hτ
  have hcard_union : (τ ∪ σ).card = σ.card + τ.card := by
    rw [card_union_of_disjoint hdis, add_comm]
  have hσ_mem_card : σ ∈ K.facesOfCard σ.card := by
    rcases hσ with rfl | hσK
    · simp
    · exact (K.mem_facesOfCard_of_pos (Finset.card_pos.mpr
        (K.toComplex.isRelLowerSet_faces hσK).1)).mpr ⟨hσK, rfl⟩
  have hcard_top :
      (K.link σ hσ hcard).topFaces.card = (K.topFaces.filter (fun η => σ ⊆ η)).card := by
    rw [K.topFaces_link_eq hσ hcard]
    refine card_image_of_injOn fun η₁ hη₁ η₂ hη₂ heq => ?_
    have h₁ := (mem_filter.mp hη₁).2
    have h₂ := (mem_filter.mp hη₂).2
    calc η₁ = (η₁ \ σ) ∪ σ := (sdiff_union_of_subset h₁).symm
      _ = (η₂ \ σ) ∪ σ := by rw [heq]
      _ = η₂ := sdiff_union_of_subset h₂
  have hcard_filt :
      ((K.link σ hσ hcard).topFaces.filter (fun ρ => τ ⊆ ρ)).card =
        (K.topFaces.filter (fun η => τ ∪ σ ⊆ η)).card := by
    have hbij :
        (K.link σ hσ hcard).topFaces.filter (fun ρ => τ ⊆ ρ) =
          (K.topFaces.filter (fun η => τ ∪ σ ⊆ η)).image (fun η => η \ σ) := by
      rw [K.topFaces_link_eq hσ hcard]
      ext ρ
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨η, ⟨hηtop, hση⟩, rfl⟩, hτη⟩
        exact ⟨η, ⟨hηtop, union_subset (hτη.trans sdiff_subset) hση⟩, rfl⟩
      · rintro ⟨η, ⟨hηtop, hτσ⟩, rfl⟩
        refine ⟨⟨η, ⟨hηtop, subset_union_right.trans hτσ⟩, rfl⟩, ?_⟩
        intro x hx
        exact mem_sdiff.mpr ⟨hτσ (mem_union_left σ hx), Finset.disjoint_left.mp hdis hx⟩
    rw [hbij]
    refine card_image_of_injOn fun η₁ hη₁ η₂ hη₂ heq => ?_
    have h₁ := subset_union_right.trans (mem_filter.mp hη₁).2
    have h₂ := subset_union_right.trans (mem_filter.mp hη₂).2
    calc η₁ = (η₁ \ σ) ∪ σ := (sdiff_union_of_subset h₁).symm
      _ = (η₂ \ σ) ∪ σ := by rw [heq]
      _ = η₂ := sdiff_union_of_subset h₂
  have hsub_eq : d - σ.card + 1 = d + 1 - σ.card := by omega
  have hbinom :
      ((d + 1 - σ.card).choose τ.card : ℝ) * ((d + 1).choose σ.card : ℝ) =
        ((σ.card + τ.card).choose τ.card : ℝ) * ((d + 1).choose (σ.card + τ.card) : ℝ) := by
    have h1 := choose_sub_mul_choose (d := d) (m := σ.card) (n := σ.card + τ.card)
      (Nat.le_add_right _ _) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h1
    exact_mod_cast h1
  have htop_pos : (K.topFaces.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.topFaces_card_pos.ne'
  have hfilt_pos : ((K.topFaces.filter (fun η => σ ⊆ η)).card : ℝ) ≠ 0 := by
    obtain ⟨η, hη, hση⟩ := K.exists_topFaces_superset hσ_mem_card
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨η, mem_filter.mpr ⟨hη, hση⟩⟩).ne'
  have hc1 : ((d - σ.card + 1).choose τ.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hτcard_le).ne'
  have hc2 : ((d + 1).choose (σ.card + τ.card) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc3 : ((d + 1).choose σ.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc4 : ((σ.card + τ.card).choose τ.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [(K.link σ hσ hcard).weight_eq_div, K.weight_eq_div (τ ∪ σ), K.weight_eq_div σ]
  rw [hcard_top, hcard_filt, hcard_union]
  rw [hsub_eq] at hc1 ⊢
  field_simp [htop_pos, hfilt_pos, hc1, hc2, hc3, hc4]
  linear_combination
    - (((K.topFaces.filter (fun η => τ ∪ σ ⊆ η)).card : ℝ) * hbinom)

/-! ### Simplicial Isomorphism -/

/-- Two pre-abstract simplicial complexes are isomorphic (`K ≅ L`, Definition in Section 2.1,
`main.tex:625-631`) if there is an order isomorphism between their face posets. -/
abbrev SimplicialIso (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W) :=
  TauCeti.SetLike.Face K ≃o TauCeti.SetLike.Face L

/-- Helper: an order isomorphism of face posets never decreases face cardinality. -/
private theorem simplicialIso_card_le {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (e : SimplicialIso K L) :
    ∀ (n : ℕ) (σ : TauCeti.SetLike.Face K), σ.1.card = n → n ≤ (e σ).1.card := by
  classical
  intro n
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ m ih =>
    intro s hs
    cases m with
    | zero =>
      exact Finset.card_pos.mpr (L.isRelLowerSet_faces (e s).2).1
    | succ m' =>
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.1.card)
      have hne : (s.1.erase v).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hv]; omega)
      have hmem : s.1.erase v ∈ K :=
        (K.isRelLowerSet_faces s.2).2 (Finset.erase_subset v s.1) hne
      let s' : TauCeti.SetLike.Face K := ⟨s.1.erase v, hmem⟩
      have hlt : s' < s := Finset.erase_ssubset hv
      have hlt' : e s' < e s := e.strictMono hlt
      have hcard' : m' + 1 ≤ (e s').1.card := ih s' (by
        change (s.1.erase v).card = m' + 1
        rw [Finset.card_erase_of_mem hv, hs]; omega)
      have hcard_lt : (e s').1.card < (e s).1.card := Finset.card_lt_card hlt'
      omega

/-- A simplicial isomorphism preserves face cardinality. -/
theorem simplicialIso_card_eq {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} (e : SimplicialIso K L)
    (σ : TauCeti.SetLike.Face K) : (e σ).1.card = σ.1.card := by
  refine le_antisymm ?_ (simplicialIso_card_le e σ.1.card σ rfl)
  have h := simplicialIso_card_le e.symm (e σ).1.card (e σ) rfl
  rwa [e.symm_apply_apply] at h

/-- Build a `SimplicialIso` from a bijection between vertex sets preserving faces. -/
def simplicialIsoOfVertexEquiv [DecidableEq V] [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : V → W) (g : W → V)
    (hfg : ∀ v, ({v} : Finset V) ∈ K → g (f v) = v)
    (hgf : ∀ w, ({w} : Finset W) ∈ L → f (g w) = w)
    (hf : ∀ σ ∈ K, σ.image f ∈ L)
    (hg : ∀ τ ∈ L, τ.image g ∈ K) : SimplicialIso K L where
  toFun σ := ⟨σ.1.image f, hf σ.1 σ.2⟩
  invFun τ := ⟨τ.1.image g, hg τ.1 τ.2⟩
  left_inv σ := by
    apply Subtype.ext
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hfg u (PreAbstractSimplicialComplex.singleton_mem_of_mem σ.2 hu)]
    · intro hv
      exact ⟨f v, ⟨v, hv, rfl⟩, hfg v (PreAbstractSimplicialComplex.singleton_mem_of_mem σ.2 hv)⟩
  right_inv τ := by
    apply Subtype.ext
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hgf u (PreAbstractSimplicialComplex.singleton_mem_of_mem τ.2 hu)]
    · intro hw
      exact ⟨g w, ⟨w, hw, rfl⟩, hgf w (PreAbstractSimplicialComplex.singleton_mem_of_mem τ.2 hw)⟩
  map_rel_iff' := by
    intro σ₁ σ₂
    change σ₁.1.image f ⊆ σ₂.1.image f ↔ σ₁.1 ⊆ σ₂.1
    constructor
    · intro h v hv
      have hv' : f v ∈ σ₂.1.image f := h (Finset.mem_image_of_mem f hv)
      obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp hv'
      have hvu : v = u := by
        have h1 := hfg v (PreAbstractSimplicialComplex.singleton_mem_of_mem σ₁.2 hv)
        have h2 := hfg u (PreAbstractSimplicialComplex.singleton_mem_of_mem σ₂.2 hu)
        rw [← h1, ← hfu, h2]
      rwa [hvu]
    · exact Finset.image_subset_image

/-- A simplicial isomorphism between pure `d`-dimensional complexes preserves face weights. -/
theorem weight_simplicialIso {K : PureComplex V d} {L : PureComplex W d}
    (e : SimplicialIso K.toComplex L.toComplex) (σ : TauCeti.SetLike.Face K.toComplex) :
    L.weight (e σ).1 = K.weight σ.1 := by
  classical
  have hcard : (e σ).1.card = σ.1.card := simplicialIso_card_eq e σ
  have htop_card : L.topFaces.card = K.topFaces.card := by
    refine Finset.card_bij (fun τ hτ => (e.symm ⟨τ, ((L.mem_topFaces).mp hτ).1⟩).1) ?_ ?_ ?_
    · intro τ hτ
      have hτK : τ ∈ L.toComplex := ((L.mem_topFaces).mp hτ).1
      have hτc : τ.card = d + 1 := ((L.mem_topFaces).mp hτ).2
      exact (K.mem_topFaces).mpr ⟨(e.symm ⟨τ, hτK⟩).2,
        (simplicialIso_card_eq e.symm ⟨τ, hτK⟩).trans hτc⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 := ((L.mem_topFaces).mp hτ₁).1
      have h2 := ((L.mem_topFaces).mp hτ₂).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro η hη
      have hηK := ((K.mem_topFaces).mp hη).1
      have hηc := ((K.mem_topFaces).mp hη).2
      refine ⟨(e ⟨η, hηK⟩).1, (L.mem_topFaces).mpr ⟨(e ⟨η, hηK⟩).2,
        (simplicialIso_card_eq e ⟨η, hηK⟩).trans hηc⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨η, hηK⟩)
  have hfilt_card :
      (L.topFaces.filter (fun τ => (e σ).1 ⊆ τ)).card =
        (K.topFaces.filter (fun η => σ.1 ⊆ η)).card := by
    refine Finset.card_bij
      (fun τ hτ => (e.symm ⟨τ, ((L.mem_topFaces).mp (mem_filter.mp hτ).1).1⟩).1) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨hτtop, hsub⟩ := mem_filter.mp hτ
      have hτL := ((L.mem_topFaces).mp hτtop).1
      have hτc := ((L.mem_topFaces).mp hτtop).2
      refine mem_filter.mpr ⟨(K.mem_topFaces).mpr ⟨(e.symm ⟨τ, hτL⟩).2,
        (simplicialIso_card_eq e.symm ⟨τ, hτL⟩).trans hτc⟩, ?_⟩
      have hle : e σ ≤ ⟨τ, hτL⟩ := hsub
      have hmono : e.symm (e σ) ≤ e.symm ⟨τ, hτL⟩ := e.symm.monotone hle
      rwa [e.symm_apply_apply] at hmono
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 := ((L.mem_topFaces).mp (mem_filter.mp hτ₁).1).1
      have h2 := ((L.mem_topFaces).mp (mem_filter.mp hτ₂).1).1
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro η hη
      obtain ⟨hηtop, hsub⟩ := mem_filter.mp hη
      have hηK := ((K.mem_topFaces).mp hηtop).1
      have hηc := ((K.mem_topFaces).mp hηtop).2
      refine ⟨(e ⟨η, hηK⟩).1, mem_filter.mpr ⟨(L.mem_topFaces).mpr ⟨(e ⟨η, hηK⟩).2,
        (simplicialIso_card_eq e ⟨η, hηK⟩).trans hηc⟩, e.monotone hsub⟩, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨η, hηK⟩)
  rw [L.weight_eq_div, K.weight_eq_div, hcard, htop_card, hfilt_card]

end PureComplex

end Papers.arxiv_2210_15714
