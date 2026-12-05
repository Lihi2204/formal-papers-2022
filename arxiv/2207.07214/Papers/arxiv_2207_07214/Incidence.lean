module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.Defs
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Incidence Matrices of the Second Kind and Factorizations

Formalizes the general and special incidence and quasi-incidence matrices of the second kind
(`S(M_G)` and `T(M_G)`) from Section 2 of `arXiv:2207.07214`, proves the factorizations
`S * Sᴴ = L(M_G)` and `T * Tᴴ = Q(M_G)`, deduces positive semidefiniteness of `L(M_G)` and
`Q(M_G)`, and establishes unimodular column-gauge uniqueness.

## Main declarations

- `DigonOrientation`, `DigonOrientation.ofLinearOrder`, `DigonOrientation.nonempty`
- `IsIncidenceS`, `IsIncidenceT`, `incidenceSEntry`, `incidenceTEntry`,
  `incidenceS`, `incidenceT`, `isIncidenceS_incidenceS`, `isIncidenceT_incidenceT`
- `isIncidenceS_mul_conjTranspose`, `isIncidenceT_mul_conjTranspose`,
  `incidenceS_mul_conjTranspose`, `incidenceT_mul_conjTranspose`
- `posSemidef_hermitianLapSecond`, `posSemidef_hermitianQuasiLapSecond`
- `isIncidenceS_col_gauge`, `isIncidenceT_col_gauge`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 2 (lines 168–206): `IsIncidenceS`, `IsIncidenceT`, `DigonOrientation`, `incidenceS`,
    `incidenceT`, `isIncidenceS_mul_conjTranspose`, `isIncidenceT_mul_conjTranspose`,
    `posSemidef_hermitianLapSecond`, `posSemidef_hermitianQuasiLapSecond`.

## Formalization Notes

See `README.md#formalization-notes` regarding the swapped English head/tail labels in the
special-case formulas for `S(M_G)` and `T(M_G)` (lines 183–184, 201–202); `incidenceS` and
`incidenceT` follow the paper's general recurrences (lines 170–175, 190–195) and factorization
identities `L = S Sᴴ`, `Q = T Tᴴ` (line 206).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2207_07214

variable {V : Type*}

/-- An arbitrary orientation of the undirected (digon) edges of a mixed graph `X`, assigning each
digon `u ↔ v` a unique direction `dir u v` or `dir v u`. -/
@[ext]
structure DigonOrientation (X : MixedGraph V) where
  /-- Chosen direction relation on digon edges. -/
  dir : V → V → Prop
  /-- Asymmetry of the chosen digon orientation. -/
  dir_asymm : ∀ ⦃u v : V⦄, dir u v → ¬ dir v u
  /-- The orientation covers exactly the digon edges of `X`. -/
  digon_iff : ∀ ⦃u v : V⦄, X.digon.Adj u v ↔ dir u v ∨ dir v u

/-- Any linear order on `V` induces a canonical orientation of the digons of `X`. -/
def DigonOrientation.ofLinearOrder [LinearOrder V] (X : MixedGraph V) : DigonOrientation X where
  dir u v := X.digon.Adj u v ∧ u < v
  dir_asymm _ _ h1 h2 := lt_asymm h1.2 h2.2
  digon_iff u v := by
    constructor
    · intro h
      rcases lt_or_gt_of_ne (X.digon.ne_of_adj h) with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h.symm, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h.symm

/-- Every mixed graph admits at least one `DigonOrientation`. -/
theorem DigonOrientation.nonempty (X : MixedGraph V) : Nonempty (DigonOrientation X) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO (WellOrderingRel (α := V))
  exact ⟨DigonOrientation.ofLinearOrder X⟩

/-- General incidence matrix predicate `IsIncidenceS X S` (Section 2, lines 170–176):
entries have modulus `1` on incident pairs `(v, e)` and `0` otherwise, and satisfy
`s_{ie} = -s_{je}` on digons and `s_{ie} = -omega2 * s_{je}` on directed arcs `v_i → v_j`. -/
def IsIncidenceS [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (S : Matrix V X.underlyingGraph.edgeFinset ℂ) : Prop :=
  (∀ (v : V) (e : X.underlyingGraph.edgeFinset),
    (v ∈ e.1 → ‖S v e‖ = 1) ∧ (v ∉ e.1 → S v e = 0)) ∧
  (∀ (u v : V) (e : X.underlyingGraph.edgeFinset), e.1 = s(u, v) →
    (X.digon.Adj u v → S u e = -S v e) ∧
    (X.arc u v → S u e = -omega2 * S v e))

/-- General quasi-incidence matrix predicate `IsIncidenceT X T` (Section 2, lines 190–196):
entries have modulus `1` on incident pairs `(v, e)` and `0` otherwise, and satisfy
`t_{ie} = t_{je}` on digons and `t_{ie} = omega2 * t_{je}` on directed arcs `v_i → v_j`. -/
def IsIncidenceT [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (T : Matrix V X.underlyingGraph.edgeFinset ℂ) : Prop :=
  (∀ (v : V) (e : X.underlyingGraph.edgeFinset),
    (v ∈ e.1 → ‖T v e‖ = 1) ∧ (v ∉ e.1 → T v e = 0)) ∧
  (∀ (u v : V) (e : X.underlyingGraph.edgeFinset), e.1 = s(u, v) →
    (X.digon.Adj u v → T u e = T v e) ∧
    (X.arc u v → T u e = omega2 * T v e))

theorem IsIncidenceS.norm_eq_one [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {v : V} {e : X.underlyingGraph.edgeFinset} (hv : v ∈ e.1) : ‖S v e‖ = 1 :=
  (hS.1 v e).1 hv

theorem IsIncidenceS.eq_zero_of_notMem [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {v : V} {e : X.underlyingGraph.edgeFinset} (hv : v ∉ e.1) : S v e = 0 :=
  (hS.1 v e).2 hv

theorem IsIncidenceS.digon_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (hd : X.digon.Adj u v) : S u e = -S v e :=
  (hS.2 u v e he).1 hd

theorem IsIncidenceS.arc_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (ha : X.arc u v) : S u e = -omega2 * S v e :=
  (hS.2 u v e he).2 ha

theorem IsIncidenceT.norm_eq_one [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X T)
    {v : V} {e : X.underlyingGraph.edgeFinset} (hv : v ∈ e.1) : ‖T v e‖ = 1 :=
  (hT.1 v e).1 hv

theorem IsIncidenceT.eq_zero_of_notMem [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X T)
    {v : V} {e : X.underlyingGraph.edgeFinset} (hv : v ∉ e.1) : T v e = 0 :=
  (hT.1 v e).2 hv

theorem IsIncidenceT.digon_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X T)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (hd : X.digon.Adj u v) : T u e = T v e :=
  (hT.2 u v e he).1 hd

theorem IsIncidenceT.arc_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X T)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (ha : X.arc u v) : T u e = omega2 * T v e :=
  (hT.2 u v e he).2 ha

/-- Entrywise formula for the special incidence matrix of the second kind `S(M_G)` relative to a
digon orientation `o`: for an edge `e = s(u, v)`, assigns `1` at `u` and `-star omega2` at `v`
when `X.arc u v`, and `1` at `u` and `-1` at `v` when `o.dir u v`. -/
noncomputable def incidenceSEntry [DecidableEq V] (X : MixedGraph V)
    (o : DigonOrientation X) (v : V) (e : Sym2 V) : ℂ := by
  classical
  exact if h : e ∈ X.underlyingGraph.edgeSet ∧ v ∈ e then
    let w := Sym2.Mem.other h.2
    if X.arc v w then 1
    else if X.arc w v then -star omega2
    else if o.dir v w then 1
    else if o.dir w v then -1
    else 0
  else 0

/-- Entrywise formula for the special quasi-incidence matrix of the second kind `T(M_G)`:
for an edge `e = s(u, v)`, assigns `1` at `u` and `star omega2` at `v` when `X.arc u v`, and
`1` at both endpoints when `X.digon.Adj u v`. -/
noncomputable def incidenceTEntry [DecidableEq V] (X : MixedGraph V)
    (v : V) (e : Sym2 V) : ℂ := by
  classical
  exact if h : e ∈ X.underlyingGraph.edgeSet ∧ v ∈ e then
    let w := Sym2.Mem.other h.2
    if X.arc v w then 1
    else if X.arc w v then star omega2
    else if X.digon.Adj v w then 1
    else 0
  else 0

/-- Non-incident pairs have zero entry in `incidenceSEntry`. -/
theorem incidenceSEntry_of_notMem [DecidableEq V] (X : MixedGraph V) (o : DigonOrientation X)
    {v : V} {e : Sym2 V} (h : v ∉ e) : incidenceSEntry X o v e = 0 := by
  unfold incidenceSEntry; simp [h]

/-- Non-edges have zero entry in `incidenceSEntry`. -/
theorem incidenceSEntry_of_not_edge [DecidableEq V] (X : MixedGraph V) (o : DigonOrientation X)
    {v : V} {e : Sym2 V} (h : e ∉ X.underlyingGraph.edgeSet) : incidenceSEntry X o v e = 0 := by
  unfold incidenceSEntry; simp [h]

/-- Non-incident pairs have zero entry in `incidenceTEntry`. -/
theorem incidenceTEntry_of_notMem [DecidableEq V] (X : MixedGraph V)
    {v : V} {e : Sym2 V} (h : v ∉ e) : incidenceTEntry X v e = 0 := by
  unfold incidenceTEntry; simp [h]

/-- Non-edges have zero entry in `incidenceTEntry`. -/
theorem incidenceTEntry_of_not_edge [DecidableEq V] (X : MixedGraph V)
    {v : V} {e : Sym2 V} (h : e ∉ X.underlyingGraph.edgeSet) : incidenceTEntry X v e = 0 := by
  unfold incidenceTEntry; simp [h]

private lemma other_mk_left {u v : V} (hm : u ∈ s(u, v)) :
    Sym2.Mem.other hm = v := by
  have h := Sym2.other_spec hm
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

private lemma other_mk_right {u v : V} (hm : v ∈ s(u, v)) :
    Sym2.Mem.other hm = u := by
  have h := Sym2.other_spec hm
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact h2.trans h1
  · exact h2

/-- Evaluation of `incidenceSEntry` at the start vertex of a directed arc `u → v`. -/
@[simp] theorem incidenceSEntry_arc_left [DecidableEq V] (X : MixedGraph V)
    (o : DigonOrientation X) {u v : V} (h : X.arc u v) :
    incidenceSEntry X o u s(u, v) = 1 := by
  unfold incidenceSEntry
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ u ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_arc h, Sym2.mem_mk_left u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_left, h, ↓reduceIte]

/-- Evaluation of `incidenceSEntry` at the end vertex of a directed arc `u → v`. -/
@[simp] theorem incidenceSEntry_arc_right [DecidableEq V] (X : MixedGraph V)
    (o : DigonOrientation X) {u v : V} (h : X.arc u v) :
    incidenceSEntry X o v s(u, v) = -star omega2 := by
  unfold incidenceSEntry
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ v ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_arc h, Sym2.mem_mk_right u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_right, X.arc_asymm h, h, ↓reduceIte]

/-- Evaluation of `incidenceSEntry` at the start vertex of an oriented digon `o.dir u v`. -/
@[simp] theorem incidenceSEntry_digon_left [DecidableEq V] (X : MixedGraph V)
    (o : DigonOrientation X) {u v : V} (h : o.dir u v) :
    incidenceSEntry X o u s(u, v) = 1 := by
  unfold incidenceSEntry
  have hdig : X.digon.Adj u v := (o.digon_iff).mpr (Or.inl h)
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ u ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_digon hdig, Sym2.mem_mk_left u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_left, X.disjoint_digon_arc hdig,
    X.disjoint_digon_arc_symm hdig, h, ↓reduceIte]

/-- Evaluation of `incidenceSEntry` at the end vertex of an oriented digon `o.dir u v`. -/
@[simp] theorem incidenceSEntry_digon_right [DecidableEq V] (X : MixedGraph V)
    (o : DigonOrientation X) {u v : V} (h : o.dir u v) :
    incidenceSEntry X o v s(u, v) = -1 := by
  unfold incidenceSEntry
  have hdig : X.digon.Adj u v := (o.digon_iff).mpr (Or.inl h)
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ v ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_digon hdig, Sym2.mem_mk_right u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_right, X.disjoint_digon_arc_symm hdig,
    X.disjoint_digon_arc hdig, o.dir_asymm h, h, ↓reduceIte]

/-- Evaluation of `incidenceTEntry` at the start vertex of a directed arc `u → v`. -/
@[simp] theorem incidenceTEntry_arc_left [DecidableEq V] (X : MixedGraph V)
    {u v : V} (h : X.arc u v) :
    incidenceTEntry X u s(u, v) = 1 := by
  unfold incidenceTEntry
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ u ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_arc h, Sym2.mem_mk_left u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_left, h, ↓reduceIte]

/-- Evaluation of `incidenceTEntry` at the end vertex of a directed arc `u → v`. -/
@[simp] theorem incidenceTEntry_arc_right [DecidableEq V] (X : MixedGraph V)
    {u v : V} (h : X.arc u v) :
    incidenceTEntry X v s(u, v) = star omega2 := by
  unfold incidenceTEntry
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ v ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_arc h, Sym2.mem_mk_right u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_right, X.arc_asymm h, h, ↓reduceIte]

/-- Evaluation of `incidenceTEntry` at an endpoint of an undirected digon `u ↔ v`. -/
@[simp] theorem incidenceTEntry_digon_left [DecidableEq V] (X : MixedGraph V)
    {u v : V} (h : X.digon.Adj u v) :
    incidenceTEntry X u s(u, v) = 1 := by
  unfold incidenceTEntry
  have hmem : s(u, v) ∈ X.underlyingGraph.edgeSet ∧ u ∈ s(u, v) :=
    ⟨X.adj_underlyingGraph_of_digon h, Sym2.mem_mk_left u v⟩
  simp only [hmem, and_self, ↓reduceDIte, other_mk_left, X.disjoint_digon_arc h,
    X.disjoint_digon_arc_symm h, h, ↓reduceIte]

/-- Evaluation of `incidenceTEntry` at the other endpoint of an undirected digon `u ↔ v`. -/
@[simp] theorem incidenceTEntry_digon_right [DecidableEq V] (X : MixedGraph V)
    {u v : V} (h : X.digon.Adj u v) :
    incidenceTEntry X v s(u, v) = 1 := by
  rw [Sym2.eq_swap]; exact incidenceTEntry_digon_left X h.symm

/-- Every incident entry of `incidenceSEntry` has complex norm `1`. -/
theorem norm_incidenceSEntry_of_mem [DecidableEq V] (X : MixedGraph V) (o : DigonOrientation X)
    {v : V} {e : Sym2 V} (he : e ∈ X.underlyingGraph.edgeSet) (hv : v ∈ e) :
    ‖incidenceSEntry X o v e‖ = 1 := by
  let w := Sym2.Mem.other hv
  have heq : s(v, w) = e := Sym2.other_spec hv
  rw [← heq] at he ⊢
  have hadj : X.underlyingGraph.Adj v w := he
  rcases hadj with hdig | harc | harc'
  · rcases (o.digon_iff).mp hdig with hdir | hdir
    · rw [incidenceSEntry_digon_left X o hdir, norm_one]
    · rw [Sym2.eq_swap, incidenceSEntry_digon_right X o hdir, norm_neg, norm_one]
  · rw [incidenceSEntry_arc_left X o harc, norm_one]
  · rw [Sym2.eq_swap, incidenceSEntry_arc_right X o harc', norm_neg, norm_star_omega2]

/-- Every incident entry of `incidenceTEntry` has complex norm `1`. -/
theorem norm_incidenceTEntry_of_mem [DecidableEq V] (X : MixedGraph V)
    {v : V} {e : Sym2 V} (he : e ∈ X.underlyingGraph.edgeSet) (hv : v ∈ e) :
    ‖incidenceTEntry X v e‖ = 1 := by
  let w := Sym2.Mem.other hv
  have heq : s(v, w) = e := Sym2.other_spec hv
  rw [← heq] at he ⊢
  have hadj : X.underlyingGraph.Adj v w := he
  rcases hadj with hdig | harc | harc'
  · rw [incidenceTEntry_digon_left X hdig, norm_one]
  · rw [incidenceTEntry_arc_left X harc, norm_one]
  · rw [Sym2.eq_swap, incidenceTEntry_arc_right X harc', norm_star_omega2]

section

variable [Fintype V] [DecidableEq V]

/-- The special incidence matrix of the second kind `S(M_G)` (relative to a digon orientation `o`),
indexed by `V × X.underlyingGraph.edgeFinset`. -/
noncomputable def incidenceS (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (o : DigonOrientation X) :
    Matrix V X.underlyingGraph.edgeFinset ℂ :=
  Matrix.of fun v e ↦ incidenceSEntry X o v e.1

/-- Definitional expansion of `incidenceS`. -/
theorem incidenceS_def (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (o : DigonOrientation X) :
    incidenceS X o = Matrix.of fun v e ↦ incidenceSEntry X o v e.1 := by rfl

@[simp] theorem incidenceS_apply (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (o : DigonOrientation X)
    (v : V) (e : X.underlyingGraph.edgeFinset) :
    incidenceS X o v e = incidenceSEntry X o v e.1 := by rfl

/-- The special quasi-incidence matrix of the second kind `T(M_G)`, indexed by
`V × X.underlyingGraph.edgeFinset`. -/
noncomputable def incidenceT (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    Matrix V X.underlyingGraph.edgeFinset ℂ :=
  Matrix.of fun v e ↦ incidenceTEntry X v e.1

/-- Definitional expansion of `incidenceT`. -/
theorem incidenceT_def (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    incidenceT X = Matrix.of fun v e ↦ incidenceTEntry X v e.1 := by rfl

@[simp] theorem incidenceT_apply (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (v : V) (e : X.underlyingGraph.edgeFinset) :
    incidenceT X v e = incidenceTEntry X v e.1 := by rfl

/-- `incidenceS X o` satisfies the general incidence-matrix predicate `IsIncidenceS X`. -/
theorem isIncidenceS_incidenceS (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (o : DigonOrientation X) :
    IsIncidenceS X (incidenceS X o) := by
  refine ⟨fun v e ↦
    ⟨fun hv ↦ norm_incidenceSEntry_of_mem X o (SimpleGraph.mem_edgeFinset.mp e.2) hv,
      fun hv ↦ incidenceSEntry_of_notMem X o hv⟩,
    fun u v e he ↦ ⟨fun hdig ↦ ?_, fun harc ↦ ?_⟩⟩
  · simp only [incidenceS_apply, he]
    rcases (o.digon_iff).mp hdig with hdir | hdir
    · rw [incidenceSEntry_digon_left X o hdir, incidenceSEntry_digon_right X o hdir]; ring
    · rw [Sym2.eq_swap, incidenceSEntry_digon_right X o hdir,
        incidenceSEntry_digon_left X o hdir]
  · simp only [incidenceS_apply, he, incidenceSEntry_arc_left X o harc,
      incidenceSEntry_arc_right X o harc]
    calc (1 : ℂ) = omega2 * star omega2 := omega2_mul_star.symm
      _ = -omega2 * -star omega2 := by ring

/-- `incidenceT X` satisfies the general quasi-incidence-matrix predicate `IsIncidenceT X`. -/
theorem isIncidenceT_incidenceT (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    IsIncidenceT X (incidenceT X) := by
  refine ⟨fun v e ↦
    ⟨fun hv ↦ norm_incidenceTEntry_of_mem X (SimpleGraph.mem_edgeFinset.mp e.2) hv,
      fun hv ↦ incidenceTEntry_of_notMem X hv⟩,
    fun u v e he ↦ ⟨fun hdig ↦ ?_, fun harc ↦ ?_⟩⟩
  · simp only [incidenceT_apply, he, incidenceTEntry_digon_left X hdig,
      incidenceTEntry_digon_right X hdig]
  · simp only [incidenceT_apply, he, incidenceTEntry_arc_left X harc,
      incidenceTEntry_arc_right X harc]
    exact omega2_mul_star.symm

private lemma mul_star_self_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma card_filter_mem_edgeFinset (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u : V) :
    (Finset.univ.filter fun e : X.underlyingGraph.edgeFinset ↦ u ∈ e.1).card =
      X.underlyingGraph.degree u := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro e he
    rw [Finset.mem_filter] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.2, he.2⟩
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr he.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩

/-- Factorization `S * Sᴴ = L(M_G)` for any general incidence matrix `S` satisfying
`IsIncidenceS X S` (Section 2, line 206). -/
theorem isIncidenceS_mul_conjTranspose (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S) :
    S * Sᴴ = hermitianLapSecond X := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    rw [hermitianLapSecond_diag]
    have hterm : ∀ e : X.underlyingGraph.edgeFinset,
        S u e * Sᴴ e u = if u ∈ e.1 then 1 else 0 := fun e ↦ by
      rw [Matrix.conjTranspose_apply]
      by_cases hu : u ∈ e.1
      · simp only [hu, ↓reduceIte]; exact mul_star_self_eq_one ((hS.1 u e).1 hu)
      · simp only [hu, ↓reduceIte, (hS.1 u e).2 hu, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    exact_mod_cast card_filter_mem_edgeFinset X u
  · rw [hermitianLapSecond_apply_of_ne X huv]
    by_cases hadj : X.underlyingGraph.Adj u v
    · let e₀ : X.underlyingGraph.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · rw [Matrix.conjTranspose_apply]
        have hvv : S v e₀ * star (S v e₀) = 1 :=
          mul_star_self_eq_one ((hS.1 v e₀).1 (Sym2.mem_mk_right u v))
        rcases hadj with hdig | harc | harc'
        · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig,
            (hS.2 u v e₀ rfl).1 hdig, neg_mul, hvv]
        · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc,
            (hS.2 u v e₀ rfl).2 harc, mul_assoc, hvv, mul_one]
        · have hvu : S v e₀ = -omega2 * S u e₀ := (hS.2 v u e₀ Sym2.eq_swap).2 harc'
          have huu : S u e₀ * star (S u e₀) = 1 :=
            mul_star_self_eq_one ((hS.1 u e₀).1 (Sym2.mem_mk_left u v))
          rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc',
            hvu, star_mul, star_neg]
          calc S u e₀ * (star (S u e₀) * -star omega2)
              = (S u e₀ * star (S u e₀)) * -star omega2 := by ring
            _ = -star omega2 := by rw [huu, one_mul]
      · intro e _ hne
        rw [Matrix.conjTranspose_apply]
        by_cases hu : u ∈ e.1
        · by_cases hv : v ∈ e.1
          · exfalso; exact hne (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩))
          · rw [(hS.1 v e).2 hv, star_zero, mul_zero]
        · rw [(hS.1 u e).2 hu, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_not_adj omega2 hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      by_cases hu : u ∈ e.1
      · have hv : v ∉ e.1 := fun hv ↦ hadj <| by
          have heq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
          have hem := SimpleGraph.mem_edgeFinset.mp e.2
          rwa [heq] at hem
        rw [(hS.1 v e).2 hv, star_zero, mul_zero]
      · rw [(hS.1 u e).2 hu, zero_mul]

/-- Factorization `T * Tᴴ = Q(M_G)` for any general quasi-incidence matrix `T` satisfying
`IsIncidenceT X T` (Section 2, line 206). -/
theorem isIncidenceT_mul_conjTranspose (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X T) :
    T * Tᴴ = hermitianQuasiLapSecond X := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    rw [hermitianQuasiLapSecond_diag]
    have hterm : ∀ e : X.underlyingGraph.edgeFinset,
        T u e * Tᴴ e u = if u ∈ e.1 then 1 else 0 := fun e ↦ by
      rw [Matrix.conjTranspose_apply]
      by_cases hu : u ∈ e.1
      · simp only [hu, ↓reduceIte]; exact mul_star_self_eq_one ((hT.1 u e).1 hu)
      · simp only [hu, ↓reduceIte, (hT.1 u e).2 hu, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    exact_mod_cast card_filter_mem_edgeFinset X u
  · rw [hermitianQuasiLapSecond_apply_of_ne X huv]
    by_cases hadj : X.underlyingGraph.Adj u v
    · let e₀ : X.underlyingGraph.edgeFinset := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · rw [Matrix.conjTranspose_apply]
        have hvv : T v e₀ * star (T v e₀) = 1 :=
          mul_star_self_eq_one ((hT.1 v e₀).1 (Sym2.mem_mk_right u v))
        rcases hadj with hdig | harc | harc'
        · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig,
            (hT.2 u v e₀ rfl).1 hdig, hvv]
        · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc,
            (hT.2 u v e₀ rfl).2 harc, mul_assoc, hvv, mul_one]
        · have hvu : T v e₀ = omega2 * T u e₀ := (hT.2 v u e₀ Sym2.eq_swap).2 harc'
          have huu : T u e₀ * star (T u e₀) = 1 :=
            mul_star_self_eq_one ((hT.1 u e₀).1 (Sym2.mem_mk_left u v))
          rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc',
            hvu, star_mul]
          calc T u e₀ * (star (T u e₀) * star omega2)
              = (T u e₀ * star (T u e₀)) * star omega2 := by ring
            _ = star omega2 := by rw [huu, one_mul]
      · intro e _ hne
        rw [Matrix.conjTranspose_apply]
        by_cases hu : u ∈ e.1
        · by_cases hv : v ∈ e.1
          · exfalso; exact hne (Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩))
          · rw [(hT.1 v e).2 hv, star_zero, mul_zero]
        · rw [(hT.1 u e).2 hu, zero_mul]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_not_adj omega2 hadj]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      by_cases hu : u ∈ e.1
      · have hv : v ∉ e.1 := fun hv ↦ hadj <| by
          have heq : e.1 = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
          have hem := SimpleGraph.mem_edgeFinset.mp e.2
          rwa [heq] at hem
        rw [(hT.1 v e).2 hv, star_zero, mul_zero]
      · rw [(hT.1 u e).2 hu, zero_mul]

/-- Factorization `incidenceS X o * (incidenceS X o)ᴴ = hermitianLapSecond X`. -/
theorem incidenceS_mul_conjTranspose (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (o : DigonOrientation X) :
    incidenceS X o * (incidenceS X o)ᴴ = hermitianLapSecond X :=
  isIncidenceS_mul_conjTranspose X (isIncidenceS_incidenceS X o)

/-- Factorization `incidenceT X * (incidenceT X)ᴴ = hermitianQuasiLapSecond X`. -/
theorem incidenceT_mul_conjTranspose (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    incidenceT X * (incidenceT X)ᴴ = hermitianQuasiLapSecond X :=
  isIncidenceT_mul_conjTranspose X (isIncidenceT_incidenceT X)

/-- Positive semidefiniteness of `hermitianLapSecond X` (Section 2, line 206). -/
theorem posSemidef_hermitianLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (hermitianLapSecond X).PosSemidef := by
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  rw [← incidenceS_mul_conjTranspose X o]
  exact Matrix.posSemidef_self_mul_conjTranspose (incidenceS X o)

/-- Positive semidefiniteness of `hermitianQuasiLapSecond X` (Section 2, line 206). -/
theorem posSemidef_hermitianQuasiLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (hermitianQuasiLapSecond X).PosSemidef := by
  rw [← incidenceT_mul_conjTranspose X]
  exact Matrix.posSemidef_self_mul_conjTranspose (incidenceT X)

end

/-- Any two matrices satisfying `IsIncidenceS X` differ by right-multiplying each column by a
unimodular scalar. -/
theorem isIncidenceS_col_gauge [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S₁ S₂ : Matrix V X.underlyingGraph.edgeFinset ℂ}
    (h₁ : IsIncidenceS X S₁) (h₂ : IsIncidenceS X S₂) :
    ∃ d : X.underlyingGraph.edgeFinset → ℂ,
      (∀ e, ‖d e‖ = 1) ∧ ∀ v e, S₁ v e = S₂ v e * d e := by
  classical
  have hex : ∀ e : X.underlyingGraph.edgeFinset, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, S₁ v e = S₂ v e * c := by
    intro e
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      let e : X.underlyingGraph.edgeFinset := ⟨s(u, v), heMem⟩
      have hadj : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp heMem
      have hv : v ∈ e.1 := Sym2.mem_mk_right u v
      let c : ℂ := S₁ v e * star (S₂ v e)
      have hc_norm : ‖c‖ = 1 := by
        simp [c, (h₁.1 v e).1 hv, (h₂.1 v e).1 hv]
      refine ⟨c, hc_norm, fun w ↦ ?_⟩
      by_cases hwu : w = u
      · rcases hwu with rfl
        have hvv : S₂ v e * star (S₂ v e) = 1 := mul_star_self_eq_one ((h₂.1 v e).1 hv)
        rcases hadj with hdig | harc | harc'
        · rw [(h₁.2 w v e rfl).1 hdig, (h₂.2 w v e rfl).1 hdig]
          dsimp only [c]; linear_combination (-S₁ v e) * hvv.symm
        · rw [(h₁.2 w v e rfl).2 harc, (h₂.2 w v e rfl).2 harc]
          dsimp only [c]; linear_combination (-omega2 * S₁ v e) * hvv.symm
        · have h1vu := (h₁.2 v w e Sym2.eq_swap).2 harc'
          have h2vu := (h₂.2 v w e Sym2.eq_swap).2 harc'
          have h1u : S₁ w e = -star omega2 * S₁ v e := by
            rw [h1vu, ← mul_assoc, neg_mul_neg, star_mul_omega2, one_mul]
          have h2u : S₂ w e = -star omega2 * S₂ v e := by
            rw [h2vu, ← mul_assoc, neg_mul_neg, star_mul_omega2, one_mul]
          rw [h1u, h2u]
          dsimp only [c]; linear_combination (-star omega2 * S₁ v e) * hvv.symm
      · by_cases hwv : w = v
        · rcases hwv with rfl
          have hvv : S₂ w e * star (S₂ w e) = 1 := mul_star_self_eq_one ((h₂.1 w e).1 hv)
          dsimp only [c]; linear_combination S₁ w e * hvv.symm
        · have hnot : w ∉ e.1 := by
            simp only [e, Sym2.mem_iff]; push Not; exact ⟨hwu, hwv⟩
          rw [(h₁.1 w e).2 hnot, (h₂.1 w e).2 hnot, zero_mul]
  choose d hd_norm hd_eq using hex
  exact ⟨d, hd_norm, fun v e ↦ hd_eq e v⟩

/-- Any two matrices satisfying `IsIncidenceT X` differ by right-multiplying each column by a
unimodular scalar. -/
theorem isIncidenceT_col_gauge [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T₁ T₂ : Matrix V X.underlyingGraph.edgeFinset ℂ}
    (h₁ : IsIncidenceT X T₁) (h₂ : IsIncidenceT X T₂) :
    ∃ d : X.underlyingGraph.edgeFinset → ℂ,
      (∀ e, ‖d e‖ = 1) ∧ ∀ v e, T₁ v e = T₂ v e * d e := by
  classical
  have hex : ∀ e : X.underlyingGraph.edgeFinset, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, T₁ v e = T₂ v e * c := by
    intro e
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      let e : X.underlyingGraph.edgeFinset := ⟨s(u, v), heMem⟩
      have hadj : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp heMem
      have hv : v ∈ e.1 := Sym2.mem_mk_right u v
      let c : ℂ := T₁ v e * star (T₂ v e)
      have hc_norm : ‖c‖ = 1 := by
        simp [c, (h₁.1 v e).1 hv, (h₂.1 v e).1 hv]
      refine ⟨c, hc_norm, fun w ↦ ?_⟩
      by_cases hwu : w = u
      · rcases hwu with rfl
        have hvv : T₂ v e * star (T₂ v e) = 1 := mul_star_self_eq_one ((h₂.1 v e).1 hv)
        rcases hadj with hdig | harc | harc'
        · rw [(h₁.2 w v e rfl).1 hdig, (h₂.2 w v e rfl).1 hdig]
          dsimp only [c]; linear_combination T₁ v e * hvv.symm
        · rw [(h₁.2 w v e rfl).2 harc, (h₂.2 w v e rfl).2 harc]
          dsimp only [c]; linear_combination (omega2 * T₁ v e) * hvv.symm
        · have h1vu := (h₁.2 v w e Sym2.eq_swap).2 harc'
          have h2vu := (h₂.2 v w e Sym2.eq_swap).2 harc'
          have h1u : T₁ w e = star omega2 * T₁ v e := by
            rw [h1vu, ← mul_assoc, star_mul_omega2, one_mul]
          have h2u : T₂ w e = star omega2 * T₂ v e := by
            rw [h2vu, ← mul_assoc, star_mul_omega2, one_mul]
          rw [h1u, h2u]
          dsimp only [c]; linear_combination (star omega2 * T₁ v e) * hvv.symm
      · by_cases hwv : w = v
        · rcases hwv with rfl
          have hvv : T₂ w e * star (T₂ w e) = 1 := mul_star_self_eq_one ((h₂.1 w e).1 hv)
          dsimp only [c]; linear_combination T₁ w e * hvv.symm
        · have hnot : w ∉ e.1 := by
            simp only [e, Sym2.mem_iff]; push Not; exact ⟨hwu, hwv⟩
          rw [(h₁.1 w e).2 hnot, (h₂.1 w e).2 hnot, zero_mul]
  choose d hd_norm hd_eq using hex
  exact ⟨d, hd_norm, fun v e ↦ hd_eq e v⟩

end Papers.arxiv_2207_07214
