module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.FacetCharacterization

/-!
# Benchmark Networks, Corridor Examples, and Section 6 Counterexamples

Formalization of Example `ex_a_network` (`fig_first_example`), Example `ex_corridors`
(`fig_corridors`), and Remark `rem_one_network` of Jean-Paul Doignon and Kota Saito, *Adjacencies
on random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`), together with explicit
counterexamples for the un-repaired statements of `lem_degree_1`, `COR_number_facets`, and the
minimality claim of `EQ_minimum`.

## Main declarations

- `Papers.«arxiv-2207.06925».exampleDigraph`, `Papers.«arxiv-2207.06925».reducedExampleDigraph`:
  the `7`-node, `10`-arc network from `fig_first_example` and its `5`-node, `6`-arc reduction
  from `fig_corridors`.
- `Papers.«arxiv-2207.06925».ex_a_network`: verifies the `3` vertices, ambient dimension `10`,
  and affine dimension `2` of the flow polytope of `exampleDigraph`.
- `Papers.«arxiv-2207.06925».ex_corridors`: classifies all `5` corridors (`3` good and `2` bad)
  of `exampleDigraph` and `reducedExampleDigraph`.
- `Papers.«arxiv-2207.06925».rem_one_network`: proves that `exArc_su` and `exArc_wt` belong to
  distinct corridors yet define the same `0`-dimensional non-facet face `{charVec exPath₁}`.
- `Papers.«arxiv-2207.06925».eq_minimum_not_minimal_example`: shows that a `3`-arc good-corridor
  transversal already defines `flowPolytope exampleDigraph 1 6` while every full-corridor
  transversal has cardinality at least `5`.
- `Papers.«arxiv-2207.06925».unitPathDigraph`,
  `Papers.«arxiv-2207.06925».lem_degree_1_counterexample`,
  `Papers.«arxiv-2207.06925».cor_number_facets_counterexample`: unique-path counterexamples to
  the un-repaired statements of `lem_degree_1` and `COR_number_facets`.

## Source correspondence

- `ex_a_network` (`fig_first_example`): `exampleDigraph`, `ex_a_network`.
- `ex_corridors` (`fig_corridors`): `reducedExampleDigraph`, `ex_corridors`.
- `rem_one_network`: `rem_one_network`.
- `lem_degree_1` erratum: `unitPathDigraph`, `lem_degree_1_counterexample`.
- `COR_number_facets` counterexample: `cor_number_facets_counterexample`.
- `EQ_minimum` counterexample: `eq_minimum_not_minimal_example`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

section Examples

/-- Any `Fin n` digraph whose arcs strictly increase the index is acyclic. -/
private lemma isAcyclic_of_lt {n : ℕ} (D : Digraph (Fin n))
    (h : ∀ u v : Fin n, D.Adj u v → u < v) : D.IsAcyclic := by
  have htrans : ∀ {u v : Fin n}, Relation.TransGen D.Adj u v → u < v := fun huv ↦ by
    induction huv with
    | single hadj => exact h _ _ hadj
    | tail _ hadj ih => exact ih.trans (h _ _ hadj)
  exact fun v hv ↦ lt_irrefl v (htrans hv)

/-- Helper: in any walk ending at `v`, either `u = v` (length `0`) or the walk factors through
an incoming arc `(w, v)`. -/
private lemma walk_eq_nil_or_cons {N : Type*} {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) :
    (∃ h : u = v, p = h ▸ ArrowWalk.nil u) ∨
      ∃ (w : N) (e : D.AdjHom w v) (q : ArrowWalk D.AdjHom u w), p = q.cons e := by
  cases p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons w _ q e => exact Or.inr ⟨w, e, q, rfl⟩

/-! ### The 7-node, 10-arc network (`fig_first_example` and `fig_corridors`) -/

/-- Boolean adjacency predicate for the `7`-node benchmark network (`0=v₁, 1=s, 2=u, 3=v, 4=w,
5=v₂, 6=t`). -/
def exampleAdj (i j : Fin 7) : Bool :=
  (i == 1 && j == 6) || (i == 1 && j == 2) ||
  (i == 2 && j == 3) || (i == 2 && j == 4) ||
  (i == 3 && j == 4) || (i == 0 && j == 2) ||
  (i == 0 && j == 3) || (i == 4 && j == 5) ||
  (i == 3 && j == 5) || (i == 4 && j == 6)

/-- The `7`-node, `10`-arc network from the running example (`s = 1`, `t = 6`). -/
def exampleDigraph : Digraph (Fin 7) where
  Adj i j := exampleAdj i j = true

instance : DecidableRel exampleDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (exampleAdj i j = true))

instance : Fintype (Arc exampleDigraph) :=
  Subtype.fintype (fun p : Fin 7 × Fin 7 ↦ exampleDigraph.Adj p.1 p.2)

theorem exampleDigraph_isAcyclic : exampleDigraph.IsAcyclic := by
  refine isAcyclic_of_lt exampleDigraph fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v <;> simp_all [exampleDigraph, exampleAdj]

theorem card_arc_exampleDigraph : Fintype.card (Arc exampleDigraph) = 10 := by
  decide

private lemma eq_1_of_walk_to_1 {u : Fin 7} (p : ArrowWalk exampleDigraph.AdjHom 1 u)
    (hu : u = 0 ∨ u = 1) : u = 1 ∧ ∃ h : (1 : Fin 7) = u, p = h ▸ ArrowWalk.nil 1 := by
  rcases walk_eq_nil_or_cons p with ⟨rfl, rfl⟩ | ⟨w, e, _, _⟩
  · exact ⟨rfl, rfl, rfl⟩
  · have hadj : exampleAdj w u = true := e.down
    exfalso; rcases hu with rfl | rfl <;> fin_cases w <;> simp_all [exampleAdj]

private lemma false_of_walk_to_0 (p : ArrowWalk exampleDigraph.AdjHom 1 0) : False := by
  have := (eq_1_of_walk_to_1 p (Or.inl rfl)).1
  omega

/-- The arc `(s, t)` (`(1, 6)`) of `exampleDigraph`. -/
def exArc_st : Arc exampleDigraph := ⟨(1, 6), by decide⟩
/-- The arc `(s, u)` (`(1, 2)`) of `exampleDigraph`. -/
def exArc_su : Arc exampleDigraph := ⟨(1, 2), by decide⟩
/-- The arc `(u, v)` (`(2, 3)`) of `exampleDigraph`. -/
def exArc_uv : Arc exampleDigraph := ⟨(2, 3), by decide⟩
/-- The arc `(u, w)` (`(2, 4)`) of `exampleDigraph`. -/
def exArc_uw : Arc exampleDigraph := ⟨(2, 4), by decide⟩
/-- The arc `(v, w)` (`(3, 4)`) of `exampleDigraph`. -/
def exArc_vw : Arc exampleDigraph := ⟨(3, 4), by decide⟩
/-- The non-reduced arc `(v₁, u)` (`(0, 2)`) of `exampleDigraph`. -/
def exArc_v1u : Arc exampleDigraph := ⟨(0, 2), by decide⟩
/-- The non-reduced arc `(v₁, v)` (`(0, 3)`) of `exampleDigraph`. -/
def exArc_v1v : Arc exampleDigraph := ⟨(0, 3), by decide⟩
/-- The non-reduced arc `(w, v₂)` (`(4, 5)`) of `exampleDigraph`. -/
def exArc_wv2 : Arc exampleDigraph := ⟨(4, 5), by decide⟩
/-- The non-reduced arc `(v, v₂)` (`(3, 5)`) of `exampleDigraph`. -/
def exArc_vv2 : Arc exampleDigraph := ⟨(3, 5), by decide⟩
/-- The arc `(w, t)` (`(4, 6)`) of `exampleDigraph`. -/
def exArc_wt : Arc exampleDigraph := ⟨(4, 6), by decide⟩

/-- The direct `s`–`t` path `{(s, t)}` of `exampleDigraph`. -/
def exPath₁ : Set (Arc exampleDigraph) := {exArc_st}
/-- The upper `s`–`t` path `{(s, u), (u, w), (w, t)}` of `exampleDigraph`. -/
def exPath₂ : Set (Arc exampleDigraph) := {exArc_su, exArc_uw, exArc_wt}
/-- The four-arc `s`–`t` path `{(s, u), (u, v), (v, w), (w, t)}` of `exampleDigraph`. -/
def exPath₃ : Set (Arc exampleDigraph) := {exArc_su, exArc_uv, exArc_vw, exArc_wt}

private def exWalk₁ : ArrowWalk exampleDigraph.AdjHom 1 6 :=
  (ArrowWalk.nil 1).cons ⟨exArc_st.2⟩

private def exWalk₂ : ArrowWalk exampleDigraph.AdjHom 1 6 :=
  (((ArrowWalk.nil 1).cons ⟨exArc_su.2⟩).cons ⟨exArc_uw.2⟩).cons ⟨exArc_wt.2⟩

private def exWalk₃ : ArrowWalk exampleDigraph.AdjHom 1 6 :=
  ((((ArrowWalk.nil 1).cons ⟨exArc_su.2⟩).cons ⟨exArc_uv.2⟩).cons ⟨exArc_vw.2⟩).cons ⟨exArc_wt.2⟩

private lemma exWalk₁_isSTPath : IsSTPath exampleDigraph 1 6 exPath₁ := by
  refine ⟨exWalk₁, by simp [exWalk₁], exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_⟩
  ext a; simp [exWalk₁, exPath₁, exArc_st, arcSetOfWalk_cons, arcSetOfWalk_nil]

private lemma exWalk₂_isSTPath : IsSTPath exampleDigraph 1 6 exPath₂ := by
  refine ⟨exWalk₂, by simp [exWalk₂], exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_⟩
  ext a
  simp only [exWalk₂, exPath₂, exArc_su, exArc_uw, exArc_wt, arcSetOfWalk_cons,
    arcSetOfWalk_nil, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    or_false]
  tauto

private lemma exWalk₃_isSTPath : IsSTPath exampleDigraph 1 6 exPath₃ := by
  refine ⟨exWalk₃, by simp [exWalk₃], exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_⟩
  ext a
  simp only [exWalk₃, exPath₃, exArc_su, exArc_uv, exArc_vw, exArc_wt, arcSetOfWalk_cons,
    arcSetOfWalk_nil, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    or_false]
  tauto

private lemma walk_1_2_unique (p : ArrowWalk exampleDigraph.AdjHom 1 2) :
    p = (ArrowWalk.nil 1).cons ⟨exArc_su.2⟩ := by
  rcases walk_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, e, q, rfl⟩
  · cases h
  · have hw : w = 0 ∨ w = 1 := by
      have hadj : exampleAdj w 2 = true := e.down
      fin_cases w <;> simp_all [exampleAdj]
    rcases hw with rfl | rfl
    · exact (false_of_walk_to_0 q).elim
    · obtain ⟨_, _, rfl⟩ := eq_1_of_walk_to_1 q (Or.inr rfl)
      rfl

private lemma walk_1_3_unique (p : ArrowWalk exampleDigraph.AdjHom 1 3) :
    p = ((ArrowWalk.nil 1).cons ⟨exArc_su.2⟩).cons ⟨exArc_uv.2⟩ := by
  rcases walk_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, e, q, rfl⟩
  · cases h
  · have hw : w = 0 ∨ w = 2 := by
      have hadj : exampleAdj w 3 = true := e.down
      fin_cases w <;> simp_all [exampleAdj]
    rcases hw with rfl | rfl
    · exact (false_of_walk_to_0 q).elim
    · rw [walk_1_2_unique q]
      rfl

private lemma walk_1_4_cases (p : ArrowWalk exampleDigraph.AdjHom 1 4) :
    p = ((ArrowWalk.nil 1).cons ⟨exArc_su.2⟩).cons ⟨exArc_uw.2⟩ ∨
      p = (((ArrowWalk.nil 1).cons ⟨exArc_su.2⟩).cons ⟨exArc_uv.2⟩).cons ⟨exArc_vw.2⟩ := by
  rcases walk_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, e, q, rfl⟩
  · cases h
  · have hw : w = 2 ∨ w = 3 := by
      have hadj : exampleAdj w 4 = true := e.down
      fin_cases w <;> simp_all [exampleAdj]
    rcases hw with rfl | rfl
    · left; rw [walk_1_2_unique q]; rfl
    · right; rw [walk_1_3_unique q]; rfl

/-- Exact classification of the `s`–`t` paths of `exampleDigraph`. -/
theorem isSTPath_exampleDigraph_iff (P : Set (Arc exampleDigraph)) :
    IsSTPath exampleDigraph 1 6 P ↔ P = exPath₁ ∨ P = exPath₂ ∨ P = exPath₃ := by
  constructor
  · rintro ⟨p, _, _, rfl⟩
    rcases walk_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, e, q, rfl⟩
    · cases h
    · have hw : w = 1 ∨ w = 4 := by
        have hadj : exampleAdj w 6 = true := e.down
        fin_cases w <;> simp_all [exampleAdj]
      rcases hw with rfl | rfl
      · obtain ⟨_, _, rfl⟩ := eq_1_of_walk_to_1 q (Or.inr rfl)
        left; ext a; simp [exPath₁, exArc_st, arcSetOfWalk_cons, arcSetOfWalk_nil]
      · rcases walk_1_4_cases q with rfl | rfl
        · right; left; ext a
          simp only [exPath₂, exArc_su, exArc_uw, exArc_wt, arcSetOfWalk_cons, arcSetOfWalk_nil,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
          tauto
        · right; right; ext a
          simp only [exPath₃, exArc_su, exArc_uv, exArc_vw, exArc_wt, arcSetOfWalk_cons,
            arcSetOfWalk_nil, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            or_false]
          tauto
  · rintro (rfl | rfl | rfl)
    · exact exWalk₁_isSTPath
    · exact exWalk₂_isSTPath
    · exact exWalk₃_isSTPath

theorem exPath_ne_12 : exPath₁ ≠ exPath₂ := by
  intro h; have : exArc_st ∈ exPath₂ := h ▸ by simp [exPath₁]
  simp [exPath₂, exArc_st, exArc_su, exArc_uw, exArc_wt] at this

theorem exPath_ne_13 : exPath₁ ≠ exPath₃ := by
  intro h; have : exArc_st ∈ exPath₃ := h ▸ by simp [exPath₁]
  simp [exPath₃, exArc_st, exArc_su, exArc_uv, exArc_vw, exArc_wt] at this

theorem exPath_ne_23 : exPath₂ ≠ exPath₃ := by
  intro h; have : exArc_uw ∈ exPath₃ := h ▸ by simp [exPath₂]
  simp [exPath₃, exArc_uw, exArc_su, exArc_uv, exArc_vw, exArc_wt] at this

/-- Exact characterization of `redArcs exampleDigraph 1 6`. -/
theorem mem_redArcs_exampleDigraph_iff (a : Arc exampleDigraph) :
    a ∈ redArcs exampleDigraph 1 6 ↔
      a = exArc_st ∨ a = exArc_su ∨ a = exArc_uw ∨ a = exArc_uv ∨ a = exArc_vw ∨ a = exArc_wt := by
  rw [mem_redArcs_iff]
  simp_rw [isSTPath_exampleDigraph_iff]
  constructor
  · rintro ⟨P, rfl | rfl | rfl, haP⟩
    · simp only [exPath₁, Set.mem_singleton_iff] at haP; exact Or.inl haP
    · simp only [exPath₂, Set.mem_insert_iff, Set.mem_singleton_iff] at haP; tauto
    · simp only [exPath₃, Set.mem_insert_iff, Set.mem_singleton_iff] at haP; tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨exPath₁, Or.inl rfl, by simp [exPath₁]⟩
    · exact ⟨exPath₂, Or.inr (Or.inl rfl), by simp [exPath₂]⟩
    · exact ⟨exPath₂, Or.inr (Or.inl rfl), by simp [exPath₂]⟩
    · exact ⟨exPath₃, Or.inr (Or.inr rfl), by simp [exPath₃]⟩
    · exact ⟨exPath₃, Or.inr (Or.inr rfl), by simp [exPath₃]⟩
    · exact ⟨exPath₂, Or.inr (Or.inl rfl), by simp [exPath₂]⟩

/-- Exact characterization of `redNodes exampleDigraph 1 6`. -/
theorem mem_redNodes_exampleDigraph_iff (v : Fin 7) :
    v ∈ redNodes exampleDigraph 1 6 ↔ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6 := by
  rw [mem_redNodes_iff]
  constructor
  · rintro ⟨a, ha, hor⟩
    rw [mem_redArcs_exampleDigraph_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hor with h | h <;>
      simp [exArc_st, exArc_su, exArc_uw, exArc_uv, exArc_vw, exArc_wt] at h <;>
      simp [h]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨exArc_st, (mem_redArcs_exampleDigraph_iff _).mpr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨exArc_su, (mem_redArcs_exampleDigraph_iff _).mpr (Or.inr (Or.inl rfl)), Or.inr rfl⟩
    · exact ⟨exArc_uv,
        (mem_redArcs_exampleDigraph_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr rfl⟩
    · exact ⟨exArc_wt,
        (mem_redArcs_exampleDigraph_iff _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), Or.inl rfl⟩
    · exact ⟨exArc_st, (mem_redArcs_exampleDigraph_iff _).mpr (Or.inl rfl), Or.inr rfl⟩

/-- Exact cardinality of `redArcs exampleDigraph 1 6` and `redNodes exampleDigraph 1 6`. -/
theorem ncard_red_exampleDigraph :
    (redArcs exampleDigraph 1 6).ncard = 6 ∧ (redNodes exampleDigraph 1 6).ncard = 5 := by
  have hA : redArcs exampleDigraph 1 6 =
      ({exArc_st, exArc_su, exArc_uw, exArc_uv, exArc_vw, exArc_wt} :
        Set (Arc exampleDigraph)) := by
    ext a
    simp only [mem_redArcs_exampleDigraph_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hN : redNodes exampleDigraph 1 6 = ({1, 2, 3, 4, 6} : Set (Fin 7)) := by
    ext v
    simp only [mem_redNodes_exampleDigraph_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hA, hN]
  constructor
  · rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  · rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- The flow polytope of the `7`-node, `10`-arc network `exampleDigraph` has `3` extreme points
(characteristic vectors of its `3` `s`–`t` paths) and affine dimension `2` in `ℝ^10`. -/
theorem ex_a_network :
    Fintype.card (Arc exampleDigraph) = 10 ∧
      (flowPolytope exampleDigraph 1 6).extremePoints ℝ =
        {charVec exPath₁, charVec exPath₂, charVec exPath₃} ∧
      ((flowPolytope exampleDigraph 1 6).extremePoints ℝ).ncard = 3 ∧
      Convex.affineDim (flowPolytope exampleDigraph 1 6) = 2 := by
  refine ⟨card_arc_exampleDigraph, ?_, ?_, ?_⟩
  · rw [thm_geometric_reformulation exampleDigraph_isAcyclic]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      isSTPath_exampleDigraph_iff]
    constructor
    · rintro ⟨P, rfl | rfl | rfl, rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨exPath₁, Or.inl rfl, rfl⟩
      · exact ⟨exPath₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨exPath₃, Or.inr (Or.inr rfl), rfl⟩
  · rw [thm_geometric_reformulation exampleDigraph_isAcyclic]
    have hset : {charVec P | (P : Set (Arc exampleDigraph)) (_ : IsSTPath exampleDigraph 1 6 P)} =
        {charVec exPath₁, charVec exPath₂, charVec exPath₃} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        isSTPath_exampleDigraph_iff]
      exact ⟨fun ⟨P, hP, hx⟩ ↦ by rcases hP with rfl | rfl | rfl <;> simp [hx],
        by rintro (rfl | rfl | rfl) <;> [exact ⟨exPath₁, Or.inl rfl, rfl⟩;
          exact ⟨exPath₂, Or.inr (Or.inl rfl), rfl⟩;
          exact ⟨exPath₃, Or.inr (Or.inr rfl), rfl⟩]⟩
    rw [hset, Set.ncard_insert_of_notMem (by
      rintro (h | h) <;> [exact exPath_ne_12 (charVec_injective h);
        exact exPath_ne_13 (charVec_injective h)]),
      Set.ncard_pair (fun h ↦ exPath_ne_23 (charVec_injective h))]
  · have hdim := affineDim_flowPolytope_eq exampleDigraph_isAcyclic ⟨exPath₁, exWalk₁_isSTPath⟩
    have hnc := ncard_red_exampleDigraph
    change (redArcs exampleDigraph 1 6).ncard = 6 ∧ (redNodes exampleDigraph 1 6).ncard = 5 at hnc
    change Convex.affineDim (flowPolytope exampleDigraph 1 6) =
      (redArcs exampleDigraph 1 6).ncard + 1 - (redNodes exampleDigraph 1 6).ncard at hdim
    omega

private lemma redInDeg_exampleDigraph (v : Fin 7) :
    redInDeg exampleDigraph 1 6 v =
      if v = 2 then 1 else if v = 3 then 1 else if v = 4 then 2 else if v = 6 then 2 else 0 := by
  have hsub : {a : Arc exampleDigraph | a ∈ redArcs exampleDigraph 1 6 ∧ a.1.2 = v} =
      (({exArc_st, exArc_su, exArc_uw, exArc_uv, exArc_vw, exArc_wt} :
          Finset (Arc exampleDigraph)).filter fun a ↦ a.1.2 = v : Set (Arc exampleDigraph)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, mem_redArcs_exampleDigraph_iff]
  rw [redInDeg_def, hsub, Set.ncard_coe_finset]
  clear hsub; revert v; decide

private lemma redOutDeg_exampleDigraph (v : Fin 7) :
    redOutDeg exampleDigraph 1 6 v =
      if v = 1 then 2 else if v = 2 then 2 else if v = 3 then 1 else if v = 4 then 1 else 0 := by
  have hsub : {a : Arc exampleDigraph | a ∈ redArcs exampleDigraph 1 6 ∧ a.1.1 = v} =
      (({exArc_st, exArc_su, exArc_uw, exArc_uv, exArc_vw, exArc_wt} :
          Finset (Arc exampleDigraph)).filter fun a ↦ a.1.1 = v : Set (Arc exampleDigraph)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, mem_redArcs_exampleDigraph_iff]
  rw [redOutDeg_def, hsub, Set.ncard_coe_finset]
  clear hsub; revert v; decide

/-- Helper: computes the five corridors of `exampleDigraph` and identifies which are good. -/
private lemma corridor_exampleDigraph_helper :
    IsGoodCorridor exampleDigraph 1 6 {exArc_st} ∧
    IsGoodCorridor exampleDigraph 1 6 {exArc_uw} ∧
    IsGoodCorridor exampleDigraph 1 6 {exArc_uv, exArc_vw} ∧
    IsCorridor exampleDigraph 1 6 {exArc_su} ∧
    ¬ IsGoodCorridor exampleDigraph 1 6 {exArc_su} ∧
    IsCorridor exampleDigraph 1 6 {exArc_wt} ∧
    ¬ IsGoodCorridor exampleDigraph 1 6 {exArc_wt} := by
  have h_st : IsCorridorBetween exampleDigraph 1 6 1 6 {exArc_st} := by
    refine ⟨(ArrowWalk.nil 1).cons ⟨exArc_st.2⟩, by simp,
      exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_,
      fun a ha ↦ (mem_redArcs_exampleDigraph_iff a).mpr (Or.inl (by simpa using ha)), ?_, ?_, ?_⟩
    · ext a; simp [exArc_st, arcSetOfWalk_cons, arcSetOfWalk_nil]
    · intro v hv h1 h6; simp [ArrowWalk.vertices] at hv; tauto
    · left; rw [redInDeg_exampleDigraph]; decide
    · right; rw [redOutDeg_exampleDigraph]; decide
  have h_uw : IsCorridorBetween exampleDigraph 1 6 2 4 {exArc_uw} := by
    refine ⟨(ArrowWalk.nil 2).cons ⟨exArc_uw.2⟩, by simp,
      exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_,
      fun a ha ↦ (mem_redArcs_exampleDigraph_iff a).mpr
        (Or.inr (Or.inr (Or.inl (by simpa using ha)))),
      ?_, ?_, ?_⟩
    · ext a; simp [exArc_uw, arcSetOfWalk_cons, arcSetOfWalk_nil]
    · intro v hv h2 h4; simp [ArrowWalk.vertices] at hv; tauto
    · right; rw [redOutDeg_exampleDigraph]; decide
    · left; rw [redInDeg_exampleDigraph]; decide
  have h_uv_vw : IsCorridorBetween exampleDigraph 1 6 2 4 {exArc_uv, exArc_vw} := by
    refine ⟨((ArrowWalk.nil 2).cons ⟨exArc_uv.2⟩).cons ⟨exArc_vw.2⟩, by simp,
      exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_, fun a ha ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        exact (mem_redArcs_exampleDigraph_iff a).mpr (by tauto), ?_, ?_, ?_⟩
    · ext a
      simp only [exArc_uv, exArc_vw, arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]
      tauto
    · intro v hv h2 h4
      have hv' : v = 2 ∨ v = 3 ∨ v = 4 := by
        simpa [ArrowWalk.vertices, exArc_uv, exArc_vw] using hv
      rcases hv' with rfl | rfl | rfl
      · exact absurd rfl h2
      · exact ⟨by rw [redInDeg_exampleDigraph]; decide, by rw [redOutDeg_exampleDigraph]; decide⟩
      · exact absurd rfl h4
    · right; rw [redOutDeg_exampleDigraph]; decide
    · left; rw [redInDeg_exampleDigraph]; decide
  have h_su : IsCorridorBetween exampleDigraph 1 6 1 2 {exArc_su} := by
    refine ⟨(ArrowWalk.nil 1).cons ⟨exArc_su.2⟩, by simp,
      exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_,
      fun a ha ↦ (mem_redArcs_exampleDigraph_iff a).mpr (Or.inr (Or.inl (by simpa using ha))),
      ?_, ?_, ?_⟩
    · ext a; simp [exArc_su, arcSetOfWalk_cons, arcSetOfWalk_nil]
    · intro v hv h1 h2; simp [ArrowWalk.vertices] at hv; tauto
    · left; rw [redInDeg_exampleDigraph]; decide
    · right; rw [redOutDeg_exampleDigraph]; decide
  have h_wt : IsCorridorBetween exampleDigraph 1 6 4 6 {exArc_wt} := by
    refine ⟨(ArrowWalk.nil 4).cons ⟨exArc_wt.2⟩, by simp,
      exampleDigraph_isAcyclic.isPath_arrowWalk _, ?_,
      fun a ha ↦ (mem_redArcs_exampleDigraph_iff a).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using ha)))))),
      ?_, ?_, ?_⟩
    · ext a; simp [exArc_wt, arcSetOfWalk_cons, arcSetOfWalk_nil]
    · intro v hv h4 h6; simp [ArrowWalk.vertices] at hv; tauto
    · left; rw [redInDeg_exampleDigraph]; decide
    · right; rw [redOutDeg_exampleDigraph]; decide
  refine ⟨⟨1, 6, h_st, by rw [redOutDeg_exampleDigraph]; decide,
      by rw [redInDeg_exampleDigraph]; decide⟩,
    ⟨2, 4, h_uw, by rw [redOutDeg_exampleDigraph]; decide,
      by rw [redInDeg_exampleDigraph]; decide⟩,
    ⟨2, 4, h_uv_vw, by rw [redOutDeg_exampleDigraph]; decide,
      by rw [redInDeg_exampleDigraph]; decide⟩,
    ⟨1, 2, h_su⟩, ?_, ⟨4, 6, h_wt⟩, ?_⟩
  · rintro ⟨u₁, uₘ, hb, hu1, hum⟩
    have heq := IsCorridorBetween.endpoints_unique exampleDigraph_isAcyclic h_su hb
    rw [← heq.2] at hum; rw [redInDeg_exampleDigraph] at hum; contradiction
  · rintro ⟨u₁, uₘ, hb, hu1, hum⟩
    have heq := IsCorridorBetween.endpoints_unique exampleDigraph_isAcyclic h_wt hb
    rw [← heq.1] at hu1; rw [redOutDeg_exampleDigraph] at hu1; contradiction

/-- Classification of the three good corridors (`{(s,t)}`, `{(u,w)}`, `{(u,v), (v,w)}`) and two
bad corridors (`{(s,u)}`, `{(w,t)}`) of `exampleDigraph`. -/
theorem ex_corridors :
    {C : Set (Arc exampleDigraph) | IsGoodCorridor exampleDigraph 1 6 C} =
      {{exArc_st}, {exArc_uw}, {exArc_uv, exArc_vw}} ∧
    {C : Set (Arc exampleDigraph) | IsCorridor exampleDigraph 1 6 C} =
      {{exArc_st}, {exArc_uw}, {exArc_uv, exArc_vw}, {exArc_su}, {exArc_wt}} := by
  obtain ⟨hg1, hg2, hg3, hb1, hnb1, hb2, hnb2⟩ := corridor_exampleDigraph_helper
  constructor
  · ext C; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hC
      obtain ⟨a, haC⟩ := (let ⟨_, _, hCb⟩ := hC.isCorridor; hCb.nonempty)
      have ha := hC.isCorridor.subset_redArcs haC
      rw [mem_redArcs_exampleDigraph_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor
          hg1.isCorridor haC (by simp)
      · exfalso
        have : C = {exArc_su} := corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor hb1 haC
          (by simp)
        exact hnb1 (this ▸ hC)
      · right; left; exact corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor
          hg2.isCorridor haC (by simp)
      · right; right; exact corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor
          hg3.isCorridor haC (by simp)
      · right; right; exact corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor
          hg3.isCorridor haC (by simp)
      · exfalso
        have : C = {exArc_wt} := corridor_eq_of_mem exampleDigraph_isAcyclic hC.isCorridor hb2 haC
          (by simp)
        exact hnb2 (this ▸ hC)
    · rintro (rfl | rfl | rfl) <;> assumption
  · ext C; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hC
      obtain ⟨a, haC⟩ := (let ⟨_, _, hCb⟩ := hC; hCb.nonempty)
      have ha := hC.subset_redArcs haC
      rw [mem_redArcs_exampleDigraph_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hg1.isCorridor haC (by simp)
      · right; right; right; left
        exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hb1 haC (by simp)
      · right; left
        exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hg2.isCorridor haC (by simp)
      · right; right; left
        exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hg3.isCorridor haC (by simp)
      · right; right; left
        exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hg3.isCorridor haC (by simp)
      · right; right; right; right
        exact corridor_eq_of_mem exampleDigraph_isAcyclic hC hb2 haC (by simp)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact hg1.isCorridor
      · exact hg2.isCorridor
      · exact hg3.isCorridor
      · exact hb1
      · exact hb2

/-- Helper: any flow in `flowPolytope exampleDigraph 1 6` vanishing on `exArc_su` or `exArc_wt`
equals `charVec exPath₁`. -/
private lemma eq_charVec_exPath₁_of_arc_zero {x : Arc exampleDigraph → ℝ}
    (hx : x ∈ flowPolytope exampleDigraph 1 6)
    (hz : x exArc_su = 0 ∨ x exArc_wt = 0) : x = charVec exPath₁ := by
  have hx0 : ∀ a, a ∉ redArcs exampleDigraph 1 6 → x a = 0 :=
    fun _ ha ↦ flowPolytope_eq_zero_of_notMem_redArcs exampleDigraph_isAcyclic hx ha
  have hv1u : x exArc_v1u = 0 := hx0 _ (by rw [mem_redArcs_exampleDigraph_iff]; decide)
  have hv1v : x exArc_v1v = 0 := hx0 _ (by rw [mem_redArcs_exampleDigraph_iff]; decide)
  have hwv2 : x exArc_wv2 = 0 := hx0 _ (by rw [mem_redArcs_exampleDigraph_iff]; decide)
  have hvv2 : x exArc_vv2 = 0 := hx0 _ (by rw [mem_redArcs_exampleDigraph_iff]; decide)
  have hnet_at : ∀ v : Fin 7, netOutflow x v =
      (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = v), x a) -
      (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = v), x a) := fun v ↦ by
    rw [netOutflow_eq_redSum hx0 v, Finset.sum_filter, Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun a _ ↦ ?_
      by_cases h1 : a ∈ redArcs exampleDigraph 1 6 <;> by_cases h2 : a.1.1 = v <;>
        simp [h1, h2, hx0]
    · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun a _ ↦ ?_
      by_cases h1 : a ∈ redArcs exampleDigraph 1 6 <;> by_cases h2 : a.1.2 = v <;>
        simp [h1, h2, hx0]
  have hc1 : x exArc_st + x exArc_su = 1 := by
    have h := hx.2.2; rw [hnet_at 1] at h
    have hout : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 1), x a) =
        x exArc_st + x exArc_su := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 1) =
          {exArc_st, exArc_su} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    have hin : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 1), x a) = 0 := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 1) = ∅ := by decide
      rw [hs, Finset.sum_empty]
    linarith
  have hc2 : x exArc_uv + x exArc_uw - x exArc_su = 0 := by
    have h := hx.2.1 2 (by decide) (by decide); rw [hnet_at 2] at h
    have hout : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 2), x a) =
        x exArc_uv + x exArc_uw := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 2) =
          {exArc_uv, exArc_uw} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    have hin : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 2), x a) =
        x exArc_su + x exArc_v1u := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 2) =
          {exArc_su, exArc_v1u} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    linarith
  have hc3 : x exArc_vw - x exArc_uv = 0 := by
    have h := hx.2.1 3 (by decide) (by decide); rw [hnet_at 3] at h
    have hout : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 3), x a) =
        x exArc_vw + x exArc_vv2 := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 3) =
          {exArc_vw, exArc_vv2} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    have hin : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 3), x a) =
        x exArc_uv + x exArc_v1v := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 3) =
          {exArc_uv, exArc_v1v} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    linarith
  have hc4 : x exArc_wt - (x exArc_uw + x exArc_vw) = 0 := by
    have h := hx.2.1 4 (by decide) (by decide); rw [hnet_at 4] at h
    have hout : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 4), x a) =
        x exArc_wt + x exArc_wv2 := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.1 = 4) =
          {exArc_wt, exArc_wv2} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    have hin : (∑ a ∈ Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 4), x a) =
        x exArc_uw + x exArc_vw := by
      have hs : Finset.univ.filter (fun a : Arc exampleDigraph ↦ a.1.2 = 4) =
          {exArc_uw, exArc_vw} := by decide
      rw [hs, Finset.sum_pair (by decide)]
    linarith
  have huv_nn := hx.1 exArc_uv; have huw_nn := hx.1 exArc_uw; have hvw_nn := hx.1 exArc_vw
  have hzero : x exArc_su = 0 ∧ x exArc_uv = 0 ∧ x exArc_uw = 0 ∧
      x exArc_vw = 0 ∧ x exArc_wt = 0 ∧ x exArc_st = 1 := by
    rcases hz with hsu | hwt
    · have huv0 : x exArc_uv = 0 := by linarith
      have huw0 : x exArc_uw = 0 := by linarith
      have hvw0 : x exArc_vw = 0 := by linarith
      have hwt0 : x exArc_wt = 0 := by linarith
      exact ⟨hsu, huv0, huw0, hvw0, hwt0, by linarith⟩
    · have huw0 : x exArc_uw = 0 := by linarith
      have hvw0 : x exArc_vw = 0 := by linarith
      have huv0 : x exArc_uv = 0 := by linarith
      have hsu0 : x exArc_su = 0 := by linarith
      exact ⟨hsu0, huv0, huw0, hvw0, hwt, by linarith⟩
  ext a
  have hcases : a ∈ ({exArc_st, exArc_su, exArc_uv, exArc_uw, exArc_vw,
      exArc_v1u, exArc_v1v, exArc_wv2, exArc_vv2, exArc_wt} : Finset (Arc exampleDigraph)) := by
    revert a; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [charVec_apply]; simp only [exPath₁, Set.mem_singleton_iff]
     split_ifs with h <;> first | exact absurd h (by decide) |
       simp [hzero, hv1u, hv1v, hwv2, hvv2])

/-- On `exampleDigraph`, `flowPolytope exampleDigraph 1 6` has `3` facets, while the bad arcs
`exArc_su` and `exArc_wt` lie in distinct corridors yet define the same `0`-dimensional non-facet
face `{charVec exPath₁}`. -/
theorem rem_one_network :
    {F : Set (Arc exampleDigraph → ℝ) |
        IsPaperFacet (flowPolytope exampleDigraph 1 6) F}.ncard = 3 ∧
    corridorOf exampleDigraph 1 6 exArc_su ≠ corridorOf exampleDigraph 1 6 exArc_wt ∧
    arcZeroFace exampleDigraph 1 6 exArc_su = {charVec exPath₁} ∧
    arcZeroFace exampleDigraph 1 6 exArc_wt = {charVec exPath₁} ∧
    Convex.affineDim (arcZeroFace exampleDigraph 1 6 exArc_su) = 0 ∧
    ¬ IsPaperFacet (flowPolytope exampleDigraph 1 6) (arcZeroFace exampleDigraph 1 6 exArc_su) := by
  obtain ⟨_, _, _, hb1, hnb1, hb2, _⟩ := corridor_exampleDigraph_helper
  have h2 : ∃ P Q : Set (Arc exampleDigraph), IsSTPath exampleDigraph 1 6 P ∧
      IsSTPath exampleDigraph 1 6 Q ∧ P ≠ Q :=
    ⟨exPath₁, exPath₂, exWalk₁_isSTPath, exWalk₂_isSTPath, exPath_ne_12⟩
  have hnc_facets : {F : Set (Arc exampleDigraph → ℝ) |
      IsPaperFacet (flowPolytope exampleDigraph 1 6) F}.ncard = 3 := by
    rw [cor_number_facets_of_two_paths exampleDigraph_isAcyclic h2, ex_corridors.1]
    have h12 : ({exArc_st} : Set (Arc exampleDigraph)) ≠ {exArc_uw} := by
      intro h; have : exArc_st ∈ ({exArc_uw} : Set (Arc exampleDigraph)) := h ▸ by simp
      simp [exArc_st, exArc_uw] at this
    have h13 : ({exArc_st} : Set (Arc exampleDigraph)) ≠ {exArc_uv, exArc_vw} := by
      intro h; have : exArc_st ∈ ({exArc_uv, exArc_vw} : Set (Arc exampleDigraph)) := h ▸ by simp
      simp [exArc_st, exArc_uv, exArc_vw] at this
    have h23 : ({exArc_uw} : Set (Arc exampleDigraph)) ≠ {exArc_uv, exArc_vw} := by
      intro h; have : exArc_uw ∈ ({exArc_uv, exArc_vw} : Set (Arc exampleDigraph)) := h ▸ by simp
      simp [exArc_uw, exArc_uv, exArc_vw] at this
    rw [Set.ncard_insert_of_notMem (by rintro (h | h) <;> contradiction), Set.ncard_pair h23]
  have hcorr_ne :
      corridorOf exampleDigraph 1 6 exArc_su ≠ corridorOf exampleDigraph 1 6 exArc_wt := by
    rw [corridorOf_eq_of_mem exampleDigraph_isAcyclic hb1 (by simp),
      corridorOf_eq_of_mem exampleDigraph_isAcyclic hb2 (by simp)]
    intro h; have : exArc_su ∈ ({exArc_wt} : Set (Arc exampleDigraph)) := h ▸ by simp
    simp [exArc_su, exArc_wt] at this
  have hface_su : arcZeroFace exampleDigraph 1 6 exArc_su = {charVec exPath₁} := by
    ext x; simp only [mem_arcZeroFace_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxP, hx0⟩ ↦ eq_charVec_exPath₁_of_arc_zero hxP (Or.inl hx0), ?_⟩
    rintro rfl
    exact ⟨charVec_mem_flowPolytope exWalk₁_isSTPath, by
      simp [charVec_apply, exPath₁, exArc_su, exArc_st]⟩
  have hface_wt : arcZeroFace exampleDigraph 1 6 exArc_wt = {charVec exPath₁} := by
    ext x; simp only [mem_arcZeroFace_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxP, hx0⟩ ↦ eq_charVec_exPath₁_of_arc_zero hxP (Or.inr hx0), ?_⟩
    rintro rfl
    exact ⟨charVec_mem_flowPolytope exWalk₁_isSTPath, by
      simp [charVec_apply, exPath₁, exArc_wt, exArc_st]⟩
  have hdim0 : Convex.affineDim (arcZeroFace exampleDigraph 1 6 exArc_su) = 0 := by
    rw [hface_su, Convex.affineDim_singleton]
  have hnot_facet : ¬ IsPaperFacet (flowPolytope exampleDigraph 1 6)
      (arcZeroFace exampleDigraph 1 6 exArc_su) := by
    intro hF
    have hgood : IsGoodArc exampleDigraph 1 6 exArc_su := by
      rcases ((prop_FDI exampleDigraph_isAcyclic exArc_su).mp hF).2 with huniq | hgood
      · obtain ⟨R, _, hR⟩ := huniq
        exact absurd ((hR exPath₁ exWalk₁_isSTPath).trans (hR exPath₂ exWalk₂_isSTPath).symm)
          exPath_ne_12
      · exact hgood
    obtain ⟨C, hC, hsuC, hCg⟩ := hgood
    have : C = {exArc_su} := corridor_eq_of_mem exampleDigraph_isAcyclic hC hb1 hsuC (by simp)
    exact hnb1 (this ▸ hCg)
  exact ⟨hnc_facets, hcorr_ne, hface_su, hface_wt, hdim0, hnot_facet⟩

/-- On `exampleDigraph`, the `3`-arc good-corridor transversal `{exArc_st, exArc_uw, exArc_uv}`
already determines `flowPolytope exampleDigraph 1 6`, whereas every full-corridor transversal has
cardinality at least `5`. -/
theorem eq_minimum_not_minimal_example :
    let B_good : Set (Arc exampleDigraph) := {exArc_st, exArc_uw, exArc_uv}
    B_good.ncard = 3 ∧
    corridorDescription exampleDigraph 1 6 B_good = flowPolytope exampleDigraph 1 6 ∧
    ∀ B : Set (Arc exampleDigraph), B.Finite →
      (∀ C, IsCorridor exampleDigraph 1 6 C → ∃ b ∈ B, b ∈ C) → 5 ≤ B.ncard := by
  intro B_good
  have h2 : ∃ P Q : Set (Arc exampleDigraph), IsSTPath exampleDigraph 1 6 P ∧
      IsSTPath exampleDigraph 1 6 Q ∧ P ≠ Q :=
    ⟨exPath₁, exPath₂, exWalk₁_isSTPath, exWalk₂_isSTPath, exPath_ne_12⟩
  refine ⟨?_, ?_, ?_⟩
  · have h12 : exArc_st ≠ exArc_uw := by decide
    have h13 : exArc_st ≠ exArc_uv := by decide
    have h23 : exArc_uw ≠ exArc_uv := by decide
    rw [Set.ncard_insert_of_notMem (by rintro (h | h) <;> [exact h12 h; exact h13 h]),
      Set.ncard_pair h23]
  · refine eq_minimum_good exampleDigraph_isAcyclic h2 fun C hC ↦ ?_
    have hmem : C ∈ ({ {exArc_st}, {exArc_uw}, {exArc_uv, exArc_vw} } :
        Set (Set (Arc exampleDigraph))) := by
      rw [← ex_corridors.1]; exact hC
    rcases hmem with rfl | rfl | rfl
    · exact ⟨exArc_st, by simp [B_good], by simp⟩
    · exact ⟨exArc_uw, by simp [B_good], by simp⟩
    · exact ⟨exArc_uv, by simp [B_good], by simp⟩
  · intro B hBfin hB
    have hcorr_mem : ∀ C ∈ ({{exArc_st}, {exArc_uw}, {exArc_uv, exArc_vw},
        {exArc_su}, {exArc_wt}} : Set (Set (Arc exampleDigraph))),
        IsCorridor exampleDigraph 1 6 C := fun C hC ↦ by
      change C ∈ {C | IsCorridor exampleDigraph 1 6 C}
      rw [ex_corridors.2]; exact hC
    obtain ⟨b₁, hb₁B, hb₁C⟩ := hB {exArc_st} (hcorr_mem _ (by simp))
    obtain ⟨b₂, hb₂B, hb₂C⟩ := hB {exArc_uw} (hcorr_mem _ (by simp))
    obtain ⟨b₃, hb₃B, hb₃C⟩ := hB {exArc_uv, exArc_vw} (hcorr_mem _ (by simp))
    obtain ⟨b₄, hb₄B, hb₄C⟩ := hB {exArc_su} (hcorr_mem _ (by simp))
    obtain ⟨b₅, hb₅B, hb₅C⟩ := hB {exArc_wt} (hcorr_mem _ (by simp))
    rw [Set.mem_singleton_iff] at hb₁C hb₂C hb₄C hb₅C
    subst hb₁C; subst hb₂C; subst hb₄C; subst hb₅C
    have hb₃_ne1 : b₃ ≠ exArc_st := by rcases hb₃C with rfl | rfl <;> decide
    have hb₃_ne2 : b₃ ≠ exArc_uw := by rcases hb₃C with rfl | rfl <;> decide
    have hb₃_ne4 : b₃ ≠ exArc_su := by rcases hb₃C with rfl | rfl <;> decide
    have hb₃_ne5 : b₃ ≠ exArc_wt := by rcases hb₃C with rfl | rfl <;> decide
    have hsub : ({exArc_st, exArc_uw, exArc_su, exArc_wt, b₃} :
        Set (Arc exampleDigraph)) ⊆ B := by
      rintro x (rfl | rfl | rfl | rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub hBfin
    have hcard5 : ({exArc_st, exArc_uw, exArc_su, exArc_wt, b₃} :
        Set (Arc exampleDigraph)).ncard = 5 := by
      have hm1 : exArc_st ∉ ({exArc_uw, exArc_su, exArc_wt, b₃} : Set (Arc exampleDigraph)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h | h)
        · exact (by decide : exArc_st ≠ exArc_uw) h
        · exact (by decide : exArc_st ≠ exArc_su) h
        · exact (by decide : exArc_st ≠ exArc_wt) h
        · exact hb₃_ne1 h.symm
      have hm2 : exArc_uw ∉ ({exArc_su, exArc_wt, b₃} : Set (Arc exampleDigraph)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h)
        · exact (by decide : exArc_uw ≠ exArc_su) h
        · exact (by decide : exArc_uw ≠ exArc_wt) h
        · exact hb₃_ne2 h.symm
      have hm3 : exArc_su ∉ ({exArc_wt, b₃} : Set (Arc exampleDigraph)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact (by decide : exArc_su ≠ exArc_wt) h
        · exact hb₃_ne4 h.symm
      rw [Set.ncard_insert_of_notMem hm1, Set.ncard_insert_of_notMem hm2,
        Set.ncard_insert_of_notMem hm3, Set.ncard_pair hb₃_ne5.symm]
    omega

/-! ### The reduced 5-node, 6-arc network (`fig_corridors` right) -/

/-- Boolean adjacency predicate for the `5`-node reduced network (`0=s, 1=u, 2=v, 3=w, 4=t`). -/
def reducedExampleAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 4) || (i == 0 && j == 1) ||
  (i == 1 && j == 2) || (i == 1 && j == 3) ||
  (i == 2 && j == 3) || (i == 3 && j == 4)

/-- The `5`-node, `6`-arc reduced network from the corridor example (`s = 0`, `t = 4`). -/
def reducedExampleDigraph : Digraph (Fin 5) where
  Adj i j := reducedExampleAdj i j = true

instance : DecidableRel reducedExampleDigraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (reducedExampleAdj i j = true))

instance : Fintype (Arc reducedExampleDigraph) :=
  Subtype.fintype (fun p : Fin 5 × Fin 5 ↦ reducedExampleDigraph.Adj p.1 p.2)

theorem reducedExampleDigraph_isAcyclic : reducedExampleDigraph.IsAcyclic := by
  refine isAcyclic_of_lt reducedExampleDigraph fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v <;> simp_all [reducedExampleDigraph, reducedExampleAdj]

/-- The `5`-node network `reducedExampleDigraph` is reduced (`redArcs = Set.univ`, `redNodes =
Set.univ`) and has the exact reduced arc count `6` and node count `5`. -/
theorem reducedExampleDigraph_isReduced :
    IsReduced reducedExampleDigraph 0 4 ∧
    (redArcs reducedExampleDigraph 0 4).ncard = 6 ∧
    (redNodes reducedExampleDigraph 0 4).ncard = 5 := by
  let a04 : Arc reducedExampleDigraph := ⟨(0, 4), by decide⟩
  let a01 : Arc reducedExampleDigraph := ⟨(0, 1), by decide⟩
  let a12 : Arc reducedExampleDigraph := ⟨(1, 2), by decide⟩
  let a13 : Arc reducedExampleDigraph := ⟨(1, 3), by decide⟩
  let a23 : Arc reducedExampleDigraph := ⟨(2, 3), by decide⟩
  let a34 : Arc reducedExampleDigraph := ⟨(3, 4), by decide⟩
  let w1 : ArrowWalk reducedExampleDigraph.AdjHom 0 4 := (ArrowWalk.nil 0).cons ⟨a04.2⟩
  let w2 : ArrowWalk reducedExampleDigraph.AdjHom 0 4 :=
    (((ArrowWalk.nil 0).cons ⟨a01.2⟩).cons ⟨a13.2⟩).cons ⟨a34.2⟩
  let w3 : ArrowWalk reducedExampleDigraph.AdjHom 0 4 :=
    ((((ArrowWalk.nil 0).cons ⟨a01.2⟩).cons ⟨a12.2⟩).cons ⟨a23.2⟩).cons ⟨a34.2⟩
  have hp1 : IsSTPath reducedExampleDigraph 0 4 (arcSetOfWalk w1) :=
    ⟨w1, by simp [w1], reducedExampleDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hp2 : IsSTPath reducedExampleDigraph 0 4 (arcSetOfWalk w2) :=
    ⟨w2, by simp [w2], reducedExampleDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hp3 : IsSTPath reducedExampleDigraph 0 4 (arcSetOfWalk w3) :=
    ⟨w3, by simp [w3], reducedExampleDigraph_isAcyclic.isPath_arrowWalk _, rfl⟩
  have hall : ∀ a : Arc reducedExampleDigraph, a ∈ redArcs reducedExampleDigraph 0 4 := by
    intro ⟨⟨u, v⟩, huv⟩
    have hcases : (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
        (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by
      fin_cases u <;> fin_cases v <;> simp_all [reducedExampleDigraph, reducedExampleAdj]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨arcSetOfWalk w1, hp1, by
        dsimp only [w1, a04]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
    · exact ⟨arcSetOfWalk w2, hp2, by
        dsimp only [w2, a01, a13, a34]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
    · exact ⟨arcSetOfWalk w3, hp3, by
        dsimp only [w3, a01, a12, a23, a34]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
    · exact ⟨arcSetOfWalk w2, hp2, by
        dsimp only [w2, a01, a13, a34]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
    · exact ⟨arcSetOfWalk w3, hp3, by
        dsimp only [w3, a01, a12, a23, a34]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
    · exact ⟨arcSetOfWalk w2, hp2, by
        dsimp only [w2, a01, a13, a34]; simp [arcSetOfWalk_cons, arcSetOfWalk_nil]⟩
  have hallN : ∀ v : Fin 5, v ∈ redNodes reducedExampleDigraph 0 4 := fun v ↦ by
    fin_cases v
    · exact ⟨a04, hall a04, Or.inl rfl⟩
    · exact ⟨a01, hall a01, Or.inr rfl⟩
    · exact ⟨a12, hall a12, Or.inr rfl⟩
    · exact ⟨a23, hall a23, Or.inr rfl⟩
    · exact ⟨a34, hall a34, Or.inr rfl⟩
  have hA_univ : redArcs reducedExampleDigraph 0 4 = Set.univ := Set.eq_univ_of_forall hall
  have hN_univ : redNodes reducedExampleDigraph 0 4 = Set.univ := Set.eq_univ_of_forall hallN
  refine ⟨⟨hallN, hall⟩, ?_, ?_⟩
  · rw [hA_univ, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  · rw [hN_univ, Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-! ### Unique-path counterexamples for Section 6 -/

/-- The `2`-node, `1`-arc unique-path network `0 → 1` (`s = 0`, `t = 1`). -/
def unitPathDigraph : Digraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1

theorem unitPathDigraph_isAcyclic : unitPathDigraph.IsAcyclic :=
  isAcyclic_of_lt unitPathDigraph fun _ _ ⟨hu, hv⟩ ↦ by subst hu; subst hv; decide

/-- The unique arc `(0, 1)` of `unitPathDigraph`. -/
def unitArc : Arc unitPathDigraph := ⟨(0, 1), ⟨rfl, rfl⟩⟩

private theorem isSTPath_unitPathDigraph_iff (P : Set (Arc unitPathDigraph)) :
    IsSTPath unitPathDigraph 0 1 P ↔ P = {unitArc} := by
  constructor
  · rintro ⟨p, _, _, rfl⟩
    rcases walk_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, e, q, rfl⟩
    · cases h
    · obtain ⟨rfl, _⟩ := e.down
      rcases walk_eq_nil_or_cons q with ⟨_, rfl⟩ | ⟨u, e', _, _⟩
      · ext a; simp [unitArc, arcSetOfWalk_cons, arcSetOfWalk_nil]
      · exfalso; exact absurd e'.down.2 (by decide : (0 : Fin 2) ≠ 1)
  · rintro rfl
    refine ⟨(ArrowWalk.nil 0).cons ⟨unitArc.2⟩, by simp,
      unitPathDigraph_isAcyclic.isPath_arrowWalk _, ?_⟩
    ext a; simp [unitArc, arcSetOfWalk_cons, arcSetOfWalk_nil]

/-- On `unitPathDigraph`, `unitArc` lies in `redArcs` and satisfies both degree-`1` conditions,
yet `arcZeroFace unitPathDigraph 0 1 unitArc` is the empty facet `∅` of
`flowPolytope unitPathDigraph 0 1`. -/
theorem lem_degree_1_counterexample :
    unitArc ∈ redArcs unitPathDigraph 0 1 ∧
    (redInDeg unitPathDigraph 0 1 unitArc.1.1 ≠ 1 ∧
      redOutDeg unitPathDigraph 0 1 unitArc.1.1 = 1) ∧
    (redInDeg unitPathDigraph 0 1 unitArc.1.2 = 1 ∧
      redOutDeg unitPathDigraph 0 1 unitArc.1.2 ≠ 1) ∧
    IsPaperFacet (flowPolytope unitPathDigraph 0 1) (arcZeroFace unitPathDigraph 0 1 unitArc) := by
  have ha_red : unitArc ∈ redArcs unitPathDigraph 0 1 :=
    ⟨{unitArc}, (isSTPath_unitPathDigraph_iff _).mpr rfl, by simp⟩
  have hred_eq : redArcs unitPathDigraph 0 1 = {unitArc} := by
    ext a; simp only [mem_redArcs_iff, isSTPath_unitPathDigraph_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨P, hP, haP⟩ ↦ by subst hP; exact haP, fun h ↦ ⟨{unitArc}, rfl, by simpa using h⟩⟩
  have huniq : ∃ P, IsSTPath unitPathDigraph 0 1 P ∧ ∀ Q, IsSTPath unitPathDigraph 0 1 Q → Q = P :=
    ⟨{unitArc}, (isSTPath_unitPathDigraph_iff _).mpr rfl,
      fun Q hQ ↦ (isSTPath_unitPathDigraph_iff Q).mp hQ⟩
  have h0_in : redInDeg unitPathDigraph 0 1 0 = 0 :=
    redInDeg_source_eq_zero unitPathDigraph_isAcyclic 0 1
  have h1_out : redOutDeg unitPathDigraph 0 1 1 = 0 :=
    redOutDeg_sink_eq_zero unitPathDigraph_isAcyclic 0 1
  have h0_out : redOutDeg unitPathDigraph 0 1 0 = 1 := by
    rw [redOutDeg_def, hred_eq]
    have : {a : Arc unitPathDigraph | a ∈ ({unitArc} : Set (Arc unitPathDigraph)) ∧ a.1.1 = 0} =
        {unitArc} := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, unitArc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, huv.1⟩⟩
    rw [this, Set.ncard_singleton]
  have h1_in : redInDeg unitPathDigraph 0 1 1 = 1 := by
    rw [redInDeg_def, hred_eq]
    have : {a : Arc unitPathDigraph | a ∈ ({unitArc} : Set (Arc unitPathDigraph)) ∧ a.1.2 = 1} =
        {unitArc} := by
      ext ⟨⟨u, v⟩, huv⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, unitArc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, huv.2⟩⟩
    rw [this, Set.ncard_singleton]
  refine ⟨ha_red, ⟨by rw [show unitArc.1.1 = 0 from rfl, h0_in]; omega, h0_out⟩,
    ⟨h1_in, by rw [show unitArc.1.2 = 1 from rfl, h1_out]; omega⟩,
    isPaperFacet_of_unique_stPath unitPathDigraph_isAcyclic huniq ha_red⟩

/-- On `unitPathDigraph`, the flow polytope has `1` facet (`∅`) and `0` good corridors. -/
theorem cor_number_facets_counterexample :
    {F : Set (Arc unitPathDigraph → ℝ) |
        IsPaperFacet (flowPolytope unitPathDigraph 0 1) F}.ncard = 1 ∧
    {C : Set (Arc unitPathDigraph) | IsGoodCorridor unitPathDigraph 0 1 C}.ncard = 0 :=
  cor_number_facets_single_path unitPathDigraph_isAcyclic
    ⟨{unitArc}, (isSTPath_unitPathDigraph_iff _).mpr rfl,
      fun Q hQ ↦ (isSTPath_unitPathDigraph_iff Q).mp hQ⟩

end Examples

end Papers.arxiv_2207_06925
