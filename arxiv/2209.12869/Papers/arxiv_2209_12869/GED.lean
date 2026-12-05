module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometric Edit Distance (GED)

This module formalizes Section 2.1 of Sushovan Majhi and Carola Wenk,
*Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`):

- Edit-path algebra (`EditPath.append`, `EditPath.inv`, `EditPath.nonempty`).
- **Lemma 1 (`lem:vertex`, `main.tex:387-392`)**: `vertexOrbitCost_ge`.
- **Lemma 2 (`lem:edge`, `main.tex:407-414`)**: `edgeOrbitCost_ge`, `edgeOrbitCost_ge_of_deleted`,
  and `edgeOrbitCost_literal_counterexample` (witnessing the omitted `C_E` factor in the second
  sentence of Lemma 2 at `main.tex:412`).
- **Equation (1) (`eqn:split`, `main.tex:435-451`)**: `editPath_cost_ge_orbit_sum`.
- **Lemma 3 (`lem:part-1`, `main.tex:454-462`)**: `editPath_cost_ge_lower_bound`.
- **Proposition 1 (`prop:ged-metric`, `main.tex:464-531`)**: `ged_nonneg`, `ged_self`,
  `ged_eq_zero_iff`, `ged_symm`, `ged_triangle`, and `gedMetricSpace`.
-/

public section

namespace Papers.arxiv_2209_12869

/-! ### Path concatenation, cast, reversal, and existence -/

/-- Cast the target graph of an edit path along an equality. -/
def EditPath.cast {d : ℕ} {G H H' : EmbeddedGraph d} (h : H = H') (P : EditPath G H) :
    EditPath G H' := h ▸ P

/-- Casting preserves edit-path cost. -/
@[simp]
theorem EditPath.cost_cast {d : ℕ} (C_V C_E : ℝ) {G H H' : EmbeddedGraph d}
    (h : H = H') (P : EditPath G H) : (P.cast h).cost C_V C_E = P.cost C_V C_E := by
  subst h; rfl

/-- Casting preserves `vertexEnd`. -/
@[simp]
theorem EditPath.vertexEnd_cast {d : ℕ} {G H H' : EmbeddedGraph d}
    (h : H = H') (P : EditPath G H) (x : Option (Point d)) :
    (P.cast h).vertexEnd x = P.vertexEnd x := by
  subst h; rfl

/-- Casting preserves `edgeEnd`. -/
@[simp]
theorem EditPath.edgeEnd_cast {d : ℕ} {G H H' : EmbeddedGraph d}
    (h : H = H') (P : EditPath G H) (x : Option (Sym2 (Point d))) :
    (P.cast h).edgeEnd x = P.edgeEnd x := by
  subst h; rfl

/-- Casting preserves `vertexOrbitCost`. -/
@[simp]
theorem EditPath.vertexOrbitCost_cast {d : ℕ} (C_V : ℝ) {G H H' : EmbeddedGraph d}
    (h : H = H') (P : EditPath G H) (x : Option (Point d)) :
    (P.cast h).vertexOrbitCost C_V x = P.vertexOrbitCost C_V x := by
  subst h; rfl

/-- Casting preserves `edgeOrbitCost`. -/
@[simp]
theorem EditPath.edgeOrbitCost_cast {d : ℕ} (C_E : ℝ) {G H H' : EmbeddedGraph d}
    (h : H = H') (P : EditPath G H) (x : Option (Sym2 (Point d))) :
    (P.cast h).edgeOrbitCost C_E x = P.edgeOrbitCost C_E x := by
  subst h; rfl

/-- Concatenation of two edit paths (`main.tex:518-520`). -/
noncomputable def EditPath.append {d : ℕ} :
    {G H I : EmbeddedGraph d} → EditPath G H → EditPath H I → EditPath G I
  | _, _, _, .nil _, Q => Q
  | _, _, _, .cons o h rest, Q => .cons o h (rest.append Q)

/-- Cost of a concatenated edit path is the sum of costs (`main.tex:520`). -/
@[simp]
theorem EditPath.cost_append {d : ℕ} (C_V C_E : ℝ) {G H I : EmbeddedGraph d}
    (P : EditPath G H) (Q : EditPath H I) :
    (P.append Q).cost C_V C_E = P.cost C_V C_E + Q.cost C_V C_E := by
  induction P with
  | nil _ => simp [EditPath.append]
  | cons o h rest ih =>
    simp only [EditPath.append, EditPath.cost_cons, ih, add_assoc]

/-- `vertexEnd` of a concatenated edit path is composition. -/
@[simp]
theorem EditPath.vertexEnd_append {d : ℕ} {G H I : EmbeddedGraph d}
    (P : EditPath G H) (Q : EditPath H I) (x : Option (Point d)) :
    (P.append Q).vertexEnd x = Q.vertexEnd (P.vertexEnd x) := by
  induction P generalizing x with
  | nil _ => simp [EditPath.append]
  | cons o h rest ih => simp [EditPath.append, ih]

/-- `edgeEnd` of a concatenated edit path is composition. -/
@[simp]
theorem EditPath.edgeEnd_append {d : ℕ} {G H I : EmbeddedGraph d}
    (P : EditPath G H) (Q : EditPath H I) (x : Option (Sym2 (Point d))) :
    (P.append Q).edgeEnd x = Q.edgeEnd (P.edgeEnd x) := by
  induction P generalizing x with
  | nil _ => simp [EditPath.append]
  | cons o h rest ih => simp [EditPath.append, ih]

/-- `vertexOrbitCost` splits additively across path concatenation. -/
theorem EditPath.vertexOrbitCost_append {d : ℕ} (C_V : ℝ) {G H I : EmbeddedGraph d}
    (P : EditPath G H) (Q : EditPath H I) (x : Option (Point d)) :
    (P.append Q).vertexOrbitCost C_V x =
      P.vertexOrbitCost C_V x + Q.vertexOrbitCost C_V (P.vertexEnd x) := by
  induction P generalizing x with
  | nil _ => simp [EditPath.append]
  | cons o h rest ih =>
    simp only [EditPath.append, EditPath.vertexOrbitCost_cons, EditPath.vertexEnd_cons, ih,
      add_assoc]

/-- `edgeOrbitCost` splits additively across path concatenation. -/
theorem EditPath.edgeOrbitCost_append {d : ℕ} (C_E : ℝ) {G H I : EmbeddedGraph d}
    (P : EditPath G H) (Q : EditPath H I) (x : Option (Sym2 (Point d))) :
    (P.append Q).edgeOrbitCost C_E x =
      P.edgeOrbitCost C_E x + Q.edgeOrbitCost C_E (P.edgeEnd x) := by
  induction P generalizing x with
  | nil _ => simp [EditPath.append]
  | cons o h rest ih =>
    simp only [EditPath.append, EditPath.edgeOrbitCost_cons, EditPath.edgeEnd_cons, ih,
      add_assoc]

/-- The inverse edit path `P⁻¹` from `H` to `G` (`main.tex:215-217`). -/
noncomputable def EditPath.inv {d : ℕ} : {G H : EmbeddedGraph d} → EditPath G H → EditPath H G
  | G, _, .nil _ => .nil G
  | _, _, .cons o h rest =>
      rest.inv.append (.cons o.inv (o.isLegal_inv h) ((EditPath.nil _).cast (o.apply_inv h)))

/-- `inv` on `nil`. -/
@[simp]
theorem EditPath.inv_nil {d : ℕ} (G : EmbeddedGraph d) : (EditPath.nil G).inv = .nil G := by rfl

/-- The inverse edit path has the exact same cost (`main.tex:227`). -/
@[simp]
theorem EditPath.cost_inv {d : ℕ} (C_V C_E : ℝ) {G H : EmbeddedGraph d} (P : EditPath G H) :
    P.inv.cost C_V C_E = P.cost C_V C_E := by
  induction P with
  | nil _ => rfl
  | cons o h rest ih =>
    simp only [EditPath.inv, EditPath.cost_append, EditPath.cost_cons, EditPath.cost_cast,
      EditPath.cost_nil, ih, o.cost_inv_apply C_V C_E h]
    ring

private noncomputable def deleteAllEdges {d : ℕ} (G : EmbeddedGraph d) :
    EditPath G ⟨G.vertices, ∅, by simp, by simp⟩ := by
  classical
  have hrec : ∀ n (G : EmbeddedGraph d), G.edges.card = n →
      EditPath G ⟨G.vertices, ∅, by simp, by simp⟩ := by
    intro n
    induction n with
    | zero =>
      intro G hcard
      have hempty : G.edges = ∅ := Finset.card_eq_zero.mp hcard
      have hEq : G = ⟨G.vertices, ∅, by simp, by simp⟩ := by
        ext x
        · rfl
        · simp [hempty]
      exact (EditPath.nil G).cast hEq
    | succ k ih =>
      intro G hcard
      have hne : G.edges.Nonempty := Finset.card_pos.mp (by omega)
      let e := hne.choose
      have he : e ∈ G.edges := hne.choose_spec
      have hleg : (EditOp.delEdge e).IsLegal G := (EditOp.isLegal_delEdge_iff e G).mpr he
      let G' := (EditOp.delEdge e).apply G hleg
      have hEeq : G'.edges = G.edges.erase e := by
        ext x; exact (EditOp.mem_edges_apply_delEdge hleg).trans Finset.mem_erase.symm
      have hcard' : G'.edges.card = k := by
        rw [hEeq]
        have := Finset.card_erase_of_mem he
        omega
      have hVeq : G'.vertices = G.vertices := EditOp.vertices_apply_delEdge hleg
      exact EditPath.cons (.delEdge e) hleg ((ih G' hcard').cast (by ext <;> simp [hVeq]))
  exact hrec G.edges.card G rfl

private noncomputable def deleteAllVertices {d : ℕ} (V : Finset (Point d)) :
    EditPath ⟨V, ∅, by simp, by simp⟩ (EmbeddedGraph.empty d) := by
  classical
  have hrec : ∀ n (V : Finset (Point d)), V.card = n →
      EditPath ⟨V, ∅, by simp, by simp⟩ (EmbeddedGraph.empty d) := by
    intro n
    induction n with
    | zero =>
      intro V hcard
      have hempty : V = ∅ := Finset.card_eq_zero.mp hcard
      have hEq : (⟨V, ∅, by simp, by simp⟩ : EmbeddedGraph d) = EmbeddedGraph.empty d := by
        ext x <;> simp [hempty]
      exact (EditPath.nil _).cast hEq
    | succ k ih =>
      intro V hcard
      have hne : V.Nonempty := Finset.card_pos.mp (by omega)
      let u := hne.choose
      have hu : u ∈ V := hne.choose_spec
      let G0 : EmbeddedGraph d := ⟨V, ∅, by simp, by simp⟩
      have hleg : (EditOp.delVertex u).IsLegal G0 :=
        (EditOp.isLegal_delVertex_iff u G0).mpr ⟨hu, by simp [G0]⟩
      let G' := (EditOp.delVertex u).apply G0 hleg
      have hG' : G' = ⟨V.erase u, ∅, by simp, by simp⟩ := by
        ext x
        · exact (EditOp.mem_vertices_apply_delVertex hleg).trans Finset.mem_erase.symm
        · rw [EditOp.edges_apply_delVertex hleg]
      have hcard' : (V.erase u).card = k := by
        have := Finset.card_erase_of_mem hu
        omega
      exact EditPath.cons (.delVertex u) hleg ((EditPath.nil G').cast hG' |>.append
        (ih (V.erase u) hcard'))
  exact hrec V.card V rfl

/-- Between any two embedded graphs in `ℝ^d`, there exists a finite edit path. -/
theorem EditPath.nonempty {d : ℕ} (G H : EmbeddedGraph d) : Nonempty (EditPath G H) :=
  ⟨((deleteAllEdges G).append (deleteAllVertices G.vertices)).append
    ((deleteAllEdges H).append (deleteAllVertices H.vertices)).inv⟩

/-- `ged` is bounded above by the cost of any finite edit path from `G` to `H`. -/
theorem ged_le_cost {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : GeometricGraph d} (P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph) :
    ged C_V C_E G H ≤ P.cost C_V C_E := by
  rw [ged_eq_sInf]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨Q, rfl⟩
    exact Q.cost_nonneg hCV hCE
  · exact ⟨P, rfl⟩

/-- `ged` is nonnegative (`prop:ged-metric`, `main.tex:469-471`). -/
theorem ged_nonneg {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) : 0 ≤ ged C_V C_E G H := by
  rw [ged_eq_sInf]
  obtain ⟨P⟩ := EditPath.nonempty G.toEmbeddedGraph H.toEmbeddedGraph
  have hne : { c : ℝ | ∃ Q : EditPath G.toEmbeddedGraph H.toEmbeddedGraph,
      Q.cost C_V C_E = c }.Nonempty := ⟨P.cost C_V C_E, P, rfl⟩
  apply le_csInf hne
  rintro c ⟨Q, rfl⟩
  exact Q.cost_nonneg hCV hCE

/-- For every `ε > 0`, there exists an edit path from `G` to `H` of cost `< ged(G, H) + ε`. -/
theorem exists_editPath_cost_lt {d : ℕ} {C_V C_E : ℝ} (G H : GeometricGraph d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph,
      P.cost C_V C_E < ged C_V C_E G H + ε := by
  obtain ⟨P₀⟩ := EditPath.nonempty G.toEmbeddedGraph H.toEmbeddedGraph
  have hne : { c : ℝ | ∃ P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph,
      P.cost C_V C_E = c }.Nonempty := ⟨P₀.cost C_V C_E, P₀, rfl⟩
  obtain ⟨c, ⟨P, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  rw [← ged_eq_sInf] at hc
  exact ⟨P, hc⟩

/-! ### Orbit lower bounds (Lemmas 1 and 2) -/

/-- **Lemma 1 (Cost of Vertex Orbit)** (`lem:vertex`, `main.tex:387-392`):
for every vertex `u` and edit path `P`, `Cost_P(u) ≥ C_V |u - P(u)|`. -/
theorem vertexOrbitCost_ge {d : ℕ} {C_V : ℝ} (hCV : 0 ≤ C_V)
    {G H : EmbeddedGraph d} (P : EditPath G H) (x : Option (Point d)) :
    C_V * optDist x (P.vertexEnd x) ≤ P.vertexOrbitCost C_V x := by
  induction P generalizing x with
  | nil _ => simp
  | cons o h rest ih =>
    simp only [EditPath.vertexEnd_cons, EditPath.vertexOrbitCost_cons]
    cases x with
    | none =>
      simp only [optDist_none_left, mul_zero]
      exact add_nonneg (mul_nonneg hCV (optDist_nonneg _ _)) (rest.vertexOrbitCost_nonneg hCV _)
    | some a =>
      have hrest := ih (o.trackVertex (some a))
      cases hy : o.trackVertex (some a) with
      | none =>
        simp only [EditPath.vertexEnd_none, optDist_none_right, mul_zero]
        exact add_nonneg (mul_nonneg hCV (optDist_nonneg _ _)) (rest.vertexOrbitCost_nonneg hCV _)
      | some y =>
        rw [hy] at hrest
        cases hz : rest.vertexEnd (some y) with
        | none =>
          simp only [optDist_none_right, mul_zero]
          exact add_nonneg (mul_nonneg hCV (optDist_nonneg _ _)) (rest.vertexOrbitCost_nonneg hCV _)
        | some b =>
          rw [hz] at hrest
          simp only [optDist_some_some] at hrest ⊢
          have htri : dist a b ≤ dist y a + dist y b := by
            rw [dist_comm y a]
            exact dist_triangle a y b
          have hmul := mul_le_mul_of_nonneg_left htri hCV
          linarith

/-- **Lemma 2 (Cost of Edge Orbit)** (`lem:edge`, `main.tex:407-414`):
for every edge `e` and edit path `P`, `Cost_P(e) ≥ C_E ||e| - |P(e)||`. -/
theorem edgeOrbitCost_ge {d : ℕ} {C_E : ℝ} (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} (P : EditPath G H) (x : Option (Sym2 (Point d))) :
    C_E * |optEdgeLen x - optEdgeLen (P.edgeEnd x)| ≤ P.edgeOrbitCost C_E x := by
  induction P generalizing x with
  | nil _ => simp
  | cons o h rest ih =>
    simp only [EditPath.edgeEnd_cons, EditPath.edgeOrbitCost_cons]
    have hrest := ih (o.trackEdge x)
    have htri : |optEdgeLen x - optEdgeLen (rest.edgeEnd (o.trackEdge x))| ≤
        |optEdgeLen (o.trackEdge x) - optEdgeLen x| +
        |optEdgeLen (o.trackEdge x) - optEdgeLen (rest.edgeEnd (o.trackEdge x))| := by
      have h1 := abs_sub_le (optEdgeLen x) (optEdgeLen (o.trackEdge x))
        (optEdgeLen (rest.edgeEnd (o.trackEdge x)))
      rw [abs_sub_comm (optEdgeLen x) (optEdgeLen (o.trackEdge x))] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left htri hCE
    linarith

/-- Specialization of **Lemma 2** (`lem:edge`, `main.tex:412-413`, with the factor `C_E` restored):
if `P` deletes `e`, i.e., `P(e) = ε_E`, then `Cost_P(e) ≥ C_E |e|`. -/
theorem edgeOrbitCost_ge_of_deleted {d : ℕ} {C_E : ℝ} (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} {P : EditPath G H} {e : Sym2 (Point d)}
    (hdel : P.edgeEnd (some e) = none) :
    C_E * edgeLen e ≤ P.edgeOrbitCost C_E (some e) := by
  have h := edgeOrbitCost_ge hCE P (some e)
  rw [hdel, optEdgeLen_some, optEdgeLen_none, sub_zero, abs_of_nonneg (edgeLen_nonneg e)] at h
  exact h

/-- Counterexample to the literal second sentence of Lemma 2 (`main.tex:412`), which omits the
coefficient `C_E` and writes `Cost_P(e) ≥ |e|`: when `C_E = 1/2` and `P` deletes a unit-length
edge `e`, `Cost_P(e) = 1/2 < 1 = |e|`. -/
theorem edgeOrbitCost_literal_counterexample :
    ∃ (C_V C_E : ℝ) (G H : GeometricGraph 1) (e : Sym2 (Point 1))
      (P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph),
      0 < C_V ∧ 0 < C_E ∧ e ∈ G.edges ∧ P.edgeEnd (some e) = none ∧
      P.edgeOrbitCost C_E (some e) < edgeLen e := by
  let p0 : Point 1 := 0
  let p1 : Point 1 := EuclideanSpace.single 0 1
  have hpne : p0 ≠ p1 := by
    intro h
    have := congrFun (congrArg (fun x : Point 1 ↦ (x : Fin 1 → ℝ)) h) 0
    simp [p0, p1] at this
  have hdist : dist p0 p1 = 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [p0, p1]
  let e : Sym2 (Point 1) := s(p0, p1)
  have he_nodiag : ¬ e.IsDiag := by simp [e, Sym2.mk_isDiag_iff, hpne]
  let G : GeometricGraph 1 :=
    { vertices := {p0, p1}
      edges := {e}
      loopless := by intro e' he'; rcases Finset.mem_singleton.mp he' with rfl; exact he_nodiag
      edges_mem_vertices := by
        intro e' he' v hv
        rcases Finset.mem_singleton.mp he' with rfl
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      noncrossing := by
        intro e₁ he₁ e₂ he₂ hne
        have h12 := (Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm
        exact absurd h12 hne }
  let H : GeometricGraph 1 :=
    { vertices := {p0, p1}
      edges := ∅
      loopless := by simp
      edges_mem_vertices := by simp
      noncrossing := by simp }
  have hleg : (EditOp.delEdge e).IsLegal G.toEmbeddedGraph :=
    (EditOp.isLegal_delEdge_iff e G.toEmbeddedGraph).mpr (by simp [G])
  have happ : (EditOp.delEdge e).apply G.toEmbeddedGraph hleg = H.toEmbeddedGraph := by
    ext x
    · rw [EditOp.vertices_apply_delEdge hleg]
    · rw [EditOp.mem_edges_apply_delEdge hleg]
      simp [G, H]
  let P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph :=
    EditPath.cons (.delEdge e) hleg ((EditPath.nil _).cast happ)
  refine ⟨1, 1 / 2, G, H, e, P, by norm_num, by norm_num, by simp [G], ?_, ?_⟩
  · simp [P, EditOp.trackEdge_delEdge]
  · simp only [P, EditPath.edgeOrbitCost_cons, EditOp.trackEdge_delEdge, ite_true,
      EditPath.edgeOrbitCost_none, add_zero, optEdgeLen_none, optEdgeLen_some, zero_sub,
      abs_neg, e, edgeLen_mk, hdist, abs_one]
    norm_num

/-! ### Orbit correspondence under `P` and `P⁻¹`, Eq. (1), and Lemma 3 -/

private theorem trackVertex_inv_iff {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d}
    (h : o.IsLegal G) {u v : Point d} (hu : u ∈ G.vertices)
    (hv : v ∈ (o.apply G h).vertices) :
    o.trackVertex (some u) = some v ↔ o.inv.trackVertex (some v) = some u := by
  classical
  cases o with
  | delVertex w =>
    rw [EditOp.mem_vertices_apply_delVertex h] at hv
    simp only [EditOp.trackVertex_delVertex, EditOp.inv_delVertex, EditOp.trackVertex_insVertex]
    split_ifs with huw
    · simp only [false_iff]
      rintro hvu
      exact hv.1 ((Option.some.inj hvu).trans huw)
    · simp [eq_comm]
  | insVertex w =>
    have hw : w ∉ G.vertices := (EditOp.isLegal_insVertex_iff w G).mp h
    rw [EditOp.mem_vertices_apply_insVertex h] at hv
    simp only [EditOp.trackVertex_insVertex, EditOp.inv_insVertex, EditOp.trackVertex_delVertex]
    split_ifs with hvw
    · simp only [iff_false]
      rintro huv
      have huw : u = w := (Option.some.inj huv).trans hvw
      exact hw (huw ▸ hu)
    · simp [eq_comm]
  | addEdge _ => simp [eq_comm]
  | delEdge _ => simp [eq_comm]
  | translate w z =>
    have htr := (EditOp.isLegal_translate_iff w z G).mp h
    simp only [EditOp.trackVertex_translate, EditOp.inv_translate, Option.some.injEq]
    have hu' : u ≠ z ∨ u = w := by
      rcases htr.2 with hz | hzw
      · exact Or.inl fun h' ↦ hz (h' ▸ hu)
      · rw [hzw]; exact (Classical.em (u = w)).symm
    have hv' : v ≠ w ∨ v = z := by
      rcases (EditOp.mem_vertices_apply_translate h).mp hv with ⟨x, _, rfl⟩
      by_cases hxw : x = w
      · rw [hxw, replacePt_self]; exact Or.inr rfl
      · rw [replacePt_of_ne hxw]; exact Or.inl hxw
    constructor
    · intro h1; rw [← h1, replacePt_inv hu']
    · intro h2; rw [← h2, replacePt_inv hv']

private theorem mem_vertices_of_trackVertex_eq_some {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d}
    (h : o.IsLegal G) {u v : Point d} (hu : u ∈ G.vertices)
    (ht : o.trackVertex (some u) = some v) : v ∈ (o.apply G h).vertices := by
  classical
  cases o with
  | delVertex w =>
    rw [EditOp.trackVertex_delVertex] at ht
    by_cases huw : u = w
    · simp [huw] at ht
    · simp only [huw, ↓reduceIte, Option.some.injEq] at ht
      subst ht
      rw [EditOp.mem_vertices_apply_delVertex h]
      exact ⟨huw, hu⟩
  | insVertex w =>
    rw [EditOp.trackVertex_insVertex] at ht
    rw [← Option.some.inj ht, EditOp.mem_vertices_apply_insVertex h]
    exact Or.inr hu
  | addEdge _ =>
    rw [EditOp.trackVertex_addEdge] at ht
    rw [← Option.some.inj ht, EditOp.vertices_apply_addEdge h]
    exact hu
  | delEdge _ =>
    rw [EditOp.trackVertex_delEdge] at ht
    rw [← Option.some.inj ht, EditOp.vertices_apply_delEdge h]
    exact hu
  | translate w z =>
    rw [EditOp.trackVertex_translate] at ht
    rw [← Option.some.inj ht, EditOp.mem_vertices_apply_translate h]
    exact ⟨u, hu, rfl⟩

private theorem trackEdge_inv_iff {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d}
    (h : o.IsLegal G) {e f : Sym2 (Point d)} (he : e ∈ G.edges)
    (hf : f ∈ (o.apply G h).edges) :
    o.trackEdge (some e) = some f ↔ o.inv.trackEdge (some f) = some e := by
  classical
  cases o with
  | delVertex _ => simp [eq_comm]
  | insVertex _ => simp [eq_comm]
  | addEdge e₀ =>
    have hadd := (EditOp.isLegal_addEdge_iff e₀ G).mp h
    rw [EditOp.mem_edges_apply_addEdge h] at hf
    simp only [EditOp.trackEdge_addEdge, EditOp.inv_addEdge, EditOp.trackEdge_delEdge]
    split_ifs with hfe
    · simp only [iff_false]
      rintro hef
      have hee₀ : e = e₀ := (Option.some.inj hef).trans hfe
      exact hadd.2.2 (hee₀ ▸ he)
    · simp [eq_comm]
  | delEdge e₀ =>
    rw [EditOp.mem_edges_apply_delEdge h] at hf
    simp only [EditOp.trackEdge_delEdge, EditOp.inv_delEdge, EditOp.trackEdge_addEdge]
    split_ifs with hee
    · simp only [false_iff]
      rintro hfe
      exact hf.1 ((Option.some.inj hfe).trans hee)
    · simp [eq_comm]
  | translate w z =>
    have htr := (EditOp.isLegal_translate_iff w z G).mp h
    simp only [EditOp.trackEdge_translate, EditOp.inv_translate, Option.some.injEq]
    have he' : z ∉ e ∨ z = w := by
      rcases htr.2 with hz | hzw
      · exact Or.inl fun h' ↦ hz (G.edges_mem_vertices e he z h')
      · exact Or.inr hzw
    have hf' : w ∉ f ∨ w = z := by
      rcases (EditOp.mem_edges_apply_translate h).mp hf with ⟨e₀, _, rfl⟩
      by_cases hzw : z = w
      · exact Or.inr hzw.symm
      · left
        intro hw
        induction e₀ using Sym2.ind with
        | _ a b =>
          simp only [replaceInEdge_mk, Sym2.mem_iff] at hw
          rcases hw with hw | hw
          · by_cases haw : a = w
            · rw [haw, replacePt_self] at hw; exact hzw hw.symm
            · rw [replacePt_of_ne haw] at hw; exact haw hw.symm
          · by_cases hbw : b = w
            · rw [hbw, replacePt_self] at hw; exact hzw hw.symm
            · rw [replacePt_of_ne hbw] at hw; exact hbw hw.symm
    constructor
    · intro h1; rw [← h1, replaceInEdge_inv he']
    · intro h2; rw [← h2, replaceInEdge_inv hf']

private theorem mem_edges_of_trackEdge_eq_some {d : ℕ} {o : EditOp d} {G : EmbeddedGraph d}
    (h : o.IsLegal G) {e f : Sym2 (Point d)} (he : e ∈ G.edges)
    (ht : o.trackEdge (some e) = some f) : f ∈ (o.apply G h).edges := by
  classical
  cases o with
  | delVertex _ =>
    rw [EditOp.trackEdge_delVertex] at ht
    rw [← Option.some.inj ht, EditOp.edges_apply_delVertex h]
    exact he
  | insVertex _ =>
    rw [EditOp.trackEdge_insVertex] at ht
    rw [← Option.some.inj ht, EditOp.edges_apply_insVertex h]
    exact he
  | addEdge _ =>
    rw [EditOp.trackEdge_addEdge] at ht
    rw [← Option.some.inj ht, EditOp.mem_edges_apply_addEdge h]
    exact Or.inr he
  | delEdge e₀ =>
    rw [EditOp.trackEdge_delEdge] at ht
    by_cases hee : e = e₀
    · simp [hee] at ht
    · simp only [hee, ↓reduceIte, Option.some.injEq] at ht
      subst ht
      rw [EditOp.mem_edges_apply_delEdge h]
      exact ⟨hee, he⟩
  | translate w z =>
    rw [EditOp.trackEdge_translate] at ht
    rw [← Option.some.inj ht, EditOp.mem_edges_apply_translate h]
    exact ⟨e, he, rfl⟩

/-- Surviving vertex images of an edit path lie in `H.vertices`. -/
theorem EditPath.mem_vertices_of_vertexEnd_eq_some {d : ℕ} {G H : EmbeddedGraph d}
    (P : EditPath G H) {u v : Point d} (hu : u ∈ G.vertices)
    (hp : P.vertexEnd (some u) = some v) : v ∈ H.vertices := by
  induction P generalizing u with
  | nil _ =>
    rw [EditPath.vertexEnd_nil] at hp
    rwa [← Option.some.inj hp]
  | cons o h rest ih =>
    rw [EditPath.vertexEnd_cons] at hp
    cases ht : o.trackVertex (some u) with
    | none => rw [ht, EditPath.vertexEnd_none] at hp; exact absurd hp (by simp)
    | some u' =>
      rw [ht] at hp
      exact ih (mem_vertices_of_trackVertex_eq_some h hu ht) hp

/-- Surviving edge images of an edit path lie in `H.edges`. -/
theorem EditPath.mem_edges_of_edgeEnd_eq_some {d : ℕ} {G H : EmbeddedGraph d}
    (P : EditPath G H) {e f : Sym2 (Point d)} (he : e ∈ G.edges)
    (hp : P.edgeEnd (some e) = some f) : f ∈ H.edges := by
  induction P generalizing e with
  | nil _ =>
    rw [EditPath.edgeEnd_nil] at hp
    rwa [← Option.some.inj hp]
  | cons o h rest ih =>
    rw [EditPath.edgeEnd_cons] at hp
    cases ht : o.trackEdge (some e) with
    | none => rw [ht, EditPath.edgeEnd_none] at hp; exact absurd hp (by simp)
    | some e' =>
      rw [ht] at hp
      exact ih (mem_edges_of_trackEdge_eq_some h he ht) hp

/-- Forward and inverse edit paths induce inverse partial bijections on vertices. -/
theorem EditPath.vertexEnd_inv_iff {d : ℕ} {G H : EmbeddedGraph d} (P : EditPath G H)
    {u v : Point d} (hu : u ∈ G.vertices) (hv : v ∈ H.vertices) :
    P.vertexEnd (some u) = some v ↔ P.inv.vertexEnd (some v) = some u := by
  induction P generalizing u with
  | nil _ => simp [eq_comm]
  | cons o h rest ih =>
    rename_i G₀ H₀
    simp only [EditPath.vertexEnd_cons, EditPath.inv, EditPath.vertexEnd_append,
      EditPath.vertexEnd_cast, EditPath.vertexEnd_nil]
    constructor
    · intro hp
      cases ht : o.trackVertex (some u) with
      | none => rw [ht, EditPath.vertexEnd_none] at hp; exact absurd hp (by simp)
      | some u' =>
        rw [ht] at hp
        have hu' := mem_vertices_of_trackVertex_eq_some h hu ht
        have hinv := (ih hu' hv).mp hp
        rw [hinv]
        exact (trackVertex_inv_iff h hu hu').mp ht
    · intro hp
      cases hri : rest.inv.vertexEnd (some v) with
      | none => rw [hri, EditOp.trackVertex_none] at hp; exact absurd hp (by simp)
      | some u' =>
        rw [hri] at hp
        have hu' : u' ∈ (o.apply G₀ h).vertices :=
          rest.inv.mem_vertices_of_vertexEnd_eq_some hv hri
        have ht : o.trackVertex (some u) = some u' := (trackVertex_inv_iff h hu hu').mpr hp
        rw [ht]
        exact (ih hu' hv).mpr hri

/-- Matching vertex orbits under `P` and `P⁻¹` have identical orbit costs. -/
theorem EditPath.vertexOrbitCost_inv_eq {d : ℕ} (C_V : ℝ) {G H : EmbeddedGraph d}
    (P : EditPath G H) {u v : Point d} (hu : u ∈ G.vertices)
    (hp : P.vertexEnd (some u) = some v) :
    P.inv.vertexOrbitCost C_V (some v) = P.vertexOrbitCost C_V (some u) := by
  induction P generalizing u with
  | nil _ => simp
  | cons o h rest ih =>
    rw [EditPath.vertexEnd_cons] at hp
    cases ht : o.trackVertex (some u) with
    | none => rw [ht, EditPath.vertexEnd_none] at hp; exact absurd hp (by simp)
    | some u' =>
      rw [ht] at hp
      have hu' := mem_vertices_of_trackVertex_eq_some h hu ht
      have hv := rest.mem_vertices_of_vertexEnd_eq_some hu' hp
      have hri : rest.inv.vertexEnd (some v) = some u' := (rest.vertexEnd_inv_iff hu' hv).mp hp
      have hinv_t : o.inv.trackVertex (some u') = some u := (trackVertex_inv_iff h hu hu').mp ht
      simp only [EditPath.inv, EditPath.vertexOrbitCost_append, EditPath.vertexOrbitCost_cons,
        EditPath.vertexOrbitCost_cast, EditPath.vertexOrbitCost_nil, hri, hinv_t, ht,
        ih hu' hp, optDist_comm (some u) (some u')]
      ring

/-- Forward and inverse edit paths induce inverse partial bijections on edges. -/
theorem EditPath.edgeEnd_inv_iff {d : ℕ} {G H : EmbeddedGraph d} (P : EditPath G H)
    {e f : Sym2 (Point d)} (he : e ∈ G.edges) (hf : f ∈ H.edges) :
    P.edgeEnd (some e) = some f ↔ P.inv.edgeEnd (some f) = some e := by
  induction P generalizing e with
  | nil _ => simp [eq_comm]
  | cons o h rest ih =>
    simp only [EditPath.edgeEnd_cons, EditPath.inv, EditPath.edgeEnd_append,
      EditPath.edgeEnd_cast, EditPath.edgeEnd_nil]
    constructor
    · intro hp
      cases ht : o.trackEdge (some e) with
      | none => rw [ht, EditPath.edgeEnd_none] at hp; exact absurd hp (by simp)
      | some e' =>
        rw [ht] at hp
        have he' := mem_edges_of_trackEdge_eq_some h he ht
        have hinv := (ih he' hf).mp hp
        rw [hinv]
        exact (trackEdge_inv_iff h he he').mp ht
    · intro hp
      cases hri : rest.inv.edgeEnd (some f) with
      | none => rw [hri, EditOp.trackEdge_none] at hp; exact absurd hp (by simp)
      | some e' =>
        rw [hri] at hp
        have he' := rest.inv.mem_edges_of_edgeEnd_eq_some hf hri
        have ht := (trackEdge_inv_iff h he he').mpr hp
        rw [ht]
        exact (ih he' hf).mpr hri

/-- Matching edge orbits under `P` and `P⁻¹` have identical orbit costs. -/
theorem EditPath.edgeOrbitCost_inv_eq {d : ℕ} (C_E : ℝ) {G H : EmbeddedGraph d}
    (P : EditPath G H) {e f : Sym2 (Point d)} (he : e ∈ G.edges)
    (hp : P.edgeEnd (some e) = some f) :
    P.inv.edgeOrbitCost C_E (some f) = P.edgeOrbitCost C_E (some e) := by
  induction P generalizing e with
  | nil _ => simp
  | cons o h rest ih =>
    rw [EditPath.edgeEnd_cons] at hp
    cases ht : o.trackEdge (some e) with
    | none => rw [ht, EditPath.edgeEnd_none] at hp; exact absurd hp (by simp)
    | some e' =>
      rw [ht] at hp
      have he' := mem_edges_of_trackEdge_eq_some h he ht
      have hf := rest.mem_edges_of_edgeEnd_eq_some he' hp
      have hri : rest.inv.edgeEnd (some f) = some e' := (rest.edgeEnd_inv_iff he' hf).mp hp
      have hinv_t : o.inv.trackEdge (some e') = some e := (trackEdge_inv_iff h he he').mp ht
      simp only [EditPath.inv, EditPath.edgeOrbitCost_append, EditPath.edgeOrbitCost_cons,
        EditPath.edgeOrbitCost_cast, EditPath.edgeOrbitCost_nil, hri, hinv_t, ht,
        ih he' hp, abs_sub_comm (optEdgeLen (some e)) (optEdgeLen (some e'))]
      ring

/-- If an edge `s(a, b)` survives `P` as `f`, then both endpoints survive `P` and
`f = s(P(a), P(b))`. -/
theorem EditPath.edgeEnd_eq_some_endpoints {d : ℕ} {G H : EmbeddedGraph d}
    (P : EditPath G H) {a b : Point d} {f : Sym2 (Point d)}
    (he : s(a, b) ∈ G.edges) (hp : P.edgeEnd (some s(a, b)) = some f) :
    ∃ a' b', P.vertexEnd (some a) = some a' ∧ P.vertexEnd (some b) = some b' ∧
      f = s(a', b') := by
  induction P generalizing a b with
  | nil _ =>
    rw [EditPath.edgeEnd_nil] at hp
    refine ⟨a, b, EditPath.vertexEnd_nil _ _, EditPath.vertexEnd_nil _ _,
      (Option.some.inj hp).symm⟩
  | cons o h rest ih =>
    rename_i G₀ H₀
    rw [EditPath.edgeEnd_cons] at hp
    cases o with
    | delVertex u =>
      have hdv := (EditOp.isLegal_delVertex_iff u G₀).mp h
      have hau : a ≠ u := fun h' ↦ hdv.2 s(a, b) he (h' ▸ by simp)
      have hbu : b ≠ u := fun h' ↦ hdv.2 s(a, b) he (h' ▸ by simp)
      rw [EditOp.trackEdge_delVertex] at hp
      have he' : s(a, b) ∈ ((EditOp.delVertex u).apply G₀ h).edges := by
        rw [EditOp.edges_apply_delVertex h]; exact he
      obtain ⟨a', b', ha', hb', hf⟩ := ih he' hp
      refine ⟨a', b', ?_, ?_, hf⟩
      · rw [EditPath.vertexEnd_cons, EditOp.trackVertex_delVertex]; classical simp [hau, ha']
      · rw [EditPath.vertexEnd_cons, EditOp.trackVertex_delVertex]; classical simp [hbu, hb']
    | insVertex u =>
      rw [EditOp.trackEdge_insVertex] at hp
      have he' : s(a, b) ∈ ((EditOp.insVertex u).apply G₀ h).edges := by
        rw [EditOp.edges_apply_insVertex h]; exact he
      simpa only [EditPath.vertexEnd_cons, EditOp.trackVertex_insVertex] using ih he' hp
    | addEdge e₀ =>
      rw [EditOp.trackEdge_addEdge] at hp
      have he' : s(a, b) ∈ ((EditOp.addEdge e₀).apply G₀ h).edges :=
        (EditOp.mem_edges_apply_addEdge h).mpr (Or.inr he)
      simpa only [EditPath.vertexEnd_cons, EditOp.trackVertex_addEdge] using ih he' hp
    | delEdge e₀ =>
      rw [EditOp.trackEdge_delEdge] at hp
      classical
      split_ifs at hp with hEq
      · rw [EditPath.edgeEnd_none] at hp; exact absurd hp (by simp)
      · have he' : s(a, b) ∈ ((EditOp.delEdge e₀).apply G₀ h).edges :=
          (EditOp.mem_edges_apply_delEdge h).mpr ⟨hEq, he⟩
        simpa only [EditPath.vertexEnd_cons, EditOp.trackVertex_delEdge] using ih he' hp
    | translate u v =>
      rw [EditOp.trackEdge_translate, replaceInEdge_mk] at hp
      have he' : s(replacePt u v a, replacePt u v b) ∈
          ((EditOp.translate u v).apply G₀ h).edges :=
        (EditOp.mem_edges_apply_translate h).mpr ⟨s(a, b), he, replaceInEdge_mk u v a b⟩
      simpa only [EditPath.vertexEnd_cons, EditOp.trackVertex_translate] using ih he' hp

/-- **Equation (1)** (`eqn:split`, `main.tex:435-451`): the cost of any edit path `P` bounds the
sum of all forward and inserted-backward vertex and edge orbit costs. -/
theorem editPath_cost_ge_orbit_sum {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} (P : EditPath G H) :
    (∑ u ∈ G.vertices, P.vertexOrbitCost C_V (some u)) +
    (∑ v ∈ H.vertices.filter (fun v ↦ (P.inv.vertexEnd (some v)).isNone),
        P.inv.vertexOrbitCost C_V (some v)) +
    (∑ e ∈ G.edges, P.edgeOrbitCost C_E (some e)) +
    (∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        P.inv.edgeOrbitCost C_E (some f))
    ≤ P.cost C_V C_E := by
  classical
  induction P with
  | nil G =>
    simp
  | cons o h rest ih =>
    rename_i G H
    let G' := o.apply G h
    simp only [EditPath.cost_cons]
    cases o with
    | delVertex u =>
      have hdv := (EditOp.isLegal_delVertex_iff u G).mp h
      have hG'v : G'.vertices = G.vertices.erase u := by
        ext x; exact (EditOp.mem_vertices_apply_delVertex h).trans Finset.mem_erase.symm
      have hG'e : G'.edges = G.edges := EditOp.edges_apply_delVertex h
      have hVF :
          ∑ x ∈ G.vertices, (EditPath.cons (.delVertex u) h rest).vertexOrbitCost C_V (some x) =
          ∑ x ∈ G'.vertices, rest.vertexOrbitCost C_V (some x) := by
        rw [← Finset.add_sum_erase G.vertices _ hdv.1, ← hG'v]
        have hu0 : (EditPath.cons (.delVertex u) h rest).vertexOrbitCost C_V (some u) = 0 := by
          simp [EditOp.trackVertex_delVertex]
        rw [hu0, zero_add]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxu : x ≠ u := (Finset.mem_erase.mp (hG'v ▸ hx)).1
        simp [EditOp.trackVertex_delVertex, hxu]
      have hVB :
          (∑ v ∈ H.vertices.filter
              (fun v ↦ ((EditPath.cons (.delVertex u) h rest).inv.vertexEnd (some v)).isNone),
            (EditPath.cons (.delVertex u) h rest).inv.vertexOrbitCost C_V (some v)) =
          ∑ v ∈ H.vertices.filter (fun v ↦ (rest.inv.vertexEnd (some v)).isNone),
            rest.inv.vertexOrbitCost C_V (some v) := by
        refine Finset.sum_congr ?_ fun v _ ↦ ?_
        · ext v; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.vertexOrbitCost_append]
      have hEF :
          ∑ e ∈ G.edges, (EditPath.cons (.delVertex u) h rest).edgeOrbitCost C_E (some e) =
          ∑ e ∈ G'.edges, rest.edgeOrbitCost C_E (some e) := by
        rw [hG'e]
        refine Finset.sum_congr rfl fun e _ ↦ by simp
      have hEB :
          (∑ f ∈ H.edges.filter
              (fun f ↦ ((EditPath.cons (.delVertex u) h rest).inv.edgeEnd (some f)).isNone),
            (EditPath.cons (.delVertex u) h rest).inv.edgeOrbitCost C_E (some f)) =
          ∑ f ∈ H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone),
            rest.inv.edgeOrbitCost C_E (some f) := by
        refine Finset.sum_congr ?_ fun f _ ↦ ?_
        · ext f; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.edgeOrbitCost_append]
      rw [hVF, hVB, hEF, hEB, EditOp.cost_delVertex, zero_add]
      exact ih
    | insVertex u =>
      have hins : u ∉ G.vertices := (EditOp.isLegal_insVertex_iff u G).mp h
      have hG'v : G'.vertices = insert u G.vertices := by
        ext x; exact (EditOp.mem_vertices_apply_insVertex h).trans Finset.mem_insert.symm
      have hG'e : G'.edges = G.edges := EditOp.edges_apply_insVertex h
      have hVF :
          (∑ x ∈ G'.vertices, rest.vertexOrbitCost C_V (some x)) =
          rest.vertexOrbitCost C_V (some u) +
          ∑ x ∈ G.vertices,
            (EditPath.cons (.insVertex u) h rest).vertexOrbitCost C_V (some x) := by
        rw [hG'v, Finset.sum_insert hins]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ by simp
      let S_old := H.vertices.filter (fun v ↦ (rest.inv.vertexEnd (some v)).isNone)
      let S_new := H.vertices.filter (fun v ↦ rest.inv.vertexEnd (some v) = some u)
      have hVB_set :
          H.vertices.filter
            (fun v ↦ ((EditPath.cons (.insVertex u) h rest).inv.vertexEnd (some v)).isNone) =
          S_old ∪ S_new := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union, S_old, S_new, EditPath.inv,
          EditPath.vertexEnd_append, EditPath.vertexEnd_cons, EditPath.vertexEnd_cast,
          EditPath.vertexEnd_nil, EditOp.inv_insVertex]
        constructor
        · rintro ⟨hv, hnone⟩
          cases hri : rest.inv.vertexEnd (some v) with
          | none => exact Or.inl ⟨hv, by simp⟩
          | some w =>
            rw [hri, EditOp.trackVertex_delVertex] at hnone
            split_ifs at hnone with hwu
            · exact Or.inr ⟨hv, hwu ▸ rfl⟩
            · simp at hnone
        · rintro (⟨hv, hnone⟩ | ⟨hv, hwu⟩)
          · rw [Option.isNone_iff_eq_none.mp hnone]
            exact ⟨hv, by simp⟩
          · rw [hwu, EditOp.trackVertex_delVertex]
            exact ⟨hv, by simp⟩
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have h1 := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        rw [h1] at h2
        exact absurd h2 (by simp)
      have hVB_new_le :
          ∑ v ∈ S_new,
            (EditPath.cons (.insVertex u) h rest).inv.vertexOrbitCost C_V (some v) ≤
            rest.vertexOrbitCost C_V (some u) := by
        by_cases hne : S_new.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hne
          have hcard : S_new = {v₀} := by
            ext v
            simp only [Finset.mem_singleton]
            constructor
            · intro hv
              have huG' : u ∈ G'.vertices := by rw [hG'v]; exact Finset.mem_insert_self u _
              have h1 := (rest.vertexEnd_inv_iff huG' (Finset.mem_filter.mp hv).1).mpr
                (Finset.mem_filter.mp hv).2
              have h2 := (rest.vertexEnd_inv_iff huG' (Finset.mem_filter.mp hv₀).1).mpr
                (Finset.mem_filter.mp hv₀).2
              exact Option.some.inj (h1.symm.trans h2)
            · rintro rfl; exact hv₀
          rw [hcard, Finset.sum_singleton]
          have hv₀H := (Finset.mem_filter.mp hv₀).1
          have hri := (Finset.mem_filter.mp hv₀).2
          have huG' : u ∈ G'.vertices := by rw [hG'v]; exact Finset.mem_insert_self u _
          have hfwd := (rest.vertexEnd_inv_iff huG' hv₀H).mpr hri
          simp only [EditPath.inv, EditPath.vertexOrbitCost_append, EditPath.vertexOrbitCost_cons,
            EditPath.vertexOrbitCost_cast, EditPath.vertexOrbitCost_nil, add_zero, hri,
            EditOp.inv_insVertex, EditOp.trackVertex_delVertex, ite_true, optDist_none_left,
            mul_zero]
          exact (rest.vertexOrbitCost_inv_eq C_V huG' hfwd).le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact rest.vertexOrbitCost_nonneg hCV _
      have hVB_old :
          ∑ v ∈ S_old, (EditPath.cons (.insVertex u) h rest).inv.vertexOrbitCost C_V (some v) =
          ∑ v ∈ S_old, rest.inv.vertexOrbitCost C_V (some v) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hv).2
        simp [EditPath.inv, EditPath.vertexOrbitCost_append, hnone]
      have hEF :
          ∑ e ∈ G.edges, (EditPath.cons (.insVertex u) h rest).edgeOrbitCost C_E (some e) =
          ∑ e ∈ G'.edges, rest.edgeOrbitCost C_E (some e) := by
        rw [hG'e]; refine Finset.sum_congr rfl fun e _ ↦ by simp
      have hEB :
          (∑ f ∈ H.edges.filter
              (fun f ↦ ((EditPath.cons (.insVertex u) h rest).inv.edgeEnd (some f)).isNone),
            (EditPath.cons (.insVertex u) h rest).inv.edgeOrbitCost C_E (some f)) =
          ∑ f ∈ H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone),
            rest.inv.edgeOrbitCost C_E (some f) := by
        refine Finset.sum_congr ?_ fun f _ ↦ ?_
        · ext f; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.edgeOrbitCost_append]
      rw [hVB_set, Finset.sum_union hdisj, hVB_old, hEF, hEB, EditOp.cost_insVertex, zero_add]
      linarith
    | delEdge e =>
      have hde : e ∈ G.edges := (EditOp.isLegal_delEdge_iff e G).mp h
      have hG'v : G'.vertices = G.vertices := EditOp.vertices_apply_delEdge h
      have hG'e : G'.edges = G.edges.erase e := by
        ext x; exact (EditOp.mem_edges_apply_delEdge h).trans Finset.mem_erase.symm
      have hVF :
          ∑ x ∈ G.vertices, (EditPath.cons (.delEdge e) h rest).vertexOrbitCost C_V (some x) =
          ∑ x ∈ G'.vertices, rest.vertexOrbitCost C_V (some x) := by
        rw [hG'v]; refine Finset.sum_congr rfl fun x _ ↦ by simp
      have hVB :
          (∑ v ∈ H.vertices.filter
              (fun v ↦ ((EditPath.cons (.delEdge e) h rest).inv.vertexEnd (some v)).isNone),
            (EditPath.cons (.delEdge e) h rest).inv.vertexOrbitCost C_V (some v)) =
          ∑ v ∈ H.vertices.filter (fun v ↦ (rest.inv.vertexEnd (some v)).isNone),
            rest.inv.vertexOrbitCost C_V (some v) := by
        refine Finset.sum_congr ?_ fun v _ ↦ ?_
        · ext v; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.vertexOrbitCost_append]
      have hEF :
          ∑ x ∈ G.edges, (EditPath.cons (.delEdge e) h rest).edgeOrbitCost C_E (some x) =
          C_E * edgeLen e + ∑ x ∈ G'.edges, rest.edgeOrbitCost C_E (some x) := by
        rw [← Finset.add_sum_erase G.edges _ hde, ← hG'e]
        have he0 : (EditPath.cons (.delEdge e) h rest).edgeOrbitCost C_E (some e) =
            C_E * edgeLen e := by
          simp [EditOp.trackEdge_delEdge, abs_of_nonneg (edgeLen_nonneg e)]
        rw [he0]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxe : x ≠ e := (Finset.mem_erase.mp (hG'e ▸ hx)).1
        simp [EditOp.trackEdge_delEdge, hxe]
      have hEB :
          (∑ f ∈ H.edges.filter
              (fun f ↦ ((EditPath.cons (.delEdge e) h rest).inv.edgeEnd (some f)).isNone),
            (EditPath.cons (.delEdge e) h rest).inv.edgeOrbitCost C_E (some f)) =
          ∑ f ∈ H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone),
            rest.inv.edgeOrbitCost C_E (some f) := by
        refine Finset.sum_congr ?_ fun f _ ↦ ?_
        · ext f; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.edgeOrbitCost_append]
      rw [hVF, hVB, hEF, hEB, EditOp.cost_delEdge]
      linarith
    | addEdge e =>
      have hadd := (EditOp.isLegal_addEdge_iff e G).mp h
      have hG'v : G'.vertices = G.vertices := EditOp.vertices_apply_addEdge h
      have hG'e : G'.edges = insert e G.edges := by
        ext x; exact (EditOp.mem_edges_apply_addEdge h).trans Finset.mem_insert.symm
      have hVF :
          ∑ x ∈ G.vertices, (EditPath.cons (.addEdge e) h rest).vertexOrbitCost C_V (some x) =
          ∑ x ∈ G'.vertices, rest.vertexOrbitCost C_V (some x) := by
        rw [hG'v]; refine Finset.sum_congr rfl fun x _ ↦ by simp
      have hVB :
          (∑ v ∈ H.vertices.filter
              (fun v ↦ ((EditPath.cons (.addEdge e) h rest).inv.vertexEnd (some v)).isNone),
            (EditPath.cons (.addEdge e) h rest).inv.vertexOrbitCost C_V (some v)) =
          ∑ v ∈ H.vertices.filter (fun v ↦ (rest.inv.vertexEnd (some v)).isNone),
            rest.inv.vertexOrbitCost C_V (some v) := by
        refine Finset.sum_congr ?_ fun v _ ↦ ?_
        · ext v; simp [EditPath.inv]
        · simp [EditPath.inv, EditPath.vertexOrbitCost_append]
      have hEF :
          (∑ x ∈ G'.edges, rest.edgeOrbitCost C_E (some x)) =
          rest.edgeOrbitCost C_E (some e) +
          ∑ x ∈ G.edges, (EditPath.cons (.addEdge e) h rest).edgeOrbitCost C_E (some x) := by
        rw [hG'e, Finset.sum_insert hadd.2.2]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ by simp
      let S_old := H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone)
      let S_new := H.edges.filter (fun f ↦ rest.inv.edgeEnd (some f) = some e)
      have hEB_set :
          H.edges.filter
            (fun f ↦ ((EditPath.cons (.addEdge e) h rest).inv.edgeEnd (some f)).isNone) =
          S_old ∪ S_new := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_union, S_old, S_new, EditPath.inv,
          EditPath.edgeEnd_append, EditPath.edgeEnd_cons, EditPath.edgeEnd_cast,
          EditPath.edgeEnd_nil, EditOp.inv_addEdge]
        constructor
        · rintro ⟨hf, hnone⟩
          cases hri : rest.inv.edgeEnd (some f) with
          | none => exact Or.inl ⟨hf, by simp⟩
          | some x =>
            rw [hri, EditOp.trackEdge_delEdge] at hnone
            split_ifs at hnone with hxe
            · exact Or.inr ⟨hf, hxe ▸ rfl⟩
            · simp at hnone
        · rintro (⟨hf, hnone⟩ | ⟨hf, hxe⟩)
          · rw [Option.isNone_iff_eq_none.mp hnone]
            exact ⟨hf, by simp⟩
          · rw [hxe, EditOp.trackEdge_delEdge]
            exact ⟨hf, by simp⟩
      have hdisj : Disjoint S_old S_new := by
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        have h1 := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        rw [h1] at h2
        exact absurd h2 (by simp)
      have hEB_new_le :
          ∑ f ∈ S_new, (EditPath.cons (.addEdge e) h rest).inv.edgeOrbitCost C_E (some f) ≤
            rest.edgeOrbitCost C_E (some e) + C_E * edgeLen e := by
        by_cases hne : S_new.Nonempty
        · obtain ⟨f₀, hf₀⟩ := hne
          have hcard : S_new = {f₀} := by
            ext f
            simp only [Finset.mem_singleton]
            constructor
            · intro hf
              have heG' : e ∈ G'.edges := by rw [hG'e]; exact Finset.mem_insert_self e _
              have h1 := (rest.edgeEnd_inv_iff heG' (Finset.mem_filter.mp hf).1).mpr
                (Finset.mem_filter.mp hf).2
              have h2 := (rest.edgeEnd_inv_iff heG' (Finset.mem_filter.mp hf₀).1).mpr
                (Finset.mem_filter.mp hf₀).2
              exact Option.some.inj (h1.symm.trans h2)
            · rintro rfl; exact hf₀
          rw [hcard, Finset.sum_singleton]
          have hf₀H := (Finset.mem_filter.mp hf₀).1
          have hri := (Finset.mem_filter.mp hf₀).2
          have heG' : e ∈ G'.edges := by rw [hG'e]; exact Finset.mem_insert_self e _
          have hfwd := (rest.edgeEnd_inv_iff heG' hf₀H).mpr hri
          simp only [EditPath.inv, EditPath.edgeOrbitCost_append, EditPath.edgeOrbitCost_cons,
            EditPath.edgeOrbitCost_cast, EditPath.edgeOrbitCost_nil, add_zero, hri,
            EditOp.inv_addEdge, EditOp.trackEdge_delEdge, ite_true, optEdgeLen_none,
            optEdgeLen_some, zero_sub, abs_neg, abs_of_nonneg (edgeLen_nonneg e)]
          rw [rest.edgeOrbitCost_inv_eq C_E heG' hfwd]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact add_nonneg (rest.edgeOrbitCost_nonneg hCE _) (mul_nonneg hCE (edgeLen_nonneg e))
      have hEB_old :
          ∑ f ∈ S_old, (EditPath.cons (.addEdge e) h rest).inv.edgeOrbitCost C_E (some f) =
          ∑ f ∈ S_old, rest.inv.edgeOrbitCost C_E (some f) := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hf).2
        simp [EditPath.inv, EditPath.edgeOrbitCost_append, hnone]
      rw [hVF, hVB, hEB_set, Finset.sum_union hdisj, hEB_old, EditOp.cost_addEdge]
      linarith
    | translate u v =>
      have htr := (EditOp.isLegal_translate_iff u v G).mp h
      have hG'v : G'.vertices = G.vertices.image (replacePt u v) := by
        ext x; exact (EditOp.mem_vertices_apply_translate h).trans Finset.mem_image.symm
      have hG'e : G'.edges = G.edges.image (replaceInEdge u v) := by
        ext x; exact (EditOp.mem_edges_apply_translate h).trans Finset.mem_image.symm
      have hinjV : Set.InjOn (replacePt u v) G.vertices := replacePt_injOn htr.2
      have hinjE : Set.InjOn (replaceInEdge u v) G.edges := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 : v ∉ e₁ ∨ v = u := by
          rcases htr.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e₁ he₁ v h')
          · exact Or.inr hvu
        have h2 : v ∉ e₂ ∨ v = u := by
          rcases htr.2 with hv | hvu
          · exact Or.inl fun h' ↦ hv (G.edges_mem_vertices e₂ he₂ v h')
          · exact Or.inr hvu
        calc e₁ = replaceInEdge v u (replaceInEdge u v e₁) := (replaceInEdge_inv h1).symm
          _ = replaceInEdge v u (replaceInEdge u v e₂) := congrArg (replaceInEdge v u) heq
          _ = e₂ := replaceInEdge_inv h2
      have hVF :
          ∑ x ∈ G.vertices,
            (EditPath.cons (.translate u v) h rest).vertexOrbitCost C_V (some x) =
          C_V * dist u v + ∑ x' ∈ G'.vertices, rest.vertexOrbitCost C_V (some x') := by
        rw [hG'v, Finset.sum_image hinjV]
        simp only [EditPath.vertexOrbitCost_cons, EditOp.trackVertex_translate, optDist_some_some]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.add_sum_erase G.vertices _ htr.1, replacePt_self, dist_comm v u]
        have hrest0 : ∑ x ∈ G.vertices.erase u, C_V * dist (replacePt u v x) x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [replacePt_of_ne (Finset.mem_erase.mp hx).1, dist_self, mul_zero]
        rw [hrest0, add_zero]
      have hVB :
          (∑ w ∈ H.vertices.filter
              (fun w ↦ ((EditPath.cons (.translate u v) h rest).inv.vertexEnd (some w)).isNone),
            (EditPath.cons (.translate u v) h rest).inv.vertexOrbitCost C_V (some w)) =
          ∑ w ∈ H.vertices.filter (fun w ↦ (rest.inv.vertexEnd (some w)).isNone),
            rest.inv.vertexOrbitCost C_V (some w) := by
        have hset :
            H.vertices.filter
              (fun w ↦ ((EditPath.cons (.translate u v) h rest).inv.vertexEnd (some w)).isNone) =
            H.vertices.filter (fun w ↦ (rest.inv.vertexEnd (some w)).isNone) := by
          ext w
          simp only [Finset.mem_filter, EditPath.inv, EditPath.vertexEnd_append,
            EditPath.vertexEnd_cons, EditPath.vertexEnd_cast, EditPath.vertexEnd_nil,
            EditOp.inv_translate]
          cases rest.inv.vertexEnd (some w) <;> simp
        rw [hset]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hw).2
        simp [EditPath.inv, EditPath.vertexOrbitCost_append, hnone]
      have hEF :
          ∑ e ∈ G.edges, (EditPath.cons (.translate u v) h rest).edgeOrbitCost C_E (some e) =
          (∑ e ∈ G.incidentEdges u, C_E * |edgeLen e - edgeLen (replaceInEdge u v e)|) +
          ∑ e' ∈ G'.edges, rest.edgeOrbitCost C_E (some e') := by
        rw [hG'e, Finset.sum_image hinjE]
        simp only [EditPath.edgeOrbitCost_cons, EditOp.trackEdge_translate, optEdgeLen_some]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ u ∈ e)]
        have hrest0 : ∑ e ∈ G.edges with u ∉ e,
            C_E * |edgeLen (replaceInEdge u v e) - edgeLen e| = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            rw [replaceInEdge_of_not_mem (Finset.mem_filter.mp he).2, sub_self, abs_zero, mul_zero]
        rw [hrest0, add_zero]
        refine Finset.sum_congr ?_ fun e _ ↦ by rw [abs_sub_comm]
        ext e; simp [EmbeddedGraph.mem_incidentEdges]
      have hEB :
          (∑ f ∈ H.edges.filter
              (fun f ↦ ((EditPath.cons (.translate u v) h rest).inv.edgeEnd (some f)).isNone),
            (EditPath.cons (.translate u v) h rest).inv.edgeOrbitCost C_E (some f)) =
          ∑ f ∈ H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone),
            rest.inv.edgeOrbitCost C_E (some f) := by
        have hset :
            H.edges.filter
              (fun f ↦ ((EditPath.cons (.translate u v) h rest).inv.edgeEnd (some f)).isNone) =
            H.edges.filter (fun f ↦ (rest.inv.edgeEnd (some f)).isNone) := by
          ext f
          simp only [Finset.mem_filter, EditPath.inv, EditPath.edgeEnd_append,
            EditPath.edgeEnd_cons, EditPath.edgeEnd_cast, EditPath.edgeEnd_nil,
            EditOp.inv_translate]
          cases rest.inv.edgeEnd (some f) <;> simp
        rw [hset]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hf).2
        simp [EditPath.inv, EditPath.edgeOrbitCost_append, hnone]
      rw [hVF, hVB, hEF, hEB, EditOp.cost_translate]
      linarith

/-- **Lemma 3** (`lem:part-1`, `eqn:split-1`, `main.tex:454-462`):
lower bound on `Cost(P)` for any edit path `P ∈ 𝒫(G, H)` in terms of endpoint vertex
displacements, surviving edge length differences, and deleted/inserted edge lengths. -/
theorem editPath_cost_ge_lower_bound {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph d} (P : EditPath G H) :
    (∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
        C_V * optDist (some u) (P.vertexEnd (some u))) +
    (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
        C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))|) +
    (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
        C_E * edgeLen e) +
    (∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        C_E * edgeLen f)
    ≤ P.cost C_V C_E := by
  have hsplit := editPath_cost_ge_orbit_sum hCV hCE P
  have h1 :
      ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
        C_V * optDist (some u) (P.vertexEnd (some u)) ≤
      ∑ u ∈ G.vertices, P.vertexOrbitCost C_V (some u) := by
    calc ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
            C_V * optDist (some u) (P.vertexEnd (some u))
        ≤ ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
            P.vertexOrbitCost C_V (some u) :=
          Finset.sum_le_sum fun u _ ↦ vertexOrbitCost_ge hCV P (some u)
      _ ≤ ∑ u ∈ G.vertices, P.vertexOrbitCost C_V (some u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ ↦ P.vertexOrbitCost_nonneg hCV _
  have h23 :
      (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
          C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))|) +
      (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
          C_E * edgeLen e) ≤
      ∑ e ∈ G.edges, P.edgeOrbitCost C_E (some e) := by
    have hpart :
        (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
            P.edgeOrbitCost C_E (some e)) +
        (∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
            P.edgeOrbitCost C_E (some e)) =
        ∑ e ∈ G.edges, P.edgeOrbitCost C_E (some e) := by
      have heq : G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone) =
          G.edges.filter (fun e ↦ ¬(P.edgeEnd (some e)).isSome = true) := by
        ext e; simp
      rw [heq]
      exact Finset.sum_filter_add_sum_filter_not G.edges _ _
    rw [← hpart]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun e _ ↦ ?_
      simpa only [optEdgeLen_some] using edgeOrbitCost_ge hCE P (some e)
    · refine Finset.sum_le_sum fun e he ↦ ?_
      exact edgeOrbitCost_ge_of_deleted hCE
        (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp he).2)
  have h4 :
      ∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        C_E * edgeLen f ≤
      ∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        P.inv.edgeOrbitCost C_E (some f) := by
    refine Finset.sum_le_sum fun f hf ↦ ?_
    exact edgeOrbitCost_ge_of_deleted hCE (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hf).2)
  have hvb_nn : 0 ≤ ∑ v ∈ H.vertices.filter (fun v ↦ (P.inv.vertexEnd (some v)).isNone),
      P.inv.vertexOrbitCost C_V (some v) :=
    Finset.sum_nonneg fun v _ ↦ P.inv.vertexOrbitCost_nonneg hCV _
  linarith

/-! ### Metric properties of GED (Proposition 1) -/

/-- GED from a geometric graph to itself is zero. -/
theorem ged_self {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G : GeometricGraph d) : ged C_V C_E G G = 0 := by
  apply le_antisymm
  · calc ged C_V C_E G G ≤ (EditPath.nil G.toEmbeddedGraph).cost C_V C_E :=
          ged_le_cost hCV hCE _
      _ = 0 := EditPath.cost_nil C_V C_E G.toEmbeddedGraph
  · exact ged_nonneg hCV hCE G G

/-- GED is symmetric (`prop:ged-metric`, `main.tex:504-512`). -/
theorem ged_symm {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) : ged C_V C_E G H = ged C_V C_E H G := by
  have hle : ∀ (A B : GeometricGraph d), ged C_V C_E A B ≤ ged C_V C_E B A := by
    intro A B
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨P, hP⟩ := exists_editPath_cost_lt (C_V := C_V) (C_E := C_E) B A hε
    calc ged C_V C_E A B ≤ P.inv.cost C_V C_E := ged_le_cost hCV hCE P.inv
      _ = P.cost C_V C_E := P.cost_inv C_V C_E
      _ ≤ ged C_V C_E B A + ε := hP.le
  exact le_antisymm (hle G H) (hle H G)

/-- Triangle inequality for GED (`prop:ged-metric`, `main.tex:514-530`). -/
theorem ged_triangle {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H I : GeometricGraph d) :
    ged C_V C_E G I ≤ ged C_V C_E G H + ged C_V C_E H I := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P₁, hP₁⟩ := exists_editPath_cost_lt (C_V := C_V) (C_E := C_E) G H (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := exists_editPath_cost_lt (C_V := C_V) (C_E := C_E) H I (half_pos hε)
  calc ged C_V C_E G I ≤ (P₁.append P₂).cost C_V C_E := ged_le_cost hCV hCE (P₁.append P₂)
    _ = P₁.cost C_V C_E + P₂.cost C_V C_E := P₁.cost_append C_V C_E P₂
    _ ≤ (ged C_V C_E G H + ε / 2) + (ged C_V C_E H I + ε / 2) := add_le_add hP₁.le hP₂.le
    _ = ged C_V C_E G H + ged C_V C_E H I + ε := by ring

/-- Separability of GED on `𝒢₀(ℝ^d)` (`prop:ged-metric`, `main.tex:473-502`):
if `GED(G, H) = 0` for graphs without isolated vertices and `C_V, C_E > 0`, then `G = H`. -/
theorem ged_eq_zero_iff {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (G H : GeometricGraphNoIsolated d) :
    ged C_V C_E G.toGeometricGraph H.toGeometricGraph = 0 ↔ G = H := by
  classical
  constructor
  · intro hzero
    let S_E : Finset ℝ := (G.edges ∪ H.edges).image (fun e ↦ C_E * edgeLen e)
    let S_V : Finset ℝ :=
      ((G.vertices ×ˢ H.vertices).filter (fun p ↦ p.1 ≠ p.2)).image
        (fun p ↦ C_V * dist p.1 p.2)
    let S : Finset ℝ := insert 1 (S_E ∪ S_V)
    have hSne : S.Nonempty := Finset.insert_nonempty 1 _
    let ξ : ℝ := S.min' hSne
    have hξ_pos : 0 < ξ := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact one_pos
      · rcases Finset.mem_union.mp hr with hr | hr
        · rcases Finset.mem_image.mp hr with ⟨e, he, rfl⟩
          rcases Finset.mem_union.mp he with heG | heH
          · exact mul_pos hCE (edgeLen_pos_iff.mpr (G.loopless e heG))
          · exact mul_pos hCE (edgeLen_pos_iff.mpr (H.loopless e heH))
        · rcases Finset.mem_image.mp hr with ⟨⟨u, v⟩, huv, rfl⟩
          exact mul_pos hCV (dist_pos.mpr (Finset.mem_filter.mp huv).2)
    obtain ⟨P, hP⟩ := exists_editPath_cost_lt (C_V := C_V) (C_E := C_E)
      G.toGeometricGraph H.toGeometricGraph hξ_pos
    rw [hzero, zero_add] at hP
    have hlb := editPath_cost_ge_lower_bound hCV.le hCE.le P
    have hV_nn : 0 ≤ ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
        C_V * optDist (some u) (P.vertexEnd (some u)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV.le (optDist_nonneg _ _)
    have hET_nn : 0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
        C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCE.le (abs_nonneg _)
    have hED_nn : 0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
        C_E * edgeLen e :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg hCE.le (edgeLen_nonneg e)
    have hEI_nn : 0 ≤ ∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        C_E * edgeLen f :=
      Finset.sum_nonneg fun f _ ↦ mul_nonneg hCE.le (edgeLen_nonneg f)
    have hG_edges : ∀ e ∈ G.edges, ∃ f, P.edgeEnd (some e) = some f := by
      intro e he
      cases hpe : P.edgeEnd (some e) with
      | some f => exact ⟨f, rfl⟩
      | none =>
        exfalso
        have hmem : e ∈ G.edges.filter (fun e' ↦ (P.edgeEnd (some e')).isNone) :=
          Finset.mem_filter.mpr ⟨he, by simp [hpe]⟩
        have hle_sum : C_E * edgeLen e ≤
            ∑ e' ∈ G.edges.filter (fun e' ↦ (P.edgeEnd (some e')).isNone), C_E * edgeLen e' :=
          Finset.single_le_sum (fun e' _ ↦ mul_nonneg hCE.le (edgeLen_nonneg e')) hmem
        have hξ_le : ξ ≤ C_E * edgeLen e := Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨e, Finset.mem_union_left _ he, rfl⟩)))
        linarith
    have hH_edges : ∀ f ∈ H.edges, ∃ e, P.inv.edgeEnd (some f) = some e := by
      intro f hf
      cases hpf : P.inv.edgeEnd (some f) with
      | some e => exact ⟨e, rfl⟩
      | none =>
        exfalso
        have hmem : f ∈ H.edges.filter (fun f' ↦ (P.inv.edgeEnd (some f')).isNone) :=
          Finset.mem_filter.mpr ⟨hf, by simp [hpf]⟩
        have hle_sum : C_E * edgeLen f ≤
            ∑ f' ∈ H.edges.filter (fun f' ↦ (P.inv.edgeEnd (some f')).isNone),
              C_E * edgeLen f' :=
          Finset.single_le_sum (fun f' _ ↦ mul_nonneg hCE.le (edgeLen_nonneg f')) hmem
        have hξ_le : ξ ≤ C_E * edgeLen f := Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨f, Finset.mem_union_right _ hf, rfl⟩)))
        linarith
    have hfixG : ∀ u ∈ G.vertices, P.vertexEnd (some u) = some u := by
      intro u hu
      obtain ⟨e, he, hue⟩ := G.noIsolated u hu
      obtain ⟨f, hpe⟩ := hG_edges e he
      have hu_surv : ∃ v, P.vertexEnd (some u) = some v := by
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨a', b', ha', hb', _⟩ := P.edgeEnd_eq_some_endpoints he hpe
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨a', ha'⟩
          · exact ⟨b', hb'⟩
      obtain ⟨v, hpu⟩ := hu_surv
      have hvH : v ∈ H.vertices := P.mem_vertices_of_vertexEnd_eq_some hu hpu
      by_cases huv : u = v
      · rwa [← huv] at hpu
      · exfalso
        have hmem : u ∈ G.vertices.filter (fun u' ↦ (P.vertexEnd (some u')).isSome) :=
          Finset.mem_filter.mpr ⟨hu, by simp [hpu]⟩
        have hle_sum : C_V * dist u v ≤
            ∑ u' ∈ G.vertices.filter (fun u' ↦ (P.vertexEnd (some u')).isSome),
              C_V * optDist (some u') (P.vertexEnd (some u')) := by
          have := Finset.single_le_sum
            (f := fun u' ↦ C_V * optDist (some u') (P.vertexEnd (some u')))
            (fun u' _ ↦ mul_nonneg hCV.le (optDist_nonneg _ _)) hmem
          simpa [hpu] using this
        have hξ_le : ξ ≤ C_V * dist u v := Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(u, v),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvH⟩, huv⟩, rfl⟩)))
        linarith
    have hEeq : G.edges = H.edges := by
      ext e
      constructor
      · intro he
        obtain ⟨f, hpe⟩ := hG_edges e he
        have hfH := P.mem_edges_of_edgeEnd_eq_some he hpe
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨a', b', ha', hb', rfl⟩ := P.edgeEnd_eq_some_endpoints he hpe
          have ha := hfixG a (G.edges_mem_vertices _ he a (by simp))
          have hb := hfixG b (G.edges_mem_vertices _ he b (by simp))
          rw [Option.some.inj (ha.symm.trans ha'), Option.some.inj (hb.symm.trans hb')]
          exact hfH
      · intro hf
        obtain ⟨e₀, hpf⟩ := hH_edges e hf
        have he₀G := P.inv.mem_edges_of_edgeEnd_eq_some hf hpf
        have hfwd := (P.edgeEnd_inv_iff he₀G hf).mpr hpf
        induction e₀ using Sym2.ind with
        | _ a b =>
          obtain ⟨a', b', ha', hb', heq⟩ := P.edgeEnd_eq_some_endpoints he₀G hfwd
          have ha := hfixG a (G.edges_mem_vertices _ he₀G a (by simp))
          have hb := hfixG b (G.edges_mem_vertices _ he₀G b (by simp))
          have hea : e = s(a, b) := by
            rw [heq, ← Option.some.inj (ha.symm.trans ha'),
              ← Option.some.inj (hb.symm.trans hb')]
          rwa [hea]
    ext x
    · constructor
      · intro hx
        obtain ⟨e, he, hxe⟩ := G.noIsolated x hx
        exact H.edges_mem_vertices e (hEeq ▸ he) x hxe
      · intro hx
        obtain ⟨e, he, hxe⟩ := H.noIsolated x hx
        exact G.edges_mem_vertices e (hEeq.symm ▸ he) x hxe
    · simp [hEeq]
  · rintro rfl
    exact ged_self hCV.le hCE.le G.toGeometricGraph

/-- **Proposition 1 (`GED` is a Metric)** (`prop:ged-metric`, `main.tex:464-531`):
for positive `C_V, C_E > 0`, `ged C_V C_E` defines a `MetricSpace` on `𝒢₀(ℝ^d)`. -/
@[instance_reducible]
noncomputable def gedMetricSpace {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E) :
    MetricSpace (GeometricGraphNoIsolated d) where
  dist G H := ged C_V C_E G.toGeometricGraph H.toGeometricGraph
  dist_self G := ged_self hCV.le hCE.le G.toGeometricGraph
  dist_comm G H := ged_symm hCV.le hCE.le G.toGeometricGraph H.toGeometricGraph
  dist_triangle G H I :=
    ged_triangle hCV.le hCE.le G.toGeometricGraph H.toGeometricGraph I.toGeometricGraph
  eq_of_dist_eq_zero {G H} h := (ged_eq_zero_iff hCV hCE G H).mp h

end Papers.arxiv_2209_12869
