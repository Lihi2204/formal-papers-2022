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

public import Papers.arxiv_2209_12869.GED
public import Papers.arxiv_2209_12869.GGD
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unattainability of GED and Tight Separation from GGD

This module formalizes the unattainability example in Section 2.1 (`fig:wiggle`, `main.tex:238-311`)
and Proposition 4 in Section 2.3 (`prop:tight`, `main.tex:742-806`) of Sushovan Majhi and Carola
Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`):

- **Wiggle example (`fig:wiggle`, `main.tex:238-311`)**: `wiggle_ggd_eq`, `wiggle_ged_eq`, and
  `wiggle_ged_not_attained` showing two single-edge graphs in `ℝ²` whose `GED = GGD = 2 C_V` (for
  `C_E > C_V > 0`) is not attained by any finite edit path.
- **Proposition 4 (`prop:tight`, `main.tex:742-806`)**: `exists_graphs_ggd_and_ged_eq`, showing that
  for every `D > 0` there exist `G, H ∈ 𝒢(ℝ)` with `GGD(G, H) = D` and
  `GED(G, H) = (1 + C_E / C_V) D > GGD(G, H)`.
-/

public section

namespace Papers.arxiv_2209_12869

/-! ### Helper constructors for 1D/2D points and single-edge graphs -/

/-- A point `x ∈ ℝ` embedded in `Point 1`. -/
noncomputable def pt1 (x : ℝ) : Point 1 := EuclideanSpace.single 0 x

/-- Coordinate 0 of `pt1 x` is `x`. -/
@[simp]
theorem pt1_apply (x : ℝ) : pt1 x 0 = x := by
  simp [pt1]

/-- `pt1` is injective. -/
theorem pt1_injective : Function.Injective pt1 := by
  intro x y h
  have := congrArg (fun p : Point 1 ↦ p 0) h
  simpa using this

/-- Distance between two points in `Point 1`. -/
@[simp]
theorem dist_pt1 (x y : ℝ) : dist (pt1 x) (pt1 y) = |x - y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  simp [pt1, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- A point `(x, y) ∈ ℝ²` embedded in `Point 2`. -/
noncomputable def pt2 (x y : ℝ) : Point 2 :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

/-- Coordinate 0 of `pt2 x y` is `x`. -/
@[simp]
theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by
  simp [pt2]

/-- Coordinate 1 of `pt2 x y` is `y`. -/
@[simp]
theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by
  simp [pt2]

/-- Distance between two points in `Point 2`. -/
theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Construct a single-edge geometric graph on two distinct points `a ≠ b` in `ℝ^d`. -/
noncomputable def singleEdgeGraph {d : ℕ} {a b : Point d} (hab : a ≠ b) : GeometricGraph d := by
  classical
  exact
    { vertices := {a, b}
      edges := {s(a, b)}
      loopless := by
        intro e he
        rcases Finset.mem_singleton.mp he with rfl
        simp [Sym2.mk_isDiag_iff, hab]
      edges_mem_vertices := by
        intro e he v hv
        rcases Finset.mem_singleton.mp he with rfl
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      noncrossing := by
        intro e₁ he₁ e₂ he₂ hne
        have h12 := (Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm
        exact absurd h12 hne }

/-- Vertices of `singleEdgeGraph`. -/
theorem singleEdgeGraph_vertices {d : ℕ} {a b : Point d} (hab : a ≠ b) :
    (singleEdgeGraph hab).vertices = by classical exact {a, b} := by rfl

/-- Edges of `singleEdgeGraph`. -/
theorem singleEdgeGraph_edges {d : ℕ} {a b : Point d} (hab : a ≠ b) :
    (singleEdgeGraph hab).edges = {s(a, b)} := by rfl

/-! ### Wiggle example: GED need not be attained by a finite edit path (`fig:wiggle`) -/

private theorem wiggle_ne_horiz (y : ℝ) : pt2 0 y ≠ pt2 1 y := by
  intro h
  have := congrArg (fun p : Point 2 ↦ p 0) h
  simp at this

/-- Lower horizontal unit edge `G` in `fig:wiggle` (`main.tex:240-252`). -/
noncomputable def wiggleG : GeometricGraph 2 := singleEdgeGraph (wiggle_ne_horiz 0)

/-- Upper horizontal unit edge `H` in `fig:wiggle` (`main.tex:240-254`). -/
noncomputable def wiggleH : GeometricGraph 2 := singleEdgeGraph (wiggle_ne_horiz 1)

/-- One alternating step raising a horizontal unit segment from height `a` to height `b > a`. -/
private noncomputable def wiggleStep (a b : ℝ) (hab : a < b) :
    EditPath (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph
      (singleEdgeGraph (wiggle_ne_horiz b)).toEmbeddedGraph := by
  classical
  have h1 : (EditOp.translate (pt2 0 a) (pt2 0 b)).IsLegal
      (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph := by
    rw [EditOp.isLegal_translate_iff]
    refine ⟨by simp [singleEdgeGraph_vertices], Or.inl ?_⟩
    simp only [singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have h' := congrArg (fun p : Point 2 ↦ p 1) h <;> simp at h' <;>
      linarith
  let G1 := (EditOp.translate (pt2 0 a) (pt2 0 b)).apply
    (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph h1
  have hG1v : G1.vertices = {pt2 0 b, pt2 1 a} := by
    ext x
    rw [EditOp.mem_vertices_apply_translate h1]
    simp only [singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl (replacePt_self _ _)
      · exact Or.inr (replacePt_of_ne (wiggle_ne_horiz a).symm)
    · rintro (rfl | rfl)
      · exact ⟨pt2 0 a, Or.inl rfl, replacePt_self _ _⟩
      · exact ⟨pt2 1 a, Or.inr rfl, replacePt_of_ne (wiggle_ne_horiz a).symm⟩
  have h2 : (EditOp.translate (pt2 1 a) (pt2 1 b)).IsLegal G1 := by
    rw [EditOp.isLegal_translate_iff, hG1v]
    refine ⟨by simp, Or.inl ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h; have h' := congrArg (fun p : Point 2 ↦ p 0) h; simp at h'
    · intro h; have h' := congrArg (fun p : Point 2 ↦ p 1) h; simp at h'; linarith
  have hG2 : (EditOp.translate (pt2 1 a) (pt2 1 b)).apply G1 h2 =
      (singleEdgeGraph (wiggle_ne_horiz b)).toEmbeddedGraph := by
    have hne01 : pt2 0 b ≠ pt2 1 a := by
      intro h; have h' := congrArg (fun p : Point 2 ↦ p 0) h; simp at h'
    ext x
    · rw [EditOp.mem_vertices_apply_translate h2, hG1v]
      simp only [singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl (replacePt_of_ne hne01)
        · exact Or.inr (replacePt_self _ _)
      · rintro (rfl | rfl)
        · exact ⟨pt2 0 b, Or.inl rfl, replacePt_of_ne hne01⟩
        · exact ⟨pt2 1 a, Or.inr rfl, replacePt_self _ _⟩
    · rw [EditOp.mem_edges_apply_translate h2]
      have hG1e : G1.edges = {s(pt2 0 b, pt2 1 a)} := by
        ext e
        rw [EditOp.mem_edges_apply_translate h1]
        simp only [singleEdgeGraph_edges, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl, rfl⟩
          rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne (wiggle_ne_horiz a).symm]
        · rintro rfl
          exact ⟨s(pt2 0 a, pt2 1 a), rfl, by
            rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne (wiggle_ne_horiz a).symm]⟩
      rw [hG1e]
      simp only [singleEdgeGraph_edges, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, rfl⟩
        rw [replaceInEdge_mk, replacePt_of_ne hne01, replacePt_self]
      · rintro rfl
        exact ⟨s(pt2 0 b, pt2 1 a), rfl, by
          rw [replaceInEdge_mk, replacePt_of_ne hne01, replacePt_self]⟩
  exact EditPath.cons (.translate (pt2 0 a) (pt2 0 b)) h1
    (EditPath.cons (.translate (pt2 1 a) (pt2 1 b)) h2 ((EditPath.nil _).cast hG2))

private theorem wiggleStep_cost (C_V C_E a b : ℝ) (hab : a < b) :
    (wiggleStep a b hab).cost C_V C_E =
      2 * C_V * (b - a) + 2 * C_E * (Real.sqrt (1 + (b - a) ^ 2) - 1) := by
  classical
  unfold wiggleStep
  simp only [EditPath.cost_cons, EditPath.cost_cast, EditPath.cost_nil, add_zero,
    EditOp.cost_translate]
  have hinc1 :
      (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph.incidentEdges (pt2 0 a) =
        {s(pt2 0 a, pt2 1 a)} := by
    ext e
    simp only [EmbeddedGraph.mem_incidentEdges, singleEdgeGraph_edges, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro rfl; simp
  have h1_leg : (EditOp.translate (pt2 0 a) (pt2 0 b)).IsLegal
      (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph := by
    rw [EditOp.isLegal_translate_iff]
    refine ⟨by simp [singleEdgeGraph_vertices], Or.inl ?_⟩
    simp only [singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have h' := congrArg (fun p : Point 2 ↦ p 1) h <;> simp at h' <;>
      linarith
  have hG1e :
      ((EditOp.translate (pt2 0 a) (pt2 0 b)).apply
        (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph h1_leg).edges =
        {s(pt2 0 b, pt2 1 a)} := by
    ext e
    rw [EditOp.mem_edges_apply_translate h1_leg]
    simp only [singleEdgeGraph_edges, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne (wiggle_ne_horiz a).symm]
    · rintro rfl
      exact ⟨s(pt2 0 a, pt2 1 a), rfl, by
        rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne (wiggle_ne_horiz a).symm]⟩
  have hinc2 :
      ((EditOp.translate (pt2 0 a) (pt2 0 b)).apply
        (singleEdgeGraph (wiggle_ne_horiz a)).toEmbeddedGraph h1_leg).incidentEdges (pt2 1 a) =
        {s(pt2 0 b, pt2 1 a)} := by
    ext e
    simp only [EmbeddedGraph.mem_incidentEdges, hG1e, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; simp
  have hne01 : pt2 0 b ≠ pt2 1 a := by
    intro h; have h' := congrArg (fun p : Point 2 ↦ p 0) h; simp at h'
  rw [hinc1, hinc2, Finset.sum_singleton, Finset.sum_singleton, replaceInEdge_mk, replaceInEdge_mk,
    replacePt_self, replacePt_of_ne (wiggle_ne_horiz a).symm, replacePt_of_ne hne01, replacePt_self]
  simp only [edgeLen_mk, dist_pt2]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : Real.sqrt ((0 - 0) ^ 2 + (a - b) ^ 2) = b - a := by
    have : (0 - 0 : ℝ) ^ 2 + (a - b) ^ 2 = (b - a) ^ 2 := by ring
    rw [this, Real.sqrt_sq hba.le]
  have h2 : Real.sqrt ((1 - 1) ^ 2 + (a - b) ^ 2) = b - a := by
    have : (1 - 1 : ℝ) ^ 2 + (a - b) ^ 2 = (b - a) ^ 2 := by ring
    rw [this, Real.sqrt_sq hba.le]
  have h3 : Real.sqrt ((0 - 1) ^ 2 + (a - a) ^ 2) = 1 := by norm_num
  have h4 : Real.sqrt ((0 - 1) ^ 2 + (b - b) ^ 2) = 1 := by norm_num
  have h5 : Real.sqrt ((0 - 1) ^ 2 + (b - a) ^ 2) = Real.sqrt (1 + (b - a) ^ 2) := by
    congr 1; ring
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + (b - a) ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [h1, h2, h3, h4, h5, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

private noncomputable def wiggleChain (k : ℕ) (hk : 0 < k) : ∀ m : ℕ,
    EditPath (singleEdgeGraph (wiggle_ne_horiz 0)).toEmbeddedGraph
      (singleEdgeGraph (wiggle_ne_horiz ((m : ℝ) / k))).toEmbeddedGraph
  | 0 => (EditPath.nil _).cast (by simp)
  | m + 1 =>
      (wiggleChain k hk m).append
        (wiggleStep ((m : ℝ) / k) (((m + 1 : ℕ) : ℝ) / k) (by
          apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr hk)
          push_cast; linarith))

private theorem wiggleChain_cost (C_V C_E : ℝ) (k : ℕ) (hk : 0 < k) (m : ℕ) :
    (wiggleChain k hk m).cost C_V C_E =
      (m : ℝ) * (2 * C_V * (1 / (k : ℝ)) + 2 * C_E * (Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) - 1)) := by
  induction m with
  | zero => simp [wiggleChain]
  | succ m ih =>
    simp only [wiggleChain, EditPath.cost_append, ih, wiggleStep_cost]
    have hdiff : (((m + 1 : ℕ) : ℝ) / (k : ℝ)) - ((m : ℝ) / (k : ℝ)) = 1 / (k : ℝ) := by
      push_cast; ring
    rw [hdiff]
    push_cast
    ring

/-- Strict orbit bound for the wiggle example: any edit path moving a horizontal segment from
height `y₀` to height `y₁ ≠ y₀` without deleting the edge incurs strictly more cost than
`2 C_V |y₁ - y₀|`. -/
private theorem wiggle_strict_orbit_bound {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    {G H : EmbeddedGraph 2} (P : EditPath G H) {a b c d' : Point 2}
    (hab_e : s(a, b) ∈ G.edges) (hab_ne : a ≠ b) (hab_y : a 1 = b 1)
    (he : P.edgeEnd (some s(a, b)) = some s(c, d'))
    (ha : P.vertexEnd (some a) = some c) (hb : P.vertexEnd (some b) = some d')
    (hmove : c 1 ≠ a 1) :
    C_V * (|c 1 - a 1| + |d' 1 - b 1|) <
      P.vertexOrbitCost C_V (some a) + P.vertexOrbitCost C_V (some b) +
      P.edgeOrbitCost C_E (some s(a, b)) := by
  induction P generalizing a b with
  | nil _ =>
    rw [EditPath.vertexEnd_nil] at ha
    exact absurd (congrArg (fun p : Point 2 ↦ p 1) (Option.some.inj ha).symm) hmove
  | cons o h rest ih =>
    rename_i G₀ H₀
    rw [EditPath.vertexEnd_cons] at ha hb
    rw [EditPath.edgeEnd_cons] at he
    cases ht_a : o.trackVertex (some a) with
    | none => rw [ht_a, EditPath.vertexEnd_none] at ha; exact absurd ha (by simp)
    | some a' =>
      cases ht_b : o.trackVertex (some b) with
      | none => rw [ht_b, EditPath.vertexEnd_none] at hb; exact absurd hb (by simp)
      | some b' =>
        rw [ht_a] at ha; rw [ht_b] at hb
        have hstep_edge : o.trackEdge (some s(a, b)) = some s(a', b') := by
          cases o with
          | delVertex u =>
            have hdv := (EditOp.isLegal_delVertex_iff u G₀).mp h
            have hau : a ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
            have hbu : b ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
            rw [EditOp.trackVertex_delVertex] at ht_a ht_b
            classical simp only [hau, hbu, ↓reduceIte, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_delVertex]
          | insVertex u =>
            simp only [EditOp.trackVertex_insVertex, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_insVertex]
          | addEdge e₀ =>
            simp only [EditOp.trackVertex_addEdge, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_addEdge]
          | delEdge e₀ =>
            simp only [EditOp.trackVertex_delEdge, Option.some.injEq] at ht_a ht_b
            rw [EditOp.trackEdge_delEdge] at he ⊢
            classical
            split_ifs at he with hEq
            · rw [EditPath.edgeEnd_none] at he; exact absurd he (by simp)
            · rw [← ht_a, ← ht_b]; simp [hEq]
          | translate u v =>
            simp only [EditOp.trackVertex_translate, Option.some.injEq] at ht_a ht_b
            rw [EditOp.trackEdge_translate, replaceInEdge_mk, ht_a, ht_b]
        rw [hstep_edge] at he
        have hab_e' : s(a', b') ∈ (o.apply G₀ h).edges := by
          have : o.trackEdge (some s(a, b)) = some s(a', b') := hstep_edge
          cases o with
          | delVertex u =>
            rw [EditOp.trackEdge_delVertex] at this
            rw [← Option.some.inj this, EditOp.edges_apply_delVertex h]; exact hab_e
          | insVertex u =>
            rw [EditOp.trackEdge_insVertex] at this
            rw [← Option.some.inj this, EditOp.edges_apply_insVertex h]; exact hab_e
          | addEdge e₀ =>
            rw [EditOp.trackEdge_addEdge] at this
            rw [← Option.some.inj this, EditOp.mem_edges_apply_addEdge h]; exact Or.inr hab_e
          | delEdge e₀ =>
            rw [EditOp.trackEdge_delEdge] at this
            classical
            by_cases hEq : s(a, b) = e₀
            · simp [hEq] at this
            · simp only [hEq, ↓reduceIte, Option.some.injEq] at this
              rw [← this, EditOp.mem_edges_apply_delEdge h]; exact ⟨hEq, hab_e⟩
          | translate u v =>
            rw [EditOp.trackEdge_translate] at this
            rw [← Option.some.inj this, EditOp.mem_edges_apply_translate h]
            exact ⟨s(a, b), hab_e, rfl⟩
        simp only [EditPath.vertexOrbitCost_cons, EditPath.edgeOrbitCost_cons, ht_a, ht_b,
          hstep_edge, optDist_some_some, optEdgeLen_some, edgeLen_mk]
        by_cases hsame : a' = a ∧ b' = b
        · rcases hsame with ⟨rfl, rfl⟩
          have hih := ih hab_e' hab_ne hab_y he ha hb hmove
          simp only [dist_self, mul_zero, zero_add, sub_self, abs_zero]
          exact hih
        · have hrest_a := vertexOrbitCost_ge hCV.le rest (some a')
          have hrest_b := vertexOrbitCost_ge hCV.le rest (some b')
          rw [ha, optDist_some_some] at hrest_a
          rw [hb, optDist_some_some] at hrest_b
          have hrest_e : 0 ≤ rest.edgeOrbitCost C_E (some s(a', b')) :=
            rest.edgeOrbitCost_nonneg hCE.le _
          have hcoord_le : ∀ p q : Point 2, |p 1 - q 1| ≤ dist p q := fun p q ↦ by
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
              sq_abs, sq_abs]
            conv_lhs => rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith)
          have hstep_strict :
              C_V * (|a' 1 - a 1| + |b' 1 - b 1|) <
              C_V * dist a' a + C_V * dist b' b + C_E * |dist a' b' - dist a b| := by
            have hsingle : (a' = a ∧ b' ≠ b) ∨ (b' = b ∧ a' ≠ a) := by
              cases o with
              | translate u v =>
                simp only [EditOp.trackVertex_translate, Option.some.injEq] at ht_a ht_b
                by_cases hau : a = u
                · right
                  have hbu : b ≠ u := fun h' ↦ hab_ne (hau.trans h'.symm)
                  rw [replacePt_of_ne hbu] at ht_b
                  exact ⟨ht_b.symm, fun ha' ↦ hsame ⟨ha', ht_b.symm⟩⟩
                · left
                  rw [replacePt_of_ne hau] at ht_a
                  exact ⟨ht_a.symm, fun hb' ↦ hsame ⟨ht_a.symm, hb'⟩⟩
              | delVertex u =>
                have hdv := (EditOp.isLegal_delVertex_iff u G₀).mp h
                have hau : a ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
                have hbu : b ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
                rw [EditOp.trackVertex_delVertex] at ht_a ht_b
                classical simp only [hau, hbu, ↓reduceIte, Option.some.injEq] at ht_a ht_b
                exact absurd ⟨ht_a.symm, ht_b.symm⟩ hsame
              | insVertex _ =>
                simp only [EditOp.trackVertex_insVertex, Option.some.injEq] at ht_a ht_b
                exact absurd ⟨ht_a.symm, ht_b.symm⟩ hsame
              | addEdge _ =>
                simp only [EditOp.trackVertex_addEdge, Option.some.injEq] at ht_a ht_b
                exact absurd ⟨ht_a.symm, ht_b.symm⟩ hsame
              | delEdge _ =>
                simp only [EditOp.trackVertex_delEdge, Option.some.injEq] at ht_a ht_b
                exact absurd ⟨ht_a.symm, ht_b.symm⟩ hsame
            have hstrict_one : ∀ (p p' q : Point 2), p ≠ q → p 1 = q 1 → p' ≠ p →
                C_V * |p' 1 - p 1| < C_V * dist p' p + C_E * |dist p' q - dist p q| := by
              intro p p' q hpq hpy hne
              by_cases hx : p' 0 = p 0
              · have hy : p' 1 ≠ p 1 := by
                  intro hy
                  apply hne
                  ext i; fin_cases i
                  · exact hx
                  · exact hy
                have hd_lt : dist p q < dist p' q := by
                  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two,
                    Fin.sum_univ_two]
                  apply Real.sqrt_lt_sqrt (by positivity)
                  simp only [Real.dist_eq, hx, hpy, sub_self, abs_zero, sq_abs]
                  have hpos : 0 < (p' 1 - q 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hpy ▸ hy))
                  linarith
                have hpos_e : 0 < C_E * |dist p' q - dist p q| :=
                  mul_pos hCE (abs_pos.mpr (sub_ne_zero.mpr hd_lt.ne'))
                have hle_v : C_V * |p' 1 - p 1| ≤ C_V * dist p' p :=
                  mul_le_mul_of_nonneg_left (hcoord_le p' p) hCV.le
                linarith
              · have hd_gt : |p' 1 - p 1| < dist p' p := by
                  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
                    sq_abs, sq_abs]
                  conv_lhs => rw [← Real.sqrt_sq_eq_abs]
                  apply Real.sqrt_lt_sqrt (by positivity)
                  have hpos : 0 < (p' 0 - p 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
                  linarith
                have hlt_v : C_V * |p' 1 - p 1| < C_V * dist p' p :=
                  mul_lt_mul_of_pos_left hd_gt hCV
                have hnn_e : 0 ≤ C_E * |dist p' q - dist p q| := mul_nonneg hCE.le (abs_nonneg _)
                linarith
            rcases hsingle with ⟨ha_eq, hb'⟩ | ⟨hb_eq, ha'⟩
            · rw [ha_eq]
              have hs := hstrict_one b b' a hab_ne.symm hab_y.symm hb'
              simp only [sub_self, abs_zero, zero_add, dist_self, mul_zero, dist_comm a] at hs ⊢
              exact hs
            · rw [hb_eq]
              have hs := hstrict_one a a' b hab_ne hab_y ha'
              simp only [sub_self, abs_zero, add_zero, dist_self, mul_zero] at hs ⊢
              exact hs
          have htri_a : |c 1 - a 1| ≤ |a' 1 - a 1| + |c 1 - a' 1| := by
            have := abs_add_le (a' 1 - a 1) (c 1 - a' 1)
            rwa [show (a' 1 - a 1) + (c 1 - a' 1) = c 1 - a 1 by ring] at this
          have htri_b : |d' 1 - b 1| ≤ |b' 1 - b 1| + |d' 1 - b' 1| := by
            have := abs_add_le (b' 1 - b 1) (d' 1 - b' 1)
            rwa [show (b' 1 - b 1) + (d' 1 - b' 1) = d' 1 - b 1 by ring] at this
          have hca : C_V * |c 1 - a' 1| ≤ C_V * dist a' c := by
            rw [dist_comm a' c]
            exact mul_le_mul_of_nonneg_left (hcoord_le c a') hCV.le
          have hdb : C_V * |d' 1 - b' 1| ≤ C_V * dist b' d' := by
            rw [dist_comm b' d']
            exact mul_le_mul_of_nonneg_left (hcoord_le d' b') hCV.le
          have hmul_tri := mul_le_mul_of_nonneg_left (add_le_add htri_a htri_b) hCV.le
          linarith

/-- **Wiggle example** (`fig:wiggle`, `main.tex:238-311`): for `0 < C_V < C_E`,
`GGD(wiggleG, wiggleH) = 2 C_V`. -/
theorem wiggle_ggd_eq {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : C_V < C_E) :
    ggd C_V C_E wiggleG wiggleH = 2 * C_V := by
  classical
  have hCE_pos : 0 < C_E := hCV.trans hCE
  apply le_antisymm
  · let π : InexactMatching wiggleG wiggleH :=
      { toFun := fun ⟨u, _⟩ ↦
          if u = pt2 0 0 then some ⟨pt2 0 1, by simp [wiggleH, singleEdgeGraph_vertices]⟩
          else some ⟨pt2 1 1, by simp [wiggleH, singleEdgeGraph_vertices]⟩
        invFun := fun ⟨v, _⟩ ↦
          if v = pt2 0 1 then some ⟨pt2 0 0, by simp [wiggleG, singleEdgeGraph_vertices]⟩
          else some ⟨pt2 1 0, by simp [wiggleG, singleEdgeGraph_vertices]⟩
        map_iff := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
          simp only [wiggleG, wiggleH, singleEdgeGraph_vertices, Finset.mem_insert,
            Finset.mem_singleton] at hu hv
          have hne0 := wiggle_ne_horiz 0
          have hne1 := wiggle_ne_horiz 1
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            simp [hne0, hne0.symm, hne1, hne1.symm] }
    have hmap0 : π.mapPt (pt2 0 0) = some (pt2 0 1) := by
      rw [InexactMatching.mapPt_eq_some_iff]
      exact ⟨by simp [wiggleG, singleEdgeGraph_vertices],
        by simp [wiggleH, singleEdgeGraph_vertices], by simp [π]⟩
    have hmap1 : π.mapPt (pt2 1 0) = some (pt2 1 1) := by
      rw [InexactMatching.mapPt_eq_some_iff]
      exact ⟨by simp [wiggleG, singleEdgeGraph_vertices],
        by simp [wiggleH, singleEdgeGraph_vertices], by simp [π, (wiggle_ne_horiz 0).symm]⟩
    have hme : π.mapEdge s(pt2 0 0, pt2 1 0) = some s(pt2 0 1, pt2 1 1) := by
      rw [InexactMatching.mapEdge_mk_eq_some_iff]
      exact ⟨pt2 0 1, pt2 1 1, hmap0, hmap1, by simp [wiggleH, singleEdgeGraph_edges], rfl⟩
    have hinv : π.invEdge s(pt2 0 1, pt2 1 1) = some s(pt2 0 0, pt2 1 0) :=
      (π.mapEdge_eq_some_iff_invEdge (by simp [wiggleG, singleEdgeGraph_edges])
        (by simp [wiggleH, singleEdgeGraph_edges])).mp hme
    calc ggd C_V C_E wiggleG wiggleH ≤ π.cost C_V C_E := ggd_le_cost C_V C_E π
      _ = 2 * C_V := by
        rw [InexactMatching.cost_eq_sums]
        have hV : wiggleG.vertices = {pt2 0 0, pt2 1 0} := rfl
        have hEG : wiggleG.edges = {s(pt2 0 0, pt2 1 0)} := rfl
        have hEH : wiggleH.edges = {s(pt2 0 1, pt2 1 1)} := rfl
        rw [hV, hEG, hEH, Finset.sum_pair (wiggle_ne_horiz 0), Finset.sum_singleton,
          Finset.sum_singleton, hmap0, hmap1, hme, hinv]
        simp only [optDist_some_some, edgeLen_mk, dist_pt2]
        norm_num
        ring
  · obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E wiggleG wiggleH
    rw [← hπ, InexactMatching.cost_eq_sums]
    have hV : wiggleG.vertices = {pt2 0 0, pt2 1 0} := rfl
    have hEG : wiggleG.edges = {s(pt2 0 0, pt2 1 0)} := rfl
    have hEH : wiggleH.edges = {s(pt2 0 1, pt2 1 1)} := rfl
    rw [hV, hEG, hEH, Finset.sum_pair (wiggle_ne_horiz 0), Finset.sum_singleton,
      Finset.sum_singleton]
    cases hme : π.mapEdge s(pt2 0 0, pt2 1 0) with
    | none =>
      have hinv : π.invEdge s(pt2 0 1, pt2 1 1) = none := by
        cases hi : π.invEdge s(pt2 0 1, pt2 1 1) with
        | none => rfl
        | some e =>
          have hi' : π.symm.mapEdge s(pt2 0 1, pt2 1 1) = some e := by
            rwa [InexactMatching.mapEdge_symm]
          have heG := π.symm.mem_edges_of_mapEdge_eq_some hi'
          rw [hEG, Finset.mem_singleton] at heG
          subst heG
          have := (π.mapEdge_eq_some_iff_invEdge (by simp [hEG]) (by simp [hEH])).mpr hi
          rw [hme] at this; exact absurd this (by simp)
      rw [hinv]
      have hlenG : edgeLen s(pt2 0 0, pt2 1 0) = 1 := by simp [edgeLen_mk, dist_pt2]
      have hlenH : edgeLen s(pt2 0 1, pt2 1 1) = 1 := by simp [edgeLen_mk, dist_pt2]
      have hv0 : 0 ≤ C_V * optDist (some (pt2 0 0)) (π.mapPt (pt2 0 0)) :=
        mul_nonneg hCV.le (optDist_nonneg _ _)
      have hv1 : 0 ≤ C_V * optDist (some (pt2 1 0)) (π.mapPt (pt2 1 0)) :=
        mul_nonneg hCV.le (optDist_nonneg _ _)
      rw [hlenG, hlenH]
      linarith
    | some f =>
      have hfH := π.mem_edges_of_mapEdge_eq_some hme
      rw [hEH, Finset.mem_singleton] at hfH
      subst hfH
      rcases π.mapEdge_mk_eq_some_iff.mp hme with ⟨a', b', ha', hb', _, hseq⟩
      have hge1 : ∀ x : ℝ, ∀ y : ℝ, 1 ≤ dist (pt2 x 0) (pt2 y 1) := fun x y ↦ by
        rw [dist_pt2]
        conv_lhs => rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have ha_ge : 1 ≤ optDist (some (pt2 0 0)) (π.mapPt (pt2 0 0)) := by
        rw [ha', optDist_some_some]
        rcases Sym2.eq_iff.mp hseq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hge1 0 0
        · exact hge1 0 1
      have hb_ge : 1 ≤ optDist (some (pt2 1 0)) (π.mapPt (pt2 1 0)) := by
        rw [hb', optDist_some_some]
        rcases Sym2.eq_iff.mp hseq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hge1 1 1
        · exact hge1 1 0
      have hnn1 : 0 ≤ C_E * |edgeLen s(pt2 0 0, pt2 1 0) - edgeLen s(pt2 0 1, pt2 1 1)| :=
        mul_nonneg hCE_pos.le (abs_nonneg _)
      have ha_mul : C_V ≤ C_V * optDist (some (pt2 0 0)) (π.mapPt (pt2 0 0)) := by
        simpa using mul_le_mul_of_nonneg_left ha_ge hCV.le
      have hb_mul : C_V ≤ C_V * optDist (some (pt2 1 0)) (π.mapPt (pt2 1 0)) := by
        simpa using mul_le_mul_of_nonneg_left hb_ge hCV.le
      cases π.invEdge s(pt2 0 1, pt2 1 1) with
      | some _ => linarith
      | none =>
        have hlen_nn : 0 ≤ C_E * edgeLen s(pt2 0 1, pt2 1 1) :=
          mul_nonneg hCE_pos.le (edgeLen_nonneg _)
        linarith

/-- **Wiggle example** (`fig:wiggle`, `main.tex:238-311`): for `0 < C_V < C_E`, every finite
edit path from `wiggleG` to `wiggleH` has cost strictly greater than `2 C_V`. -/
theorem wiggle_ged_not_attained {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : C_V < C_E)
    (P : EditPath wiggleG.toEmbeddedGraph wiggleH.toEmbeddedGraph) :
    2 * C_V < P.cost C_V C_E := by
  classical
  have hCE_pos : 0 < C_E := hCV.trans hCE
  have hEG : wiggleG.edges = {s(pt2 0 0, pt2 1 0)} := rfl
  have hEH : wiggleH.edges = {s(pt2 0 1, pt2 1 1)} := rfl
  have hVG : wiggleG.vertices = {pt2 0 0, pt2 1 0} := rfl
  cases hpe : P.edgeEnd (some s(pt2 0 0, pt2 1 0)) with
  | none =>
    have hlb := editPath_cost_ge_lower_bound hCV.le hCE_pos.le P
    have hinv : P.inv.edgeEnd (some s(pt2 0 1, pt2 1 1)) = none := by
      cases hi : P.inv.edgeEnd (some s(pt2 0 1, pt2 1 1)) with
      | none => rfl
      | some e =>
        have heG := P.inv.mem_edges_of_edgeEnd_eq_some (by simp [hEH]) hi
        rw [hEG, Finset.mem_singleton] at heG
        subst heG
        have := (P.edgeEnd_inv_iff (by simp [hEG]) (by simp [hEH])).mpr hi
        rw [hpe] at this; exact absurd this (by simp)
    have hV_nn : 0 ≤ ∑ u ∈ wiggleG.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
        C_V * optDist (some u) (P.vertexEnd (some u)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV.le (optDist_nonneg _ _)
    have hET_nn : 0 ≤ ∑ e ∈ wiggleG.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
        C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCE_pos.le (abs_nonneg _)
    have hED : ∑ e ∈ wiggleG.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
        C_E * edgeLen e = C_E := by
      have hf : wiggleG.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone) =
          {s(pt2 0 0, pt2 1 0)} := by
        ext e
        simp only [Finset.mem_filter, hEG, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; simp [hpe]
      rw [hf, Finset.sum_singleton, edgeLen_mk, dist_pt2]
      norm_num
    have hEI : ∑ f ∈ wiggleH.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
        C_E * edgeLen f = C_E := by
      have hf : wiggleH.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone) =
          {s(pt2 0 1, pt2 1 1)} := by
        ext f
        simp only [Finset.mem_filter, hEH, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; simp [hinv]
      rw [hf, Finset.sum_singleton, edgeLen_mk, dist_pt2]
      norm_num
    linarith
  | some f =>
    have hfH := P.mem_edges_of_edgeEnd_eq_some (by simp [hEG]) hpe
    rw [hEH, Finset.mem_singleton] at hfH
    subst hfH
    obtain ⟨a', b', ha', hb', hseq⟩ := P.edgeEnd_eq_some_endpoints (by simp [hEG]) hpe
    have hcd_y : a' 1 = b' 1 ∧ a' 1 = 1 := by
      rcases Sym2.eq_iff.mp hseq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hstrict := wiggle_strict_orbit_bound hCV hCE_pos P (by simp [hEG]) (wiggle_ne_horiz 0)
      (by simp) (hseq ▸ hpe) ha' hb' (by simp [hcd_y.2])
    have hsplit := editPath_cost_ge_orbit_sum hCV.le hCE_pos.le P
    have hvb_nn : 0 ≤ ∑ v ∈ wiggleH.vertices.filter (fun v ↦ (P.inv.vertexEnd (some v)).isNone),
        P.inv.vertexOrbitCost C_V (some v) :=
      Finset.sum_nonneg fun _ _ ↦ P.inv.vertexOrbitCost_nonneg hCV.le _
    have heb_nn : 0 ≤ ∑ f' ∈ wiggleH.edges.filter (fun f' ↦ (P.inv.edgeEnd (some f')).isNone),
        P.inv.edgeOrbitCost C_E (some f') :=
      Finset.sum_nonneg fun _ _ ↦ P.inv.edgeOrbitCost_nonneg hCE_pos.le _
    rw [hVG, hEG, Finset.sum_pair (wiggle_ne_horiz 0), Finset.sum_singleton] at hsplit
    have hval : C_V * (|a' 1 - pt2 0 0 1| + |b' 1 - pt2 1 0 1|) = 2 * C_V := by
      rw [hcd_y.2, ← hcd_y.1, hcd_y.2]
      simp; ring
    linarith

/-- **Wiggle example** (`fig:wiggle`, `main.tex:238-311`): for `0 < C_V < C_E`,
`GED(wiggleG, wiggleH) = 2 C_V`. -/
theorem wiggle_ged_eq {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : C_V < C_E) :
    ged C_V C_E wiggleG wiggleH = 2 * C_V := by
  have hCE_pos : 0 < C_E := hCV.trans hCE
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (C_E / ε)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      subst hk0
      have : 0 < C_E / ε := div_pos hCE_pos hε
      linarith
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hHcast :
        (singleEdgeGraph (wiggle_ne_horiz ((k : ℝ) / k))).toEmbeddedGraph =
          wiggleH.toEmbeddedGraph := by
      have hdiv : ((k : ℝ) / (k : ℝ)) = 1 := div_self hkR.ne'
      simp only [wiggleH, hdiv]
    let P : EditPath (singleEdgeGraph (wiggle_ne_horiz 0)).toEmbeddedGraph
        wiggleH.toEmbeddedGraph := (wiggleChain k hk_pos k).cast hHcast
    have hcost : P.cost C_V C_E ≤ 2 * C_V + C_E / (k : ℝ) := by
      dsimp only [P]
      rw [EditPath.cost_cast, wiggleChain_cost]
      have hsqrt_le : Real.sqrt (1 + (1 / (k : ℝ)) ^ 2) - 1 ≤ (1 / (k : ℝ)) ^ 2 / 2 := by
        have h1 : 1 + (1 / (k : ℝ)) ^ 2 ≤ (1 + (1 / (k : ℝ)) ^ 2 / 2) ^ 2 := by
          have : 0 ≤ ((1 / (k : ℝ)) ^ 2 / 2) ^ 2 := sq_nonneg _
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * C_E)
      have hmul2 := mul_le_mul_of_nonneg_left
        (add_le_add_left hmul (2 * C_V * (1 / (k : ℝ)))) hkR.le
      have halg1 : (k : ℝ) * (2 * C_V * (1 / (k : ℝ)) + 2 * C_E * ((1 / (k : ℝ)) ^ 2 / 2)) =
          2 * C_V + C_E / (k : ℝ) := by
        field_simp [hkR.ne']
      linarith
    have hCEk : C_E / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hkR]
      have := (div_lt_iff₀ hε).mp hk
      linarith
    exact (ged_le_cost hCV.le hCE_pos.le P).trans (by linarith)
  · rw [ged_eq_sInf]
    obtain ⟨P₀⟩ := EditPath.nonempty wiggleG.toEmbeddedGraph wiggleH.toEmbeddedGraph
    refine le_csInf ⟨P₀.cost C_V C_E, ?_⟩ ?_
    · exact ⟨P₀, rfl⟩
    · rintro c ⟨P, rfl⟩
      exact (wiggle_ged_not_attained hCV hCE P).le

/-! ### Proposition 4: Tight separation between GGD and GED (`prop:tight`) -/

/-- One-dimensional orbit dichotomy along an edit path preserving an edge `s(a, b)` with
`a 0 < b 0`: either the endpoints meet/cross (incurring vertex cost at least
`C_V ((b 0 - a 0) + |d' 0 - c 0|)`), or the order `a_i 0 < b_i 0` is preserved throughout
(incurring combined cost at least `(C_V + C_E) (|c 0 - a 0| + |d' 0 - b 0|)` and `c 0 < d' 0`). -/
private theorem oneDim_edge_orbit_dichotomy {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    {G H : EmbeddedGraph 1} (P : EditPath G H) {a b c d' : Point 1}
    (hab_e : s(a, b) ∈ G.edges) (hab_lt : a 0 < b 0)
    (he : P.edgeEnd (some s(a, b)) = some s(c, d'))
    (ha : P.vertexEnd (some a) = some c) (hb : P.vertexEnd (some b) = some d') :
    C_V * ((b 0 - a 0) + |d' 0 - c 0|) ≤
      P.vertexOrbitCost C_V (some a) + P.vertexOrbitCost C_V (some b) ∨
    (c 0 < d' 0 ∧
      (C_V + C_E) * (|c 0 - a 0| + |d' 0 - b 0|) ≤
        P.vertexOrbitCost C_V (some a) + P.vertexOrbitCost C_V (some b) +
        P.edgeOrbitCost C_E (some s(a, b))) := by
  have hdist1 : ∀ p q : Point 1, dist p q = |p 0 - q 0| := fun p q ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]
  induction P generalizing a b with
  | nil _ =>
    rw [EditPath.vertexEnd_nil] at ha hb
    cases Option.some.inj ha; cases Option.some.inj hb
    right
    exact ⟨hab_lt, by simp⟩
  | cons o h rest ih =>
    rename_i G₀ H₀
    rw [EditPath.vertexEnd_cons] at ha hb
    rw [EditPath.edgeEnd_cons] at he
    cases ht_a : o.trackVertex (some a) with
    | none => rw [ht_a, EditPath.vertexEnd_none] at ha; exact absurd ha (by simp)
    | some a' =>
      cases ht_b : o.trackVertex (some b) with
      | none => rw [ht_b, EditPath.vertexEnd_none] at hb; exact absurd hb (by simp)
      | some b' =>
        rw [ht_a] at ha; rw [ht_b] at hb
        have hab_ne : a ≠ b := fun h' ↦ hab_lt.ne (congrArg (fun p : Point 1 ↦ p 0) h')
        have hstep_edge : o.trackEdge (some s(a, b)) = some s(a', b') := by
          cases o with
          | delVertex u =>
            have hdv := (EditOp.isLegal_delVertex_iff u G₀).mp h
            have hau : a ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
            have hbu : b ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
            rw [EditOp.trackVertex_delVertex] at ht_a ht_b
            classical simp only [hau, hbu, ↓reduceIte, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_delVertex]
          | insVertex _ =>
            simp only [EditOp.trackVertex_insVertex, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_insVertex]
          | addEdge _ =>
            simp only [EditOp.trackVertex_addEdge, Option.some.injEq] at ht_a ht_b
            rw [← ht_a, ← ht_b, EditOp.trackEdge_addEdge]
          | delEdge e₀ =>
            simp only [EditOp.trackVertex_delEdge, Option.some.injEq] at ht_a ht_b
            rw [EditOp.trackEdge_delEdge] at he ⊢
            classical
            split_ifs at he with hEq
            · rw [EditPath.edgeEnd_none] at he; exact absurd he (by simp)
            · rw [← ht_a, ← ht_b]; simp [hEq]
          | translate u v =>
            simp only [EditOp.trackVertex_translate, Option.some.injEq] at ht_a ht_b
            rw [EditOp.trackEdge_translate, replaceInEdge_mk, ht_a, ht_b]
        rw [hstep_edge] at he
        have hab_e' : s(a', b') ∈ (o.apply G₀ h).edges := by
          cases o with
          | delVertex u =>
            rw [EditOp.trackEdge_delVertex] at hstep_edge
            rw [← Option.some.inj hstep_edge, EditOp.edges_apply_delVertex h]; exact hab_e
          | insVertex u =>
            rw [EditOp.trackEdge_insVertex] at hstep_edge
            rw [← Option.some.inj hstep_edge, EditOp.edges_apply_insVertex h]; exact hab_e
          | addEdge e₀ =>
            rw [EditOp.trackEdge_addEdge] at hstep_edge
            rw [← Option.some.inj hstep_edge, EditOp.mem_edges_apply_addEdge h]; exact Or.inr hab_e
          | delEdge e₀ =>
            rw [EditOp.trackEdge_delEdge] at hstep_edge
            classical
            by_cases hEq : s(a, b) = e₀
            · simp [hEq] at hstep_edge
            · simp only [hEq, ↓reduceIte, Option.some.injEq] at hstep_edge
              rw [← hstep_edge, EditOp.mem_edges_apply_delEdge h]; exact ⟨hEq, hab_e⟩
          | translate u v =>
            rw [EditOp.trackEdge_translate] at hstep_edge
            rw [← Option.some.inj hstep_edge, EditOp.mem_edges_apply_translate h]
            exact ⟨s(a, b), hab_e, rfl⟩
        have ha'b'_ne : a' ≠ b' := fun h' ↦ (o.apply G₀ h).loopless _ hab_e' (by simp [h'])
        simp only [EditPath.vertexOrbitCost_cons, EditPath.edgeOrbitCost_cons, ht_a, ht_b,
          hstep_edge, optDist_some_some, optEdgeLen_some, edgeLen_mk, hdist1]
        have hstep_single : a' = a ∨ b' = b := by
          cases o with
          | translate u v =>
            simp only [EditOp.trackVertex_translate, Option.some.injEq] at ht_a ht_b
            by_cases hau : a = u
            · right
              have hbu : b ≠ u := fun h' ↦ hab_ne (hau.trans h'.symm)
              rw [replacePt_of_ne hbu] at ht_b; exact ht_b.symm
            · left
              rw [replacePt_of_ne hau] at ht_a; exact ht_a.symm
          | delVertex u =>
            have hdv := (EditOp.isLegal_delVertex_iff u G₀).mp h
            have hau : a ≠ u := fun h' ↦ hdv.2 s(a, b) hab_e (h' ▸ by simp)
            rw [EditOp.trackVertex_delVertex] at ht_a
            classical simp only [hau, ↓reduceIte, Option.some.injEq] at ht_a
            exact Or.inl ht_a.symm
          | insVertex _ =>
            simp only [EditOp.trackVertex_insVertex, Option.some.injEq] at ht_a
            exact Or.inl ht_a.symm
          | addEdge _ =>
            simp only [EditOp.trackVertex_addEdge, Option.some.injEq] at ht_a
            exact Or.inl ht_a.symm
          | delEdge _ =>
            simp only [EditOp.trackVertex_delEdge, Option.some.injEq] at ht_a
            exact Or.inl ht_a.symm
        by_cases hlt' : a' 0 < b' 0
        · rcases ih hab_e' hlt' he ha hb with hflip | ⟨hcd, hnoflip⟩
          · left
            have hstep_bma : (b 0 - a 0) ≤ |a' 0 - a 0| + |b' 0 - b 0| + (b' 0 - a' 0) := by
              have h1 := le_abs_self (a' 0 - a 0)
              have h2 := neg_le_abs (b' 0 - b 0)
              linarith
            have hmul := mul_le_mul_of_nonneg_left hstep_bma hCV
            linarith
          · right
            refine ⟨hcd, ?_⟩
            have hedge_eq : abs (|a' 0 - b' 0| - |a 0 - b 0|) = |a' 0 - a 0| + |b' 0 - b 0| := by
              rw [abs_of_neg (sub_neg.mpr hlt'), abs_of_neg (sub_neg.mpr hab_lt)]
              rcases hstep_single with ha_eq | hb_eq
              · rw [ha_eq]
                simp only [sub_self, abs_zero, zero_add]
                congr 1; ring
              · rw [hb_eq]
                simp only [sub_self, abs_zero, add_zero]
                rw [show -(a' 0 - b 0) - -(a 0 - b 0) = -(a' 0 - a 0) by ring, abs_neg]
            have htri_a : |c 0 - a 0| ≤ |a' 0 - a 0| + |c 0 - a' 0| := by
              have := abs_add_le (a' 0 - a 0) (c 0 - a' 0)
              rwa [show (a' 0 - a 0) + (c 0 - a' 0) = c 0 - a 0 by ring] at this
            have htri_b : |d' 0 - b 0| ≤ |b' 0 - b 0| + |d' 0 - b' 0| := by
              have := abs_add_le (b' 0 - b 0) (d' 0 - b' 0)
              rwa [show (b' 0 - b 0) + (d' 0 - b' 0) = d' 0 - b 0 by ring] at this
            rw [hedge_eq]
            have hmul := mul_le_mul_of_nonneg_left (add_le_add htri_a htri_b) (add_nonneg hCV hCE)
            linarith
        · left
          have hgt' : b' 0 < a' 0 := by
            have hne0 : a' 0 ≠ b' 0 := fun h0 ↦ ha'b'_ne (by ext i; fin_cases i; exact h0)
            exact lt_of_le_of_ne (not_lt.mp hlt') hne0.symm
          have hrest_a := vertexOrbitCost_ge hCV rest (some a')
          have hrest_b := vertexOrbitCost_ge hCV rest (some b')
          rw [ha, optDist_some_some, hdist1] at hrest_a
          rw [hb, optDist_some_some, hdist1] at hrest_b
          have hkey : (b 0 - a 0) + |d' 0 - c 0| ≤
              |a' 0 - a 0| + |b' 0 - b 0| + |a' 0 - c 0| + |b' 0 - d' 0| := by
            rcases le_total (c 0) (d' 0) with hcd | hdc
            · rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
              have h1 := le_abs_self (a' 0 - a 0)
              have h2 := neg_le_abs (b' 0 - b 0)
              have h3 := le_abs_self (a' 0 - c 0)
              have h4 := neg_le_abs (b' 0 - d' 0)
              linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr hdc)]
              have h1 := le_abs_self (a' 0 - a 0)
              have h2 := neg_le_abs (b' 0 - b 0)
              have h3 := neg_le_abs (a' 0 - c 0)
              have h4 := le_abs_self (b' 0 - d' 0)
              linarith
          have hmul := mul_le_mul_of_nonneg_left hkey hCV
          linarith

/-- **Proposition 4** (`prop:tight`, `main.tex:742-806`):
for any positive cost coefficients `C_V, C_E > 0` and any `D > 0`, there exist geometric graphs
`G, H ∈ 𝒢(ℝ)` such that `GGD(G, H) = D`, `GED(G, H) = (1 + C_E / C_V) D`, and in particular
`GGD(G, H) < GED(G, H)`. -/
theorem exists_graphs_ggd_and_ged_eq {C_V C_E D : ℝ} (hCV : 0 < C_V) (hCE : 0 < C_E)
    (hD : 0 < D) :
    ∃ G H : GeometricGraph 1,
      ggd C_V C_E G H = D ∧
      ged C_V C_E G H = (1 + C_E / C_V) * D ∧
      ggd C_V C_E G H < ged C_V C_E G H := by
  classical
  let x : ℝ := D / (2 * C_V)
  let L : ℝ := (1 + C_E / C_V + 2 * C_V / C_E) * x
  have hx : 0 < x := div_pos hD (by positivity)
  have hxL : x < L := by
    have h1 : 1 < 1 + C_E / C_V + 2 * C_V / C_E := by
      have : 0 < C_E / C_V := div_pos hCE hCV
      have : 0 < 2 * C_V / C_E := div_pos (by positivity) hCE
      linarith
    nlinarith
  have hL : 0 < L := hx.trans hxL
  have h2CVx : 2 * C_V * x = D := by simp only [x]; field_simp [hCV.ne']
  have h2CEL : (1 + C_E / C_V) * D < 2 * C_E * L := by
    have heq : 2 * C_E * L = (2 + C_E / C_V + (C_E / C_V) ^ 2) * D := by
      simp only [L, x]; field_simp [hCV.ne', hCE.ne']; ring
    rw [heq]
    have hsq : 0 < (C_E / C_V) ^ 2 := sq_pos_of_pos (div_pos hCE hCV)
    nlinarith
  have h2CVL : (1 + C_E / C_V) * D < 2 * C_V * L := by
    have heq : 2 * C_V * L = (1 + C_E / C_V + 2 * C_V / C_E) * D := by
      simp only [L, x]; field_simp [hCV.ne', hCE.ne']
    rw [heq]
    have hpos : 0 < 2 * C_V / C_E := div_pos (by positivity) hCE
    nlinarith
  have hu_ne : pt1 0 ≠ pt1 L := fun h ↦ hL.ne (pt1_injective h)
  have hv_ne : pt1 x ≠ pt1 (L + x) := fun h ↦ by linarith [pt1_injective h]
  let G : GeometricGraph 1 := singleEdgeGraph hu_ne
  let H : GeometricGraph 1 := singleEdgeGraph hv_ne
  have hggd : ggd C_V C_E G H = D := by
    apply le_antisymm
    · let π : InexactMatching G H :=
        { toFun := fun ⟨u, _⟩ ↦
            if u = pt1 0 then some ⟨pt1 x, by simp [H, singleEdgeGraph_vertices]⟩
            else some ⟨pt1 (L + x), by simp [H, singleEdgeGraph_vertices]⟩
          invFun := fun ⟨v, _⟩ ↦
            if v = pt1 x then some ⟨pt1 0, by simp [G, singleEdgeGraph_vertices]⟩
            else some ⟨pt1 L, by simp [G, singleEdgeGraph_vertices]⟩
          map_iff := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
            simp only [G, H, singleEdgeGraph_vertices, Finset.mem_insert,
              Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              simp [hu_ne, hu_ne.symm, hv_ne, hv_ne.symm] }
      have hm0 : π.mapPt (pt1 0) = some (pt1 x) := by
        rw [InexactMatching.mapPt_eq_some_iff]
        exact ⟨by simp [G, singleEdgeGraph_vertices], by simp [H, singleEdgeGraph_vertices],
          by simp [π]⟩
      have hm1 : π.mapPt (pt1 L) = some (pt1 (L + x)) := by
        rw [InexactMatching.mapPt_eq_some_iff]
        exact ⟨by simp [G, singleEdgeGraph_vertices], by simp [H, singleEdgeGraph_vertices],
          by simp [π, hu_ne.symm]⟩
      have hme : π.mapEdge s(pt1 0, pt1 L) = some s(pt1 x, pt1 (L + x)) := by
        rw [InexactMatching.mapEdge_mk_eq_some_iff]
        exact ⟨pt1 x, pt1 (L + x), hm0, hm1, by simp [H, singleEdgeGraph_edges], rfl⟩
      have hinv : π.invEdge s(pt1 x, pt1 (L + x)) = some s(pt1 0, pt1 L) :=
        (π.mapEdge_eq_some_iff_invEdge (by simp [G, singleEdgeGraph_edges])
          (by simp [H, singleEdgeGraph_edges])).mp hme
      calc ggd C_V C_E G H ≤ π.cost C_V C_E := ggd_le_cost C_V C_E π
        _ = D := by
          rw [InexactMatching.cost_eq_sums]
          have hVG : G.vertices = {pt1 0, pt1 L} := rfl
          have hEG : G.edges = {s(pt1 0, pt1 L)} := rfl
          have hEH : H.edges = {s(pt1 x, pt1 (L + x))} := rfl
          rw [hVG, hEG, hEH, Finset.sum_pair hu_ne, Finset.sum_singleton, Finset.sum_singleton,
            hm0, hm1, hme, hinv]
          simp only [optDist_some_some, edgeLen_mk, dist_pt1]
          rw [show (0 : ℝ) - x = -x by ring, show L - (L + x) = -x by ring,
            show (0 : ℝ) - L = -L by ring, show x - (L + x) = -L by ring,
            abs_neg, abs_neg, abs_of_pos hx, abs_of_pos hL, sub_self, abs_zero, mul_zero,
            add_zero]
          linarith
    · obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
      rw [← hπ, InexactMatching.cost_eq_sums]
      have hVG : G.vertices = {pt1 0, pt1 L} := rfl
      have hEG : G.edges = {s(pt1 0, pt1 L)} := rfl
      have hEH : H.edges = {s(pt1 x, pt1 (L + x))} := rfl
      rw [hVG, hEG, hEH, Finset.sum_pair hu_ne, Finset.sum_singleton, Finset.sum_singleton]
      cases hme : π.mapEdge s(pt1 0, pt1 L) with
      | none =>
        have hinv : π.invEdge s(pt1 x, pt1 (L + x)) = none := by
          cases hi : π.invEdge s(pt1 x, pt1 (L + x)) with
          | none => rfl
          | some e =>
            have hi' : π.symm.mapEdge s(pt1 x, pt1 (L + x)) = some e := by
              rwa [InexactMatching.mapEdge_symm]
            have heG := π.symm.mem_edges_of_mapEdge_eq_some hi'
            rw [hEG, Finset.mem_singleton] at heG; subst heG
            have := (π.mapEdge_eq_some_iff_invEdge (by simp [hEG]) (by simp [hEH])).mpr hi
            rw [hme] at this; exact absurd this (by simp)
        rw [hinv]
        have hlenG : edgeLen s(pt1 0, pt1 L) = L := by
          simp [edgeLen_mk, dist_pt1, abs_of_pos hL]
        have hlenH : edgeLen s(pt1 x, pt1 (L + x)) = L := by
          simp only [edgeLen_mk, dist_pt1, show x - (L + x) = -L by ring, abs_neg, abs_of_pos hL]
        have hv0 : 0 ≤ C_V * optDist (some (pt1 0)) (π.mapPt (pt1 0)) :=
          mul_nonneg hCV.le (optDist_nonneg _ _)
        have hv1 : 0 ≤ C_V * optDist (some (pt1 L)) (π.mapPt (pt1 L)) :=
          mul_nonneg hCV.le (optDist_nonneg _ _)
        rw [hlenG, hlenH]
        have hDlt : D < (1 + C_E / C_V) * D := by nlinarith [div_pos hCE hCV]
        linarith
      | some f =>
        have hfH := π.mem_edges_of_mapEdge_eq_some hme
        rw [hEH, Finset.mem_singleton] at hfH; subst hfH
        rcases π.mapEdge_mk_eq_some_iff.mp hme with ⟨a', b', ha', hb', _, hseq⟩
        have hnn1 : 0 ≤ C_E * |edgeLen s(pt1 0, pt1 L) - edgeLen s(pt1 x, pt1 (L + x))| :=
          mul_nonneg hCE.le (abs_nonneg _)
        rw [ha', hb', optDist_some_some, optDist_some_some]
        rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [dist_pt1, zero_sub, abs_neg, abs_of_pos hx,
            show L - (L + x) = -x by ring]
          cases π.invEdge s(pt1 x, pt1 (L + x)) with
          | some _ => linarith
          | none =>
            have hnn2 : 0 ≤ C_E * edgeLen s(pt1 x, pt1 (L + x)) :=
              mul_nonneg hCE.le (edgeLen_nonneg _)
            linarith
        · simp only [dist_pt1, zero_sub, abs_neg, abs_of_pos (add_pos hL hx),
            abs_of_pos (sub_pos.mpr hxL)]
          have hsum_v : C_V * (L + x) + C_V * (L - x) = 2 * C_V * L := by ring
          have hDlt : D < 2 * C_V * L := by nlinarith [div_pos hCE hCV]
          cases π.invEdge s(pt1 x, pt1 (L + x)) with
          | some _ => linarith
          | none =>
            have hnn2 : 0 ≤ C_E * edgeLen s(pt1 x, pt1 (L + x)) :=
              mul_nonneg hCE.le (edgeLen_nonneg _)
            linarith
  have hged : ged C_V C_E G H = (1 + C_E / C_V) * D := by
    apply le_antisymm
    · have h1 : (EditOp.translate (pt1 0) (pt1 x)).IsLegal G.toEmbeddedGraph := by
        rw [EditOp.isLegal_translate_iff]
        refine ⟨by simp [G, singleEdgeGraph_vertices], Or.inl ?_⟩
        simp only [G, singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hx.ne' (pt1_injective h), fun h ↦ hxL.ne (pt1_injective h)⟩
      let G1 := (EditOp.translate (pt1 0) (pt1 x)).apply G.toEmbeddedGraph h1
      have hG1v : G1.vertices = {pt1 x, pt1 L} := by
        ext p
        rw [EditOp.mem_vertices_apply_translate h1]
        simp only [G, singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨q, rfl | rfl, rfl⟩
          · exact Or.inl (replacePt_self _ _)
          · exact Or.inr (replacePt_of_ne hu_ne.symm)
        · rintro (rfl | rfl)
          · exact ⟨pt1 0, Or.inl rfl, replacePt_self _ _⟩
          · exact ⟨pt1 L, Or.inr rfl, replacePt_of_ne hu_ne.symm⟩
      have hG1e : G1.edges = {s(pt1 x, pt1 L)} := by
        ext e
        rw [EditOp.mem_edges_apply_translate h1]
        simp only [G, singleEdgeGraph_edges, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl, rfl⟩
          rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne hu_ne.symm]
        · rintro rfl
          exact ⟨s(pt1 0, pt1 L), rfl, by
            rw [replaceInEdge_mk, replacePt_self, replacePt_of_ne hu_ne.symm]⟩
      have hne_xL : pt1 x ≠ pt1 L := fun h ↦ hxL.ne (pt1_injective h)
      have h2 : (EditOp.translate (pt1 L) (pt1 (L + x))).IsLegal G1 := by
        rw [EditOp.isLegal_translate_iff, hG1v]
        refine ⟨by simp, Or.inl ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by linarith [pt1_injective h], fun h ↦ by linarith [pt1_injective h]⟩
      have hG2 : (EditOp.translate (pt1 L) (pt1 (L + x))).apply G1 h2 = H.toEmbeddedGraph := by
        ext p
        · rw [EditOp.mem_vertices_apply_translate h2, hG1v]
          simp only [H, singleEdgeGraph_vertices, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨q, rfl | rfl, rfl⟩
            · exact Or.inl (replacePt_of_ne hne_xL)
            · exact Or.inr (replacePt_self _ _)
          · rintro (rfl | rfl)
            · exact ⟨pt1 x, Or.inl rfl, replacePt_of_ne hne_xL⟩
            · exact ⟨pt1 L, Or.inr rfl, replacePt_self _ _⟩
        · rw [EditOp.mem_edges_apply_translate h2, hG1e]
          simp only [H, singleEdgeGraph_edges, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl, rfl⟩
            rw [replaceInEdge_mk, replacePt_of_ne hne_xL, replacePt_self]
          · rintro rfl
            exact ⟨s(pt1 x, pt1 L), rfl, by
              rw [replaceInEdge_mk, replacePt_of_ne hne_xL, replacePt_self]⟩
      let P0 : EditPath G.toEmbeddedGraph H.toEmbeddedGraph :=
        EditPath.cons (.translate (pt1 0) (pt1 x)) h1
          (EditPath.cons (.translate (pt1 L) (pt1 (L + x))) h2 ((EditPath.nil _).cast hG2))
      have hcost : P0.cost C_V C_E = (1 + C_E / C_V) * D := by
        simp only [P0, EditPath.cost_cons, EditPath.cost_cast, EditPath.cost_nil, add_zero,
          EditOp.cost_translate]
        have hinc1 : G.toEmbeddedGraph.incidentEdges (pt1 0) = {s(pt1 0, pt1 L)} := by
          ext e
          simp only [EmbeddedGraph.mem_incidentEdges, G, singleEdgeGraph_edges,
            Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; simp
        have hinc2 : G1.incidentEdges (pt1 L) = {s(pt1 x, pt1 L)} := by
          ext e
          simp only [EmbeddedGraph.mem_incidentEdges, hG1e, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro rfl; simp
        rw [hinc1, hinc2, Finset.sum_singleton, Finset.sum_singleton, replaceInEdge_mk,
          replaceInEdge_mk, replacePt_self, replacePt_of_ne hu_ne.symm, replacePt_of_ne hne_xL,
          replacePt_self]
        simp only [edgeLen_mk, dist_pt1, zero_sub, abs_neg, abs_of_pos hx, abs_of_pos hL,
          show x - L = -(L - x) by ring, abs_of_pos (sub_pos.mpr hxL),
          show L - (L + x) = -x by ring, show x - (L + x) = -L by ring,
          show L - (L - x) = x by ring, show (L - x) - L = -x by ring]
        simp only [x]; field_simp [hCV.ne']; ring
      exact (ged_le_cost hCV.le hCE.le P0).trans hcost.le
    · rw [ged_eq_sInf]
      obtain ⟨P₀⟩ := EditPath.nonempty G.toEmbeddedGraph H.toEmbeddedGraph
      refine le_csInf ⟨P₀.cost C_V C_E, ?_⟩ ?_
      · exact ⟨P₀, rfl⟩
      · rintro c ⟨P, rfl⟩
        have hVG : G.vertices = {pt1 0, pt1 L} := rfl
        have hEG : G.edges = {s(pt1 0, pt1 L)} := rfl
        have hEH : H.edges = {s(pt1 x, pt1 (L + x))} := rfl
        cases hpe : P.edgeEnd (some s(pt1 0, pt1 L)) with
        | none =>
          have hlb := editPath_cost_ge_lower_bound hCV.le hCE.le P
          have hinv : P.inv.edgeEnd (some s(pt1 x, pt1 (L + x))) = none := by
            cases hi : P.inv.edgeEnd (some s(pt1 x, pt1 (L + x))) with
            | none => rfl
            | some e =>
              have heG := P.inv.mem_edges_of_edgeEnd_eq_some (by simp [hEH]) hi
              rw [hEG, Finset.mem_singleton] at heG; subst heG
              have := (P.edgeEnd_inv_iff (by simp [hEG]) (by simp [hEH])).mpr hi
              rw [hpe] at this; exact absurd this (by simp)
          have hV_nn : 0 ≤ ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
              C_V * optDist (some u) (P.vertexEnd (some u)) :=
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCV.le (optDist_nonneg _ _)
          have hET_nn : 0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome),
              C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))| :=
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCE.le (abs_nonneg _)
          have hED : ∑ e ∈ G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone),
              C_E * edgeLen e = C_E * L := by
            have hf : G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone) = {s(pt1 0, pt1 L)} := by
              ext e
              simp only [Finset.mem_filter, hEG, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp [hpe]
            rw [hf, Finset.sum_singleton, edgeLen_mk, dist_pt1, zero_sub, abs_neg, abs_of_pos hL]
          have hEI : ∑ f ∈ H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone),
              C_E * edgeLen f = C_E * L := by
            have hf : H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone) =
                {s(pt1 x, pt1 (L + x))} := by
              ext f
              simp only [Finset.mem_filter, hEH, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp [hinv]
            rw [hf, Finset.sum_singleton, edgeLen_mk, dist_pt1,
              show x - (L + x) = -L by ring, abs_neg, abs_of_pos hL]
          linarith
        | some f =>
          have hfH := P.mem_edges_of_edgeEnd_eq_some (by simp [hEG]) hpe
          rw [hEH, Finset.mem_singleton] at hfH; subst hfH
          obtain ⟨a', b', ha', hb', hseq⟩ := P.edgeEnd_eq_some_endpoints (by simp [hEG]) hpe
          have hsplit := editPath_cost_ge_orbit_sum hCV.le hCE.le P
          have hvb_nn : 0 ≤ ∑ v ∈ H.vertices.filter (fun v ↦ (P.inv.vertexEnd (some v)).isNone),
              P.inv.vertexOrbitCost C_V (some v) :=
            Finset.sum_nonneg fun _ _ ↦ P.inv.vertexOrbitCost_nonneg hCV.le _
          have heb_nn : 0 ≤ ∑ f' ∈ H.edges.filter (fun f' ↦ (P.inv.edgeEnd (some f')).isNone),
              P.inv.edgeOrbitCost C_E (some f') :=
            Finset.sum_nonneg fun _ _ ↦ P.inv.edgeOrbitCost_nonneg hCE.le _
          rw [hVG, hEG, Finset.sum_pair hu_ne, Finset.sum_singleton] at hsplit
          have hdich := oneDim_edge_orbit_dichotomy hCV.le hCE.le P (by simp [hEG]) (by simp [hL])
            (hseq ▸ hpe) ha' hb'
          have hab_abs : |b' 0 - a' 0| = L := by
            rcases Sym2.eq_iff.mp hseq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [abs_of_pos hL]
            · simp [show x - (L + x) = -L by ring, abs_of_pos hL]
          rcases hdich with hflip | ⟨hord, hnoflip⟩
          · have he_nn : 0 ≤ P.edgeOrbitCost C_E (some s(pt1 0, pt1 L)) :=
              P.edgeOrbitCost_nonneg hCE.le _
            rw [hab_abs] at hflip
            simp only [pt1_apply, sub_zero] at hflip
            linarith
          · rcases Sym2.eq_iff.mp hseq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [pt1_apply, sub_zero, abs_of_pos hx,
                show L + x - L = x by ring] at hnoflip
              have : (C_V + C_E) * (x + x) = (1 + C_E / C_V) * D := by
                simp only [x]; field_simp [hCV.ne']; ring
              linarith
            · simp only [pt1_apply] at hord
              linarith
  refine ⟨G, H, hggd, hged, ?_⟩
  rw [hggd, hged]
  nlinarith [div_pos hCE hCV]

end Papers.arxiv_2209_12869
