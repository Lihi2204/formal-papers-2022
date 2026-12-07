module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14721.PolyhedralUnfolding
public import Papers.arxiv_2212_14721.TriangleOverlap

/-!
# Combinatorial $\texttt{Z}$-Cut Spanning Trees and Unfolded Two-Hinge Face Overlap

Formalizes the four-vertex $\texttt{Z}$-path $a_1 - a_2 - a_3 - a_4$ around a corner dart $d_0$ of
a combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D`, proves the existence of a
$\texttt{Z}$-cut spanning tree `T ≤ M.graph`, and proves that any isometric planar edge-unfolding
`IsPlanarUnfolding R T ι` along a $\texttt{Z}$-cut tree places the unfolded adjacent face
`zAdjFace M d₀` at the exact two-hinge positions `twoHingeA2` and `twoHingeA3` and produces planar
face overlap `HasFaceOverlap R ι` whenever the special triangle conditions of Section 3 hold
(`arXiv:2212.14721v2`, Section 2 Steps (8)–(10) and Section 3 Conditions 1–3, lines 273–356)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_14721.zVert1`, `Papers.arxiv_2212_14721.zVert2`,
  `Papers.arxiv_2212_14721.zCornerDart`, `Papers.arxiv_2212_14721.zVert3`,
  `Papers.arxiv_2212_14721.zAdjFace`, `Papers.arxiv_2212_14721.zVert4`:
  the four vertices $a_1, a_2, a_3, a_4$, corner dart $e_0$, and adjacent face $F'$ of the
  $\texttt{Z}$-path.
* `Papers.arxiv_2212_14721.zPath_verts_nodup`, `Papers.arxiv_2212_14721.zPath_face_ne`:
  pairwise distinctness of $[a_1, a_2, a_3, a_4]$ and distinctness of $F \ne F'$.
* `Papers.arxiv_2212_14721.IsZCutTree`, `Papers.arxiv_2212_14721.exists_isZCutTree`:
  specification and existence of a spanning cut-tree $T \le M.\mathrm{graph}$ containing the
  $\texttt{Z}$-path with no other edges of $T$ incident to $a_1$ or $a_2$.
* `Papers.arxiv_2212_14721.IsZCutTree.unfolded_twoHinge_eq`:
  proves that in any isometric planar unfolding `IsPlanarUnfolding R T ι` along `IsZCutTree M d₀ T`,
  the unfolded vertices $\iota(F')(R.v(a_2))$ and $\iota(F')(R.v(a_3))$ of the adjacent face
  $F' = \mathrm{zAdjFace}(M, d_0)$ are given by `twoHingeA2` and `twoHingeA3` with curvature
  angles $\omega_1 = R.\mathrm{vertexCurvature}(a_1)$ and
  $\omega_2 = R.\mathrm{vertexCurvature}(a_2)$.
* `Papers.arxiv_2212_14721.IsZCutTree.hasFaceOverlap_of_isPlanarUnfolding`:
  proves that whenever the Section 3 conditions hold at $d_0$ (angle at $a_2$ at most $\pi / 3$,
  $\|v(a_1) - v(a_2)\| \le \|v(a_3) - v(a_2)\|$, and curvatures at $a_1, a_2$ in $(0, \pi / 9)$),
  every planar unfolding along `IsZCutTree M d₀ T` overlaps (`HasFaceOverlap R ι`).

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 2 Steps (8)–(10)
(lines 273–292) and Section 3 Conditions 1–3 (lines 298–356).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm

section ZCutTree

variable {D : Type} [Fintype D] (M : SimpleGraph.PolyhedralMap D) (d₀ : D)

/-- First vertex $a_1$ of the $\texttt{Z}$-path starting at corner dart $d_0$. -/
def zVert1 : M.Vert := M.vertOf d₀

/-- Definitional expansion of `zVert1`. -/
theorem zVert1_def : zVert1 M d₀ = M.vertOf d₀ := rfl

/-- Second vertex $a_2$ of the $\texttt{Z}$-path (the opposite endpoint of $d_0$). -/
def zVert2 : M.Vert := M.vertOf (M.inv d₀)

/-- Definitional expansion of `zVert2`. -/
theorem zVert2_def : zVert2 M d₀ = M.vertOf (M.inv d₀) := rfl

/-- The corner dart $e_0 = \mathrm{rot}^{-1}(\mathrm{inv}(d_0))$ at $a_2$ in face
$F = M.\mathrm{faceOf}(d_0)$ pointing along the next boundary edge $a_2 a_3$. -/
def zCornerDart : D := M.rot⁻¹ (M.inv d₀)

/-- Definitional expansion of `zCornerDart`. -/
theorem zCornerDart_def : zCornerDart M d₀ = M.rot⁻¹ (M.inv d₀) := rfl

/-- Third vertex $a_3$ of the $\texttt{Z}$-path (the endpoint of `zCornerDart M d₀` opposite
$a_2$). -/
def zVert3 : M.Vert := M.vertOf (M.inv (zCornerDart M d₀))

/-- Definitional expansion of `zVert3`. -/
theorem zVert3_def : zVert3 M d₀ = M.vertOf (M.inv (zCornerDart M d₀)) := rfl

/-- The adjacent face $F'$ across the edge $a_2 a_3$ from $F = M.\mathrm{faceOf}(d_0)$. -/
def zAdjFace : M.Face := M.faceOf (M.inv (zCornerDart M d₀))

/-- Definitional expansion of `zAdjFace`. -/
theorem zAdjFace_def : zAdjFace M d₀ = M.faceOf (M.inv (zCornerDart M d₀)) := rfl

/-- Fourth vertex $a_4$ of the $\texttt{Z}$-path, adjacent to $a_3$ along the face $F'$ and
distinct from $a_2$. -/
def zVert4 : M.Vert := M.vertOf (M.inv (M.rot (M.inv (zCornerDart M d₀))))

/-- Definitional expansion of `zVert4`. -/
theorem zVert4_def :
    zVert4 M d₀ = M.vertOf (M.inv (M.rot (M.inv (zCornerDart M d₀)))) := rfl

@[simp]
theorem vertOf_zCornerDart : M.vertOf (zCornerDart M d₀) = zVert2 M d₀ :=
  M.vertOf_rot_inv (M.inv d₀)

@[simp]
theorem faceRot_zCornerDart : M.faceRot (zCornerDart M d₀) = d₀ := by
  rw [M.faceRot_def, zCornerDart_def]
  simp

@[simp]
theorem faceOf_zCornerDart : M.faceOf (zCornerDart M d₀) = M.faceOf d₀ := by
  rw [← M.faceOf_faceRot (zCornerDart M d₀), faceRot_zCornerDart]

@[simp]
theorem prevCornerVert_zCornerDart : prevCornerVert M (zCornerDart M d₀) = zVert3 M d₀ := rfl

@[simp]
theorem nextCornerVert_zCornerDart : nextCornerVert M (zCornerDart M d₀) = zVert1 M d₀ := by
  rw [nextCornerVert_eq_vertOf_faceRot, faceRot_zCornerDart, zVert1_def]

theorem incident_zVert1_faceOf : M.Incident (zVert1 M d₀) (M.faceOf d₀) :=
  M.incident_vertOf_faceOf d₀

theorem incident_zVert2_faceOf : M.Incident (zVert2 M d₀) (M.faceOf d₀) := by
  rw [← vertOf_zCornerDart, ← faceOf_zCornerDart]
  exact M.incident_vertOf_faceOf (zCornerDart M d₀)

theorem incident_zVert3_faceOf : M.Incident (zVert3 M d₀) (M.faceOf d₀) := by
  rw [zVert3, ← faceOf_zCornerDart]
  exact M.incident_vertOf_inv_faceOf (zCornerDart M d₀)

theorem incident_zVert2_zAdjFace : M.Incident (zVert2 M d₀) (zAdjFace M d₀) := by
  have h := M.incident_vertOf_inv_faceOf (M.inv (zCornerDart M d₀))
  rwa [M.inv_inv, vertOf_zCornerDart] at h

theorem incident_zVert3_zAdjFace : M.Incident (zVert3 M d₀) (zAdjFace M d₀) :=
  M.incident_vertOf_faceOf (M.inv (zCornerDart M d₀))

theorem incident_zVert4_zAdjFace : M.Incident (zVert4 M d₀) (zAdjFace M d₀) := by
  have h := M.incident_vertOf_faceOf (M.faceRot (M.inv (zCornerDart M d₀)))
  rwa [M.faceOf_faceRot] at h

/-- First edge $a_1 \sim a_2$ of the $\texttt{Z}$-path in `M.graph`. -/
theorem zPath_adj_12 : M.graph.Adj (zVert1 M d₀) (zVert2 M d₀) :=
  M.graph_adj_of_dart d₀

/-- Second edge $a_2 \sim a_3$ of the $\texttt{Z}$-path in `M.graph`. -/
theorem zPath_adj_23 : M.graph.Adj (zVert2 M d₀) (zVert3 M d₀) := by
  rw [← vertOf_zCornerDart, zVert3]
  exact M.graph_adj_of_dart (zCornerDart M d₀)

/-- Third edge $a_3 \sim a_4$ of the $\texttt{Z}$-path in `M.graph`. -/
theorem zPath_adj_34 : M.graph.Adj (zVert3 M d₀) (zVert4 M d₀) := by
  have h := M.graph_adj_of_dart (M.rot (M.inv (zCornerDart M d₀)))
  rwa [M.vertOf_rot] at h

/-- The face $F = M.\mathrm{faceOf}(d_0)$ and the adjacent face $F' = \mathrm{zAdjFace}(M, d_0)$
across edge $a_2 a_3$ are distinct. -/
theorem zPath_face_ne : M.faceOf d₀ ≠ zAdjFace M d₀ := by
  rw [← faceOf_zCornerDart, zAdjFace]
  exact fun h ↦ M.dual_no_loops (zCornerDart M d₀) (M.faceOf_eq_iff.mp h)

theorem zVert1_ne_zVert2 : zVert1 M d₀ ≠ zVert2 M d₀ :=
  (M.vertOf_inv_ne d₀).symm

theorem zVert2_ne_zVert3 : zVert2 M d₀ ≠ zVert3 M d₀ := by
  rw [← vertOf_zCornerDart, zVert3]
  exact (M.vertOf_inv_ne (zCornerDart M d₀)).symm

theorem zVert3_ne_zVert4 : zVert3 M d₀ ≠ zVert4 M d₀ := by
  have h := (M.vertOf_inv_ne (M.rot (M.inv (zCornerDart M d₀)))).symm
  rwa [M.vertOf_rot] at h

theorem zVert1_ne_zVert3 : zVert1 M d₀ ≠ zVert3 M d₀ := by
  intro hEq
  have hsc1 : M.rot.SameCycle (M.inv d₀) (zCornerDart M d₀) :=
    M.vertOf_eq_iff.mp (vertOf_zCornerDart M d₀).symm
  have hsc2 : M.rot.SameCycle (M.inv (M.inv d₀)) (M.inv (zCornerDart M d₀)) := by
    rw [M.inv_inv]; exact M.vertOf_eq_iff.mp hEq
  have hpar : M.inv d₀ = zCornerDart M d₀ := M.no_parallel _ _ hsc1 hsc2
  have hfix : M.rot (M.inv d₀) = M.inv d₀ := by
    calc M.rot (M.inv d₀) = M.rot (zCornerDart M d₀) := by rw [← hpar]
      _ = M.inv d₀ := by simp [zCornerDart]
  exact M.rot_ne_self (M.inv d₀) hfix

theorem zVert2_ne_zVert4 : zVert2 M d₀ ≠ zVert4 M d₀ := by
  intro hEq
  set d₁ := M.inv (zCornerDart M d₀)
  have hsc1 : M.rot.SameCycle d₁ (M.rot d₁) := M.vertOf_eq_iff.mp (M.vertOf_rot d₁).symm
  have hsc2 : M.rot.SameCycle (M.inv d₁) (M.inv (M.rot d₁)) := by
    apply M.vertOf_eq_iff.mp
    calc M.vertOf (M.inv d₁) = zVert2 M d₀ := by
          dsimp only [d₁]; rw [M.inv_inv, vertOf_zCornerDart]
      _ = zVert4 M d₀ := hEq
  exact M.rot_ne_self d₁ (M.no_parallel _ _ hsc1 hsc2).symm

theorem zVert1_ne_zVert4 : zVert1 M d₀ ≠ zVert4 M d₀ := by
  intro hEq
  rcases M.common_verts_subsingleton_or_pair (zPath_face_ne M d₀)
    (incident_zVert1_faceOf M d₀) (hEq.symm ▸ incident_zVert4_zAdjFace M d₀)
    (incident_zVert2_faceOf M d₀) (incident_zVert2_zAdjFace M d₀)
    (incident_zVert3_faceOf M d₀) (incident_zVert3_zAdjFace M d₀) with h12 | h13 | h23
  · exact zVert1_ne_zVert2 M d₀ h12
  · exact zVert1_ne_zVert3 M d₀ h13
  · exact zVert2_ne_zVert3 M d₀ h23

/-- The four vertices `[a₁, a₂, a₃, a₄]` of the $\texttt{Z}$-path are pairwise distinct. -/
theorem zPath_verts_nodup :
    ([zVert1 M d₀, zVert2 M d₀, zVert3 M d₀, zVert4 M d₀] : List M.Vert).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_or, not_false_eq_true, and_true]
  exact ⟨⟨zVert1_ne_zVert2 M d₀, zVert1_ne_zVert3 M d₀, zVert1_ne_zVert4 M d₀⟩,
    ⟨zVert2_ne_zVert3 M d₀, zVert2_ne_zVert4 M d₀⟩, zVert3_ne_zVert4 M d₀⟩

/-- A spanning tree `T ≤ M.graph` is a **$\texttt{Z}$-cut tree** for corner dart $d_0$ if `T` is a
tree containing the $\texttt{Z}$-path edges $a_1 a_2$, $a_2 a_3$, $a_3 a_4$ such that $a_1$ is a
leaf of `T` incident only to $a_1 a_2$ and $a_2$ has degree $2$ in `T` incident only to $a_1 a_2$
and $a_2 a_3$. -/
def IsZCutTree (T : SimpleGraph M.Vert) : Prop :=
  T ≤ M.graph ∧
  T.IsTree ∧
  T.Adj (zVert1 M d₀) (zVert2 M d₀) ∧
  T.Adj (zVert2 M d₀) (zVert3 M d₀) ∧
  T.Adj (zVert3 M d₀) (zVert4 M d₀) ∧
  (∀ w : M.Vert, T.Adj (zVert1 M d₀) w ↔ w = zVert2 M d₀) ∧
  (∀ w : M.Vert, T.Adj (zVert2 M d₀) w ↔ w = zVert1 M d₀ ∨ w = zVert3 M d₀)

/-- Definitional expansion of `IsZCutTree`. -/
theorem isZCutTree_def (T : SimpleGraph M.Vert) :
    IsZCutTree M d₀ T =
      (T ≤ M.graph ∧
        T.IsTree ∧
        T.Adj (zVert1 M d₀) (zVert2 M d₀) ∧
        T.Adj (zVert2 M d₀) (zVert3 M d₀) ∧
        T.Adj (zVert3 M d₀) (zVert4 M d₀) ∧
        (∀ w : M.Vert, T.Adj (zVert1 M d₀) w ↔ w = zVert2 M d₀) ∧
        (∀ w : M.Vert, T.Adj (zVert2 M d₀) w ↔ w = zVert1 M d₀ ∨ w = zVert3 M d₀)) := rfl

/-- Characterization of `IsZCutTree`. -/
@[simp, grind =]
theorem isZCutTree_iff {T : SimpleGraph M.Vert} :
    IsZCutTree M d₀ T ↔
      T ≤ M.graph ∧
      T.IsTree ∧
      T.Adj (zVert1 M d₀) (zVert2 M d₀) ∧
      T.Adj (zVert2 M d₀) (zVert3 M d₀) ∧
      T.Adj (zVert3 M d₀) (zVert4 M d₀) ∧
      (∀ w : M.Vert, T.Adj (zVert1 M d₀) w ↔ w = zVert2 M d₀) ∧
      (∀ w : M.Vert, T.Adj (zVert2 M d₀) w ↔ w = zVert1 M d₀ ∨ w = zVert3 M d₀) := Iff.rfl

/-- In any $\texttt{Z}$-cut tree, the edge $a_1 a_3$ is not cut (`¬ T.Adj a₁ a₃`), so the triangle
$a_1 a_2 a_3$ remains attached to the rest of the unfolding along $a_1 a_3$. -/
theorem IsZCutTree.not_adj_zVert1_zVert3 {T : SimpleGraph M.Vert}
    (hT : IsZCutTree M d₀ T) :
    ¬ T.Adj (zVert1 M d₀) (zVert3 M d₀) := by
  rw [hT.2.2.2.2.2.1 (zVert3 M d₀)]
  exact (zVert2_ne_zVert3 M d₀).symm

private lemma not_reachable_of_forall_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : ∀ w : V, ¬ G.Adj v w) : ¬ G.Reachable u v := by
  rintro ⟨p⟩
  cases p.reverse with
  | nil => exact hne rfl
  | @cons _ w _ hadj _ => exact hiso w hadj

/-- **Existence of a $\texttt{Z}$-Cut Spanning Tree**:
for every combinatorial polyhedral map `M` and every corner dart `d₀ : D`, there exists a
spanning cut-tree `T ≤ M.graph` satisfying `IsZCutTree M d₀ T`. -/
theorem exists_isZCutTree : ∃ T : SimpleGraph M.Vert, IsZCutTree M d₀ T := by
  classical
  set a₁ := zVert1 M d₀
  set a₂ := zVert2 M d₀
  set a₃ := zVert3 M d₀
  set a₄ := zVert4 M d₀
  have h12 : a₁ ≠ a₂ := zVert1_ne_zVert2 M d₀
  have h23 : a₂ ≠ a₃ := zVert2_ne_zVert3 M d₀
  have h34 : a₃ ≠ a₄ := zVert3_ne_zVert4 M d₀
  have h13 : a₁ ≠ a₃ := zVert1_ne_zVert3 M d₀
  have h24 : a₂ ≠ a₄ := zVert2_ne_zVert4 M d₀
  have h14 : a₁ ≠ a₄ := zVert1_ne_zVert4 M d₀
  let H₁ : SimpleGraph M.Vert := SimpleGraph.edge a₁ a₂
  let H₂ : SimpleGraph M.Vert := H₁ ⊔ SimpleGraph.edge a₂ a₃
  let H₀ : SimpleGraph M.Vert := H₂ ⊔ SimpleGraph.edge a₃ a₄
  have hH₁_acyc : H₁.IsAcyclic := by
    have hbot : (⊥ : SimpleGraph M.Vert).IsAcyclic := SimpleGraph.isAcyclic_bot
    have hnr : ¬ (⊥ : SimpleGraph M.Vert).Reachable a₁ a₂ :=
      not_reachable_of_forall_not_adj h12 (by simp)
    simpa [H₁] using hbot.sup_edge_of_not_reachable hnr
  have hH₂_acyc : H₂.IsAcyclic := by
    refine hH₁_acyc.sup_edge_of_not_reachable (not_reachable_of_forall_not_adj h23 fun w hw ↦ ?_)
    rw [SimpleGraph.edge_adj] at hw
    rcases hw.1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h13 h.symm
    · exact h23 h.symm
  have hH₀_acyc : H₀.IsAcyclic := by
    refine hH₂_acyc.sup_edge_of_not_reachable (not_reachable_of_forall_not_adj h34 fun w hw ↦ ?_)
    rcases hw with hw | hw <;> rw [SimpleGraph.edge_adj] at hw
    · rcases hw.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h14 h.symm
      · exact h24 h.symm
    · rcases hw.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h24 h.symm
      · exact h34 h.symm
  let G_rest : SimpleGraph M.Vert :=
    SimpleGraph.fromEdgeSet {e ∈ M.graph.edgeSet | a₁ ∉ e ∧ a₂ ∉ e}
  let G' : SimpleGraph M.Vert := H₀ ⊔ G_rest
  have hH₀_le : H₀ ≤ M.graph := by
    intro x y hxy
    rcases hxy with (h | h) | h <;> rw [SimpleGraph.edge_adj] at h
    · rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zPath_adj_12 M d₀
      · exact (zPath_adj_12 M d₀).symm
    · rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zPath_adj_23 M d₀
      · exact (zPath_adj_23 M d₀).symm
    · rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zPath_adj_34 M d₀
      · exact (zPath_adj_34 M d₀).symm
  have hGrest_le : G_rest ≤ M.graph := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    exact hxy.1.1
  have hG'_le : G' ≤ M.graph := sup_le hH₀_le hGrest_le
  have hH₀_adj12 : H₀.Adj a₁ a₂ :=
    Or.inl (Or.inl ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h12⟩))
  have hH₀_adj23 : H₀.Adj a₂ a₃ :=
    Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h23⟩))
  have hH₀_adj34 : H₀.Adj a₃ a₄ :=
    Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, h34⟩)
  have hG'_adj_a1 : ∀ w : M.Vert, G'.Adj a₁ w → w = a₂ := by
    intro w hw
    rcases hw with ((h1 | h2) | h3) | hrest
    · rw [SimpleGraph.edge_adj] at h1
      rcases h1.1 with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact (h12 h).elim
    · rw [SimpleGraph.edge_adj] at h2
      rcases h2.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact (h12 h).elim
      · exact (h13 h).elim
    · rw [SimpleGraph.edge_adj] at h3
      rcases h3.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact (h13 h).elim
      · exact (h14 h).elim
    · rw [SimpleGraph.fromEdgeSet_adj] at hrest
      exact (hrest.1.2.1 (Sym2.mem_mk_left a₁ w)).elim
  have hG'_adj_a2 : ∀ w : M.Vert, G'.Adj a₂ w → w = a₁ ∨ w = a₃ := by
    intro w hw
    rcases hw with ((h1 | h2) | h3) | hrest
    · rw [SimpleGraph.edge_adj] at h1
      rcases h1.1 with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (h12 h.symm).elim
      · exact Or.inl rfl
    · rw [SimpleGraph.edge_adj] at h2
      rcases h2.1 with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact Or.inr rfl
      · exact (h23 h).elim
    · rw [SimpleGraph.edge_adj] at h3
      rcases h3.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact (h23 h).elim
      · exact (h24 h).elim
    · rw [SimpleGraph.fromEdgeSet_adj] at hrest
      exact (hrest.1.2.2 (Sym2.mem_mk_left a₂ w)).elim
  have hG'_conn : G'.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G').mpr ⟨a₃, fun v ↦ ?_⟩
    have hG'_adj12 : G'.Adj a₁ a₂ := Or.inl hH₀_adj12
    have hG'_adj23 : G'.Adj a₂ a₃ := Or.inl hH₀_adj23
    by_cases hv1 : v = a₁
    · subst hv1
      exact (SimpleGraph.Adj.reachable hG'_adj23.symm).trans
        (SimpleGraph.Adj.reachable hG'_adj12.symm)
    · by_cases hv2 : v = a₂
      · subst hv2
        exact SimpleGraph.Adj.reachable hG'_adj23.symm
      · let S : Set M.Vert := {a₁, a₂}
        have hpre_S : (M.graph.induce Sᶜ).Preconnected := by
          apply (SimpleGraph.isVertexConnected_iff.mp M.vertexConnected_three).2
          have hle : S.encard ≤ 2 := by
            calc S.encard ≤ ({a₂} : Set M.Vert).encard + 1 := Set.encard_insert_le {a₂} a₁
              _ = 2 := by rw [Set.encard_singleton]; rfl
          exact lt_of_le_of_lt hle (by decide)
        have ha₃_out : a₃ ∈ Sᶜ := by
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨h13.symm, h23.symm⟩
        have hv_out : v ∈ Sᶜ := by
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hv1, hv2⟩
        obtain ⟨p⟩ := hpre_S ⟨a₃, ha₃_out⟩ ⟨v, hv_out⟩
        have hwalk : ∀ {x y : {u : M.Vert // u ∈ Sᶜ}},
            (M.graph.induce Sᶜ).Walk x y → G'.Reachable x.1 y.1 := by
          intro x y q
          induction q with
          | nil => exact SimpleGraph.Reachable.rfl
          | @cons x y z hadj r ih =>
            have hx_not : x.1 ≠ a₁ ∧ x.1 ≠ a₂ := by
              simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                not_or] using x.2
            have hy_not : y.1 ≠ a₁ ∧ y.1 ≠ a₂ := by
              simpa only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                not_or] using y.2
            have hadj_M : M.graph.Adj x.1 y.1 := hadj
            have hadj_rest : G_rest.Adj x.1 y.1 := by
              rw [SimpleGraph.fromEdgeSet_adj]
              refine ⟨⟨hadj_M, ?_, ?_⟩, hadj_M.ne⟩
              · simp [Sym2.mem_iff, hx_not.1.symm, hy_not.1.symm]
              · simp [Sym2.mem_iff, hx_not.2.symm, hy_not.2.symm]
            exact (SimpleGraph.Adj.reachable (Or.inr hadj_rest)).trans ih
        exact hwalk p
  obtain ⟨T, hH₀T, hTmax⟩ :=
    G'.exists_maximal_isAcyclic_of_le_isAcyclic (le_sup_left : H₀ ≤ G') hH₀_acyc
  have hT_le_G' : T ≤ G' := hTmax.1.1
  have hT_tree : T.IsTree := (hG'_conn.maximal_le_isAcyclic_iff_isTree hT_le_G').mp hTmax
  have hT_adj12 : T.Adj a₁ a₂ := hH₀T hH₀_adj12
  have hT_adj23 : T.Adj a₂ a₃ := hH₀T hH₀_adj23
  have hT_adj34 : T.Adj a₃ a₄ := hH₀T hH₀_adj34
  refine ⟨T, hT_le_G'.trans hG'_le, hT_tree, hT_adj12, hT_adj23, hT_adj34,
    fun w ↦ ⟨fun hw ↦ hG'_adj_a1 w (hT_le_G' hw), fun hEq ↦ hEq ▸ hT_adj12⟩,
    fun w ↦ ⟨fun hw ↦ hG'_adj_a2 w (hT_le_G' hw), fun hOr ↦ ?_⟩⟩
  rcases hOr with rfl | rfl
  · exact hT_adj12.symm
  · exact hT_adj23

/-! ### 2. Unfolded Two-Hinge Positions and Face Overlap for $\texttt{Z}$-Cut Trees -/

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma not_collinear_of_det2D_pos {u v w : E2}
    (hdet : 0 < det2D (v - u) (w - u)) :
    ¬ Collinear ℝ ({u, v, w} : Set E2) := by
  intro hcol
  rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, w} : Set E2))] at hcol
  rcases hcol with ⟨z, hz⟩
  obtain ⟨t₁, ht₁⟩ := hz v (by simp)
  obtain ⟨t₂, ht₂⟩ := hz w (by simp)
  have hv : v - u = t₁ • z := by rw [ht₁, vadd_eq_add, add_sub_cancel_right]
  have hw : w - u = t₂ • z := by rw [ht₂, vadd_eq_add, add_sub_cancel_right]
  rw [hv, hw, det2D_smul_left, det2D_smul_right, det2D_self, mul_zero, mul_zero] at hdet
  exact lt_irrefl 0 hdet

private lemma not_collinear_of_det2D_pos_at_middle {p₁ p₂ p₃ : E2}
    (hdet : 0 < det2D (p₃ - p₂) (p₁ - p₂)) :
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E2) := by
  have hcol := not_collinear_of_det2D_pos hdet
  have hset : ({p₂, p₃, p₁} : Set E2) = {p₁, p₂, p₃} := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact hset ▸ hcol

private lemma rot2D_two_pi_add (θ : ℝ) (u : E2) :
    rot2D (2 * Real.pi + θ) u = rot2D θ u := by
  rw [add_comm]
  ext i; fin_cases i <;>
    simp [rot2D_ofLp_zero, rot2D_ofLp_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma rot2D_neg_triangleFrameE1 {p₁ p₂ p₃ : E2}
    (hdet : 0 < det2D (p₃ - p₂) (p₁ - p₂)) (φ : ℝ) :
    rot2D (-φ) (triangleFrameE1 p₁ p₂) =
      Real.cos φ • triangleFrameE1 p₁ p₂ + Real.sin φ • triangleFrameE2 p₁ p₂ p₃ := by
  have hcol : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E2) := not_collinear_of_det2D_pos_at_middle hdet
  set e₁ := triangleFrameE1 p₁ p₂
  set e₂ := triangleFrameE2 p₁ p₂ p₃
  have he₁ : ‖e₁‖ = 1 := norm_triangleFrameE1 hcol
  have he₂ : ‖e₂‖ = 1 := norm_triangleFrameE2 hcol
  have horth : ⟪e₁, e₂⟫ = 0 := inner_triangleFrameE1_triangleFrameE2 hcol
  have hL1 : 0 < ‖p₁ - p₂‖ := by
    rw [← dist_eq_norm, dist_pos]
    intro hEq; rw [hEq, sub_self, det2D_zero_right] at hdet; exact lt_irrefl 0 hdet
  have hL2 : 0 < ‖p₃ - p₂‖ := by
    rw [← dist_eq_norm, dist_pos]
    intro hEq; rw [hEq, sub_self, det2D_zero_left] at hdet; exact lt_irrefl 0 hdet
  set α₂ := InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂)
  have hsin_pos : 0 < Real.sin α₂ := by
    have hprod := sin_angle_mul_norm_mul_norm_eq_abs_det2D (p₃ - p₂) (p₁ - p₂)
    rw [InnerProductGeometry.angle_comm, abs_of_pos hdet] at hprod
    exact pos_of_mul_pos_left (hprod.symm ▸ hdet) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdet_expand :
      det2D (p₃ - p₂) (p₁ - p₂) = (‖p₁ - p₂‖ * (‖p₃ - p₂‖ * Real.sin α₂)) * det2D e₂ e₁ := by
    have hp1 := a1_sub_a2_eq_smul_triangleFrameE1 hcol
    have hp3 := a3_sub_a2_eq_comb_triangleFrame hcol
    change p₁ - p₂ = ‖p₁ - p₂‖ • e₁ at hp1
    change p₃ - p₂ = (‖p₃ - p₂‖ * Real.cos α₂) • e₁ + (‖p₃ - p₂‖ * Real.sin α₂) • e₂ at hp3
    conv_lhs => rw [hp1, hp3]
    rw [det2D_add_left, det2D_smul_left, det2D_smul_left, det2D_smul_right,
      det2D_smul_right, det2D_self]
    ring
  have hdet_pos : 0 < det2D e₂ e₁ := by
    have hcoeff : 0 < ‖p₁ - p₂‖ * (‖p₃ - p₂‖ * Real.sin α₂) :=
      mul_pos hL1 (mul_pos hL2 hsin_pos)
    exact pos_of_mul_pos_right (hdet_expand ▸ hdet) hcoeff.le
  have hdet_sq : det2D e₂ e₁ ^ 2 = 1 := by
    have hlag := inner_mul_inner_sub_sq_eq_det2D_sq e₂ e₁
    have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, horth]
    rw [h11, h22, h21] at hlag
    linarith
  have hdet_one : det2D e₂ e₁ = 1 := by
    nlinarith [sq_nonneg (det2D e₂ e₁ - 1)]
  have he₁_sq : e₁.ofLp 0 ^ 2 + e₁.ofLp 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he₁
    rwa [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
  have he₂_sq : e₂.ofLp 0 ^ 2 + e₂.ofLp 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he₂
    rwa [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this
  rw [det2D_def] at hdet_one
  have hsum_sq : (e₂.ofLp 0 - e₁.ofLp 1) ^ 2 + (e₂.ofLp 1 + e₁.ofLp 0) ^ 2 = 0 := by
    linear_combination he₂_sq + he₁_sq - 2 * hdet_one
  have he₂0 : e₂.ofLp 0 = e₁.ofLp 1 := by
    nlinarith [sq_nonneg (e₂.ofLp 0 - e₁.ofLp 1), sq_nonneg (e₂.ofLp 1 + e₁.ofLp 0)]
  have he₂1 : e₂.ofLp 1 = -e₁.ofLp 0 := by
    nlinarith [sq_nonneg (e₂.ofLp 0 - e₁.ofLp 1), sq_nonneg (e₂.ofLp 1 + e₁.ofLp 0)]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, rot2D_ofLp_zero, Real.cos_neg, Real.sin_neg, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, he₂0]
    ring
  · simp only [Fin.mk_one, rot2D_ofLp_one, Real.cos_neg, Real.sin_neg, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, he₂1]
    ring

private lemma rot2D_two_pi_sub_triangleFrameE1 {p₁ p₂ p₃ : E2}
    (hdet : 0 < det2D (p₃ - p₂) (p₁ - p₂)) (φ : ℝ) :
    rot2D (2 * Real.pi - φ) (triangleFrameE1 p₁ p₂) =
      Real.cos φ • triangleFrameE1 p₁ p₂ + Real.sin φ • triangleFrameE2 p₁ p₂ p₃ := by
  rw [show 2 * Real.pi - φ = 2 * Real.pi + (-φ) by ring, rot2D_two_pi_add,
    rot2D_neg_triangleFrameE1 hdet]

private lemma rot_pow_degree_eq (d : D) :
    (M.rot ^ M.degree (M.vertOf d)) d = d := by
  have hlen : (permCycleList M.rot d).length = M.degree (M.vertOf d) := by
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  rw [← hlen, permCycleList_pow_length]

private lemma rot_pow_degree_sub_one (d : D) :
    (M.rot ^ (M.degree (M.vertOf d) - 1)) d = M.rot⁻¹ d := by
  have hdeg : 3 ≤ M.degree (M.vertOf d) := M.three_le_degree (M.vertOf d)
  apply M.rot.injective
  rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M.degree (M.vertOf d)),
    rot_pow_degree_eq M d]
  exact (M.rot.apply_symm_apply d).symm

private lemma rot_apply_pow_degree_sub_two (d : D) :
    M.rot ((M.rot ^ (M.degree (M.vertOf d) - 2)) d) = M.rot⁻¹ d := by
  have hdeg : 3 ≤ M.degree (M.vertOf d) := M.three_le_degree (M.vertOf d)
  rw [← Perm.mul_apply, ← pow_succ',
    show M.degree (M.vertOf d) - 2 + 1 = M.degree (M.vertOf d) - 1 by omega,
    rot_pow_degree_sub_one M d]

/-- **Unfolded Two-Hinge Position Theorem for $\texttt{Z}$-Cut Trees**:
for any metric convex polyhedron `R : PolyhedralRealization M`, any corner dart `d₀ : D`, any
$\texttt{Z}$-cut spanning tree `T` (`IsZCutTree M d₀ T`), and any isometric planar edge-unfolding
`ι` (`IsPlanarUnfolding R T ι`), the unfolded positions of $a_2 = \mathrm{zVert2}(M, d_0)$ and
$a_3 = \mathrm{zVert3}(M, d_0)$ in the adjacent face $F' = \mathrm{zAdjFace}(M, d_0)$ equal
`twoHingeA2` and `twoHingeA3` applied to the unfolded triangle
$(p_1, p_2, p_3) = (\iota(F)(R.v(a_1)), \iota(F)(R.v(a_2)), \iota(F)(R.v(a_3)))$ with curvature
angles $\omega_1 = R.\mathrm{vertexCurvature}(a_1)$ and
$\omega_2 = R.\mathrm{vertexCurvature}(a_2)$. -/
theorem IsZCutTree.unfolded_twoHinge_eq {M : PolyhedralMap D} {d₀ : D}
    {R : PolyhedralRealization M} {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsZCutTree M d₀ T) (hι : IsPlanarUnfolding R T ι) :
    let F := M.faceOf d₀
    let F' := zAdjFace M d₀
    let a₁ := zVert1 M d₀
    let a₂ := zVert2 M d₀
    let a₃ := zVert3 M d₀
    let p₁ := ι F (R.v a₁)
    let p₂ := ι F (R.v a₂)
    let p₃ := ι F (R.v a₃)
    let ω₁ := R.vertexCurvature a₁
    let ω₂ := R.vertexCurvature a₂
    ι F' (R.v a₂) = twoHingeA2 p₁ p₂ p₃ ω₁ ∧
      ι F' (R.v a₃) = twoHingeA3 p₁ p₂ p₃ ω₁ ω₂ := by
  dsimp only
  set F := M.faceOf d₀
  set F' := zAdjFace M d₀
  set a₁ := zVert1 M d₀
  set a₂ := zVert2 M d₀
  set a₃ := zVert3 M d₀
  set e₀ := zCornerDart M d₀
  set p₁ := ι F (R.v a₁)
  set p₂ := ι F (R.v a₂)
  set p₃ := ι F (R.v a₃)
  set ω₁ := R.vertexCurvature a₁
  set ω₂ := R.vertexCurvature a₂
  have horient_e₀ : 0 < det2D (p₃ - p₂) (p₁ - p₂) := by
    have h := hι.oriented_corner e₀
    rwa [faceOf_zCornerDart, vertOf_zCornerDart, prevCornerVert_zCornerDart,
      nextCornerVert_zCornerDart] at h
  have hcol : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E2) :=
    not_collinear_of_det2D_pos_at_middle horient_e₀
  have hL1_eq : ‖p₁ - p₂‖ = ‖R.v a₁ - R.v a₂‖ :=
    hι.norm_sub_eq F (R.v_mem_faceSet (incident_zVert1_faceOf M d₀))
      (R.v_mem_faceSet (incident_zVert2_faceOf M d₀))
  have hL2_eq : ‖p₃ - p₂‖ = ‖R.v a₃ - R.v a₂‖ :=
    hι.norm_sub_eq F (R.v_mem_faceSet (incident_zVert3_faceOf M d₀))
      (R.v_mem_faceSet (incident_zVert2_faceOf M d₀))
  have hα₂_eq : InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) = R.cornerAngle e₀ := by
    rw [InnerProductGeometry.angle_comm]
    have h := hι.angle_corner_eq e₀
    rwa [faceOf_zCornerDart, vertOf_zCornerDart, prevCornerVert_zCornerDart,
      nextCornerVert_zCornerDart] at h
  -- Step 1: Uncut fan around a₁ = M.vertOf d₀
  let n₁ : ℕ := M.degree a₁
  have hn₁ : 3 ≤ n₁ := M.three_le_degree a₁
  have huncut₁ : ∀ k < n₁ - 1, ¬ isCutDart M T ((M.rot ^ (k + 1)) d₀) := by
    intro k hk hcut
    rw [isCutDart_iff] at hcut
    have hv_k : M.vertOf ((M.rot ^ (k + 1)) d₀) = a₁ :=
      M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    rw [hv_k, hT.2.2.2.2.2.1] at hcut
    have hpar : (M.rot ^ (k + 1)) d₀ = d₀ :=
      M.no_parallel _ _ (M.vertOf_eq_iff.mp hv_k) (M.vertOf_eq_iff.mp hcut)
    have hinj := injOn_rot_pow_range_degree M d₀
    have hk1_mem : k + 1 ∈ Finset.range n₁ := Finset.mem_range.mpr (by omega)
    have h0_mem : 0 ∈ Finset.range n₁ := Finset.mem_range.mpr (by omega)
    have : k + 1 = 0 := hinj hk1_mem h0_mem (by simpa using hpar)
    omega
  obtain ⟨hcenter₁, hray₁⟩ := unfolded_ray_rot_along_uncut_fan hι d₀ (n₁ - 1) huncut₁
  set dm₁ := (M.rot ^ (n₁ - 1)) d₀
  have hdm₁_eq : dm₁ = M.rot⁻¹ d₀ := rot_pow_degree_sub_one M d₀
  have hrot_dm₁ : M.rot dm₁ = d₀ := by rw [hdm₁_eq]; exact M.rot.apply_symm_apply d₀
  set y_mid := M.faceOf dm₁
  change ι y_mid (R.v a₁) = p₁ at hcenter₁
  have hy_mid_eq : y_mid = M.faceOf (M.inv d₀) := by
    calc M.faceOf dm₁ = M.faceOf (M.faceRot dm₁) := (M.faceOf_faceRot dm₁).symm
      _ = M.faceOf (M.inv (M.rot dm₁)) := rfl
      _ = M.faceOf (M.inv d₀) := by rw [hrot_dm₁]
  have hnext_dm₁ : nextCornerVert M dm₁ = a₂ := by
    rw [← prevCornerVert_rot, hrot_dm₁]; rfl
  have hvec_dm₁ : R.nextCornerVec dm₁ = R.prevCornerVec d₀ := by
    rw [← R.prevCornerVec_rot, hrot_dm₁]
  have hsum₁ : ∑ k ∈ Finset.range (n₁ - 1 + 1), R.cornerAngle ((M.rot ^ k) d₀) =
      2 * Real.pi - ω₁ := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    have hcurv := R.vertexCurvature_eq_sub_sum_range (d₀ := d₀) (x := a₁) rfl
    linarith
  rw [hnext_dm₁, hvec_dm₁, hsum₁] at hray₁
  change ‖R.prevCornerVec d₀‖⁻¹ • (ι y_mid (R.v a₂) - p₁) =
    rot2D (2 * Real.pi - ω₁) (‖R.prevCornerVec d₀‖⁻¹ • (p₂ - p₁)) at hray₁
  have hprev_d₀_norm : ‖R.prevCornerVec d₀‖ = ‖p₁ - p₂‖ := by
    rw [R.prevCornerVec_def, prevCornerVert_def, ← zVert2_def, ← zVert1_def, norm_sub_rev,
      hL1_eq]
  have hL1_pos : 0 < ‖p₁ - p₂‖ := by
    rw [← dist_eq_norm, dist_pos]
    intro hEq; rw [hEq, sub_self, det2D_zero_right] at horient_e₀; exact lt_irrefl 0 horient_e₀
  have hp₂_sub_p₁ : ‖R.prevCornerVec d₀‖⁻¹ • (p₂ - p₁) = -triangleFrameE1 p₁ p₂ := by
    rw [hprev_d₀_norm, triangleFrameE1_def, ← smul_neg, neg_sub]
  have hray₁_unit : ‖p₁ - p₂‖⁻¹ • (ι y_mid (R.v a₂) - p₁) =
      -(Real.cos ω₁ • triangleFrameE1 p₁ p₂ + Real.sin ω₁ • triangleFrameE2 p₁ p₂ p₃) := by
    rw [← hprev_d₀_norm, hray₁, hp₂_sub_p₁, ← neg_one_smul ℝ (triangleFrameE1 p₁ p₂),
      rot2D_smul, neg_one_smul, rot2D_two_pi_sub_triangleFrameE1 horient_e₀]
  have h_ymid_a₂ : ι y_mid (R.v a₂) = twoHingeA2 p₁ p₂ p₃ ω₁ := by
    have h1 := congrArg (‖p₁ - p₂‖ • ·) hray₁_unit
    rw [smul_smul, mul_inv_cancel₀ hL1_pos.ne', one_smul] at h1
    have hsub : ι y_mid (R.v a₂) = p₂ + (p₁ - p₂) + (ι y_mid (R.v a₂) - p₁) := by abel
    rw [hsub, a1_sub_a2_eq_smul_triangleFrameE1 hcol, h1, twoHingeA2_def]
    module
  -- Step 2: Uncut fan around a₂ = M.vertOf (M.inv d₀)
  set d₁ := M.inv d₀
  have hd₁_vert : M.vertOf d₁ = a₂ := rfl
  have hd₁_face : M.faceOf d₁ = y_mid := hy_mid_eq.symm
  let n₂ : ℕ := M.degree a₂
  have hn₂ : 3 ≤ n₂ := M.three_le_degree a₂
  have huncut₂ : ∀ k < n₂ - 2, ¬ isCutDart M T ((M.rot ^ (k + 1)) d₁) := by
    intro k hk hcut
    rw [isCutDart_iff] at hcut
    have hv_k : M.vertOf ((M.rot ^ (k + 1)) d₁) = a₂ :=
      M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    rw [hv_k, hT.2.2.2.2.2.2] at hcut
    have hinj := injOn_rot_pow_range_degree M d₁
    have hk1_mem : k + 1 ∈ Finset.range n₂ := Finset.mem_range.mpr (by omega)
    rcases hcut with h_a₁ | h_a₃
    · have hinv_d₁ : M.vertOf (M.inv d₁) = a₁ := by dsimp only [d₁, a₁, zVert1]; rw [M.inv_inv]
      have hpar : (M.rot ^ (k + 1)) d₁ = d₁ :=
        M.no_parallel _ _ (M.vertOf_eq_iff.mp hv_k)
          (M.vertOf_eq_iff.mp (h_a₁.trans hinv_d₁.symm))
      have h0_mem : 0 ∈ Finset.range n₂ := Finset.mem_range.mpr (by omega)
      have : k + 1 = 0 := hinj hk1_mem h0_mem (by simpa using hpar)
      omega
    · have he₀_eq : (M.rot ^ (n₂ - 1)) d₁ = e₀ := rot_pow_degree_sub_one M d₁
      have he₀_vert : M.vertOf e₀ = a₂ := vertOf_zCornerDart M d₀
      have hpar : (M.rot ^ (k + 1)) d₁ = (M.rot ^ (n₂ - 1)) d₁ := by
        rw [he₀_eq]
        exact M.no_parallel _ _ (M.vertOf_eq_iff.mp (hv_k.trans he₀_vert.symm))
          (M.vertOf_eq_iff.mp h_a₃)
      have hn1_mem : n₂ - 1 ∈ Finset.range n₂ := Finset.mem_range.mpr (by omega)
      have : k + 1 = n₂ - 1 := hinj hk1_mem hn1_mem hpar
      omega
  obtain ⟨hcenter₂, hray₂⟩ := unfolded_ray_rot_along_uncut_fan hι d₁ (n₂ - 2) huncut₂
  set dm₂ := (M.rot ^ (n₂ - 2)) d₁
  have hrot_dm₂ : M.rot dm₂ = e₀ := rot_apply_pow_degree_sub_two M d₁
  have hdm₂_face : M.faceOf dm₂ = F' := by
    calc M.faceOf dm₂ = M.faceOf (M.faceRot dm₂) := (M.faceOf_faceRot dm₂).symm
      _ = M.faceOf (M.inv (M.rot dm₂)) := rfl
      _ = F' := by rw [hrot_dm₂]; rfl
  have hnext_dm₂ : nextCornerVert M dm₂ = a₃ := by
    rw [← prevCornerVert_rot, hrot_dm₂, prevCornerVert_zCornerDart]
  have hvec_dm₂ : R.nextCornerVec dm₂ = R.prevCornerVec e₀ := by
    rw [← R.prevCornerVec_rot, hrot_dm₂]
  have ha₂_F' : ι F' (R.v a₂) = twoHingeA2 p₁ p₂ p₃ ω₁ := by
    calc ι F' (R.v a₂) = ι (M.faceOf dm₂) (R.v (M.vertOf d₁)) := by rw [hdm₂_face, hd₁_vert]
      _ = ι (M.faceOf d₁) (R.v (M.vertOf d₁)) := hcenter₂
      _ = twoHingeA2 p₁ p₂ p₃ ω₁ := by rw [hd₁_face, hd₁_vert, h_ymid_a₂]
  refine ⟨ha₂_F', ?_⟩
  have hsum₂ : ∑ k ∈ Finset.range (n₂ - 2 + 1), R.cornerAngle ((M.rot ^ k) d₁) =
      2 * Real.pi - ω₂ - R.cornerAngle e₀ := by
    have hsplit : n₂ = (n₂ - 2 + 1) + 1 := by omega
    have hcurv := R.vertexCurvature_eq_sub_sum_range (d₀ := d₁) (x := a₂) rfl
    change ω₂ = 2 * Real.pi - ∑ k ∈ Finset.range n₂, R.cornerAngle ((M.rot ^ k) d₁) at hcurv
    rw [hsplit, Finset.sum_range_succ] at hcurv
    have hlast : (M.rot ^ (n₂ - 2 + 1)) d₁ = e₀ := by
      rw [show n₂ - 2 + 1 = n₂ - 1 by omega]
      exact rot_pow_degree_sub_one M d₁
    rw [hlast] at hcurv
    linarith
  have hprev_d₁ : prevCornerVert M d₁ = a₁ := by
    dsimp only [d₁, a₁]
    rw [prevCornerVert_def, zVert1_def, M.inv_inv]
  have hprev_d₁_norm : ‖R.prevCornerVec d₁‖ = ‖p₁ - p₂‖ := by
    rw [R.prevCornerVec_def, hprev_d₁, hd₁_vert, hL1_eq]
  have hprev_e₀_norm : ‖R.prevCornerVec e₀‖ = ‖p₃ - p₂‖ := by
    rw [R.prevCornerVec_def, prevCornerVert_zCornerDart, vertOf_zCornerDart, hL2_eq]
  have hin_d₁ : ‖R.prevCornerVec d₁‖⁻¹ •
      (ι (M.faceOf d₁) (R.v (prevCornerVert M d₁)) - ι (M.faceOf d₁) (R.v (M.vertOf d₁))) =
      rot2D (2 * Real.pi - ω₁) (triangleFrameE1 p₁ p₂) := by
    rw [hd₁_face, hprev_d₁, hd₁_vert, hcenter₁, hprev_d₁_norm]
    have hneg := congrArg (-·) hray₁_unit
    rw [← smul_neg, neg_sub, neg_neg] at hneg
    rw [hneg, rot2D_two_pi_sub_triangleFrameE1 horient_e₀]
  rw [hin_d₁, hdm₂_face, hnext_dm₂, hd₁_vert, hd₁_face, h_ymid_a₂, hvec_dm₂, hprev_e₀_norm,
    hsum₂, ← hα₂_eq, ← rot2D_add] at hray₂
  have hang_rot :
      rot2D (2 * Real.pi - ω₂ - InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) +
        (2 * Real.pi - ω₁)) (triangleFrameE1 p₁ p₂) =
      Real.cos (InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) + ω₁ + ω₂) •
        triangleFrameE1 p₁ p₂ +
      Real.sin (InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) + ω₁ + ω₂) •
        triangleFrameE2 p₁ p₂ p₃ := by
    set θ := InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) + ω₁ + ω₂
    rw [show 2 * Real.pi - ω₂ - InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) +
        (2 * Real.pi - ω₁) = 2 * Real.pi + (2 * Real.pi - θ) by dsimp only [θ]; ring,
      rot2D_two_pi_add, rot2D_two_pi_sub_triangleFrameE1 horient_e₀]
  rw [hang_rot] at hray₂
  have hL2_pos : 0 < ‖p₃ - p₂‖ := by
    rw [← dist_eq_norm, dist_pos]
    intro hEq; rw [hEq, sub_self, det2D_zero_left] at horient_e₀; exact lt_irrefl 0 horient_e₀
  have h2 := congrArg (‖p₃ - p₂‖ • ·) hray₂
  rw [smul_smul, mul_inv_cancel₀ hL2_pos.ne', one_smul, smul_add, smul_smul, smul_smul] at h2
  rw [sub_eq_iff_eq_add.mp h2, twoHingeA3_def]
  module

/-- **Section 3 Main Lemma — $\texttt{Z}$-Cut Unfolding Overlap Theorem**:
if a metric convex polyhedron `R : PolyhedralRealization M` has a corner dart `d₀ : D` such that:
1. the angle at $a_2 = \mathrm{zVert2}(M, d_0)$ in face $F = M.\mathrm{faceOf}(d_0)$ satisfies
   `R.cornerAngle (zCornerDart M d₀) ≤ π / 3` and
   `‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤ ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖`, and
2. the vertex curvatures at $a_1 = \mathrm{zVert1}(M, d_0)$ and $a_2 = \mathrm{zVert2}(M, d_0)$
   satisfy `0 < R.vertexCurvature a₁ < π / 9` and `0 < R.vertexCurvature a₂ < π / 9`,
then for every $\texttt{Z}$-cut spanning tree `T` (`IsZCutTree M d₀ T`) and every isometric planar
edge-unfolding `ι` (`IsPlanarUnfolding R T ι`), the unfolded faces `M.faceOf d₀` and
`zAdjFace M d₀` overlap in their planar interiors (`HasFaceOverlap R ι`). -/
theorem IsZCutTree.hasFaceOverlap_of_isPlanarUnfolding {M : PolyhedralMap D} {d₀ : D}
    {R : PolyhedralRealization M} {T : SimpleGraph M.Vert}
    {ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsZCutTree M d₀ T) (hι : IsPlanarUnfolding R T ι)
    (hang_le : R.cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3)
    (hL : ‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤ ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖)
    (hω₁_pos : 0 < R.vertexCurvature (zVert1 M d₀))
    (hω₁_lt : R.vertexCurvature (zVert1 M d₀) < curvatureThreshold)
    (hω₂_pos : 0 < R.vertexCurvature (zVert2 M d₀))
    (hω₂_lt : R.vertexCurvature (zVert2 M d₀) < curvatureThreshold) :
    HasFaceOverlap R ι := by
  set F := M.faceOf d₀
  set F' := zAdjFace M d₀
  set a₁ := zVert1 M d₀
  set a₂ := zVert2 M d₀
  set a₃ := zVert3 M d₀
  set a₄ := zVert4 M d₀
  set e₀ := zCornerDart M d₀
  set p₁ := ι F (R.v a₁)
  set p₂ := ι F (R.v a₂)
  set p₃ := ι F (R.v a₃)
  set ω₁ := R.vertexCurvature a₁
  set ω₂ := R.vertexCurvature a₂
  obtain ⟨ha₂_F', ha₃_F'⟩ := hT.unfolded_twoHinge_eq hι
  have horient_e₀ : 0 < det2D (p₃ - p₂) (p₁ - p₂) := by
    have h := hι.oriented_corner e₀
    rwa [faceOf_zCornerDart, vertOf_zCornerDart, prevCornerVert_zCornerDart,
      nextCornerVert_zCornerDart] at h
  have hcol : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set E2) :=
    not_collinear_of_det2D_pos_at_middle horient_e₀
  have hα₂_eq : InnerProductGeometry.angle (p₁ - p₂) (p₃ - p₂) = R.cornerAngle e₀ := by
    rw [InnerProductGeometry.angle_comm]
    have h := hι.angle_corner_eq e₀
    rwa [faceOf_zCornerDart, vertOf_zCornerDart, prevCornerVert_zCornerDart,
      nextCornerVert_zCornerDart] at h
  have hL1_eq : ‖p₁ - p₂‖ = ‖R.v a₁ - R.v a₂‖ :=
    hι.norm_sub_eq F (R.v_mem_faceSet (incident_zVert1_faceOf M d₀))
      (R.v_mem_faceSet (incident_zVert2_faceOf M d₀))
  have hL2_eq : ‖p₃ - p₂‖ = ‖R.v a₃ - R.v a₂‖ :=
    hι.norm_sub_eq F (R.v_mem_faceSet (incident_zVert3_faceOf M d₀))
      (R.v_mem_faceSet (incident_zVert2_faceOf M d₀))
  have horient_inv_e₀ :
      0 < det2D (ι F' (R.v a₂) - ι F' (R.v a₃)) (ι F' (R.v a₄) - ι F' (R.v a₃)) := by
    have h := hι.oriented_corner (M.inv e₀)
    have hprev : prevCornerVert M (M.inv e₀) = a₂ := by
      rw [prevCornerVert_def, M.inv_inv, vertOf_zCornerDart]
    exact hprev ▸ h
  have hcol' : ¬ Collinear ℝ
      ({twoHingeA2 p₁ p₂ p₃ ω₁, twoHingeA3 p₁ p₂ p₃ ω₁ ω₂, ι F' (R.v a₄)} : Set E2) := by
    rw [← ha₂_F', ← ha₃_F']
    have h := not_collinear_of_det2D_pos horient_inv_e₀
    have hset : ({ι F' (R.v a₃), ι F' (R.v a₂), ι F' (R.v a₄)} : Set E2) =
        {ι F' (R.v a₂), ι F' (R.v a₃), ι F' (R.v a₄)} := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hset ▸ h
  refine ⟨F, F', zPath_face_ne M d₀, ?_⟩
  rw [hι.unfoldedFace_eq_convexHull F, hι.unfoldedFace_eq_convexHull F']
  refine twoHinge_open_polygons_overlap hcol (hα₂_eq ▸ hang_le)
    (by rw [hL1_eq, hL2_eq]; exact hL) hω₁_pos hω₁_lt hω₂_pos hω₂_lt hcol' ?_ ?_
  · rintro q (rfl | rfl | rfl)
    · exact ⟨R.v a₁, ⟨a₁, incident_zVert1_faceOf M d₀, rfl⟩, rfl⟩
    · exact ⟨R.v a₂, ⟨a₂, incident_zVert2_faceOf M d₀, rfl⟩, rfl⟩
    · exact ⟨R.v a₃, ⟨a₃, incident_zVert3_faceOf M d₀, rfl⟩, rfl⟩
  · rintro q (rfl | rfl | rfl)
    · rw [← ha₂_F']; exact ⟨R.v a₂, ⟨a₂, incident_zVert2_zAdjFace M d₀, rfl⟩, rfl⟩
    · rw [← ha₃_F']; exact ⟨R.v a₃, ⟨a₃, incident_zVert3_zAdjFace M d₀, rfl⟩, rfl⟩
    · exact ⟨R.v a₄, ⟨a₄, incident_zVert4_zAdjFace M d₀, rfl⟩, rfl⟩

end ZCutTree

end Papers.arxiv_2212_14721
