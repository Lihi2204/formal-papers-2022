module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.GesselViennot

/-!
# Planar Grid Networks and Path Matrices

This module develops the planar grid network `planarGrid`, edge-weight assignment `gridWeights`,
path matrix `gridPathMatrix`, and antitone path-sum characterization underlying Galvin and Zhang
(`main.tex`, Section 2.1).

## Main declarations

- `Papers.arxiv_2208_12375.planarGrid`, `Papers.arxiv_2208_12375.gridSource`,
  `Papers.arxiv_2208_12375.gridSink`, `Papers.arxiv_2208_12375.gridWeights`,
  `Papers.arxiv_2208_12375.gridPathMatrix`, `Papers.arxiv_2208_12375.planarGrid_isAcyclic`,
  `Papers.arxiv_2208_12375.gridPathMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2208_12375.gridPathMatrix_diag`,
  `Papers.arxiv_2208_12375.gridPartialPathWeight`,
  `Papers.arxiv_2208_12375.gridPathMatrix_eq_sum_antitone`,
  `Papers.arxiv_2208_12375.gridPathMatrix_three_one`.

## Source correspondence

- `main.tex`, Fig. `\label{fig1}`,
  and lines 265--341.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Digraph TauCeti Relation

section PlanarGrid

/-- The directed `(n + 1) × (n + 2)` planar grid network of Figure 1. -/
def planarGrid (n : ℕ) : Digraph (Fin (n + 1) × Fin (n + 2)) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
    (u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1)

/-- Definitional unfolding of `planarGrid`. -/
lemma planarGrid_def (n : ℕ) :
    planarGrid n =
      ⟨fun u v ↦
        (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
        (u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1)⟩ := rfl

/-- Adjacency characterization for `planarGrid`. -/
@[simp]
theorem planarGrid_adj (n : ℕ) (u v : Fin (n + 1) × Fin (n + 2)) :
    (planarGrid n).Adj u v ↔
      (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
      (u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1) := .rfl

/-- Horizontal arc constructor in `planarGrid`. -/
theorem planarGrid_adj_horiz {n : ℕ} (r : Fin (n + 1)) (c : Fin (n + 1)) :
    (planarGrid n).Adj (r, c.castSucc) (r, c.succ) := Or.inl ⟨rfl, rfl⟩

/-- Vertical arc constructor in `planarGrid` at 0-based position `(i, j)` with `j ≤ i`. -/
theorem planarGrid_adj_vert {n : ℕ} {i j : Fin n} (hji : j ≤ i) :
    (planarGrid n).Adj (i.succ, ⟨j.1 + 1, by omega⟩) (i.castSucc, ⟨j.1 + 1, by omega⟩) :=
  Or.inr ⟨rfl, rfl, Nat.succ_pos _, Nat.succ_le_succ hji⟩

/-- Source vertex `s_r = (r, 0)` on the left boundary of `planarGrid n`. -/
def gridSource (n : ℕ) (r : Fin (n + 1)) : Fin (n + 1) × Fin (n + 2) := (r, 0)

/-- Definitional unfolding of `gridSource`. -/
lemma gridSource_def (n : ℕ) (r : Fin (n + 1)) : gridSource n r = (r, 0) := rfl
/-- First coordinate of `gridSource`. -/
@[simp] theorem gridSource_fst (n : ℕ) (r : Fin (n + 1)) : (gridSource n r).1 = r := rfl
/-- Second coordinate of `gridSource`. -/
@[simp] theorem gridSource_snd (n : ℕ) (r : Fin (n + 1)) : (gridSource n r).2 = 0 := rfl
/-- Injectivity characterization for `gridSource`. -/
@[simp] theorem gridSource_inj {n : ℕ} {r₁ r₂ : Fin (n + 1)} :
    gridSource n r₁ = gridSource n r₂ ↔ r₁ = r₂ := by simp [gridSource_def]

/-- Sink vertex `t_r = (r, n + 1)` on the right boundary of `planarGrid n`. -/
def gridSink (n : ℕ) (r : Fin (n + 1)) : Fin (n + 1) × Fin (n + 2) := (r, Fin.last (n + 1))

/-- Definitional unfolding of `gridSink`. -/
lemma gridSink_def (n : ℕ) (r : Fin (n + 1)) : gridSink n r = (r, Fin.last (n + 1)) := rfl
/-- First coordinate of `gridSink`. -/
@[simp] theorem gridSink_fst (n : ℕ) (r : Fin (n + 1)) : (gridSink n r).1 = r := rfl
/-- Second coordinate of `gridSink`. -/
@[simp] theorem gridSink_snd (n : ℕ) (r : Fin (n + 1)) :
    (gridSink n r).2 = Fin.last (n + 1) := rfl
/-- Injectivity characterization for `gridSink`. -/
@[simp] theorem gridSink_inj {n : ℕ} {r₁ r₂ : Fin (n + 1)} :
    gridSink n r₁ = gridSink n r₂ ↔ r₁ = r₂ := by simp [gridSink_def]

private lemma planarGrid_potential_lt_of_adj {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (h : (planarGrid n).Adj u v) : (n - u.1.1) + u.2.1 < (n - v.1.1) + v.2.1 := by
  rw [planarGrid_adj] at h
  have hu : u.1.1 ≤ n := Nat.le_of_lt_succ u.1.isLt
  rcases h with ⟨hrow, _⟩ | ⟨_, hcol, _, _⟩
  · have : u.1.1 = v.1.1 := congrArg Fin.val hrow; omega
  · have : u.2.1 = v.2.1 := congrArg Fin.val hcol; omega

/-- The planar grid digraph `planarGrid n` is acyclic. -/
theorem planarGrid_isAcyclic (n : ℕ) : (planarGrid n).IsAcyclic := by
  rw [isAcyclic_iff]
  have hlt : ∀ {u v : Fin (n + 1) × Fin (n + 2)},
      TransGen (planarGrid n).Adj u v → (n - u.1.1) + u.2.1 < (n - v.1.1) + v.2.1 := by
    intro u v huv
    induction huv with
    | single h => exact planarGrid_potential_lt_of_adj h
    | tail _ h ih => exact ih.trans (planarGrid_potential_lt_of_adj h)
  intro v hv
  exact Nat.lt_irrefl _ (hlt hv)

/-- Edge-weight function on `planarGrid n`: `1` on horizontal edges, `A v.1 (u.2 - 1)` on
vertical edges. -/
def gridWeights {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin (n + 1) × Fin (n + 2)) (e : (planarGrid n).AdjHom u v) : R :=
  if h : u.1 = v.1 then 1
  else
    have he : u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1 :=
      ((planarGrid_adj n u v).mp e.down).resolve_left fun h1 ↦ h h1.1
    A ⟨v.1.1, by have := u.1.isLt; omega⟩ ⟨u.2.1 - 1, by have := u.1.isLt; omega⟩

/-- Definitional unfolding of `gridWeights`. -/
lemma gridWeights_def {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin (n + 1) × Fin (n + 2)) (e : (planarGrid n).AdjHom u v) :
    gridWeights A u v e =
      if h : u.1 = v.1 then 1
      else
        have he : u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1 :=
          ((planarGrid_adj n u v).mp e.down).resolve_left fun h1 ↦ h h1.1
        A ⟨v.1.1, by have := u.1.isLt; omega⟩ ⟨u.2.1 - 1, by have := u.1.isLt; omega⟩ := rfl

/-- Horizontal edges of `planarGrid n` carry weight `1` under `gridWeights`. -/
@[simp]
theorem gridWeights_horiz {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R)
    {u v : Fin (n + 1) × Fin (n + 2)} (huv : u.1 = v.1) (e : (planarGrid n).AdjHom u v) :
    gridWeights A u v e = 1 := by
  rw [gridWeights_def, dite_eq_left huv]

/-- Vertical edges of `planarGrid n` at `(i, j)` carry weight `A i j` under `gridWeights`. -/
@[simp]
theorem gridWeights_vert {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R)
    {i j : Fin n} (e : (planarGrid n).AdjHom (i.succ, ⟨j.1 + 1, by omega⟩)
      (i.castSucc, ⟨j.1 + 1, by omega⟩)) :
    gridWeights A (i.succ, ⟨j.1 + 1, by omega⟩) (i.castSucc, ⟨j.1 + 1, by omega⟩) e = A i j := by
  have hne : (i.succ : Fin (n + 1)) ≠ i.castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [gridWeights_def, dite_eq_right hne]
  congr 1

/-- Characterization of `gridWeights` on any vertical edge `u.1 ≠ v.1`. -/
theorem gridWeights_of_fst_ne {n : ℕ} {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R)
    {u v : Fin (n + 1) × Fin (n + 2)} (hne : u.1 ≠ v.1) (e : (planarGrid n).AdjHom u v) :
    ∃ (hv : v.1.1 < n) (hc : u.2.1 - 1 < n),
      u.1.1 = v.1.1 + 1 ∧ u.2 = v.2 ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ u.1.1 ∧
      gridWeights A u v e = A ⟨v.1.1, hv⟩ ⟨u.2.1 - 1, hc⟩ := by
  have he := ((planarGrid_adj n u v).mp e.down).resolve_left fun h1 ↦ hne h1.1
  have hu : u.1.1 < n + 1 := u.1.isLt
  refine ⟨by omega, by omega, he.1, he.2.1, he.2.2.1, he.2.2.2, ?_⟩
  rw [gridWeights_def, dite_eq_right hne]

/-- The `(n + 1) × (n + 1)` path matrix of `planarGrid n` with edge weights `gridWeights A`. -/
noncomputable def gridPathMatrix {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  TauCeti.pathWeightMatrix (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
    (gridWeights A) (gridSource n) (gridSink n)

/-- Definitional unfolding of `gridPathMatrix`. -/
lemma gridPathMatrix_def {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    gridPathMatrix A =
      TauCeti.pathWeightMatrix (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
        (gridWeights A) (gridSource n) (gridSink n) := rfl

/-- Entrywise evaluation of `gridPathMatrix`. -/
theorem gridPathMatrix_apply {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin (n + 1)) :
    gridPathMatrix A m k =
      TauCeti.totalPathWeight (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
        (gridWeights A) (gridSource n m) (gridSink n k) := by
  rw [gridPathMatrix_def, TauCeti.pathWeightMatrix_apply]

end PlanarGrid

section WalkAnatomy

/-- Vertex membership in the left prefix of a walk composition. -/
theorem mem_vertices_comp_left {n : ℕ} {u v w x : Fin (n + 1) × Fin (n + 2)}
    (p₁ : ArrowWalk (planarGrid n).AdjHom u v) (p₂ : ArrowWalk (planarGrid n).AdjHom v w)
    (hx : x ∈ p₁.vertices) : x ∈ (p₁.comp p₂).vertices := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  rw [ArrowWalk.vertices_comp, List.mem_append]
  have hdl : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
    _root_.Quiver.Path.dropLast_append_end_eq p₁
  rw [← hdl, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact Or.inl hx
  · exact Or.inr (_root_.Quiver.Path.start_mem_vertices p₂)

/-- Vertex membership in the right suffix of a walk composition. -/
theorem mem_vertices_comp_right {n : ℕ} {u v w x : Fin (n + 1) × Fin (n + 2)}
    (p₁ : ArrowWalk (planarGrid n).AdjHom u v) (p₂ : ArrowWalk (planarGrid n).AdjHom v w)
    (hx : x ∈ p₂.vertices) : x ∈ (p₁.comp p₂).vertices := by
  rw [ArrowWalk.vertices_comp, List.mem_append]; exact Or.inr hx

/-- Along any walk in `planarGrid n`, the row index is non-increasing (`v.1 ≤ u.1`). -/
theorem arrowWalk_planarGrid_row_le {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom u v) : v.1 ≤ u.1 := by
  induction p with
  | nil => exact le_rfl
  | @cons x y _ e ih =>
    have hstep : y.1 ≤ x.1 := by
      rcases (planarGrid_adj n x y).mp e.down with ⟨hrow, _⟩ | ⟨hrow, _⟩
      · exact hrow.ge
      · exact Fin.le_def.mpr (by omega)
    exact hstep.trans ih

/-- Along any walk in `planarGrid n`, the column index is non-decreasing (`u.2 ≤ v.2`). -/
theorem arrowWalk_planarGrid_col_le {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom u v) : u.2 ≤ v.2 := by
  induction p with
  | nil => exact le_rfl
  | @cons x y _ e ih =>
    have hstep : x.2 ≤ y.2 := by
      rcases (planarGrid_adj n x y).mp e.down with ⟨_, hcol⟩ | ⟨_, hcol, _⟩
      · exact Fin.le_def.mpr (by omega)
      · exact hcol.le
    exact ih.trans hstep

/-- Every visited vertex `w ∈ p.vertices` lies in `[v.1, u.1] × [u.2, v.2]`. -/
theorem mem_vertices_arrowWalk_planarGrid_bounds {n : ℕ} {u v w : Fin (n + 1) × Fin (n + 2)}
    {p : ArrowWalk (planarGrid n).AdjHom u v} (hw : w ∈ p.vertices) :
    v.1 ≤ w.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ w.2 ≤ v.2 := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  obtain ⟨p₁, p₂, -⟩ := _root_.Quiver.Path.exists_eq_comp_of_mem_vertices p hw
  exact ⟨arrowWalk_planarGrid_row_le p₂, arrowWalk_planarGrid_row_le p₁,
    arrowWalk_planarGrid_col_le p₁, arrowWalk_planarGrid_col_le p₂⟩

/-- Any walk in `planarGrid n` ending at column `0` is trivial (`u = v`). -/
theorem arrowWalk_planarGrid_col_zero_eq {n : ℕ} {u v : Fin (n + 1) × Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom u v) (hv : v.2 = 0) : u = v := by
  cases p with
  | nil => rfl
  | @cons x _ _ e =>
    rcases (planarGrid_adj n x v).mp e.down with ⟨_, hcol⟩ | ⟨_, _, h1, h2⟩
    · have : v.2.1 = 0 := congrArg Fin.val hv; omega
    · have : x.2 = v.2 := ‹_›; have : v.2.1 = 0 := congrArg Fin.val hv; omega

private lemma pathWeight_gridWeights_eq_one_of_row_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) {u v : Fin (n + 1) × Fin (n + 2)}
    (p : ArrowWalk (planarGrid n).AdjHom u v) (huv : u.1 = v.1) :
    TauCeti.pathWeight (gridWeights A) p = 1 := by
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hxy := mem_vertices_arrowWalk_planarGrid_bounds (p := q.cons e) (w := x) (by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (_root_.Quiver.Path.end_mem_vertices q))
    have hux : u.1 = x.1 := le_antisymm (huv ▸ hxy.1) hxy.2.1
    have hxy_row : x.1 = y.1 :=
      le_antisymm (hux ▸ huv ▸ le_rfl) (arrowWalk_planarGrid_row_le (ArrowWalk.cons (.nil x) e))
    rw [TauCeti.pathWeight_cons, ih hux, gridWeights_horiz A hxy_row e, one_mul]

private lemma unique_arrowWalk_same_row {n : ℕ} {r : Fin (n + 1)} :
    ∀ (d : ℕ) {c₁ c₂ : Fin (n + 2)}, c₁.1 ≤ c₂.1 → c₂.1 - c₁.1 = d →
      ∃ p : ArrowWalk (planarGrid n).AdjHom (r, c₁) (r, c₂), ∀ q, q = p
  | 0, c₁, c₂, hle, hd => by
    have hEq : c₁ = c₂ := Fin.ext (by omega)
    subst hEq
    refine ⟨.nil _, fun q ↦ ?_⟩
    exact @Quiver.IsAcyclic.eq_nil _ ⟨(planarGrid n).AdjHom⟩
      (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)) _ q
  | d + 1, c₁, c₂, hle, hd => by
    let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
    have hc₂_pos : 0 < c₂.1 := by omega
    let c' : Fin (n + 2) := ⟨c₂.1 - 1, by omega⟩
    obtain ⟨p', hp'_uniq⟩ := unique_arrowWalk_same_row d (c₁ := c₁) (c₂ := c')
      (by simp [c']; omega) (by simp [c']; omega)
    have e_last : (planarGrid n).AdjHom (r, c') (r, c₂) :=
      ⟨Or.inl ⟨rfl, by simp [c']; omega⟩⟩
    refine ⟨p'.cons e_last, fun q ↦ ?_⟩
    cases q with
    | nil => omega
    | @cons w _ q' e =>
      have hw_bounds := mem_vertices_arrowWalk_planarGrid_bounds (p := q'.cons e) (w := w) (by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl (_root_.Quiver.Path.end_mem_vertices q'))
      have hw1 : w.1 = r := le_antisymm hw_bounds.2.1 hw_bounds.1
      have hw2 : w.2 = c' := by
        rcases (planarGrid_adj n w (r, c₂)).mp e.down with ⟨_, hcol⟩ | ⟨hrow, _⟩
        · dsimp only at hcol; exact Fin.ext (by dsimp only [c']; omega)
        · dsimp only at hrow; have : w.1.1 = r.1 := congrArg Fin.val hw1; omega
      have hw_eq : w = (r, c') := Prod.ext hw1 hw2
      subst hw_eq
      obtain rfl := hp'_uniq q'
      congr 1
      exact Subsingleton.elim (α := (planarGrid n).AdjHom (r, c') (r, c₂)) e e_last

/-- Entries of `gridPathMatrix A` strictly above the main diagonal vanish (`m < k → 0`). -/
theorem gridPathMatrix_eq_zero_of_lt {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) {m k : Fin (n + 1)} (hmk : m < k) :
    gridPathMatrix A m k = 0 := by
  rw [gridPathMatrix_apply]
  refine TauCeti.totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
  have hle := arrowWalk_planarGrid_row_le p
  simp only [gridSource_fst, gridSink_fst] at hle
  exact not_le_of_gt hmk hle

/-- Diagonal entries of `gridPathMatrix A` equal `1`. -/
@[simp]
theorem gridPathMatrix_diag {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m : Fin (n + 1)) :
    gridPathMatrix A m m = 1 := by
  rw [gridPathMatrix_apply, TauCeti.totalPathWeight_def, gridSource_def, gridSink_def]
  obtain ⟨p, hp_uniq⟩ := unique_arrowWalk_same_row (n := n) (r := m) (n + 1)
    (c₁ := 0) (c₂ := Fin.last (n + 1)) (Nat.zero_le _) (by simp)
  have hfin : TauCeti.arrowWalkFinset
      (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
      (m, 0) (m, Fin.last (n + 1)) = {p} := by
    rw [Finset.ext_iff]; intro q
    simp only [TauCeti.mem_arrowWalkFinset, Finset.mem_singleton, true_iff]
    exact hp_uniq q
  rw [hfin, Finset.sum_singleton]
  exact pathWeight_gridWeights_eq_one_of_row_eq A p rfl

/-- Total path weight from `gridSource n m` to an intermediate grid vertex `(k, c)`. -/
noncomputable def gridPartialPathWeight {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin (n + 1)) (c : Fin (n + 2)) : R :=
  TauCeti.totalPathWeight (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
    (gridWeights A) (gridSource n m) (k, c)

/-- Definitional unfolding of `gridPartialPathWeight`. -/
lemma gridPartialPathWeight_def {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin (n + 1)) (c : Fin (n + 2)) :
    gridPartialPathWeight A m k c =
      TauCeti.totalPathWeight (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
        (gridWeights A) (gridSource n m) (k, c) := rfl

/-- At `c = Fin.last (n + 1)`, `gridPartialPathWeight` recovers `gridPathMatrix`. -/
@[simp]
theorem gridPartialPathWeight_last {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin (n + 1)) :
    gridPartialPathWeight A m k (Fin.last (n + 1)) = gridPathMatrix A m k := by
  rw [gridPartialPathWeight_def, gridPathMatrix_apply, gridSink_def]

/-- At `c = 0`, `gridPartialPathWeight` is `1` when `m = k` and `0` otherwise. -/
@[simp]
theorem gridPartialPathWeight_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin (n + 1)) :
    gridPartialPathWeight A m k 0 = if m = k then 1 else 0 := by
  rw [gridPartialPathWeight_def]
  by_cases hmk : m = k
  · subst hmk; rw [ite_eq_left rfl, ← gridSource_def, TauCeti.totalPathWeight_self]
  · rw [ite_eq_right hmk]
    refine TauCeti.totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
    exact hmk (congrArg Prod.fst (arrowWalk_planarGrid_col_zero_eq p rfl))

private lemma arrowWalk_cons_injective {n : ℕ} {s u t : Fin (n + 1) × Fin (n + 2)}
    (e : (planarGrid n).AdjHom u t) :
    Function.Injective (fun q : ArrowWalk (planarGrid n).AdjHom s u ↦ q.cons e) :=
  fun _ _ h ↦ eq_of_heq (_root_.Quiver.Path.cons.inj h).2.1

/-- Last-edge recurrence for `gridPartialPathWeight` when a vertical arc enters `(k, c.succ)`. -/
theorem gridPartialPathWeight_succ_of_lt_of_le {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m : Fin (n + 1)) {k : Fin (n + 1)} {c : Fin (n + 1)}
    (hk : k.1 < n) (hck : c.1 ≤ k.1) :
    gridPartialPathWeight A m k c.succ =
      gridPartialPathWeight A m k c.castSucc +
        gridPartialPathWeight A m ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ c.succ *
          A ⟨k.1, hk⟩ ⟨c.1, by omega⟩ := by
  classical
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  let hacyc := isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)
  let e_h : (planarGrid n).AdjHom (k, c.castSucc) (k, c.succ) := ⟨planarGrid_adj_horiz k c⟩
  let e_v : (planarGrid n).AdjHom (⟨k.1 + 1, Nat.succ_lt_succ hk⟩, c.succ) (k, c.succ) :=
    ⟨planarGrid_adj_vert (i := ⟨k.1, hk⟩) (j := ⟨c.1, by omega⟩) (Fin.le_def.mpr hck)⟩
  let S_h := (TauCeti.arrowWalkFinset hacyc (gridSource n m) (k, c.castSucc)).image
    (fun q ↦ q.cons e_h)
  let S_v := (TauCeti.arrowWalkFinset hacyc (gridSource n m)
    (⟨k.1 + 1, Nat.succ_lt_succ hk⟩, c.succ)).image (fun q ↦ q.cons e_v)
  have hpart : TauCeti.arrowWalkFinset hacyc (gridSource n m) (k, c.succ) = S_h ∪ S_v := by
    ext p
    simp only [TauCeti.mem_arrowWalkFinset, Finset.mem_union, Finset.mem_image,
      true_and, true_iff, S_h, S_v]
    cases p with
    | @cons w _ q e =>
      rcases (planarGrid_adj n w (k, c.succ)).mp e.down with
        ⟨hrow, hcol⟩ | ⟨hrow, hcol, _, _⟩
      · left
        have hw : w = (k, c.castSucc) := Prod.ext hrow (Fin.ext (by
          dsimp only at hcol; simp only [Fin.val_succ] at hcol; change w.2.1 = c.1; omega))
        cases hw
        exact ⟨q, congrArg (q.cons ·) (Subsingleton.elim (α := (planarGrid n).AdjHom _ _) _ _)⟩
      · right
        have hw : w = (⟨k.1 + 1, Nat.succ_lt_succ hk⟩, c.succ) :=
          Prod.ext (Fin.ext (by dsimp only at hrow; exact hrow)) hcol
        cases hw
        exact ⟨q, congrArg (q.cons ·) (Subsingleton.elim (α := (planarGrid n).AdjHom _ _) _ _)⟩
  have hdisj : Disjoint S_h S_v := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_image, S_h, S_v] at hp1 hp2
    obtain ⟨q₁, _, hq₁⟩ := hp1; obtain ⟨q₂, _, hq₂⟩ := hp2
    have hobj := _root_.Quiver.Path.obj_eq_of_cons_eq_cons (hq₁.trans hq₂.symm)
    have hfst := congrArg (fun x ↦ x.1.1) hobj
    dsimp only at hfst; omega
  rw [gridPartialPathWeight_def, TauCeti.totalPathWeight_def, hpart, Finset.sum_union hdisj]
  have hsum_h : ∑ p ∈ S_h, TauCeti.pathWeight (gridWeights A) p =
      gridPartialPathWeight A m k c.castSucc := by
    rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ arrowWalk_cons_injective e_h h),
      gridPartialPathWeight_def, TauCeti.totalPathWeight_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [TauCeti.pathWeight_cons,
      gridWeights_horiz A (u := (k, c.castSucc)) (v := (k, c.succ)) rfl e_h, mul_one]
  have hsum_v : ∑ p ∈ S_v, TauCeti.pathWeight (gridWeights A) p =
      gridPartialPathWeight A m ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ c.succ *
        A ⟨k.1, hk⟩ ⟨c.1, by omega⟩ := by
    rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ arrowWalk_cons_injective e_v h),
      gridPartialPathWeight_def, TauCeti.totalPathWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [TauCeti.pathWeight_cons]
    exact congrArg (TauCeti.pathWeight (gridWeights A) q * ·)
      (gridWeights_vert A (i := ⟨k.1, hk⟩) (j := ⟨c.1, by omega⟩) e_v)
  rw [hsum_h, hsum_v]

/-- Last-edge recurrence for `gridPartialPathWeight` when no vertical arc enters `(k, c.succ)`. -/
theorem gridPartialPathWeight_succ_of_not {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m : Fin (n + 1)) {k : Fin (n + 1)} {c : Fin (n + 1)}
    (hnot : ¬ (k.1 < n ∧ c.1 ≤ k.1)) :
    gridPartialPathWeight A m k c.succ = gridPartialPathWeight A m k c.castSucc := by
  classical
  let _ : _root_.Quiver (Fin (n + 1) × Fin (n + 2)) := ⟨(planarGrid n).AdjHom⟩
  let hacyc := isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)
  let e_h : (planarGrid n).AdjHom (k, c.castSucc) (k, c.succ) := ⟨planarGrid_adj_horiz k c⟩
  have hpart : TauCeti.arrowWalkFinset hacyc (gridSource n m) (k, c.succ) =
      (TauCeti.arrowWalkFinset hacyc (gridSource n m) (k, c.castSucc)).image
        (fun q ↦ q.cons e_h) := by
    ext p; simp only [TauCeti.mem_arrowWalkFinset, Finset.mem_image, true_and, true_iff]
    cases p with
    | @cons w _ q e =>
      rcases (planarGrid_adj n w (k, c.succ)).mp e.down with ⟨hrow, hcol⟩ | ⟨hrow, hcol, _, hle⟩
      · have hw : w = (k, c.castSucc) := Prod.ext hrow (Fin.ext (by
          dsimp only at hcol; simp only [Fin.val_succ] at hcol; change w.2.1 = c.1; omega))
        cases hw
        exact ⟨q, congrArg (q.cons ·) (Subsingleton.elim (α := (planarGrid n).AdjHom _ _) _ _)⟩
      · exfalso; apply hnot
        have hw1 := w.1.isLt; dsimp only at hrow hcol
        have hw2 : w.2.1 = c.1 + 1 := by simpa [Fin.val_succ] using congrArg Fin.val hcol
        omega
  rw [gridPartialPathWeight_def, TauCeti.totalPathWeight_def, hpart,
    Finset.sum_image (fun q₁ _ q₂ _ h ↦ arrowWalk_cons_injective e_h h),
    gridPartialPathWeight_def, TauCeti.totalPathWeight_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [TauCeti.pathWeight_cons,
    gridWeights_horiz A (u := (k, c.castSucc)) (v := (k, c.succ)) rfl e_h, mul_one]

/-- Unified last-edge recurrence for `gridPartialPathWeight`. -/
theorem gridPartialPathWeight_succ {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin (n + 1)) (c : Fin (n + 1)) :
    gridPartialPathWeight A m k c.succ =
      if h : k.1 < n ∧ c.1 ≤ k.1 then
        gridPartialPathWeight A m k c.castSucc +
          gridPartialPathWeight A m ⟨k.1 + 1, by omega⟩ c.succ *
            A ⟨k.1, h.1⟩ ⟨c.1, by omega⟩
      else
        gridPartialPathWeight A m k c.castSucc := by
  by_cases h : k.1 < n ∧ c.1 ≤ k.1
  · rw [dite_eq_left h]; exact gridPartialPathWeight_succ_of_lt_of_le A m h.1 h.2
  · rw [dite_eq_right h]; exact gridPartialPathWeight_succ_of_not A m h

private theorem gridPartialPathWeight_same_row {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (m : Fin (n + 1)) (c : Fin (n + 2)) :
    gridPartialPathWeight A m m c = 1 := by
  rw [gridPartialPathWeight_def, TauCeti.totalPathWeight_def, gridSource_def]
  obtain ⟨p, hp_uniq⟩ := unique_arrowWalk_same_row (n := n) (r := m) c.1
    (c₁ := 0) (c₂ := c) (Nat.zero_le _) (by simp)
  have hfin : TauCeti.arrowWalkFinset
      (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)) (m, 0) (m, c) = {p} := by
    rw [Finset.ext_iff]; intro q
    simp only [TauCeti.mem_arrowWalkFinset, Finset.mem_singleton, true_iff]
    exact hp_uniq q
  rw [hfin, Finset.sum_singleton]
  exact pathWeight_gridWeights_eq_one_of_row_eq A p rfl

private theorem gridPartialPathWeight_succ_eq_sum {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) :
    ∀ (d : ℕ) {m k : Fin (n + 1)} (hkm : k ≤ m) (hd : m.1 - k.1 = d) (c : Fin (n + 1)),
      gridPartialPathWeight A m k c.succ =
        ∑ g : {g : Fin d → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ min k.1 c.1},
          ∏ i : Fin d, A ⟨k.1 + i.1, by omega⟩ (g.1 i)
  | 0, m, k, hkm, hd, c => by
    obtain rfl : m = k := Fin.ext (by omega)
    rw [gridPartialPathWeight_same_row]
    symm
    refine Fintype.sum_eq_single ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      fun g hg ↦ (hg (Subtype.ext (funext fun i ↦ Fin.elim0 i))).elim
  | d + 1, m, k, hkm, hd, c => by
    have hk_lt_m : k < m := Fin.lt_def.mpr (by omega)
    have hk_lt_n : k.1 < n := by omega
    have hmain : ∀ (c_nat : ℕ) (c : Fin (n + 1)), c.1 = c_nat →
        gridPartialPathWeight A m k c.succ =
          ∑ g : {g : Fin (d + 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ min k.1 c.1},
            ∏ i : Fin (d + 1), A ⟨k.1 + i.1, by omega⟩ (g.1 i) := by
      intro c_nat
      induction c_nat using Nat.strong_induction_on with
      | ind c_nat ih_c =>
        intro c hc_val
        by_cases hck : c.1 ≤ k.1
        · have hcn : c.1 < n := by omega
          rw [gridPartialPathWeight_succ_of_lt_of_le A m hk_lt_n hck]
          let k' : Fin (n + 1) := ⟨k.1 + 1, Nat.succ_lt_succ hk_lt_n⟩
          have hrec := gridPartialPathWeight_succ_eq_sum A d (m := m) (k := k')
            (Fin.le_def.mpr (by simp [k']; omega)) (by simp [k']; omega) c
          have hmin_k' : min k'.1 c.1 = c.1 := by simp [k']; omega
          have hmin_k : min k.1 c.1 = c.1 := min_eq_right hck
          refine Eq.trans ?_ (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun g : {g : Fin (d + 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ min k.1 c.1} ↦
              (g.1 0).1 < c.1)
            (fun g ↦ ∏ i : Fin (d + 1), A ⟨k.1 + i.1, by omega⟩ (g.1 i)))
          have hfilt_eq :
              Finset.univ.filter (fun g : {g : Fin (d + 1) → Fin n //
                  Antitone g ∧ ∀ i, (g i).1 ≤ min k.1 c.1} ↦ ¬ (g.1 0).1 < c.1) =
                Finset.univ.filter (fun g : {g : Fin (d + 1) → Fin n //
                    Antitone g ∧ ∀ i, (g i).1 ≤ min k.1 c.1} ↦ (g.1 0).1 = c.1) := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            have hle : (g.1 0).1 ≤ c.1 := by simpa [hmin_k] using g.2.2 0
            exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩
          rw [hfilt_eq]
          refine congrArg₂ (· + ·) ?_ ?_
          · by_cases hc0 : c.1 = 0
            · obtain rfl : c = 0 := Fin.ext hc0
              simp only [Fin.castSucc_zero, gridPartialPathWeight_zero, ite_eq_right hk_lt_m.ne']
              exact (Finset.sum_eq_zero fun g hg ↦
                by have := (Finset.mem_filter.mp hg).2; omega).symm
            · let c' : Fin (n + 1) := ⟨c.1 - 1, by omega⟩
              have hcast : c.castSucc = c'.succ := Fin.ext (by simp [c']; omega)
              rw [hcast, ih_c c'.1 (by simp [c']; omega) c' rfl]
              have hmin_c' : min k.1 c'.1 = c'.1 := by simp [c']; omega
              symm
              refine Finset.sum_bij (fun g hg ↦ ⟨g.1, g.2.1, fun i ↦ by
                  have := g.2.1 (Fin.zero_le i); have hlt := (Finset.mem_filter.mp hg).2
                  simp only [hmin_c', c']; omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h))
                (fun g _ ↦ by
                  have h0 : (g.1 0).1 ≤ c'.1 := by simpa [hmin_c'] using g.2.2 0
                  refine ⟨⟨g.1, g.2.1, fun i ↦ by
                    have := g.2.2 i; simp only [hmin_c', hmin_k, c'] at this ⊢; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by dsimp only; simp [c'] at h0; omega⟩, rfl⟩)
                (fun _ _ ↦ rfl)
          · rw [hrec, Finset.sum_mul]
            symm
            refine Finset.sum_bij'
              (fun g hg ↦ ⟨fun i ↦ g.1 i.succ,
                fun i j hij ↦ g.2.1 (Fin.succ_le_succ_iff.mpr hij),
                fun i ↦ by
                  have hle := g.2.1 (Fin.zero_le i.succ)
                  have hg0 := (Finset.mem_filter.mp hg).2
                  simp only [hmin_k']; exact (Fin.le_def.mp hle).trans hg0.le⟩)
              (fun g' _ ↦ ⟨Fin.cons ⟨c.1, hcn⟩ g'.1,
                fun a b hab ↦ by
                  cases a using Fin.cases with
                  | zero => cases b using Fin.cases with
                    | zero => rfl
                    | succ j =>
                      simp only [Fin.cons_zero, Fin.cons_succ]
                      exact Fin.le_def.mpr ((g'.2.2 j).trans hmin_k'.le)
                  | succ i => cases b using Fin.cases with
                    | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos i))
                    | succ j => exact g'.2.1 (Fin.succ_le_succ_iff.mp hab),
                fun i ↦ by
                  cases i using Fin.cases with
                  | zero => simp [hmin_k]
                  | succ j => have := g'.2.2 j; simp only [hmin_k', hmin_k] at this ⊢; exact this⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
              (fun g hg ↦ by
                ext i; cases i using Fin.cases with
                | zero =>
                  simp only [Fin.cons_zero, Fin.val_mk]
                  exact (Finset.mem_filter.mp hg).2.symm
                | succ j => rfl)
              (fun _ _ ↦ by ext i; rfl)
              (fun g hg ↦ by
                have hg0 : g.1 0 = ⟨c.1, hcn⟩ := Fin.ext (Finset.mem_filter.mp hg).2
                rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, hg0]
                rw [mul_comm]; congr 1
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                congr 1; ext; simp only [k']; omega)
        · let c' : Fin (n + 1) := ⟨c.1 - 1, by omega⟩
          have hcast : c.castSucc = c'.succ := Fin.ext (by simp [c']; omega)
          rw [gridPartialPathWeight_succ_of_not A m (fun h ↦ hck h.2), hcast,
            ih_c c'.1 (by simp [c']; omega) c' rfl]
          have hmin_eq : min k.1 c'.1 = min k.1 c.1 := by simp [c']; omega
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun g ↦ by simp only [hmin_eq])
            _ _ fun _ ↦ rfl
    exact hmain c.1 c rfl

/-- Antitone path-sum formula for `gridPathMatrix A m k` when `k ≤ m`. -/
theorem gridPathMatrix_eq_sum_antitone {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) {m k : Fin (n + 1)} (hkm : k ≤ m) :
    gridPathMatrix A m k =
      ∑ g : {g : Fin (m.1 - k.1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ k.1},
        ∏ i : Fin (m.1 - k.1), A ⟨k.1 + i.1, by omega⟩ (g.1 i) := by
  rw [← gridPartialPathWeight_last, ← Fin.succ_last]
  rw [gridPartialPathWeight_succ_eq_sum A (m.1 - k.1) hkm rfl (Fin.last n)]
  have hmin : min k.1 (Fin.last n).1 = k.1 := min_eq_left (Nat.le_of_lt_succ k.isLt)
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun g ↦ by simp only [hmin]) _ _ fun _ ↦ rfl

private lemma prod_fin_three_sub_one {R : Type*} [CommMonoid R] (f : Fin (3 - 1) → R) :
    (∏ i : Fin (3 - 1), f i) = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset (Fin (3 - 1))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext i; fin_cases i <;> simp
  rw [huniv, Finset.prod_pair (by decide)]

/-- Sanity check reproducing Fig. 1 / line 334 of the paper: for `3 ≤ n`, the `(3, 1)` entry of
`gridPathMatrix A` equals `A 2 0 * A 1 0 + A 2 0 * A 1 1 + A 2 1 * A 1 1`. -/
theorem gridPathMatrix_three_one {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hn : 3 ≤ n) :
    gridPathMatrix A ⟨3, by omega⟩ ⟨1, by omega⟩ =
      A ⟨2, by omega⟩ ⟨0, by omega⟩ * A ⟨1, by omega⟩ ⟨0, by omega⟩ +
      A ⟨2, by omega⟩ ⟨0, by omega⟩ * A ⟨1, by omega⟩ ⟨1, by omega⟩ +
      A ⟨2, by omega⟩ ⟨1, by omega⟩ * A ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  have hle : (⟨1, by omega⟩ : Fin (n + 1)) ≤ ⟨3, by omega⟩ := Fin.le_def.mpr (by simp)
  rw [gridPathMatrix_eq_sum_antitone A hle]
  let g₀ : {g : Fin (3 - 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ 1} :=
    ⟨fun _ ↦ ⟨0, by omega⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩
  let g₁ : {g : Fin (3 - 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ 1} :=
    ⟨fun i ↦ if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def],
      fun i ↦ by fin_cases i <;> simp⟩
  let g₂ : {g : Fin (3 - 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ 1} :=
    ⟨fun _ ↦ ⟨1, by omega⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩
  have hmem : (Finset.univ : Finset {g : Fin (3 - 1) → Fin n // Antitone g ∧ ∀ i, (g i).1 ≤ 1}) =
      {g₀, g₁, g₂} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 := g.2.2 0; have h1 := g.2.2 1
    have hanti : (g.1 1).1 ≤ (g.1 0).1 := g.2.1 (Fin.le_def.mpr (by simp))
    rcases (by omega : (g.1 0).1 = 0 ∨ (g.1 0).1 = 1) with ha | ha <;>
      rcases (by omega : (g.1 1).1 = 0 ∨ (g.1 1).1 = 1) with hb | hb
    · left; ext i; fin_cases i <;> first | exact ha | exact hb
    · exfalso; omega
    · right; left; ext i; fin_cases i
      · simp only [g₁, ↓reduceIte, Fin.val_mk]; exact ha
      · simp only [g₁, one_ne_zero, ↓reduceIte, Fin.val_mk]; exact hb
    · right; right; ext i; fin_cases i <;> first | exact ha | exact hb
  have hne01 : g₀ ≠ g₁ := fun h ↦ by
    have := congrArg (fun x ↦ (x.1 0).1) h; simp [g₀, g₁] at this
  have hne02 : g₀ ≠ g₂ := fun h ↦ by
    have := congrArg (fun x ↦ (x.1 0).1) h; simp [g₀, g₂] at this
  have hne12 : g₁ ≠ g₂ := fun h ↦ by
    have := congrArg (fun x ↦ (x.1 1).1) h; simp [g₁, g₂] at this
  rw [hmem, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton]
  simp only [prod_fin_three_sub_one, g₀, g₁, g₂]
  have hr1 : (⟨(⟨1, by omega⟩ : Fin (n + 1)).1 + (⟨0, by decide⟩ : Fin (3 - 1)).1,
      by simp; omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by simp)
  have hr2 : (⟨(⟨1, by omega⟩ : Fin (n + 1)).1 + (⟨1, by decide⟩ : Fin (3 - 1)).1,
      by simp; omega⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (by simp)
  rw [hr1, hr2]; simp only [↓reduceIte, one_ne_zero]; ring

end WalkAnatomy

end Papers.arxiv_2208_12375
