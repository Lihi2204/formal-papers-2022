module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Arauza Rivera, Matt McClinton, David
   Smith, "A Mathematical Foundation for the Numberlink Game", arXiv:2210.02888 (v1),
   https://arxiv.org/abs/2210.02888. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Set.Nat
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut
public import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Numbered $k$-Grids, Neighboring Nodes, Non-Crossing Connections, and Solved Grids

This module formalizes Section 2 (Definitions 1–3) of Andrea Arauza Rivera, Matt McClinton, and
David Smith, *A Mathematical Foundation for the Numberlink Game* (`arXiv:2210.02888v1`).

## Main declarations
- `Papers.arxiv_2210_02888.Dir`: cardinal neighbor directions (`top`, `right`, `bottom`, `left`).
- `Papers.arxiv_2210_02888.neighbor?`, `Papers.arxiv_2210_02888.neighborFinset`,
  `Papers.arxiv_2210_02888.AreNeighbors`: nearest horizontal/vertical neighbors in a node set.
- `Papers.arxiv_2210_02888.EdgesCross`,
  `Papers.arxiv_2210_02888.edgesCross_iff_not_disjoint_openSegment`: segment intersection for
  grid connections and its equivalence with `openSegment ℝ` intersection in `ℝ × ℝ`.
- `Papers.arxiv_2210_02888.NumberedGrid`, `Papers.arxiv_2210_02888.NumberedGrid.toGraph`:
  numbered $k$-grid and its canonical multigraph `Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ) × ℕ)`.
- `Papers.arxiv_2210_02888.NumberedGrid.IsInitial`,
  `Papers.arxiv_2210_02888.NumberedGrid.Solves`,
  `Papers.arxiv_2210_02888.NumberedGrid.IsSolved`,
  `Papers.arxiv_2210_02888.NumberedGrid.IsSolvable`,
  `Papers.arxiv_2210_02888.NumberedGrid.IsUniquelySolved`,
  `Papers.arxiv_2210_02888.NumberedGrid.isSolvable_mono_k`: solved $k$-grids and $k$-monotonicity.

## Source correspondence
- `main.tex`:
  - Definition 1 (`main.tex:231-241`): `NumberedGrid`, `NumberedGrid.IsInitial`
  - Definition 2 (`main.tex:252-265`): `Dir`, `neighbor?`, `neighborFinset`, `AreNeighbors`
  - Definition 3 (`main.tex:303-313`): `EdgesCross`, `NumberedGrid.IsNonCrossing`,
    `NumberedGrid.Solves`, `NumberedGrid.IsSolved`
  - Section 2.1 (`main.tex:333-335`): `NumberedGrid.isSolvable_mono_k`

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2210_02888

open Set
open scoped Graph Sym2

/-! ### Neighbor Directions and Nearest-Node Adjacency -/

/-- The four cardinal neighbor directions `1, 2, 3, 4` (`top`, `right`, `bottom`, `left`). -/
inductive Dir : Type
  | top
  | right
  | bottom
  | left
  deriving DecidableEq, Repr

namespace Dir

/-- Equivalence between `Dir` and `Fin 4` matching the labels `1, 2, 3, 4`. -/
@[expose] def toFin : Dir ≃ Fin 4 where
  toFun
    | .top => 0
    | .right => 1
    | .bottom => 2
    | .left => 3
  invFun
    | ⟨0, _⟩ => .top
    | ⟨1, _⟩ => .right
    | ⟨2, _⟩ => .bottom
    | ⟨3, _⟩ => .left
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Dir` is finite of cardinality `4`. -/
instance instFintypeDir : Fintype Dir :=
  Fintype.ofEquiv (Fin 4) toFin.symm

/-- Cardinality of `Dir` is `4`. -/
@[simp] theorem card_univ : Fintype.card Dir = 4 := by
  rw [Fintype.card_congr toFin, Fintype.card_fin]

/-- The opposite direction (`top ↔ bottom`, `right ↔ left`). -/
@[expose] def opposite : Dir → Dir
  | .top => .bottom
  | .right => .left
  | .bottom => .top
  | .left => .right

/-- Involution property of `Dir.opposite`. -/
@[simp] theorem opposite_opposite (d : Dir) : d.opposite.opposite = d := by
  cases d <;> rfl

/-- Injectivity of `Dir.opposite`. -/
theorem opposite_injective : Function.Injective opposite := by
  intro d₁ d₂ h
  simpa only [opposite_opposite] using congrArg opposite h

@[simp] theorem opposite_top : opposite .top = .bottom := rfl
@[simp] theorem opposite_right : opposite .right = .left := rfl
@[simp] theorem opposite_bottom : opposite .bottom = .top := rfl
@[simp] theorem opposite_left : opposite .left = .right := rfl

end Dir

/-- The nearest neighbor of `p` in `nodes` along direction `d`, or `none` if `p ∉ nodes` or no node
lies strictly in direction `d` along the same column or row. -/
@[expose] def neighbor? (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (d : Dir) : Option (ℕ × ℕ) :=
  if p ∈ nodes then
    match d with
    | .top =>
      let ys := (nodes.filter fun q ↦ q.1 = p.1 ∧ p.2 < q.2).image Prod.snd
      if h : ys.Nonempty then some (p.1, ys.min' h) else none
    | .right =>
      let xs := (nodes.filter fun q ↦ q.2 = p.2 ∧ p.1 < q.1).image Prod.fst
      if h : xs.Nonempty then some (xs.min' h, p.2) else none
    | .bottom =>
      let ys := (nodes.filter fun q ↦ q.1 = p.1 ∧ q.2 < p.2).image Prod.snd
      if h : ys.Nonempty then some (p.1, ys.max' h) else none
    | .left =>
      let xs := (nodes.filter fun q ↦ q.2 = p.2 ∧ q.1 < p.1).image Prod.fst
      if h : xs.Nonempty then some (xs.max' h, p.2) else none
  else none

/-- Definitional unfolding of `neighbor?`. -/
theorem neighbor?_def (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (d : Dir) :
    neighbor? nodes p d =
      if p ∈ nodes then
        match d with
        | .top =>
          let ys := (nodes.filter fun q ↦ q.1 = p.1 ∧ p.2 < q.2).image Prod.snd
          if h : ys.Nonempty then some (p.1, ys.min' h) else none
        | .right =>
          let xs := (nodes.filter fun q ↦ q.2 = p.2 ∧ p.1 < q.1).image Prod.fst
          if h : xs.Nonempty then some (xs.min' h, p.2) else none
        | .bottom =>
          let ys := (nodes.filter fun q ↦ q.1 = p.1 ∧ q.2 < p.2).image Prod.snd
          if h : ys.Nonempty then some (p.1, ys.max' h) else none
        | .left =>
          let xs := (nodes.filter fun q ↦ q.2 = p.2 ∧ q.1 < p.1).image Prod.fst
          if h : xs.Nonempty then some (xs.max' h, p.2) else none
      else none := rfl

private theorem neighbor?_top_eq_some_iff_aux {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    neighbor? nodes p .top = some q ↔
      p ∈ nodes ∧ q ∈ nodes ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
        ∀ r ∈ nodes, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2 := by
  rw [neighbor?_def]
  split_ifs with hp
  · dsimp only
    split_ifs with hne
    · constructor
      · intro h
        have hq := Option.some.inj h
        subst hq
        have hmin : ((nodes.filter fun r ↦ r.1 = p.1 ∧ p.2 < r.2).image Prod.snd).min' hne ∈
            (nodes.filter fun r ↦ r.1 = p.1 ∧ p.2 < r.2).image Prod.snd :=
          Finset.min'_mem _ hne
        rw [Finset.mem_image] at hmin
        rcases hmin with ⟨r, hr, hr2⟩
        rw [Finset.mem_filter] at hr
        have hr_eq : (p.1, ((nodes.filter fun q ↦ q.1 = p.1 ∧ p.2 < q.2).image Prod.snd).min'
            hne) = r := Prod.ext hr.2.1.symm hr2.symm
        refine ⟨hp, hr_eq ▸ hr.1, rfl, hr2 ▸ hr.2.2, ?_⟩
        intro s hs hs1 hs2
        exact Finset.min'_le _ s.2 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hs1, hs2⟩,
          rfl⟩)
      · rintro ⟨_, hq, hq1, hq2, hmin⟩
        congr 1
        refine Prod.ext hq1.symm ?_
        apply le_antisymm
        · exact Finset.min'_le _ q.2 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨hq, hq1, hq2⟩, rfl⟩)
        · have hm := Finset.min'_mem _ hne
          rw [Finset.mem_image] at hm
          rcases hm with ⟨r, hr, hr2⟩
          rw [Finset.mem_filter] at hr
          rw [← hr2]
          exact hmin r hr.1 hr.2.1 hr.2.2
    · constructor
      · intro h; simp at h
      · rintro ⟨_, hq, hq1, hq2, _⟩
        exfalso
        exact hne ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩⟩
  · constructor
    · intro h; simp at h
    · rintro ⟨hp', _⟩; exact absurd hp' hp

/-- Characterization of the top (`1_p`) neighbor of `p` in `nodes`. -/
theorem neighbor?_top_eq_some_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    neighbor? nodes p .top = some q ↔
      p ∈ nodes ∧ q ∈ nodes ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
        ∀ r ∈ nodes, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2 :=
  neighbor?_top_eq_some_iff_aux

/-- Characterization of the right (`2_p`) neighbor of `p` in `nodes`. -/
theorem neighbor?_right_eq_some_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    neighbor? nodes p .right = some q ↔
      p ∈ nodes ∧ q ∈ nodes ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
        ∀ r ∈ nodes, r.2 = p.2 → p.1 < r.1 → q.1 ≤ r.1 := by
  rw [neighbor?_def]
  split_ifs with hp
  · dsimp only
    split_ifs with hne
    · constructor
      · intro h
        have hq := Option.some.inj h
        subst hq
        have hmin := Finset.min'_mem _ hne
        rw [Finset.mem_image] at hmin
        rcases hmin with ⟨r, hr, hr1⟩
        rw [Finset.mem_filter] at hr
        have hr_eq : (((nodes.filter fun q ↦ q.2 = p.2 ∧ p.1 < q.1).image Prod.fst).min' hne,
            p.2) = r := Prod.ext hr1.symm hr.2.1.symm
        refine ⟨hp, hr_eq ▸ hr.1, rfl, hr1 ▸ hr.2.2, ?_⟩
        intro s hs hs2 hs1
        exact Finset.min'_le _ s.1 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hs2, hs1⟩,
          rfl⟩)
      · rintro ⟨_, hq, hq2, hq1, hmin⟩
        congr 1
        refine Prod.ext ?_ hq2.symm
        apply le_antisymm
        · exact Finset.min'_le _ q.1 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨hq, hq2, hq1⟩, rfl⟩)
        · have hm := Finset.min'_mem _ hne
          rw [Finset.mem_image] at hm
          rcases hm with ⟨r, hr, hr1⟩
          rw [Finset.mem_filter] at hr
          rw [← hr1]
          exact hmin r hr.1 hr.2.1 hr.2.2
    · constructor
      · intro h; simp at h
      · rintro ⟨_, hq, hq2, hq1, _⟩
        exact absurd ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩, rfl⟩⟩
          hne
  · constructor
    · intro h; simp at h
    · rintro ⟨hp', _⟩; exact absurd hp' hp

/-- Characterization of the bottom (`3_p`) neighbor of `p` in `nodes`. -/
theorem neighbor?_bottom_eq_some_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    neighbor? nodes p .bottom = some q ↔
      p ∈ nodes ∧ q ∈ nodes ∧ q.1 = p.1 ∧ q.2 < p.2 ∧
        ∀ r ∈ nodes, r.1 = p.1 → r.2 < p.2 → r.2 ≤ q.2 := by
  rw [neighbor?_def]
  split_ifs with hp
  · dsimp only
    split_ifs with hne
    · constructor
      · intro h
        have hq := Option.some.inj h
        subst hq
        have hmax := Finset.max'_mem _ hne
        rw [Finset.mem_image] at hmax
        rcases hmax with ⟨r, hr, hr2⟩
        rw [Finset.mem_filter] at hr
        have hr_eq : (p.1, ((nodes.filter fun q ↦ q.1 = p.1 ∧ q.2 < p.2).image Prod.snd).max'
            hne) = r := Prod.ext hr.2.1.symm hr2.symm
        refine ⟨hp, hr_eq ▸ hr.1, rfl, hr2 ▸ hr.2.2, ?_⟩
        intro s hs hs1 hs2
        exact Finset.le_max' _ s.2 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hs1, hs2⟩,
          rfl⟩)
      · rintro ⟨_, hq, hq1, hq2, hmax⟩
        congr 1
        refine Prod.ext hq1.symm ?_
        apply le_antisymm
        · have hm := Finset.max'_mem _ hne
          rw [Finset.mem_image] at hm
          rcases hm with ⟨r, hr, hr2⟩
          rw [Finset.mem_filter] at hr
          rw [← hr2]
          exact hmax r hr.1 hr.2.1 hr.2.2
        · exact Finset.le_max' _ q.2 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨hq, hq1, hq2⟩, rfl⟩)
    · constructor
      · intro h; simp at h
      · rintro ⟨_, hq, hq1, hq2, _⟩
        exact absurd ⟨q.2, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩, rfl⟩⟩
          hne
  · constructor
    · intro h; simp at h
    · rintro ⟨hp', _⟩; exact absurd hp' hp

/-- Characterization of the left (`4_p`) neighbor of `p` in `nodes`. -/
theorem neighbor?_left_eq_some_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    neighbor? nodes p .left = some q ↔
      p ∈ nodes ∧ q ∈ nodes ∧ q.2 = p.2 ∧ q.1 < p.1 ∧
        ∀ r ∈ nodes, r.2 = p.2 → r.1 < p.1 → r.1 ≤ q.1 := by
  rw [neighbor?_def]
  split_ifs with hp
  · dsimp only
    split_ifs with hne
    · constructor
      · intro h
        have hq := Option.some.inj h
        subst hq
        have hmax := Finset.max'_mem _ hne
        rw [Finset.mem_image] at hmax
        rcases hmax with ⟨r, hr, hr1⟩
        rw [Finset.mem_filter] at hr
        have hr_eq : (((nodes.filter fun q ↦ q.2 = p.2 ∧ q.1 < p.1).image Prod.fst).max' hne,
            p.2) = r := Prod.ext hr1.symm hr.2.1.symm
        refine ⟨hp, hr_eq ▸ hr.1, rfl, hr1 ▸ hr.2.2, ?_⟩
        intro s hs hs2 hs1
        exact Finset.le_max' _ s.1 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hs2, hs1⟩,
          rfl⟩)
      · rintro ⟨_, hq, hq2, hq1, hmax⟩
        congr 1
        refine Prod.ext ?_ hq2.symm
        apply le_antisymm
        · have hm := Finset.max'_mem _ hne
          rw [Finset.mem_image] at hm
          rcases hm with ⟨r, hr, hr1⟩
          rw [Finset.mem_filter] at hr
          rw [← hr1]
          exact hmax r hr.1 hr.2.1 hr.2.2
        · exact Finset.le_max' _ q.1 (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨hq, hq2, hq1⟩, rfl⟩)
    · constructor
      · intro h; simp at h
      · rintro ⟨_, hq, hq2, hq1, _⟩
        exact absurd ⟨q.1, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2, hq1⟩, rfl⟩⟩
          hne
  · constructor
    · intro h; simp at h
    · rintro ⟨hp', _⟩; exact absurd hp' hp

/-- Any `some` result of `neighbor?` guarantees both `p` and `q` belong to `nodes`. -/
theorem neighbor?_mem {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {d : Dir}
    (h : neighbor? nodes p d = some q) : p ∈ nodes ∧ q ∈ nodes := by
  cases d
  · obtain ⟨hp, hq, _⟩ := neighbor?_top_eq_some_iff.mp h; exact ⟨hp, hq⟩
  · obtain ⟨hp, hq, _⟩ := neighbor?_right_eq_some_iff.mp h; exact ⟨hp, hq⟩
  · obtain ⟨hp, hq, _⟩ := neighbor?_bottom_eq_some_iff.mp h; exact ⟨hp, hq⟩
  · obtain ⟨hp, hq, _⟩ := neighbor?_left_eq_some_iff.mp h; exact ⟨hp, hq⟩

/-- A node cannot be its own neighbor. -/
theorem neighbor?_ne {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {d : Dir}
    (h : neighbor? nodes p d = some q) : p ≠ q := by
  cases d
  · obtain ⟨_, _, _, hlt, _⟩ := neighbor?_top_eq_some_iff.mp h; intro heq; subst heq; omega
  · obtain ⟨_, _, _, hlt, _⟩ := neighbor?_right_eq_some_iff.mp h; intro heq; subst heq; omega
  · obtain ⟨_, _, _, hlt, _⟩ := neighbor?_bottom_eq_some_iff.mp h; intro heq; subst heq; omega
  · obtain ⟨_, _, _, hlt, _⟩ := neighbor?_left_eq_some_iff.mp h; intro heq; subst heq; omega

/-- Distinct directions from `p` yield distinct neighbors. -/
theorem neighbor?_inj_dir {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {d₁ d₂ : Dir}
    (h₁ : neighbor? nodes p d₁ = some q) (h₂ : neighbor? nodes p d₂ = some q) : d₁ = d₂ := by
  cases d₁ <;> cases d₂
  all_goals try rfl
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_top_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_right_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_top_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_bottom_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_top_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_left_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_right_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_top_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_right_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_bottom_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_right_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_left_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_bottom_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_top_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_bottom_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_right_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_bottom_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_left_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_left_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_top_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_left_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_right_eq_some_iff.mp h₂
    omega
  · obtain ⟨_, _, _, hlt1, _⟩ := neighbor?_left_eq_some_iff.mp h₁
    obtain ⟨_, _, _, hlt2, _⟩ := neighbor?_bottom_eq_some_iff.mp h₂
    omega

/-- Symmetry of directional neighbors: `q` is the `d`-neighbor of `p` iff `p` is the
`d.opposite`-neighbor of `q`. -/
theorem neighbor?_opposite_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {d : Dir} :
    neighbor? nodes p d = some q ↔ neighbor? nodes q d.opposite = some p := by
  cases d
  · rw [Dir.opposite_top, neighbor?_top_eq_some_iff, neighbor?_bottom_eq_some_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨h1, h2, hxy, hlt, hopt⟩
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr1 hr2
      by_contra! hgt
      exact absurd (hopt r hr (hr1.trans hxy) hgt) (by omega)
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr1 hr2
      by_contra! hgt
      exact absurd (hopt r hr (hr1.trans hxy) hgt) (by omega)
  · rw [Dir.opposite_right, neighbor?_right_eq_some_iff, neighbor?_left_eq_some_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨h1, h2, hxy, hlt, hopt⟩
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr2 hr1
      by_contra! hgt
      exact absurd (hopt r hr (hr2.trans hxy) hgt) (by omega)
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr2 hr1
      by_contra! hgt
      exact absurd (hopt r hr (hr2.trans hxy) hgt) (by omega)
  · rw [Dir.opposite_bottom, neighbor?_bottom_eq_some_iff, neighbor?_top_eq_some_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨h1, h2, hxy, hlt, hopt⟩
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr1 hr2
      by_contra! hgt
      exact absurd (hopt r hr (hr1.trans hxy) hgt) (by omega)
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr1 hr2
      by_contra! hgt
      exact absurd (hopt r hr (hr1.trans hxy) hgt) (by omega)
  · rw [Dir.opposite_left, neighbor?_left_eq_some_iff, neighbor?_right_eq_some_iff]
    refine ⟨?_, ?_⟩ <;> rintro ⟨h1, h2, hxy, hlt, hopt⟩
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr2 hr1
      by_contra! hgt
      exact absurd (hopt r hr (hr2.trans hxy) hgt) (by omega)
    · refine ⟨h2, h1, hxy.symm, hlt, ?_⟩
      intro r hr hr2 hr1
      by_contra! hgt
      exact absurd (hopt r hr (hr2.trans hxy) hgt) (by omega)

/-- The finite set of all neighbors of `p` in `nodes`. -/
@[expose] def neighborFinset (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset Dir).biUnion fun d ↦ (neighbor? nodes p d).toFinset

/-- Definitional unfolding of `neighborFinset`. -/
theorem neighborFinset_def (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    neighborFinset nodes p =
      (Finset.univ : Finset Dir).biUnion fun d ↦ (neighbor? nodes p d).toFinset := rfl

/-- Membership characterization for `neighborFinset`. -/
@[simp] theorem mem_neighborFinset_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    q ∈ neighborFinset nodes p ↔ ∃ d : Dir, neighbor? nodes p d = some q := by
  simp [neighborFinset_def]

/-- Every node has at most `4` neighbors. -/
theorem card_neighborFinset_le (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    (neighborFinset nodes p).card ≤ 4 := by
  calc
    (neighborFinset nodes p).card
        ≤ ∑ d : Dir, ((neighbor? nodes p d).toFinset).card := Finset.card_biUnion_le
    _ = ∑ i : Fin 4, ((neighbor? nodes p (Dir.toFin.symm i)).toFinset).card :=
        (Equiv.sum_comp Dir.toFin.symm
          (fun d ↦ ((neighbor? nodes p d).toFinset).card)).symm
    _ = ((neighbor? nodes p .top).toFinset).card + ((neighbor? nodes p .right).toFinset).card +
          ((neighbor? nodes p .bottom).toFinset).card +
          ((neighbor? nodes p .left).toFinset).card := by
        rw [Fin.sum_univ_four]
        rfl
    _ ≤ 4 := by
        have hle (d : Dir) : ((neighbor? nodes p d).toFinset).card ≤ 1 := by
          cases neighbor? nodes p d <;> simp
        have := hle .top; have := hle .right; have := hle .bottom; have := hle .left
        omega

/-- Summing a function over `neighborFinset nodes p` agrees with summing over the `4` directions. -/
theorem sum_neighborFinset {M : Type*} [AddCommMonoid M]
    (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (f : ℕ × ℕ → M) :
    ∑ q ∈ neighborFinset nodes p, f q =
      ∑ d : Dir, match neighbor? nodes p d with | some q => f q | none => 0 := by
  rw [neighborFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    cases neighbor? nodes p d <;> simp
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Option.mem_toFinset] at hq₁ hq₂
    exact hne (neighbor?_inj_dir hq₁ hq₂)

/-- Predicate asserting that `p` and `q` are adjacent grid neighbors in `nodes`. -/
@[expose] def AreNeighbors (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) : Prop :=
  q ∈ neighborFinset nodes p

/-- Characterization of `AreNeighbors`. -/
@[simp] theorem areNeighbors_iff {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    AreNeighbors nodes p q ↔ ∃ d : Dir, neighbor? nodes p d = some q := by
  simp [AreNeighbors]

/-- `AreNeighbors` is decidable. -/
instance instDecidableAreNeighbors (nodes : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) :
    Decidable (AreNeighbors nodes p q) :=
  inferInstanceAs (Decidable (q ∈ neighborFinset nodes p))

/-- `AreNeighbors` is symmetric. -/
theorem areNeighbors_comm {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} :
    AreNeighbors nodes p q ↔ AreNeighbors nodes q p := by
  simp only [areNeighbors_iff]
  constructor
  · rintro ⟨d, hd⟩; exact ⟨d.opposite, neighbor?_opposite_iff.mp hd⟩
  · rintro ⟨d, hd⟩; exact ⟨d.opposite, neighbor?_opposite_iff.mp hd⟩

/-- A node is not its own neighbor. -/
theorem areNeighbors_irrefl (nodes : Finset (ℕ × ℕ)) (p : ℕ × ℕ) :
    ¬ AreNeighbors nodes p p := by
  rintro h
  obtain ⟨d, hd⟩ := areNeighbors_iff.mp h
  exact neighbor?_ne hd rfl

/-- Endpoints of `AreNeighbors` belong to `nodes`. -/
theorem AreNeighbors.mem {nodes : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} (h : AreNeighbors nodes p q) :
    p ∈ nodes ∧ q ∈ nodes := by
  obtain ⟨d, hd⟩ := areNeighbors_iff.mp h
  exact neighbor?_mem hd

/-! ### Non-Intersecting Grid Connections and Euclidean Segment Equivalence -/

/-- Auxiliary predicate asserting that horizontal segment `(a, b)` strictly crosses vertical
segment `(c, d)`. -/
@[expose] def CrossHV (a b c d : ℕ × ℕ) : Prop :=
  a.2 = b.2 ∧ c.1 = d.1 ∧
    min a.1 b.1 < c.1 ∧ c.1 < max a.1 b.1 ∧
    min c.2 d.2 < a.2 ∧ a.2 < max c.2 d.2

/-- Two grid edges `{u₁, v₁}` and `{u₂, v₂}` intersect (cross orthogonally in their interiors). -/
@[expose] def EdgesCross (u₁ v₁ u₂ v₂ : ℕ × ℕ) : Prop :=
  CrossHV u₁ v₁ u₂ v₂ ∨ CrossHV u₂ v₂ u₁ v₁

/-- Decidability of `CrossHV`. -/
instance instDecidableCrossHV (a b c d : ℕ × ℕ) : Decidable (CrossHV a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Decidability of `EdgesCross`. -/
instance instDecidableEdgesCross (u₁ v₁ u₂ v₂ : ℕ × ℕ) :
    Decidable (EdgesCross u₁ v₁ u₂ v₂) :=
  inferInstanceAs (Decidable (CrossHV u₁ v₁ u₂ v₂ ∨ CrossHV u₂ v₂ u₁ v₁))

private theorem crossHV_swap_left (a b c d : ℕ × ℕ) :
    CrossHV a b c d ↔ CrossHV b a c d := by
  simp only [CrossHV, min_comm, max_comm]
  constructor <;> rintro ⟨hy, hx, h1, h2, h3, h4⟩ <;>
    exact ⟨hy.symm, hx, h1, h2, hy ▸ h3, hy ▸ h4⟩

private theorem crossHV_swap_right (a b c d : ℕ × ℕ) :
    CrossHV a b c d ↔ CrossHV a b d c := by
  simp only [CrossHV, min_comm, max_comm]
  constructor <;> rintro ⟨hy, hx, h1, h2, h3, h4⟩ <;>
    exact ⟨hy, hx.symm, hx ▸ h1, hx ▸ h2, h3, h4⟩

/-- Symmetry of `EdgesCross` in the two edges. -/
theorem edgesCross_comm (u₁ v₁ u₂ v₂ : ℕ × ℕ) :
    EdgesCross u₁ v₁ u₂ v₂ ↔ EdgesCross u₂ v₂ u₁ v₁ := by
  simp only [EdgesCross, or_comm]

/-- Symmetry of `EdgesCross` in the endpoints of the first edge. -/
theorem edgesCross_swap_left (u₁ v₁ u₂ v₂ : ℕ × ℕ) :
    EdgesCross u₁ v₁ u₂ v₂ ↔ EdgesCross v₁ u₁ u₂ v₂ :=
  or_congr (crossHV_swap_left u₁ v₁ u₂ v₂) (crossHV_swap_right u₂ v₂ u₁ v₁)

/-- Symmetry of `EdgesCross` in the endpoints of the second edge. -/
theorem edgesCross_swap_right (u₁ v₁ u₂ v₂ : ℕ × ℕ) :
    EdgesCross u₁ v₁ u₂ v₂ ↔ EdgesCross u₁ v₁ v₂ u₂ :=
  or_congr (crossHV_swap_right u₁ v₁ u₂ v₂) (crossHV_swap_left u₂ v₂ u₁ v₁)

/-- Embedding of integer grid coordinates into the Euclidean plane `ℝ × ℝ`. -/
@[expose] noncomputable def toPlane (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private theorem AreNeighbors.horiz_or_vert {nodes : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
    (h : AreNeighbors nodes u v) :
    (u.2 = v.2 ∧ u.1 ≠ v.1 ∧
      ∀ r ∈ nodes, r.2 = u.2 → ¬ (min u.1 v.1 < r.1 ∧ r.1 < max u.1 v.1)) ∨
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧
      ∀ r ∈ nodes, r.1 = u.1 → ¬ (min u.2 v.2 < r.2 ∧ r.2 < max u.2 v.2)) := by
  obtain ⟨d, hd⟩ := areNeighbors_iff.mp h
  cases d
  · obtain ⟨_, _, h1, h2, hmin⟩ := neighbor?_top_eq_some_iff.mp hd
    refine Or.inr ⟨h1.symm, by omega, fun r hr hr1 ⟨hlt, hgt⟩ ↦ ?_⟩
    have hle := hmin r hr hr1 (by omega)
    omega
  · obtain ⟨_, _, h2, h1, hmin⟩ := neighbor?_right_eq_some_iff.mp hd
    refine Or.inl ⟨h2.symm, by omega, fun r hr hr2 ⟨hlt, hgt⟩ ↦ ?_⟩
    have hle := hmin r hr hr2 (by omega)
    omega
  · obtain ⟨_, _, h1, h2, hmax⟩ := neighbor?_bottom_eq_some_iff.mp hd
    refine Or.inr ⟨h1.symm, by omega, fun r hr hr1 ⟨hlt, hgt⟩ ↦ ?_⟩
    have hle := hmax r hr hr1 (by omega)
    omega
  · obtain ⟨_, _, h2, h1, hmax⟩ := neighbor?_left_eq_some_iff.mp hd
    refine Or.inl ⟨h2.symm, by omega, fun r hr hr2 ⟨hlt, hgt⟩ ↦ ?_⟩
    have hle := hmax r hr hr2 (by omega)
    omega

private theorem mem_openSegment_horiz_iff {a b : ℕ × ℕ} (hy : a.2 = b.2) (hx : a.1 ≠ b.1)
    {z : ℝ × ℝ} :
    z ∈ openSegment ℝ (toPlane a) (toPlane b) ↔
      z.2 = (a.2 : ℝ) ∧ ((min a.1 b.1 : ℕ) : ℝ) < z.1 ∧ z.1 < ((max a.1 b.1 : ℕ) : ℝ) := by
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    simp only [toPlane, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, hy]
    refine ⟨by ring, ?_, ?_⟩
    · have ha : ((min a.1 b.1 : ℕ) : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast min_le_left _ _
      have hb : ((min a.1 b.1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast min_le_right _ _
      have hne : (a.1 : ℝ) ≠ (b.1 : ℝ) := by exact_mod_cast hx
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hmin : ((min a.1 b.1 : ℕ) : ℝ) = a.1 := by exact_mod_cast min_eq_left hab.le
        nlinarith [hθ.1, hθ.2]
      · have hmin : ((min a.1 b.1 : ℕ) : ℝ) = b.1 := by exact_mod_cast min_eq_right hba.le
        nlinarith [hθ.1, hθ.2]
    · have hne : (a.1 : ℝ) ≠ (b.1 : ℝ) := by exact_mod_cast hx
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hmax : ((max a.1 b.1 : ℕ) : ℝ) = b.1 := by exact_mod_cast max_eq_right hab.le
        nlinarith [hθ.1, hθ.2]
      · have hmax : ((max a.1 b.1 : ℕ) : ℝ) = a.1 := by exact_mod_cast max_eq_left hba.le
        nlinarith [hθ.1, hθ.2]
  · rintro ⟨hz2, hz1_lo, hz1_hi⟩
    have hne : (a.1 : ℝ) ≠ (b.1 : ℝ) := by exact_mod_cast hx
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hmin : ((min a.1 b.1 : ℕ) : ℝ) = a.1 := by exact_mod_cast min_eq_left hab.le
      have hmax : ((max a.1 b.1 : ℕ) : ℝ) = b.1 := by exact_mod_cast max_eq_right hab.le
      rw [hmin] at hz1_lo; rw [hmax] at hz1_hi
      refine ⟨(z.1 - a.1) / (b.1 - a.1), ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (sub_pos.mpr hz1_lo) (sub_pos.mpr hab)
      · rw [div_lt_one (sub_pos.mpr hab)]; exact sub_lt_sub_right hz1_hi a.1
      · simp only [toPlane, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, hy]
        apply Prod.ext
        · dsimp only; field_simp; ring
        · dsimp only; rw [hz2, hy]; ring
    · have hmin : ((min a.1 b.1 : ℕ) : ℝ) = b.1 := by exact_mod_cast min_eq_right hba.le
      have hmax : ((max a.1 b.1 : ℕ) : ℝ) = a.1 := by exact_mod_cast max_eq_left hba.le
      rw [hmin] at hz1_lo; rw [hmax] at hz1_hi
      refine ⟨(a.1 - z.1) / (a.1 - b.1), ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (sub_pos.mpr hz1_hi) (sub_pos.mpr hba)
      · rw [div_lt_one (sub_pos.mpr hba)]; exact sub_lt_sub_left hz1_lo a.1
      · simp only [toPlane, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, hy]
        apply Prod.ext
        · dsimp only; field_simp; ring
        · dsimp only; rw [hz2, hy]; ring

private theorem mem_openSegment_vert_iff {c d : ℕ × ℕ} (hx : c.1 = d.1) (hy : c.2 ≠ d.2)
    {z : ℝ × ℝ} :
    z ∈ openSegment ℝ (toPlane c) (toPlane d) ↔
      z.1 = (c.1 : ℝ) ∧ ((min c.2 d.2 : ℕ) : ℝ) < z.2 ∧ z.2 < ((max c.2 d.2 : ℕ) : ℝ) := by
  have hswap : z ∈ openSegment ℝ (toPlane c) (toPlane d) ↔
      z.swap ∈ openSegment ℝ (toPlane c.swap) (toPlane d.swap) := by
    simp only [openSegment_eq_image, toPlane, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨θ, hθ, h⟩
    · exact ⟨θ, hθ, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
    · exact ⟨θ, hθ, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  rw [hswap, mem_openSegment_horiz_iff hx hy]
  rfl

private theorem disjoint_openSegment_of_same_horiz {nodes : Finset (ℕ × ℕ)}
    {u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (h₁ : AreNeighbors nodes u₁ v₁) (h₂ : AreNeighbors nodes u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hy₁ : u₁.2 = v₁.2) (hx₁ : u₁.1 ≠ v₁.1)
    (hy₂ : u₂.2 = v₂.2) (hx₂ : u₂.1 ≠ v₂.1) :
    Disjoint (openSegment ℝ (toPlane u₁) (toPlane v₁))
      (openSegment ℝ (toPlane u₂) (toPlane v₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_openSegment_horiz_iff hy₁ hx₁] at hz₁
  rw [mem_openSegment_horiz_iff hy₂ hx₂] at hz₂
  have hy_eq : u₁.2 = u₂.2 := by exact_mod_cast hz₁.1.symm.trans hz₂.1
  have hno1 := h₁.horiz_or_vert.resolve_right (fun ⟨hc, _⟩ ↦ hx₁ hc)
  have hno2 := h₂.horiz_or_vert.resolve_right (fun ⟨hc, _⟩ ↦ hx₂ hc)
  have hm₁ := h₁.mem
  have hm₂ := h₂.mem
  have h1a : ¬ (min u₁.1 v₁.1 < u₂.1 ∧ u₂.1 < max u₁.1 v₁.1) := hno1.2.2 u₂ hm₂.1 hy_eq.symm
  have h1b : ¬ (min u₁.1 v₁.1 < v₂.1 ∧ v₂.1 < max u₁.1 v₁.1) :=
    hno1.2.2 v₂ hm₂.2 (hy₂.symm.trans hy_eq.symm)
  have h2a : ¬ (min u₂.1 v₂.1 < u₁.1 ∧ u₁.1 < max u₂.1 v₂.1) := hno2.2.2 u₁ hm₁.1 hy_eq
  have h2b : ¬ (min u₂.1 v₂.1 < v₁.1 ∧ v₁.1 < max u₂.1 v₂.1) :=
    hno2.2.2 v₁ hm₁.2 (hy₁.symm.trans hy_eq)
  have hlt1 : max ((min u₁.1 v₁.1 : ℕ) : ℝ) ((min u₂.1 v₂.1 : ℕ) : ℝ) <
      min ((max u₁.1 v₁.1 : ℕ) : ℝ) ((max u₂.1 v₂.1 : ℕ) : ℝ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hz₁.2.1.trans hz₁.2.2, hz₁.2.1.trans hz₂.2.2⟩,
      ⟨hz₂.2.1.trans hz₁.2.2, hz₂.2.1.trans hz₂.2.2⟩⟩
  have hnat : max (min u₁.1 v₁.1) (min u₂.1 v₂.1) < min (max u₁.1 v₁.1) (max u₂.1 v₂.1) := by
    exact_mod_cast hlt1
  have heq_min : min u₁.1 v₁.1 = min u₂.1 v₂.1 := by omega
  have heq_max : max u₁.1 v₁.1 = max u₂.1 v₂.1 := by omega
  rcases le_total u₁.1 v₁.1 with hle1 | hle1 <;> rcases le_total u₂.1 v₂.1 with hle2 | hle2
  · have : u₁ = u₂ ∧ v₁ = v₂ :=
      ⟨Prod.ext (by omega) hy_eq, Prod.ext (by omega) (hy₁.symm.trans (hy_eq.trans hy₂))⟩
    exact hne (by rw [this.1, this.2])
  · have : u₁ = v₂ ∧ v₁ = u₂ :=
      ⟨Prod.ext (by omega) (hy_eq.trans hy₂), Prod.ext (by omega) (hy₁.symm.trans hy_eq)⟩
    exact hne (by rw [this.1, this.2, Sym2.eq_swap])
  · have : u₁ = v₂ ∧ v₁ = u₂ :=
      ⟨Prod.ext (by omega) (hy_eq.trans hy₂), Prod.ext (by omega) (hy₁.symm.trans hy_eq)⟩
    exact hne (by rw [this.1, this.2, Sym2.eq_swap])
  · have : u₁ = u₂ ∧ v₁ = v₂ :=
      ⟨Prod.ext (by omega) hy_eq, Prod.ext (by omega) (hy₁.symm.trans (hy_eq.trans hy₂))⟩
    exact hne (by rw [this.1, this.2])

private theorem disjoint_openSegment_of_same_vert {nodes : Finset (ℕ × ℕ)}
    {u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (h₁ : AreNeighbors nodes u₁ v₁) (h₂ : AreNeighbors nodes u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hx₁ : u₁.1 = v₁.1) (hy₁ : u₁.2 ≠ v₁.2)
    (hx₂ : u₂.1 = v₂.1) (hy₂ : u₂.2 ≠ v₂.2) :
    Disjoint (openSegment ℝ (toPlane u₁) (toPlane v₁))
      (openSegment ℝ (toPlane u₂) (toPlane v₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_openSegment_vert_iff hx₁ hy₁] at hz₁
  rw [mem_openSegment_vert_iff hx₂ hy₂] at hz₂
  have hx_eq : u₁.1 = u₂.1 := by exact_mod_cast hz₁.1.symm.trans hz₂.1
  have hno1 := h₁.horiz_or_vert.resolve_left (fun ⟨hc, _⟩ ↦ hy₁ hc)
  have hno2 := h₂.horiz_or_vert.resolve_left (fun ⟨hc, _⟩ ↦ hy₂ hc)
  have hm₁ := h₁.mem
  have hm₂ := h₂.mem
  have h1a : ¬ (min u₁.2 v₁.2 < u₂.2 ∧ u₂.2 < max u₁.2 v₁.2) := hno1.2.2 u₂ hm₂.1 hx_eq.symm
  have h1b : ¬ (min u₁.2 v₁.2 < v₂.2 ∧ v₂.2 < max u₁.2 v₁.2) :=
    hno1.2.2 v₂ hm₂.2 (hx₂.symm.trans hx_eq.symm)
  have h2a : ¬ (min u₂.2 v₂.2 < u₁.2 ∧ u₁.2 < max u₂.2 v₂.2) := hno2.2.2 u₁ hm₁.1 hx_eq
  have h2b : ¬ (min u₂.2 v₂.2 < v₁.2 ∧ v₁.2 < max u₂.2 v₂.2) :=
    hno2.2.2 v₁ hm₁.2 (hx₁.symm.trans hx_eq)
  have hlt1 : max ((min u₁.2 v₁.2 : ℕ) : ℝ) ((min u₂.2 v₂.2 : ℕ) : ℝ) <
      min ((max u₁.2 v₁.2 : ℕ) : ℝ) ((max u₂.2 v₂.2 : ℕ) : ℝ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hz₁.2.1.trans hz₁.2.2, hz₁.2.1.trans hz₂.2.2⟩,
      ⟨hz₂.2.1.trans hz₁.2.2, hz₂.2.1.trans hz₂.2.2⟩⟩
  have hnat : max (min u₁.2 v₁.2) (min u₂.2 v₂.2) < min (max u₁.2 v₁.2) (max u₂.2 v₂.2) := by
    exact_mod_cast hlt1
  have heq_min : min u₁.2 v₁.2 = min u₂.2 v₂.2 := by omega
  have heq_max : max u₁.2 v₁.2 = max u₂.2 v₂.2 := by omega
  rcases le_total u₁.2 v₁.2 with hle1 | hle1 <;> rcases le_total u₂.2 v₂.2 with hle2 | hle2
  · have : u₁ = u₂ ∧ v₁ = v₂ :=
      ⟨Prod.ext hx_eq (by omega), Prod.ext (hx₁.symm.trans (hx_eq.trans hx₂)) (by omega)⟩
    exact hne (by rw [this.1, this.2])
  · have : u₁ = v₂ ∧ v₁ = u₂ :=
      ⟨Prod.ext (hx_eq.trans hx₂) (by omega), Prod.ext (hx₁.symm.trans hx_eq) (by omega)⟩
    exact hne (by rw [this.1, this.2, Sym2.eq_swap])
  · have : u₁ = v₂ ∧ v₁ = u₂ :=
      ⟨Prod.ext (hx_eq.trans hx₂) (by omega), Prod.ext (hx₁.symm.trans hx_eq) (by omega)⟩
    exact hne (by rw [this.1, this.2, Sym2.eq_swap])
  · have : u₁ = u₂ ∧ v₁ = v₂ :=
      ⟨Prod.ext hx_eq (by omega), Prod.ext (hx₁.symm.trans (hx_eq.trans hx₂)) (by omega)⟩
    exact hne (by rw [this.1, this.2])

/-- Two distinct neighbor connections intersect in their open Euclidean line segments in `ℝ × ℝ`
if and only if they satisfy `EdgesCross`. -/
theorem edgesCross_iff_not_disjoint_openSegment {nodes : Finset (ℕ × ℕ)} {u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (h₁ : AreNeighbors nodes u₁ v₁) (h₂ : AreNeighbors nodes u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    EdgesCross u₁ v₁ u₂ v₂ ↔
      ¬ Disjoint (openSegment ℝ (toPlane u₁) (toPlane v₁))
        (openSegment ℝ (toPlane u₂) (toPlane v₂)) := by
  rcases h₁.horiz_or_vert with ⟨hy₁, hx₁, _⟩ | ⟨hx₁, hy₁, _⟩ <;>
    rcases h₂.horiz_or_vert with ⟨hy₂, hx₂, _⟩ | ⟨hx₂, hy₂, _⟩
  · constructor
    · rintro (⟨_, hc, _⟩ | ⟨_, hc, _⟩) <;> [exact absurd hc hx₂; exact absurd hc hx₁]
    · intro hnd
      exact absurd (disjoint_openSegment_of_same_horiz h₁ h₂ hne hy₁ hx₁ hy₂ hx₂) hnd
  · constructor
    · rintro (⟨_, _, hxa, hxb, hya, hyb⟩ | ⟨_, hc, _⟩)
      · rw [Set.not_disjoint_iff]
        refine ⟨((u₂.1 : ℝ), (u₁.2 : ℝ)), ?_, ?_⟩
        · rw [mem_openSegment_horiz_iff hy₁ hx₁]
          dsimp only
          exact ⟨rfl, by exact_mod_cast hxa, by exact_mod_cast hxb⟩
        · rw [mem_openSegment_vert_iff hx₂ hy₂]
          dsimp only
          exact ⟨rfl, by exact_mod_cast hya, by exact_mod_cast hyb⟩
      · exact absurd hc hx₁
    · intro hnd
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hz₁, hz₂⟩
      rw [mem_openSegment_horiz_iff hy₁ hx₁] at hz₁
      rw [mem_openSegment_vert_iff hx₂ hy₂] at hz₂
      refine Or.inl ⟨hy₁, hx₂, ?_, ?_, ?_, ?_⟩
      · exact_mod_cast hz₂.1 ▸ hz₁.2.1
      · exact_mod_cast hz₂.1 ▸ hz₁.2.2
      · exact_mod_cast hz₁.1 ▸ hz₂.2.1
      · exact_mod_cast hz₁.1 ▸ hz₂.2.2
  · constructor
    · rintro (⟨_, hc, _⟩ | ⟨_, _, hxa, hxb, hya, hyb⟩)
      · exact absurd hc hx₂
      · rw [Set.not_disjoint_iff]
        refine ⟨((u₁.1 : ℝ), (u₂.2 : ℝ)), ?_, ?_⟩
        · rw [mem_openSegment_vert_iff hx₁ hy₁]
          dsimp only
          exact ⟨rfl, by exact_mod_cast hya, by exact_mod_cast hyb⟩
        · rw [mem_openSegment_horiz_iff hy₂ hx₂]
          dsimp only
          exact ⟨rfl, by exact_mod_cast hxa, by exact_mod_cast hxb⟩
    · intro hnd
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hz₁, hz₂⟩
      rw [mem_openSegment_vert_iff hx₁ hy₁] at hz₁
      rw [mem_openSegment_horiz_iff hy₂ hx₂] at hz₂
      refine Or.inr ⟨hy₂, hx₁, ?_, ?_, ?_, ?_⟩
      · exact_mod_cast hz₁.1 ▸ hz₂.2.1
      · exact_mod_cast hz₁.1 ▸ hz₂.2.2
      · exact_mod_cast hz₂.1 ▸ hz₁.2.1
      · exact_mod_cast hz₂.1 ▸ hz₁.2.2
  · constructor
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> [exact absurd hc hy₁; exact absurd hc hy₂]
    · intro hnd
      exact absurd (disjoint_openSegment_of_same_vert h₁ h₂ hne hx₁ hy₁ hx₂ hy₂) hnd

/-! ### Numbered $k$-Grids and Multigraph Bridge -/

/-- A numbered $k$-grid $\Gamma_k$: a finite node set in `ℕ × ℕ` with positive capacity `k`,
node magnitudes `magn`, and non-loop neighbor connection multiplicities `mult ≤ k`. -/
@[ext]
structure NumberedGrid : Type where
  /-- Maximum allowed number of parallel connections between any two neighboring nodes. -/
  k : ℕ
  /-- Positivity of the connection capacity `k`. -/
  k_pos : 0 < k
  /-- Finite collection of grid coordinates of nodes. -/
  nodes : Finset (ℕ × ℕ)
  /-- Magnitude (or remaining magnitude) of each node; `0` outside `nodes`. -/
  magn : ℕ × ℕ → ℕ
  /-- Magnitudes vanish off `nodes`. -/
  magn_support : ∀ p, p ∉ nodes → magn p = 0
  /-- Number of connections between pairs of nodes. -/
  mult : Sym2 (ℕ × ℕ) → ℕ
  /-- At most `k` connections between any two nodes. -/
  mult_le_k : ∀ e, mult e ≤ k
  /-- Connections only join pairs of horizontally or vertically neighboring nodes in `nodes`. -/
  mult_support : ∀ u v, mult s(u, v) ≠ 0 → u ∈ nodes ∧ v ∈ nodes ∧ AreNeighbors nodes u v

namespace NumberedGrid

/-- Number of neighboring nodes of `p` in `Γ.nodes`. -/
@[expose] def neighborCount (Γ : NumberedGrid) (p : ℕ × ℕ) : ℕ :=
  (neighborFinset Γ.nodes p).card

/-- Definitional unfolding of `neighborCount`. -/
theorem neighborCount_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    Γ.neighborCount p = (neighborFinset Γ.nodes p).card := rfl

/-- Any grid has `neighborCount p ≤ 4`. -/
theorem neighborCount_le_four (Γ : NumberedGrid) (p : ℕ × ℕ) : Γ.neighborCount p ≤ 4 :=
  card_neighborFinset_le Γ.nodes p

/-- `mult` vanishes on diagonal pairs `s(u, u)`. -/
theorem mult_self (Γ : NumberedGrid) (u : ℕ × ℕ) : Γ.mult s(u, u) = 0 := by
  by_contra h
  obtain ⟨_, _, hne⟩ := Γ.mult_support u u h
  exact areNeighbors_irrefl Γ.nodes u hne

/-- `mult s(u, v) = 0` unless `AreNeighbors Γ.nodes u v`. -/
theorem mult_eq_zero_of_not_areNeighbors {Γ : NumberedGrid} {u v : ℕ × ℕ}
    (h : ¬ AreNeighbors Γ.nodes u v) : Γ.mult s(u, v) = 0 := by
  by_contra hne
  exact h (Γ.mult_support u v hne).2.2

/-- The canonical multigraph `Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ) × ℕ)` associated to a numbered
$k$-grid `Γ`, placing `Γ.mult s(u, v)` parallel edges between `u` and `v`. -/
@[expose] def toGraph (Γ : NumberedGrid) : Graph (ℕ × ℕ) (Sym2 (ℕ × ℕ) × ℕ) where
  vertexSet := (Γ.nodes : Set (ℕ × ℕ))
  edgeSet := {e | ∃ u v, u ∈ Γ.nodes ∧ v ∈ Γ.nodes ∧ u ≠ v ∧ e.1 = s(u, v) ∧ e.2 < Γ.mult s(u, v)}
  IsLink e u v := u ∈ Γ.nodes ∧ v ∈ Γ.nodes ∧ u ≠ v ∧ e.1 = s(u, v) ∧ e.2 < Γ.mult s(u, v)
  isLink_symm _ _ := ⟨fun u v h ↦
    ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.trans (Sym2.eq_swap),
      by simpa only [Sym2.eq_swap] using h.2.2.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hs : s(_, _) = s(_, _) := h₁.2.2.2.1.symm.trans h₂.2.2.2.1
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun ⟨u, v, hu, hv, hne, he, hm⟩ ↦ ⟨u, v, hu, hv, hne, he, hm⟩,
     fun ⟨u, v, hu, hv, hne, he, hm⟩ ↦ ⟨u, v, hu, hv, hne, he, hm⟩⟩
  left_mem_of_isLink _ _ _ h := h.1

/-- Vertex set of `Γ.toGraph` is `Γ.nodes`. -/
@[simp] theorem vertexSet_toGraph (Γ : NumberedGrid) :
    V(Γ.toGraph) = (Γ.nodes : Set (ℕ × ℕ)) := rfl

/-- Link characterization of `Γ.toGraph`. -/
@[simp] theorem isLink_toGraph_iff (Γ : NumberedGrid) (e : Sym2 (ℕ × ℕ) × ℕ) (u v : ℕ × ℕ) :
    Γ.toGraph.IsLink e u v ↔
      u ∈ Γ.nodes ∧ v ∈ Γ.nodes ∧ u ≠ v ∧ e.1 = s(u, v) ∧ e.2 < Γ.mult s(u, v) := Iff.rfl

/-- `Γ.toGraph` is loopless. -/
theorem toGraph_loopless (Γ : NumberedGrid) : Γ.toGraph.Loopless where
  not_isLoopAt _ _ h := by
    rw [← Graph.isLink_self_iff, isLink_toGraph_iff] at h
    exact h.2.2.1 rfl

/-- `Γ.toGraph` has finitely many vertices. -/
theorem finite_vertexSet_toGraph (Γ : NumberedGrid) : V(Γ.toGraph).Finite :=
  Γ.nodes.finite_toSet

/-- `Γ.toGraph` has finitely many edges. -/
theorem finite_edgeSet_toGraph (Γ : NumberedGrid) : E(Γ.toGraph).Finite := by
  have hsub : E(Γ.toGraph) ⊆
      ⋃ u ∈ Γ.nodes, ⋃ v ∈ Γ.nodes, (fun i ↦ (s(u, v), i)) '' Set.Iio (Γ.k) := by
    rintro ⟨p, i⟩ ⟨u, v, hu, hv, _, rfl, hi⟩
    refine mem_iUnion₂.mpr ⟨u, hu, mem_iUnion₂.mpr ⟨v, hv, i, ?_, rfl⟩⟩
    exact lt_of_lt_of_le hi (Γ.mult_le_k _)
  exact (Γ.nodes.finite_toSet.biUnion fun _ _ ↦
    Γ.nodes.finite_toSet.biUnion fun _ _ ↦ (Set.finite_Iio Γ.k).image _).subset hsub

/-- Canonical `Fintype` instance on `V(Γ.toGraph)`. -/
noncomputable instance instFintypeVertexToGraph (Γ : NumberedGrid) : Fintype V(Γ.toGraph) :=
  inferInstanceAs (Fintype Γ.nodes)

/-- Canonical `Finite` instance on `E(Γ.toGraph)`. -/
theorem instFiniteEdgeToGraph (Γ : NumberedGrid) : Finite E(Γ.toGraph) :=
  Γ.finite_edgeSet_toGraph.to_subtype

/-- The number of parallel links between `u` and `v` in `Γ.toGraph` equals `Γ.mult s(u, v)`. -/
theorem ncard_isLink_toGraph (Γ : NumberedGrid) (u v : ℕ × ℕ) :
    {e : Sym2 (ℕ × ℕ) × ℕ | Γ.toGraph.IsLink e u v}.ncard = Γ.mult s(u, v) := by
  by_cases hmult : Γ.mult s(u, v) = 0
  · rw [hmult]
    have hempty : {e : Sym2 (ℕ × ℕ) × ℕ | Γ.toGraph.IsLink e u v} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, isLink_toGraph_iff, hmult, Nat.not_lt_zero, and_false,
        Set.mem_empty_iff_false]
    rw [hempty, Set.ncard_empty]
  · obtain ⟨hu, hv, hnbr⟩ := Γ.mult_support u v hmult
    have hne : u ≠ v := fun h ↦ by subst h; exact areNeighbors_irrefl Γ.nodes u hnbr
    have hset : {e : Sym2 (ℕ × ℕ) × ℕ | Γ.toGraph.IsLink e u v} =
        (fun i ↦ (s(u, v), i)) '' Set.Iio (Γ.mult s(u, v)) := by
      ext ⟨p, i⟩
      simp only [Set.mem_ofPred_eq, isLink_toGraph_iff, Set.mem_image, Set.mem_Iio, Prod.mk.injEq]
      constructor
      · rintro ⟨_, _, _, rfl, hi⟩; exact ⟨i, hi, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hu, hv, hne, rfl, hj⟩
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Set.ncard_Iio_nat]

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b))
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj' : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion_right]
      intro x
      rw [Set.disjoint_iUnion_right]
      intro hx
      exact hdisj a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
        (fun h ↦ ha (h ▸ hx))
    have hfina : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfins : (⋃ x ∈ s, f x).Finite :=
      s.finite_toSet.biUnion fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj' hfina hfins,
      ih (fun x hx y hy hxy ↦ hdisj x (Finset.mem_insert_of_mem hx) y
          (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))]

/-- The incidence count of `p` in `Γ.toGraph` equals the sum of edge multiplicities to its
neighbors. -/
theorem incidenceCount_toGraph_eq_sum_neighbors (Γ : NumberedGrid) (p : ℕ × ℕ) :
    Γ.toGraph.incidenceCount p = ∑ q ∈ neighborFinset Γ.nodes p, Γ.mult s(p, q) := by
  rw [Graph.incidenceCount_def]
  have hinc : Γ.toGraph.incidenceSet p =
      ⋃ q ∈ neighborFinset Γ.nodes p, {e | Γ.toGraph.IsLink e p q} := by
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_iUnion, Set.mem_ofPred_eq, mem_neighborFinset_iff]
    constructor
    · intro hinc
      obtain ⟨q, hlink⟩ := hinc
      obtain ⟨_, _, _, _, hne⟩ := (isLink_toGraph_iff Γ e p q).mp hlink
      have hnbr := (Γ.mult_support p q (by omega)).2.2
      obtain ⟨d, hd⟩ := areNeighbors_iff.mp hnbr
      exact ⟨q, ⟨d, hd⟩, hlink⟩
    · rintro ⟨q, _, hlink⟩
      exact hlink.inc_left
  rw [hinc, ncard_biUnion_finset]
  · refine Finset.sum_congr rfl fun q _ ↦ Γ.ncard_isLink_toGraph p q
  · intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Set.mem_ofPred_eq.mp h₁).right_unique (Set.mem_ofPred_eq.mp h₂))
  · intro q _
    exact Γ.finite_edgeSet_toGraph.subset fun _ h ↦ (Set.mem_ofPred_eq.mp h).edge_mem

/-- The total incident connection count at `p`, written directly over `neighborFinset`. -/
@[expose] def incidentSum (Γ : NumberedGrid) (p : ℕ × ℕ) : ℕ :=
  ∑ q ∈ neighborFinset Γ.nodes p, Γ.mult s(p, q)

/-- Definitional unfolding of `incidentSum`. -/
theorem incidentSum_def (Γ : NumberedGrid) (p : ℕ × ℕ) :
    Γ.incidentSum p = ∑ q ∈ neighborFinset Γ.nodes p, Γ.mult s(p, q) := rfl

/-- `incidentSum` equals `Γ.toGraph.incidenceCount`. -/
@[simp] theorem incidentSum_eq_incidenceCount_toGraph (Γ : NumberedGrid) (p : ℕ × ℕ) :
    Γ.incidentSum p = Γ.toGraph.incidenceCount p :=
  (Γ.incidenceCount_toGraph_eq_sum_neighbors p).symm

/-- Euler's handshaking theorem on `Γ.toGraph`: the sum of incidence counts over `Γ.nodes` is
even. -/
theorem even_sum_incidenceCount_toGraph (Γ : NumberedGrid) :
    Even (∑ p ∈ Γ.nodes, Γ.toGraph.incidenceCount p) := by
  classical
  have : Finite E(Γ.toGraph) := Γ.instFiniteEdgeToGraph
  let _ : Fintype E(Γ.toGraph) := Fintype.ofFinite E(Γ.toGraph)
  have hsum_v : ∑ p ∈ Γ.nodes, Γ.toGraph.incidenceCount p =
      ∑ x ∈ (Finset.univ : Finset V(Γ.toGraph)), Γ.toGraph.incidenceCount x.1 := by
    rw [← Finset.sum_coe_sort Γ.nodes]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
  have hsum_edges :
      ∑ x ∈ (Finset.univ : Finset V(Γ.toGraph)), Γ.toGraph.incidenceCount x.1 =
        2 * Fintype.card E(Γ.toGraph) := by
    calc
      ∑ x ∈ (Finset.univ : Finset V(Γ.toGraph)), Γ.toGraph.incidenceCount x.1
          = ∑ x ∈ (Finset.univ : Finset V(Γ.toGraph)),
              ∑ _e ∈ Γ.toGraph.incidentEdges {x}, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Graph.card_incidentEdges_singleton Γ.toGraph x, Finset.card_eq_sum_ones]
      _ = ∑ e : E(Γ.toGraph),
            ∑ _x ∈ (Finset.univ : Finset V(Γ.toGraph)) with Γ.toGraph.Inc e.1 _x.1, (1 : ℕ) :=
          Graph.sum_sum_incidentEdges_eq_sum_sum_filter_inc Γ.toGraph
            (Finset.univ : Finset V(Γ.toGraph)) (fun _ ↦ (1 : ℕ))
      _ = ∑ _e : E(Γ.toGraph), 2 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
          have huv_ne : u ≠ v := fun h ↦ by
            subst h
            exact Γ.toGraph_loopless.not_isLoopAt e.1 u huv
          have hpair : (Finset.univ.filter fun x : V(Γ.toGraph) ↦ Γ.toGraph.Inc e.1 x.1) =
              {⟨u, huv.left_mem⟩, ⟨v, huv.right_mem⟩} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Subtype.ext_iff]
            constructor
            · rintro ⟨w, hw⟩
              exact hw.left_eq_or_eq huv
            · rintro (rfl | rfl)
              · exact huv.inc_left
              · exact huv.inc_right
          rw [← Finset.card_eq_sum_ones, hpair, Finset.card_pair]
          exact fun h ↦ huv_ne (congrArg Subtype.val h)
      _ = 2 * Fintype.card E(Γ.toGraph) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hsum_v, hsum_edges]
  exact ⟨Fintype.card E(Γ.toGraph), by omega⟩

/-! ### Initial Grids, Non-Crossing, Solutions, and $k$-Monotonicity -/

/-- A numbered $k$-grid is initial (Definition 1) when it has no connections yet and every node
has a positive magnitude `n ∈ ℕ_{≥ 1}`. -/
def IsInitial (Γ : NumberedGrid) : Prop :=
  (∀ e, Γ.mult e = 0) ∧ ∀ p ∈ Γ.nodes, 0 < Γ.magn p

/-- Definitional unfolding of `IsInitial`. -/
theorem isInitial_def (Γ : NumberedGrid) :
    Γ.IsInitial ↔ (∀ e, Γ.mult e = 0) ∧ ∀ p ∈ Γ.nodes, 0 < Γ.magn p := Iff.rfl

/-- No pair of active connections in `Γ` intersect. -/
def IsNonCrossing (Γ : NumberedGrid) : Prop :=
  ∀ u₁ v₁ u₂ v₂, 0 < Γ.mult s(u₁, v₁) → 0 < Γ.mult s(u₂, v₂) →
    ¬ EdgesCross u₁ v₁ u₂ v₂

/-- Definitional unfolding of `IsNonCrossing`. -/
theorem isNonCrossing_def (Γ : NumberedGrid) :
    Γ.IsNonCrossing ↔
      ∀ u₁ v₁ u₂ v₂, 0 < Γ.mult s(u₁, v₁) → 0 < Γ.mult s(u₂, v₂) →
        ¬ EdgesCross u₁ v₁ u₂ v₂ := Iff.rfl

/-- Geometric characterization: `IsNonCrossing` holds iff distinct active edges have disjoint
open Euclidean line segments in `ℝ × ℝ`. -/
theorem isNonCrossing_iff_disjoint_openSegment (Γ : NumberedGrid) :
    Γ.IsNonCrossing ↔
      ∀ u₁ v₁ u₂ v₂, 0 < Γ.mult s(u₁, v₁) → 0 < Γ.mult s(u₂, v₂) → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (toPlane u₁) (toPlane v₁))
          (openSegment ℝ (toPlane u₂) (toPlane v₂)) := by
  rw [isNonCrossing_def]
  constructor
  · intro hnc u₁ v₁ u₂ v₂ hm₁ hm₂ hne
    have h₁ := (Γ.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)).2.2
    have h₂ := (Γ.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)).2.2
    by_contra hnd
    exact hnc u₁ v₁ u₂ v₂ hm₁ hm₂ ((edgesCross_iff_not_disjoint_openSegment h₁ h₂ hne).mpr hnd)
  · intro hdisj u₁ v₁ u₂ v₂ hm₁ hm₂ hcross
    have h₁ := (Γ.mult_support u₁ v₁ (Nat.ne_of_gt hm₁)).2.2
    have h₂ := (Γ.mult_support u₂ v₂ (Nat.ne_of_gt hm₂)).2.2
    by_cases hne : s(u₁, v₁) = s(u₂, v₂)
    · rw [Sym2.eq_iff] at hne
      rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcross with ⟨hy, hx, _⟩ | ⟨hy, hx, _⟩ <;>
          [exact (areNeighbors_horiz_or_vert_excl h₁ hy hx);
           exact (areNeighbors_horiz_or_vert_excl h₁ hy hx)]
      · rcases hcross with ⟨hy, hx, _⟩ | ⟨hy, hx, _⟩ <;>
          [exact (areNeighbors_horiz_or_vert_excl h₁ hy hx.symm);
           exact (areNeighbors_horiz_or_vert_excl h₁ hy.symm hx)]
    · exact (edgesCross_iff_not_disjoint_openSegment h₁ h₂ hne).mp hcross
        (hdisj u₁ v₁ u₂ v₂ hm₁ hm₂ hne)
where
  areNeighbors_horiz_or_vert_excl {nodes : Finset (ℕ × ℕ)} {u v : ℕ × ℕ}
      (h : AreNeighbors nodes u v) (hy : u.2 = v.2) (hx : u.1 = v.1) : False := by
    rcases h.horiz_or_vert with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ <;> exact hne (by assumption)

/-- `S` solves `Γ` (Definition 3) when `S` has the same capacity `k` and node set, extends `Γ`'s
existing connections, completes every node (`S.magn p = 0`), matches `Γ`'s incidence count plus
remaining magnitude at every node, has no intersecting connections, and is path-connected. -/
def Solves (S Γ : NumberedGrid) : Prop :=
  S.k = Γ.k ∧
  S.nodes = Γ.nodes ∧
  (∀ e, Γ.mult e ≤ S.mult e) ∧
  (∀ p ∈ Γ.nodes, S.magn p = 0) ∧
  (∀ p ∈ Γ.nodes, S.toGraph.incidenceCount p = Γ.toGraph.incidenceCount p + Γ.magn p) ∧
  S.IsNonCrossing ∧
  S.toGraph.Connected

/-- Characterization of `Solves`. -/
theorem solves_iff (S Γ : NumberedGrid) :
    S.Solves Γ ↔
      S.k = Γ.k ∧
      S.nodes = Γ.nodes ∧
      (∀ e, Γ.mult e ≤ S.mult e) ∧
      (∀ p ∈ Γ.nodes, S.magn p = 0) ∧
      (∀ p ∈ Γ.nodes, S.toGraph.incidenceCount p = Γ.toGraph.incidenceCount p + Γ.magn p) ∧
      S.IsNonCrossing ∧
      S.toGraph.Connected := Iff.rfl

/-- A grid `Γ` is already in a solved state (`IsSolved`) when it solves itself. -/
def IsSolved (Γ : NumberedGrid) : Prop :=
  (∀ p ∈ Γ.nodes, Γ.magn p = 0) ∧ Γ.IsNonCrossing ∧ Γ.toGraph.Connected

/-- Definitional unfolding of `IsSolved`. -/
theorem isSolved_def (Γ : NumberedGrid) :
    Γ.IsSolved ↔ (∀ p ∈ Γ.nodes, Γ.magn p = 0) ∧ Γ.IsNonCrossing ∧ Γ.toGraph.Connected :=
  Iff.rfl

/-- Equivalence between `Γ.IsSolved` and `Γ.Solves Γ`. -/
@[simp] theorem isSolved_iff_solves_self (Γ : NumberedGrid) :
    Γ.IsSolved ↔ Γ.Solves Γ := by
  rw [solves_iff, IsSolved]
  refine ⟨fun ⟨hm, hnc, hc⟩ ↦ ⟨rfl, rfl, fun _ ↦ le_rfl, hm, fun p hp ↦ ?_, hnc, hc⟩,
    fun ⟨_, _, _, hm, _, hnc, hc⟩ ↦ ⟨hm, hnc, hc⟩⟩
  rw [hm p hp, add_zero]

/-- `Γ` is solvable if there exists a `NumberedGrid` solving `Γ`. -/
def IsSolvable (Γ : NumberedGrid) : Prop :=
  ∃ S : NumberedGrid, S.Solves Γ

/-- Definitional unfolding of `IsSolvable`. -/
theorem isSolvable_iff (Γ : NumberedGrid) :
    Γ.IsSolvable ↔ ∃ S : NumberedGrid, S.Solves Γ := Iff.rfl

/-- `Γ` is uniquely solved if there exists a unique `NumberedGrid` solving `Γ`. -/
def IsUniquelySolved (Γ : NumberedGrid) : Prop :=
  ∃! S : NumberedGrid, S.Solves Γ

/-- Definitional unfolding of `IsUniquelySolved`. -/
theorem isUniquelySolved_iff (Γ : NumberedGrid) :
    Γ.IsUniquelySolved ↔ ∃! S : NumberedGrid, S.Solves Γ := Iff.rfl

/-- Any uniquely solved grid is solvable. -/
theorem IsUniquelySolved.isSolvable {Γ : NumberedGrid} (h : Γ.IsUniquelySolved) : Γ.IsSolvable :=
  ⟨h.choose, h.choose_spec.1⟩

/-- Relaxing the edge capacity `k` to `k'` preserves solvability (Section 2.1). -/
theorem isSolvable_mono_k {Γ : NumberedGrid} {k' : ℕ} (hk : Γ.k ≤ k') (hsol : Γ.IsSolvable) :
    NumberedGrid.IsSolvable
      { Γ with
        k := k'
        k_pos := lt_of_lt_of_le Γ.k_pos hk
        mult_le_k := fun e ↦ (Γ.mult_le_k e).trans hk } := by
  rcases hsol with ⟨S, hSk, hSn, hmult, hSm, hdeg, hnc, hconn⟩
  refine ⟨{ S with
    k := k'
    k_pos := lt_of_lt_of_le Γ.k_pos hk
    mult_le_k := fun e ↦ (S.mult_le_k e).trans (hSk ▸ hk) }, rfl, hSn, hmult, hSm, ?_, hnc,
    hconn⟩
  intro p hp
  simpa only [incidenceCount_toGraph_eq_sum_neighbors] using hdeg p hp

end NumberedGrid

end Papers.arxiv_2210_02888
