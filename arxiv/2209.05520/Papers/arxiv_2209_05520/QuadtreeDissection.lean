module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Dissection Boxes, Nested Integer Portals, and Segment Contraction Gluing

Defines the geometric and combinatorial primitives shared by the Arora–Asano structure theorem
(`QuadtreePatch.lean`) and the bottom-up polynomial-time DP (`QuadtreeDP.lean`):

- `DBox`: axis-aligned binary dissection rectangle `((x0, y0), (w, h))` representing
  `[2*x0, 2*(x0 + w)] × [2*y0, 2*(y0 + h)]` in the `2`-scaled grid, together with alternating
  vertical/horizontal splits (`DBox.child1`, `DBox.child2`) and level-order leaf enumeration
  (`splitLevel`, `pairAdjacent`).
- `portalPt`, `liftPortal1`, `liftPortal2`: exact `m0`-scaled integer portal coordinates
  (`2 * m0 + 1` portals per side, `4 * (2 * m0 + 1)` boundary slots) with exact coordinate
  equality across parent/child nesting (`portalPt_liftPortal1_outer`, `portalPt_liftPortal2_outer`,
  `portalPt_liftPortal_wall`).
- `ColorState`, `contractOne`, `contractAll`, `glueColorSegs`: single-color DP state and
  wall-contraction gluing with exact walk-cost soundness (`contractAll_walkCost_le`,
  `contractAll_closed_tourCost_le`), terminal permutation preservation (`contractAll_perm`), and
  confluence/completeness for arbitrary walk decompositions.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Binary Dissection Boxes and Level-Order Tree Indexing -/

/-- An axis-aligned binary dissection box `((x0, y0), (w, h))` representing the integer rectangle
`[x0, x0 + w) × [y0, y0 + h)` (equivalently `[2*x0, 2*(x0 + w)] × [2*y0, 2*(y0 + h)]` in the
`2`-scaled grid where grid points sit at odd coordinates `(2*u + 1, 2*v + 1)`). -/
abbrev DBox := (ℕ × ℕ) × (ℕ × ℕ)

/-- Root box `[0, 2*L) × [0, 2*L)` for a shifted grid of half-width `L`. -/
@[expose] def rootDBox (L : ℕ) : DBox := ((0, 0), (2 * L, 2 * L))

theorem rootDBox_eq (L : ℕ) : rootDBox L = ((0, 0), (2 * L, 2 * L)) := rfl

/-- Whether a dissection box `b` splits vertically (`h ≤ w`) or horizontally (`w < h`). -/
@[expose] def DBox.isVert (b : DBox) : Bool := decide (b.2.2 ≤ b.2.1)

theorem DBox.isVert_eq (b : DBox) : b.isVert = decide (b.2.2 ≤ b.2.1) := rfl

/-- Whether a dissection box `b` is a `1 × 1` leaf cell. -/
@[expose] def DBox.isLeaf (b : DBox) : Bool := decide (b.2.1 ≤ 1 ∧ b.2.2 ≤ 1)

theorem DBox.isLeaf_eq (b : DBox) : b.isLeaf = decide (b.2.1 ≤ 1 ∧ b.2.2 ≤ 1) := rfl

/-- Left (vertical split) or bottom (horizontal split) child of `b`. -/
@[expose] def DBox.child1 (b : DBox) : DBox :=
  if b.isVert then ((b.1.1, b.1.2), (b.2.1 / 2, b.2.2))
  else ((b.1.1, b.1.2), (b.2.1, b.2.2 / 2))

theorem DBox.child1_eq (b : DBox) :
    b.child1 =
      if b.isVert then ((b.1.1, b.1.2), (b.2.1 / 2, b.2.2))
      else ((b.1.1, b.1.2), (b.2.1, b.2.2 / 2)) := rfl

/-- Right (vertical split) or top (horizontal split) child of `b`. -/
@[expose] def DBox.child2 (b : DBox) : DBox :=
  if b.isVert then ((b.1.1 + b.2.1 / 2, b.1.2), (b.2.1 / 2, b.2.2))
  else ((b.1.1, b.1.2 + b.2.2 / 2), (b.2.1, b.2.2 / 2))

theorem DBox.child2_eq (b : DBox) :
    b.child2 =
      if b.isVert then ((b.1.1 + b.2.1 / 2, b.1.2), (b.2.1 / 2, b.2.2))
      else ((b.1.1, b.1.2 + b.2.2 / 2), (b.2.1, b.2.2 / 2)) := rfl

/-- Whether shifted integer grid cell `(u, v)` lies inside box `b`. -/
@[expose] def DBox.contains (b : DBox) (p : ℕ × ℕ) : Bool :=
  decide (b.1.1 ≤ p.1 ∧ p.1 < b.1.1 + b.2.1 ∧ b.1.2 ≤ p.2 ∧ p.2 < b.1.2 + b.2.2)

theorem DBox.contains_eq (b : DBox) (p : ℕ × ℕ) :
    b.contains p =
      decide (b.1.1 ≤ p.1 ∧ p.1 < b.1.1 + b.2.1 ∧ b.1.2 ≤ p.2 ∧ p.2 < b.1.2 + b.2.2) := rfl

/-- A valid dyadic dissection box has `w = 2^a` and `h = 2^b` with `b = a` or `b = a + 1`. -/
@[expose] def DBox.Valid (b : DBox) : Prop :=
  ∃ k : ℕ, (b.2.1 = 2 ^ k ∧ b.2.2 = 2 ^ k) ∨ (b.2.1 = 2 ^ k ∧ b.2.2 = 2 ^ (k + 1))

theorem DBox.valid_root (h : ℕ) : (rootDBox (2 ^ h)).Valid := by
  refine ⟨h + 1, Or.inl ⟨?_, ?_⟩⟩ <;> simp [rootDBox, pow_succ, Nat.mul_comm]

theorem DBox.valid_children {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false) :
    b.child1.Valid ∧ b.child2.Valid ∧
      (b.isVert = true → 2 * (b.2.1 / 2) = b.2.1 ∧ 1 ≤ b.2.1 / 2) ∧
      (b.isVert = false → 2 * (b.2.2 / 2) = b.2.2 ∧ 1 ≤ b.2.2 / 2) := by
  obtain ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ := hv
  · have hk : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0; simp [DBox.isLeaf, hw, hh] at hnot
    have hvert : b.isVert = true := by simp [DBox.isVert, hw, hh]
    have hdiv : b.2.1 / 2 = 2 ^ (k - 1) := by
      rw [hw]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      omega
    have h2 : 2 * (b.2.1 / 2) = b.2.1 := by
      rw [hdiv, hw]
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ b.2.1 / 2 := by rw [hdiv]; exact Nat.one_le_pow _ _ (by norm_num)
    refine ⟨⟨k - 1, Or.inr ⟨?_, ?_⟩⟩, ⟨k - 1, Or.inr ⟨?_, ?_⟩⟩, fun _ => ⟨h2, hpos⟩,
      fun hf => by simp [hvert] at hf⟩
    · simp [DBox.child1, hvert, hdiv]
    · simp [DBox.child1, hvert, hh, show k - 1 + 1 = k by omega]
    · simp [DBox.child2, hvert, hdiv]
    · simp [DBox.child2, hvert, hh, show k - 1 + 1 = k by omega]
  · have hlt : b.2.1 < b.2.2 := by
      rw [hw, hh, pow_succ]; have := Nat.one_le_pow k 2 (by norm_num); omega
    have hvert : b.isVert = false := by simp [DBox.isVert]; omega
    have hdiv : b.2.2 / 2 = 2 ^ k := by rw [hh, pow_succ]; omega
    have h2 : 2 * (b.2.2 / 2) = b.2.2 := by rw [hdiv, hh, pow_succ]; ring
    have hpos : 1 ≤ b.2.2 / 2 := by rw [hdiv]; exact Nat.one_le_pow _ _ (by norm_num)
    refine ⟨⟨k, Or.inl ⟨?_, ?_⟩⟩, ⟨k, Or.inl ⟨?_, ?_⟩⟩, fun ht => by simp [hvert] at ht,
      fun _ => ⟨h2, hpos⟩⟩
    · simp [DBox.child1, hvert, hw]
    · simp [DBox.child1, hvert, hdiv]
    · simp [DBox.child2, hvert, hw]
    · simp [DBox.child2, hvert, hdiv]

theorem DBox.contains_children_iff {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    (p : ℕ × ℕ) :
    (b.contains p = true ↔ b.child1.contains p = true ∨ b.child2.contains p = true) ∧
      ¬ (b.child1.contains p = true ∧ b.child2.contains p = true) := by
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children hv hnot
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, _⟩ := hV hvf
    simp only [DBox.contains, DBox.child1, DBox.child2, hvf, ↓reduceIte, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  | false =>
    obtain ⟨h2, _⟩ := hH hvf
    simp only [DBox.contains, DBox.child1, DBox.child2, hvf, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, by omega⟩

/-- One top-down binary split step on a level of dissection boxes. -/
@[expose] def splitLevel (boxes : List DBox) : List DBox :=
  boxes.flatMap fun b => [b.child1, b.child2]

theorem splitLevel_eq (boxes : List DBox) :
    splitLevel boxes = boxes.flatMap fun b => [b.child1, b.child2] := rfl

/-- Pairs consecutive elements `(a₀, a₁), (a₂, a₃), ...` of a list (used to merge child levels). -/
@[expose] def pairAdjacent {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairAdjacent rest
  | _ => []

@[simp] theorem pairAdjacent_nil {α : Type*} : pairAdjacent ([] : List α) = [] := rfl

@[simp] theorem pairAdjacent_singleton {α : Type*} (a : α) : pairAdjacent [a] = [] := rfl

@[simp] theorem pairAdjacent_cons_cons {α : Type*} (a b : α) (rest : List α) :
    pairAdjacent (a :: b :: rest) = (a, b) :: pairAdjacent rest := rfl

theorem pairAdjacent_append {α : Type*} (l₁ l₂ : List α) (heven : Even l₁.length) :
    pairAdjacent (l₁ ++ l₂) = pairAdjacent l₁ ++ pairAdjacent l₂ := by
  obtain ⟨k, hk⟩ := heven
  induction k generalizing l₁ with
  | zero =>
    have hnil : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [pairAdjacent]
  | succ k ih =>
    rcases l₁ with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hk
    · simp at hk; omega
    · simp only [List.cons_append, pairAdjacent, List.length_cons] at hk ⊢
      rw [ih rest (by omega)]

theorem pairAdjacent_flatMap_pair {α β : Type*} (l : List α) (f g : α → β) :
    pairAdjacent (l.flatMap fun a => [f a, g a]) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, pairAdjacent, List.map_cons,
      ih]

/-- Iterates `splitLevel` `d` times starting from `[rootDBox L]`. -/
@[expose] def dissectionLevel (L d : ℕ) : List DBox :=
  (List.range d).foldl (fun acc _ => splitLevel acc) [rootDBox L]

theorem dissectionLevel_zero (L : ℕ) : dissectionLevel L 0 = [rootDBox L] := rfl

theorem dissectionLevel_succ (L d : ℕ) :
    dissectionLevel L (d + 1) = splitLevel (dissectionLevel L d) := by
  unfold dissectionLevel
  rw [List.range_succ, List.foldl_append]
  rfl

theorem dissectionLevel_length (L d : ℕ) : (dissectionLevel L d).length = 2 ^ d := by
  induction d with
  | zero => simp [dissectionLevel_zero]
  | succ d ih =>
    rw [dissectionLevel_succ]
    have hlen : ∀ l : List DBox, (splitLevel l).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp [splitLevel]
      | cons b bs ihb =>
        simp only [splitLevel, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ihb ⊢
        omega
    rw [hlen, ih, pow_succ, Nat.mul_comm]

theorem dissectionLevel_dims (h d : ℕ) (hd : d ≤ 2 * (h + 1)) :
    ∀ b ∈ dissectionLevel (2 ^ h) d,
      b.2.1 = 2 ^ (h + 1 - (d + 1) / 2) ∧ b.2.2 = 2 ^ (h + 1 - d / 2) := by
  induction d with
  | zero =>
    intro b hb
    simp only [dissectionLevel_zero, List.mem_singleton] at hb
    subst hb
    simp [rootDBox, pow_succ, Nat.mul_comm]
  | succ d ih =>
    intro b hb
    rw [dissectionLevel_succ] at hb
    obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hb
    obtain ⟨hw, hh⟩ := ih (by omega) p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    by_cases heven : d % 2 = 0
    · have hsub : h + 1 - (d + 1) / 2 = h + 1 - d / 2 := by omega
      have hvert : p.isVert = true := by simp [DBox.isVert, hw, hh, hsub]
      have hdiv : p.2.1 / 2 = 2 ^ (h + 1 - (d + 2) / 2) := by
        rw [hw]
        conv_lhs => rw [show h + 1 - (d + 1) / 2 = (h + 1 - (d + 2) / 2) + 1 by omega, pow_succ]
        omega
      have hh' : p.2.2 = 2 ^ (h + 1 - (d + 1) / 2) := by rw [hh, ← hsub]
      rcases hmem with rfl | rfl <;>
        exact ⟨by simp [DBox.child1, DBox.child2, hvert, hdiv]; omega,
          by simp [DBox.child1, DBox.child2, hvert, hh']⟩
    · have hlt : h + 1 - (d + 1) / 2 < h + 1 - d / 2 := by omega
      have hpow_lt : 2 ^ (h + 1 - (d + 1) / 2) < 2 ^ (h + 1 - d / 2) :=
        Nat.pow_lt_pow_right (by norm_num) hlt
      have hvert : p.isVert = false := by simp [DBox.isVert, hw, hh]; omega
      have hdiv : p.2.2 / 2 = 2 ^ (h + 1 - (d + 1) / 2) := by
        rw [hh]
        conv_lhs => rw [show h + 1 - d / 2 = (h + 1 - (d + 1) / 2) + 1 by omega, pow_succ]
        omega
      have hw' : p.2.1 = 2 ^ (h + 1 - (d + 2) / 2) := by
        rw [hw, show (d + 2) / 2 = (d + 1) / 2 by omega]
      rcases hmem with rfl | rfl <;>
        exact ⟨by simp [DBox.child1, DBox.child2, hvert, hw']; omega,
          by simp [DBox.child1, DBox.child2, hvert, hdiv]⟩

theorem dissectionLevel_valid (h d : ℕ) (hd : d ≤ 2 * (h + 1)) :
    ∀ b ∈ dissectionLevel (2 ^ h) d, b.Valid := by
  intro b hb
  obtain ⟨hw, hh⟩ := dissectionLevel_dims h d hd b hb
  by_cases heven : d % 2 = 0
  · refine ⟨h + 1 - d / 2, Or.inl ⟨?_, hh⟩⟩
    rw [hw, show (d + 1) / 2 = d / 2 by omega]
  · refine ⟨h + 1 - (d + 1) / 2, Or.inr ⟨hw, ?_⟩⟩
    rw [hh, show h + 1 - d / 2 = (h + 1 - (d + 1) / 2) + 1 by omega]

theorem dissectionLevel_leaves (h : ℕ) :
    ∀ b ∈ dissectionLevel (2 ^ h) (2 * (h + 1)), b.2.1 = 1 ∧ b.2.2 = 1 := by
  intro b hb
  obtain ⟨hw, hh⟩ := dissectionLevel_dims h (2 * (h + 1)) le_rfl b hb
  have h1 : h + 1 - (2 * (h + 1) + 1) / 2 = 0 := by omega
  have h2 : h + 1 - 2 * (h + 1) / 2 = 0 := by omega
  rw [h1] at hw; rw [h2] at hh
  exact ⟨hw, hh⟩

theorem dissectionLevel_internal (h d : ℕ) (hd : d < 2 * (h + 1)) :
    ∀ b ∈ dissectionLevel (2 ^ h) d, b.isLeaf = false := by
  intro b hb
  obtain ⟨hw, hh⟩ := dissectionLevel_dims h d hd.le b hb
  have hge : 1 ≤ h + 1 - d / 2 := by omega
  have hpow : 2 ≤ 2 ^ (h + 1 - d / 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (h + 1 - d / 2) := Nat.pow_le_pow_right (by norm_num) hge
  simp only [DBox.isLeaf, decide_eq_false_iff_not, not_and]
  omega

/-- Every shifted grid cell `(u, v) ∈ [0, 2*L)²` is contained in a unique box at each level `d`. -/
theorem dissectionLevel_contains_unique (h d : ℕ) (hd : d ≤ 2 * (h + 1))
    {p : ℕ × ℕ} (hp1 : p.1 < 2 * 2 ^ h) (hp2 : p.2 < 2 * 2 ^ h) :
    ((dissectionLevel (2 ^ h) d).filter fun b => b.contains p).length = 1 := by
  induction d with
  | zero =>
    simp [dissectionLevel_zero, DBox.contains, rootDBox, hp1, hp2]
  | succ d ih =>
    rw [dissectionLevel_succ]
    have hflt_fm : ∀ (L : List DBox),
        (∀ b ∈ L, b.Valid ∧ b.isLeaf = false) →
        ((splitLevel L).filter fun c => c.contains p).length =
          (L.filter fun b => b.contains p).length := by
      intro L hL
      induction L with
      | nil => simp [splitLevel]
      | cons b bs ihb =>
        have hbv := hL b List.mem_cons_self
        have hrec := ihb fun c hc => hL c (List.mem_cons_of_mem _ hc)
        obtain ⟨hiff, hdisj⟩ := DBox.contains_children_iff hbv.1 hbv.2 p
        dsimp only [splitLevel] at hrec
        simp only [splitLevel, List.flatMap_cons, List.filter_append, List.length_append,
          List.filter_cons, List.filter_nil]
        cases h0 : b.contains p <;> cases h1 : b.child1.contains p <;>
          cases h2 : b.child2.contains p <;> simp_all <;> omega
    rw [hflt_fm _ (fun b hb => ⟨dissectionLevel_valid h d (by omega) b hb,
      dissectionLevel_internal h d (by omega) b hb⟩)]
    exact ih (by omega)

/-! ### Exact `m0`-Scaled Integer Portal Coordinates and Nesting Maps -/

/-- Number of portal slots per side (`2 * m0 + 1` including both endpoints). -/
@[expose] def sidePortals (m0 : ℕ) : ℕ := 2 * m0 + 1

theorem sidePortals_eq (m0 : ℕ) : sidePortals m0 = 2 * m0 + 1 := rfl

/-- Total number of boundary portal slots on a box (`4 * (2 * m0 + 1)`). -/
@[expose] def totalPortals (m0 : ℕ) : ℕ := 4 * sidePortals m0

theorem totalPortals_eq (m0 : ℕ) : totalPortals m0 = 4 * sidePortals m0 := rfl

/-- `m0`-scaled coordinates `(m0 * (2*u + 1), m0 * (2*v + 1))` of shifted grid point `(u, v)`. -/
@[expose] def gridCenterScaled (m0 : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (m0 * (2 * p.1 + 1), m0 * (2 * p.2 + 1))

theorem gridCenterScaled_eq (m0 : ℕ) (p : ℕ × ℕ) :
    gridCenterScaled m0 p = (m0 * (2 * p.1 + 1), m0 * (2 * p.2 + 1)) := rfl

theorem dist_gridCenterScaled (m0 : ℕ) (p q : ℕ × ℕ) :
    dist (natPtToPlane (gridCenterScaled m0 p)) (natPtToPlane (gridCenterScaled m0 q)) =
      (2 * (m0 : ℝ)) * dist (natPtToPlane p) (natPtToPlane q) := by
  rw [dist_eq_sqrt_plane, dist_eq_sqrt_plane]
  simp only [gridCenterScaled, natPtToPlane_eq, mkPlane_zero, mkPlane_one]
  have h1 : (((m0 * (2 * p.1 + 1) : ℕ) : ℝ) - ((m0 * (2 * q.1 + 1) : ℕ) : ℝ)) ^ 2 +
      (((m0 * (2 * p.2 + 1) : ℕ) : ℝ) - ((m0 * (2 * q.2 + 1) : ℕ) : ℝ)) ^ 2 =
      (2 * (m0 : ℝ)) ^ 2 * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
    push_cast; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Exact `m0`-scaled integer coordinates of boundary portal slot `p < 4 * (2 * m0 + 1)` on box `b`:
side `0` = bottom, `1` = right, `2` = top, `3` = left. -/
@[expose] def portalPt (m0 : ℕ) (b : DBox) (p : ℕ) : ℕ × ℕ :=
  let s := p / sidePortals m0
  let k := p % sidePortals m0
  if s = 0 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * b.1.2)
  else if s = 1 then (2 * m0 * (b.1.1 + b.2.1), 2 * m0 * b.1.2 + k * b.2.2)
  else if s = 2 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * (b.1.2 + b.2.2))
  else (2 * m0 * b.1.1, 2 * m0 * b.1.2 + k * b.2.2)

theorem portalPt_eq (m0 : ℕ) (b : DBox) (p : ℕ) :
    portalPt m0 b p =
      let s := p / sidePortals m0; let k := p % sidePortals m0
      if s = 0 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * b.1.2)
      else if s = 1 then (2 * m0 * (b.1.1 + b.2.1), 2 * m0 * b.1.2 + k * b.2.2)
      else if s = 2 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * (b.1.2 + b.2.2))
      else (2 * m0 * b.1.1, 2 * m0 * b.1.2 + k * b.2.2) := rfl

/-- Lifts a portal `p` of `b.child1` to either `Sum.inl wallIdx` (on the shared wall with `child2`)
or `Sum.inr parentPortal` (on `∂b`), returning `none` for child-only odd portals on split sides. -/
@[expose] def liftPortal1 (m0 : ℕ) (isVert : Bool) (p : ℕ) : Option (Sum ℕ ℕ) :=
  let ps := sidePortals m0
  let s := p / ps
  let k := p % ps
  if isVert then
    if s = 1 then some (Sum.inl k)
    else if s = 3 then some (Sum.inr (3 * ps + k))
    else if s = 0 then if k % 2 = 0 then some (Sum.inr (k / 2)) else none
    else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + k / 2)) else none
    else none
  else
    if s = 2 then some (Sum.inl k)
    else if s = 0 then some (Sum.inr k)
    else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + k / 2)) else none
    else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + k / 2)) else none
    else none

theorem liftPortal1_eq (m0 : ℕ) (isVert : Bool) (p : ℕ) :
    liftPortal1 m0 isVert p =
      let ps := sidePortals m0; let s := p / ps; let k := p % ps
      if isVert then
        if s = 1 then some (Sum.inl k)
        else if s = 3 then some (Sum.inr (3 * ps + k))
        else if s = 0 then if k % 2 = 0 then some (Sum.inr (k / 2)) else none
        else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + k / 2)) else none
        else none
      else
        if s = 2 then some (Sum.inl k)
        else if s = 0 then some (Sum.inr k)
        else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + k / 2)) else none
        else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + k / 2)) else none
        else none := rfl

/-- Lifts a portal `p` of `b.child2` to either `Sum.inl wallIdx` (shared wall) or
`Sum.inr parentPortal` (outer boundary of `b`), returning `none` for child-only odd portals. -/
@[expose] def liftPortal2 (m0 : ℕ) (isVert : Bool) (p : ℕ) : Option (Sum ℕ ℕ) :=
  let ps := sidePortals m0
  let s := p / ps
  let k := p % ps
  if isVert then
    if s = 3 then some (Sum.inl k)
    else if s = 1 then some (Sum.inr (ps + k))
    else if s = 0 then if k % 2 = 0 then some (Sum.inr (m0 + k / 2)) else none
    else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + (m0 + k / 2))) else none
    else none
  else
    if s = 0 then some (Sum.inl k)
    else if s = 2 then some (Sum.inr (2 * ps + k))
    else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + (m0 + k / 2))) else none
    else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + (m0 + k / 2))) else none
    else none

theorem liftPortal2_eq (m0 : ℕ) (isVert : Bool) (p : ℕ) :
    liftPortal2 m0 isVert p =
      let ps := sidePortals m0; let s := p / ps; let k := p % ps
      if isVert then
        if s = 3 then some (Sum.inl k)
        else if s = 1 then some (Sum.inr (ps + k))
        else if s = 0 then if k % 2 = 0 then some (Sum.inr (m0 + k / 2)) else none
        else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + (m0 + k / 2))) else none
        else none
      else
        if s = 0 then some (Sum.inl k)
        else if s = 2 then some (Sum.inr (2 * ps + k))
        else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + (m0 + k / 2))) else none
        else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + (m0 + k / 2))) else none
        else none := rfl

private theorem div_mod_sidePortals {m0 s k : ℕ} (hk : k < sidePortals m0) :
    (s * sidePortals m0 + k) / sidePortals m0 = s ∧
      (s * sidePortals m0 + k) % sidePortals m0 = k := by
  have hps : 0 < sidePortals m0 := by unfold sidePortals; omega
  constructor
  · rw [Nat.mul_comm s, Nat.mul_add_div hps, Nat.div_eq_of_lt hk, add_zero]
  · rw [Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem portalPt_eq_of_div_mod {m0 : ℕ} {b : DBox} {p s k : ℕ}
    (hs : p / sidePortals m0 = s) (hk : p % sidePortals m0 = k) :
    portalPt m0 b p =
      if s = 0 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * b.1.2)
      else if s = 1 then (2 * m0 * (b.1.1 + b.2.1), 2 * m0 * b.1.2 + k * b.2.2)
      else if s = 2 then (2 * m0 * b.1.1 + k * b.2.1, 2 * m0 * (b.1.2 + b.2.2))
      else (2 * m0 * b.1.1, 2 * m0 * b.1.2 + k * b.2.2) := by
  simp [portalPt, hs, hk]

theorem portalPt_liftPortal1_outer {m0 : ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    {p pP : ℕ} (hp : p < totalPortals m0)
    (hlift : liftPortal1 m0 b.isVert p = some (Sum.inr pP)) :
    pP < totalPortals m0 ∧ portalPt m0 b.child1 p = portalPt m0 b pP := by
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children hv hnot
  unfold liftPortal1 at hlift
  dsimp only at hlift
  set ps := sidePortals m0
  have hps_pos : 0 < ps := by dsimp [ps, sidePortals]; omega
  set s := p / ps
  set k := p % ps
  have hk_lt : k < ps := Nat.mod_lt p hps_pos
  have hk_le : k ≤ 2 * m0 := by dsimp [ps, sidePortals] at hk_lt; omega
  have hs_lt : s < 4 := by
    dsimp only [s, ps]; unfold totalPortals at hp
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  change (if b.isVert then
      if s = 1 then some (Sum.inl k)
      else if s = 3 then some (Sum.inr (3 * ps + k))
      else if s = 0 then if k % 2 = 0 then some (Sum.inr (k / 2)) else none
      else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + k / 2)) else none
      else none
    else
      if s = 2 then some (Sum.inl k)
      else if s = 0 then some (Sum.inr k)
      else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + k / 2)) else none
      else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + k / 2)) else none
      else none) = some (Sum.inr pP) at hlift
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, _⟩ := hV hvf
    simp only [hvf, ↓reduceIte] at hlift
    match hs : s with
    | 1 => simp at hlift
    | 3 =>
      simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Option.some.injEq,
        Sum.inr.injEq] at hlift
      subst hlift
      obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 3) hk_lt
      refine ⟨by unfold totalPortals; dsimp [ps] at hk_lt ⊢; omega, ?_⟩
      rw [portalPt_eq_of_div_mod (s := 3) (k := k) hs rfl,
        portalPt_eq_of_div_mod (s := 3) (k := k) hd hm]
      simp [DBox.child1, hvf]
    | 0 =>
      simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : k / 2 < sidePortals m0 := by dsimp [ps] at hk_lt; omega
        have hd : (k / 2) / sidePortals m0 = 0 := Nat.div_eq_of_lt hk2
        have hm : (k / 2) % sidePortals m0 = k / 2 := Nat.mod_eq_of_lt hk2
        refine ⟨by unfold totalPortals; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 0) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 0) (k := k / 2) hd hm]
        have hmul : k * (b.2.1 / 2) = (k / 2) * b.2.1 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.mul_comm 2, Nat.mul_assoc, h2]
        simp [DBox.child1, hvf, hmul]
      · simp [hev] at hlift
    | 2 =>
      simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : k / 2 < sidePortals m0 := by dsimp [ps] at hk_lt; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 2) hk2
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 2) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 2) (k := k / 2) hd hm]
        have hmul : k * (b.2.1 / 2) = (k / 2) * b.2.1 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.mul_comm 2, Nat.mul_assoc, h2]
        simp [DBox.child1, hvf, hmul]
      · simp [hev] at hlift
    | _ + 4 => omega
  | false =>
    obtain ⟨h2, _⟩ := hH hvf
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hlift
    match hs : s with
    | 2 => simp at hlift
    | 0 =>
      simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, Option.some.injEq,
        Sum.inr.injEq] at hlift
      subst hlift
      have hk' : k < sidePortals m0 := hk_lt
      have hd : k / sidePortals m0 = 0 := Nat.div_eq_of_lt hk'
      have hm : k % sidePortals m0 = k := Nat.mod_eq_of_lt hk'
      refine ⟨by unfold totalPortals; omega, ?_⟩
      rw [portalPt_eq_of_div_mod (s := 0) (k := k) hs rfl,
        portalPt_eq_of_div_mod (s := 0) (k := k) hd hm]
      simp [DBox.child1, hvf]
    | 1 =>
      simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : k / 2 < sidePortals m0 := by dsimp [ps] at hk_lt; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 1) hk2
        simp only [one_mul] at hd hm
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 1) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 1) (k := k / 2) hd hm]
        have hmul : k * (b.2.2 / 2) = (k / 2) * b.2.2 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.mul_comm 2, Nat.mul_assoc, h2]
        simp [DBox.child1, hvf, hmul]
      · simp [hev] at hlift
    | 3 =>
      simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : k / 2 < sidePortals m0 := by dsimp [ps] at hk_lt; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 3) hk2
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 3) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 3) (k := k / 2) hd hm]
        have hmul : k * (b.2.2 / 2) = (k / 2) * b.2.2 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.mul_comm 2, Nat.mul_assoc, h2]
        simp [DBox.child1, hvf, hmul]
      · simp [hev] at hlift
    | _ + 4 => omega

theorem portalPt_liftPortal2_outer {m0 : ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    {p pP : ℕ} (hp : p < totalPortals m0)
    (hlift : liftPortal2 m0 b.isVert p = some (Sum.inr pP)) :
    pP < totalPortals m0 ∧ portalPt m0 b.child2 p = portalPt m0 b pP := by
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children hv hnot
  unfold liftPortal2 at hlift
  dsimp only at hlift
  set ps := sidePortals m0
  have hps_pos : 0 < ps := by dsimp [ps, sidePortals]; omega
  set s := p / ps
  set k := p % ps
  have hk_lt : k < ps := Nat.mod_lt p hps_pos
  have hk_le : k ≤ 2 * m0 := by dsimp [ps, sidePortals] at hk_lt; omega
  have hs_lt : s < 4 := by
    dsimp only [s, ps]; unfold totalPortals at hp
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  change (if b.isVert then
      if s = 3 then some (Sum.inl k)
      else if s = 1 then some (Sum.inr (ps + k))
      else if s = 0 then if k % 2 = 0 then some (Sum.inr (m0 + k / 2)) else none
      else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + (m0 + k / 2))) else none
      else none
    else
      if s = 0 then some (Sum.inl k)
      else if s = 2 then some (Sum.inr (2 * ps + k))
      else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + (m0 + k / 2))) else none
      else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + (m0 + k / 2))) else none
      else none) = some (Sum.inr pP) at hlift
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, _⟩ := hV hvf
    simp only [hvf, ↓reduceIte] at hlift
    match hs : s with
    | 3 => simp at hlift
    | 1 =>
      simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, Option.some.injEq,
        Sum.inr.injEq] at hlift
      subst hlift
      obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 1) hk_lt
      simp only [one_mul] at hd hm
      refine ⟨by unfold totalPortals; dsimp [ps] at hk_lt ⊢; omega, ?_⟩
      rw [portalPt_eq_of_div_mod (s := 1) (k := k) hs rfl,
        portalPt_eq_of_div_mod (s := 1) (k := k) hd hm]
      simp only [DBox.child2, hvf, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      exact Prod.ext (by dsimp only; congr 1; omega) rfl
    | 0 =>
      simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : m0 + k / 2 < sidePortals m0 := by dsimp [sidePortals]; omega
        have hd : (m0 + k / 2) / sidePortals m0 = 0 := Nat.div_eq_of_lt hk2
        have hm : (m0 + k / 2) % sidePortals m0 = m0 + k / 2 := Nat.mod_eq_of_lt hk2
        refine ⟨by unfold totalPortals; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 0) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 0) (k := m0 + k / 2) hd hm]
        have hmul : 2 * m0 * (b.1.1 + b.2.1 / 2) + k * (b.2.1 / 2) =
            2 * m0 * b.1.1 + (m0 + k / 2) * b.2.1 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          have h2' : b.2.1 = 2 * (b.2.1 / 2) := h2.symm
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [h2']
          ring
        simp [DBox.child2, hvf, hmul]
      · simp [hev] at hlift
    | 2 =>
      simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : m0 + k / 2 < sidePortals m0 := by dsimp [sidePortals]; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 2) hk2
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 2) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 2) (k := m0 + k / 2) hd hm]
        have hmul : 2 * m0 * (b.1.1 + b.2.1 / 2) + k * (b.2.1 / 2) =
            2 * m0 * b.1.1 + (m0 + k / 2) * b.2.1 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          have h2' : b.2.1 = 2 * (b.2.1 / 2) := h2.symm
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [h2']
          ring
        simp [DBox.child2, hvf, hmul]
      · simp [hev] at hlift
    | _ + 4 => omega
  | false =>
    obtain ⟨h2, _⟩ := hH hvf
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hlift
    match hs : s with
    | 0 => simp at hlift
    | 2 =>
      simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Option.some.injEq,
        Sum.inr.injEq] at hlift
      subst hlift
      obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 2) hk_lt
      refine ⟨by unfold totalPortals; dsimp [ps] at hk_lt ⊢; omega, ?_⟩
      rw [portalPt_eq_of_div_mod (s := 2) (k := k) hs rfl,
        portalPt_eq_of_div_mod (s := 2) (k := k) hd hm]
      simp only [DBox.child2, hvf, Bool.false_eq_true, ↓reduceIte,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      exact Prod.ext rfl (by dsimp only; congr 1; omega)
    | 1 =>
      simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : m0 + k / 2 < sidePortals m0 := by dsimp [sidePortals]; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 1) hk2
        simp only [one_mul] at hd hm
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 1) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 1) (k := m0 + k / 2) hd hm]
        have hmul : 2 * m0 * (b.1.2 + b.2.2 / 2) + k * (b.2.2 / 2) =
            2 * m0 * b.1.2 + (m0 + k / 2) * b.2.2 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          have h2' : b.2.2 = 2 * (b.2.2 / 2) := h2.symm
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [h2']
          ring
        simp [DBox.child2, hvf, hmul]
      · simp [hev] at hlift
    | 3 =>
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hlift
        subst hlift
        have hk2 : m0 + k / 2 < sidePortals m0 := by dsimp [sidePortals]; omega
        obtain ⟨hd, hm⟩ := div_mod_sidePortals (s := 3) hk2
        refine ⟨by unfold totalPortals; dsimp [ps]; omega, ?_⟩
        rw [portalPt_eq_of_div_mod (s := 3) (k := k) hs rfl,
          portalPt_eq_of_div_mod (s := 3) (k := m0 + k / 2) hd hm]
        have hmul : 2 * m0 * (b.1.2 + b.2.2 / 2) + k * (b.2.2 / 2) =
            2 * m0 * b.1.2 + (m0 + k / 2) * b.2.2 := by
          have hk_eq : k = 2 * (k / 2) := by omega
          have h2' : b.2.2 = 2 * (b.2.2 / 2) := h2.symm
          conv_lhs => rw [hk_eq]
          conv_rhs => rw [h2']
          ring
        simp [DBox.child2, hvf, hmul]
      · simp [hev] at hlift
    | _ + 4 => omega

theorem portalPt_liftPortal_wall {m0 : ℕ} {b : DBox} {p1 p2 w : ℕ}
    (h1 : liftPortal1 m0 b.isVert p1 = some (Sum.inl w))
    (h2 : liftPortal2 m0 b.isVert p2 = some (Sum.inl w)) :
    portalPt m0 b.child1 p1 = portalPt m0 b.child2 p2 := by
  unfold liftPortal1 at h1; unfold liftPortal2 at h2
  dsimp only at h1 h2
  cases hvf : b.isVert with
  | true =>
    simp only [hvf, ↓reduceIte] at h1 h2
    have hs1 : p1 / sidePortals m0 = 1 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h1
      split_ifs at h1 <;> simp at h1
    have hs2 : p2 / sidePortals m0 = 3 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h2
      split_ifs at h2 <;> simp at h2
    simp only [hs1, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at h1
    simp only [hs2, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at h2
    simp [portalPt, DBox.child1, DBox.child2, hvf, hs1, hs2, h1, h2]
  | false =>
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hs1 : p1 / sidePortals m0 = 2 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h1
      split_ifs at h1 <;> simp at h1
    have hs2 : p2 / sidePortals m0 = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h2
      split_ifs at h2 <;> simp at h2
    simp only [hs1, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at h1
    simp only [hs2, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at h2
    simp [portalPt, DBox.child1, DBox.child2, hvf, hs1, hs2, h1, h2]

/-! ### Wall-Endpoint Contraction Gluing and Walk-Cost Soundness -/

/-- Endpoint in a gluing graph: `(0, k)` is shared-wall vertex `k`, while `(1 + slot, parentP)` is
a unique occurrence of outer boundary portal `parentP`. -/
abbrev GlueEnd := ℕ × ℕ

/-- A walk segment `((u, v), walk)` in a gluing graph where `walk : List (Option ℕ)` records
terminal indices (`some i`) and optional depot visits (`none`). -/
abbrev GlueSeg := (GlueEnd × GlueEnd) × List (Option ℕ)

/-- Result of contracting internal shared-wall vertices: either open segments (`Sum.inl`) or a
single closed cycle visiting the depot (`Sum.inr`). -/
abbrev ContractState := Sum (List GlueSeg) (List (Option ℕ))

/-- Contracts internal shared-wall vertex `(0, k)` in a gluing graph. Fails (`none`) if `(0, k)`
does not have degree 2 or closes a disconnected cycle. -/
@[expose] def contractOne (k : ℕ) : ContractState → Option ContractState
  | Sum.inr _ => none
  | Sum.inl edges =>
    let touch : GlueSeg → Bool := fun e => decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k))
    let inc := edges.filter touch
    let rest := edges.filter fun e => !touch e
    match inc with
    | [((u, v), w)] =>
      if u = (0, k) ∧ v = (0, k) ∧ rest.isEmpty then
        some (Sum.inr w)
      else none
    | [((u1, v1), w1), ((u2, v2), w2)] =>
      if (u1 = (0, k) ∧ v1 = (0, k)) ∨ (u2 = (0, k) ∧ v2 = (0, k)) then none
      else
        let (a, wa) := if v1 = (0, k) then (u1, w1) else (v1, w1.reverse)
        let (b, wb) := if u2 = (0, k) then (v2, w2) else (u2, w2.reverse)
        some (Sum.inl (((a, b), wa ++ wb) :: rest))
    | _ => none

@[simp] theorem contractOne_inr (k : ℕ) (w : List (Option ℕ)) :
    contractOne k (Sum.inr w) = none := rfl

theorem contractOne_inl (k : ℕ) (edges : List GlueSeg) :
    contractOne k (Sum.inl edges) =
      let touch : GlueSeg → Bool := fun e => decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k))
      let inc := edges.filter touch; let rest := edges.filter fun e => !touch e
      match inc with
      | [((u, v), w)] =>
        if u = (0, k) ∧ v = (0, k) ∧ rest.isEmpty then some (Sum.inr w) else none
      | [((u1, v1), w1), ((u2, v2), w2)] =>
        if (u1 = (0, k) ∧ v1 = (0, k)) ∨ (u2 = (0, k) ∧ v2 = (0, k)) then none
        else
          let (a, wa) := if v1 = (0, k) then (u1, w1) else (v1, w1.reverse)
          let (b, wb) := if u2 = (0, k) then (v2, w2) else (u2, w2.reverse)
          some (Sum.inl (((a, b), wa ++ wb) :: rest))
      | _ => none := rfl

/-- Contracts shared-wall vertices `0, 1, ..., a - 1` sequentially. -/
@[expose] def contractAll (a : ℕ) (edges : List GlueSeg) : Option ContractState :=
  (List.range a).foldl (fun st k => st.bind (contractOne k)) (some (Sum.inl edges))

theorem contractAll_eq (a : ℕ) (edges : List GlueSeg) :
    contractAll a edges =
      (List.range a).foldl (fun st k => st.bind (contractOne k)) (some (Sum.inl edges)) := rfl

/-- Rotates a closed walk `w` containing `none` (the depot) so that `none` sits at the start,
returning all terminal indices in cyclic visit order. -/
@[expose] def rotateClosedToTour (w : List (Option ℕ)) : List ℕ :=
  let idx := w.findIdx Option.isNone
  ((w.drop (idx + 1)) ++ (w.take idx)).filterMap id

theorem rotateClosedToTour_perm (w : List (Option ℕ)) :
    (rotateClosedToTour w).Perm (w.filterMap id) := by
  unfold rotateClosedToTour
  set idx := w.findIdx Option.isNone
  by_cases hlt : idx < w.length
  · have hnone : (w[idx]'hlt).isNone = true := List.findIdx_getElem (w := hlt)
    have hw_eq : w = w.take idx ++ w[idx]'hlt :: w.drop (idx + 1) := by
      rw [List.cons_getElem_drop_succ (h := hlt), List.take_append_drop]
    have hnone_eq : w[idx]'hlt = none := Option.isNone_iff_eq_none.mp hnone
    have hperm : (w.drop (idx + 1) ++ w.take idx).Perm (w.take idx ++ w.drop (idx + 1)) :=
      List.perm_append_comm
    have hfm : w.filterMap id = (w.take idx ++ w.drop (idx + 1)).filterMap id := by
      conv_lhs => rw [hw_eq]
      simp [List.filterMap_append, hnone_eq]
    rw [hfm]
    exact hperm.filterMap id
  · have hge : w.length ≤ idx := not_lt.mp hlt
    dsimp only
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le hge]

/-- Real Euclidean walk length of a `GlueSeg` given vertex coordinates `endPos` and `nodePos`. -/
@[expose] noncomputable def segWalkCost (endPos : GlueEnd → Plane) (nodePos : Option ℕ → Plane)
    (e : GlueSeg) : ℝ :=
  walkCostPoints (endPos e.1.1) (e.2.map nodePos) (endPos e.1.2)

theorem segWalkCost_eq (endPos : GlueEnd → Plane) (nodePos : Option ℕ → Plane) (e : GlueSeg) :
    segWalkCost endPos nodePos e =
      walkCostPoints (endPos e.1.1) (e.2.map nodePos) (endPos e.1.2) := rfl

private theorem walkCostPoints_concat_le (a p b : Plane) (l₁ l₂ : List Plane) :
    walkCostPoints a (l₁ ++ l₂) b ≤ walkCostPoints a l₁ p + walkCostPoints p l₂ b := by
  have h1 : walkCostPoints a (l₁ ++ p :: l₂) b =
      walkCostPoints a l₁ p + walkCostPoints p l₂ b := walkCostPoints_append a l₁ p l₂ b
  have hsub : (l₁ ++ l₂).Sublist (l₁ ++ p :: l₂) :=
    (List.Sublist.refl l₁).append (List.Sublist.cons p (List.Sublist.refl l₂))
  exact (walkCostPoints_sublist_le hsub a b).trans_eq h1

private theorem perm_flatMap_right {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (f : α → List β) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sum_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.map_cons, List.sum_cons] <;> linarith

private theorem perm_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter fun x => !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
    · exact List.perm_middle.trans (ih.cons a)
    · exact ih.cons a

theorem contractOne_sound (endPos : GlueEnd → Plane) (nodePos : Option ℕ → Plane)
    {k : ℕ} {edges : List GlueSeg} {res : ContractState}
    (hres : contractOne k (Sum.inl edges) = some res) :
    match res with
    | Sum.inl edges' =>
      (edges'.map (segWalkCost endPos nodePos)).sum ≤
        (edges.map (segWalkCost endPos nodePos)).sum ∧
      (edges'.flatMap Prod.snd).Perm (edges.flatMap Prod.snd)
    | Sum.inr w =>
      (w.any Option.isNone = true →
        tourCostPoints (nodePos none) ((rotateClosedToTour w).map (nodePos ∘ some)) ≤
          (edges.map (segWalkCost endPos nodePos)).sum) ∧
      w.Perm (edges.flatMap Prod.snd) := by
  unfold contractOne at hres
  dsimp only at hres
  set touch : GlueSeg → Bool := fun e => decide (e.1.1 = (0, k) ∨ e.1.2 = (0, k))
  set inc := edges.filter touch
  set rest := edges.filter fun e => !touch e
  have hsum_split : (inc.map (segWalkCost endPos nodePos)).sum +
      (rest.map (segWalkCost endPos nodePos)).sum =
      (edges.map (segWalkCost endPos nodePos)).sum :=
    sum_filter_add_filter_not edges touch (segWalkCost endPos nodePos)
  have hperm_split : (inc ++ rest).Perm edges := perm_filter_add_filter_not edges touch
  have hflat_split : (inc.flatMap Prod.snd ++ rest.flatMap Prod.snd).Perm
      (edges.flatMap Prod.snd) := by
    rw [← List.flatMap_append]
    exact perm_flatMap_right hperm_split Prod.snd
  cases hinc : inc with
  | nil => rw [hinc] at hres; simp at hres
  | cons e1 tail1 =>
    rcases e1 with ⟨⟨u1, v1⟩, w1⟩
    cases tail1 with
    | nil =>
      rw [hinc] at hres
      dsimp only at hres
      by_cases hcond : u1 = (0, k) ∧ v1 = (0, k) ∧ rest.isEmpty = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hres
        cases hres
        obtain ⟨hu1, hv1, hrest_nil⟩ := hcond
        have hrest_eq : rest = [] := List.isEmpty_iff.mp hrest_nil
        refine ⟨?_, ?_⟩
        · intro hany
          have he_sum : (edges.map (segWalkCost endPos nodePos)).sum =
              walkCostPoints (endPos (0, k)) (w1.map nodePos) (endPos (0, k)) := by
            rw [← hsum_split, hinc, hrest_eq, hu1, hv1]
            simp [segWalkCost]
          rw [he_sum]
          set idx := w1.findIdx Option.isNone
          obtain ⟨o, ho_mem, ho_none⟩ := List.any_eq_true.mp hany
          have hlt : idx < w1.length := List.findIdx_lt_length.mpr ⟨o, ho_mem, ho_none⟩
          have hget_none : w1[idx]'hlt = none :=
            Option.isNone_iff_eq_none.mp (List.findIdx_getElem (w := hlt))
          have hw_eq : w1 = w1.take idx ++ none :: w1.drop (idx + 1) := by
            rw [← hget_none, List.cons_getElem_drop_succ (h := hlt), List.take_append_drop]
          have hcost_split :
              walkCostPoints (endPos (0, k)) (w1.map nodePos) (endPos (0, k)) =
                walkCostPoints (endPos (0, k)) ((w1.take idx).map nodePos) (nodePos none) +
                walkCostPoints (nodePos none)
                  ((w1.drop (idx + 1)).map nodePos) (endPos (0, k)) := by
            conv_lhs => rw [hw_eq]
            simp only [List.map_append, List.map_cons]
            exact walkCostPoints_append _ _ _ _ _
          have hcat : walkCostPoints (nodePos none)
                ((w1.drop (idx + 1) ++ w1.take idx).map nodePos) (nodePos none) ≤
              walkCostPoints (nodePos none) ((w1.drop (idx + 1)).map nodePos) (endPos (0, k)) +
              walkCostPoints (endPos (0, k)) ((w1.take idx).map nodePos) (nodePos none) := by
            rw [List.map_append]
            exact walkCostPoints_concat_le _ _ _ _ _
          have hsub : ((rotateClosedToTour w1).map (nodePos ∘ some)).Sublist
              ((w1.drop (idx + 1) ++ w1.take idx).map nodePos) := by
            unfold rotateClosedToTour
            have hgen : ∀ l : List (Option ℕ),
                ((l.filterMap id).map (nodePos ∘ some)).Sublist (l.map nodePos) := by
              intro l; induction l with
              | nil => simp
              | cons a as ih =>
                cases a with
                | none =>
                  simp only [List.filterMap_cons, id_eq, List.map_cons]
                  exact List.Sublist.cons _ ih
                | some j =>
                  simp only [List.filterMap_cons, id_eq, List.map_cons, Function.comp_apply]
                  exact List.Sublist.cons_cons _ ih
            exact hgen _
          have htc_le : tourCostPoints (nodePos none)
                ((rotateClosedToTour w1).map (nodePos ∘ some)) ≤
              walkCostPoints (nodePos none)
                ((rotateClosedToTour w1).map (nodePos ∘ some)) (nodePos none) := by
            cases hrt : (rotateClosedToTour w1).map (nodePos ∘ some) with
            | nil => simp [walkCostPoints_nil]
            | cons p ps => rw [tourCostPoints_cons]
          have hsub_le := walkCostPoints_sublist_le hsub (nodePos none) (nodePos none)
          linarith
        · rw [hinc, hrest_eq] at hflat_split
          simpa using hflat_split
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hres
        cases hres
    | cons e2 tail2 =>
      rcases e2 with ⟨⟨u2, v2⟩, w2⟩
      cases tail2 with
      | nil =>
        rw [hinc] at hres
        dsimp only at hres
        by_cases hbad : (u1 = (0, k) ∧ v1 = (0, k)) ∨ (u2 = (0, k) ∧ v2 = (0, k))
        · simp [hbad] at hres
        · simp only [hbad, ↓reduceIte, Option.some.injEq] at hres
          subst hres
          have h1_mem : ((u1, v1), w1) ∈ edges.filter touch := by change _ ∈ inc; rw [hinc]; simp
          have h2_mem : ((u2, v2), w2) ∈ edges.filter touch := by change _ ∈ inc; rw [hinc]; simp
          have ht1 : u1 = (0, k) ∨ v1 = (0, k) := of_decide_eq_true (List.mem_filter.mp h1_mem).2
          have ht2 : u2 = (0, k) ∨ v2 = (0, k) := of_decide_eq_true (List.mem_filter.mp h2_mem).2
          set aw := if v1 = (0, k) then (u1, w1) else (v1, w1.reverse)
          set bw := if u2 = (0, k) then (v2, w2) else (u2, w2.reverse)
          have hcost1 : walkCostPoints (endPos aw.1) (aw.2.map nodePos) (endPos (0, k)) =
              segWalkCost endPos nodePos ((u1, v1), w1) := by
            dsimp only [aw, segWalkCost]
            split_ifs with hv1
            · rw [hv1]
            · have hu1 : u1 = (0, k) := ht1.resolve_right hv1
              rw [hu1, List.map_reverse, walkCostPoints_reverse]
          have hcost2 : walkCostPoints (endPos (0, k)) (bw.2.map nodePos) (endPos bw.1) =
              segWalkCost endPos nodePos ((u2, v2), w2) := by
            dsimp only [bw, segWalkCost]
            split_ifs with hu2
            · rw [hu2]
            · have hv2 : v2 = (0, k) := ht2.resolve_left hu2
              rw [hv2, List.map_reverse, walkCostPoints_reverse]
          have hmerge_cost : segWalkCost endPos nodePos ((aw.1, bw.1), aw.2 ++ bw.2) ≤
              segWalkCost endPos nodePos ((u1, v1), w1) +
                segWalkCost endPos nodePos ((u2, v2), w2) := by
            rw [← hcost1, ← hcost2]
            change walkCostPoints (endPos aw.1) ((aw.2 ++ bw.2).map nodePos) (endPos bw.1) ≤ _
            rw [List.map_append]
            exact walkCostPoints_concat_le _ _ _ _ _
          have hinc_sum : (inc.map (segWalkCost endPos nodePos)).sum =
              segWalkCost endPos nodePos ((u1, v1), w1) +
                segWalkCost endPos nodePos ((u2, v2), w2) := by
            rw [hinc]; simp
          constructor
          · simp only [List.map_cons, List.sum_cons]
            linarith
          · have hp1 : aw.2.Perm w1 := by
              dsimp only [aw]; split_ifs
              · exact List.Perm.refl _
              · exact List.reverse_perm _
            have hp2 : bw.2.Perm w2 := by
              dsimp only [bw]; split_ifs
              · exact List.Perm.refl _
              · exact List.reverse_perm _
            have hfl1 : ((((aw.1, bw.1), aw.2 ++ bw.2) :: rest).flatMap Prod.snd).Perm
                ((w1 ++ w2) ++ rest.flatMap Prod.snd) := by
              simp only [List.flatMap_cons]
              exact (hp1.append hp2).append_right _
            have hfl2 : inc.flatMap Prod.snd = w1 ++ w2 := by rw [hinc]; simp
            rw [hfl2] at hflat_split
            exact hfl1.trans hflat_split
      | cons _ _ => rw [hinc] at hres; simp at hres

theorem contractAll_sound (endPos : GlueEnd → Plane) (nodePos : Option ℕ → Plane)
    {a : ℕ} {edges : List GlueSeg} {res : ContractState}
    (hres : contractAll a edges = some res) :
    match res with
    | Sum.inl edges' =>
      (edges'.map (segWalkCost endPos nodePos)).sum ≤
        (edges.map (segWalkCost endPos nodePos)).sum ∧
      (edges'.flatMap Prod.snd).Perm (edges.flatMap Prod.snd)
    | Sum.inr w =>
      (w.any Option.isNone = true →
        tourCostPoints (nodePos none) ((rotateClosedToTour w).map (nodePos ∘ some)) ≤
          (edges.map (segWalkCost endPos nodePos)).sum) ∧
      w.Perm (edges.flatMap Prod.snd) := by
  unfold contractAll at hres
  induction a generalizing res with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at hres
    subst hres
    exact ⟨le_rfl, List.Perm.refl _⟩
  | succ a ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hres
    cases hprev :
        (List.range a).foldl (fun st k => st.bind (contractOne k)) (some (Sum.inl edges)) with
    | none => simp [hprev] at hres
    | some mid =>
      rw [hprev] at hres
      have hmid := ih hprev
      cases mid with
      | inr w => simp [Option.bind, contractOne] at hres
      | inl edges_m =>
        simp only [Option.bind] at hres
        have hstep := contractOne_sound endPos nodePos hres
        cases res with
        | inl edges' =>
          exact ⟨hstep.1.trans hmid.1, hstep.2.trans hmid.2⟩
        | inr w =>
          exact ⟨fun hany => (hstep.1 hany).trans hmid.1, hstep.2.trans hmid.2⟩

/-! ### Canonical Single-Color State and Crossing-Count Bounds -/

/-- Canonicalize a segment pair `(p1, p2)` with walk `w` so that `p1 ≤ p2` (reversing `w` if
`p2 < p1`). -/
@[expose] def canonPairSeg (e : (ℕ × ℕ) × List (Option ℕ)) : (ℕ × ℕ) × List (Option ℕ) :=
  if e.1.1 ≤ e.1.2 then e else ((e.1.2, e.1.1), e.2.reverse)

theorem canonPairSeg_eq (e : (ℕ × ℕ) × List (Option ℕ)) :
    canonPairSeg e = if e.1.1 ≤ e.1.2 then e else ((e.1.2, e.1.1), e.2.reverse) := rfl

/-- Insert a canonical pair-segment sorted lexicographically by `(p1, p2)`. -/
@[expose] def insertPairSeg (l : List ((ℕ × ℕ) × List (Option ℕ)))
    (a : (ℕ × ℕ) × List (Option ℕ)) : List ((ℕ × ℕ) × List (Option ℕ)) :=
  let lt : ((ℕ × ℕ) × List (Option ℕ)) → ((ℕ × ℕ) × List (Option ℕ)) → Bool :=
    fun x y => decide (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2 < y.1.2))
  (l.filter fun x => !lt a x) ++ a :: (l.filter fun x => lt a x)

theorem insertPairSeg_eq (l : List ((ℕ × ℕ) × List (Option ℕ)))
    (a : (ℕ × ℕ) × List (Option ℕ)) :
    insertPairSeg l a =
      let lt : ((ℕ × ℕ) × List (Option ℕ)) → ((ℕ × ℕ) × List (Option ℕ)) → Bool :=
        fun x y => decide (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2 < y.1.2))
      (l.filter fun x => !lt a x) ++ a :: (l.filter fun x => lt a x) := rfl

/-- Canonical lexicographic sort of pair-segments. -/
@[expose] def sortPairSegs (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    List ((ℕ × ℕ) × List (Option ℕ)) :=
  (l.map canonPairSeg).foldl insertPairSeg []

theorem sortPairSegs_eq (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    sortPairSegs l = (l.map canonPairSeg).foldl insertPairSeg [] := rfl

theorem sortPairSegs_perm (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    (sortPairSegs l).Perm (l.map canonPairSeg) := by
  unfold sortPairSegs
  suffices h : ∀ (t acc : List ((ℕ × ℕ) × List (Option ℕ))),
      (t.foldl insertPairSeg acc).Perm (t ++ acc) by
    simpa using h (l.map canonPairSeg) []
  intro t
  induction t with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, List.cons_append]
    have h1 : (insertPairSeg acc a).Perm (a :: acc) := by
      unfold insertPairSeg
      exact List.perm_middle.trans
        ((perm_filter_add_filter_not acc _).symm.trans
          (List.perm_append_comm) |>.symm |>.cons a)
    exact (ih _).trans ((h1.append_left as).trans List.perm_middle)

theorem sortPairSegs_walkCost_eq (ptOf : ℕ → Plane) (nodePos : Option ℕ → Plane)
    (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    ((sortPairSegs l).map fun e =>
      walkCostPoints (ptOf e.1.1) (e.2.map nodePos) (ptOf e.1.2)).sum =
      (l.map fun e => walkCostPoints (ptOf e.1.1) (e.2.map nodePos) (ptOf e.1.2)).sum := by
  rw [((sortPairSegs_perm l).map _).sum_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, canonPairSeg]
  split_ifs
  · rfl
  · rw [List.map_reverse, walkCostPoints_reverse]

theorem sortPairSegs_flatten_perm (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    ((sortPairSegs l).flatMap Prod.snd).Perm (l.flatMap Prod.snd) := by
  have hp1 : ((sortPairSegs l).flatMap Prod.snd).Perm ((l.map canonPairSeg).flatMap Prod.snd) :=
    perm_flatMap_right (sortPairSegs_perm l) Prod.snd
  refine hp1.trans ?_
  clear hp1
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.flatMap_cons]
    have hrev : (canonPairSeg e).2.Perm e.2 := by
      unfold canonPairSeg; split_ifs
      · exact List.Perm.refl _
      · exact List.reverse_perm _
    exact hrev.append ih

/-- Number of endpoint occurrences of `pairs` lying on side `s ∈ {0, 1, 2, 3}`. -/
@[expose] def sideCrossCount (m0 : ℕ) (pairs : List (ℕ × ℕ)) (s : ℕ) : ℕ :=
  ((pairs.flatMap fun p => [p.1, p.2]).filter fun q => decide (q / sidePortals m0 = s)).length

theorem sideCrossCount_eq (m0 : ℕ) (pairs : List (ℕ × ℕ)) (s : ℕ) :
    sideCrossCount m0 pairs s =
      ((pairs.flatMap fun p => [p.1, p.2]).filter
        fun q => decide (q / sidePortals m0 = s)).length := rfl

/-- Checks that every side `0..3` has at most `rSide` crossings and all portals are in range. -/
@[expose] def validPairs (m0 rSide : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ pairs.length ∧ pairs.length ≤ 2 * rSide) &&
    (pairs.all fun p => decide (p.1 < totalPortals m0 ∧ p.2 < totalPortals m0)) &&
    ([0, 1, 2, 3].all fun s => decide (sideCrossCount m0 pairs s ≤ rSide))

theorem validPairs_eq (m0 rSide : ℕ) (pairs : List (ℕ × ℕ)) :
    validPairs m0 rSide pairs =
      (decide (1 ≤ pairs.length ∧ pairs.length ≤ 2 * rSide) &&
        (pairs.all fun p => decide (p.1 < totalPortals m0 ∧ p.2 < totalPortals m0)) &&
        ([0, 1, 2, 3].all fun s => decide (sideCrossCount m0 pairs s ≤ rSide))) := rfl

/-- Single-color DP state: `(((mode, hasDepot), pairs), dem)` where `mode = 0` is empty,
`mode = 1` is closed inside the cell (visiting the depot), `mode = 2` is a canonical list of open
portal pairs, and `hasDepot` tracks whether the color's partial walks inside the cell visit the
depot `O` (guaranteeing exact Markovian principle of optimality under state deduplication). -/
abbrev ColorState := ((ℕ × Bool) × List (ℕ × ℕ)) × ℕ

/-- Constant list of all permutations of `List.range a`, used to match `≤ rSide` wall portals. -/
@[expose] def allPermsList : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs =>
    (allPermsList xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

theorem mem_allPermsList_iff : ∀ (l p : List ℕ), p ∈ allPermsList l ↔ p.Perm l
  | [], p => by
    simp only [allPermsList, List.mem_singleton]
    exact ⟨fun h => h ▸ List.Perm.refl _, fun h => List.Perm.eq_nil h⟩
  | x :: xs, p => by
    simp only [allPermsList, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨q, hq, i, _, rfl⟩
      have hqp : q.Perm xs := (mem_allPermsList_iff xs q).mp hq
      have hmid : (q.take i ++ x :: q.drop i).Perm (x :: (q.take i ++ q.drop i)) :=
        List.perm_middle
      rw [List.take_append_drop] at hmid
      exact hmid.trans (hqp.cons x)
    · intro hp
      have hx : x ∈ p := hp.mem_iff.mpr List.mem_cons_self
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      have hq : (l₁ ++ l₂).Perm xs := by
        have h1 : (x :: (l₁ ++ l₂)).Perm (x :: xs) := List.perm_middle.symm.trans hp
        exact (List.perm_cons x).mp h1
      refine ⟨l₁ ++ l₂, (mem_allPermsList_iff xs _).mpr hq, l₁.length,
        by simp [List.length_append], ?_⟩
      rw [List.take_left, List.drop_left]

/-- All permutations of `List.range a` for a given `a : ℕ`. -/
@[expose] def permsOfLen (a : ℕ) : List (List ℕ) :=
  allPermsList (List.range a)

theorem permsOfLen_eq (a : ℕ) : permsOfLen a = allPermsList (List.range a) := rfl

/-- Precomputed constant table `[permsOfLen 0, permsOfLen 1, ..., permsOfLen rSide]`. -/
@[expose] def permsTable (rSide : ℕ) : List (List (List ℕ)) :=
  (List.range (rSide + 1)).map permsOfLen

theorem permsTable_eq (rSide : ℕ) :
    permsTable rSide = (List.range (rSide + 1)).map permsOfLen := rfl

/-- Single-color gluing given a child-1 `(state1, segs1)` and child-2 `(state2, segs2)` across
a split of direction `isVert`, enumerating all valid parent `(stateP, segsP)` pairs. -/
@[expose] def glueColorStep (m0 rSide maxDem : ℕ) (isVert : Bool)
    (c1 : ColorState × List (List (Option ℕ)))
    (c2 : ColorState × List (List (Option ℕ))) :
    List (ColorState × List (List (Option ℕ))) :=
  let m1 := c1.1.1.1.1
  let hd1 := c1.1.1.1.2
  let m2 := c2.1.1.1.1
  let hd2 := c2.1.1.1.2
  let d1 := c1.1.2
  let d2 := c2.1.2
  let dP := d1 + d2
  let hdP := hd1 || hd2
  if maxDem < dP then []
  else if m1 = 0 ∧ m2 = 0 then
    [((((0, false), []), 0), [])]
  else if m1 = 1 ∧ m2 = 0 then
    if hd1 then [((((1, true), []), d1), c1.2)] else []
  else if m1 = 0 ∧ m2 = 1 then
    if hd2 then [((((1, true), []), d2), c2.2)] else []
  else if m1 = 1 ∨ m2 = 1 then
    []
  else
    -- Both `m1, m2 ∈ {0, 2}` and at least one is `2`.
    let raw1 := (c1.1.1.2.zip c1.2).map fun e =>
      ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
    let raw2 := (c2.1.1.2.zip c2.2).map fun e =>
      ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
    if !(raw1.all fun e => e.1.1.isSome && e.1.2.isSome) ||
       !(raw2.all fun e => e.1.1.isSome && e.1.2.isSome) then []
    else
      -- Extract wall indices from `raw1` and `raw2` in deterministic order (endpoint 1 then 2).
      let walls1 : List ℕ := raw1.flatMap fun e =>
        (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
        (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
      let walls2 : List ℕ := raw2.flatMap fun e =>
        (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
        (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
      let a := walls1.length
      if walls2.length ≠ a ∨ rSide < a then []
      else
        -- Tag each endpoint of `raw1` with its wall rank `0..a-1` or outer slot `1 + idx`.
        let tagSide1 : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ)) →
            ℕ → ℕ → List GlueSeg := fun L wOff oOff =>
          (L.zipIdx).map fun pe =>
            let i := pe.2
            let e := pe.1
            let wPrev := ((L.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
            let e1 : GlueEnd := match e.1.1 with
              | some (Sum.inl _) => (0, wOff + wPrev)
              | some (Sum.inr pP) => (1 + oOff + 2 * i, pP)
              | none => (0, 0)
            let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
            let e2 : GlueEnd := match e.1.2 with
              | some (Sum.inl _) => (0, wOff + wPrev + wInc)
              | some (Sum.inr pP) => (1 + oOff + 2 * i + 1, pP)
              | none => (0, 0)
            ((e1, e2), e.2)
        let segs1 := tagSide1 raw1 0 0
        let oOff2 := 2 * raw1.length
        let perms := (permsTable rSide).getD a []
        perms.filterMap fun π =>
          -- Verify `π` matches identical wall portals: `walls1[k] = walls2[π[k]]`
          let okWall := (List.range a).all fun k =>
            decide (walls1.getD k 0 = walls2.getD (π.getD k 0) 0)
          if !okWall then none
          else
            -- Build `segs2` mapping the `j`-th wall endpoint of `raw2` to `k` where `π[k] = j`.
            let invPerm (j : ℕ) : ℕ := π.idxOf j
            let segs2 : List GlueSeg := (raw2.zipIdx).map fun pe =>
              let i := pe.2
              let e := pe.1
              let wPrev := ((raw2.take i).flatMap fun x =>
                (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
                (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
              let e1 : GlueEnd := match e.1.1 with
                | some (Sum.inl _) => (0, invPerm wPrev)
                | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
                | none => (0, 0)
              let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
              let e2 : GlueEnd := match e.1.2 with
                | some (Sum.inl _) => (0, invPerm (wPrev + wInc))
                | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
                | none => (0, 0)
              ((e1, e2), e.2)
            match contractAll a (segs1 ++ segs2) with
            | none => none
            | some (Sum.inr w) =>
              if hdP then some ((((1, true), []), dP), [w]) else none
            | some (Sum.inl finalSegs) =>
              if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then none
              else
                let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
                let pairsP := sorted.map Prod.fst
                let walksP := sorted.map Prod.snd
                if validPairs m0 rSide pairsP then
                  some ((((2, hdP), pairsP), dP), walksP)
                else none

theorem glueColorStep_eq (m0 rSide maxDem : ℕ) (isVert : Bool)
    (c1 c2 : ColorState × List (List (Option ℕ))) :
    glueColorStep m0 rSide maxDem isVert c1 c2 =
      let m1 := c1.1.1.1.1; let hd1 := c1.1.1.1.2
      let m2 := c2.1.1.1.1; let hd2 := c2.1.1.1.2
      let d1 := c1.1.2; let d2 := c2.1.2; let dP := d1 + d2; let hdP := hd1 || hd2
      if maxDem < dP then []
      else if m1 = 0 ∧ m2 = 0 then [((((0, false), []), 0), [])]
      else if m1 = 1 ∧ m2 = 0 then if hd1 then [((((1, true), []), d1), c1.2)] else []
      else if m1 = 0 ∧ m2 = 1 then if hd2 then [((((1, true), []), d2), c2.2)] else []
      else if m1 = 1 ∨ m2 = 1 then []
      else
        let raw1 := (c1.1.1.2.zip c1.2).map fun e =>
          ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
        let raw2 := (c2.1.1.2.zip c2.2).map fun e =>
          ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
        if !(raw1.all fun e => e.1.1.isSome && e.1.2.isSome) ||
           !(raw2.all fun e => e.1.1.isSome && e.1.2.isSome) then []
        else
          let walls1 : List ℕ := raw1.flatMap fun e =>
            (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
            (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
          let walls2 : List ℕ := raw2.flatMap fun e =>
            (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
            (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])
          let a := walls1.length
          if walls2.length ≠ a ∨ rSide < a then []
          else
            let tagSide1 : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ)) →
                ℕ → ℕ → List GlueSeg := fun L wOff oOff =>
              (L.zipIdx).map fun pe =>
                let i := pe.2; let e := pe.1
                let wPrev := ((L.take i).flatMap fun x =>
                  (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
                  (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
                let e1 : GlueEnd := match e.1.1 with
                  | some (Sum.inl _) => (0, wOff + wPrev)
                  | some (Sum.inr pP) => (1 + oOff + 2 * i, pP) | none => (0, 0)
                let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
                let e2 : GlueEnd := match e.1.2 with
                  | some (Sum.inl _) => (0, wOff + wPrev + wInc)
                  | some (Sum.inr pP) => (1 + oOff + 2 * i + 1, pP) | none => (0, 0)
                ((e1, e2), e.2)
            let segs1 := tagSide1 raw1 0 0; let oOff2 := 2 * raw1.length
            let perms := (permsTable rSide).getD a []
            perms.filterMap fun π =>
              let okWall := (List.range a).all fun k =>
                decide (walls1.getD k 0 = walls2.getD (π.getD k 0) 0)
              if !okWall then none
              else
                let invPerm (j : ℕ) : ℕ := π.idxOf j
                let segs2 : List GlueSeg := (raw2.zipIdx).map fun pe =>
                  let i := pe.2; let e := pe.1
                  let wPrev := ((raw2.take i).flatMap fun x =>
                    (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
                    (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
                  let e1 : GlueEnd := match e.1.1 with
                    | some (Sum.inl _) => (0, invPerm wPrev)
                    | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP) | none => (0, 0)
                  let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
                  let e2 : GlueEnd := match e.1.2 with
                    | some (Sum.inl _) => (0, invPerm (wPrev + wInc))
                    | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP) | none => (0, 0)
                  ((e1, e2), e.2)
                match contractAll a (segs1 ++ segs2) with
                | none => none
                | some (Sum.inr w) =>
                  if hdP then some ((((1, true), []), dP), [w]) else none
                | some (Sum.inl finalSegs) =>
                  if !(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) then none
                  else
                    let sorted := sortPairSegs
                      (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
                    let pairsP := sorted.map Prod.fst; let walksP := sorted.map Prod.snd
                    if validPairs m0 rSide pairsP then
                      some ((((2, hdP), pairsP), dP), walksP)
                    else none := rfl

end Papers.arxiv_2209_05520
