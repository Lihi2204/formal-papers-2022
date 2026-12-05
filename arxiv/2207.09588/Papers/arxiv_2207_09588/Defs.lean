module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Network.MinCostFlow

/-!
# Auction Path Construction (APC/AWPC): Core Definitions and Step Relations

Core structures, arc classifications, walk properties, and step relations for the Auction Path
Construction (APC), Auction/Weighted Path Construction (AWPC), and epsilon-CS modified AWPC
algorithms on loopless directed graphs (`Digraph V`) using `TauCeti.ArrowWalk D.AdjHom`.

## Main declarations
- `Papers.arxiv_2207_09588.IsDownhill`, `Papers.arxiv_2207_09588.IsLevel`,
  `Papers.arxiv_2207_09588.IsUphill`, `Papers.arxiv_2207_09588.IsLevelOrDownhill`
- `Papers.arxiv_2207_09588.arcDiscrepancy`, `Papers.arxiv_2207_09588.walkWeight`
- `Papers.arxiv_2207_09588.DownhillPathProperty`,
  `Papers.arxiv_2207_09588.ModDownhillPathProperty`,
  `Papers.arxiv_2207_09588.EpsCS`
- `Papers.arxiv_2207_09588.NonnegCycleWeights`, `Papers.arxiv_2207_09588.IsMinSucc`
- `Papers.arxiv_2207_09588.AuctionIterate`, `Papers.arxiv_2207_09588.AWPCStep`,
  `Papers.arxiv_2207_09588.APCStep`, `Papers.arxiv_2207_09588.ModAWPCStep`
- `Papers.arxiv_2207_09588.IsAWPCRun`, `Papers.arxiv_2207_09588.IsAPCRun`,
  `Papers.arxiv_2207_09588.IsModAWPCRun`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 2.1 (L129-196): digraph model, downhill/level/uphill arcs, Downhill Path Property,
    and APC iteration rules (a)-(c2).
  - Section 3 (L225-278, Eq. 3.1 `\nonnegcycles`): nonnegative cycle lengths, weighted
    downhill/level/uphill arcs, AWPC iteration rules (a)-(c2), and non-cycling invariant.
  - Section 3.2 (L426-428, Eq. 3.4 `\discrepancy`): arc discrepancy `r_{ij}`.
  - Section 3.3 (L448-459, footnote): epsilon-complementary slackness (`EpsCS`) and modified
    AWPC extension rule (`ModAWPCStep`).

## Formalization Notes
None in the definitions of this module; see `README.md#formalization-notes` for figure/remark notes
in Sections 3.1-3.2.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section ArcClassification
variable {V : Type*}

/-- Under arc lengths `a` and node prices `p` in `WithTop ℝ`, arc `(i, j)` is *downhill* if
`a i j + p j < p i`. -/
def IsDownhill (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) : Prop :=
  (a i j : WithTop ℝ) + p j < p i

/-- Definitional equality for `IsDownhill`. -/
lemma isDownhill_def (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsDownhill a p i j = ((a i j : WithTop ℝ) + p j < p i) := by
  unfold IsDownhill; rfl

/-- Characterization of `IsDownhill`. -/
@[simp, grind =] lemma isDownhill_iff (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsDownhill a p i j ↔ (a i j : WithTop ℝ) + p j < p i := Iff.rfl

/-- Under arc lengths `a` and node prices `p` in `WithTop ℝ`, arc `(i, j)` is *level* if
`p i = a i j + p j`. -/
def IsLevel (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) : Prop :=
  p i = (a i j : WithTop ℝ) + p j

/-- Definitional equality for `IsLevel`. -/
lemma isLevel_def (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsLevel a p i j = (p i = (a i j : WithTop ℝ) + p j) := by
  unfold IsLevel; rfl

/-- Characterization of `IsLevel`. -/
@[simp, grind =] lemma isLevel_iff (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsLevel a p i j ↔ p i = (a i j : WithTop ℝ) + p j := Iff.rfl

/-- Under arc lengths `a` and node prices `p` in `WithTop ℝ`, arc `(i, j)` is *uphill* if
`p i < a i j + p j`. -/
def IsUphill (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) : Prop :=
  p i < (a i j : WithTop ℝ) + p j

/-- Definitional equality for `IsUphill`. -/
lemma isUphill_def (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsUphill a p i j = (p i < (a i j : WithTop ℝ) + p j) := by
  unfold IsUphill; rfl

/-- Characterization of `IsUphill`. -/
@[simp, grind =] lemma isUphill_iff (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsUphill a p i j ↔ p i < (a i j : WithTop ℝ) + p j := Iff.rfl

/-- Arc `(i, j)` is *level or downhill* if `a i j + p j ≤ p i`. -/
def IsLevelOrDownhill (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) : Prop :=
  (a i j : WithTop ℝ) + p j ≤ p i

/-- Definitional equality for `IsLevelOrDownhill`. -/
lemma isLevelOrDownhill_def (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsLevelOrDownhill a p i j = ((a i j : WithTop ℝ) + p j ≤ p i) := by
  unfold IsLevelOrDownhill; rfl

/-- Characterization of `IsLevelOrDownhill`. -/
@[simp, grind =] lemma isLevelOrDownhill_iff (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsLevelOrDownhill a p i j ↔ (a i j : WithTop ℝ) + p j ≤ p i := Iff.rfl

/-- `IsLevelOrDownhill` holds if and only if `(i, j)` is level or downhill. -/
theorem isLevelOrDownhill_iff_isLevel_or_isDownhill (a : V → V → ℝ) (p : V → WithTop ℝ)
    (i j : V) : IsLevelOrDownhill a p i j ↔ IsLevel a p i j ∨ IsDownhill a p i j := by
  simp only [isLevelOrDownhill_iff, isLevel_iff, isDownhill_iff, le_iff_eq_or_lt, eq_comm]

/-- Every arc is either uphill, level, or downhill. -/
theorem isUphill_or_isLevel_or_isDownhill (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsUphill a p i j ∨ IsLevel a p i j ∨ IsDownhill a p i j := by
  simpa only [isUphill_iff, isLevel_iff, isDownhill_iff] using
    lt_trichotomy (p i) ((a i j : _) + p j)

/-- The discrepancy `r_{ij} = max(0, p_i - a_{ij} - p_j)` of arc `(i, j)` for finite prices
`p : V → ℝ` (Eq. (3.4)). -/
def arcDiscrepancy (a : V → V → ℝ) (p : V → ℝ) (i j : V) : ℝ :=
  max 0 (p i - a i j - p j)

/-- Definitional equality for `arcDiscrepancy`. -/
lemma arcDiscrepancy_def (a : V → V → ℝ) (p : V → ℝ) (i j : V) :
    arcDiscrepancy a p i j = max 0 (p i - a i j - p j) := by
  unfold arcDiscrepancy; rfl

/-- Evaluation of `arcDiscrepancy`. -/
@[simp, grind =] lemma arcDiscrepancy_apply (a : V → V → ℝ) (p : V → ℝ) (i j : V) :
    arcDiscrepancy a p i j = max 0 (p i - a i j - p j) := by
  unfold arcDiscrepancy; rfl

/-- Every arc discrepancy is nonnegative. -/
theorem arcDiscrepancy_nonneg (a : V → V → ℝ) (p : V → ℝ) (i j : V) :
    0 ≤ arcDiscrepancy a p i j :=
  le_max_left 0 _

/-- Arc discrepancy upper-bounds `p i - a i j - p j`. -/
theorem sub_le_arcDiscrepancy (a : V → V → ℝ) (p : V → ℝ) (i j : V) :
    p i - a i j - p j ≤ arcDiscrepancy a p i j :=
  le_max_right _ _

end ArcClassification

section WalksAndPaths
variable {V : Type*}

/-- Quiver edge weight adapter on `D.AdjHom` assigning `a u v` to each arc `(u, v)`. -/
def arcWeight {V : Type*} {D : Digraph V} (a : V → V → ℝ) {u v : V} (_ : D.AdjHom u v) : ℝ :=
  a u v

@[simp] lemma arcWeight_apply {D : Digraph V} (a : V → V → ℝ) {u v : V} (e : D.AdjHom u v) :
    arcWeight a e = a u v := by
  unfold arcWeight; rfl

/-- Total arc length `L_w` of a directed walk `w : ArrowWalk D.AdjHom u v`. -/
def walkWeight {D : Digraph V} (a : V → V → ℝ) {u v : V}
    (w : ArrowWalk D.AdjHom u v) : ℝ :=
  @Quiver.Path.addWeight V ⟨D.AdjHom⟩ ℝ _ (arcWeight a) u v w

/-- The empty walk has total length `0`. -/
@[simp, grind =] lemma walkWeight_nil {D : Digraph V} (a : V → V → ℝ) (u : V) :
    walkWeight a (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = 0 := by
  simp [walkWeight]

/-- Appending an arc `(v, w)` adds `a v w` to the walk length. -/
@[simp, grind =] lemma walkWeight_cons {D : Digraph V} (a : V → V → ℝ) {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    walkWeight a (p.cons e) = walkWeight a p + a v w := by
  simp [walkWeight]

/-- Walk length is additive under walk concatenation. -/
@[simp, grind =] lemma walkWeight_comp {D : Digraph V} (a : V → V → ℝ) {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (q : ArrowWalk D.AdjHom v w) :
    walkWeight a (p.comp q) = walkWeight a p + walkWeight a q := by
  simp [walkWeight]

/-- When all arc weights are zero, every walk has length zero. -/
@[simp] lemma walkWeight_zero {D : Digraph V} {u v : V} (w : ArrowWalk D.AdjHom u v) :
    walkWeight (fun _ _ : V ↦ (0 : ℝ)) w = 0 := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Nonnegative cycle lengths assumption (Eq. (3.1)): every closed walk has nonnegative weight. -/
def NonnegCycleWeights (D : Digraph V) (a : V → V → ℝ) : Prop :=
  ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight a c

/-- Definitional equality for `NonnegCycleWeights`. -/
lemma nonnegCycleWeights_def (D : Digraph V) (a : V → V → ℝ) :
    NonnegCycleWeights D a = ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight a c := by
  unfold NonnegCycleWeights; rfl

/-- Characterization of `NonnegCycleWeights`. -/
@[simp, grind =] lemma nonnegCycleWeights_iff (D : Digraph V) (a : V → V → ℝ) :
    NonnegCycleWeights D a ↔ ∀ (u : V) (c : ArrowWalk D.AdjHom u u), 0 ≤ walkWeight a c := Iff.rfl

/-- `NonnegCycleWeights D a` coincides with `Quiver.IsConservativeWeight` on `D.AdjHom`. -/
theorem nonnegCycleWeights_iff_isConservativeWeight (D : Digraph V) (a : V → V → ℝ) :
    NonnegCycleWeights D a ↔
      @Quiver.IsConservativeWeight V ⟨D.AdjHom⟩ ℝ _ _ (arcWeight (D := D) a) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  rw [nonnegCycleWeights_iff, Quiver.isConservativeWeight_iff]
  rfl

/-- All simple directed cycles having nonnegative weight is equivalent to `NonnegCycleWeights`. -/
theorem nonnegCycleWeights_iff_forall_isCycle (D : Digraph V) (a : V → V → ℝ) :
    NonnegCycleWeights D a ↔
      ∀ (u : V) (c : ArrowWalk D.AdjHom u u), c.IsCycle → 0 ≤ walkWeight a c := by
  refine ⟨fun h u c _ ↦ h u c, fun hcyc u c ↦ ?_⟩
  let ass : Assignment (D.AdjHom) ℝ := fun x y _ ↦ a x y
  have hw : ∀ {x y : V} (p : ArrowWalk D.AdjHom x y), walkCost ass p = walkWeight a p := by
    intro x y p
    induction p with
    | nil => simp [walkCost_nil, walkWeight_nil]
    | cons _ e ih => simp [walkCost_cons, walkWeight_cons, ih, ass]
  rw [← hw c]
  exact walkCost_nonneg_of_forall_isCycle_nonneg (fun w γ hγ ↦ (hw γ).symm ▸ hcyc w γ hγ) u c

/-- Zero arc weights automatically satisfy `NonnegCycleWeights`. -/
theorem nonnegCycleWeights_zero (D : Digraph V) :
    NonnegCycleWeights D (fun _ _ : V ↦ (0 : ℝ)) := fun _ c ↦ by simp

/-- Every arc along a directed walk `w` is level under `(a, p)`. -/
def AllLevel {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ) :
    ∀ {u v : V}, ArrowWalk D.AdjHom u v → Prop
  | _, _, .nil _ => True
  | _, v, .cons (t := mid) q _ => AllLevel a p q ∧ IsLevel a p mid v

/-- `AllLevel` on the empty walk holds trivially. -/
@[simp] lemma allLevel_nil {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ) (u : V) :
    AllLevel (D := D) a p (ArrowWalk.nil u) ↔ True := by
  unfold AllLevel; exact Iff.rfl

/-- `AllLevel` on `q.cons e` splits into `AllLevel` on `q` and `IsLevel` on the final arc. -/
@[simp] lemma allLevel_cons {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    {u mid v : V} (q : ArrowWalk D.AdjHom u mid) (e : D.AdjHom mid v) :
    AllLevel a p (q.cons e) ↔ AllLevel a p q ∧ IsLevel a p mid v := by
  conv_lhs => unfold AllLevel

/-- `AllLevel` telescopes prices along the walk: `p u = walkWeight a w + p v`. -/
theorem AllLevel.telescoping {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {u v : V} {w : ArrowWalk D.AdjHom u v} (hw : AllLevel a p w) :
    p u = (walkWeight a w : WithTop ℝ) + p v := by
  induction w with
  | nil => simp
  | @cons mid x q e ih =>
    rw [allLevel_cons] at hw
    rw [walkWeight_cons, WithTop.coe_add, add_assoc, ← hw.2, ih hw.1]

/-- Concatenating two `AllLevel` walks yields an `AllLevel` walk. -/
theorem AllLevel.comp {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h₁ : AllLevel a p q₁) (h₂ : AllLevel a p q₂) : AllLevel a p (q₁.comp q₂) := by
  induction q₂ with
  | nil => exact h₁
  | cons _ _ ih =>
    rw [allLevel_cons] at h₂
    exact (allLevel_cons _ _ _ _).mpr ⟨ih h₂.1, h₂.2⟩

/-- Left factor of an `AllLevel` concatenation is `AllLevel`. -/
theorem AllLevel.of_comp_left {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h : AllLevel a p (q₁.comp q₂)) : AllLevel a p q₁ := by
  induction q₂ with
  | nil => exact h
  | cons _ _ ih => exact ih ((allLevel_cons _ _ _ _).mp h).1

/-- Right factor of an `AllLevel` concatenation is `AllLevel`. -/
theorem AllLevel.of_comp_right {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h : AllLevel a p (q₁.comp q₂)) : AllLevel a p q₂ := by
  induction q₂ with
  | nil => simp
  | cons _ _ ih =>
    have h' := (allLevel_cons _ _ _ _).mp h
    exact (allLevel_cons _ _ _ _).mpr ⟨ih h'.1, h'.2⟩

/-- Updating prices outside `q.vertices` preserves `AllLevel`. -/
theorem AllLevel.of_eqOn_vertices {D : Digraph V} {a : V → V → ℝ} {p p' : V → WithTop ℝ}
    {u v : V} {q : ArrowWalk D.AdjHom u v} (hq : AllLevel a p q)
    (heq : ∀ x ∈ q.vertices, p' x = p x) : AllLevel a p' q := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | @cons mid x q₀ e ih =>
    rw [allLevel_cons] at hq ⊢
    have hq₀ : ∀ y ∈ ArrowWalk.vertices q₀, p' y = p y := fun y hy ↦ by
      apply heq
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ hy
    have hmid : mid ∈ ArrowWalk.vertices (q₀.cons e) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (Quiver.Path.end_mem_vertices q₀)
    have hx : x ∈ ArrowWalk.vertices (q₀.cons e) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨ih hq.1 hq₀, by simpa [isLevel_iff, heq mid hmid, heq x hx] using hq.2⟩

/-- The **Downhill Path Property** (Sections 2.1 and 3): all arcs of `w` except possibly the last
are level, and the last arc is level or downhill. -/
def DownhillPathProperty {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ) :
    ∀ {s u : V}, ArrowWalk D.AdjHom s u → Prop
  | _, _, .nil _ => True
  | _, u, .cons (t := mid) q _ => AllLevel a p q ∧ IsLevelOrDownhill a p mid u

/-- `DownhillPathProperty` on the empty walk holds trivially. -/
@[simp] lemma downhillPathProperty_nil {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    (s : V) : DownhillPathProperty (D := D) a p (ArrowWalk.nil s) ↔ True := by
  unfold DownhillPathProperty; exact Iff.rfl

/-- `DownhillPathProperty` on `q.cons e`. -/
@[simp] lemma downhillPathProperty_cons {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    {s mid u : V} (q : ArrowWalk D.AdjHom s mid) (e : D.AdjHom mid u) :
    DownhillPathProperty a p (q.cons e) ↔ AllLevel a p q ∧ IsLevelOrDownhill a p mid u := by
  unfold DownhillPathProperty; exact Iff.rfl

/-- Every `AllLevel` walk satisfies `DownhillPathProperty`. -/
theorem AllLevel.downhillPathProperty {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {s u : V} {w : ArrowWalk D.AdjHom s u} (hw : AllLevel a p w) :
    DownhillPathProperty a p w := by
  cases w with
  | nil => simp
  | cons q e =>
    have hw' := (allLevel_cons _ _ _ _).mp hw
    exact ⟨hw'.1, (isLevelOrDownhill_iff _ _ _ _).mpr ((isLevel_iff _ _ _ _).mp hw'.2).ge⟩

/-- **Modified Downhill Path Property** (Section 3.3, footnote): every arc along `w` is level or
downhill (`a i j + p j ≤ p i`). -/
def ModDownhillPathProperty {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ) :
    ∀ {u v : V}, ArrowWalk D.AdjHom u v → Prop
  | _, _, .nil _ => True
  | _, v, .cons (t := mid) q _ => ModDownhillPathProperty a p q ∧ IsLevelOrDownhill a p mid v

/-- `ModDownhillPathProperty` on the empty walk holds trivially. -/
@[simp] lemma modDownhillPathProperty_nil {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    (u : V) : ModDownhillPathProperty (D := D) a p (ArrowWalk.nil u) ↔ True := by
  unfold ModDownhillPathProperty; exact Iff.rfl

/-- `ModDownhillPathProperty` on `q.cons e`. -/
@[simp] lemma modDownhillPathProperty_cons {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    {u mid v : V} (q : ArrowWalk D.AdjHom u mid) (e : D.AdjHom mid v) :
    ModDownhillPathProperty a p (q.cons e) ↔
      ModDownhillPathProperty a p q ∧ IsLevelOrDownhill a p mid v := by
  conv_lhs => unfold ModDownhillPathProperty

/-- `DownhillPathProperty` implies `ModDownhillPathProperty`. -/
theorem DownhillPathProperty.to_modDownhill {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} {s u : V} {w : ArrowWalk D.AdjHom s u}
    (hw : DownhillPathProperty a p w) : ModDownhillPathProperty a p w := by
  cases w with
  | nil => simp
  | cons q e =>
    have allMod : ∀ {x y : V} {r : ArrowWalk D.AdjHom x y},
        AllLevel a p r → ModDownhillPathProperty a p r := by
      intro x y r hr
      induction r with
      | nil => simp
      | cons _ _ ih =>
        rw [allLevel_cons] at hr
        exact (modDownhillPathProperty_cons _ _ _ _).mpr
          ⟨ih hr.1, (isLevelOrDownhill_iff _ _ _ _).mpr ((isLevel_iff _ _ _ _).mp hr.2).ge⟩
    rw [downhillPathProperty_cons] at hw
    exact (modDownhillPathProperty_cons _ _ _ _).mpr ⟨allMod hw.1, hw.2⟩

/-- `ModDownhillPathProperty` telescopes to `walkWeight a w + p v ≤ p u` (Eq. (3.2) general
form). -/
theorem ModDownhillPathProperty.telescoping {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} {u v : V} {w : ArrowWalk D.AdjHom u v}
    (hw : ModDownhillPathProperty a p w) :
    (walkWeight a w : WithTop ℝ) + p v ≤ p u := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction w with
  | nil => simp
  | @cons mid x q e ih =>
    rw [modDownhillPathProperty_cons] at hw
    calc (walkWeight a (q.cons e) : WithTop ℝ) + p x
        = (walkWeight a q : WithTop ℝ) + ((a mid x : WithTop ℝ) + p x) := by
          rw [walkWeight_cons, WithTop.coe_add, add_assoc]
      _ ≤ (walkWeight a q : WithTop ℝ) + p mid := add_le_add le_rfl hw.2
      _ ≤ p u := ih hw.1

/-- `ModDownhillPathProperty` is closed under walk concatenation. -/
theorem ModDownhillPathProperty.comp {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h₁ : ModDownhillPathProperty a p q₁) (h₂ : ModDownhillPathProperty a p q₂) :
    ModDownhillPathProperty a p (q₁.comp q₂) := by
  induction q₂ with
  | nil => exact h₁
  | cons _ _ ih =>
    rw [modDownhillPathProperty_cons] at h₂
    exact (modDownhillPathProperty_cons _ _ _ _).mpr ⟨ih h₂.1, h₂.2⟩

/-- Left factor of a `ModDownhillPathProperty` concatenation satisfies it. -/
theorem ModDownhillPathProperty.of_comp_left {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h : ModDownhillPathProperty a p (q₁.comp q₂)) : ModDownhillPathProperty a p q₁ := by
  induction q₂ with
  | nil => exact h
  | cons _ _ ih => exact ih ((modDownhillPathProperty_cons _ _ _ _).mp h).1

/-- Right factor of a `ModDownhillPathProperty` concatenation satisfies it. -/
theorem ModDownhillPathProperty.of_comp_right {D : Digraph V} {a : V → V → ℝ}
    {p : V → WithTop ℝ} {u v w : V} {q₁ : ArrowWalk D.AdjHom u v} {q₂ : ArrowWalk D.AdjHom v w}
    (h : ModDownhillPathProperty a p (q₁.comp q₂)) : ModDownhillPathProperty a p q₂ := by
  induction q₂ with
  | nil => simp
  | cons _ _ ih =>
    have h' := (modDownhillPathProperty_cons _ _ _ _).mp h
    exact (modDownhillPathProperty_cons _ _ _ _).mpr ⟨ih h'.1, h'.2⟩

/-- Updating prices outside `q.vertices` preserves `ModDownhillPathProperty`. -/
theorem ModDownhillPathProperty.of_eqOn_vertices {D : Digraph V} {a : V → V → ℝ}
    {p p' : V → WithTop ℝ} {u v : V} {q : ArrowWalk D.AdjHom u v}
    (hq : ModDownhillPathProperty a p q) (heq : ∀ x ∈ q.vertices, p' x = p x) :
    ModDownhillPathProperty a p' q := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | @cons mid x q₀ e ih =>
    rw [modDownhillPathProperty_cons] at hq ⊢
    have hq₀ : ∀ y ∈ ArrowWalk.vertices q₀, p' y = p y := fun y hy ↦ by
      apply heq
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ hy
    have hmid : mid ∈ ArrowWalk.vertices (q₀.cons e) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (Quiver.Path.end_mem_vertices q₀)
    have hx : x ∈ ArrowWalk.vertices (q₀.cons e) := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨ih hq.1 hq₀, by simpa [isLevelOrDownhill_iff, heq mid hmid, heq x hx] using hq.2⟩

/-- **Epsilon-Complementary Slackness (`ε`-CS)** (Section 3.3, L448-453):
every arc `(i, j)` satisfies `p_i ≤ a_{ij} + p_j + ε`, and every arc of `P` satisfies
`p_i ≥ a_{ij} + p_j`. -/
def EpsCS {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (p : V → WithTop ℝ)
    {s u : V} (w : ArrowWalk D.AdjHom s u) : Prop :=
  (∀ i j, D.Adj i j → p i ≤ (a i j : WithTop ℝ) + p j + (ε : WithTop ℝ)) ∧
    ModDownhillPathProperty a p w

/-- Definitional equality for `EpsCS`. -/
lemma epsCS_def {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (p : V → WithTop ℝ)
    {s u : V} (w : ArrowWalk D.AdjHom s u) :
    EpsCS a ε p w = ((∀ i j, D.Adj i j → p i ≤ (a i j : WithTop ℝ) + p j + (ε : WithTop ℝ)) ∧
      ModDownhillPathProperty a p w) := by
  unfold EpsCS; rfl

/-- Characterization of `EpsCS`. -/
@[simp, grind =] lemma epsCS_iff {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (p : V → WithTop ℝ)
    {s u : V} (w : ArrowWalk D.AdjHom s u) :
    EpsCS a ε p w ↔ (∀ i j, D.Adj i j → p i ≤ (a i j : WithTop ℝ) + p j + (ε : WithTop ℝ)) ∧
      ModDownhillPathProperty a p w := Iff.rfl

end WalksAndPaths

section SuccessorAndIterate
variable {V : Type*}

/-- Downstream neighbor `j` of `i` attains minimal `a i j + p j` among all downstream neighbors
of `i`. -/
def IsMinSucc (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) : Prop :=
  D.Adj i j ∧ ∀ k, D.Adj i k → (a i j : WithTop ℝ) + p j ≤ (a i k : WithTop ℝ) + p k

/-- Definitional equality for `IsMinSucc`. -/
lemma isMinSucc_def (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ) (i j : V) :
    IsMinSucc D a p i j =
      (D.Adj i j ∧ ∀ k, D.Adj i k → (a i j : WithTop ℝ) + p j ≤ (a i k : WithTop ℝ) + p k) := by
  unfold IsMinSucc; rfl

/-- Characterization of `IsMinSucc`. -/
@[simp, grind =] lemma isMinSucc_iff (D : Digraph V) (a : V → V → ℝ) (p : V → WithTop ℝ)
    (i j : V) :
    IsMinSucc D a p i j ↔
      D.Adj i j ∧ ∀ k, D.Adj i k → (a i j : WithTop ℝ) + p j ≤ (a i k : WithTop ℝ) + p k :=
  Iff.rfl

/-- On a finite vertex type, every non-sink vertex admits a minimal-cost downstream neighbor. -/
theorem exists_isMinSucc [Finite V] {D : Digraph V} (a : V → V → ℝ) (p : V → WithTop ℝ)
    {i : V} (hne : ∃ k, D.Adj i k) : ∃ j, IsMinSucc D a p i j := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun k ↦ D.Adj i k
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image (fun k ↦ (a i k : WithTop ℝ) + p k) hS
  exact ⟨j, (Finset.mem_filter.mp hjS).2, fun k hk ↦
    hjmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩

/-- Iterate of an auction path-construction algorithm: a current directed walk from `s` to its
terminal node together with node prices in `WithTop ℝ`. -/
@[ext]
structure AuctionIterate (D : Digraph V) (s : V) where
  /-- Current terminal node together with the directed walk from `s` to it. -/
  path : Σ u : V, ArrowWalk D.AdjHom s u
  /-- Current node price function in `ℝ ∪ {∞}`. -/
  price : V → WithTop ℝ

/-- The terminal node of an `AuctionIterate`. -/
abbrev AuctionIterate.term {D : Digraph V} {s : V} (it : AuctionIterate D s) : V :=
  it.path.1

/-- The directed walk from `s` to `it.term`. -/
abbrev AuctionIterate.walk {D : Digraph V} {s : V} (it : AuctionIterate D s) :
    ArrowWalk D.AdjHom s it.term :=
  it.path.2

/-- Construct an `AuctionIterate` directly from a walk `w` and price function `p`. -/
abbrev AuctionIterate.mkWalk {D : Digraph V} {s u : V} (w : ArrowWalk D.AdjHom s u)
    (p : V → WithTop ℝ) : AuctionIterate D s :=
  ⟨⟨u, w⟩, p⟩

@[simp] lemma AuctionIterate.mkWalk_term {D : Digraph V} {s u : V}
    (w : ArrowWalk D.AdjHom s u) (p : V → WithTop ℝ) :
    (AuctionIterate.mkWalk w p).term = u := rfl

@[simp] lemma AuctionIterate.mkWalk_walk {D : Digraph V} {s u : V}
    (w : ArrowWalk D.AdjHom s u) (p : V → WithTop ℝ) :
    (AuctionIterate.mkWalk w p).walk = w := rfl

@[simp] lemma AuctionIterate.mkWalk_path {D : Digraph V} {s u : V}
    (w : ArrowWalk D.AdjHom s u) (p : V → WithTop ℝ) :
    (AuctionIterate.mkWalk w p).path = ⟨u, w⟩ := rfl

@[simp] lemma AuctionIterate.mkWalk_price {D : Digraph V} {s u : V}
    (w : ArrowWalk D.AdjHom s u) (p : V → WithTop ℝ) :
    (AuctionIterate.mkWalk w p).price = p := rfl

/-- Initial iterate with degenerate path `P = (s)` and finite initial prices `p₀ : V → ℝ`. -/
abbrev AuctionIterate.init (D : Digraph V) (s : V) (p₀ : V → ℝ) : AuctionIterate D s :=
  AuctionIterate.mkWalk (ArrowWalk.nil s) (fun v ↦ (p₀ v : WithTop ℝ))

@[simp] lemma AuctionIterate.init_term (D : Digraph V) (s : V) (p₀ : V → ℝ) :
    (AuctionIterate.init D s p₀).term = s := rfl

@[simp] lemma AuctionIterate.init_walk (D : Digraph V) (s : V) (p₀ : V → ℝ) :
    (AuctionIterate.init D s p₀).walk = ArrowWalk.nil s := rfl

@[simp] lemma AuctionIterate.init_price (D : Digraph V) (s : V) (p₀ : V → ℝ) (v : V) :
    (AuctionIterate.init D s p₀).price v = (p₀ v : WithTop ℝ) := rfl

end SuccessorAndIterate

section StepRelations
variable {V : Type*}

/-- One iteration of the **Auction/Weighted Path Construction (AWPC)** algorithm (Section 3,
L254-267) on digraph `D`, arc lengths `a`, step parameter `ε`, origin `s`, and destination `t`.
Allows arbitrary tie-breaking among minimal-cost downstream neighbors `IsMinSucc`. -/
inductive AWPCStep (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (s t : V) :
    AuctionIterate D s → AuctionIterate D s → Prop
  | extendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) {j : V}
      (hj : IsMinSucc D a p s j) (e : D.AdjHom s j) [DecidableEq V] :
      AWPCStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk ((ArrowWalk.nil s).cons e)
          (Function.update p s (max (p s) ((a s j : WithTop ℝ) + p j + (ε : WithTop ℝ)))))
  | deadendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) (hsink : D.IsSink s) [DecidableEq V] :
      AWPCStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk (.nil s) (Function.update p s ⊤))
  | deadendContract (p : V → WithTop ℝ) {u n : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hsink : D.IsSink n) [DecidableEq V] :
      AWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q (Function.update p n ⊤))
  | extend (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j) (e' : D.AdjHom n j)
      (hcond : (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j < p u) [DecidableEq V] :
      AWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk ((q.cons e).cons e')
          (Function.update p n (p u + ((-a u n : ℝ) : WithTop ℝ))))
  | contract (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j)
      (hcond : p u ≤ (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j) [DecidableEq V] :
      AWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q
          (Function.update p n ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ))))

/-- One iteration of the **Auction Path Construction (APC)** algorithm (Section 2.1, L187-196) is
the zero-weight specialization `a = 0` of `AWPCStep`. -/
def APCStep (D : Digraph V) (ε : ℝ) (s t : V) :
    AuctionIterate D s → AuctionIterate D s → Prop :=
  AWPCStep D (fun _ _ ↦ 0) ε s t

/-- Definitional equality for `APCStep`. -/
lemma apcStep_def (D : Digraph V) (ε : ℝ) (s t : V) (it it' : AuctionIterate D s) :
    APCStep D ε s t it it' = AWPCStep D (fun _ _ ↦ 0) ε s t it it' := by
  unfold APCStep; rfl

/-- Characterization of `APCStep`. -/
@[simp, grind =] lemma apcStep_iff (D : Digraph V) (ε : ℝ) (s t : V)
    (it it' : AuctionIterate D s) :
    APCStep D ε s t it it' ↔ AWPCStep D (fun _ _ ↦ 0) ε s t it it' := Iff.rfl

/-- One iteration of the **modified AWPC algorithm** maintaining `ε`-CS (Section 3.3, footnote
L456): on extension (c1), `p_n` is raised to the largest value maintaining `ε`-CS, namely
`min (p_u - a_{un}) (a_{nj} + p_j + ε)`. -/
inductive ModAWPCStep (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (s t : V) :
    AuctionIterate D s → AuctionIterate D s → Prop
  | extendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) {j : V}
      (hj : IsMinSucc D a p s j) (e : D.AdjHom s j) [DecidableEq V] :
      ModAWPCStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk ((ArrowWalk.nil s).cons e)
          (Function.update p s (max (p s) ((a s j : WithTop ℝ) + p j + (ε : WithTop ℝ)))))
  | deadendOrigin (p : V → WithTop ℝ) (hst : s ≠ t) (hsink : D.IsSink s) [DecidableEq V] :
      ModAWPCStep D a ε s t (AuctionIterate.mkWalk (.nil s) p)
        (AuctionIterate.mkWalk (.nil s) (Function.update p s ⊤))
  | deadendContract (p : V → WithTop ℝ) {u n : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hsink : D.IsSink n) [DecidableEq V] :
      ModAWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q (Function.update p n ⊤))
  | extend (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j) (e' : D.AdjHom n j)
      (hcond : (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j < p u) [DecidableEq V] :
      ModAWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk ((q.cons e).cons e')
          (Function.update p n
            (min (p u + ((-a u n : ℝ) : WithTop ℝ))
              ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ)))))
  | contract (p : V → WithTop ℝ) {u n j : V} (q : ArrowWalk D.AdjHom s u)
      (e : D.AdjHom u n) (hnt : n ≠ t) (hj : IsMinSucc D a p n j)
      (hcond : p u ≤ (a u n : WithTop ℝ) + (a n j : WithTop ℝ) + p j) [DecidableEq V] :
      ModAWPCStep D a ε s t (AuctionIterate.mkWalk (q.cons e) p)
        (AuctionIterate.mkWalk q
          (Function.update p n ((a n j : WithTop ℝ) + p j + (ε : WithTop ℝ))))

/-- Every non-terminal iterate admits a valid `AWPCStep` on a finite digraph. -/
theorem exists_awpcStep [Finite V] {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (it : AuctionIterate D s) (ht : it.term ≠ t) : ∃ it', AWPCStep D a ε s t it it' := by
  classical
  rcases it with ⟨⟨u, w⟩, p⟩
  cases w with
  | nil =>
    change s ≠ t at ht
    by_cases hs : D.IsSink s
    · exact ⟨_, AWPCStep.deadendOrigin p ht hs⟩
    · have hne : ∃ k, D.Adj s k := by
        by_contra h
        push Not at h
        exact hs h
      obtain ⟨j, hj⟩ := exists_isMinSucc a p hne
      exact ⟨_, AWPCStep.extendOrigin p ht hj ⟨hj.1⟩⟩
  | @cons mid _ q e =>
    change u ≠ t at ht
    by_cases hn : D.IsSink u
    · exact ⟨_, AWPCStep.deadendContract p q e ht hn⟩
    · have hne : ∃ k, D.Adj u k := by
        by_contra h
        push Not at h
        exact hn h
      obtain ⟨j, hj⟩ := exists_isMinSucc a p hne
      by_cases hcond : (a mid u : WithTop ℝ) + (a u j : WithTop ℝ) + p j < p mid
      · exact ⟨_, AWPCStep.extend p q e ht hj ⟨hj.1⟩ hcond⟩
      · exact ⟨_, AWPCStep.contract p q e ht hj (not_lt.mp hcond)⟩

/-- Every non-terminal iterate admits a valid `ModAWPCStep` on a finite digraph. -/
theorem exists_modAWPCStep [Finite V] {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (it : AuctionIterate D s) (ht : it.term ≠ t) : ∃ it', ModAWPCStep D a ε s t it it' := by
  classical
  rcases it with ⟨⟨u, w⟩, p⟩
  cases w with
  | nil =>
    change s ≠ t at ht
    by_cases hs : D.IsSink s
    · exact ⟨_, ModAWPCStep.deadendOrigin p ht hs⟩
    · have hne : ∃ k, D.Adj s k := by
        by_contra h
        push Not at h
        exact hs h
      obtain ⟨j, hj⟩ := exists_isMinSucc a p hne
      exact ⟨_, ModAWPCStep.extendOrigin p ht hj ⟨hj.1⟩⟩
  | @cons mid _ q e =>
    change u ≠ t at ht
    by_cases hn : D.IsSink u
    · exact ⟨_, ModAWPCStep.deadendContract p q e ht hn⟩
    · have hne : ∃ k, D.Adj u k := by
        by_contra h
        push Not at h
        exact hn h
      obtain ⟨j, hj⟩ := exists_isMinSucc a p hne
      by_cases hcond : (a mid u : WithTop ℝ) + (a u j : WithTop ℝ) + p j < p mid
      · exact ⟨_, ModAWPCStep.extend p q e ht hj ⟨hj.1⟩ hcond⟩
      · exact ⟨_, ModAWPCStep.contract p q e ht hj (not_lt.mp hcond)⟩

/-- A valid infinite execution trace (stuttering once `t` is reached) of `AWPCStep`. -/
def IsAWPCRun {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (seq : ℕ → AuctionIterate D s) : Prop :=
  seq 0 = AuctionIterate.init D s p₀ ∧
    ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨ AWPCStep D a ε s t (seq m) (seq (m + 1))

/-- Definitional equality for `IsAWPCRun`. -/
lemma isAWPCRun_def {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (seq : ℕ → AuctionIterate D s) :
    IsAWPCRun a ε s t p₀ seq = (seq 0 = AuctionIterate.init D s p₀ ∧
      ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨
        AWPCStep D a ε s t (seq m) (seq (m + 1))) := by
  unfold IsAWPCRun; rfl

/-- Characterization of `IsAWPCRun`. -/
@[simp, grind =] lemma isAWPCRun_iff {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (seq : ℕ → AuctionIterate D s) :
    IsAWPCRun a ε s t p₀ seq ↔ seq 0 = AuctionIterate.init D s p₀ ∧
      ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨
        AWPCStep D a ε s t (seq m) (seq (m + 1)) := Iff.rfl

/-- A valid infinite execution trace of `APCStep`. -/
def IsAPCRun {D : Digraph V} (ε : ℝ) (s t : V) (p₀ : V → ℝ)
    (seq : ℕ → AuctionIterate D s) : Prop :=
  IsAWPCRun (fun _ _ ↦ 0) ε s t p₀ seq

@[simp, grind =] lemma isAPCRun_iff {D : Digraph V} (ε : ℝ) (s t : V) (p₀ : V → ℝ)
    (seq : ℕ → AuctionIterate D s) :
    IsAPCRun (D := D) ε s t p₀ seq ↔
      IsAWPCRun (D := D) (fun _ _ ↦ 0) ε s t p₀ seq := Iff.rfl

/-- A valid infinite execution trace of `ModAWPCStep`. -/
def IsModAWPCRun {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (seq : ℕ → AuctionIterate D s) : Prop :=
  seq 0 = AuctionIterate.init D s p₀ ∧
    ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨ ModAWPCStep D a ε s t (seq m) (seq (m + 1))

@[simp, grind =] lemma isModAWPCRun_iff {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) (seq : ℕ → AuctionIterate D s) :
    IsModAWPCRun a ε s t p₀ seq ↔ seq 0 = AuctionIterate.init D s p₀ ∧
      ∀ m, ((seq m).term = t ∧ seq (m + 1) = seq m) ∨
        ModAWPCStep D a ε s t (seq m) (seq (m + 1)) := Iff.rfl

/-- Existence of a valid `AWPCStep` run on any finite digraph from arbitrary initial prices. -/
theorem exists_isAWPCRun [Finite V] {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) : ∃ seq, IsAWPCRun (D := D) a ε s t p₀ seq := by
  classical
  let next : AuctionIterate D s → AuctionIterate D s := fun it ↦
    if h : it.term = t then it else (exists_awpcStep a ε s t it h).choose
  let seq : ℕ → AuctionIterate D s := Nat.rec (AuctionIterate.init D s p₀) (fun _ it ↦ next it)
  refine ⟨seq, rfl, fun m ↦ ?_⟩
  change ((seq m).term = t ∧ next (seq m) = seq m) ∨ AWPCStep D a ε s t (seq m) (next (seq m))
  by_cases h : (seq m).term = t
  · exact Or.inl ⟨h, by simp [next, h]⟩
  · right
    have hstep := (exists_awpcStep a ε s t (seq m) h).choose_spec
    simpa [next, h] using hstep

/-- Existence of a valid `ModAWPCStep` run on any finite digraph from arbitrary initial prices. -/
theorem exists_isModAWPCRun [Finite V] {D : Digraph V} (a : V → V → ℝ) (ε : ℝ) (s t : V)
    (p₀ : V → ℝ) : ∃ seq, IsModAWPCRun (D := D) a ε s t p₀ seq := by
  classical
  let next : AuctionIterate D s → AuctionIterate D s := fun it ↦
    if h : it.term = t then it else (exists_modAWPCStep a ε s t it h).choose
  let seq : ℕ → AuctionIterate D s := Nat.rec (AuctionIterate.init D s p₀) (fun _ it ↦ next it)
  refine ⟨seq, rfl, fun m ↦ ?_⟩
  change ((seq m).term = t ∧ next (seq m) = seq m) ∨ ModAWPCStep D a ε s t (seq m) (next (seq m))
  by_cases h : (seq m).term = t
  · exact Or.inl ⟨h, by simp [next, h]⟩
  · right
    have hstep := (exists_modAWPCStep a ε s t (seq m) h).choose_spec
    simpa [next, h] using hstep

end StepRelations

end Papers.arxiv_2207_09588
