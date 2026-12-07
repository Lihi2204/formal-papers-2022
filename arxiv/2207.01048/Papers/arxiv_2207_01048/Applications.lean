module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01048.Conformance
public import Papers.arxiv_2207_01048.GridKinematics
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cyber-Physical System Examples and Applications of Division and Conformance

Formalization of the running robot-and-field examples (Examples 1, 2, 3, and 5,
`main.tex:120-190, 293-306`) and Section 4 applications (`main.tex:533-685`) of Benjamin Lion,
Farhad Arbab, and Carolyn Talcott, *A Formal Framework for Distributed Cyber-Physical Systems*
(`arXiv:2207.01048`).

## Main definitions

- `CPSEvent`: combined robot/field event universe (with `Direction` re-exported from
  `GridKinematics`).
- `robotInterface`, `robotComponent`: roaming robot component `R(i, T, P)`
  (`main.tex:120-150`, Example 1).
- `fieldInterface`, `gridInterface`, `nonOverlappingSquares`: field and discrete grid
  interfaces and physical non-overlap constraint (`main.tex:157-174, 553`, Example 2).
- `fieldRobotRel`, `fieldRobotSig`: field-robot interaction signature `Σ_RF = (R_RF, ∪)`
  (`main.tex:293-306`, Example 5).
- `gridRestrict`, `gridApprox`: discrete grid projection and grid approximation `G_μ(I)`
  (`main.tex:553-562`, Section 4.1).
- `pruneUncomposable`: update operator removing uncomposable traces from a component while
  preserving global synchronous composition (`main.tex:571-622`, Section 4.2).
- `sortedComponent`: global sorting property component `C_sorted(I)` (`main.tex:662`, Section 4.3;
  the concrete 3-robot Table 4 systems and minimalist coordinator `C₁₂` are in `Sorting.lean`).

## Main results

- `fieldRobotProd_comm`: commutativity of `×_{Σ_RF}` (`main.tex:537`).
- `gridApprox_contained`, `gridApprox_mem_rightQuotients`,
  `gridApprox_contained_of_mem_rightQuotients`, `gridApproximation_divisible`: quotient existence,
  containment `G_μ(I) ≤ F_μ(I)`, and minimality backing Eq. `eq:grid` (`main.tex:555-562`).
- `update_pruning_preserves_syncProd`, `update_pruning_refines`,
  `update_pruning_strict_quotient`: soundness and strictness of division-based updates
  (`main.tex:606-621`, Section 4.2).
- `globalCoordinator_sorted`: soundness of the global sorting coordinator `C_sorted(I)`
  (`main.tex:661-668`, Section 4.3).
-/

public section

namespace Papers.arxiv_2207_01048

universe u

/-! ### Robot and field event universe (Examples 1, 2, 5; `main.tex:120-174, 293-306`) -/

/-- Unified event universe for robot and field components indexed by identifier type `ι`
(`main.tex:124-128, 167`). -/
inductive CPSEvent (ι : Type u) : Type u
  /-- Robot move event `d(i, p)` with identifier `i`, direction `d`, and power `p`. -/
  | robotMove (id : ι) (dir : Direction) (power : ℝ)
  /-- Robot sensor read event `read(i, (x; y))` at integer coordinates `(x, y)`. -/
  | robotRead (id : ι) (x y : ℤ)
  /-- Field location observation `(x; y)_i` for object `i` at real coordinates `(x, y)`. -/
  | fieldPos (id : ι) (x y : ℝ)
  /-- Field velocity event `move(i, (vx, vy))` for object `i`. -/
  | fieldMove (id : ι) (vx vy : ℝ)

section RobotAndField

variable {ι : Type u}

/-- Interface `E_R(i, P)` of robot `i` with power bound `P` and integer coordinates in
`[-20, 20]` (`main.tex:127-128`, Example 1). -/
def robotInterface (i : ι) (P : ℝ) : Set (CPSEvent ι) :=
  { e | (∃ d : Direction, ∃ p : ℝ, 0 ≤ p ∧ p ≤ P ∧ e = CPSEvent.robotMove i d p) ∨
        (∃ x y : ℤ, -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧ e = CPSEvent.robotRead i x y) }

theorem mem_robotInterface_iff {i : ι} {P : ℝ} {e : CPSEvent ι} :
    e ∈ robotInterface i P ↔
      (∃ d : Direction, ∃ p : ℝ, 0 ≤ p ∧ p ≤ P ∧ e = CPSEvent.robotMove i d p) ∨
      (∃ x y : ℤ, -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧ e = CPSEvent.robotRead i x y) :=
  Iff.rfl

/-- Robot component `R(i, T, P) = (E_R(i, P), L_R(T))` whose observations occur at multiples of
period `T ∈ ℝ₊` (`main.tex:127-130`, Example 1). -/
def robotComponent (i : ι) (T : PosReal) (P : ℝ) : Component (CPSEvent ι) where
  interface := robotInterface i P
  behavior :=
    { σ | σ ∈ TES.over (robotInterface i P) ∧
          ∀ k : ℕ, ∃ m : ℕ, (σ.time k : ℝ) = (m : ℝ) * T.1 }
  behavior_subset _ h := h.1

@[simp]
theorem robotComponent_interface (i : ι) (T : PosReal) (P : ℝ) :
    (robotComponent i T P).interface = robotInterface i P := by
  rfl

theorem mem_robotComponent_behavior_iff {i : ι} {T : PosReal} {P : ℝ} {σ : TES (CPSEvent ι)} :
    σ ∈ (robotComponent i T P).behavior ↔
      σ ∈ TES.over (robotInterface i P) ∧
        ∀ k : ℕ, ∃ m : ℕ, (σ.time k : ℝ) = (m : ℝ) * T.1 :=
  Iff.rfl

/-- Non-vacuity of `robotComponent` (Table 1 witness, `main.tex:135-148`): for any nonnegative
power bound `P`, the periodic move stream with power `P` belongs to `R(i, T, P)`. -/
theorem robotComponent_behavior_nonempty (i : ι) (T : PosReal) {P : ℝ} (hP : 0 ≤ P) :
    (robotComponent i T P).behavior.Nonempty := by
  let σ : TES (CPSEvent ι) := TES.periodic (fun _ => {CPSEvent.robotMove i Direction.north P}) T
  refine ⟨σ, TES.mem_over_iff.mpr fun k => ?_,
    fun k => ⟨k + 1, by simp [σ, TES.natMulPos_val]⟩⟩
  simp only [σ, TES.periodic_obs, Set.singleton_subset_iff]
  exact Or.inl ⟨Direction.north, P, hP, le_refl P, rfl⟩

/-- Interface `E_F(I)` of the field component for objects in `I` (`main.tex:167`, Example 2). -/
def fieldInterface (I : Set ι) : Set (CPSEvent ι) :=
  { e | (∃ i ∈ I, ∃ x y : ℝ, e = CPSEvent.fieldPos i x y) ∨
        (∃ i ∈ I, ∃ vx vy : ℝ, e = CPSEvent.fieldMove i vx vy) }

theorem mem_fieldInterface_iff {I : Set ι} {e : CPSEvent ι} :
    e ∈ fieldInterface I ↔
      (∃ i ∈ I, ∃ x y : ℝ, e = CPSEvent.fieldPos i x y) ∨
      (∃ i ∈ I, ∃ vx vy : ℝ, e = CPSEvent.fieldMove i vx vy) :=
  Iff.rfl

/-- Interface `E_G(I) ⊆ E_F(I)` of the discrete grid component restricting object positions to
natural-number coordinates (`main.tex:553`, Section 4.1). -/
def gridInterface (I : Set ι) : Set (CPSEvent ι) :=
  { e | (∃ i ∈ I, ∃ x y : ℕ, e = CPSEvent.fieldPos i (x : ℝ) (y : ℝ)) ∨
        (∃ i ∈ I, ∃ vx vy : ℝ, e = CPSEvent.fieldMove i vx vy) }

theorem mem_gridInterface_iff {I : Set ι} {e : CPSEvent ι} :
    e ∈ gridInterface I ↔
      (∃ i ∈ I, ∃ x y : ℕ, e = CPSEvent.fieldPos i (x : ℝ) (y : ℝ)) ∨
      (∃ i ∈ I, ∃ vx vy : ℝ, e = CPSEvent.fieldMove i vx vy) :=
  Iff.rfl

theorem gridInterface_subset_fieldInterface (I : Set ι) :
    gridInterface I ⊆ fieldInterface I := by
  rintro e (⟨i, hi, x, y, rfl⟩ | ⟨i, hi, vx, vy, rfl⟩)
  · exact Or.inl ⟨i, hi, (x : ℝ), (y : ℝ), rfl⟩
  · exact Or.inr ⟨i, hi, vx, vy, rfl⟩

/-- Physical non-overlap constraint (`main.tex:162, 171`, Example 2): two unit squares of side `1`
centered at `(x, y)` and `(u, v)` do not overlap iff their Cartesian products
`[x - 1/2, x + 1/2] × [y - 1/2, y + 1/2]` and `[u - 1/2, u + 1/2] × [v - 1/2, v + 1/2]` are
disjoint. -/
def nonOverlappingSquares (x y u v : ℝ) : Prop :=
  Disjoint
    (Set.Icc (x - 1 / 2) (x + 1 / 2) ×ˢ Set.Icc (y - 1 / 2) (y + 1 / 2))
    (Set.Icc (u - 1 / 2) (u + 1 / 2) ×ˢ Set.Icc (v - 1 / 2) (v + 1 / 2))

theorem nonOverlappingSquares_iff {x y u v : ℝ} :
    nonOverlappingSquares x y u v ↔
      Disjoint
        (Set.Icc (x - 1 / 2) (x + 1 / 2) ×ˢ Set.Icc (y - 1 / 2) (y + 1 / 2))
        (Set.Icc (u - 1 / 2) (u + 1 / 2) ×ˢ Set.Icc (v - 1 / 2) (v + 1 / 2)) :=
  Iff.rfl

theorem nonOverlappingSquares_of_abs_gt_one {x y u v : ℝ}
    (h : 1 < |x - u| ∨ 1 < |y - v|) : nonOverlappingSquares x y u v := by
  rw [nonOverlappingSquares, Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  rcases h with hx | hy
  · rw [lt_abs] at hx
    rcases hx with h1 | h2 <;> linarith
  · rw [lt_abs] at hy
    rcases hy with h1 | h2 <;> linarith

/-! ### Field–Robot interaction signature `Σ_RF` (`main.tex:293-306, 537`, Example 5) -/

/-- Directional field–robot matching condition (`main.tex:300-302`, Example 5): robot readings
match floored field positions and robot moves match velocity moves simultaneously. -/
def fieldRobotMatch (vel : Direction → ℝ → ℝ × ℝ)
    (τ σ : TES (CPSEvent ι)) : Prop :=
  (∀ (t : PosReal) (i : ι) (n m : ℤ),
    CPSEvent.robotRead i n m ∈ τ.atTime t ↔
      ∃ x y : ℝ, CPSEvent.fieldPos i x y ∈ σ.atTime t ∧ n = ⌊x⌋ ∧ m = ⌊y⌋) ∧
  (∀ (t : PosReal) (i : ι) (d : Direction) (p : ℝ), 0 ≤ p →
    (CPSEvent.robotMove i d p ∈ τ.atTime t ↔
      CPSEvent.fieldMove i (vel d p).1 (vel d p).2 ∈ σ.atTime t))

theorem fieldRobotMatch_iff {vel : Direction → ℝ → ℝ × ℝ} {τ σ : TES (CPSEvent ι)} :
    fieldRobotMatch vel τ σ ↔
      (∀ (t : PosReal) (i : ι) (n m : ℤ),
        CPSEvent.robotRead i n m ∈ τ.atTime t ↔
          ∃ x y : ℝ, CPSEvent.fieldPos i x y ∈ σ.atTime t ∧ n = ⌊x⌋ ∧ m = ⌊y⌋) ∧
      (∀ (t : PosReal) (i : ι) (d : Direction) (p : ℝ), 0 ≤ p →
        (CPSEvent.robotMove i d p ∈ τ.atTime t ↔
          CPSEvent.fieldMove i (vel d p).1 (vel d p).2 ∈ σ.atTime t)) :=
  Iff.rfl

/-- An interface contains robot-side events (`robotMove` or `robotRead`). -/
def hasRobotEvent (E : Set (CPSEvent ι)) : Prop :=
  ∃ e ∈ E, match e with
    | .robotMove .. | .robotRead .. => True
    | .fieldPos .. | .fieldMove .. => False

theorem mem_hasRobotEvent_iff {E : Set (CPSEvent ι)} :
    hasRobotEvent E ↔
      ∃ e ∈ E, match e with
        | .robotMove .. | .robotRead .. => True
        | .fieldPos .. | .fieldMove .. => False :=
  Iff.rfl

/-- Symmetric field–robot composability relation `R_RF` (`main.tex:300-302`, Example 5):
when one interface is robot-side (`hasRobotEvent`) and the other is field-side, matching is
oriented directionally from the robot TES to the field TES so that empty/disjoint event sets
cannot satisfy `fieldRobotMatch` vacuously in the reversed orientation. -/
def fieldRobotRel (vel : Direction → ℝ → ℝ × ℝ)
    (E₁ E₂ : Set (CPSEvent ι)) (τ σ : TES (CPSEvent ι)) : Prop :=
  (hasRobotEvent E₁ ∧ ¬ hasRobotEvent E₂ ∧ fieldRobotMatch vel τ σ) ∨
  (hasRobotEvent E₂ ∧ ¬ hasRobotEvent E₁ ∧ fieldRobotMatch vel σ τ) ∨
  ((hasRobotEvent E₁ ↔ hasRobotEvent E₂) ∧
    (fieldRobotMatch vel τ σ ∨ fieldRobotMatch vel σ τ))

theorem fieldRobotRel_symm {vel : Direction → ℝ → ℝ × ℝ}
    {E₁ E₂ : Set (CPSEvent ι)} {τ σ : TES (CPSEvent ι)}
    (h : fieldRobotRel vel E₁ E₂ τ σ) : fieldRobotRel vel E₂ E₁ σ τ := by
  rcases h with ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ | ⟨heq, hm⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hm⟩)
  · exact Or.inl ⟨h1, h2, hm⟩
  · exact Or.inr (Or.inr ⟨heq.symm, hm.symm⟩)

theorem fieldRobotRel_of_robot_field {vel : Direction → ℝ → ℝ × ℝ}
    {E₁ E₂ : Set (CPSEvent ι)} {τ σ : TES (CPSEvent ι)}
    (h1 : hasRobotEvent E₁) (h2 : ¬ hasRobotEvent E₂) (hm : fieldRobotMatch vel τ σ) :
    fieldRobotRel vel E₁ E₂ τ σ :=
  Or.inl ⟨h1, h2, hm⟩

theorem fieldRobotMatch_of_fieldRobotRel {vel : Direction → ℝ → ℝ × ℝ}
    {E₁ E₂ : Set (CPSEvent ι)} {τ σ : TES (CPSEvent ι)}
    (h1 : hasRobotEvent E₁) (h2 : ¬ hasRobotEvent E₂)
    (hrel : fieldRobotRel vel E₁ E₂ τ σ) :
    fieldRobotMatch vel τ σ := by
  rcases hrel with ⟨_, _, hm⟩ | ⟨h2', _, _⟩ | ⟨heq, _⟩
  · exact hm
  · exact absurd h2' h2
  · exact absurd (heq.mp h1) h2

/-- Field–robot interaction signature `Σ_RF = (R_RF, ∪)` (`main.tex:300-304`, Example 5). -/
noncomputable def fieldRobotSig (ι : Type u) (vel : Direction → ℝ → ℝ × ℝ) :
    InteractionSignature (CPSEvent ι) where
  rel := fun E₁ E₂ => { p | fieldRobotRel vel E₁ E₂ p.1 p.2 }
  comp := TES.union
  comp_over hσ hτ _ := TES.union_mem_over hσ hτ

theorem fieldRobotProd_interface {vel : Direction → ℝ → ℝ × ℝ}
    {A B : Component (CPSEvent ι)} :
    (Component.prod (fieldRobotSig ι vel) A B).interface = A.interface ∪ B.interface :=
  Component.prod_interface (fieldRobotSig ι vel) A B

theorem mem_fieldRobotProd_behavior_iff {vel : Direction → ℝ → ℝ × ℝ}
    {A B : Component (CPSEvent ι)} {η : TES (CPSEvent ι)} :
    η ∈ (Component.prod (fieldRobotSig ι vel) A B).behavior ↔
      ∃ σ ∈ A.behavior, ∃ τ ∈ B.behavior,
        fieldRobotRel vel A.interface B.interface σ τ ∧ η = σ.union τ :=
  Component.mem_prod_behavior_iff

/-- Commutativity of the field–robot product `×_{Σ_RF}` (`main.tex:537`). -/
theorem fieldRobotProd_comm (ι : Type u) (vel : Direction → ℝ → ℝ × ℝ) :
    IsCommutativeProd (Component.prod (fieldRobotSig ι vel)) := by
  rw [isCommutativeProd_iff]
  intro A B
  apply Component.ext
  · simp [Set.union_comm]
  · ext η
    simp only [Component.mem_prod_behavior_iff, fieldRobotSig, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, hσ, fieldRobotRel_symm hrel, TES.union_comm σ τ⟩
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨σ, hσ, τ, hτ, fieldRobotRel_symm hrel, TES.union_comm τ σ⟩

end RobotAndField

/-! ### Section 4.1: Approximation of the Field as a Grid (`main.tex:546-569`) -/

section GridApproximation

variable {ι : Type u}

/-- Project a TES onto `gridInterface I`, preserving all timestamps (`main.tex:553-562`). -/
def gridRestrict (I : Set ι) (τ : TES (CPSEvent ι)) : TES (CPSEvent ι) where
  obs := ⟨fun i => τ.obs i ∩ gridInterface I⟩
  time := τ.time
  strictMono_time := τ.strictMono_time
  nonZeno := τ.nonZeno

@[simp]
theorem gridRestrict_obs (I : Set ι) (τ : TES (CPSEvent ι)) (i : ℕ) :
    (gridRestrict I τ).obs i = τ.obs i ∩ gridInterface I := by rfl

@[simp]
theorem gridRestrict_time (I : Set ι) (τ : TES (CPSEvent ι)) :
    (gridRestrict I τ).time = τ.time := by rfl

@[simp]
theorem gridRestrict_dom (I : Set ι) (τ : TES (CPSEvent ι)) :
    (gridRestrict I τ).dom = τ.dom :=
  TES.dom_eq_of_time_eq rfl

@[simp]
theorem gridRestrict_atTime (I : Set ι) (τ : TES (CPSEvent ι)) (t : PosReal) :
    (gridRestrict I τ).atTime t = τ.atTime t ∩ gridInterface I := by
  by_cases ht : t ∈ τ.dom
  · obtain ⟨i, rfl⟩ := TES.mem_dom_iff.mp ht
    have htime : (gridRestrict I τ).time i = τ.time i := rfl
    calc
      (gridRestrict I τ).atTime (τ.time i)
          = (gridRestrict I τ).atTime ((gridRestrict I τ).time i) := by rw [htime]
      _ = (gridRestrict I τ).obs i := TES.atTime_time (gridRestrict I τ) i
      _ = τ.obs i ∩ gridInterface I := rfl
      _ = τ.atTime (τ.time i) ∩ gridInterface I := by rw [TES.atTime_time]
  · have hnot : t ∉ (gridRestrict I τ).dom := by rwa [gridRestrict_dom]
    rw [TES.atTime_of_not_mem_dom hnot, TES.atTime_of_not_mem_dom ht, Set.empty_inter]

theorem gridRestrict_mem_over (I : Set ι) (τ : TES (CPSEvent ι)) :
    gridRestrict I τ ∈ TES.over (gridInterface I) :=
  TES.mem_over_iff.mpr fun _ => Set.inter_subset_right

theorem gridRestrict_contained (I : Set ι) (τ : TES (CPSEvent ι)) :
    (gridRestrict I τ).Contained τ :=
  TES.contained_iff.mpr ⟨fun _ => Set.inter_subset_left, rfl⟩

/-- The discrete grid subcomponent `G_μ(I)` induced by a field component `F` (`main.tex:553-562`,
Equation `eq:grid`): restricts each trajectory `τ ∈ F.behavior` pointwise to `gridInterface I`,
retaining the same timestamp stream so that `G_μ(I) ≤ F`. -/
def gridApprox (I : Set ι) (F : Component (CPSEvent ι)) : Component (CPSEvent ι) where
  interface := gridInterface I
  behavior := gridRestrict I '' F.behavior
  behavior_subset := by
    rintro _ ⟨τ, _, rfl⟩
    exact gridRestrict_mem_over I τ

@[simp]
theorem gridApprox_interface (I : Set ι) (F : Component (CPSEvent ι)) :
    (gridApprox I F).interface = gridInterface I := by rfl

theorem gridApprox_behavior (I : Set ι) (F : Component (CPSEvent ι)) :
    (gridApprox I F).behavior = gridRestrict I '' F.behavior := by rfl

theorem mem_gridApprox_behavior_iff {I : Set ι} {F : Component (CPSEvent ι)}
    {σ : TES (CPSEvent ι)} :
    σ ∈ (gridApprox I F).behavior ↔ ∃ τ ∈ F.behavior, gridRestrict I τ = σ :=
  Iff.rfl

/-- `G_μ(I) ≤ F` (`main.tex:553, 562`): whenever `gridInterface I ⊆ F.interface`, the grid
approximation `gridApprox I F` is contained in `F`. -/
theorem gridApprox_contained {I : Set ι} {F : Component (CPSEvent ι)}
    (hsub : gridInterface I ⊆ F.interface) :
    (gridApprox I F).Contained F := by
  rw [Component.contained_iff]
  refine ⟨hsub, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ, hτ, gridRestrict_contained I τ⟩

/-- `gridApprox I F` refines the free component `C = (E_G(I), TES(E_G(I)))`. -/
theorem gridApprox_refines_free (I : Set ι) (F : Component (CPSEvent ι)) :
    (gridApprox I F).Refines (Component.free (gridInterface I)) := by
  rw [Component.refines_iff, Component.free_interface, Component.free_behavior]
  exact ⟨Set.Subset.rfl, (gridApprox I F).behavior_subset⟩

/-- Section 4.1 (`eq:grid`, `main.tex:555-562`): when `F` has `gridInterface I ⊆ F.interface`
and is closed under arbitrary silent-observation insertion (reflecting continuous/arbitrary
intermediate field observations, `main.tex:176-178`), `G_μ(I) = gridApprox I F` belongs to the
quotient set `(C ⋈ F) /*_{Σ_sync} F` for `C = Component.free (gridInterface I)`. -/
theorem gridApprox_mem_rightQuotients {I : Set ι} {F : Component (CPSEvent ι)}
    (hsub : gridInterface I ⊆ F.interface) (hclosed : ClosedUnderSilentInsertion F) :
    let C := Component.free (gridInterface I)
    gridApprox I F ∈ rightQuotients (syncSig (CPSEvent ι)) (syncProd C F) F ∧
      RightDivisible (Component.prod (syncSig (CPSEvent ι))) (syncProd C F) F := by
  intro C
  have hmem : gridApprox I F ∈ rightQuotients (syncSig (CPSEvent ι)) (syncProd C F) F := by
    rw [mem_rightQuotients_iff, ← syncProd_eq_prod]
    apply Component.ext
    · simp [C, Set.union_comm]
    · ext η
      simp only [mem_syncProd_behavior_iff, gridApprox_interface]
      constructor
      · rintro ⟨τ, hτ, σ, ⟨τ', _, rfl⟩, hrel, rfl⟩
        have hrel' : syncRel C.interface F.interface (gridRestrict I τ') τ := by
          simpa [C] using syncRel_symm hrel
        have hmemC : gridRestrict I τ' ∈ C.behavior := by
          rw [show C = Component.free (gridInterface I) from rfl, Component.free_behavior]
          exact gridRestrict_mem_over I τ'
        exact ⟨gridRestrict I τ', hmemC, τ, hτ, hrel', TES.union_comm τ _⟩
      · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
        have hσ_over : σ ∈ TES.over (gridInterface I) := by
          simpa [C, Component.free_behavior] using hσ
        have hrel' : syncRel (gridInterface I) F.interface σ τ := by
          simpa [C, Component.free_interface] using hrel
        have h_at : ∀ t : PosReal, (σ.union τ).atTime t = τ.atTime t := by
          intro t
          have hσsub : σ.atTime t ⊆ gridInterface I :=
            TES.atTime_subset_of_mem_over hσ_over t
          have hσint : σ.atTime t ∩ F.interface = σ.atTime t :=
            Set.inter_eq_left.mpr (hσsub.trans hsub)
          have hσle : σ.atTime t ⊆ τ.atTime t := by
            rw [← hσint, (syncRel_iff.mp hrel') t]
            exact Set.inter_subset_left
          simp [Set.union_eq_right.mpr hσle]
        have hη_over : σ.union τ ∈ TES.over F.interface := by
          simpa only [Set.union_eq_right.mpr hsub] using
            TES.union_mem_over hσ_over (F.behavior_subset hτ)
        have hη_F : σ.union τ ∈ F.behavior :=
          (closedUnderSilentInsertion_iff F).mp hclosed τ hτ (σ.union τ) hη_over
            (by simp) h_at
        have hrel_self : syncRel F.interface (gridInterface I)
            (σ.union τ) (gridRestrict I (σ.union τ)) := by
          rw [syncRel_iff]
          intro t
          have h1 : (σ.union τ).atTime t ∩ gridInterface I =
              (gridRestrict I (σ.union τ)).atTime t := by
            simp
          have h2 : (gridRestrict I (σ.union τ)).atTime t ∩ F.interface =
              (gridRestrict I (σ.union τ)).atTime t :=
            Set.inter_eq_left.mpr
              ((TES.atTime_subset_of_mem_over (gridRestrict_mem_over I _) t).trans hsub)
          rw [h1, h2]
        have hunion : σ.union τ = (σ.union τ).union (gridRestrict I (σ.union τ)) := by
          apply TES.ext_dom_atTime
          · simp [gridRestrict_dom]
          · intro t
            simp only [TES.atTime_union, gridRestrict_atTime]
            exact (Set.union_eq_left.mpr Set.inter_subset_left).symm
        exact ⟨σ.union τ, hη_F, gridRestrict I (σ.union τ),
          ⟨σ.union τ, hη_F, rfl⟩, hrel_self, hunion⟩
  exact ⟨hmem, rightDivisible_iff_nonempty_rightQuotients.mpr ⟨gridApprox I F, hmem⟩⟩

/-- Minimality of `G_μ(I) = gridApprox I F` (`eq:grid`, `main.tex:556-562`): any quotient `D` of
`C ⋈ F` by `F` with interface `gridInterface I` that is closed under arbitrary silent-observation
insertion satisfies `G_μ(I) ⊑ D` (and hence `G_μ(I) ≤ D`). -/
theorem gridApprox_refines_of_mem_rightQuotients {I : Set ι} {F D : Component (CPSEvent ι)}
    (hsub : gridInterface I ⊆ F.interface)
    (hDE : D.interface = gridInterface I)
    (hDclosed : ClosedUnderSilentInsertion D)
    (hDquot : D ∈ rightQuotients (syncSig (CPSEvent ι))
      (syncProd (Component.free (gridInterface I)) F) F) :
    (gridApprox I F).Refines D := by
  rw [Component.refines_iff]
  refine ⟨by rw [gridApprox_interface, hDE], ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hprod : syncProd F D = syncProd (Component.free (gridInterface I)) F := by
    rw [syncProd_eq_prod]
    exact mem_rightQuotients_iff.mp hDquot
  have hτ_over : gridRestrict I τ ∈ TES.over (gridInterface I) := gridRestrict_mem_over I τ
  have hτ_free : gridRestrict I τ ∈ (Component.free (gridInterface I)).behavior := by
    rw [Component.free_behavior]; exact hτ_over
  have hrel_g : syncRel (Component.free (gridInterface I)).interface F.interface
      (gridRestrict I τ) τ := by
    rw [syncRel_iff, Component.free_interface]
    intro t
    have h1 : (gridRestrict I τ).atTime t ∩ F.interface = (gridRestrict I τ).atTime t :=
      Set.inter_eq_left.mpr ((TES.atTime_subset_of_mem_over hτ_over t).trans hsub)
    rw [h1, gridRestrict_atTime]
  have hunion_g : τ = (gridRestrict I τ).union τ := by
    apply TES.ext_dom_atTime
    · simp [gridRestrict_dom]
    · intro t
      simp only [TES.atTime_union, gridRestrict_atTime]
      exact (Set.union_eq_right.mpr Set.inter_subset_left).symm
  have hτ_prod : τ ∈ (syncProd F D).behavior := by
    rw [hprod]
    exact mem_syncProd_behavior_iff.mpr
      ⟨gridRestrict I τ, hτ_free, τ, hτ, hrel_g, hunion_g⟩
  obtain ⟨τ', _, σ', hσ', hrel', hEq⟩ := mem_syncProd_behavior_iff.mp hτ_prod
  have hdom : σ'.dom ⊆ (gridRestrict I τ).dom := by
    rw [gridRestrict_dom, hEq, TES.dom_union]
    exact Set.subset_union_right
  have hat : ∀ t : PosReal, (gridRestrict I τ).atTime t = σ'.atTime t := by
    intro t
    have hσ'sub : σ'.atTime t ⊆ gridInterface I :=
      hDE ▸ TES.atTime_subset_of_mem_over (D.behavior_subset hσ') t
    have hσ'int : σ'.atTime t ∩ F.interface = σ'.atTime t :=
      Set.inter_eq_left.mpr (hσ'sub.trans hsub)
    have h1 : τ'.atTime t ∩ gridInterface I = σ'.atTime t := by
      have hrelt := (syncRel_iff.mp hrel') t
      rw [hDE, hσ'int] at hrelt
      exact hrelt
    have hτ'σ' : τ.atTime t = τ'.atTime t ∪ σ'.atTime t := by
      rw [hEq, TES.atTime_union]
    rw [gridRestrict_atTime, hτ'σ', Set.union_inter_distrib_right, h1,
      Set.inter_eq_left.mpr hσ'sub, Set.union_self]
  exact (closedUnderSilentInsertion_iff D).mp hDclosed σ' hσ' (gridRestrict I τ)
    (hDE ▸ hτ_over) hdom hat

/-- Containment minimality of `G_μ(I) = gridApprox I F` (`main.tex:556-562`): under the hypotheses
of `gridApprox_refines_of_mem_rightQuotients`, `G_μ(I) ≤ D`. -/
theorem gridApprox_contained_of_mem_rightQuotients {I : Set ι} {F D : Component (CPSEvent ι)}
    (hsub : gridInterface I ⊆ F.interface)
    (hDE : D.interface = gridInterface I)
    (hDclosed : ClosedUnderSilentInsertion D)
    (hDquot : D ∈ rightQuotients (syncSig (CPSEvent ι))
      (syncProd (Component.free (gridInterface I)) F) F) :
    (gridApprox I F).Contained D :=
  Component.refines_imp_contained
    (gridApprox_refines_of_mem_rightQuotients hsub hDE hDclosed hDquot)

/-- `G_μ(I)` preserves physical non-overlap constraints (`main.tex:549, 565`): if every trace of
`F` enforces `nonOverlappingSquares` at simultaneous positions of distinct objects, so does
`gridApprox I F`. -/
theorem gridApprox_preserves_nonOverlapping {I : Set ι} {F : Component (CPSEvent ι)}
    (hnoOverlap : ∀ τ ∈ F.behavior, ∀ (t : PosReal) (i j : ι) (x y u v : ℝ),
      i ≠ j → CPSEvent.fieldPos i x y ∈ τ.atTime t → CPSEvent.fieldPos j u v ∈ τ.atTime t →
        nonOverlappingSquares x y u v) :
    ∀ σ ∈ (gridApprox I F).behavior, ∀ (t : PosReal) (i j : ι) (x y u v : ℝ),
      i ≠ j → CPSEvent.fieldPos i x y ∈ σ.atTime t → CPSEvent.fieldPos j u v ∈ σ.atTime t →
        nonOverlappingSquares x y u v := by
  rintro _ ⟨τ, hτ, rfl⟩ t i j x y u v hij h1 h2
  rw [gridRestrict_atTime] at h1 h2
  exact hnoOverlap τ hτ t i j x y u v hij h1.1 h2.1

/-- Section 4.1 (`eq:grid`, `main.tex:555-562`): with `C = (E_G(I), TES(E_G(I)))` the free
component over the grid interface, `C ⋈ F` is divisible by `F` under `Σ_sync`, with `C` itself
a quotient of interface `E_G(I)`. -/
theorem gridApproximation_divisible (I : Set ι) (F : Component (CPSEvent ι)) :
    let C := Component.free (gridInterface I)
    C ∈ rightQuotients (syncSig (CPSEvent ι)) (syncProd C F) F ∧
      RightDivisible (Component.prod (syncSig (CPSEvent ι))) (syncProd C F) F := by
  intro C
  have hmem : C ∈ rightQuotients (syncSig (CPSEvent ι)) (syncProd C F) F := by
    rw [mem_rightQuotients_iff, ← syncProd_eq_prod]
    exact syncProd_comm.apply F C
  exact ⟨hmem, rightDivisible_iff_nonempty_rightQuotients.mpr ⟨C, hmem⟩⟩

/-- Non-vacuous witness for Section 4.1 (`eq:grid`, `main.tex:549-566`): a continuous
non-overlapping field `F` over `fieldInterface {1, 2}` whose grid approximation `G = gridApprox`
is a quotient in `(C ⋈ F) /*_{Σ_sync} F`, is strictly contained in `F`, strictly refines the
free grid component `C`, and is minimal among silent-closed quotients. -/
theorem gridApprox_nonvacuous_witness :
    let I : Set ℕ := {1, 2}
    let F : Component (CPSEvent ℕ) :=
      ⟨fieldInterface I,
        { τ ∈ TES.over (fieldInterface I) |
          ∀ (t : PosReal) (i j : ℕ) (x y u v : ℝ), i ≠ j →
            CPSEvent.fieldPos i x y ∈ τ.atTime t →
            CPSEvent.fieldPos j u v ∈ τ.atTime t →
            nonOverlappingSquares x y u v },
        fun _ h => h.1⟩
    let C := Component.free (gridInterface I)
    let G := gridApprox I F
    G ∈ rightQuotients (syncSig (CPSEvent ℕ)) (syncProd C F) F ∧
    G.Contained F ∧ ¬ F.Contained G ∧
    G.Refines C ∧ G ≠ C ∧
    (∀ D ∈ rightQuotients (syncSig (CPSEvent ℕ)) (syncProd C F) F,
      D.interface = gridInterface I → ClosedUnderSilentInsertion D → G.Contained D) := by
  intro I F C G
  have hsub : gridInterface I ⊆ F.interface := gridInterface_subset_fieldInterface I
  have hclosed : ClosedUnderSilentInsertion F := by
    rw [closedUnderSilentInsertion_iff]
    intro τ hτ τ' hτ' _ hat
    refine ⟨hτ', fun t i j x y u v hij h1 h2 => ?_⟩
    rw [hat t] at h1 h2
    exact hτ.2 t i j x y u v hij h1 h2
  have hquot : G ∈ rightQuotients (syncSig (CPSEvent ℕ)) (syncProd C F) F :=
    (gridApprox_mem_rightQuotients hsub hclosed).1
  have hGF : G.Contained F := gridApprox_contained hsub
  have hnotFG : ¬ F.Contained G := by
    intro hle
    have hsubI : F.interface ⊆ G.interface := (Component.contained_iff.mp hle).1
    have hpos : CPSEvent.fieldPos 1 (1 / 2 : ℝ) (1 / 2 : ℝ) ∈ F.interface :=
      Or.inl ⟨1, Or.inl rfl, 1 / 2, 1 / 2, rfl⟩
    rcases hsubI hpos with ⟨i, _, x, y, hEq⟩ | ⟨i, _, vx, vy, hEq⟩
    · injection hEq with _ hx _
      have hx0 : x = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith
      subst hx0
      norm_num at hx
    · cases hEq
  have hGC : G.Refines C := gridApprox_refines_free I F
  have hneGC : G ≠ C := by
    intro hEq
    let σbad : TES (CPSEvent ℕ) :=
      TES.constNat {CPSEvent.fieldPos 1 0 0, CPSEvent.fieldPos 2 0 0}
    have hmemC : σbad ∈ C.behavior := by
      rw [show C = Component.free (gridInterface I) from rfl, Component.free_behavior]
      refine TES.constNat_mem_over ?_
      rintro e (rfl | rfl)
      · exact Or.inl ⟨1, Or.inl rfl, 0, 0, by simp⟩
      · exact Or.inl ⟨2, Or.inr rfl, 0, 0, by simp⟩
    have hmemG : σbad ∈ G.behavior := hEq.symm ▸ hmemC
    have hno : nonOverlappingSquares (0 : ℝ) 0 0 0 := by
      apply gridApprox_preserves_nonOverlapping (F := F) (fun _ h => h.2) σbad hmemG
        ⟨1, zero_lt_one⟩ 1 2 0 0 0 0 (by decide)
      · have hdom : (⟨1, zero_lt_one⟩ : PosReal) ∈ σbad.dom :=
          TES.mem_dom_iff.mpr ⟨0, Subtype.ext (by simp [σbad])⟩
        rw [TES.constNat_atTime_of_mem_dom hdom]
        exact Or.inl rfl
      · have hdom : (⟨1, zero_lt_one⟩ : PosReal) ∈ σbad.dom :=
          TES.mem_dom_iff.mpr ⟨0, Subtype.ext (by simp [σbad])⟩
        rw [TES.constNat_atTime_of_mem_dom hdom]
        exact Or.inr rfl
    rw [nonOverlappingSquares, Set.disjoint_left] at hno
    exact hno (a := ((0 : ℝ), (0 : ℝ)))
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨hquot, hGF, hnotFG, hGC, hneGC, fun D hDquot hDE hDclosed =>
    gridApprox_contained_of_mem_rightQuotients hsub hDE hDclosed hDquot⟩

end GridApproximation

/-! ### Section 4.2: Updates of Components (`main.tex:571-622`) -/

section ComponentUpdates

variable {𝔼 : Type u}

/-- Update operator `pruneUncomposable S R` (`main.tex:606-617`, Section 4.2): retains the
interface `E_R` and only those traces of `R` that are synchronously composable with at least
one trace of `S`. -/
def pruneUncomposable (S R : Component 𝔼) : Component 𝔼 where
  interface := R.interface
  behavior :=
    { σ ∈ R.behavior | ∃ τ ∈ S.behavior, syncRel S.interface R.interface τ σ }
  behavior_subset _ h := R.behavior_subset h.1

@[simp]
theorem pruneUncomposable_interface (S R : Component 𝔼) :
    (pruneUncomposable S R).interface = R.interface := by rfl

theorem pruneUncomposable_behavior (S R : Component 𝔼) :
    (pruneUncomposable S R).behavior =
      { σ ∈ R.behavior | ∃ τ ∈ S.behavior, syncRel S.interface R.interface τ σ } := by
  rfl

theorem mem_pruneUncomposable_behavior_iff {S R : Component 𝔼} {σ : TES 𝔼} :
    σ ∈ (pruneUncomposable S R).behavior ↔
      σ ∈ R.behavior ∧ ∃ τ ∈ S.behavior, syncRel S.interface R.interface τ σ :=
  Iff.rfl

/-- Pruning uncomposable traces yields a refinement (and hence containment subcomponent) of `R`
(`main.tex:615-617`). -/
theorem pruneUncomposable_refines (S R : Component 𝔼) :
    (pruneUncomposable S R).Refines R :=
  Component.refines_iff.mpr ⟨Set.Subset.rfl, fun _ h => h.1⟩

/-- Pruning uncomposable traces preserves the global synchronous product `S ⋈ R`
(`main.tex:607-615`, Equation `eq:star-div`). -/
theorem update_pruning_preserves_syncProd (S R : Component 𝔼) :
    syncProd S (pruneUncomposable S R) = syncProd S R := by
  apply Component.ext
  · simp
  · ext η
    simp only [mem_syncProd_behavior_iff, pruneUncomposable_interface]
    constructor
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, hσ.1, hrel, rfl⟩
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, ⟨hσ, τ, hτ, hrel⟩, hrel, rfl⟩

/-- If `R ∈ S /*_{Σ_sync} S` (as in `eq:star-div`, `main.tex:613`), then `pruneUncomposable S R`
remains a quotient in `S /*_{Σ_sync} S` with the same interface `E_R`, and is strictly smaller
than `R` whenever `R` contains an uncomposable trace `η` (such as blocking trace `η` in
Table 3, `main.tex:582-616`). -/
theorem update_pruning_strict_quotient {S R : Component 𝔼}
    (hR : R ∈ rightQuotients (syncSig 𝔼) S S)
    {η : TES 𝔼} (hηR : η ∈ R.behavior)
    (huncomp : ∀ τ ∈ S.behavior, ¬ syncRel S.interface R.interface τ η) :
    pruneUncomposable S R ∈ rightQuotients (syncSig 𝔼) S S ∧
      (pruneUncomposable S R).Refines R ∧
      (pruneUncomposable S R).Contained R ∧
      pruneUncomposable S R ≠ R := by
  have hSR : syncProd S R = S := by
    rw [syncProd_eq_prod]
    exact mem_rightQuotients_iff.mp hR
  have hquot : pruneUncomposable S R ∈ rightQuotients (syncSig 𝔼) S S := by
    rw [mem_rightQuotients_iff, ← syncProd_eq_prod, update_pruning_preserves_syncProd, hSR]
  have href := pruneUncomposable_refines S R
  refine ⟨hquot, href, Component.refines_imp_contained href, ?_⟩
  intro hEq
  have hmem : η ∈ (pruneUncomposable S R).behavior := hEq.symm ▸ hηR
  obtain ⟨_, τ, hτ, hrel⟩ := hmem
  exact huncomp τ hτ hrel

end ComponentUpdates

/-! ### Section 4.3: Global and Minimalist Sorting Coordinators (`main.tex:624-685`) -/

section SortingCoordination

/-- Global sorting property component `C_sorted(I)` (`main.tex:662`): interface `E` and all TESs
over `E` in which eventually all robots `i ∈ I` simultaneously occupy their sorted grid
positions `(i, 0)`. -/
def sortedComponent (I : Set ℕ) (E : Set (CPSEvent ℕ)) : Component (CPSEvent ℕ) where
  interface := E
  behavior :=
    { σ ∈ TES.over E | ∃ t : PosReal, ∀ i ∈ I, CPSEvent.fieldPos i (i : ℝ) 0 ∈ σ.atTime t }
  behavior_subset _ h := h.1

@[simp]
theorem sortedComponent_interface (I : Set ℕ) (E : Set (CPSEvent ℕ)) :
    (sortedComponent I E).interface = E := by rfl

theorem mem_sortedComponent_behavior_iff {I : Set ℕ} {E : Set (CPSEvent ℕ)}
    {σ : TES (CPSEvent ℕ)} :
    σ ∈ (sortedComponent I E).behavior ↔
      σ ∈ TES.over E ∧ ∃ t : PosReal, ∀ i ∈ I, CPSEvent.fieldPos i (i : ℝ) 0 ∈ σ.atTime t :=
  Iff.rfl

/-- Section 4.3 (`main.tex:665-666`): if `S.interface ⊆ E` and `E` is nonempty, then
`C_sorted(I)` is itself a non-empty conformance coordinator making `S` conform to
`C_sorted(I)` under `⋈`. -/
theorem globalCoordinator_sorted (I : Set ℕ) {E : Set (CPSEvent ℕ)} (hEne : E.Nonempty)
    {S : Component (CPSEvent ℕ)} (hSE : S.interface ⊆ E) :
    sortedComponent I E ∈ rightCoordinators (syncSig (CPSEvent ℕ)) (sortedComponent I E) S ∧
      RightConformant (Component.prod (syncSig (CPSEvent ℕ))) S (sortedComponent I E) := by
  have hne0 : sortedComponent I E ≠ Component.zero (CPSEvent ℕ) := by
    intro h0
    have hEq := congrArg Component.interface h0
    rw [sortedComponent_interface, Component.zero_interface] at hEq
    obtain ⟨e, he⟩ := hEne
    rw [hEq] at he
    exact he
  have href : (Component.prod (syncSig (CPSEvent ℕ)) (sortedComponent I E) S).Refines
      (sortedComponent I E) := by
    rw [← syncProd_eq_prod, Component.refines_iff]
    refine ⟨by simp [Set.union_eq_left.mpr hSE], ?_⟩
    intro η hη
    obtain ⟨σ, hσ, τ, hτ, _, rfl⟩ := mem_syncProd_behavior_iff.mp hη
    refine ⟨?_, ?_⟩
    · have hmem := TES.union_mem_over ((sortedComponent I E).behavior_subset hσ)
        (S.behavior_subset hτ)
      simpa only [sortedComponent_interface, Set.union_eq_left.mpr hSE] using hmem
    · obtain ⟨_, t, ht⟩ := hσ
      refine ⟨t, fun i hi => ?_⟩
      rw [TES.atTime_union]
      exact Or.inl (ht i hi)
  have hmem : sortedComponent I E ∈
      rightCoordinators (syncSig (CPSEvent ℕ)) (sortedComponent I E) S :=
    mem_rightCoordinators_iff.mpr ⟨hne0, href⟩
  exact ⟨hmem, rightConformant_iff_nonempty_rightCoordinators.mpr ⟨sortedComponent I E, hmem⟩⟩

end SortingCoordination

end Papers.arxiv_2207_01048
