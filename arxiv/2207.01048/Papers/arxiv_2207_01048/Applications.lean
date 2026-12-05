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

- `Direction`, `CPSEvent`: cardinal directions and combined robot/field event universe.
- `robotInterface`, `robotComponent`: roaming robot component `R(i, T, P)`
  (`main.tex:120-150`, Example 1).
- `fieldInterface`, `gridInterface`, `nonOverlappingSquares`: field and discrete grid
  interfaces and physical non-overlap constraint (`main.tex:157-174, 553`, Example 2).
- `fieldRobotRel`, `fieldRobotSig`: field-robot interaction signature `Σ_RF = (R_RF, ∪)`
  (`main.tex:293-306`, Example 5).
- `pruneUncomposable`: update operator removing uncomposable traces from a component while
  preserving global synchronous composition (`main.tex:571-622`, Section 4.2).
- `sortedComponent`: global sorting property component `C_sorted(I)` (`main.tex:662`).

## Main results

- `fieldRobotProd_comm`: commutativity of `×_{Σ_RF}` (`main.tex:537`).
- `gridApproximation_divisible`: divisibility backing the grid approximation `G_μ(I)`
  (`main.tex:556-562`, Section 4.1).
- `update_pruning_preserves_syncProd`, `update_pruning_refines`,
  `update_pruning_strict_of_uncomposable`: soundness and strictness of division-based updates
  (`main.tex:606-621`, Section 4.2).
- `globalCoordinator_sorted`: soundness of the global sorting coordinator `C_sorted(I)`
  (`main.tex:661-668`, Section 4.3).
- `no_single_robot_sorting_coordinator`, `minimalist_coordinator_conforms`: impossibility of
  single-robot-interface sorting coordination and soundness of the minimalist coordinator `C₁₂`
  over `E_R(1) ∪ {N(2)}` (`main.tex:670-684`, Section 4.3).
-/

public section

namespace Papers.arxiv_2207_01048

universe u

/-! ### Robot and field event universe (Examples 1, 2, 5; `main.tex:120-174, 293-306`) -/

/-- Cardinal directions for roaming robots (`main.tex:35-38, 128`). -/
inductive Direction : Type
  /-- South (`S`). -/
  | south
  /-- West (`W`). -/
  | west
  /-- North (`N`). -/
  | north
  /-- East (`E`). -/
  | east
  deriving DecidableEq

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

/-- Robot component `R(i, T, P) = (E_R(i, P), L_R(T))` whose observations occur at multiples of
period `T ∈ ℝ₊` (`main.tex:127-130`, Example 1). -/
def robotComponent (i : ι) (T : PosReal) (P : ℝ) : Component (CPSEvent ι) where
  interface := robotInterface i P
  behavior :=
    { σ | σ ∈ TES.over (robotInterface i P) ∧
          ∀ k : ℕ, ∃ m : ℕ, (σ.time k : ℝ) = (m : ℝ) * T.1 }
  behavior_subset _ h := h.1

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

/-- Interface `E_G(I) ⊆ E_F(I)` of the discrete grid component restricting object positions to
natural-number coordinates (`main.tex:553`, Section 4.1). -/
def gridInterface (I : Set ι) : Set (CPSEvent ι) :=
  { e | (∃ i ∈ I, ∃ x y : ℕ, e = CPSEvent.fieldPos i (x : ℝ) (y : ℝ)) ∨
        (∃ i ∈ I, ∃ vx vy : ℝ, e = CPSEvent.fieldMove i vx vy) }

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
  (∀ (t : PosReal) (i : ι) (d : Direction) (p : ℝ),
    CPSEvent.robotMove i d p ∈ τ.atTime t ↔
      CPSEvent.fieldMove i (vel d p).1 (vel d p).2 ∈ σ.atTime t)

/-- Symmetric field–robot composability relation `R_RF` (`main.tex:300-302`, Example 5). -/
def fieldRobotRel (vel : Direction → ℝ → ℝ × ℝ)
    (_E₁ _E₂ : Set (CPSEvent ι)) (τ σ : TES (CPSEvent ι)) : Prop :=
  fieldRobotMatch vel τ σ ∨ fieldRobotMatch vel σ τ

/-- Field–robot interaction signature `Σ_RF = (R_RF, ∪)` (`main.tex:300-304`, Example 5). -/
noncomputable def fieldRobotSig (ι : Type u) (vel : Direction → ℝ → ℝ × ℝ) :
    InteractionSignature (CPSEvent ι) where
  rel := fieldRobotRel vel
  comp := TES.union
  comp_over hσ hτ _ := TES.union_mem_over hσ hτ

/-- Commutativity of the field–robot product `×_{Σ_RF}` (`main.tex:537`). -/
theorem fieldRobotProd_comm (ι : Type u) (vel : Direction → ℝ → ℝ × ℝ) :
    IsCommutativeProd (Component.prod (fieldRobotSig ι vel)) := by
  rw [isCommutativeProd_iff]
  intro A B
  apply Component.ext
  · simp [Set.union_comm]
  · ext η
    simp only [Component.mem_prod_behavior_iff, fieldRobotSig]
    constructor
    · rintro ⟨σ, hσ, τ, hτ, hrel, rfl⟩
      exact ⟨τ, hτ, σ, hσ, hrel.symm, TES.union_comm σ τ⟩
    · rintro ⟨τ, hτ, σ, hσ, hrel, rfl⟩
      exact ⟨σ, hσ, τ, hτ, hrel.symm, TES.union_comm τ σ⟩

end RobotAndField

/-! ### Section 4.1: Approximation of the Field as a Grid (`main.tex:546-569`) -/

section GridApproximation

variable {ι : Type u}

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

/-! #### Concrete 3-robot scheduling model for minimalist coordination (`main.tex:670-684`) -/

/-- Robot 1 move-north event `N(1)` with unit power. -/
private def evN1 : CPSEvent ℕ := CPSEvent.robotMove 1 Direction.north 1

/-- Robot 2 move-north event `N(2)` with unit power. -/
private def evN2 : CPSEvent ℕ := CPSEvent.robotMove 2 Direction.north 1

/-- Interface of the 3-robot sorting system `E_R(1, 1) ∪ {N(2)} ∪ {(i, 0)_i | i ∈ {1,2,3}}`. -/
def sortingSystemInterface : Set (CPSEvent ℕ) :=
  robotInterface 1 1 ∪ {evN2} ∪
    {CPSEvent.fieldPos 1 1 0, CPSEvent.fieldPos 2 2 0, CPSEvent.fieldPos 3 3 0}

/-- Single-robot-1 trace firing `N(1)` at timestamp `t₁ = n₁ + 1` and silent elsewhere. -/
private def schedTrace (n₁ n₂ : ℕ) : TES (CPSEvent ℕ) :=
  TES.periodic
    (fun k =>
      (if k = n₁ then {evN1} else ∅) ∪
      (if k = n₂ then {evN2} else ∅) ∪
      (if n₂ < n₁ ∧ k = n₁ + 1 then
        {CPSEvent.fieldPos 1 1 0, CPSEvent.fieldPos 2 2 0, CPSEvent.fieldPos 3 3 0}
       else ∅))
    ⟨1, zero_lt_one⟩

private theorem schedTrace_mem_over (n₁ n₂ : ℕ) :
    schedTrace n₁ n₂ ∈ TES.over sortingSystemInterface := by
  rw [TES.mem_over_iff]
  intro k e he
  simp only [schedTrace, TES.periodic_obs, Set.mem_union] at he
  rcases he with (h1 | h2) | h3
  · split_ifs at h1
    · rcases h1 with rfl
      exact Or.inl (Or.inl (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩))
    · exact False.elim h1
  · split_ifs at h2
    · rcases h2 with rfl
      exact Or.inl (Or.inr rfl)
    · exact False.elim h2
  · split_ifs at h3
    · exact Or.inr h3
    · exact False.elim h3

/-- The 3-robot grid system `S_sort` (`main.tex:631-681`, Table 4): for every choice of step
indices `n₁, n₂ : ℕ` for `N(1)` and `N(2)`, robots successfully reach sorted positions
`(1, 0), (2, 0), (3, 0)` iff `N(2)` precedes `N(1)` (`n₂ < n₁`). -/
def sortingSystem : Component (CPSEvent ℕ) where
  interface := sortingSystemInterface
  behavior := { σ | ∃ n₁ n₂ : ℕ, σ = schedTrace n₁ n₂ }
  behavior_subset := by
    rintro σ ⟨n₁, n₂, rfl⟩
    exact schedTrace_mem_over n₁ n₂

/-- Minimalist coordinator `C₁₂` over `E_R(1, 1) ∪ {N(2)}` (`main.tex:679-681`): allows only
traces over `E_R(1, 1) ∪ {N(2)}` in which every `N(1)` observation occurs strictly after an
`N(2)` observation. -/
def minimalistCoordinator : Component (CPSEvent ℕ) where
  interface := robotInterface 1 1 ∪ {evN2}
  behavior :=
    { σ ∈ TES.over (robotInterface 1 1 ∪ {evN2}) |
      ∀ t₁ : PosReal, evN1 ∈ σ.atTime t₁ → ∃ t₂ : PosReal, t₂ < t₁ ∧ evN2 ∈ σ.atTime t₂ }
  behavior_subset _ h := h.1

private theorem evN2_not_mem_robotInterface1 : evN2 ∉ robotInterface 1 1 := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> cases h

private theorem fieldPos_not_mem_robotInterface1 (i : ℕ) (x y : ℝ) :
    CPSEvent.fieldPos i x y ∉ robotInterface 1 1 := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> cases h

private theorem fieldPos_ne_evN2 (i : ℕ) (x y : ℝ) : CPSEvent.fieldPos i x y ≠ evN2 := by
  intro h; cases h

private theorem evN1_ne_evN2 : evN1 ≠ evN2 := by
  intro h; cases h

private theorem schedTrace_atTime_nat (n₁ n₂ k : ℕ) :
    (schedTrace n₁ n₂).atTime (TES.natMulPos k ⟨1, zero_lt_one⟩) =
      (if k = n₁ then {evN1} else ∅) ∪
      (if k = n₂ then {evN2} else ∅) ∪
      (if n₂ < n₁ ∧ k = n₁ + 1 then
        {CPSEvent.fieldPos 1 1 0, CPSEvent.fieldPos 2 2 0, CPSEvent.fieldPos 3 3 0}
       else ∅) := by
  have htime : (schedTrace n₁ n₂).time k = TES.natMulPos k ⟨1, zero_lt_one⟩ :=
    TES.periodic_time _ _ k
  rw [← htime, TES.atTime_time]
  exact TES.periodic_obs _ _ k

private theorem schedTrace_atTime_inter_robot1 (n₁ n₂ : ℕ) (t : PosReal) :
    (schedTrace n₁ n₂).atTime t ∩ robotInterface 1 1 =
      if t = TES.natMulPos n₁ ⟨1, zero_lt_one⟩ then {evN1} else ∅ := by
  by_cases ht : t ∈ (schedTrace n₁ n₂).dom
  · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
    have htk : (schedTrace n₁ n₂).time k = TES.natMulPos k ⟨1, zero_lt_one⟩ :=
      TES.periodic_time _ _ k
    rw [htk, schedTrace_atTime_nat]
    by_cases hkn : k = n₁
    · subst hkn
      simp only [↓reduceIte]
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(h1 | h2) | h3, heR⟩
        · exact h1
        · split_ifs at h2
          · exact absurd (h2 ▸ heR) evN2_not_mem_robotInterface1
          · exact False.elim h2
        · split_ifs at h3
          · rcases h3 with rfl | rfl | rfl <;>
              exact absurd heR (fieldPos_not_mem_robotInterface1 _ _ _)
          · exact False.elim h3
      · rintro rfl
        exact ⟨Or.inl (Or.inl rfl),
          Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩⟩
    · have hne : TES.natMulPos k ⟨1, zero_lt_one⟩ ≠ TES.natMulPos n₁ ⟨1, zero_lt_one⟩ :=
        fun hEq => hkn (TES.natMulPos_injective ⟨1, zero_lt_one⟩ hEq)
      simp only [hkn, hne, ↓reduceIte, Set.empty_union]
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
      rintro (h2 | h3) heR
      · split_ifs at h2
        · exact evN2_not_mem_robotInterface1 (h2 ▸ heR)
        · exact h2
      · split_ifs at h3
        · rcases h3 with rfl | rfl | rfl <;>
            exact fieldPos_not_mem_robotInterface1 _ _ _ heR
        · exact h3
  · have hne : t ≠ TES.natMulPos n₁ ⟨1, zero_lt_one⟩ := by
      rintro rfl
      exact ht (TES.mem_dom_iff.mpr ⟨n₁, TES.periodic_time _ _ n₁⟩)
    simp only [TES.atTime_of_not_mem_dom ht, Set.empty_inter, hne, ↓reduceIte]

/-- Section 4.3 (`main.tex:672-677`): no coordinator `C` restricted to `robotInterface 1 1`
(which cannot observe `N(2)`) can force every composed behavior of `sortingSystem ⋈ C` to
conform to `sortedComponent {1, 2, 3} sortingSystemInterface` while admitting at least one
`N(1)` trace from `sortingSystem`. -/
theorem no_single_robot_sorting_coordinator (C : Component (CPSEvent ℕ))
    (hCE : C.interface = robotInterface 1 1)
    (hnonempty : (syncProd sortingSystem C).behavior.Nonempty) :
    ¬ (syncProd sortingSystem C).Refines
      (sortedComponent {1, 2, 3} sortingSystemInterface) := by
  intro href
  obtain ⟨η, hη⟩ := hnonempty
  obtain ⟨σ, ⟨n₁, n₂, rfl⟩, τ, hτC, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  -- Construct a delayed trace `σ_bad = schedTrace n₁ (n₁ + 1)` where `N(2)` happens AFTER `N(1)`
  let σBad : TES (CPSEvent ℕ) := schedTrace n₁ (n₁ + 1)
  have hσBad : σBad ∈ sortingSystem.behavior := ⟨n₁, n₁ + 1, rfl⟩
  have hrelBad : syncRel sortingSystem.interface C.interface σBad τ := by
    rw [syncRel_iff]
    intro t
    have ht0 := (syncRel_iff.mp hrel) t
    change σBad.atTime t ∩ C.interface = τ.atTime t ∩ sortingSystem.interface
    rw [← ht0, hCE]
    change (schedTrace n₁ (n₁ + 1)).atTime t ∩ robotInterface 1 1 =
      (schedTrace n₁ n₂).atTime t ∩ robotInterface 1 1
    rw [schedTrace_atTime_inter_robot1, schedTrace_atTime_inter_robot1]
  have hbadMem : σBad.union τ ∈ (syncProd sortingSystem C).behavior :=
    mem_syncProd_behavior_iff.mpr ⟨σBad, hσBad, τ, hτC, hrelBad, rfl⟩
  have hsorted := (Component.refines_iff.mp href).2 hbadMem
  obtain ⟨_, t, ht⟩ := hsorted
  have hfp1 : CPSEvent.fieldPos 1 1 0 ∈ (σBad.union τ).atTime t := by
    simpa using ht 1 (Or.inl rfl)
  rw [TES.atTime_union] at hfp1
  rcases hfp1 with hσ1 | hτ1
  · by_cases hdom : t ∈ σBad.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp hdom
      have htk : σBad.time k = TES.natMulPos k ⟨1, zero_lt_one⟩ := TES.periodic_time _ _ k
      rw [htk] at hσ1
      simp only [σBad, schedTrace_atTime_nat] at hσ1
      have hnotlt : ¬ (n₁ + 1 < n₁ ∧ k = n₁ + 1) := by omega
      simp only [hnotlt, ↓reduceIte, Set.union_empty, Set.mem_union] at hσ1
      rcases hσ1 with h1 | h2
      · split_ifs at h1
        · cases h1
        · exact h1
      · split_ifs at h2
        · cases h2
        · exact h2
    · rw [TES.atTime_of_not_mem_dom hdom] at hσ1
      exact hσ1
  · have hsub := TES.atTime_subset_of_mem_over (C.behavior_subset hτC) t hτ1
    rw [hCE] at hsub
    exact fieldPos_not_mem_robotInterface1 1 1 0 hsub

/-- Section 4.3 (`main.tex:679-683`): the minimalist coordinator `minimalistCoordinator` over
`E_R(1, 1) ∪ {N(2)}` (strictly smaller than `sortingSystemInterface`) is a valid non-empty
conformance coordinator making `sortingSystem` conform to `sortedComponent {1, 2, 3}`. -/
theorem minimalist_coordinator_conforms :
    minimalistCoordinator.interface ⊂ sortingSystemInterface ∧
    minimalistCoordinator ∈ rightCoordinators (syncSig (CPSEvent ℕ))
      (sortedComponent {1, 2, 3} sortingSystemInterface) sortingSystem ∧
    (syncProd sortingSystem minimalistCoordinator).behavior.Nonempty := by
  have hsub : minimalistCoordinator.interface ⊆ sortingSystemInterface :=
    Set.subset_union_left
  have hstrict : minimalistCoordinator.interface ⊂ sortingSystemInterface := by
    refine ⟨hsub, fun hrev => ?_⟩
    have hfp : CPSEvent.fieldPos 1 1 0 ∈ minimalistCoordinator.interface :=
      hrev (Or.inr (Or.inl rfl))
    rcases hfp with h1 | h2
    · exact fieldPos_not_mem_robotInterface1 1 1 0 h1
    · exact fieldPos_ne_evN2 1 1 0 h2
  have hne0 : minimalistCoordinator ≠ Component.zero (CPSEvent ℕ) := by
    intro h0
    have hEq := congrArg Component.interface h0
    rw [Component.zero_interface] at hEq
    have hmem : evN2 ∈ (∅ : Set (CPSEvent ℕ)) := hEq ▸ Or.inr rfl
    exact hmem
  have href : (Component.prod (syncSig (CPSEvent ℕ)) minimalistCoordinator sortingSystem).Refines
      (sortedComponent {1, 2, 3} sortingSystemInterface) := by
    rw [← syncProd_eq_prod, Component.refines_iff]
    refine ⟨by
      rw [syncProd_interface, sortedComponent_interface]
      exact Set.union_subset hsub Set.Subset.rfl, ?_⟩
    intro η hη
    obtain ⟨τ, hτ, σ, ⟨n₁, n₂, rfl⟩, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
    refine ⟨?_, ?_⟩
    · have hmem := TES.union_mem_over (minimalistCoordinator.behavior_subset hτ)
        (schedTrace_mem_over n₁ n₂)
      simpa only [Set.union_eq_right.mpr hsub] using hmem
    · -- Show `n₂ < n₁` from `τ` synchronizing with `schedTrace n₁ n₂`
      let t₁ := TES.natMulPos n₁ ⟨1, zero_lt_one⟩
      have hev1_σ : evN1 ∈ (schedTrace n₁ n₂).atTime t₁ := by
        rw [schedTrace_atTime_nat]
        simp
      have hev1_τ : evN1 ∈ τ.atTime t₁ := by
        have hrel1 := (syncRel_iff.mp hrel) t₁
        have hmem : evN1 ∈ (schedTrace n₁ n₂).atTime t₁ ∩ minimalistCoordinator.interface :=
          ⟨hev1_σ, Or.inl (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩)⟩
        rw [← hrel1] at hmem
        exact hmem.1
      obtain ⟨t₂, ht₂lt, hev2_τ⟩ := hτ.2 t₁ hev1_τ
      have hev2_σ : evN2 ∈ (schedTrace n₁ n₂).atTime t₂ := by
        have hrel2 := (syncRel_iff.mp hrel) t₂
        have hmem : evN2 ∈ τ.atTime t₂ ∩ sortingSystem.interface :=
          ⟨hev2_τ, Or.inl (Or.inr rfl)⟩
        rw [hrel2] at hmem
        exact hmem.1
      have ht₂dom : t₂ ∈ (schedTrace n₁ n₂).dom := by
        by_contra hnot
        rw [TES.atTime_of_not_mem_dom hnot] at hev2_σ
        exact hev2_σ
      obtain ⟨k₂, hk₂⟩ := TES.mem_dom_iff.mp ht₂dom
      have htk₂ : (schedTrace n₁ n₂).time k₂ = TES.natMulPos k₂ ⟨1, zero_lt_one⟩ :=
        TES.periodic_time _ _ k₂
      have ht₂eq : t₂ = TES.natMulPos k₂ ⟨1, zero_lt_one⟩ := hk₂.symm.trans htk₂
      rw [ht₂eq, schedTrace_atTime_nat] at hev2_σ
      have hk₂eq : k₂ = n₂ := by
        rcases hev2_σ with (h1 | h2) | h3
        · split_ifs at h1
          · exact absurd h1.symm evN1_ne_evN2
          · exact False.elim h1
        · by_cases hEq : k₂ = n₂
          · exact hEq
          · simp only [hEq, ↓reduceIte] at h2
            exact False.elim h2
        · split_ifs at h3
          · rcases h3 with h | h | h <;> exact absurd h.symm (fieldPos_ne_evN2 _ _ _)
          · exact False.elim h3
      have hn2lt : n₂ < n₁ := by
        rw [ht₂eq, hk₂eq] at ht₂lt
        exact TES.natMulPos_lt_iff.mp ht₂lt
      refine ⟨TES.natMulPos (n₁ + 1) ⟨1, zero_lt_one⟩, fun i hi => ?_⟩
      rw [TES.atTime_union]
      right
      rw [schedTrace_atTime_nat]
      have hcond : n₂ < n₁ ∧ n₁ + 1 = n₁ + 1 := ⟨hn2lt, rfl⟩
      simp only [hcond, and_self, ↓reduceIte, Set.mem_union]
      right
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
  -- Non-vacuity: the composed system `sortingSystem ⋈ minimalistCoordinator` has a valid trace
  let σGood : TES (CPSEvent ℕ) := schedTrace 1 0
  let τGood : TES (CPSEvent ℕ) :=
    TES.periodic (fun k => (if k = 1 then {evN1} else ∅) ∪ (if k = 0 then {evN2} else ∅))
      ⟨1, zero_lt_one⟩
  have hτGood_over : τGood ∈ TES.over minimalistCoordinator.interface := by
    rw [TES.mem_over_iff]
    intro k e he
    simp only [τGood, TES.periodic_obs, Set.mem_union] at he
    rcases he with h1 | h2
    · split_ifs at h1
      · rcases h1 with rfl
        exact Or.inl (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩)
      · exact False.elim h1
    · split_ifs at h2
      · rcases h2 with rfl
        exact Or.inr rfl
      · exact False.elim h2
  have hτGood_mem : τGood ∈ minimalistCoordinator.behavior := by
    refine ⟨hτGood_over, fun t₁ ht₁ => ?_⟩
    have ht₁dom : t₁ ∈ τGood.dom := by
      by_contra hnot
      rw [TES.atTime_of_not_mem_dom hnot] at ht₁
      exact ht₁
    obtain ⟨k₁, hk₁⟩ := TES.mem_dom_iff.mp ht₁dom
    have htk₁ : τGood.time k₁ = TES.natMulPos k₁ ⟨1, zero_lt_one⟩ := TES.periodic_time _ _ k₁
    have ht₁eq : t₁ = TES.natMulPos k₁ ⟨1, zero_lt_one⟩ := hk₁.symm.trans htk₁
    rw [← hk₁, TES.atTime_time] at ht₁
    simp only [τGood, TES.periodic_obs, Set.mem_union] at ht₁
    have hk₁eq : k₁ = 1 := by
      rcases ht₁ with h1 | h2
      · by_cases hEq : k₁ = 1
        · exact hEq
        · simp only [hEq, ↓reduceIte] at h1; exact False.elim h1
      · split_ifs at h2
        · exact absurd h2 evN1_ne_evN2
        · exact False.elim h2
    refine ⟨TES.natMulPos 0 ⟨1, zero_lt_one⟩, ?_, ?_⟩
    · rw [ht₁eq, hk₁eq]
      exact TES.natMulPos_lt_iff.mpr Nat.zero_lt_one
    · have h0 : τGood.time 0 = TES.natMulPos 0 ⟨1, zero_lt_one⟩ := TES.periodic_time _ _ 0
      rw [← h0, TES.atTime_time]
      simp [τGood]
  have hrelGood : syncRel sortingSystem.interface minimalistCoordinator.interface σGood τGood := by
    rw [syncRel_iff]
    intro t
    by_cases ht : t ∈ σGood.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk1 : σGood.time k = TES.natMulPos k ⟨1, zero_lt_one⟩ := TES.periodic_time _ _ k
      have htk2 : τGood.time k = TES.natMulPos k ⟨1, zero_lt_one⟩ := TES.periodic_time _ _ k
      rw [TES.atTime_time, htk1, ← htk2, TES.atTime_time]
      ext e
      simp only [σGood, τGood, schedTrace, TES.periodic_obs, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨(h1 | h2) | h3, heM⟩
        · exact ⟨Or.inl h1, hsub heM⟩
        · exact ⟨Or.inr h2, hsub heM⟩
        · exfalso
          split_ifs at h3
          · rcases h3 with rfl | rfl | rfl <;>
              · rcases heM with hR | hN2
                · exact fieldPos_not_mem_robotInterface1 _ _ _ hR
                · exact fieldPos_ne_evN2 _ _ _ hN2
          · exact h3
      · rintro ⟨h1 | h2, _⟩
        · refine ⟨Or.inl (Or.inl h1), ?_⟩
          split_ifs at h1
          · rcases h1 with rfl
            exact Or.inl (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩)
          · exact False.elim h1
        · refine ⟨Or.inl (Or.inr h2), ?_⟩
          split_ifs at h2
          · rcases h2 with rfl
            exact Or.inr rfl
          · exact False.elim h2
    · have ht2 : t ∉ τGood.dom := by
        intro h
        obtain ⟨k, hk⟩ := TES.mem_dom_iff.mp h
        have htk : τGood.time k = σGood.time k :=
          (TES.periodic_time _ _ k).trans (TES.periodic_time _ _ k).symm
        exact ht (TES.mem_dom_iff.mpr ⟨k, htk.symm.trans hk⟩)
      rw [TES.atTime_of_not_mem_dom ht, TES.atTime_of_not_mem_dom ht2,
        Set.empty_inter, Set.empty_inter]
  exact ⟨hstrict, mem_rightCoordinators_iff.mpr ⟨hne0, href⟩,
    ⟨σGood.union τGood,
      mem_syncProd_behavior_iff.mpr ⟨σGood, ⟨1, 0, rfl⟩, τGood, hτGood_mem, hrelGood, rfl⟩⟩⟩

end SortingCoordination

end Papers.arxiv_2207_01048
