module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Model

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Best-Response Updates and Modified Synchronous Dynamics

This module formalizes Section 8 of `arXiv:2202.00223`:
the synchronous best-response map $\bm{\beta} : \mathcal{X} \to \mathcal{X}$, its fixed-point
relationship to asynchronous equilibria, and the simplified synchronous dynamics
$\hat{\bm{\beta}} : \mathcal{X} \to \mathcal{X}$ together with the one-dimensional recursion
$A(t + 1) = F(A(t))$ (`\eqref{eq_synchronousDynamics}`).

## Main declarations

* `Papers.arxiv_2202_00223.syncAnti`, `Papers.arxiv_2202_00223.syncCoord`,
  `Papers.arxiv_2202_00223.syncStep`: the synchronous best-response map $\bm{\beta}$, with
  trichotomy and best-response equivalence lemmas for all branches.
* `Papers.arxiv_2202_00223.IsSyncTrajectory`,
  `Papers.arxiv_2202_00223.IsSyncEquilibrium`: synchronous trajectories and fixed points.
* `Papers.arxiv_2202_00223.isEquilibrium_implies_isSyncEquilibrium`,
  `Papers.arxiv_2202_00223.isSyncEquilibrium_iff_isEquilibrium_of`,
  `Papers.arxiv_2202_00223.syncEquilibrium_not_asyncEquilibrium_counterexample`: exact
  relationship between asynchronous and synchronous equilibria, including the half-split
  coordinator counterexample at $A(\mathbf{x}) = \lceil \tau'_j \rceil$.
* `Papers.arxiv_2202_00223.syncModAnti`, `Papers.arxiv_2202_00223.syncModCoord`,
  `Papers.arxiv_2202_00223.syncModStep`: the modified synchronous map $\hat{\bm{\beta}}$.
* `Papers.arxiv_2202_00223.syncModAntiCount`,
  `Papers.arxiv_2202_00223.syncModCoordCount`, `Papers.arxiv_2202_00223.syncModNextA`,
  `Papers.arxiv_2202_00223.eq_synchronousDynamics`,
  `Papers.arxiv_2202_00223.syncModTrajA`: the functions $F^a$, $F^c$, $F = F^c + F^a$,
  monotonicity/antitonicity, and reduction to $A(t + 1) = F(A(t))$.

## Source correspondence

* Section 8, map $\bm{\beta}$: `syncStep`.
* Section 8, simplified map $\hat{\bm{\beta}}$ and eq. `\eqref{eq_synchronousDynamics}`:
  `syncModStep`, `syncModNextA`, `eq_synchronousDynamics`.

## Formalization Notes

* Section 8 (line 2317 of `main.tex`, `arXiv:2202.00223`) states that the equilibria of the
  synchronous and asynchronous dynamics are the same. Every asynchronous equilibrium is indeed
  a fixed point of $\bm{\beta}$ (`isEquilibrium_implies_isSyncEquilibrium`), and the converse
  holds whenever no coordinator type $j$ has $A(\mathbf{x}) = \lceil \tau'_j \rceil$ with
  $2 x'_j = n'_j$ (`isSyncEquilibrium_iff_isEquilibrium_of`). However, when a coordinator type
  $j$ has even size $n'_j = 2k$ split equally between $\mathtt{A}$ and $\mathtt{B}$
  ($x'_j = k$) at $A(\mathbf{x}) = \lceil \tau'_j \rceil$, all type-$j$ agents switch in
  opposite directions simultaneously, leaving the population state $\mathbf{x}$ fixed under
  $\bm{\beta}$ even though every type-$j$ agent is dissatisfied under asynchronous updates
  (`syncEquilibrium_not_asyncEquilibrium_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

/-! ### Branch Trichotomies for Synchronous Best-Response Updates -/

section Trichotomy

private lemma real_add_one_lt_int_iff_floor_add_one_lt (a : ℤ) (τ : ℝ) :
    τ + 1 < (a : ℝ) ↔ ⌊τ⌋ + 1 < a := by
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hsub : a - 1 ≤ ⌊τ⌋ := by omega
    have hsubR : ((a - 1 : ℤ) : ℝ) ≤ (⌊τ⌋ : ℝ) := by exact_mod_cast hsub
    have hfl : (⌊τ⌋ : ℝ) ≤ τ := Int.floor_le τ
    push_cast at hsubR
    linarith
  · intro hlt
    have hle : ⌊τ⌋ + 2 ≤ a := by omega
    have hleR : ((⌊τ⌋ + 2 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
    have hfl : τ < (⌊τ⌋ : ℝ) + 1 := Int.lt_floor_add_one τ
    push_cast at hleR
    linarith

private lemma int_anti_branches_trichotomy (a : ℤ) (τ : ℝ) :
    ((a : ℝ) ≤ τ ∧ a ≠ ⌊τ⌋ + 1 ∧ ¬ (τ + 1 < (a : ℝ))) ∨
    (¬ ((a : ℝ) ≤ τ) ∧ a = ⌊τ⌋ + 1 ∧ ¬ (τ + 1 < (a : ℝ))) ∨
    (¬ ((a : ℝ) ≤ τ) ∧ a ≠ ⌊τ⌋ + 1 ∧ τ + 1 < (a : ℝ)) := by
  have h1 : (a : ℝ) ≤ τ ↔ a ≤ ⌊τ⌋ := Int.le_floor.symm
  have h2 := real_add_one_lt_int_iff_floor_add_one_lt a τ
  rcases lt_trichotomy a (⌊τ⌋ + 1) with hlt | heq | hgt
  · left
    exact ⟨h1.mpr (by omega), by omega, fun h ↦ absurd (h2.mp h) (by omega)⟩
  · right; left
    exact ⟨fun h ↦ absurd (h1.mp h) (by omega), heq, fun h ↦ absurd (h2.mp h) (by omega)⟩
  · right; right
    exact ⟨fun h ↦ absurd (h1.mp h) (by omega), by omega, h2.mpr hgt⟩

private lemma int_lt_real_iff_lt_ceil (a : ℤ) (τ : ℝ) : (a : ℝ) < τ ↔ a < ⌈τ⌉ := by
  rw [← not_le, ← not_le]
  exact not_congr Int.ceil_le.symm

private lemma real_add_one_le_int_iff_ceil_lt (a : ℤ) (τ : ℝ) :
    τ + 1 ≤ (a : ℝ) ↔ ⌈τ⌉ < a := by
  constructor
  · intro hle
    have hle' : τ ≤ ((a - 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hcl : ⌈τ⌉ ≤ a - 1 := Int.ceil_le.mpr hle'
    omega
  · intro hlt
    have hle : ⌈τ⌉ + 1 ≤ a := by omega
    have hleR : ((⌈τ⌉ + 1 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
    have hcl : τ ≤ (⌈τ⌉ : ℝ) := Int.le_ceil τ
    push_cast at hleR
    linarith

private lemma int_coord_branches_trichotomy (a : ℤ) (τ : ℝ) :
    (τ + 1 ≤ (a : ℝ) ∧ a ≠ ⌈τ⌉ ∧ ¬ ((a : ℝ) < τ)) ∨
    (¬ (τ + 1 ≤ (a : ℝ)) ∧ a = ⌈τ⌉ ∧ ¬ ((a : ℝ) < τ)) ∨
    (¬ (τ + 1 ≤ (a : ℝ)) ∧ a ≠ ⌈τ⌉ ∧ (a : ℝ) < τ) := by
  have h1 := int_lt_real_iff_lt_ceil a τ
  have h2 := real_add_one_le_int_iff_ceil_lt a τ
  rcases lt_trichotomy a ⌈τ⌉ with hlt | heq | hgt
  · right; right
    exact ⟨fun h ↦ absurd (h2.mp h) (by omega), by omega, h1.mpr hlt⟩
  · right; left
    exact ⟨fun h ↦ absurd (h2.mp h) (by omega), heq, fun h ↦ absurd (h1.mp h) (by omega)⟩
  · left
    exact ⟨h2.mpr hgt, by omega, fun h ↦ absurd (h1.mp h) (by omega)⟩

end Trichotomy

/-! ### Synchronous Best-Response Map $\bm{\beta}$ -/

section SyncBestResponse

variable {P : Population}

/-- Synchronous best-response count for anticoordinator type `i` at state `x`. -/
noncomputable def syncAnti (i : Fin P.b) (x : State P) : ℕ :=
  if (x.numA : ℝ) ≤ P.tauAnti i then P.nAnti i
  else if (x.numA : ℤ) = ⌊P.tauAnti i⌋ + 1 then x.xAnti i
  else 0

/-- Synchronous best-response count for coordinator type `j` at state `x`. -/
noncomputable def syncCoord (j : Fin P.b') (x : State P) : ℕ :=
  if P.tauCoord j + 1 ≤ (x.numA : ℝ) then P.nCoord j
  else if (x.numA : ℤ) = ⌈P.tauCoord j⌉ then P.nCoord j - x.xCoord j
  else 0

theorem syncAnti_le (i : Fin P.b) (x : State P) : syncAnti i x ≤ P.nAnti i := by
  rw [syncAnti]
  split_ifs
  · exact le_rfl
  · exact x.hxAnti i
  · exact Nat.zero_le _

theorem syncCoord_le (j : Fin P.b') (x : State P) : syncCoord j x ≤ P.nCoord j := by
  rw [syncCoord]
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

/-- The three cases defining `syncAnti` are mutually exclusive and exhaustive. -/
theorem syncAnti_trichotomy (i : Fin P.b) (x : State P) :
    ((x.numA : ℝ) ≤ P.tauAnti i ∧ (x.numA : ℤ) ≠ ⌊P.tauAnti i⌋ + 1 ∧
      ¬ (P.tauAnti i + 1 < (x.numA : ℝ))) ∨
    (¬ ((x.numA : ℝ) ≤ P.tauAnti i) ∧ (x.numA : ℤ) = ⌊P.tauAnti i⌋ + 1 ∧
      ¬ (P.tauAnti i + 1 < (x.numA : ℝ))) ∨
    (¬ ((x.numA : ℝ) ≤ P.tauAnti i) ∧ (x.numA : ℤ) ≠ ⌊P.tauAnti i⌋ + 1 ∧
      P.tauAnti i + 1 < (x.numA : ℝ)) := by
  simpa using int_anti_branches_trichotomy (x.numA : ℤ) (P.tauAnti i)

/-- The three cases defining `syncCoord` are mutually exclusive and exhaustive. -/
theorem syncCoord_trichotomy (j : Fin P.b') (x : State P) :
    (P.tauCoord j + 1 ≤ (x.numA : ℝ) ∧ (x.numA : ℤ) ≠ ⌈P.tauCoord j⌉ ∧
      ¬ ((x.numA : ℝ) < P.tauCoord j)) ∨
    (¬ (P.tauCoord j + 1 ≤ (x.numA : ℝ)) ∧ (x.numA : ℤ) = ⌈P.tauCoord j⌉ ∧
      ¬ ((x.numA : ℝ) < P.tauCoord j)) ∨
    (¬ (P.tauCoord j + 1 ≤ (x.numA : ℝ)) ∧ (x.numA : ℤ) ≠ ⌈P.tauCoord j⌉ ∧
      (x.numA : ℝ) < P.tauCoord j) := by
  simpa using int_coord_branches_trichotomy (x.numA : ℤ) (P.tauCoord j)

theorem syncAnti_of_le (i : Fin P.b) (x : State P) (h : (x.numA : ℝ) ≤ P.tauAnti i) :
    syncAnti i x = P.nAnti i := by
  simp only [syncAnti, h, ↓reduceIte]

theorem syncAnti_of_eq_floor_add_one (i : Fin P.b) (x : State P)
    (h : (x.numA : ℤ) = ⌊P.tauAnti i⌋ + 1) :
    syncAnti i x = x.xAnti i := by
  rcases syncAnti_trichotomy i x with ⟨_, hne, _⟩ | ⟨hnle, _, _⟩ | ⟨_, hne, _⟩
  · exact absurd h hne
  · simp only [syncAnti, hnle, h, ↓reduceIte]
  · exact absurd h hne

theorem syncAnti_of_gt (i : Fin P.b) (x : State P) (h : P.tauAnti i + 1 < (x.numA : ℝ)) :
    syncAnti i x = 0 := by
  rcases syncAnti_trichotomy i x with ⟨_, _, hngt⟩ | ⟨_, _, hngt⟩ | ⟨hnle, hne, _⟩
  · exact absurd h hngt
  · exact absurd h hngt
  · simp only [syncAnti, hnle, hne, ↓reduceIte]

theorem syncCoord_of_ge (j : Fin P.b') (x : State P) (h : P.tauCoord j + 1 ≤ (x.numA : ℝ)) :
    syncCoord j x = P.nCoord j := by
  simp only [syncCoord, h, ↓reduceIte]

theorem syncCoord_of_eq_ceil (j : Fin P.b') (x : State P)
    (h : (x.numA : ℤ) = ⌈P.tauCoord j⌉) :
    syncCoord j x = P.nCoord j - x.xCoord j := by
  rcases syncCoord_trichotomy j x with ⟨_, hne, _⟩ | ⟨hnge, _, _⟩ | ⟨_, hne, _⟩
  · exact absurd h hne
  · simp only [syncCoord, hnge, h, ↓reduceIte]
  · exact absurd h hne

theorem syncCoord_of_lt (j : Fin P.b') (x : State P) (h : (x.numA : ℝ) < P.tauCoord j) :
    syncCoord j x = 0 := by
  rcases syncCoord_trichotomy j x with ⟨_, _, hnlt⟩ | ⟨_, _, hnlt⟩ | ⟨hnge, hne, _⟩
  · exact absurd h hnlt
  · exact absurd h hnlt
  · simp only [syncCoord, hnge, hne, ↓reduceIte]

/-- Every anticoordinator type update `syncAnti i x` agrees with simultaneously applying the
best-response rule `Activation.nextStrategy` to all agents of type `i`. -/
theorem syncAnti_eq_bestResponse (i : Fin P.b) (x : State P) :
    syncAnti i x =
      (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .A then x.xAnti i else 0) +
      (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then P.nAnti i - x.xAnti i else 0) := by
  have hxle := x.hxAnti i
  rcases syncAnti_trichotomy i x with ⟨hle, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hgt⟩
  · rw [syncAnti_of_le i x hle]
    have hB : Activation.nextStrategy x ⟨.anti i, .B⟩ = .A :=
      (Activation.nextStrategy_anti_B_iff x i).mpr hle
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xAnti i
    · have hA : Activation.nextStrategy x ⟨.anti i, .A⟩ = .A :=
        (Activation.nextStrategy_anti_A_iff x i h0).mpr (by linarith)
      simp only [hA, ↓reduceIte]
      omega
    · have hx0 : x.xAnti i = 0 := by omega
      simp [hx0]
  · rw [syncAnti_of_eq_floor_add_one i x heq]
    have hfl : (⌊P.tauAnti i⌋ : ℝ) ≤ P.tauAnti i := Int.floor_le _
    have hfl1 : P.tauAnti i < (⌊P.tauAnti i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hnumR : (x.numA : ℝ) = (⌊P.tauAnti i⌋ : ℝ) + 1 := by exact_mod_cast heq
    have hB : Activation.nextStrategy x ⟨.anti i, .B⟩ ≠ .A := by
      rw [ne_eq, Activation.nextStrategy_anti_B_iff]
      linarith
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xAnti i
    · have hA : Activation.nextStrategy x ⟨.anti i, .A⟩ = .A :=
        (Activation.nextStrategy_anti_A_iff x i h0).mpr (by linarith)
      simp only [hA, ↓reduceIte]
      omega
    · have hx0 : x.xAnti i = 0 := by omega
      simp [hx0]
  · rw [syncAnti_of_gt i x hgt]
    have hB : Activation.nextStrategy x ⟨.anti i, .B⟩ ≠ .A := by
      rw [ne_eq, Activation.nextStrategy_anti_B_iff]
      linarith
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xAnti i
    · have hA : Activation.nextStrategy x ⟨.anti i, .A⟩ ≠ .A := by
        rw [ne_eq, Activation.nextStrategy_anti_A_iff x i h0]
        linarith
      simp only [hA, ↓reduceIte]
    · have hx0 : x.xAnti i = 0 := by omega
      simp [hx0]

/-- Every coordinator type update `syncCoord j x` agrees with simultaneously applying the
best-response rule `Activation.nextStrategy` to all agents of type `j`. -/
theorem syncCoord_eq_bestResponse (j : Fin P.b') (x : State P) :
    syncCoord j x =
      (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .A then x.xCoord j else 0) +
      (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then P.nCoord j - x.xCoord j else 0) := by
  have hxle := x.hxCoord j
  rcases syncCoord_trichotomy j x with ⟨hge, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hlt⟩
  · rw [syncCoord_of_ge j x hge]
    have hB : Activation.nextStrategy x ⟨.coord j, .B⟩ = .A :=
      (Activation.nextStrategy_coord_B_iff x j).mpr (by linarith)
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xCoord j
    · have hA : Activation.nextStrategy x ⟨.coord j, .A⟩ = .A :=
        (Activation.nextStrategy_coord_A_iff x j h0).mpr hge
      simp only [hA, ↓reduceIte]
      omega
    · have hx0 : x.xCoord j = 0 := by omega
      simp [hx0]
  · rw [syncCoord_of_eq_ceil j x heq]
    have hcl : P.tauCoord j ≤ (⌈P.tauCoord j⌉ : ℝ) := Int.le_ceil _
    have hcl1 : (⌈P.tauCoord j⌉ : ℝ) < P.tauCoord j + 1 := Int.ceil_lt_add_one _
    have hnumR : (x.numA : ℝ) = (⌈P.tauCoord j⌉ : ℝ) := by exact_mod_cast heq
    have hB : Activation.nextStrategy x ⟨.coord j, .B⟩ = .A :=
      (Activation.nextStrategy_coord_B_iff x j).mpr (by linarith)
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xCoord j
    · have hA : Activation.nextStrategy x ⟨.coord j, .A⟩ ≠ .A := by
        rw [ne_eq, Activation.nextStrategy_coord_A_iff x j h0]
        linarith
      simp only [hA, ↓reduceIte]
      omega
    · have hx0 : x.xCoord j = 0 := by omega
      simp [hx0]
  · rw [syncCoord_of_lt j x hlt]
    have hB : Activation.nextStrategy x ⟨.coord j, .B⟩ ≠ .A := by
      rw [ne_eq, Activation.nextStrategy_coord_B_iff]
      linarith
    simp only [hB, ↓reduceIte]
    by_cases h0 : 0 < x.xCoord j
    · have hA : Activation.nextStrategy x ⟨.coord j, .A⟩ ≠ .A := by
        rw [ne_eq, Activation.nextStrategy_coord_A_iff x j h0]
        linarith
      simp only [hA, ↓reduceIte]
    · have hx0 : x.xCoord j = 0 := by omega
      simp [hx0]

/-- The synchronous best-response map $\bm{\beta} : \mathcal{X} \to \mathcal{X}$. -/
noncomputable def syncStep (P : Population) (x : State P) : State P where
  xAnti i := syncAnti i x
  xCoord j := syncCoord j x
  hxAnti i := syncAnti_le i x
  hxCoord j := syncCoord_le j x

@[simp]
theorem syncStep_xAnti (P : Population) (x : State P) (i : Fin P.b) :
    (syncStep P x).xAnti i = syncAnti i x :=
  rfl

@[simp]
theorem syncStep_xCoord (P : Population) (x : State P) (j : Fin P.b') :
    (syncStep P x).xCoord j = syncCoord j x :=
  rfl

/-- A deterministic trajectory under the synchronous best-response dynamics $\bm{\beta}$. -/
def IsSyncTrajectory {P : Population} (traj : ℕ → State P) : Prop :=
  ∀ t, traj (t + 1) = syncStep P (traj t)

theorem isSyncTrajectory_def {P : Population} (traj : ℕ → State P) :
    IsSyncTrajectory traj ↔ ∀ t, traj (t + 1) = syncStep P (traj t) :=
  Iff.rfl

theorem isSyncTrajectory_iff_iterate {P : Population} (traj : ℕ → State P) :
    IsSyncTrajectory traj ↔ ∀ t, traj t = Nat.iterate (syncStep P) t (traj 0) := by
  constructor
  · intro h t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [h t, ih, Function.iterate_succ_apply']
  · intro h t
    rw [h (t + 1), h t, Function.iterate_succ_apply']

/-- A fixed point of the synchronous best-response dynamics $\bm{\beta}$. -/
def IsSyncEquilibrium {P : Population} (x : State P) : Prop :=
  syncStep P x = x

theorem isSyncEquilibrium_def {P : Population} (x : State P) :
    IsSyncEquilibrium x ↔ syncStep P x = x :=
  Iff.rfl

theorem isSyncEquilibrium_iff {P : Population} (x : State P) :
    IsSyncEquilibrium x ↔
      (∀ i : Fin P.b, syncAnti i x = x.xAnti i) ∧
      (∀ j : Fin P.b', syncCoord j x = x.xCoord j) := by
  rw [IsSyncEquilibrium, State.ext_iff]
  simp [funext_iff]

end SyncBestResponse

/-! ### Relationship Between Synchronous and Asynchronous Equilibria -/

section EquilibriaComparison

private lemma step_anti_A_eq_sub {P : Population} (x : State P) (i : Fin P.b)
    (h : 0 < x.xAnti i) (hns : Activation.nextStrategy x ⟨.anti i, .A⟩ = .B) :
    step x ⟨.anti i, .A⟩ h = x.subAnti i h := by
  change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i h else x) =
    x.subAnti i h
  simp [hns]

private lemma step_anti_A_eq_self {P : Population} (x : State P) (i : Fin P.b)
    (h : 0 < x.xAnti i) (hns : Activation.nextStrategy x ⟨.anti i, .A⟩ = .A) :
    step x ⟨.anti i, .A⟩ h = x := by
  change (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B then x.subAnti i h else x) = x
  simp [hns]

private lemma step_anti_B_eq_add {P : Population} (x : State P) (i : Fin P.b)
    (h : x.xAnti i < P.nAnti i) (hns : Activation.nextStrategy x ⟨.anti i, .B⟩ = .A) :
    step x ⟨.anti i, .B⟩ h = x.addAnti i h := by
  change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i h else x) =
    x.addAnti i h
  simp [hns]

private lemma step_anti_B_eq_self {P : Population} (x : State P) (i : Fin P.b)
    (h : x.xAnti i < P.nAnti i) (hns : Activation.nextStrategy x ⟨.anti i, .B⟩ = .B) :
    step x ⟨.anti i, .B⟩ h = x := by
  change (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A then x.addAnti i h else x) = x
  simp [hns]

private lemma step_coord_A_eq_sub {P : Population} (x : State P) (j : Fin P.b')
    (h : 0 < x.xCoord j) (hns : Activation.nextStrategy x ⟨.coord j, .A⟩ = .B) :
    step x ⟨.coord j, .A⟩ h = x.subCoord j h := by
  change (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j h else x) =
    x.subCoord j h
  simp [hns]

private lemma step_coord_A_eq_self {P : Population} (x : State P) (j : Fin P.b')
    (h : 0 < x.xCoord j) (hns : Activation.nextStrategy x ⟨.coord j, .A⟩ = .A) :
    step x ⟨.coord j, .A⟩ h = x := by
  change (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B then x.subCoord j h else x) = x
  simp [hns]

private lemma step_coord_B_eq_add {P : Population} (x : State P) (j : Fin P.b')
    (h : x.xCoord j < P.nCoord j) (hns : Activation.nextStrategy x ⟨.coord j, .B⟩ = .A) :
    step x ⟨.coord j, .B⟩ h = x.addCoord j h := by
  change (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j h else x) =
    x.addCoord j h
  simp [hns]

private lemma step_coord_B_eq_self {P : Population} (x : State P) (j : Fin P.b')
    (h : x.xCoord j < P.nCoord j) (hns : Activation.nextStrategy x ⟨.coord j, .B⟩ = .B) :
    step x ⟨.coord j, .B⟩ h = x := by
  change (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A then x.addCoord j h else x) = x
  simp [hns]

private theorem isEquilibrium_iff_thresholds {P : Population} (x : State P) :
    IsEquilibrium x ↔
      (∀ i : Fin P.b,
        ((x.numA : ℝ) ≤ P.tauAnti i → x.xAnti i = P.nAnti i) ∧
        (P.tauAnti i + 1 < (x.numA : ℝ) → x.xAnti i = 0)) ∧
      (∀ j : Fin P.b',
        (P.tauCoord j + 1 ≤ (x.numA : ℝ) → x.xCoord j = P.nCoord j) ∧
        ((x.numA : ℝ) < P.tauCoord j → x.xCoord j = 0) ∧
        (x.numA : ℤ) ≠ ⌈P.tauCoord j⌉) := by
  constructor
  · intro heq
    refine ⟨fun i ↦ ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩, fun j ↦ ⟨fun hge ↦ ?_, fun hlt ↦ ?_, ?_⟩⟩
    · by_contra hne
      have hlt : x.xAnti i < P.nAnti i := Nat.lt_of_le_of_ne (x.hxAnti i) hne
      have hstep : step x ⟨.anti i, .B⟩ hlt = x := heq _ ⟨⟨.anti i, .B⟩, hlt, rfl⟩
      have hns : Activation.nextStrategy x ⟨.anti i, .B⟩ = .A :=
        ((lem_updateRule x).2.1 i).2.mpr hle
      have hcoord : (x.addAnti i hlt).xAnti i = x.xAnti i :=
        congrArg (fun s : State P ↦ s.xAnti i) ((step_anti_B_eq_add x i hlt hns).symm.trans hstep)
      simp only [State.addAnti_xAnti_same] at hcoord
      omega
    · by_contra hne
      have hpos : 0 < x.xAnti i := Nat.pos_of_ne_zero hne
      have hstep : step x ⟨.anti i, .A⟩ hpos = x := heq _ ⟨⟨.anti i, .A⟩, hpos, rfl⟩
      have hns : Activation.nextStrategy x ⟨.anti i, .A⟩ = .B :=
        ((lem_updateRule x).1 i hpos).2.mpr hgt
      have hcoord : (x.subAnti i hpos).xAnti i = x.xAnti i :=
        congrArg (fun s : State P ↦ s.xAnti i) ((step_anti_A_eq_sub x i hpos hns).symm.trans hstep)
      simp only [State.subAnti_xAnti_same] at hcoord
      omega
    · by_contra hne
      have hlt : x.xCoord j < P.nCoord j := Nat.lt_of_le_of_ne (x.hxCoord j) hne
      have hstep : step x ⟨.coord j, .B⟩ hlt = x := heq _ ⟨⟨.coord j, .B⟩, hlt, rfl⟩
      have hns : Activation.nextStrategy x ⟨.coord j, .B⟩ = .A :=
        ((lem_updateRule x).2.2.2 j).1.mpr (by linarith)
      have hcoord : (x.addCoord j hlt).xCoord j = x.xCoord j :=
        congrArg (fun s : State P ↦ s.xCoord j)
          ((step_coord_B_eq_add x j hlt hns).symm.trans hstep)
      simp only [State.addCoord_xCoord_same] at hcoord
      omega
    · by_contra hne
      have hpos : 0 < x.xCoord j := Nat.pos_of_ne_zero hne
      have hstep : step x ⟨.coord j, .A⟩ hpos = x := heq _ ⟨⟨.coord j, .A⟩, hpos, rfl⟩
      have hns : Activation.nextStrategy x ⟨.coord j, .A⟩ = .B :=
        ((lem_updateRule x).2.2.1 j hpos).2.mpr (by linarith)
      have hcoord : (x.subCoord j hpos).xCoord j = x.xCoord j :=
        congrArg (fun s : State P ↦ s.xCoord j)
          ((step_coord_A_eq_sub x j hpos hns).symm.trans hstep)
      simp only [State.subCoord_xCoord_same] at hcoord
      omega
    · intro hceil
      have hcl : P.tauCoord j ≤ (⌈P.tauCoord j⌉ : ℝ) := Int.le_ceil _
      have hcl1 : (⌈P.tauCoord j⌉ : ℝ) < P.tauCoord j + 1 := Int.ceil_lt_add_one _
      have hnumR : (x.numA : ℝ) = (⌈P.tauCoord j⌉ : ℝ) := by exact_mod_cast hceil
      have hx0 : x.xCoord j = 0 := by
        by_contra hne
        have hpos : 0 < x.xCoord j := Nat.pos_of_ne_zero hne
        have hstep : step x ⟨.coord j, .A⟩ hpos = x := heq _ ⟨⟨.coord j, .A⟩, hpos, rfl⟩
        have hns : Activation.nextStrategy x ⟨.coord j, .A⟩ = .B :=
          ((lem_updateRule x).2.2.1 j hpos).2.mpr (by linarith)
        have hcoord : (x.subCoord j hpos).xCoord j = x.xCoord j :=
          congrArg (fun s : State P ↦ s.xCoord j)
            ((step_coord_A_eq_sub x j hpos hns).symm.trans hstep)
        simp only [State.subCoord_xCoord_same] at hcoord
        omega
      have hlt : x.xCoord j < P.nCoord j := by
        have hp := P.hnCoord j
        omega
      have hstep : step x ⟨.coord j, .B⟩ hlt = x := heq _ ⟨⟨.coord j, .B⟩, hlt, rfl⟩
      have hns : Activation.nextStrategy x ⟨.coord j, .B⟩ = .A :=
        ((lem_updateRule x).2.2.2 j).1.mpr (by linarith)
      have hcoord : (x.addCoord j hlt).xCoord j = x.xCoord j :=
        congrArg (fun s : State P ↦ s.xCoord j)
          ((step_coord_B_eq_add x j hlt hns).symm.trans hstep)
      simp only [State.addCoord_xCoord_same] at hcoord
      omega
  · rintro ⟨hanti, hcoord⟩ y ⟨⟨k, c⟩, ha, rfl⟩
    cases k with
    | anti i =>
      cases c
      · have hpos : 0 < x.xAnti i := ha
        have hngt : ¬ (P.tauAnti i + 1 < (x.numA : ℝ)) :=
          fun hgt ↦ absurd ((hanti i).2 hgt) (by omega)
        have hle : (x.numA : ℝ) ≤ P.tauAnti i + 1 := not_lt.mp hngt
        have hns : Activation.nextStrategy x ⟨.anti i, .A⟩ = .A :=
          ((lem_updateRule x).1 i hpos).1.mpr hle
        exact step_anti_A_eq_self x i hpos hns
      · have hlt : x.xAnti i < P.nAnti i := ha
        have hnle : ¬ ((x.numA : ℝ) ≤ P.tauAnti i) :=
          fun hle ↦ absurd ((hanti i).1 hle) (by omega)
        have hgt : P.tauAnti i < (x.numA : ℝ) := not_le.mp hnle
        have hns : Activation.nextStrategy x ⟨.anti i, .B⟩ = .B :=
          ((lem_updateRule x).2.1 i).1.mpr hgt
        exact step_anti_B_eq_self x i hlt hns
    | coord j =>
      cases c
      · have hpos : 0 < x.xCoord j := ha
        have hnlt : ¬ ((x.numA : ℝ) < P.tauCoord j) :=
          fun hlt ↦ absurd ((hcoord j).2.1 hlt) (by omega)
        have hne := (hcoord j).2.2
        rcases syncCoord_trichotomy j x with ⟨hge, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hlt⟩
        · have hns : Activation.nextStrategy x ⟨.coord j, .A⟩ = .A :=
            ((lem_updateRule x).2.2.1 j hpos).1.mpr hge
          exact step_coord_A_eq_self x j hpos hns
        · exact absurd heq hne
        · exact absurd hlt hnlt
      · have hlt : x.xCoord j < P.nCoord j := ha
        have hnge : ¬ (P.tauCoord j + 1 ≤ (x.numA : ℝ)) :=
          fun hge ↦ absurd ((hcoord j).1 hge) (by omega)
        have hne := (hcoord j).2.2
        rcases syncCoord_trichotomy j x with ⟨hge, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hltR⟩
        · exact absurd hge hnge
        · exact absurd heq hne
        · have hns : Activation.nextStrategy x ⟨.coord j, .B⟩ = .B :=
            ((lem_updateRule x).2.2.2 j).2.mpr hltR
          exact step_coord_B_eq_self x j hlt hns

/-- Exact characterization of asynchronous equilibria in terms of synchronous fixed points:
a state is an asynchronous equilibrium iff it is fixed by $\bm{\beta}$ and no coordinator
type satisfies $A(\mathbf{x}) = \lceil \tau'_j \rceil$. -/
theorem isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil {P : Population} (x : State P) :
    IsEquilibrium x ↔ IsSyncEquilibrium x ∧ ∀ j : Fin P.b', (x.numA : ℤ) ≠ ⌈P.tauCoord j⌉ := by
  rw [isEquilibrium_iff_thresholds, isSyncEquilibrium_iff]
  constructor
  · rintro ⟨hanti, hcoord⟩
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ (hcoord j).2.2⟩
    · rcases syncAnti_trichotomy i x with ⟨hle, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hgt⟩
      · rw [syncAnti_of_le i x hle, (hanti i).1 hle]
      · exact syncAnti_of_eq_floor_add_one i x heq
      · rw [syncAnti_of_gt i x hgt, (hanti i).2 hgt]
    · rcases syncCoord_trichotomy j x with ⟨hge, _, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hlt⟩
      · rw [syncCoord_of_ge j x hge, (hcoord j).1 hge]
      · exact absurd heq (hcoord j).2.2
      · rw [syncCoord_of_lt j x hlt, (hcoord j).2.1 hlt]
  · rintro ⟨⟨hanti, hcoord⟩, hne⟩
    refine ⟨fun i ↦ ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩, fun j ↦ ⟨fun hge ↦ ?_, fun hlt ↦ ?_, hne j⟩⟩
    · have hi := hanti i
      rw [syncAnti_of_le i x hle] at hi
      exact hi.symm
    · have hi := hanti i
      rw [syncAnti_of_gt i x hgt] at hi
      exact hi.symm
    · have hj := hcoord j
      rw [syncCoord_of_ge j x hge] at hj
      exact hj.symm
    · have hj := hcoord j
      rw [syncCoord_of_lt j x hlt] at hj
      exact hj.symm

/-- Every asynchronous equilibrium is a fixed point of the synchronous best-response map
$\bm{\beta}$. -/
theorem isEquilibrium_implies_isSyncEquilibrium {P : Population} {x : State P}
    (hx : IsEquilibrium x) : IsSyncEquilibrium x :=
  ((isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil x).mp hx).1

/-- Sharp equivalence between synchronous and asynchronous equilibria: `IsSyncEquilibrium x`
is equivalent to `IsEquilibrium x` whenever no coordinator type `j` is evenly split at
$A(\mathbf{x}) = \lceil \tau'_j \rceil$. -/
theorem isSyncEquilibrium_iff_isEquilibrium_of {P : Population} {x : State P}
    (h : ∀ j : Fin P.b', (x.numA : ℤ) = ⌈P.tauCoord j⌉ → 2 * x.xCoord j ≠ P.nCoord j) :
    IsSyncEquilibrium x ↔ IsEquilibrium x := by
  constructor
  · intro hsync
    rw [isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil]
    refine ⟨hsync, fun j heq ↦ ?_⟩
    have hj := (isSyncEquilibrium_iff x).mp hsync |>.2 j
    rw [syncCoord_of_eq_ceil j x heq] at hj
    have hxle := x.hxCoord j
    exact h j heq (by omega)
  · exact isEquilibrium_implies_isSyncEquilibrium

/-- Explicit counterexample demonstrating that a fixed point of the synchronous best-response
map $\bm{\beta}$ need not be an asynchronous equilibrium: a coordinator type of size `2`
split `1`–`1` at $A(\mathbf{x}) = \lceil \tau'_0 \rceil = 1$ leaves the aggregate state fixed
under $\bm{\beta}$ while both coordinators switch strategies. -/
theorem syncEquilibrium_not_asyncEquilibrium_counterexample :
    ∃ (P : Population) (x : State P), IsSyncEquilibrium x ∧ ¬ IsEquilibrium x := by
  let P : Population :=
    { b := 1
      b' := 1
      hb := Nat.zero_lt_one
      hb' := Nat.zero_lt_one
      nAnti := fun _ ↦ 1
      nCoord := fun _ ↦ 2
      hnAnti := fun _ ↦ Nat.zero_lt_one
      hnCoord := fun _ ↦ Nat.zero_lt_two
      tauAnti := fun _ ↦ 0
      tauCoord := fun _ ↦ 1
      tauAnti_strictAnti := fun i j hij ↦ by omega
      tauCoord_strictMono := fun i j hij ↦ by omega
      tauAnti_mem_Icc := fun _ ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
        norm_num
      tauCoord_mem_Icc := fun _ ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
        norm_num }
  let x : State P :=
    { xAnti := fun _ ↦ 0
      xCoord := fun _ ↦ 1
      hxAnti := fun _ ↦ Nat.zero_le _
      hxCoord := fun _ ↦ by dsimp [P]; omega }
  have hnumA : x.numA = 1 := by
    simp [State.numA_def, x, P]
  refine ⟨P, x, ?_, ?_⟩
  · rw [isSyncEquilibrium_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have heq : (x.numA : ℤ) = ⌊P.tauAnti i⌋ + 1 := by
        simp [hnumA, P]
      exact syncAnti_of_eq_floor_add_one i x heq
    · have heq : (x.numA : ℤ) = ⌈P.tauCoord j⌉ := by
        simp [hnumA, P]
      rw [syncCoord_of_eq_ceil j x heq]
      simp [P, x]
  · intro heq
    have hne := ((isEquilibrium_iff_isSyncEquilibrium_and_ne_ceil x).mp heq).2 ⟨0, Nat.zero_lt_one⟩
    apply hne
    simp [hnumA, P]

end EquilibriaComparison

/-! ### Simplified Synchronous Dynamics $\hat{\bm{\beta}}$ -/

section SyncModified

variable {P : Population}

/-- Simplified synchronous update count for anticoordinator type `i` based on $A(\mathbf{x})$. -/
noncomputable def syncModAnti (i : Fin P.b) (x : State P) : ℕ :=
  if (x.numA : ℝ) ≤ P.tauAnti i then P.nAnti i else 0

/-- Simplified synchronous update count for coordinator type `j` based on $A(\mathbf{x})$. -/
noncomputable def syncModCoord (j : Fin P.b') (x : State P) : ℕ :=
  if P.tauCoord j ≤ (x.numA : ℝ) then P.nCoord j else 0

theorem syncModAnti_le (i : Fin P.b) (x : State P) : syncModAnti i x ≤ P.nAnti i := by
  rw [syncModAnti]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem syncModCoord_le (j : Fin P.b') (x : State P) : syncModCoord j x ≤ P.nCoord j := by
  rw [syncModCoord]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- The simplified synchronous best-response map
$\hat{\bm{\beta}} : \mathcal{X} \to \mathcal{X}$. -/
noncomputable def syncModStep (P : Population) (x : State P) : State P where
  xAnti i := syncModAnti i x
  xCoord j := syncModCoord j x
  hxAnti i := syncModAnti_le i x
  hxCoord j := syncModCoord_le j x

@[simp]
theorem syncModStep_xAnti (P : Population) (x : State P) (i : Fin P.b) :
    (syncModStep P x).xAnti i = syncModAnti i x :=
  rfl

@[simp]
theorem syncModStep_xCoord (P : Population) (x : State P) (j : Fin P.b') :
    (syncModStep P x).xCoord j = syncModCoord j x :=
  rfl

/-- A trajectory under the simplified synchronous dynamics $\hat{\bm{\beta}}$. -/
def IsSyncModTrajectory {P : Population} (traj : ℕ → State P) : Prop :=
  ∀ t, traj (t + 1) = syncModStep P (traj t)

theorem isSyncModTrajectory_def {P : Population} (traj : ℕ → State P) :
    IsSyncModTrajectory traj ↔ ∀ t, traj (t + 1) = syncModStep P (traj t) :=
  Iff.rfl

/-- An equilibrium state under the simplified synchronous dynamics $\hat{\bm{\beta}}$. -/
def IsSyncModEquilibrium {P : Population} (x : State P) : Prop :=
  syncModStep P x = x

theorem isSyncModEquilibrium_def {P : Population} (x : State P) :
    IsSyncModEquilibrium x ↔ syncModStep P x = x :=
  Iff.rfl

/-- Number of $\mathtt{A}$-playing anticoordinators $F^a(A)$ at the next step under
simplified synchronous updates. -/
noncomputable def syncModAntiCount (P : Population) (A : ℕ) : ℕ :=
  ∑ i : Fin P.b, if (A : ℝ) ≤ P.tauAnti i then P.nAnti i else 0

/-- Cumulative temper distribution $F^c(A)$ of $\mathtt{A}$-playing coordinators under
simplified synchronous updates. -/
noncomputable def syncModCoordCount (P : Population) (A : ℕ) : ℕ :=
  ∑ j : Fin P.b', if P.tauCoord j ≤ (A : ℝ) then P.nCoord j else 0

/-- Next-step total $\mathtt{A}$-player map $F(A) = F^c(A) + F^a(A)$ for the simplified
synchronous dynamics. -/
noncomputable def syncModNextA (P : Population) (A : ℕ) : ℕ :=
  syncModCoordCount P A + syncModAntiCount P A

theorem syncModAntiCount_def (P : Population) (A : ℕ) :
    syncModAntiCount P A = ∑ i : Fin P.b, if (A : ℝ) ≤ P.tauAnti i then P.nAnti i else 0 :=
  rfl

theorem syncModCoordCount_def (P : Population) (A : ℕ) :
    syncModCoordCount P A = ∑ j : Fin P.b', if P.tauCoord j ≤ (A : ℝ) then P.nCoord j else 0 :=
  rfl

theorem syncModNextA_def (P : Population) (A : ℕ) :
    syncModNextA P A = syncModCoordCount P A + syncModAntiCount P A :=
  rfl

theorem syncModAntiCount_eq_sum_filter (P : Population) (A : ℕ) :
    syncModAntiCount P A =
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ (A : ℝ) ≤ P.tauAnti i), P.nAnti i := by
  rw [syncModAntiCount_def, Finset.sum_filter]

theorem syncModCoordCount_eq_sum_filter (P : Population) (A : ℕ) :
    syncModCoordCount P A =
      ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ P.tauCoord j ≤ (A : ℝ)), P.nCoord j := by
  rw [syncModCoordCount_def, Finset.sum_filter]

/-- Reduction of the simplified synchronous state map $\hat{\bm{\beta}}$ to the scalar
recursion $A(t + 1) = F(A(t))$. -/
theorem eq_synchronousDynamics (P : Population) (x : State P) :
    (syncModStep P x).numA = syncModNextA P x.numA := by
  simp only [State.numA_def, syncModStep_xAnti, syncModStep_xCoord, syncModAnti, syncModCoord,
    syncModNextA, syncModCoordCount, syncModAntiCount]
  exact Nat.add_comm _ _

/-- Iterated scalar trajectory $A(t) = F^t(A_0)$ of the simplified synchronous dynamics. -/
noncomputable def syncModTrajA (P : Population) (A0 : ℕ) : ℕ → ℕ :=
  fun t ↦ Nat.iterate (syncModNextA P) t A0

@[simp]
theorem syncModTrajA_zero (P : Population) (A0 : ℕ) : syncModTrajA P A0 0 = A0 :=
  rfl

@[simp]
theorem syncModTrajA_succ (P : Population) (A0 t : ℕ) :
    syncModTrajA P A0 (t + 1) = syncModNextA P (syncModTrajA P A0 t) :=
  Function.iterate_succ_apply' (syncModNextA P) t A0

/-- Along any trajectory of $\hat{\bm{\beta}}$, the $\mathtt{A}$-player count evolves as
`syncModTrajA`. -/
theorem isSyncModTrajectory_numA {P : Population} {traj : ℕ → State P}
    (htraj : IsSyncModTrajectory traj) (t : ℕ) :
    (traj t).numA = syncModTrajA P (traj 0).numA t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [htraj t, eq_synchronousDynamics, ih, syncModTrajA_succ]

/-- The coordinator count map $F^c(A)$ is monotone nondecreasing in `A`. -/
theorem syncModCoordCount_mono (P : Population) : Monotone (syncModCoordCount P) := by
  intro A₁ A₂ hA
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hAR : (A₁ : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; exact h2 (le_trans h1 hAR)
  · exact Nat.zero_le _
  · exact le_rfl

/-- The anticoordinator count map $F^a(A)$ is antitone (monotone nonincreasing) in `A`. -/
theorem syncModAntiCount_anti (P : Population) : Antitone (syncModAntiCount P) := by
  intro A₁ A₂ hA
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hAR : (A₁ : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exfalso; exact h1 (le_trans hAR h2)
  · exact Nat.zero_le _
  · exact le_rfl

theorem syncModAntiCount_le (P : Population) (A : ℕ) :
    syncModAntiCount P A ≤ ∑ i, P.nAnti i :=
  Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp

theorem syncModCoordCount_le (P : Population) (A : ℕ) :
    syncModCoordCount P A ≤ ∑ j, P.nCoord j :=
  Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp

theorem syncModNextA_le_totalPop (P : Population) (A : ℕ) :
    syncModNextA P A ≤ P.totalPop := by
  rw [syncModNextA_def, Population.totalPop_def]
  exact Nat.add_le_add (syncModCoordCount_le P A) (syncModAntiCount_le P A) |>
    fun h ↦ by omega

theorem syncModAntiCount_zero (P : Population) :
    syncModAntiCount P 0 = ∑ i, P.nAnti i := by
  rw [syncModAntiCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : (0 : ℝ) ≤ P.tauAnti i := (P.tauAnti_mem_Icc i).1
  simp [h0]

theorem syncModAntiCount_totalPop (P : Population) :
    syncModAntiCount P P.totalPop = 0 := by
  rw [syncModAntiCount_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hle : P.tauAnti i ≤ (P.totalPop : ℝ) - 1 := by
    simpa [Population.totalPop_def] using (P.tauAnti_mem_Icc i).2
  have hnot : ¬ ((P.totalPop : ℝ) ≤ P.tauAnti i) := by linarith
  simp [hnot]

theorem syncModCoordCount_totalPop (P : Population) :
    syncModCoordCount P P.totalPop = ∑ j, P.nCoord j := by
  rw [syncModCoordCount_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : P.tauCoord j ≤ (P.totalPop : ℝ) - 1 := by
    simpa [Population.totalPop_def] using (P.tauCoord_mem_Icc j).2
  have hle' : P.tauCoord j ≤ (P.totalPop : ℝ) := by linarith
  simp [hle']

/-- Fixed points of $\hat{\bm{\beta}}$ project to fixed points of $F$. -/
theorem isSyncModEquilibrium_implies_numA_fixed {P : Population} {x : State P}
    (hx : IsSyncModEquilibrium x) : syncModNextA P x.numA = x.numA := by
  rw [← eq_synchronousDynamics P x, hx]

/-- Every fixed point $A = F(A)$ lifts to a unique fixed point of $\hat{\bm{\beta}}$ with
$A(\mathbf{x}) = A$. -/
theorem exists_unique_syncModEquilibrium_of_fixed (P : Population) {A : ℕ}
    (hA : syncModNextA P A = A) :
    ∃! x : State P, IsSyncModEquilibrium x ∧ x.numA = A := by
  let x : State P :=
    { xAnti := fun i ↦ if (A : ℝ) ≤ P.tauAnti i then P.nAnti i else 0
      xCoord := fun j ↦ if P.tauCoord j ≤ (A : ℝ) then P.nCoord j else 0
      hxAnti := fun i ↦ by split_ifs <;> simp
      hxCoord := fun j ↦ by split_ifs <;> simp }
  have hnum : x.numA = A := by
    calc
      x.numA = (∑ i, x.xAnti i) + (∑ j, x.xCoord j) := rfl
      _ = syncModAntiCount P A + syncModCoordCount P A := rfl
      _ = syncModNextA P A := Nat.add_comm _ _
      _ = A := hA
  have hxeq : IsSyncModEquilibrium x := by
    rw [IsSyncModEquilibrium]
    ext i
    · simp [syncModStep_xAnti, syncModAnti, hnum, x]
    · simp [syncModStep_xCoord, syncModCoord, hnum, x]
  refine ⟨x, ⟨hxeq, hnum⟩, ?_⟩
  rintro y ⟨hyeq, hynum⟩
  rw [← hyeq]
  ext i
  · simp [syncModStep_xAnti, syncModAnti, hynum, x]
  · simp [syncModStep_xCoord, syncModCoord, hynum, x]

end SyncModified

end Papers.arxiv_2202_00223
