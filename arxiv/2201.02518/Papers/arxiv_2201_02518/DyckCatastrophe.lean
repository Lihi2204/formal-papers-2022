module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Instances.Rat
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour
public import TauCeti.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Dyck Paths with Catastrophes and the Kernel Method

This module formalizes Sections 1 and 2 ("A warm-up: Dyck paths and catastrophes") of
Helmut Prodinger, *Skew Dyck paths with catastrophes* (`arXiv:2201.02518v1`).

A lattice path with catastrophes on the nonnegative integers starts at height `0` and at each step
either moves up (`i ↦ i + 1`), moves down (`i + 1 ↦ i`), or takes a catastrophe step (`i ↦ 0` from
any level `i ≥ 2`). From height `1` there is a unique transition to `0` (the ordinary downward
step), while from every height `i ≥ 2` there is again a unique single-step transition to `0` (the
catastrophe step). When catastrophe steps are forbidden, excursions of length `2n` correspond
bijectively to Dyck words of semilength `n` and are counted by the Catalan numbers.

Applying the kernel method to the bivariate generating function
`F(u, z) = ∑_{i ≥ 1} u^{i - 1} f_i(z)` cancels the power-series root
`r_2(z) = (1 - √(1 - 4z^2)) / (2z)`, giving `f_i(z) = f_0(z) r_2(z)^i = f_0(z) / r_1(z)^i` for all
`i ≥ 0` together with explicit rational-radical closed forms and OEIS expansions (`A224747`,
`A274115`) for excursions and open-ended walks.

## Main declarations

- `Papers.arxiv_2201_02518.DyckCatastropheStep`,
  `Papers.arxiv_2201_02518.DyckCatastropheStep.nextHeight?`:
  elementary steps (`up`, `down`, `catastrophe`) and height transition rule on `ℕ`.
- `Papers.arxiv_2201_02518.DyckCatastropheWalk`,
  `Papers.arxiv_2201_02518.DyckCatastropheWalkAt`,
  `Papers.arxiv_2201_02518.DyckCatastropheExcursion`: concrete walks of length `n` starting at
  height `0`, walks ending at height `i`, and excursions ending at height `0`, with `Fintype` and
  `DecidableEq` instances.
- `Papers.arxiv_2201_02518.dyckCatastropheFreeExcursionEquivDyckWord`,
  `Papers.arxiv_2201_02518.card_dyckCatastropheFreeExcursion`: bijection between catastrophe-free
  excursions of length `2n` and `DyckWord`s of semilength `n`, with cardinality `catalan n`.
- `Papers.arxiv_2201_02518.dyckCatastropheCount`,
  `Papers.arxiv_2201_02518.dyckCatastropheOpenCount`,
  `Papers.arxiv_2201_02518.dyckCatastropheCount_zero`,
  `Papers.arxiv_2201_02518.dyckCatastropheCount_eq_zero_of_lt`,
  `Papers.arxiv_2201_02518.dyckCatastropheCount_succ_zero`,
  `Papers.arxiv_2201_02518.dyckCatastropheCount_succ_succ`,
  `Papers.arxiv_2201_02518.dyckCatastropheOpenCount_eq_sum`: counting functions and last-step
  recurrences.
- `Papers.arxiv_2201_02518.dyckCatastropheSeries`,
  `Papers.arxiv_2201_02518.dyckCatastropheOpenSeries`,
  `Papers.arxiv_2201_02518.summable_dyckCatastropheSeries`,
  `Papers.arxiv_2201_02518.summable_dyckCatastropheSeries_succ`,
  `Papers.arxiv_2201_02518.dyckCatastropheSeries_zero_eq`,
  `Papers.arxiv_2201_02518.dyckCatastropheSeries_succ_eq`,
  `Papers.arxiv_2201_02518.dyckCatastropheOpenSeries_eq_tsum`: generating series `f_i(z)` and
  open-ended series `∑_{i ≥ 0} f_i(z)` in `ℚ⟦X⟧`.
- `Papers.arxiv_2201_02518.sqrtOneSubFourSq`,
  `Papers.arxiv_2201_02518.existsUnique_sq_eq_one_sub_four_X_sq`,
  `Papers.arxiv_2201_02518.dyckCatRoot2Series`, `Papers.arxiv_2201_02518.dyckCatRoot1`,
  `Papers.arxiv_2201_02518.dyckCatRoot2`, `Papers.arxiv_2201_02518.dyckCatRoot1_ne_zero`,
  `Papers.arxiv_2201_02518.coe_dyckCatRoot2Series`,
  `Papers.arxiv_2201_02518.dyckCatRoot1_mul_dyckCatRoot2`,
  `Papers.arxiv_2201_02518.dyckCatKernel_factor`: formal radical `√(1 - 4z^2)` in `ℚ⟦X⟧`,
  analytic root `r_2(z) ∈ ℚ⟦X⟧`, and Laurent roots in `ℚ⸨X⸩`.
- `Papers.arxiv_2201_02518.dyckCatBivariate`,
  `Papers.arxiv_2201_02518.dyckCatBivariate_kernel_eq`,
  `Papers.arxiv_2201_02518.dyckCatastropheSeries_one_eq`,
  `Papers.arxiv_2201_02518.dyckCatBivariate_reduced_eq`,
  `Papers.arxiv_2201_02518.dyckCatastropheSeries_eq_mul_pow`,
  `Papers.arxiv_2201_02518.coe_dyckCatastropheSeries_eq_div_pow`: bivariate series, kernel
  cancellation, and level formulas `f_i = f_0 r_2^i = f_0 / r_1^i`.
- `Papers.arxiv_2201_02518.constantCoeff_dyckCatDenom_ne_zero`,
  `Papers.arxiv_2201_02518.dyckCatastropheSeries_zero_closedForm`,
  `Papers.arxiv_2201_02518.coe_dyckCatastropheSeries_zero_closedForm`,
  `Papers.arxiv_2201_02518.dyckCatastropheOpenSeries_closedForm`,
  `Papers.arxiv_2201_02518.coe_dyckCatastropheOpenSeries_closedForm`,
  `Papers.arxiv_2201_02518.map_dyckCatastropheCount_zero_range`,
  `Papers.arxiv_2201_02518.map_dyckCatastropheOpenCount_range`,
  `Papers.arxiv_2201_02518.map_coeff_one_add_X_mul_dyckCatastropheOpenSeries_range`:
  unit-denominator guard, closed-form generating functions, and OEIS expansions (`A224747`,
  `A274115`).

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v1`):

- Section 1, Figs. 1–2 (, lines 80–206): `DyckCatastropheStep`,
  `DyckCatastropheWalk`, `DyckCatastropheWalkAt`, `DyckCatastropheExcursion`,
  `dyckCatastropheFreeExcursionEquivDyckWord`, `card_dyckCatastropheFreeExcursion`.
- Section 2, level recursions (lines 212–217): `dyckCatastropheCount`,
  `dyckCatastropheOpenCount`, `dyckCatastropheCount_succ_zero`, `dyckCatastropheCount_succ_succ`,
  `dyckCatastropheSeries_zero_eq`, `dyckCatastropheSeries_succ_eq`.
- Section 2, bivariate series and kernel roots (lines 220–235): `sqrtOneSubFourSq`,
  `dyckCatRoot2Series`, `dyckCatRoot1`, `dyckCatRoot2`, `dyckCatKernel_factor`,
  `dyckCatBivariate`, `dyckCatBivariate_kernel_eq`.
- Section 2, kernel cancellation and level formulas (lines 236–245):
  `dyckCatastropheSeries_one_eq`, `dyckCatBivariate_reduced_eq`,
  `dyckCatastropheSeries_eq_mul_pow`, `coe_dyckCatastropheSeries_eq_div_pow`.
- Section 2, closed forms and OEIS sequences `A224747` / `A274115` (lines 246–266):
  `constantCoeff_dyckCatDenom_ne_zero`, `dyckCatastropheSeries_zero_closedForm`,
  `coe_dyckCatastropheSeries_zero_closedForm`, `dyckCatastropheOpenSeries_closedForm`,
  `coe_dyckCatastropheOpenSeries_closedForm`, `map_dyckCatastropheCount_zero_range`,
  `map_dyckCatastropheOpenCount_range`, `map_coeff_one_add_X_mul_dyckCatastropheOpenSeries_range`.

## Formalization Notes

None.
-/

public section

open Finset
open PowerSeries (X coeff constantCoeff catalanSeries)
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2201_02518

/-! ### 1. Elementary Steps and Concrete Lattice Walks with Catastrophes -/

/-- Elementary steps for Dyck paths with catastrophes on `ℕ`: an upward step `i ↦ i + 1`,
a downward step `i + 1 ↦ i`, or a catastrophe step `i ↦ 0` from any state `i ≥ 2`. -/
inductive DyckCatastropheStep : Type
  | /-- Upward step from height `y` to height `y + 1`. -/
    up
  | /-- Downward step from height `y + 1` to height `y`. -/
    down
  | /-- Catastrophe step dropping from any height `y ≥ 2` directly to `0`. -/
    catastrophe
  deriving DecidableEq, Repr

/-- Explicit enumeration of the three elementary step types. -/
instance : Fintype DyckCatastropheStep where
  elems := {.up, .down, .catastrophe}
  complete s := by cases s <;> simp

@[simp, grind =]
theorem card_dyckCatastropheStep : Fintype.card DyckCatastropheStep = 3 := by decide

/-- Partial transition function giving the next height `Option ℕ` from height `y : ℕ` under a
given `DyckCatastropheStep`. -/
def DyckCatastropheStep.nextHeight? (y : ℕ) : DyckCatastropheStep → Option ℕ
  | .up => some (y + 1)
  | .down => match y with | 0 => none | y' + 1 => some y'
  | .catastrophe => if 2 ≤ y then some 0 else none

/-- Unfolding equation for `DyckCatastropheStep.nextHeight?`. -/
theorem DyckCatastropheStep.nextHeight?_def (y : ℕ) (s : DyckCatastropheStep) :
    s.nextHeight? y =
      match s with
      | .up => some (y + 1)
      | .down => match y with | 0 => none | y' + 1 => some y'
      | .catastrophe => if 2 ≤ y then some 0 else none := by
  cases s <;> rfl

@[simp, grind =]
theorem DyckCatastropheStep.nextHeight?_up (y : ℕ) :
    DyckCatastropheStep.up.nextHeight? y = some (y + 1) := by rfl

@[simp, grind =]
theorem DyckCatastropheStep.nextHeight?_down_zero :
    DyckCatastropheStep.down.nextHeight? 0 = none := by rfl

@[simp, grind =]
theorem DyckCatastropheStep.nextHeight?_down_succ (y : ℕ) :
    DyckCatastropheStep.down.nextHeight? (y + 1) = some y := by rfl

@[simp, grind =]
theorem DyckCatastropheStep.nextHeight?_catastrophe (y : ℕ) :
    DyckCatastropheStep.catastrophe.nextHeight? y = if 2 ≤ y then some 0 else none := by rfl

/-- Characterization of valid single-step transitions `s.nextHeight? y = some z`. -/
theorem DyckCatastropheStep.nextHeight?_eq_some_iff {y z : ℕ} {s : DyckCatastropheStep} :
    s.nextHeight? y = some z ↔
      (s = .up ∧ z = y + 1) ∨ (s = .down ∧ y = z + 1) ∨ (s = .catastrophe ∧ 2 ≤ y ∧ z = 0) := by
  cases s with
  | up => simp [eq_comm]
  | down => cases y <;> simp [eq_comm]
  | catastrophe =>
    simp only [nextHeight?_catastrophe]
    split_ifs <;> simp_all [eq_comm]

/-- A concrete walk of `n` steps on `ℕ` with catastrophes, recording its step sequence and height
trajectory starting at `0`. -/
structure DyckCatastropheWalk (n : ℕ) where
  /-- Sequence of `n` elementary steps. -/
  steps : Fin n → DyckCatastropheStep
  /-- Sequence of heights at times `0, 1, …, n`. -/
  height : Fin (n + 1) → ℕ
  /-- Every walk starts at the origin (`height 0 = 0`). -/
  height_zero : height 0 = 0
  /-- Each transition obeys `DyckCatastropheStep.nextHeight?`. -/
  step_valid : ∀ k : Fin n, (steps k).nextHeight? (height k.castSucc) = some (height k.succ)

namespace DyckCatastropheWalk

@[simp, grind =]
theorem height_zero_eq {n : ℕ} (w : DyckCatastropheWalk n) : w.height 0 = 0 :=
  w.height_zero

/-- Two walks with the same steps have identical height sequences, hence are equal. -/
@[ext]
theorem ext {n : ℕ} {w₁ w₂ : DyckCatastropheWalk n} (h : ∀ k : Fin n, w₁.steps k = w₂.steps k) :
    w₁ = w₂ := by
  have hsteps : w₁.steps = w₂.steps := funext h
  have hheight : ∀ j : Fin (n + 1), w₁.height j = w₂.height j := by
    refine Fin.induction (by rw [w₁.height_zero, w₂.height_zero]) fun k ih ↦ ?_
    have h₁ := w₁.step_valid k
    rw [h k, ih, w₂.step_valid k] at h₁
    exact Option.some.inj h₁.symm
  cases w₁; cases w₂; simp only [mk.injEq]; exact ⟨hsteps, funext hheight⟩

/-- Injectivity of `DyckCatastropheWalk.steps`. -/
theorem steps_injective (n : ℕ) : Function.Injective (DyckCatastropheWalk.steps (n := n)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Decidable equality on `DyckCatastropheWalk n` induced by its step sequence. -/
instance instDecidableEq {n : ℕ} : DecidableEq (DyckCatastropheWalk n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.steps = w₂.steps) ⟨fun h ↦ steps_injective n h, congrArg steps⟩

/-- The final height reached by a walk of length `n`. -/
def endHeight {n : ℕ} (w : DyckCatastropheWalk n) : ℕ :=
  w.height (Fin.last n)

/-- Unfolding equation for `DyckCatastropheWalk.endHeight`. -/
theorem endHeight_def {n : ℕ} (w : DyckCatastropheWalk n) :
    w.endHeight = w.height (Fin.last n) := by rfl

/-- A walk is catastrophe-free if none of its steps is `.catastrophe`. -/
def IsCatastropheFree {n : ℕ} (w : DyckCatastropheWalk n) : Prop :=
  ∀ k : Fin n, w.steps k ≠ .catastrophe

/-- Unfolding equation for `DyckCatastropheWalk.IsCatastropheFree`. -/
theorem isCatastropheFree_def {n : ℕ} (w : DyckCatastropheWalk n) :
    w.IsCatastropheFree ↔ ∀ k : Fin n, w.steps k ≠ .catastrophe := by rfl

@[simp, grind =]
theorem isCatastropheFree_iff {n : ℕ} (w : DyckCatastropheWalk n) :
    w.IsCatastropheFree ↔ ∀ k : Fin n, w.steps k ≠ .catastrophe := by rfl

/-- Decidability of `IsCatastropheFree`. -/
instance instDecidableIsCatastropheFree {n : ℕ} (w : DyckCatastropheWalk n) :
    Decidable w.IsCatastropheFree := by
  rw [isCatastropheFree_iff]
  infer_instance

/-- The unique empty walk of length `0` at height `0`. -/
def nil : DyckCatastropheWalk 0 where
  steps := Fin.elim0
  height := fun _ ↦ 0
  height_zero := rfl
  step_valid k := Fin.elim0 k

@[simp, grind =]
theorem endHeight_nil : nil.endHeight = 0 := by rfl

/-- Unique walk of length `0`. -/
instance instUniqueZero : Unique (DyckCatastropheWalk 0) where
  default := nil
  uniq w := @ext 0 w nil fun k ↦ Fin.elim0 k

/-- Prefix walk of length `n` obtained by dropping the final step of a walk of length `n + 1`. -/
def init {n : ℕ} (w : DyckCatastropheWalk (n + 1)) : DyckCatastropheWalk n where
  steps k := w.steps k.castSucc
  height j := w.height j.castSucc
  height_zero := w.height_zero
  step_valid k := by rw [← Fin.succ_castSucc]; exact w.step_valid k.castSucc

@[simp, grind =]
theorem init_steps {n : ℕ} (w : DyckCatastropheWalk (n + 1)) (k : Fin n) :
    w.init.steps k = w.steps k.castSucc := by rfl

@[simp, grind =]
theorem init_height {n : ℕ} (w : DyckCatastropheWalk (n + 1)) (j : Fin (n + 1)) :
    w.init.height j = w.height j.castSucc := by rfl

@[simp, grind =]
theorem init_endHeight {n : ℕ} (w : DyckCatastropheWalk (n + 1)) :
    w.init.endHeight = w.height (Fin.castSucc (Fin.last n)) := by rfl

/-- The final step of a walk of length `n + 1`. -/
def lastStep {n : ℕ} (w : DyckCatastropheWalk (n + 1)) : DyckCatastropheStep :=
  w.steps (Fin.last n)

/-- Unfolding equation for `DyckCatastropheWalk.lastStep`. -/
theorem lastStep_def {n : ℕ} (w : DyckCatastropheWalk (n + 1)) :
    w.lastStep = w.steps (Fin.last n) := by rfl

/-- The final step of `w` transitions from `w.init.endHeight` to `w.endHeight`. -/
theorem lastStep_nextHeight? {n : ℕ} (w : DyckCatastropheWalk (n + 1)) :
    w.lastStep.nextHeight? w.init.endHeight = some w.endHeight := by
  simp only [lastStep_def, endHeight_def, ← Fin.succ_last]
  exact w.step_valid (Fin.last n)

/-- Append a valid step `s` reaching height `z` to the end of a walk `w` of length `n`. -/
def snoc {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) : DyckCatastropheWalk (n + 1) where
  steps := Fin.snoc w.steps s
  height := Fin.snoc w.height z
  height_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, w.height_zero]
  step_valid k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, endHeight_def] using hs
    · simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using w.step_valid i

@[simp, grind =]
theorem snoc_steps_castSucc {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) (k : Fin n) :
    (w.snoc s z hs).steps k.castSucc = w.steps k := by simp [snoc]

@[simp, grind =]
theorem snoc_steps_last {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) :
    (w.snoc s z hs).steps (Fin.last n) = s := by simp [snoc]

@[simp, grind =]
theorem snoc_init {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) :
    (w.snoc s z hs).init = w := by ext k; simp

@[simp, grind =]
theorem snoc_lastStep {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) :
    (w.snoc s z hs).lastStep = s := by simp [snoc, lastStep]

@[simp, grind =]
theorem snoc_endHeight {n : ℕ} (w : DyckCatastropheWalk n) (s : DyckCatastropheStep) (z : ℕ)
    (hs : s.nextHeight? w.endHeight = some z) :
    (w.snoc s z hs).endHeight = z := by simp [snoc, endHeight]

@[simp, grind =]
theorem snoc_init_lastStep {n : ℕ} (w : DyckCatastropheWalk (n + 1)) :
    w.init.snoc w.lastStep w.endHeight w.lastStep_nextHeight? = w := by
  ext k
  refine Fin.lastCases ?_ (fun _ ↦ by simp) k
  simp [lastStep_def]

/-- Decomposition of walks of length `n + 1` into a prefix walk and a valid last step. -/
def equivInitLastStep (n : ℕ) :
    DyckCatastropheWalk (n + 1) ≃
      Σ w : DyckCatastropheWalk n, { s : DyckCatastropheStep // (s.nextHeight? w.endHeight).isSome }
    where
  toFun w := ⟨w.init, ⟨w.lastStep, by rw [w.lastStep_nextHeight?]; rfl⟩⟩
  invFun p :=
    p.1.snoc p.2.1 ((p.2.1.nextHeight? p.1.endHeight).get p.2.2) (Option.some_get p.2.2).symm
  left_inv w := by
    ext k
    refine Fin.lastCases ?_ (fun _ ↦ by simp) k
    simp [lastStep_def]
  right_inv p := by rcases p with ⟨w, ⟨s, hs⟩⟩; ext <;> simp

/-- Computable `Fintype` instance on `DyckCatastropheWalk n` built via `equivInitLastStep`. -/
instance instFintype : ∀ {n : ℕ}, Fintype (DyckCatastropheWalk n)
  | 0 => Fintype.ofSubsingleton nil
  | n + 1 =>
    let _ : Fintype (DyckCatastropheWalk n) := instFintype
    Fintype.ofEquiv _ (equivInitLastStep n).symm

/-- At step `j`, the height of any walk is at most `j`. -/
theorem height_le_val {n : ℕ} (w : DyckCatastropheWalk n) (j : Fin (n + 1)) :
    w.height j ≤ j.val := by
  refine Fin.induction (by simp) (fun k ih ↦ ?_) j
  have hv := DyckCatastropheStep.nextHeight?_eq_some_iff.mp (w.step_valid k)
  rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
  rcases hv with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega

/-- The final height of a walk of length `n` is at most `n`. -/
theorem endHeight_le {n : ℕ} (w : DyckCatastropheWalk n) : w.endHeight ≤ n :=
  w.height_le_val (Fin.last n)

end DyckCatastropheWalk

/-- Walks of length `n` with catastrophes ending at height `i`. -/
abbrev DyckCatastropheWalkAt (n i : ℕ) : Type :=
  { w : DyckCatastropheWalk n // w.endHeight = i }

/-- Excursions of length `n` with catastrophes, i.e., walks of length `n` ending at height `0`. -/
abbrev DyckCatastropheExcursion (n : ℕ) : Type :=
  DyckCatastropheWalkAt n 0

/-! ### 2. Bijection Between Catastrophe-Free Excursions and `DyckWord` -/

private def stepToDyckStep : DyckCatastropheStep → DyckStep
  | .up => .U
  | .down => .D
  | .catastrophe => .D

private def dyckStepToStep : DyckStep → DyckCatastropheStep
  | .U => .up
  | .D => .down

private theorem stepToDyckStep_dyckStepToStep (s : DyckStep) :
    stepToDyckStep (dyckStepToStep s) = s := by cases s <;> rfl

private theorem dyckStepToStep_ne_catastrophe (s : DyckStep) :
    dyckStepToStep s ≠ .catastrophe := by cases s <;> decide

private theorem dyckStepToStep_stepToDyckStep {s : DyckCatastropheStep} (hs : s ≠ .catastrophe) :
    dyckStepToStep (stepToDyckStep s) = s := by
  cases s <;> first | rfl | exact absurd rfl hs

private def walkToDyckList {m : ℕ} (w : DyckCatastropheWalk m) : List DyckStep :=
  List.ofFn fun k ↦ stepToDyckStep (w.steps k)

private theorem height_add_count_D_eq_count_U {m : ℕ} (w : DyckCatastropheWalk m)
    (hw : w.IsCatastropheFree) (j : Fin (m + 1)) :
    w.height j + ((walkToDyckList w).take j.val).count .D =
      ((walkToDyckList w).take j.val).count .U := by
  refine Fin.induction (by simp [walkToDyckList]) (fun k ih ↦ ?_) j
  rw [Fin.val_castSucc] at ih
  have htake : (walkToDyckList w).take k.succ.val =
      (walkToDyckList w).take k.val ++ [stepToDyckStep (w.steps k)] := by
    rw [Fin.val_succ, List.take_add_one]; simp [walkToDyckList]
  have hstep := DyckCatastropheStep.nextHeight?_eq_some_iff.mp (w.step_valid k)
  rw [htake, List.count_append, List.count_append]
  rcases hstep with ⟨hs, hz⟩ | ⟨hs, hz⟩ | ⟨hs, _, _⟩
  · simp [hs, stepToDyckStep, hz]; omega
  · simp [hs, stepToDyckStep]; omega
  · exact absurd hs (hw k)

private def walkFreeExcursionToDyckWord (n : ℕ)
    (w : { w : DyckCatastropheExcursion (2 * n) // w.1.IsCatastropheFree }) :
    { d : DyckWord // d.semilength = n } := by
  have hbal : (walkToDyckList w.1.1).count .U = (walkToDyckList w.1.1).count .D := by
    have hlast := height_add_count_D_eq_count_U w.1.1 w.2 (Fin.last (2 * n))
    have ht : (walkToDyckList w.1.1).take (2 * n) = walkToDyckList w.1.1 :=
      List.take_of_length_le (by simp [walkToDyckList])
    rw [Fin.val_last, ht, ← DyckCatastropheWalk.endHeight_def, w.1.2, zero_add] at hlast
    exact hlast.symm
  have hpref : ∀ i, ((walkToDyckList w.1.1).take i).count .D ≤
      ((walkToDyckList w.1.1).take i).count .U := fun i ↦ by
    by_cases hi : i ≤ 2 * n
    · have hj := height_add_count_D_eq_count_U w.1.1 w.2 ⟨i, Nat.lt_succ_of_le hi⟩
      dsimp only at hj; omega
    · rw [List.take_of_length_le (by simp [walkToDyckList]; omega), hbal]
  refine ⟨⟨walkToDyckList w.1.1, hbal, hpref⟩, ?_⟩
  have hlen : (walkToDyckList w.1.1).length = 2 * n := List.length_ofFn
  have hdw := (DyckWord.mk (walkToDyckList w.1.1) hbal hpref).two_mul_semilength_eq_length
  dsimp only at hdw
  rw [hlen] at hdw
  omega

private def dyckWordToWalkFreeExcursion (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    { w : DyckCatastropheExcursion (2 * n) // w.1.IsCatastropheFree } := by
  have hlen : d.1.toList.length = 2 * n := by rw [← d.1.two_mul_semilength_eq_length, d.2]
  let w₀ : DyckCatastropheWalk (2 * n) :=
    { steps := fun k ↦ dyckStepToStep (d.1.toList[k.val]'(by omega))
      height := fun j ↦ (d.1.toList.take j.val).count .U - (d.1.toList.take j.val).count .D
      height_zero := by simp
      step_valid := fun k ↦ by
        have hk : k.val < d.1.toList.length := by omega
        have htake : d.1.toList.take k.succ.val =
            d.1.toList.take k.val ++ [d.1.toList[k.val]'hk] := by
          rw [Fin.val_succ, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
        have hle₁ := d.1.count_D_le_count_U k.val
        have hle₂ := d.1.count_D_le_count_U k.succ.val
        rw [htake, List.count_append, List.count_append] at hle₂ ⊢
        rw [Fin.val_castSucc]
        cases hs : d.1.toList[k.val]'hk with
        | U =>
          rw [hs] at hle₂
          simp only [dyckStepToStep, DyckCatastropheStep.nextHeight?_up, Option.some.injEq]
          have hcU : ([DyckStep.U] : List DyckStep).count .U = 1 := rfl
          have hcD : ([DyckStep.U] : List DyckStep).count .D = 0 := rfl
          rw [hcU, hcD] at hle₂ ⊢; omega
        | D =>
          rw [hs] at hle₂
          simp only [dyckStepToStep]
          have hcU : ([DyckStep.D] : List DyckStep).count .U = 0 := rfl
          have hcD : ([DyckStep.D] : List DyckStep).count .D = 1 := rfl
          rw [hcU, hcD] at hle₂ ⊢
          have hsub : (d.1.toList.take k.val).count .U - (d.1.toList.take k.val).count .D =
              ((d.1.toList.take k.val).count .U - ((d.1.toList.take k.val).count .D + 1)) + 1 := by
            omega
          rw [add_zero, hsub, DyckCatastropheStep.nextHeight?_down_succ] }
  have hend : w₀.endHeight = 0 := by
    rw [DyckCatastropheWalk.endHeight_def]
    dsimp only [w₀]
    rw [Fin.val_last, List.take_of_length_le hlen.le, d.1.count_U_eq_count_D, Nat.sub_self]
  exact ⟨⟨w₀, hend⟩, fun _ ↦ dyckStepToStep_ne_catastrophe _⟩

/-- Equivalence between catastrophe-free excursions of length `2 * n` and `DyckWord`s of
semilength `n`. -/
def dyckCatastropheFreeExcursionEquivDyckWord (n : ℕ) :
    { w : DyckCatastropheExcursion (2 * n) // w.1.IsCatastropheFree } ≃
      { d : DyckWord // d.semilength = n } where
  toFun := walkFreeExcursionToDyckWord n
  invFun := dyckWordToWalkFreeExcursion n
  left_inv w := by
    ext k
    dsimp only [dyckWordToWalkFreeExcursion, walkFreeExcursionToDyckWord, walkToDyckList]
    rw [List.getElem_ofFn, dyckStepToStep_stepToDyckStep (w.2 k)]
  right_inv d := by
    ext1; apply DyckWord.ext
    dsimp only [walkFreeExcursionToDyckWord, dyckWordToWalkFreeExcursion, walkToDyckList]
    have hlen : d.1.toList.length = 2 * n := by rw [← d.1.two_mul_semilength_eq_length, d.2]
    exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [stepToDyckStep_dyckStepToStep]

/-- Catastrophe-free excursions of length `2 * n` are enumerated by the `n`-th Catalan number. -/
theorem card_dyckCatastropheFreeExcursion (n : ℕ) :
    Fintype.card { w : DyckCatastropheExcursion (2 * n) // w.1.IsCatastropheFree } =
      catalan n := by
  rw [Fintype.card_congr (dyckCatastropheFreeExcursionEquivDyckWord n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### 3. Counting Functions and Combinatorial Last-Step Recurrences -/

/-- Number of Dyck walks with catastrophes of length `n` ending at height `i`. -/
def dyckCatastropheCount (n i : ℕ) : ℕ :=
  Fintype.card (DyckCatastropheWalkAt n i)

/-- Unfolding equation for `dyckCatastropheCount`. -/
theorem dyckCatastropheCount_def (n i : ℕ) :
    dyckCatastropheCount n i = Fintype.card (DyckCatastropheWalkAt n i) := by rfl

/-- Total number of open-ended Dyck walks with catastrophes of length `n` (arbitrary final
height). -/
def dyckCatastropheOpenCount (n : ℕ) : ℕ :=
  Fintype.card (DyckCatastropheWalk n)

/-- Unfolding equation for `dyckCatastropheOpenCount`. -/
theorem dyckCatastropheOpenCount_def (n : ℕ) :
    dyckCatastropheOpenCount n = Fintype.card (DyckCatastropheWalk n) := by rfl

/-- At length `0`, the unique walk sits at height `0`. -/
@[simp, grind =]
theorem dyckCatastropheCount_zero (i : ℕ) :
    dyckCatastropheCount 0 i = if i = 0 then 1 else 0 := by
  rw [dyckCatastropheCount]
  split_ifs with hi
  · subst hi
    have huniq : Unique (DyckCatastropheWalkAt 0 0) :=
      { default := ⟨.nil, DyckCatastropheWalk.endHeight_nil⟩
        uniq := fun w ↦ Subtype.ext (Subsingleton.elim w.1 .nil) }
    exact Fintype.card_unique
  · refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨w, hw⟩ ↦ hi ?_⟩
    rw [← hw, Subsingleton.elim w .nil, DyckCatastropheWalk.endHeight_nil]

/-- No walk of length `n` can end at height `i > n`. -/
theorem dyckCatastropheCount_eq_zero_of_lt {n i : ℕ} (h : n < i) :
    dyckCatastropheCount n i = 0 := by
  rw [dyckCatastropheCount, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ Nat.not_le_of_gt h (hw ▸ w.endHeight_le)⟩

private def stepToZero (i : ℕ) : DyckCatastropheStep :=
  if i = 1 then .down else .catastrophe

private theorem stepToZero_nextHeight? {i : ℕ} (hi : 1 ≤ i) :
    (stepToZero i).nextHeight? i = some 0 := by
  dsimp only [stepToZero]; split_ifs with h1
  · subst h1; simp
  · simp [show 2 ≤ i by omega]

private theorem eq_stepToZero_of_nextHeight?_eq_zero {i : ℕ} {s : DyckCatastropheStep}
    (hs : s.nextHeight? i = some 0) : 1 ≤ i ∧ s = stepToZero i := by
  rcases DyckCatastropheStep.nextHeight?_eq_some_iff.mp hs with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h2, _⟩
  · omega
  · exact ⟨by omega, by simp [stepToZero, h]⟩
  · exact ⟨by omega, by simp [stepToZero, show i ≠ 1 by omega]⟩

private def walkAtSuccZeroEquiv (n : ℕ) :
    DyckCatastropheWalkAt (n + 1) 0 ≃
      Σ i : { k : ℕ // k ∈ Finset.Icc 1 (n + 1) }, DyckCatastropheWalkAt n i.1 where
  toFun w :=
    have h0 : w.1.lastStep.nextHeight? w.1.init.endHeight = some 0 := by
      rw [w.1.lastStep_nextHeight?, w.2]
    have h1 : 1 ≤ w.1.init.endHeight := (eq_stepToZero_of_nextHeight?_eq_zero h0).1
    have hle : w.1.init.endHeight ≤ n + 1 := w.1.init.endHeight_le.trans (Nat.le_succ n)
    ⟨⟨w.1.init.endHeight, Finset.mem_Icc.mpr ⟨h1, hle⟩⟩, ⟨w.1.init, rfl⟩⟩
  invFun p :=
    have h1 : 1 ≤ p.1.1 := (Finset.mem_Icc.mp p.1.2).1
    have hs : (stepToZero p.1.1).nextHeight? p.2.1.endHeight = some 0 := by
      rw [p.2.2]; exact stepToZero_nextHeight? h1
    ⟨p.2.1.snoc (stepToZero p.1.1) 0 hs, by simp⟩
  left_inv w := by
    apply Subtype.ext
    have h0 : w.1.lastStep.nextHeight? w.1.init.endHeight = some 0 := by
      rw [w.1.lastStep_nextHeight?, w.2]
    have hstep : w.1.lastStep = stepToZero w.1.init.endHeight :=
      (eq_stepToZero_of_nextHeight?_eq_zero h0).2
    ext k
    refine Fin.lastCases ?_ (fun _ ↦ by simp) k
    rw [DyckCatastropheWalk.snoc_steps_last, ← hstep, DyckCatastropheWalk.lastStep_def]
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨w₀, hw₀⟩⟩
    dsimp only at hw₀ ⊢; subst hw₀; ext <;> simp

/-- Combinatorial recursion at height `0`: every walk of length `n + 1` ending at `0` comes from a
unique walk of length `n` ending at some height `i ∈ [1, n + 1]`. -/
theorem dyckCatastropheCount_succ_zero (n : ℕ) :
    dyckCatastropheCount (n + 1) 0 =
      ∑ i ∈ Finset.Icc 1 (n + 1), dyckCatastropheCount n i := by
  simp only [dyckCatastropheCount]
  rw [Fintype.card_congr (walkAtSuccZeroEquiv n), Fintype.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun i ↦ Fintype.card (DyckCatastropheWalkAt n i))]

private theorem init_endHeight_of_nextHeight?_succ {y i : ℕ} {s : DyckCatastropheStep}
    (hv : s.nextHeight? y = some (i + 1)) :
    (s = .up ∧ y = i) ∨ (s = .down ∧ y = i + 2) := by
  rcases DyckCatastropheStep.nextHeight?_eq_some_iff.mp hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, _, h⟩
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, h⟩
  · omega

private def walkAtSuccSuccEquiv (n i : ℕ) :
    DyckCatastropheWalkAt (n + 1) (i + 1) ≃
      DyckCatastropheWalkAt n i ⊕ DyckCatastropheWalkAt n (i + 2) where
  toFun w :=
    have hv : w.1.lastStep.nextHeight? w.1.init.endHeight = some (i + 1) := by
      rw [w.1.lastStep_nextHeight?, w.2]
    if hup : w.1.lastStep = .up then
      Sum.inl ⟨w.1.init, by
        rcases init_endHeight_of_nextHeight?_succ hv with ⟨_, h⟩ | ⟨hd, _⟩
        · exact h
        · exact absurd hup (by rw [hd]; decide)⟩
    else
      Sum.inr ⟨w.1.init, by
        rcases init_endHeight_of_nextHeight?_succ hv with ⟨hu, _⟩ | ⟨_, h⟩
        · exact absurd hu hup
        · exact h⟩
  invFun
    | .inl w₀ => ⟨w₀.1.snoc .up (i + 1) (by simp [w₀.2]), by simp⟩
    | .inr w₀ => ⟨w₀.1.snoc .down (i + 1) (by simp [w₀.2]), by simp⟩
  left_inv w := by
    have hv : w.1.lastStep.nextHeight? w.1.init.endHeight = some (i + 1) := by
      rw [w.1.lastStep_nextHeight?, w.2]
    dsimp only; split_ifs with hup
    · apply Subtype.ext; ext k
      refine Fin.lastCases ?_ (fun _ ↦ by simp) k
      rw [DyckCatastropheWalk.snoc_steps_last, ← hup, DyckCatastropheWalk.lastStep_def]
    · rcases init_endHeight_of_nextHeight?_succ hv with ⟨hu, _⟩ | ⟨hdown, _⟩
      · exact absurd hu hup
      · apply Subtype.ext; ext k
        refine Fin.lastCases ?_ (fun _ ↦ by simp) k
        rw [DyckCatastropheWalk.snoc_steps_last, ← hdown, DyckCatastropheWalk.lastStep_def]
  right_inv
    | .inl ⟨w₀, hw₀⟩ => by simp
    | .inr ⟨w₀, hw₀⟩ => by simp

/-- Combinatorial recursion at positive height `i + 1`: walks of length `n + 1` ending at `i + 1`
come from height `i` via `.up` or from height `i + 2` via `.down`. -/
theorem dyckCatastropheCount_succ_succ (n i : ℕ) :
    dyckCatastropheCount (n + 1) (i + 1) =
      dyckCatastropheCount n i + dyckCatastropheCount n (i + 2) := by
  simp only [dyckCatastropheCount]
  rw [Fintype.card_congr (walkAtSuccSuccEquiv n i), Fintype.card_sum]

private def walkEquivSigmaWalkAt (n : ℕ) :
    DyckCatastropheWalk n ≃ Σ i : Fin (n + 1), DyckCatastropheWalkAt n i.val where
  toFun w := ⟨⟨w.endHeight, Nat.lt_succ_of_le w.endHeight_le⟩, ⟨w, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨i, hi⟩, ⟨w, hw⟩⟩; dsimp only at hw ⊢; subst hw; rfl

/-- The number of open-ended walks of length `n` is the sum of `dyckCatastropheCount n i` over
`0 ≤ i ≤ n`. -/
theorem dyckCatastropheOpenCount_eq_sum (n : ℕ) :
    dyckCatastropheOpenCount n = ∑ i ∈ Finset.range (n + 1), dyckCatastropheCount n i := by
  rw [dyckCatastropheOpenCount, Fintype.card_congr (walkEquivSigmaWalkAt n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (DyckCatastropheWalkAt n i)) (n + 1)]
  rfl

/-! ### 4. Generating Series and Formal Recursions in `ℚ⟦X⟧` -/

/-- Generating series `f_i(z) = ∑_{n ≥ 0} dyckCatastropheCount n i · z^n` in `ℚ⟦X⟧`. -/
noncomputable def dyckCatastropheSeries (i : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dyckCatastropheCount n i : ℚ)

/-- Unfolding equation for `dyckCatastropheSeries`. -/
theorem dyckCatastropheSeries_def (i : ℕ) :
    dyckCatastropheSeries i = PowerSeries.mk fun n ↦ (dyckCatastropheCount n i : ℚ) := by rfl

@[simp, grind =]
theorem coeff_dyckCatastropheSeries (n i : ℕ) :
    coeff n (dyckCatastropheSeries i) = (dyckCatastropheCount n i : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_dyckCatastropheSeries (i : ℕ) :
    constantCoeff (dyckCatastropheSeries i) = if i = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dyckCatastropheSeries,
    dyckCatastropheCount_zero]
  split_ifs <;> simp

/-- Generating series `∑_{n ≥ 0} dyckCatastropheOpenCount n · z^n` in `ℚ⟦X⟧` for open-ended walks.
-/
noncomputable def dyckCatastropheOpenSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dyckCatastropheOpenCount n : ℚ)

/-- Unfolding equation for `dyckCatastropheOpenSeries`. -/
theorem dyckCatastropheOpenSeries_def :
    dyckCatastropheOpenSeries = PowerSeries.mk fun n ↦ (dyckCatastropheOpenCount n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_dyckCatastropheOpenSeries (n : ℕ) :
    coeff n dyckCatastropheOpenSeries = (dyckCatastropheOpenCount n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_dyckCatastropheOpenSeries :
    constantCoeff dyckCatastropheOpenSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dyckCatastropheOpenSeries,
    dyckCatastropheOpenCount_eq_sum]
  simp

/-- The family `dyckCatastropheSeries` has sum `dyckCatastropheOpenSeries` in `ℚ⟦X⟧`. -/
theorem hasSum_dyckCatastropheSeries :
    HasSum dyckCatastropheSeries dyckCatastropheOpenSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [coeff_dyckCatastropheSeries, coeff_dyckCatastropheOpenSeries,
    dyckCatastropheOpenCount_eq_sum, Nat.cast_sum]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [dyckCatastropheCount_eq_zero_of_lt (Nat.lt_of_succ_le hi), Nat.cast_zero]

/-- The family `i ↦ f_i(z)` is summable in `ℚ⟦X⟧` under the coefficientwise topology. -/
theorem summable_dyckCatastropheSeries : Summable dyckCatastropheSeries :=
  hasSum_dyckCatastropheSeries.summable

/-- The shifted family `i ↦ f_{i + 1}(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_dyckCatastropheSeries_succ :
    Summable (fun i : ℕ ↦ dyckCatastropheSeries (i + 1)) :=
  (summable_nat_add_iff 1).mpr summable_dyckCatastropheSeries

/-- The open-ended generating series equals the formal infinite sum `∑_{i ≥ 0} f_i(z)`. -/
theorem dyckCatastropheOpenSeries_eq_tsum :
    dyckCatastropheOpenSeries = ∑' i : ℕ, dyckCatastropheSeries i :=
  hasSum_dyckCatastropheSeries.tsum_eq.symm

private theorem Icc_one_succ_eq_Ico (n : ℕ) :
    Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
  ext x; simp; omega

/-- Formal generating-function recursion at level `0`: `f_0 = 1 + z ∑_{i ≥ 0} f_{i + 1}`. -/
theorem dyckCatastropheSeries_zero_eq :
    dyckCatastropheSeries 0 = 1 + X * ∑' i : ℕ, dyckCatastropheSeries (i + 1) := by
  have hsum := summable_dyckCatastropheSeries_succ.hasSum
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_dyckCatastropheSeries]
    have hn : HasSum (fun i : ℕ ↦ (dyckCatastropheCount n (i + 1) : ℚ))
        (∑ i ∈ Finset.range (n + 1), (dyckCatastropheCount n (i + 1) : ℚ)) := by
      refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [dyckCatastropheCount_eq_zero_of_lt (by omega), Nat.cast_zero]
    have hsum_n := hsum n
    simp only [coeff_dyckCatastropheSeries] at hsum_n
    rw [hsum_n.unique hn, dyckCatastropheCount_succ_zero, Nat.cast_sum, Icc_one_succ_eq_Ico,
      ← Finset.sum_Ico_add' _ 0 (n + 1) 1, Nat.Ico_zero_eq_range]

/-- Formal generating-function recursion at positive levels: `f_{i + 1} = z f_i + z f_{i + 2}`. -/
theorem dyckCatastropheSeries_succ_eq (i : ℕ) :
    dyckCatastropheSeries (i + 1) =
      X * dyckCatastropheSeries i + X * dyckCatastropheSeries (i + 2) := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, dyckCatastropheCount_succ_succ]

/-! ### 5. Formal Radical `√(1 - 4z^2)`, Kernel Root `r_2(z)`, and Laurent Roots -/

section DyckRadicalPowerSeries

open PowerSeries

/-- The formal power series `√(1 - 4X^2) ∈ ℚ⟦X⟧` with constant coefficient `1`, obtained by
substituting `-X^2` into `TauCeti.sqrtOneAddFour`. -/
noncomputable def sqrtOneSubFourSq : ℚ⟦X⟧ :=
  (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)).subst (-X ^ 2 : ℚ⟦X⟧)

/-- Unfolding equation for `sqrtOneSubFourSq`. -/
theorem sqrtOneSubFourSq_def :
    sqrtOneSubFourSq =
      (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)).subst (-X ^ 2 : ℚ⟦X⟧) := by rfl

private theorem constantCoeff_neg_X_sq : constantCoeff (-X ^ 2 : ℚ⟦X⟧) = 0 := by simp

private theorem hasSubst_neg_X_sq : HasSubst (-X ^ 2 : ℚ⟦X⟧) :=
  .of_constantCoeff_zero' constantCoeff_neg_X_sq

/-- The formal radical `sqrtOneSubFourSq` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_sqrtOneSubFourSq : constantCoeff sqrtOneSubFourSq = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sqrtOneSubFourSq,
    coeff_subst_eq_sum_range _ constantCoeff_neg_X_sq]
  simp

/-- The square of `sqrtOneSubFourSq` is `1 - 4X^2`. -/
@[simp, grind =]
theorem sqrtOneSubFourSq_sq : sqrtOneSubFourSq ^ 2 = 1 - 4 * X ^ 2 := by
  let φ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hasSubst_neg_X_sq
  have hφ : sqrtOneSubFourSq = φ (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)) := by
    rw [sqrtOneSubFourSq, ← coe_substAlgHom hasSubst_neg_X_sq]
  have h14 : PowerSeries.map (Int.castRingHom ℚ) (1 + 4 * X) = (1 + 4 * X : ℚ⟦X⟧) := by
    ext n; simp [map_ofNat]
  rw [hφ, ← map_pow, ← map_pow, TauCeti.sqrtOneAddFour_sq, h14, map_add, map_one]
  have h4X : φ (4 * X) = -4 * X ^ 2 := by
    rw [map_mul, map_ofNat, substAlgHom_X hasSubst_neg_X_sq]
    ring
  rw [h4X]; ring

/-- Uniqueness of the formal square root of `1 - 4X^2` in `ℚ⟦X⟧` with constant coefficient `1`. -/
theorem existsUnique_sq_eq_one_sub_four_X_sq :
    ∃! S : ℚ⟦X⟧, constantCoeff S = 1 ∧ S ^ 2 = 1 - 4 * X ^ 2 := by
  refine ⟨sqrtOneSubFourSq, ⟨constantCoeff_sqrtOneSubFourSq, sqrtOneSubFourSq_sq⟩, ?_⟩
  rintro S ⟨hS, hsq⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans sqrtOneSubFourSq_sq.symm) with h | h
  · exact h
  · have hc := congrArg constantCoeff h
    rw [hS, map_neg, constantCoeff_sqrtOneSubFourSq] at hc
    norm_num at hc

/-- Power-series root `r_2(X) = X C(X^2) ∈ ℚ⟦X⟧` of `X u^2 - u + X = 0` with zero constant term.
-/
noncomputable def dyckCatRoot2Series : ℚ⟦X⟧ :=
  X * (catalanSeries.map (Nat.castRingHom ℚ)).subst (X ^ 2 : ℚ⟦X⟧)

/-- Unfolding equation for `dyckCatRoot2Series`. -/
theorem dyckCatRoot2Series_def :
    dyckCatRoot2Series = X * (catalanSeries.map (Nat.castRingHom ℚ)).subst (X ^ 2 : ℚ⟦X⟧) := by rfl

@[simp, grind =]
theorem constantCoeff_dyckCatRoot2Series : constantCoeff dyckCatRoot2Series = 0 := by
  simp [dyckCatRoot2Series]

/-- Explicit coefficients of `dyckCatRoot2Series`: odd powers `(2k + 1)` carry `catalan k`. -/
theorem coeff_dyckCatRoot2Series (n : ℕ) :
    coeff n dyckCatRoot2Series =
      match n with
      | 0 => 0
      | m + 1 => if 2 ∣ m then (catalan (m / 2) : ℚ) else 0 := by
  cases n with
  | zero => simp [dyckCatRoot2Series]
  | succ m => simp [dyckCatRoot2Series, coeff_succ_X_mul, coeff_subst_X_pow (by decide : 2 ≠ 0)]

/-- `dyckCatRoot2Series` satisfies the quadratic kernel equation `X r_2^2 - r_2 + X = 0`. -/
theorem dyckCatRoot2Series_quad_eq :
    X * dyckCatRoot2Series ^ 2 - dyckCatRoot2Series + X = 0 := by
  have hX2 : HasSubst (X ^ 2 : ℚ⟦X⟧) := .X_pow (by decide : 2 ≠ 0)
  have hcat := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  have hsub := congrArg (PowerSeries.subst (X ^ 2 : ℚ⟦X⟧)) hcat
  rw [subst_add hX2, subst_mul hX2, subst_pow hX2, subst_X hX2, subst_one] at hsub
  rw [dyckCatRoot2Series]
  linear_combination X * hsub

/-- Relation `2 X r_2(X) = 1 - √(1 - 4X^2)` in `ℚ⟦X⟧`. -/
theorem two_mul_X_mul_dyckCatRoot2Series :
    2 * X * dyckCatRoot2Series = 1 - sqrtOneSubFourSq := by
  have huniq := (existsUnique_sq_eq_one_sub_four_X_sq).unique
    (y₁ := 1 - 2 * X * dyckCatRoot2Series) (y₂ := sqrtOneSubFourSq)
    ⟨by simp, by linear_combination 4 * X * dyckCatRoot2Series_quad_eq⟩
    ⟨constantCoeff_sqrtOneSubFourSq, sqrtOneSubFourSq_sq⟩
  rw [← huniq]; ring

/-- Explicit coefficients of `sqrtOneSubFourSq` in terms of Catalan numbers. -/
theorem coeff_sqrtOneSubFourSq (n : ℕ) :
    coeff n sqrtOneSubFourSq =
      if n = 0 then 1
      else if 2 ∣ n then -2 * (catalan (n / 2 - 1) : ℚ)
      else 0 := by
  have heq : sqrtOneSubFourSq = 1 - 2 * (X * dyckCatRoot2Series) := by
    linear_combination two_mul_X_mul_dyckCatRoot2Series
  rw [heq]
  rcases n with _ | _ | m
  · simp
  · simp [coeff_succ_X_mul]
  · have hc2 : coeff (m + 2) (1 - 2 * (X * dyckCatRoot2Series)) =
        -2 * coeff (m + 1) dyckCatRoot2Series := by
      rw [map_sub, coeff_one, ite_eq_right (by omega), zero_sub,
        ← map_ofNat C 2, coeff_C_mul, coeff_succ_X_mul]
      ring
    rw [hc2, coeff_dyckCatRoot2Series]
    have hdvd : (2 ∣ m + 2) ↔ (2 ∣ m) := Nat.dvd_add_self_right
    have hdiv : (m + 2) / 2 - 1 = m / 2 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hdvd, hdiv]
    split_ifs <;> ring

end DyckRadicalPowerSeries

section DyckRadicalLaurent

open PowerSeries LaurentSeries

private theorem two_ne_zero_ps : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at hc
  norm_num at hc

private theorem two_ne_zero_ls : (2 : ℚ⸨X⸩) ≠ 0 := by
  intro h
  apply two_ne_zero_ps
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simpa only [map_ofNat, map_zero] using h

private theorem coe_X_ne_zero : ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ 0 := by
  intro h
  apply PowerSeries.X_ne_zero (R := ℚ)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simpa only [map_zero] using h

private theorem two_mul_coe_X_ne_zero : 2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ 0 :=
  mul_ne_zero two_ne_zero_ls coe_X_ne_zero

/-- The singular root `r_1(z) = (1 + √(1 - 4z^2)) / (2z) ∈ ℚ⸨X⸩` of the kernel quadratic. -/
noncomputable def dyckCatRoot1 : ℚ⸨X⸩ :=
  (1 + (sqrtOneSubFourSq : ℚ⸨X⸩)) / (2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩))

/-- Unfolding equation for `dyckCatRoot1`. -/
theorem dyckCatRoot1_def :
    dyckCatRoot1 = (1 + (sqrtOneSubFourSq : ℚ⸨X⸩)) / (2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩)) := by rfl

/-- The analytic root `r_2(z) = (1 - √(1 - 4z^2)) / (2z) ∈ ℚ⸨X⸩` of the kernel quadratic. -/
noncomputable def dyckCatRoot2 : ℚ⸨X⸩ :=
  (1 - (sqrtOneSubFourSq : ℚ⸨X⸩)) / (2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩))

/-- Unfolding equation for `dyckCatRoot2`. -/
theorem dyckCatRoot2_def :
    dyckCatRoot2 = (1 - (sqrtOneSubFourSq : ℚ⸨X⸩)) / (2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩)) := by rfl

/-- The Laurent root `dyckCatRoot1` is nonzero in `ℚ⸨X⸩`. -/
theorem dyckCatRoot1_ne_zero : dyckCatRoot1 ≠ 0 := by
  refine div_ne_zero ?_ two_mul_coe_X_ne_zero
  have h1 : (1 + sqrtOneSubFourSq : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    norm_num [constantCoeff_sqrtOneSubFourSq] at hc
  intro h; apply h1
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simpa only [map_add, map_one, map_zero] using h

/-- The coercion of `dyckCatRoot2Series` into `ℚ⸨X⸩` equals `dyckCatRoot2`. -/
@[simp, grind =]
theorem coe_dyckCatRoot2Series : ((dyckCatRoot2Series : ℚ⟦X⟧) : ℚ⸨X⸩) = dyckCatRoot2 := by
  rw [dyckCatRoot2, eq_div_iff two_mul_coe_X_ne_zero]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) two_mul_X_mul_dyckCatRoot2Series
  simp only [map_mul, map_sub, map_one, map_ofNat] at h
  linear_combination h

/-- The two kernel roots in `ℚ⸨X⸩` are reciprocals: `r_1(z) r_2(z) = 1`. -/
@[simp, grind =]
theorem dyckCatRoot1_mul_dyckCatRoot2 : dyckCatRoot1 * dyckCatRoot2 = 1 := by
  have hsq : (sqrtOneSubFourSq : ℚ⸨X⸩) ^ 2 = 1 - 4 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) sqrtOneSubFourSq_sq
    simpa only [map_pow, map_sub, map_one, map_mul, map_ofNat] using h
  have h2x := two_mul_coe_X_ne_zero
  rw [dyckCatRoot1, dyckCatRoot2, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h2x h2x)]
  linear_combination -hsq

/-- Factorization `z (u - r_1)(u - r_2) = z u^2 - u + z` of the kernel polynomial over `ℚ⸨X⸩`. -/
theorem dyckCatKernel_factor (u : ℚ⸨X⸩) :
    ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * (u - dyckCatRoot1) * (u - dyckCatRoot2) =
      ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * u ^ 2 - u + ((X : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have hsum : ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * (dyckCatRoot1 + dyckCatRoot2) = 1 := by
    rw [dyckCatRoot1, dyckCatRoot2, ← add_div, mul_div_assoc',
      div_eq_one_iff_eq two_mul_coe_X_ne_zero]
    ring
  linear_combination -u * hsum + ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * dyckCatRoot1_mul_dyckCatRoot2

end DyckRadicalLaurent

/-! ### 6. Bivariate Generating Function, Kernel Cancellation, and Closed Forms -/

section DyckClosedForms

open PowerSeries LaurentSeries

/-- Bivariate generating series `F(u, z) = ∑_{k ≥ 0} f_{k + 1}(z) u^k` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def dyckCatBivariate : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun k ↦ dyckCatastropheSeries (k + 1)

/-- Unfolding equation for `dyckCatBivariate`. -/
theorem dyckCatBivariate_def :
    dyckCatBivariate = PowerSeries.mk fun k ↦ dyckCatastropheSeries (k + 1) := by rfl

@[simp, grind =]
theorem coeff_dyckCatBivariate (k : ℕ) :
    PowerSeries.coeff k dyckCatBivariate = dyckCatastropheSeries (k + 1) :=
  PowerSeries.coeff_mk k _

@[simp, grind =]
theorem constantCoeff_dyckCatBivariate :
    PowerSeries.constantCoeff dyckCatBivariate = dyckCatastropheSeries 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dyckCatBivariate]

/-- Uncancelled bivariate kernel equation
`(z u^2 - u + z) F(u, z) = z f_1(z) - z f_0(z) u` in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem dyckCatBivariate_kernel_eq :
    (PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - PowerSeries.X + PowerSeries.C (X : ℚ⟦X⟧)) *
        dyckCatBivariate =
      PowerSeries.C (X * dyckCatastropheSeries 1) -
        PowerSeries.C (X * dyckCatastropheSeries 0) * PowerSeries.X := by
  refine PowerSeries.ext fun k ↦ ?_
  rcases k with _ | _ | k
  · simp [add_mul, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have h0 := dyckCatastropheSeries_succ_eq 0
    rw [add_mul, sub_mul, map_add, map_sub, PowerSeries.coeff_C_mul, mul_assoc,
      PowerSeries.coeff_C_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, mul_zero, zero_sub, coeff_dyckCatBivariate,
      coeff_dyckCatBivariate, map_sub, PowerSeries.coeff_C, ite_eq_right (by omega),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, zero_sub]
    change -(dyckCatastropheSeries (0 + 1)) + X * dyckCatastropheSeries (0 + 2) =
      -(X * dyckCatastropheSeries 0)
    rw [h0]; ring
  · have hk := dyckCatastropheSeries_succ_eq (k + 1)
    rw [add_mul, sub_mul, map_add, map_sub, PowerSeries.coeff_C_mul, mul_assoc,
      PowerSeries.coeff_C_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_dyckCatBivariate,
      coeff_dyckCatBivariate, coeff_dyckCatBivariate, map_sub, PowerSeries.coeff_C,
      ite_eq_right (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by omega), mul_zero, sub_self]
    change X * dyckCatastropheSeries (k + 1) - dyckCatastropheSeries (k + 1 + 1) +
      X * dyckCatastropheSeries (k + 1 + 2) = 0
    rw [hk]; ring

/-- Denominator-free factorization of the bivariate kernel `z u^2 - u + z` in `(ℚ⟦X⟧)⟦X⟧`:
`z u^2 - u + z = (1 - z r_2)(r_2 - u)(1 - r_2 u)`. -/
theorem dyckCatKernel_bivariate_factor :
    (PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - PowerSeries.X +
        PowerSeries.C (X : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) =
      PowerSeries.C (1 - X * dyckCatRoot2Series) *
        (PowerSeries.C dyckCatRoot2Series - PowerSeries.X) *
        (1 - PowerSeries.C dyckCatRoot2Series * PowerSeries.X) := by
  have hquad : (1 - X * dyckCatRoot2Series) * dyckCatRoot2Series = X := by
    linear_combination -dyckCatRoot2Series_quad_eq
  have hCquad : PowerSeries.C (1 - X * dyckCatRoot2Series) *
      PowerSeries.C dyckCatRoot2Series = (PowerSeries.C (X : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) := by
    rw [← map_mul, hquad]
  have h1 : (1 : (ℚ⟦X⟧)⟦X⟧) =
      PowerSeries.C (1 - X * dyckCatRoot2Series) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.C dyckCatRoot2Series := by
    rw [← map_mul, ← map_add]; simp
  calc
    (PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - PowerSeries.X +
        PowerSeries.C (X : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧)
      = PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - 1 * PowerSeries.X +
          PowerSeries.C (X : ℚ⟦X⟧) := by ring
    _ = (PowerSeries.C dyckCatRoot2Series - PowerSeries.X) *
          (PowerSeries.C (1 - X * dyckCatRoot2Series) -
            PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X) := by rw [h1, ← hCquad]; ring
    _ = PowerSeries.C (1 - X * dyckCatRoot2Series) *
          (PowerSeries.C dyckCatRoot2Series - PowerSeries.X) *
          (1 - PowerSeries.C dyckCatRoot2Series * PowerSeries.X) := by rw [← hCquad]; ring

private theorem eq_C_of_C_sub_X_mul_eq {r a b : ℚ⟦X⟧} (hr : constantCoeff r = 0)
    {H : (ℚ⟦X⟧)⟦X⟧}
    (hH : (PowerSeries.C r - PowerSeries.X) * H = PowerSeries.C a - PowerSeries.C b * PowerSeries.X)
    : H = PowerSeries.C b ∧ a = r * b := by
  have hrec (k : ℕ) : PowerSeries.coeff (k + 1) H = r * PowerSeries.coeff (k + 2) H := by
    have hk := congrArg (PowerSeries.coeff (k + 2)) hH
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, sub_self, sub_eq_zero] at hk
    exact hk.symm
  have hpow (k m : ℕ) : PowerSeries.coeff (k + 1) H = r ^ m * PowerSeries.coeff (k + 1 + m) H := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [hrec k, ih (k + 1), pow_succ', mul_assoc]
      exact congrArg (fun d ↦ r * (r ^ m * PowerSeries.coeff d H)) (by omega)
  have hzero (k : ℕ) : PowerSeries.coeff (k + 1) H = 0 := by
    ext n
    have hdvd : X ^ (n + 1) ∣ PowerSeries.coeff (k + 1) H := by
      rw [hpow k (n + 1)]
      exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hr) (n + 1)).mul_right _
    simpa using PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  have hH_eq : H = PowerSeries.C (PowerSeries.coeff 0 H) := by
    ext (_ | k); · simp
    · simp [hzero k]
  have hc1 := congrArg (PowerSeries.coeff 1) hH
  rw [hH_eq] at hc1
  simp only [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, mul_zero, zero_sub, PowerSeries.coeff_X,
    mul_one, neg_inj] at hc1
  have hc0 := congrArg (PowerSeries.constantCoeff) hH
  rw [hH_eq, hc1] at hc0
  simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, sub_zero] at hc0
  exact ⟨hH_eq.trans (congrArg PowerSeries.C hc1), hc0.symm⟩

/-- Kernel cancellation at `dyckCatRoot2Series` (`constantCoeff = 0`): `f_1(z) = f_0(z) r_2(z)`. -/
theorem dyckCatastropheSeries_one_eq :
    dyckCatastropheSeries 1 = dyckCatastropheSeries 0 * dyckCatRoot2Series := by
  have hker := dyckCatBivariate_kernel_eq
  rw [dyckCatKernel_bivariate_factor] at hker
  have hassoc : (PowerSeries.C dyckCatRoot2Series - PowerSeries.X) *
      (PowerSeries.C (1 - X * dyckCatRoot2Series) *
        (1 - PowerSeries.C dyckCatRoot2Series * PowerSeries.X) * dyckCatBivariate) =
      PowerSeries.C (X * dyckCatastropheSeries 1) -
        PowerSeries.C (X * dyckCatastropheSeries 0) * PowerSeries.X := by
    linear_combination hker
  have h := (eq_C_of_C_sub_X_mul_eq constantCoeff_dyckCatRoot2Series hassoc).2
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  linear_combination h

/-- Reduced bivariate equation after cancelling `r_2(z) - u`:
`(1 - r_2(z) u) F(u, z) = f_0(z) r_2(z)`. -/
theorem dyckCatBivariate_reduced_eq :
    (1 - PowerSeries.C dyckCatRoot2Series * PowerSeries.X) * dyckCatBivariate =
      PowerSeries.C (dyckCatastropheSeries 0 * dyckCatRoot2Series) := by
  have hker := dyckCatBivariate_kernel_eq
  rw [dyckCatKernel_bivariate_factor] at hker
  have hassoc : (PowerSeries.C dyckCatRoot2Series - PowerSeries.X) *
      (PowerSeries.C (1 - X * dyckCatRoot2Series) *
        ((1 - PowerSeries.C dyckCatRoot2Series * PowerSeries.X) * dyckCatBivariate)) =
      PowerSeries.C (X * dyckCatastropheSeries 1) -
        PowerSeries.C (X * dyckCatastropheSeries 0) * PowerSeries.X := by
    linear_combination hker
  have hH := (eq_C_of_C_sub_X_mul_eq constantCoeff_dyckCatRoot2Series hassoc).1
  have hquad : X = (1 - X * dyckCatRoot2Series) * dyckCatRoot2Series := by
    linear_combination dyckCatRoot2Series_quad_eq
  have hRHS : PowerSeries.C (X * dyckCatastropheSeries 0) =
      (PowerSeries.C (1 - X * dyckCatRoot2Series) : (ℚ⟦X⟧)⟦X⟧) *
        PowerSeries.C (dyckCatastropheSeries 0 * dyckCatRoot2Series) := by
    rw [← map_mul]; congr 1; linear_combination dyckCatastropheSeries 0 * hquad
  rw [hRHS] at hH
  have hne : (PowerSeries.C (1 - X * dyckCatRoot2Series) : (ℚ⟦X⟧)⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg (fun G ↦ constantCoeff (PowerSeries.constantCoeff G)) h0
    simp at hc
  exact mul_left_cancel₀ hne hH

/-- Formal power-series level formula for all heights `i ≥ 0`: `f_i(z) = f_0(z) r_2(z)^i`. -/
theorem dyckCatastropheSeries_eq_mul_pow (i : ℕ) :
    dyckCatastropheSeries i = dyckCatastropheSeries 0 * dyckCatRoot2Series ^ i := by
  cases i with
  | zero => simp
  | succ k =>
    have hgeom := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one dyckCatRoot2Series
    have hsol : dyckCatBivariate =
        PowerSeries.mk (fun m ↦ dyckCatRoot2Series ^ m) *
          PowerSeries.C (dyckCatastropheSeries 0 * dyckCatRoot2Series) := by
      rw [← dyckCatBivariate_reduced_eq, ← mul_assoc, hgeom, one_mul]
    have hk := congrArg (PowerSeries.coeff k) hsol
    rw [coeff_dyckCatBivariate, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at hk
    rw [hk, pow_succ', mul_assoc]

/-- Laurent-series level formula for all heights `i ≥ 0`: `f_i(z) = f_0(z) / r_1(z)^i` in `ℚ⸨X⸩`. -/
theorem coe_dyckCatastropheSeries_eq_div_pow (i : ℕ) :
    (dyckCatastropheSeries i : ℚ⸨X⸩) = (dyckCatastropheSeries 0 : ℚ⸨X⸩) / dyckCatRoot1 ^ i := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (dyckCatastropheSeries_eq_mul_pow i)
  simp only [map_mul, map_pow] at h
  have hr2 : dyckCatRoot2 = dyckCatRoot1⁻¹ :=
    eq_inv_of_mul_eq_one_right dyckCatRoot1_mul_dyckCatRoot2
  rw [h, coe_dyckCatRoot2Series, hr2, inv_pow, div_eq_mul_inv]

/-- The denominator `2 (1 - X - 2X^2 - X^3)` has nonzero constant coefficient `2`, hence is a unit
in `ℚ⟦X⟧`. -/
theorem constantCoeff_dyckCatDenom_ne_zero :
    constantCoeff (2 * (1 - X - 2 * X ^ 2 - X ^ 3) : ℚ⟦X⟧) ≠ 0 := by
  simp [map_ofNat]

private theorem dyckCatDenom_ne_zero : (2 * (1 - X - 2 * X ^ 2 - X ^ 3) : ℚ⟦X⟧) ≠ 0 := by
  intro h; exact constantCoeff_dyckCatDenom_ne_zero (by rw [h, map_zero])

private theorem coe_dyckCatDenom_ne_zero :
    (2 * (1 - ((X : ℚ⟦X⟧) : ℚ⸨X⸩) - 2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 -
      ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 3) : ℚ⸨X⸩) ≠ 0 := by
  intro h; apply dyckCatDenom_ne_zero
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat, map_zero] using h

private theorem two_mul_X_ne_zero : (2 * X : ℚ⟦X⟧) ≠ 0 := by
  refine mul_ne_zero ?_ PowerSeries.X_ne_zero
  intro h
  have hc := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at hc
  norm_num at hc

private theorem one_sub_mul_dyckCatastropheSeries_zero :
    (1 - (1 + X) * dyckCatRoot2Series) * dyckCatastropheSeries 0 = 1 - dyckCatRoot2Series := by
  have hgeom := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    constantCoeff_dyckCatRoot2Series
  have hinv := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
    constantCoeff_dyckCatRoot2Series
  have htsum : (∑' i : ℕ, dyckCatastropheSeries (i + 1)) =
      dyckCatastropheSeries 0 * dyckCatRoot2Series * ∑' i : ℕ, dyckCatRoot2Series ^ i := by
    have hfun : (fun i : ℕ ↦ dyckCatastropheSeries (i + 1)) =
        fun i : ℕ ↦ (dyckCatastropheSeries 0 * dyckCatRoot2Series) * dyckCatRoot2Series ^ i := by
      funext i; rw [dyckCatastropheSeries_eq_mul_pow (i + 1), pow_succ', mul_assoc]
    rw [hfun]
    exact (hgeom.hasSum.mul_left (dyckCatastropheSeries 0 * dyckCatRoot2Series)).tsum_eq
  have h0 := dyckCatastropheSeries_zero_eq
  rw [htsum] at h0
  linear_combination
    (1 - dyckCatRoot2Series) * h0 + X * dyckCatastropheSeries 0 * dyckCatRoot2Series * hinv

/-- Linear equation for `f_0(z)` obtained by substituting `f_i = f_0 r_2^i` (`main.tex`, L247):
`f_0 = 1 + z f_0 r_2 (1 - r_2)⁻¹` in `ℚ⟦X⟧`. -/
theorem dyckCatastropheSeries_zero_root_eq :
    dyckCatastropheSeries 0 =
      1 + X * dyckCatastropheSeries 0 * dyckCatRoot2Series * (1 - dyckCatRoot2Series)⁻¹ := by
  have h1r : constantCoeff (1 - dyckCatRoot2Series) ≠ 0 := by simp
  have hlin : (1 - dyckCatRoot2Series) * dyckCatastropheSeries 0 =
      (1 - dyckCatRoot2Series) + X * dyckCatastropheSeries 0 * dyckCatRoot2Series := by
    linear_combination one_sub_mul_dyckCatastropheSeries_zero
  have hmul := congrArg (· * (1 - dyckCatRoot2Series)⁻¹) hlin
  rw [mul_right_comm, mul_comm (1 - dyckCatRoot2Series), PowerSeries.inv_mul_cancel _ h1r,
    one_mul, add_mul, PowerSeries.mul_inv_cancel _ h1r] at hmul
  exact hmul

/-- Linear equation for `f_0(z)` in `ℚ⸨X⸩`: `f_0 = 1 + z f_0 r_2 / (1 - r_2)`. -/
theorem coe_dyckCatastropheSeries_zero_root_eq :
    (dyckCatastropheSeries 0 : ℚ⸨X⸩) =
      1 + ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * (dyckCatastropheSeries 0 : ℚ⸨X⸩) * dyckCatRoot2 /
        (1 - dyckCatRoot2) := by
  have h1r : 1 - dyckCatRoot2 ≠ 0 := by
    intro h0
    have hps : (1 - dyckCatRoot2Series : ℚ⟦X⟧) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      simpa only [map_sub, map_one, coe_dyckCatRoot2Series, map_zero] using h0
    have hc := congrArg constantCoeff hps
    simp at hc
  have hlin := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) one_sub_mul_dyckCatastropheSeries_zero
  simp only [map_mul, map_sub, map_add, map_one, coe_dyckCatRoot2Series] at hlin
  field_simp
  linear_combination hlin

/-- Polynomial-radical equation for `f_0(z)` in `ℚ⟦X⟧` prior to inverting the denominator. -/
theorem dyckCatastropheSeries_zero_mul_denom :
    dyckCatastropheSeries 0 * (2 * (1 - X - 2 * X ^ 2 - X ^ 3)) =
      2 - 3 * X - 2 * X ^ 2 + X * sqrtOneSubFourSq := by
  have hf0 := one_sub_mul_dyckCatastropheSeries_zero
  have h2zr2 := two_mul_X_mul_dyckCatRoot2Series
  have hSsq := sqrtOneSubFourSq_sq
  apply mul_left_cancel₀ two_mul_X_ne_zero
  set A : ℚ⟦X⟧ := (1 + X) * sqrtOneSubFourSq + (1 - X)
  suffices h : 2 * X * (dyckCatastropheSeries 0 * (2 * (1 - X - 2 * X ^ 2 - X ^ 3))) -
      2 * X * (2 - 3 * X - 2 * X ^ 2 + X * sqrtOneSubFourSq) = 0 from sub_eq_zero.mp h
  linear_combination
    2 * X * A * hf0 + A * ((1 + X) * dyckCatastropheSeries 0 - 1) * h2zr2 +
      (1 + X) * (1 - (1 + X) * dyckCatastropheSeries 0) * hSsq

/-- Closed-form generating function for excursions with catastrophes (`f_0(z)`) in `ℚ⟦X⟧`. -/
theorem dyckCatastropheSeries_zero_closedForm :
    dyckCatastropheSeries 0 =
      (2 - 3 * X - 2 * X ^ 2 + X * sqrtOneSubFourSq) *
        (2 * (1 - X - 2 * X ^ 2 - X ^ 3))⁻¹ := by
  rw [← dyckCatastropheSeries_zero_mul_denom, mul_assoc,
    PowerSeries.mul_inv_cancel _ constantCoeff_dyckCatDenom_ne_zero, mul_one]

/-- Closed-form generating function for excursions with catastrophes (`f_0(z)`) in `ℚ⸨X⸩`. -/
theorem coe_dyckCatastropheSeries_zero_closedForm :
    (dyckCatastropheSeries 0 : ℚ⸨X⸩) =
      (2 - 3 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) - 2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 +
          ((X : ℚ⟦X⟧) : ℚ⸨X⸩) * (sqrtOneSubFourSq : ℚ⸨X⸩)) /
        (2 * (1 - ((X : ℚ⟦X⟧) : ℚ⸨X⸩) - 2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 -
          ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 3)) := by
  rw [eq_div_iff coe_dyckCatDenom_ne_zero]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) dyckCatastropheSeries_zero_mul_denom
  simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat] using h

private theorem one_sub_mul_dyckCatastropheOpenSeries :
    (1 - (1 + X) * dyckCatRoot2Series) * dyckCatastropheOpenSeries = 1 := by
  have hgeom := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    constantCoeff_dyckCatRoot2Series
  have hinv := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
    constantCoeff_dyckCatRoot2Series
  have hM : dyckCatastropheOpenSeries =
      dyckCatastropheSeries 0 * ∑' i : ℕ, dyckCatRoot2Series ^ i := by
    have hts : (∑' i : ℕ, dyckCatastropheSeries i) =
        ∑' i : ℕ, dyckCatastropheSeries 0 * dyckCatRoot2Series ^ i :=
      congrArg tsum (funext dyckCatastropheSeries_eq_mul_pow)
    rw [dyckCatastropheOpenSeries_eq_tsum, hts]
    exact (hgeom.hasSum.mul_left (dyckCatastropheSeries 0)).tsum_eq
  have h1r : (1 - dyckCatRoot2Series) * dyckCatastropheOpenSeries = dyckCatastropheSeries 0 := by
    rw [hM]; linear_combination dyckCatastropheSeries 0 * hinv
  have hne : (1 - dyckCatRoot2Series : ℚ⟦X⟧) ≠ 0 := by
    intro h0; have hc := congrArg constantCoeff h0; simp at hc
  apply mul_left_cancel₀ hne
  linear_combination
    (1 - (1 + X) * dyckCatRoot2Series) * h1r + one_sub_mul_dyckCatastropheSeries_zero

/-- Polynomial-radical equation for `dyckCatastropheOpenSeries` in `ℚ⟦X⟧` prior to inverting the
denominator. -/
theorem dyckCatastropheOpenSeries_mul_denom :
    dyckCatastropheOpenSeries * (2 * (1 - X - 2 * X ^ 2 - X ^ 3)) =
      1 - X + (1 + X) * sqrtOneSubFourSq := by
  have hM := one_sub_mul_dyckCatastropheOpenSeries
  have h2zr2 := two_mul_X_mul_dyckCatRoot2Series
  have hSsq := sqrtOneSubFourSq_sq
  apply mul_left_cancel₀ two_mul_X_ne_zero
  set A : ℚ⟦X⟧ := (1 + X) * sqrtOneSubFourSq + (1 - X)
  suffices h : 2 * X * (dyckCatastropheOpenSeries * (2 * (1 - X - 2 * X ^ 2 - X ^ 3))) -
      2 * X * (1 - X + (1 + X) * sqrtOneSubFourSq) = 0 from sub_eq_zero.mp h
  linear_combination
    2 * X * A * hM + A * (1 + X) * dyckCatastropheOpenSeries * h2zr2 -
      (1 + X) ^ 2 * dyckCatastropheOpenSeries * hSsq

/-- Closed-form generating function for open-ended Dyck walks with catastrophes in `ℚ⟦X⟧`. -/
theorem dyckCatastropheOpenSeries_closedForm :
    dyckCatastropheOpenSeries =
      (1 - X + (1 + X) * sqrtOneSubFourSq) *
        (2 * (1 - X - 2 * X ^ 2 - X ^ 3))⁻¹ := by
  rw [← dyckCatastropheOpenSeries_mul_denom, mul_assoc,
    PowerSeries.mul_inv_cancel _ constantCoeff_dyckCatDenom_ne_zero, mul_one]

/-- Closed-form generating function for open-ended Dyck walks with catastrophes in `ℚ⸨X⸩`. -/
theorem coe_dyckCatastropheOpenSeries_closedForm :
    (dyckCatastropheOpenSeries : ℚ⸨X⸩) =
      (1 - ((X : ℚ⟦X⟧) : ℚ⸨X⸩) +
          (1 + ((X : ℚ⟦X⟧) : ℚ⸨X⸩)) * (sqrtOneSubFourSq : ℚ⸨X⸩)) /
        (2 * (1 - ((X : ℚ⟦X⟧) : ℚ⸨X⸩) - 2 * ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2 -
          ((X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 3)) := by
  rw [eq_div_iff coe_dyckCatDenom_ne_zero]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) dyckCatastropheOpenSeries_mul_denom
  simpa only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat] using h

/-! ### 7. Explicit Initial Counts and OEIS Coefficient Expansions (`A224747`, `A274115`) -/

private def dyckCatDP : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (List.range (n + 1)).foldl (fun acc k ↦ acc + dyckCatDP n (k + 1)) 0
  | n + 1, i + 1 => dyckCatDP n i + dyckCatDP n (i + 2)

private theorem foldl_range_add (f : ℕ → ℕ) :
    ∀ m : ℕ, (List.range m).foldl (fun acc k ↦ acc + f k) 0 = ∑ k ∈ Finset.range m, f k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, foldl_range_add f m]

private theorem dyckCatastropheCount_eq_dp : ∀ n i : ℕ, dyckCatastropheCount n i = dyckCatDP n i
  | 0, 0 => by simp [dyckCatDP]
  | 0, i + 1 => by simp [dyckCatDP]
  | n + 1, 0 => by
    rw [dyckCatastropheCount_succ_zero, dyckCatDP, foldl_range_add, Icc_one_succ_eq_Ico,
      ← Finset.sum_Ico_add' _ 0 (n + 1) 1, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun k _ ↦ dyckCatastropheCount_eq_dp n (k + 1)
  | n + 1, i + 1 => by
    rw [dyckCatastropheCount_succ_succ, dyckCatDP, dyckCatastropheCount_eq_dp n i,
      dyckCatastropheCount_eq_dp n (i + 2)]

private def dyckCatOpenDP (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc i ↦ acc + dyckCatDP n i) 0

private theorem dyckCatastropheOpenCount_eq_openDP (n : ℕ) :
    dyckCatastropheOpenCount n = dyckCatOpenDP n := by
  rw [dyckCatastropheOpenCount_eq_sum, dyckCatOpenDP, foldl_range_add]
  exact Finset.sum_congr rfl fun i _ ↦ dyckCatastropheCount_eq_dp n i

/-- Explicit values of `dyckCatastropheCount n 0` for `0 ≤ n ≤ 13` (OEIS `A224747`). -/
theorem map_dyckCatastropheCount_zero_range :
    List.map (fun n ↦ dyckCatastropheCount n 0) (List.range 14) =
      [1, 0, 1, 1, 3, 5, 12, 23, 52, 105, 232, 480, 1049, 2199] := by
  have h : List.map (fun n ↦ dyckCatastropheCount n 0) (List.range 14) =
      List.map (fun n ↦ dyckCatDP n 0) (List.range 14) :=
    List.map_congr_left fun n _ ↦ dyckCatastropheCount_eq_dp n 0
  rw [h]; rfl

/-- Power-series expansion coefficients of `dyckCatastropheSeries 0` for `0 ≤ n ≤ 13`
(OEIS `A224747`). -/
theorem map_coeff_dyckCatastropheSeries_zero_range :
    List.map (fun n ↦ coeff n (dyckCatastropheSeries 0)) (List.range 14) =
      [1, 0, 1, 1, 3, 5, 12, 23, 52, 105, 232, 480, 1049, 2199] := by
  have h := congrArg (List.map (Nat.cast : ℕ → ℚ)) map_dyckCatastropheCount_zero_range
  simpa [List.map_map, Function.comp_def] using h

/-- Explicit values of `dyckCatastropheOpenCount n` for `0 ≤ n ≤ 10`. -/
theorem map_dyckCatastropheOpenCount_range :
    List.map dyckCatastropheOpenCount (List.range 11) =
      [1, 1, 2, 4, 8, 17, 35, 75, 157, 337, 712] := by
  have h : List.map dyckCatastropheOpenCount (List.range 11) =
      List.map dyckCatOpenDP (List.range 11) :=
    List.map_congr_left fun n _ ↦ dyckCatastropheOpenCount_eq_openDP n
  rw [h]; rfl

/-- Power-series expansion coefficients of `dyckCatastropheOpenSeries` for `0 ≤ n ≤ 10`. -/
theorem map_coeff_dyckCatastropheOpenSeries_range :
    List.map (fun n ↦ coeff n dyckCatastropheOpenSeries) (List.range 11) =
      [1, 1, 2, 4, 8, 17, 35, 75, 157, 337, 712] := by
  have h := congrArg (List.map (Nat.cast : ℕ → ℚ)) map_dyckCatastropheOpenCount_range
  simpa [List.map_map, Function.comp_def] using h

/-- Power-series expansion coefficients of `1 + X * dyckCatastropheOpenSeries` for `0 ≤ n ≤ 11`
(OEIS `A274115`). -/
theorem map_coeff_one_add_X_mul_dyckCatastropheOpenSeries_range :
    List.map (fun n ↦ coeff n (1 + X * dyckCatastropheOpenSeries)) (List.range 12) =
      [1, 1, 1, 2, 4, 8, 17, 35, 75, 157, 337, 712] := by
  have hrange : List.range 12 = 0 :: List.map Nat.succ (List.range 11) := rfl
  have hstep (n : ℕ) : coeff (n + 1) (1 + X * dyckCatastropheOpenSeries) =
      coeff n dyckCatastropheOpenSeries := by simp [PowerSeries.coeff_succ_X_mul]
  have h0 : coeff 0 (1 + X * dyckCatastropheOpenSeries) = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hrange, List.map_cons, List.map_map, h0]
  have htail : List.map ((fun n ↦ coeff n (1 + X * dyckCatastropheOpenSeries)) ∘ Nat.succ)
      (List.range 11) = List.map (fun n ↦ coeff n dyckCatastropheOpenSeries) (List.range 11) :=
    List.map_congr_left fun n _ ↦ hstep n
  rw [htail, map_coeff_dyckCatastropheOpenSeries_range]

end DyckClosedForms

end Papers.arxiv_2201_02518
