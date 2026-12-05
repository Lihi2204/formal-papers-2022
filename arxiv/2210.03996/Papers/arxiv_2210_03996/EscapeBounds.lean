module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03996.Lyapunov

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pisot Escape Bounds for Companion-Matrix Synchronized Automata

This module defines the linear state-map operators `opD`, `opE`, `opF`, `opX`, and `opY` on
`ℤ × ℤ × ℤ` corresponding to the prefix letter counts (`D`, `E`, `F`) and the combinatorial game
sequences (`X`, `Y`), and proves uniform Pisot escape-window bounds on every pair of `No111`
prefixes extending to an accepted pair.

Specifically, whenever `w ++ u` and `z ++ v` satisfy `List.No111` with `|u| = |v|` and the final
companion discrepancy `ds_end := List.tribState (z ++ v) - L (List.tribState (w ++ u))` has
`tribValDot ds_end = 0` (for `D`, `E`, `F`) or `tribValDot ds_end ∈ {-1, 0}` (for `X`, `Y`), the
prefix discrepancy `ds := List.tribState z - L (List.tribState w)` satisfies `|pisotDot ds| ≤ B`
with `B = 27 / 10` for `D`, `E`, `F`, `B = 35 / 10` for `X`, and `B = 63 / 10` for `Y`.

## Main declarations

* `Papers.arxiv_2210_03996.opD`, `Papers.arxiv_2210_03996.opE`,
  `Papers.arxiv_2210_03996.opF`, `Papers.arxiv_2210_03996.opX`,
  `Papers.arxiv_2210_03996.opY`: linear state maps on `ℤ × ℤ × ℤ` satisfying
  `L (M s + b * (0, 1, 0)) = M (L s) + b * L (0, 1, 0)`.
* `Papers.arxiv_2210_03996.abs_pisotDot_escape_D`,
  `Papers.arxiv_2210_03996.abs_pisotDot_escape_E`,
  `Papers.arxiv_2210_03996.abs_pisotDot_escape_F`,
  `Papers.arxiv_2210_03996.abs_pisotDot_escape_X`,
  `Papers.arxiv_2210_03996.abs_pisotDot_escape_Y`: uniform escape-window bounds used to certify
  that finite-state companion-difference automata reject no valid witness through the Pisot cutoff.

## Source correspondence

Supports the finite-automaton completeness proofs for Sections 2, 3, 4, and 5 of Jeffrey Shallit,
*Some Tribonacci Conjectures*, `arXiv:2210.03996v1` (2022-10-08).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-! ### 1. Linear companion-state operators `opD`, `opE`, `opF`, `opX`, `opY` -/

/-- Companion state operator `L_D := M⁻¹` extracting the `0`-count state `(s₂, s₀ - s₂, s₁ - s₂)`.
-/
def opD (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  invTribStep s

/-- Companion state operator `L_E := M⁻²` extracting the `1`-count state. -/
def opE (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  invTribStep (invTribStep s)

/-- Companion state operator `L_F := M⁻³` extracting the `2`-count state. -/
def opF (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  invTribStep (invTribStep (invTribStep s))

/-- Companion state operator `L_X := I + M⁻¹` corresponding to `n + D(n)`. -/
def opX (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  s + invTribStep s

/-- Companion state operator `L_Y := M + I` corresponding to `σ(n) + n`. -/
def opY (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  List.tribStep s false + s

/-- Definitional expansion of `opD`. -/
theorem opD_def (s : ℤ × ℤ × ℤ) : opD s = invTribStep s := rfl
/-- Definitional expansion of `opE`. -/
theorem opE_def (s : ℤ × ℤ × ℤ) : opE s = invTribStep (invTribStep s) := rfl
/-- Definitional expansion of `opF`. -/
theorem opF_def (s : ℤ × ℤ × ℤ) : opF s = invTribStep (invTribStep (invTribStep s)) := rfl
/-- Definitional expansion of `opX`. -/
theorem opX_def (s : ℤ × ℤ × ℤ) : opX s = s + invTribStep s := rfl
/-- Definitional expansion of `opY`. -/
theorem opY_def (s : ℤ × ℤ × ℤ) : opY s = List.tribStep s false + s := rfl

@[simp] theorem opD_zero : opD (0, 0, 0) = (0, 0, 0) := by decide
@[simp] theorem opE_zero : opE (0, 0, 0) = (0, 0, 0) := by decide
@[simp] theorem opF_zero : opF (0, 0, 0) = (0, 0, 0) := by decide
@[simp] theorem opX_zero : opX (0, 0, 0) = (0, 0, 0) := by decide
@[simp] theorem opY_zero : opY (0, 0, 0) = (0, 0, 0) := by decide

/-- Integer value `N(opD s) = s₀ + s₁`. -/
@[simp]
theorem tribValDot_opD (s : ℤ × ℤ × ℤ) : tribValDot (opD s) = s.1 + s.2.1 := by
  simp only [tribValDot_def, opD_def, invTribStep_def]
  omega

/-- Integer value `N(opE s) = s₀`. -/
@[simp]
theorem tribValDot_opE (s : ℤ × ℤ × ℤ) : tribValDot (opE s) = s.1 := by
  simp only [tribValDot_def, opE_def, invTribStep_def]
  omega

/-- Integer value `N(opF s) = s₂`. -/
@[simp]
theorem tribValDot_opF (s : ℤ × ℤ × ℤ) : tribValDot (opF s) = s.2.2 := by
  simp only [tribValDot_def, opF_def, invTribStep_def]
  omega

/-- Integer value `N(opX s) = (2 * s₀ + s₁ + s₂) + (s₀ + s₁)`. -/
@[simp]
theorem tribValDot_opX (s : ℤ × ℤ × ℤ) :
    tribValDot (opX s) = tribValDot s + (s.1 + s.2.1) := by
  simp only [tribValDot_def, opX_def, invTribStep_def, Prod.fst_add, Prod.snd_add]
  omega

/-- Integer value `N(opY s) = (4 * s₀ + 2 * s₁ + s₂) + (2 * s₀ + s₁ + s₂)`. -/
@[simp]
theorem tribValDot_opY (s : ℤ × ℤ × ℤ) :
    tribValDot (opY s) = (4 * s.1 + 2 * s.2.1 + s.2.2) + tribValDot s := by
  simp only [tribValDot_def, opY_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte,
    add_zero, Prod.fst_add, Prod.snd_add]
  omega

/-- Additivity of `opD`. -/
theorem opD_add (s t : ℤ × ℤ × ℤ) : opD (s + t) = opD s + opD t := invTribStep_add s t
/-- Additivity of `opE`. -/
theorem opE_add (s t : ℤ × ℤ × ℤ) : opE (s + t) = opE s + opE t := by
  simp only [opE_def, invTribStep_add]
/-- Additivity of `opF`. -/
theorem opF_add (s t : ℤ × ℤ × ℤ) : opF (s + t) = opF s + opF t := by
  simp only [opF_def, invTribStep_add]
/-- Additivity of `opX`. -/
theorem opX_add (s t : ℤ × ℤ × ℤ) : opX (s + t) = opX s + opX t := by
  simp only [opX_def, invTribStep_add]
  abel
/-- Additivity of `opY`. -/
theorem opY_add (s t : ℤ × ℤ × ℤ) : opY (s + t) = opY s + opY t := by
  simp only [opY_def, tribStep_add]
  abel

/-- Commutation of `opD` with `List.tribStep · false`. -/
theorem opD_tribStep_false (s : ℤ × ℤ × ℤ) :
    opD (List.tribStep s false) = List.tribStep (opD s) false := by
  simp [opD_def]

/-- Commutation of `opE` with `List.tribStep · false`. -/
theorem opE_tribStep_false (s : ℤ × ℤ × ℤ) :
    opE (List.tribStep s false) = List.tribStep (opE s) false := by
  simp [opE_def]

/-- Commutation of `opF` with `List.tribStep · false`. -/
theorem opF_tribStep_false (s : ℤ × ℤ × ℤ) :
    opF (List.tribStep s false) = List.tribStep (opF s) false := by
  simp [opF_def]

/-- Commutation of `opX` with `List.tribStep · false`. -/
theorem opX_tribStep_false (s : ℤ × ℤ × ℤ) :
    opX (List.tribStep s false) = List.tribStep (opX s) false := by
  simp only [opX_def, invTribStep_tribStep_false, tribStep_add, tribStep_invTribStep_false]

/-- Commutation of `opY` with `List.tribStep · false`. -/
theorem opY_tribStep_false (s : ℤ × ℤ × ℤ) :
    opY (List.tribStep s false) = List.tribStep (opY s) false := by
  simp only [opY_def, tribStep_add]

private lemma opD_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    opD (List.tribStep s b) = List.tribStep (opD s) false + if b then (0, 0, 1) else 0 := by
  cases b
  · simp [opD_tribStep_false]
  · rcases s with ⟨s₁, s₂, s₃⟩
    simp only [opD_def, List.tribStep_def, invTribStep_def, ↓reduceIte, Bool.false_eq_true,
      add_zero, Prod.mk_add_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma opE_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    opE (List.tribStep s b) = List.tribStep (opE s) false + if b then (1, -1, -1) else 0 := by
  cases b
  · simp [opE_tribStep_false]
  · rcases s with ⟨s₁, s₂, s₃⟩
    simp only [opE_def, List.tribStep_def, invTribStep_def, ↓reduceIte, Bool.false_eq_true,
      add_zero, Prod.mk_add_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma opF_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    opF (List.tribStep s b) = List.tribStep (opF s) false + if b then (-1, 2, 0) else 0 := by
  cases b
  · simp [opF_tribStep_false]
  · rcases s with ⟨s₁, s₂, s₃⟩
    simp only [opF_def, List.tribStep_def, invTribStep_def, ↓reduceIte, Bool.false_eq_true,
      add_zero, Prod.mk_add_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma opX_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    opX (List.tribStep s b) = List.tribStep (opX s) false + if b then (0, 1, 1) else 0 := by
  cases b
  · simp [opX_tribStep_false]
  · rcases s with ⟨s₁, s₂, s₃⟩
    simp only [opX_def, invTribStep_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte,
      add_zero, Prod.mk_add_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma opY_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    opY (List.tribStep s b) = List.tribStep (opY s) false + if b then (1, 1, 0) else 0 := by
  cases b
  · simp [opY_tribStep_false]
  · rcases s with ⟨s₁, s₂, s₃⟩
    simp only [opY_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero, Prod.mk_add_mk]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma iterate_comm_of_comm {α : Type*} (L f : α → α) (hcomm : ∀ x, L (f x) = f (L x))
    (k : ℕ) (x : α) : L (f^[k] x) = f^[k] (L x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]

private lemma iterate_tribStep_false_sub (k : ℕ) (s t : ℤ × ℤ × ℤ) :
    (fun x ↦ List.tribStep x false)^[k] (s - t) =
      (fun x ↦ List.tribStep x false)^[k] s - (fun x ↦ List.tribStep x false)^[k] t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, tribStep_sub]

private lemma pisotDot_opD (s : ℤ × ℤ × ℤ) : pisotDot (opD s) = tribRoot * pisotDot s :=
  pisotDot_invTribStep s

private lemma pisotDot_opE (s : ℤ × ℤ × ℤ) : pisotDot (opE s) = tribRoot ^ 2 * pisotDot s := by
  rw [opE_def, pisotDot_invTribStep, pisotDot_invTribStep, sq]
  ring

private lemma pisotDot_opF (s : ℤ × ℤ × ℤ) : pisotDot (opF s) = tribRoot ^ 3 * pisotDot s := by
  rw [opF_def, pisotDot_invTribStep, ← opE_def, pisotDot_opE]
  ring

private lemma pisotDot_opX (s : ℤ × ℤ × ℤ) :
    pisotDot (opX s) = (1 + tribRoot) * pisotDot s := by
  rw [opX_def, pisotDot_add, pisotDot_invTribStep]
  ring

private lemma pisotDot_opY (s : ℤ × ℤ × ℤ) :
    pisotDot (opY s) = (tribPisot + 1) * pisotDot s := by
  rw [opY_def, pisotDot_add, pisotDot_tribStep_false]
  ring

/-- Difference step identity for any additive companion operator commuting with
`List.tribStep · false`. -/
theorem diff_step_of_op {L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ} {e₁ : ℤ × ℤ × ℤ}
    (hL : ∀ s b, L (List.tribStep s b) = List.tribStep (L s) false + if b then e₁ else 0)
    (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - L (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - L (List.tribState w)) bz - (if bw then e₁ else 0) := by
  rw [List.tribState_append_singleton, List.tribState_append_singleton, hL, tribStep_sub]
  abel

/-- One-step difference relation for `opD`: adding `(bw, bz)` applies
`List.tribStep ds bz - (if bw then (0, 0, 1) else 0)`. -/
theorem diff_step_opD (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - opD (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - opD (List.tribState w)) bz -
        if bw then (0, 0, 1) else 0 :=
  diff_step_of_op opD_tribStep w z bw bz

/-- One-step difference relation for `opE`. -/
theorem diff_step_opE (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - opE (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - opE (List.tribState w)) bz -
        if bw then (1, -1, -1) else 0 :=
  diff_step_of_op opE_tribStep w z bw bz

/-- One-step difference relation for `opF`. -/
theorem diff_step_opF (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - opF (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - opF (List.tribState w)) bz -
        if bw then (-1, 2, 0) else 0 :=
  diff_step_of_op opF_tribStep w z bw bz

/-- One-step difference relation for `opX`. -/
theorem diff_step_opX (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - opX (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - opX (List.tribState w)) bz -
        if bw then (0, 1, 1) else 0 :=
  diff_step_of_op opX_tribStep w z bw bz

/-- One-step difference relation for `opY`. -/
theorem diff_step_opY (w z : List Bool) (bw bz : Bool) :
    List.tribState (z ++ [bz]) - opY (List.tribState (w ++ [bw])) =
      List.tribStep (List.tribState z - opY (List.tribState w)) bz -
        if bw then (1, 1, 0) else 0 :=
  diff_step_of_op opY_tribStep w z bw bz

/-! ### 2. `Φ` bounds for the linear operators and generic Pisot escape identity -/

private lemma pisotDot_prefix_eq_of_op (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hadd : ∀ s t, L (s + t) = L s + L t)
    (hcomm : ∀ s, L (List.tribStep s false) = List.tribStep (L s) false)
    (w z : List Bool) {u v : List Bool} (hlen : u.length = v.length) :
    pisotDot (List.tribState z - L (List.tribState w)) =
      tribRoot ^ v.length * pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) -
        tribRoot ^ v.length * pisotDot (List.tribState v) +
        tribRoot ^ v.length * pisotDot (L (List.tribState u)) := by
  have hL_iter := iterate_comm_of_comm L (fun x ↦ List.tribStep x false) hcomm v.length
    (List.tribState w)
  have hsplit : List.tribState (z ++ v) - L (List.tribState (w ++ u)) =
      (fun x ↦ List.tribStep x false)^[v.length] (List.tribState z - L (List.tribState w)) +
        List.tribState v - L (List.tribState u) := by
    rw [tribState_append_eq_iterate, tribState_append_eq_iterate, hadd, hlen, hL_iter,
      iterate_tribStep_false_sub]
    abel
  have hP : pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) =
      tribPisot ^ v.length * pisotDot (List.tribState z - L (List.tribState w)) +
        pisotDot (List.tribState v) - pisotDot (L (List.tribState u)) := by
    rw [hsplit, pisotDot_sub, pisotDot_add, pisotDot_iterate_tribStep_false]
  have hrp : tribRoot ^ v.length * tribPisot ^ v.length = 1 := by
    rw [← mul_pow, tribRoot_mul_tribPisot, one_pow]
  calc
    pisotDot (List.tribState z - L (List.tribState w))
        = (tribRoot ^ v.length * tribPisot ^ v.length) *
            pisotDot (List.tribState z - L (List.tribState w)) := by rw [hrp, one_mul]
    _ = tribRoot ^ v.length * (tribPisot ^ v.length *
          pisotDot (List.tribState z - L (List.tribState w))) := by ring
    _ = tribRoot ^ v.length * (pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) -
          pisotDot (List.tribState v) + pisotDot (L (List.tribState u))) := by rw [hP]; ring
    _ = tribRoot ^ v.length * pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) -
          tribRoot ^ v.length * pisotDot (List.tribState v) +
          tribRoot ^ v.length * pisotDot (L (List.tribState u)) := by ring

private lemma pisotDot_eq_of_phiDot_of_tribValDot {s : ℤ × ℤ × ℤ} :
    pisotDot s = pisotSlope * tribValDot s + phiDot s := by
  rw [phiDot_def]
  ring

private lemma tribRoot_pow_bounds :
    (5436 / 10000 : ℝ) < tribRoot ∧ tribRoot < (5437 / 10000 : ℝ) ∧
      (5436 / 10000 : ℝ) ^ 2 ≤ tribRoot ^ 2 ∧ tribRoot ^ 2 ≤ (5437 / 10000 : ℝ) ^ 2 ∧
      (5436 / 10000 : ℝ) ^ 3 ≤ tribRoot ^ 3 ∧ tribRoot ^ 3 ≤ (5437 / 10000 : ℝ) ^ 3 := by
  have ⟨hrl, hru⟩ := tribRoot_mem_Ioo
  have hrp := tribRoot_pos
  have hsq_lo : (5436 / 10000 : ℝ) ^ 2 ≤ tribRoot ^ 2 := by nlinarith
  have hsq_hi : tribRoot ^ 2 ≤ (5437 / 10000 : ℝ) ^ 2 := by nlinarith
  have hcu_lo : (5436 / 10000 : ℝ) ^ 3 ≤ tribRoot ^ 3 := by
    calc (5436 / 10000 : ℝ) ^ 3 = (5436 / 10000 : ℝ) ^ 2 * (5436 / 10000 : ℝ) := by ring
      _ ≤ tribRoot ^ 2 * tribRoot := mul_le_mul hsq_lo hrl.le (by positivity) (sq_nonneg _)
      _ = tribRoot ^ 3 := (pow_succ _ 2).symm
  have hcu_hi : tribRoot ^ 3 ≤ (5437 / 10000 : ℝ) ^ 3 := by
    calc tribRoot ^ 3 = tribRoot ^ 2 * tribRoot := pow_succ _ 2
      _ ≤ (5437 / 10000 : ℝ) ^ 2 * (5437 / 10000 : ℝ) :=
        mul_le_mul hsq_hi hru.le hrp.le (by positivity)
      _ = (5437 / 10000 : ℝ) ^ 3 := by ring
  exact ⟨hrl, hru, hsq_lo, hsq_hi, hcu_lo, hcu_hi⟩

private lemma phiDot_opD_bounds (w : List Bool) :
    -(119 / 100 : ℝ) ≤ phiDot (opD (List.tribState w)) ∧
      phiDot (opD (List.tribState w)) ≤ (81 / 100 : ℝ) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
  · simp only [List.tribState_nil, opD_zero]
    rw [show (0, 0, 0) = (0 : ℤ × ℤ × ℤ) from rfl, phiDot_zero]
    norm_num
  · rw [List.concat_eq_append, List.tribState_append_singleton, opD_tribStep]
    have hs : List.tribStep (opD (List.tribState u)) false = List.tribState u := by
      rw [opD_def, tribStep_invTribStep_false]
    have hw := phiDot_tribState_bounds u
    rw [hs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor <;> linarith
    · simp only [↓reduceIte, phiDot_add]
      have h001 : phiDot (0, 0, 1) = -tribRoot ^ 2 - 2 * tribRoot ^ 3 := by
        rw [phiDot_eq_poly]
        have hnv : tribValDot (0, 0, 1) = 1 := by decide
        rw [hnv]
        norm_num
      have ⟨hrl, hru, hsq_lo, hsq_hi, hcu_lo, hcu_hi⟩ := tribRoot_pow_bounds
      constructor <;> linarith

private lemma phiDot_opE_tail_bounds (a b : Bool) :
    -(62 / 100 : ℝ) ≤ phiDot (opE (List.tribState [a, b])) ∧
      phiDot (opE (List.tribState [a, b])) ≤ (55 / 100 : ℝ) := by
  have ⟨hrl, hru, hsq_lo, hsq_hi, hcu_lo, hcu_hi⟩ := tribRoot_pow_bounds
  cases a <;> cases b
  · have heq : opE (List.tribState [false, false]) = (0 : ℤ × ℤ × ℤ) := by decide
    rw [heq, phiDot_zero]; norm_num
  · have heq : opE (List.tribState [false, true]) = (1, -1, -1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (1, -1, -1) = 0 := by decide
    rw [hnv]; simp only [Int.cast_zero, mul_zero]; norm_num; constructor <;> linarith
  · have heq : opE (List.tribState [true, false]) = (0, 0, 1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (0, 0, 1) = 1 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opE (List.tribState [true, true]) = (1, -1, 0) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (1, -1, 0) = 1 := by decide
    rw [hnv]; norm_num; constructor <;> linarith

private lemma phiDot_opE_bounds (w : List Bool) :
    -(119 / 100 : ℝ) ≤ phiDot (opE (List.tribState w)) ∧
      phiDot (opE (List.tribState w)) ≤ (136 / 100 : ℝ) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w₁, b₁, rfl⟩
  · simp only [List.tribState_nil, opE_zero]
    rw [show (0, 0, 0) = (0 : ℤ × ℤ × ℤ) from rfl, phiDot_zero]
    norm_num
  · rw [List.concat_eq_append]
    rcases List.eq_nil_or_concat w₁ with rfl | ⟨w₀, b₀, rfl⟩
    · simp only [List.nil_append]
      have heq : List.tribState [b₁] = List.tribState [false, b₁] := by cases b₁ <;> decide
      rw [heq]
      obtain ⟨hlo, hhi⟩ := phiDot_opE_tail_bounds false b₁
      constructor <;> linarith
    · rw [List.concat_eq_append, List.append_assoc]
      have hs : List.tribState (w₀ ++ ([b₀] ++ [b₁])) =
          (fun x ↦ List.tribStep x false)^[2] (List.tribState w₀) + List.tribState [b₀, b₁] := by
        simpa using tribState_append_eq_iterate w₀ [b₀, b₁]
      have hop : opE ((fun x ↦ List.tribStep x false)^[2] (List.tribState w₀)) =
          List.tribState w₀ := by
        simp only [opE_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
          invTribStep_tribStep_false]
      rw [hs, opE_add, hop, phiDot_add]
      have hw0 := phiDot_tribState_bounds w₀
      have htail := phiDot_opE_tail_bounds b₀ b₁
      constructor <;> linarith

private lemma phiDot_opF_tail_bounds {a b c : Bool} (ht : [a, b, c].No111) :
    -(62 / 100 : ℝ) ≤ phiDot (opF (List.tribState [a, b, c])) ∧
      phiDot (opF (List.tribState [a, b, c])) ≤ (85 / 100 : ℝ) := by
  have ⟨hrl, hru, hsq_lo, hsq_hi, hcu_lo, hcu_hi⟩ := tribRoot_pow_bounds
  cases a <;> cases b <;> cases c
  · have heq : opF (List.tribState [false, false, false]) = (0 : ℤ × ℤ × ℤ) := by decide
    rw [heq, phiDot_zero]; norm_num
  · have heq : opF (List.tribState [false, false, true]) = (-1, 2, 0) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (-1, 2, 0) = 0 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opF (List.tribState [false, true, false]) = (1, -1, -1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (1, -1, -1) = 0 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opF (List.tribState [false, true, true]) = (0, 1, -1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (0, 1, -1) = 0 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opF (List.tribState [true, false, false]) = (0, 0, 1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (0, 0, 1) = 1 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opF (List.tribState [true, false, true]) = (-1, 2, 1) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (-1, 2, 1) = 1 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · have heq : opF (List.tribState [true, true, false]) = (1, -1, 0) := by decide
    rw [heq, phiDot_eq_poly]
    have hnv : tribValDot (1, -1, 0) = 1 := by decide
    rw [hnv]; norm_num; constructor <;> linarith
  · exact absurd ht (List.no111_cons_true_true_true [])

private lemma phiDot_opF_bounds {w : List Bool} (hw : w.No111) :
    -(119 / 100 : ℝ) ≤ phiDot (opF (List.tribState w)) ∧
      phiDot (opF (List.tribState w)) ≤ (166 / 100 : ℝ) := by
  have hpad : ∀ w' : List Bool, w'.No111 → 3 ≤ w'.length →
      -(119 / 100 : ℝ) ≤ phiDot (opF (List.tribState w')) ∧
        phiDot (opF (List.tribState w')) ≤ (166 / 100 : ℝ) := by
    intro w' hw' h3
    let w₀ := w'.take (w'.length - 3)
    let t := w'.drop (w'.length - 3)
    have hsplit : w' = w₀ ++ t := (List.take_append_drop _ w').symm
    have htlen : t.length = 3 := by simp [t]; omega
    have htno : t.No111 := hw'.of_suffix (hsplit ▸ List.suffix_append w₀ t)
    rcases List.length_eq_three.mp htlen with ⟨a, b, c, ht_eq⟩
    have htno' : [a, b, c].No111 := ht_eq ▸ htno
    have hs : List.tribState w' =
        (fun x ↦ List.tribStep x false)^[3] (List.tribState w₀) + List.tribState [a, b, c] := by
      conv_lhs => rw [hsplit, ht_eq]
      simpa using tribState_append_eq_iterate w₀ [a, b, c]
    have hop : opF ((fun x ↦ List.tribStep x false)^[3] (List.tribState w₀)) =
        List.tribState w₀ := by
      simp only [opF_def, Function.iterate_succ_apply', Function.iterate_zero_apply,
        invTribStep_tribStep_false]
    rw [hs, opF_add, hop, phiDot_add]
    have hw0 := phiDot_tribState_bounds w₀
    have ht0 := phiDot_opF_tail_bounds htno'
    constructor <;> linarith
  have h3 : 3 ≤ ([false, false, false] ++ w).length := by simp
  have heq : List.tribState ([false, false, false] ++ w) = List.tribState w :=
    List.tribState_replicate_false_append 3 w
  have hno : ([false, false, false] ++ w).No111 := (List.no111_replicate_false_append 3 w).2 hw
  simpa [heq] using hpad ([false, false, false] ++ w) hno h3

private lemma phiDot_opX_bounds (w : List Bool) :
    -(110 / 100 : ℝ) ≤ phiDot (opX (List.tribState w)) ∧
      phiDot (opX (List.tribState w)) ≤ (95 / 100 : ℝ) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
  · simp only [List.tribState_nil, opX_zero]
    rw [show (0, 0, 0) = (0 : ℤ × ℤ × ℤ) from rfl, phiDot_zero]
    norm_num
  · rw [List.concat_eq_append, List.tribState_append_singleton, opX_tribStep]
    have heq : List.tribStep (opX (List.tribState u)) false = opY (List.tribState u) := by
      rw [opX_def, opY_def, tribStep_add, tribStep_invTribStep_false]
    have hy := phiDot_tribState_add_step_bounds u
    rw [← opY_def] at hy
    rw [heq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor <;> linarith
    · simp only [↓reduceIte, phiDot_add]
      have h011 : phiDot (0, 1, 1) = tribRoot - tribRoot ^ 2 - 4 * tribRoot ^ 3 := by
        rw [phiDot_eq_poly]
        have hnv : tribValDot (0, 1, 1) = 2 := by decide
        rw [hnv]; push_cast; ring
      have ⟨hrl, hru, hsq_lo, hsq_hi, hcu_lo, hcu_hi⟩ := tribRoot_pow_bounds
      constructor <;> linarith

private lemma escape_bound_DEF_helper (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hadd : ∀ s t, L (s + t) = L s + L t)
    (hcomm : ∀ s, L (List.tribStep s false) = List.tribStep (L s) false)
    (hPL_nonneg : ∀ s, 0 ≤ pisotDot s → 0 ≤ pisotDot (L s) ∧ pisotDot (L s) ≤ tribRoot * pisotDot s)
    {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hPend : -(225 / 100 : ℝ) ≤ pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) ≤ (200 / 100 : ℝ)) :
    |pisotDot (List.tribState z - L (List.tribState w))| ≤ (27 / 10 : ℝ) := by
  have hu : u.No111 := hwu.of_suffix (List.suffix_append w u)
  have hv : v.No111 := hzv.of_suffix (List.suffix_append z v)
  have hPeq := pisotDot_prefix_eq_of_op L hadd hcomm w z hlen
  have ⟨hrl, hru⟩ := tribRoot_mem_Ioo
  have ⟨hpl, hpu⟩ := tribPisot_mem_Ioo
  have hrp := tribRoot_pos
  have hrv : 0 ≤ tribRoot ^ v.length := pow_nonneg hrp.le _
  have hPsv_nn := pisotDot_tribState_nonneg v
  have hPsu_nn := pisotDot_tribState_nonneg u
  have ⟨hPL_nn, hPL_le⟩ := hPL_nonneg (List.tribState u) hPsu_nn
  have ⟨hPv0, hPv⟩ := pisotDot_tribState_le hv
  have ⟨hPu0, hPu⟩ := pisotDot_tribState_le hu
  rw [hlen] at hPu hPu0
  rw [hPeq, abs_le]
  have hcases : v.length = 0 ∨ v.length = 1 ∨ 2 ≤ v.length := by omega
  rcases hcases with hv0 | hv1 | hk2
  · have hv_nil : v = [] := List.length_eq_zero_iff.mp hv0
    have hu_nil : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hPsv0 : pisotDot (List.tribState v) = 0 := by simp [hv_nil]
    have hL0 : pisotDot (L (List.tribState u)) = 0 := by
      have hLzero : L 0 = 0 := by
        have ha : L 0 + L 0 = L (0 + 0) := (hadd 0 0).symm
        rw [zero_add] at ha
        exact add_right_cancel (by simpa [zero_add] using ha : L 0 + L 0 = 0 + L 0)
      rw [hu_nil, List.tribState_nil]
      change pisotDot (L 0) = 0
      rw [hLzero]
      exact pisotDot_zero
    rw [hv0]
    simp only [pow_zero, one_mul, hPsv0, hL0, sub_zero, add_zero]
    constructor <;> linarith
  · have hu1 : u.length = 1 := by omega
    have hv_le := tribRoot_mul_pisotDot_tribState_len_one hv1
    have hu_le := tribRoot_mul_pisotDot_tribState_len_one hu1
    have hL_nn : 0 ≤ tribRoot * pisotDot (L (List.tribState u)) := mul_nonneg hrp.le hPL_nn
    have hPu_pow : tribRoot * pisotDot (L (List.tribState u)) ≤ tribRoot := by
      calc tribRoot * pisotDot (L (List.tribState u))
          ≤ tribRoot * (tribRoot * pisotDot (List.tribState u)) :=
            mul_le_mul_of_nonneg_left hPL_le hrp.le
        _ ≤ tribRoot * 1 := mul_le_mul_of_nonneg_left hu_le hrp.le
        _ = tribRoot := mul_one _
    rw [hv1] at hrv hPv0 ⊢
    rw [pow_one] at hrv hPv0 ⊢
    have hP_lo : (5437 / 10000 : ℝ) * -(225 / 100 : ℝ) ≤
        tribRoot * pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) := by nlinarith
    have hP_hi : tribRoot * pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) * (200 / 100 : ℝ) := by nlinarith
    constructor <;> linarith
  · obtain ⟨k, hm2⟩ : ∃ k, v.length = k + 2 := ⟨v.length - 2, by omega⟩
    have hrm : tribRoot ^ (k + 2) ≤ (5437 / 10000 : ℝ) ^ 2 := by
      rw [pow_add]
      have hk : tribRoot ^ k ≤ 1 := pow_le_one₀ hrp.le (by linarith)
      have hsq : tribRoot ^ 2 ≤ (5437 / 10000 : ℝ) ^ 2 := by nlinarith
      calc tribRoot ^ k * tribRoot ^ 2 ≤ 1 * (5437 / 10000 : ℝ) ^ 2 :=
            mul_le_mul hk hsq (pow_nonneg hrp.le 2) zero_le_one
        _ = (5437 / 10000 : ℝ) ^ 2 := one_mul _
    have hL_nn : 0 ≤ tribRoot ^ (k + 2) * pisotDot (L (List.tribState u)) :=
      mul_nonneg (pow_nonneg hrp.le _) hPL_nn
    have hPu_pow : tribRoot ^ (k + 2) * pisotDot (L (List.tribState u)) ≤ 1 := by
      rw [hm2] at hrv hPu
      have hrp1 : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
      calc tribRoot ^ (k + 2) * pisotDot (L (List.tribState u))
          ≤ tribRoot ^ (k + 2) * (tribRoot * pisotDot (List.tribState u)) :=
            mul_le_mul_of_nonneg_left hPL_le (pow_nonneg hrp.le _)
        _ = tribRoot * (tribRoot ^ (k + 2) * pisotDot (List.tribState u)) := by ring
        _ ≤ tribRoot * tribPisot := mul_le_mul_of_nonneg_left hPu hrp.le
        _ = 1 := hrp1
    rw [hm2] at hrv hPv0 hPv ⊢
    have hm_lo : (5437 / 10000 : ℝ) ^ 2 * -(225 / 100 : ℝ) ≤
        tribRoot ^ (k + 2) * pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) := by
      nlinarith
    have hm_hi : tribRoot ^ (k + 2) *
        pisotDot (List.tribState (z ++ v) - L (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) ^ 2 * (200 / 100 : ℝ) := by
      nlinarith
    constructor <;> linarith

/-- Escape-window bound for `opD`: `|P(ds)| ≤ 27 / 10`. -/
theorem abs_pisotDot_escape_D {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hN : tribValDot (List.tribState (z ++ v) - opD (List.tribState (w ++ u))) = 0) :
    |pisotDot (List.tribState z - opD (List.tribState w))| ≤ (27 / 10 : ℝ) := by
  have hPend : -(225 / 100 : ℝ) ≤
      pisotDot (List.tribState (z ++ v) - opD (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - opD (List.tribState (w ++ u))) ≤ (200 / 100 : ℝ) := by
    rw [pisotDot_eq_of_phiDot_of_tribValDot, hN, Int.cast_zero, mul_zero, zero_add, phiDot_sub]
    have hz := phiDot_tribState_bounds (z ++ v)
    have hw := phiDot_opD_bounds (w ++ u)
    constructor <;> linarith
  exact escape_bound_DEF_helper opD opD_add opD_tribStep_false
    (fun s hs ↦ by rw [pisotDot_opD]; exact ⟨mul_nonneg tribRoot_pos.le hs, le_rfl⟩)
    hwu hzv hlen hPend

/-- Escape-window bound for `opE`: `|P(ds)| ≤ 27 / 10`. -/
theorem abs_pisotDot_escape_E {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hN : tribValDot (List.tribState (z ++ v) - opE (List.tribState (w ++ u))) = 0) :
    |pisotDot (List.tribState z - opE (List.tribState w))| ≤ (27 / 10 : ℝ) := by
  have hPend : -(225 / 100 : ℝ) ≤
      pisotDot (List.tribState (z ++ v) - opE (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - opE (List.tribState (w ++ u))) ≤ (200 / 100 : ℝ) := by
    rw [pisotDot_eq_of_phiDot_of_tribValDot, hN, Int.cast_zero, mul_zero, zero_add, phiDot_sub]
    have hz := phiDot_tribState_bounds (z ++ v)
    have hw := phiDot_opE_bounds (w ++ u)
    constructor <;> linarith
  exact escape_bound_DEF_helper opE opE_add opE_tribStep_false
    (fun s hs ↦ by
      rw [pisotDot_opE]
      have hrp := tribRoot_pos
      have hr1 : tribRoot ^ 2 ≤ tribRoot := by nlinarith [tribRoot_mem_Ioo.2]
      exact ⟨mul_nonneg (sq_nonneg _) hs, mul_le_mul_of_nonneg_right hr1 hs⟩)
    hwu hzv hlen hPend

/-- Escape-window bound for `opF`: `|P(ds)| ≤ 27 / 10`. -/
theorem abs_pisotDot_escape_F {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hN : tribValDot (List.tribState (z ++ v) - opF (List.tribState (w ++ u))) = 0) :
    |pisotDot (List.tribState z - opF (List.tribState w))| ≤ (27 / 10 : ℝ) := by
  have hPend : -(225 / 100 : ℝ) ≤
      pisotDot (List.tribState (z ++ v) - opF (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - opF (List.tribState (w ++ u))) ≤ (200 / 100 : ℝ) := by
    rw [pisotDot_eq_of_phiDot_of_tribValDot, hN, Int.cast_zero, mul_zero, zero_add, phiDot_sub]
    have hz := phiDot_tribState_bounds (z ++ v)
    have hw := phiDot_opF_bounds hwu
    constructor <;> linarith
  exact escape_bound_DEF_helper opF opF_add opF_tribStep_false
    (fun s hs ↦ by
      rw [pisotDot_opF]
      have hrp := tribRoot_pos
      have hr1 : tribRoot ^ 3 ≤ tribRoot := by
        have hlt1 : tribRoot ≤ 1 := by linarith [tribRoot_mem_Ioo.2]
        nlinarith [sq_nonneg tribRoot]
      exact ⟨mul_nonneg (pow_nonneg hrp.le 3) hs, mul_le_mul_of_nonneg_right hr1 hs⟩)
    hwu hzv hlen hPend

/-- Escape-window bound for `opX`: `|P(ds)| ≤ 35 / 10`. -/
theorem abs_pisotDot_escape_X {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hN : tribValDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) = -1 ∨
      tribValDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) = 0) :
    |pisotDot (List.tribState z - opX (List.tribState w))| ≤ (35 / 10 : ℝ) := by
  have hu : u.No111 := hwu.of_suffix (List.suffix_append w u)
  have hv : v.No111 := hzv.of_suffix (List.suffix_append z v)
  have ⟨hrl, hru⟩ := tribRoot_mem_Ioo
  have ⟨hpl, hpu⟩ := tribPisot_mem_Ioo
  have ⟨hcl, hcu⟩ := pisotSlope_bounds
  have hrp := tribRoot_pos
  have hPend : -(32 / 10 : ℝ) ≤
      pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) ≤ (20 / 10 : ℝ) := by
    rw [pisotDot_eq_of_phiDot_of_tribValDot, phiDot_sub]
    have hz := phiDot_tribState_bounds (z ++ v)
    have hw := phiDot_opX_bounds (w ++ u)
    rcases hN with hN | hN <;> rw [hN]
    · norm_num; constructor <;> linarith
    · norm_num; constructor <;> linarith
  have hPeq := pisotDot_prefix_eq_of_op opX opX_add opX_tribStep_false w z hlen
  have hrv : 0 ≤ tribRoot ^ v.length := pow_nonneg hrp.le _
  have hPsv_nn := pisotDot_tribState_nonneg v
  have hPsu_nn := pisotDot_tribState_nonneg u
  have hPX_eq : pisotDot (opX (List.tribState u)) = (1 + tribRoot) * pisotDot (List.tribState u) :=
    pisotDot_opX (List.tribState u)
  have hPX_nn : 0 ≤ pisotDot (opX (List.tribState u)) := by
    rw [hPX_eq]; exact mul_nonneg (by positivity) hPsu_nn
  have ⟨hPv0, hPv⟩ := pisotDot_tribState_le hv
  have ⟨hPu0, hPu⟩ := pisotDot_tribState_le hu
  rw [hlen] at hPu hPu0
  rw [hPeq, abs_le]
  have hcases : v.length = 0 ∨ v.length = 1 ∨ v.length = 2 ∨ 3 ≤ v.length := by omega
  rcases hcases with hv0 | hv1 | hv2 | hk3
  · have hv_nil : v = [] := List.length_eq_zero_iff.mp hv0
    have hu_nil : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hPsv0 : pisotDot (List.tribState v) = 0 := by simp [hv_nil]
    have hPsu0 : pisotDot (List.tribState u) = 0 := by simp [hu_nil]
    rw [hv0]
    simp only [pow_zero, one_mul, hPsv0, hPX_eq, hPsu0, mul_zero, sub_zero, add_zero]
    constructor <;> linarith
  · have hu1 : u.length = 1 := by omega
    have hv_le := tribRoot_mul_pisotDot_tribState_len_one hv1
    have hu_le := tribRoot_mul_pisotDot_tribState_len_one hu1
    have hL_nn : 0 ≤ tribRoot * pisotDot (opX (List.tribState u)) := mul_nonneg hrp.le hPX_nn
    have hPX_pow : tribRoot * pisotDot (opX (List.tribState u)) ≤ 1 + tribRoot := by
      rw [hPX_eq]
      calc tribRoot * ((1 + tribRoot) * pisotDot (List.tribState u))
          = (1 + tribRoot) * (tribRoot * pisotDot (List.tribState u)) := by ring
        _ ≤ (1 + tribRoot) * 1 := mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = 1 + tribRoot := mul_one _
    rw [hv1] at hPv0 ⊢
    rw [pow_one] at hPv0 ⊢
    have hP_lo : (5437 / 10000 : ℝ) * -(32 / 10 : ℝ) ≤
        tribRoot * pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) := by
      nlinarith
    have hP_hi : tribRoot * pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) * (20 / 10 : ℝ) := by nlinarith
    constructor <;> linarith
  · have hu2 : u.length = 2 := by omega
    have hv_le := tribRoot_sq_mul_pisotDot_tribState_len_two hv2
    have hu_le := tribRoot_sq_mul_pisotDot_tribState_len_two hu2
    have hL_nn : 0 ≤ tribRoot ^ 2 * pisotDot (opX (List.tribState u)) :=
      mul_nonneg (sq_nonneg _) hPX_nn
    have hPX_pow : tribRoot ^ 2 * pisotDot (opX (List.tribState u)) ≤ (1 + tribRoot) ^ 2 := by
      rw [hPX_eq]
      calc tribRoot ^ 2 * ((1 + tribRoot) * pisotDot (List.tribState u))
          = (1 + tribRoot) * (tribRoot ^ 2 * pisotDot (List.tribState u)) := by ring
        _ ≤ (1 + tribRoot) * (1 + tribRoot) := mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = (1 + tribRoot) ^ 2 := (sq _).symm
    have hsq : tribRoot ^ 2 ≤ (5437 / 10000 : ℝ) ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ tribRoot ^ 2 := sq_nonneg _
    rw [hv2] at hPv0 ⊢
    have hP_lo : (5437 / 10000 : ℝ) ^ 2 * -(32 / 10 : ℝ) ≤
        tribRoot ^ 2 * pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) := by
      nlinarith
    have hP_hi : tribRoot ^ 2 *
        pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) ^ 2 * (20 / 10 : ℝ) := by nlinarith
    have h2_hi : (1 + tribRoot) ^ 2 ≤ (1 + (5437 / 10000 : ℝ)) ^ 2 := by nlinarith
    constructor <;> linarith
  · obtain ⟨k, hm3⟩ : ∃ k, v.length = k + 3 := ⟨v.length - 3, by omega⟩
    have hrcu : tribRoot ^ (k + 3) ≤ (5437 / 10000 : ℝ) ^ 3 := by
      rw [pow_add]
      have hk : tribRoot ^ k ≤ 1 := pow_le_one₀ hrp.le (by linarith)
      have hsq : tribRoot ^ 2 ≤ (5437 / 10000 : ℝ) ^ 2 := by nlinarith
      have hcu : tribRoot ^ 3 ≤ (5437 / 10000 : ℝ) ^ 3 := by
        rw [pow_succ]
        calc tribRoot ^ 2 * tribRoot ≤ (5437 / 10000 : ℝ) ^ 2 * (5437 / 10000 : ℝ) :=
              mul_le_mul hsq hru.le hrp.le (by positivity)
          _ = (5437 / 10000 : ℝ) ^ 3 := by ring
      calc tribRoot ^ k * tribRoot ^ 3 ≤ 1 * (5437 / 10000 : ℝ) ^ 3 :=
            mul_le_mul hk hcu (pow_nonneg hrp.le 3) zero_le_one
        _ = (5437 / 10000 : ℝ) ^ 3 := one_mul _
    have hL_nn : 0 ≤ tribRoot ^ (k + 3) * pisotDot (opX (List.tribState u)) :=
      mul_nonneg (pow_nonneg hrp.le _) hPX_nn
    have hPX_pow : tribRoot ^ (k + 3) * pisotDot (opX (List.tribState u)) ≤
        (1 + tribRoot) * tribPisot := by
      rw [hm3] at hPu
      rw [hPX_eq]
      calc tribRoot ^ (k + 3) * ((1 + tribRoot) * pisotDot (List.tribState u))
          = (1 + tribRoot) * (tribRoot ^ (k + 3) * pisotDot (List.tribState u)) := by ring
        _ ≤ (1 + tribRoot) * tribPisot := mul_le_mul_of_nonneg_left hPu (by positivity)
    rw [hm3] at hrv hPv0 hPv ⊢
    have hm_lo : (5437 / 10000 : ℝ) ^ 3 * -(32 / 10 : ℝ) ≤
        tribRoot ^ (k + 3) *
          pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) := by
      nlinarith
    have hm_hi : tribRoot ^ (k + 3) *
        pisotDot (List.tribState (z ++ v) - opX (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) ^ 3 * (20 / 10 : ℝ) := by
      nlinarith
    have hprod_hi : (1 + tribRoot) * tribPisot ≤
        (1 + (5437 / 10000 : ℝ)) * (18396 / 10000 : ℝ) := by nlinarith
    constructor <;> linarith

/-- Escape-window bound for `opY`: `|P(ds)| ≤ 63 / 10`. -/
theorem abs_pisotDot_escape_Y {w z u v : List Bool} (hwu : (w ++ u).No111) (hzv : (z ++ v).No111)
    (hlen : u.length = v.length)
    (hN : tribValDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) = -1 ∨
      tribValDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) = 0) :
    |pisotDot (List.tribState z - opY (List.tribState w))| ≤ (63 / 10 : ℝ) := by
  have hu : u.No111 := hwu.of_suffix (List.suffix_append w u)
  have hv : v.No111 := hzv.of_suffix (List.suffix_append z v)
  have ⟨hrl, hru⟩ := tribRoot_mem_Ioo
  have ⟨hpl, hpu⟩ := tribPisot_mem_Ioo
  have ⟨hcl, hcu⟩ := pisotSlope_bounds
  have hrp := tribRoot_pos
  have hPend : -(32 / 10 : ℝ) ≤
      pisotDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) ∧
      pisotDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) ≤ (16 / 10 : ℝ) := by
    rw [pisotDot_eq_of_phiDot_of_tribValDot, phiDot_sub]
    have hz := phiDot_tribState_bounds (z ++ v)
    have hw := phiDot_tribState_add_step_bounds (w ++ u)
    rw [← opY_def] at hw
    rcases hN with hN | hN <;> rw [hN]
    · norm_num; constructor <;> linarith
    · norm_num; constructor <;> linarith
  have hPeq := pisotDot_prefix_eq_of_op opY opY_add opY_tribStep_false w z hlen
  have hrv : 0 ≤ tribRoot ^ v.length := pow_nonneg hrp.le _
  have hPsv_nn := pisotDot_tribState_nonneg v
  have hPsu_nn := pisotDot_tribState_nonneg u
  have hPY_eq : pisotDot (opY (List.tribState u)) = (tribPisot + 1) * pisotDot (List.tribState u) :=
    pisotDot_opY (List.tribState u)
  have hPY_nn : 0 ≤ pisotDot (opY (List.tribState u)) := by
    rw [hPY_eq]; exact mul_nonneg (by positivity) hPsu_nn
  have ⟨hPv0, hPv⟩ := pisotDot_tribState_le hv
  have ⟨hPu0, hPu⟩ := pisotDot_tribState_le hu
  rw [hlen] at hPu hPu0
  rw [hPeq, abs_le]
  rcases Nat.eq_zero_or_pos v.length with hv0 | hvp
  · have hv_nil : v = [] := List.length_eq_zero_iff.mp hv0
    have hu_nil : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hPsv0 : pisotDot (List.tribState v) = 0 := by simp [hv_nil]
    have hPsu0 : pisotDot (List.tribState u) = 0 := by simp [hu_nil]
    rw [hv0]
    simp only [pow_zero, one_mul, hPsv0, hPY_eq, hPsu0, mul_zero, sub_zero, add_zero]
    constructor <;> linarith
  · obtain ⟨k, hm1⟩ : ∃ k, v.length = k + 1 := ⟨v.length - 1, by omega⟩
    have hrk : tribRoot ^ (k + 1) ≤ (5437 / 10000 : ℝ) := by
      rw [pow_succ]
      have hk : tribRoot ^ k ≤ 1 := pow_le_one₀ hrp.le (by linarith)
      calc tribRoot ^ k * tribRoot ≤ 1 * (5437 / 10000 : ℝ) :=
            mul_le_mul hk hru.le hrp.le zero_le_one
        _ = (5437 / 10000 : ℝ) := one_mul _
    have hL_nn : 0 ≤ tribRoot ^ (k + 1) * pisotDot (opY (List.tribState u)) :=
      mul_nonneg (pow_nonneg hrp.le _) hPY_nn
    have hPY_pow : tribRoot ^ (k + 1) * pisotDot (opY (List.tribState u)) ≤
        (tribPisot + 1) * tribPisot := by
      rw [hm1] at hPu
      rw [hPY_eq]
      calc tribRoot ^ (k + 1) * ((tribPisot + 1) * pisotDot (List.tribState u))
          = (tribPisot + 1) * (tribRoot ^ (k + 1) * pisotDot (List.tribState u)) := by ring
        _ ≤ (tribPisot + 1) * tribPisot := mul_le_mul_of_nonneg_left hPu (by positivity)
    rw [hm1] at hrv hPv0 hPv ⊢
    have hm_lo : (5437 / 10000 : ℝ) * -(32 / 10 : ℝ) ≤
        tribRoot ^ (k + 1) *
          pisotDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) := by
      nlinarith
    have hm_hi : tribRoot ^ (k + 1) *
        pisotDot (List.tribState (z ++ v) - opY (List.tribState (w ++ u))) ≤
        (5437 / 10000 : ℝ) * (16 / 10 : ℝ) := by
      nlinarith
    have hprod_hi : (tribPisot + 1) * tribPisot ≤
        ((18396 / 10000 : ℝ) + 1) * (18396 / 10000 : ℝ) := by nlinarith
    constructor <;> linarith

end Papers.arxiv_2210_03996
