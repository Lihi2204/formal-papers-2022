module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller,
   "The $\mathcal{R}$-height of semigroups and their bi-ideals", arXiv:2204.03377 (v2),
   https://arxiv.org/abs/2204.03377v2. Original paper copyright (c) 2022 Craig Miller, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2204_03377.Bounds
public import Mathlib.Data.Fintype.Card

/-!
# Finite Left-Ideal Presentation Semigroup `LeftCSSemigroup n` (`thm:leftideal,CS`)

This module defines the finite semigroup presentation `LeftCSSemigroup n` ($n \ge 2$) and its
left ideal `leftCSIdeal n` from Theorem `\label{thm:leftideal,CS}` of Craig Miller,
*"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`,
`main.tex:660-671`), establishes the normal-form bijection onto
`Option (Fin 3 × Fin (n - 1) × Fin 2)` (showing $|S| = 6(n - 1) + 1$) via a van der Waerden
right-action representation on $6(n - 1) + 2$ states, and exports the right- and
left-multiplication tables used in `LeftCSAndHeightComparisons`.

## Main declarations

- `Papers.arxiv_2204_03377.LeftCSGen`, `Papers.arxiv_2204_03377.leftCSRels`,
  `Papers.arxiv_2204_03377.LeftCSSemigroup`, `Papers.arxiv_2204_03377.leftCSOf`,
  `Papers.arxiv_2204_03377.leftCSIdeal`.
- `Papers.arxiv_2204_03377.leftCSSemigroupEquiv`,
  `Papers.arxiv_2204_03377.leftCSSemigroup_card`,
  `Papers.arxiv_2204_03377.leftCSElem`.

## Source correspondence

- `main.tex` (`arXiv:2204.03377v2`, Section 4, lines 660–671):
  presentation semigroup $S$ with $|S| = 6(n - 1) + 1$ and left ideal $A = S^1 \{x, y\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### Finite Completely Simple Kernel Presentation (`thm:leftideal,CS`) -/

section LeftIdealCS

/-- Three generators `{x, y, z}` of the finite semigroup in Theorem `\label{thm:leftideal,CS}`. -/
inductive LeftCSGen : Type
  | x : LeftCSGen
  | y : LeftCSGen
  | z : LeftCSGen
  deriving DecidableEq

instance instFintypeLeftCSGen : Fintype LeftCSGen where
  elems := ⟨[LeftCSGen.x, LeftCSGen.y, LeftCSGen.z], by decide⟩
  complete g := by cases g <;> simp

/-- Positive power $a^{k+1}$ in `FreeSemigroup LeftCSGen`, avoiding $0$-power ambiguity at
$n = 2$. -/
@[expose] def leftCSPowSucc (a : LeftCSGen) : ℕ → FreeSemigroup LeftCSGen
  | 0 => FreeSemigroup.of a
  | k + 1 => leftCSPowSucc a k * FreeSemigroup.of a

private lemma leftCSPowSucc_zero (a : LeftCSGen) :
    leftCSPowSucc a 0 = FreeSemigroup.of a := rfl
private lemma leftCSPowSucc_succ (a : LeftCSGen) (k : ℕ) :
    leftCSPowSucc a (k + 1) = leftCSPowSucc a k * FreeSemigroup.of a := rfl

/-- Defining relations on `WithZero (FreeSemigroup LeftCSGen)` for `\label{thm:leftideal,CS}`
($n \ge 2$). -/
@[expose] def leftCSRels (n : ℕ) :
    Set (WithZero (FreeSemigroup LeftCSGen) × WithZero (FreeSemigroup LeftCSGen)) :=
  let gx := FreeSemigroup.of LeftCSGen.x
  let gy := FreeSemigroup.of LeftCSGen.y
  let gz := FreeSemigroup.of LeftCSGen.z
  { (↑(gx * gy * gz), ↑gx), (↑(gy * gz * gy), ↑gy), (↑(gz * gy * gz), ↑gz),
    (↑(leftCSPowSucc LeftCSGen.x (n - 1)), 0), (↑(gy * gy), 0), (↑(gz * gz), 0),
    (↑(gx * gz), 0), (↑(gy * gx), 0), (↑(gz * leftCSPowSucc LeftCSGen.x (n - 2)), 0) }

lemma leftCSRels_def (n : ℕ) :
    leftCSRels n =
      let gx := FreeSemigroup.of LeftCSGen.x
      let gy := FreeSemigroup.of LeftCSGen.y
      let gz := FreeSemigroup.of LeftCSGen.z
      { (↑(gx * gy * gz), ↑gx), (↑(gy * gz * gy), ↑gy), (↑(gz * gy * gz), ↑gz),
        (↑(leftCSPowSucc LeftCSGen.x (n - 1)), 0), (↑(gy * gy), 0), (↑(gz * gz), 0),
        (↑(gx * gz), 0), (↑(gy * gx), 0), (↑(gz * leftCSPowSucc LeftCSGen.x (n - 2)), 0) } := rfl

/-- The finite semigroup $S$ defined by the presentation in Theorem `\label{thm:leftideal,CS}`. -/
abbrev LeftCSSemigroup (n : ℕ) : Type := PresentedSemigroupWithZero (leftCSRels n)

/-- Canonical generator embedding `LeftCSGen → LeftCSSemigroup n`. -/
@[expose] def leftCSOf (n : ℕ) (g : LeftCSGen) : LeftCSSemigroup n :=
  PresentedSemigroupWithZero.of (leftCSRels n) g

lemma leftCSOf_def (n : ℕ) (g : LeftCSGen) :
    leftCSOf n g = PresentedSemigroupWithZero.of (leftCSRels n) g := rfl

/-- The left ideal $A = S^1 \{x, y\}$ of `LeftCSSemigroup n`. -/
@[expose] def leftCSIdeal (n : ℕ) : LeftIdeal (LeftCSSemigroup n) :=
  LeftIdeal.span {leftCSOf n .x, leftCSOf n .y}

lemma leftCSIdeal_def (n : ℕ) :
    leftCSIdeal n = LeftIdeal.span {leftCSOf n .x, leftCSOf n .y} := rfl

private inductive State (n : ℕ) : Type
  | one : State n | zero : State n
  | elem (row : Fin 3) (k : Fin (n - 1)) (col : Fin 2) : State n
  deriving DecidableEq

private def stepX (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 0 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then
      if col.1 = 1 then if hk : 1 < n - 1 then .elem 1 ⟨1, hk⟩ 0 else .zero else .zero
    else if col.1 = 0 then
      if hk : k.1 + 1 < n - 1 then .elem row ⟨k.1 + 1, hk⟩ 0 else .zero
    else .zero

private def stepY (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 1 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then if col.1 = 1 then .elem 1 k 0 else .zero
    else if col.1 = 0 then .elem row k 1 else .zero

private def stepZ (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 2 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then if col.1 = 0 then .elem 1 k 1 else .zero
    else if col.1 = 1 then .elem row k 0 else .zero

private def step (n : ℕ) (st : State n) : LeftCSGen → State n
  | .x => stepX n st | .y => stepY n st | .z => stepZ n st

private def ZeroEnd (n : ℕ) : Type :=
  {f : EndRight (State n) // f.unop State.zero = State.zero}

private instance instSemigroupWithZeroZeroEnd (n : ℕ) : SemigroupWithZero (ZeroEnd n) where
  mul f g := ⟨f.1 * g.1, by simp only [EndRight.mul_apply, f.2, g.2]⟩
  mul_assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)
  zero := ⟨EndRight.of (State n) (fun _ ↦ State.zero), rfl⟩
  zero_mul f := Subtype.ext (EndRight.ext fun _ ↦ f.2)
  mul_zero _ := Subtype.ext (EndRight.ext fun _ ↦ rfl)

private def stepGen (n : ℕ) (g : LeftCSGen) : ZeroEnd n :=
  ⟨EndRight.of (State n) (fun st ↦ step n st g), by cases g <;> rfl⟩

private lemma stepPowX_eval {n : ℕ} (m : ℕ) (st : State n) :
    (SemigroupWithZeroPresentation.eval (stepGen n)
      (leftCSPowSucc .x m : WithZero (FreeSemigroup LeftCSGen))).1.unop st =
      (stepX n)^[m + 1] st := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [leftCSPowSucc_succ, WithZero.coe_mul, map_mul]
    change stepX n ((SemigroupWithZeroPresentation.eval (stepGen n)
      (leftCSPowSucc .x m : WithZero (FreeSemigroup LeftCSGen))).1.unop st) = _
    rw [ih, ← Function.iterate_succ_apply' (stepX n) (m + 1) st]

private lemma iterate_stepX_zero (n m : ℕ) : (stepX n)^[m] .zero = .zero := by
  induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma iterate_stepX_elem_reg {n : ℕ} (m : ℕ) (row : Fin 3) (k : Fin (n - 1))
    (hreg : row.1 = 0 ∨ row.1 = 2 ∨ 1 ≤ k.1) :
    (stepX n)^[m] (.elem row k 0) =
      if hk : k.1 + m < n - 1 then .elem row ⟨k.1 + m, hk⟩ 0 else .zero := by
  induction m generalizing k with
  | zero => simp [k.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hstep : stepX n (.elem row k 0) =
        if hk : k.1 + 1 < n - 1 then .elem row ⟨k.1 + 1, hk⟩ 0 else .zero := by
      rcases hreg with hr0 | hr2 | hk1
      · simp [stepX, hr0]
      · simp [stepX, hr2]
      · simp [stepX, show k.1 ≠ 0 by omega]
    rw [hstep]
    by_cases hk : k.1 + 1 < n - 1
    · simp only [hk, ↓reduceDIte]
      rw [ih ⟨k.1 + 1, hk⟩ (Or.inr (Or.inr (by dsimp; omega)))]
      by_cases hkm : k.1 + (m + 1) < n - 1
      · simp only [show k.1 + 1 + m < n - 1 by omega, hkm, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [show ¬ (k.1 + 1 + m < n - 1) by omega, hkm, ↓reduceDIte]
    · simp only [hk, show ¬ (k.1 + (m + 1) < n - 1) by omega, ↓reduceDIte, iterate_stepX_zero]

private lemma iterate_stepX_n {n : ℕ} (hn : 2 ≤ n) (st : State n) :
    (stepX n)^[n] st = .zero := by
  have hiter : (stepX n)^[n] st = (stepX n)^[n - 1] (stepX n st) := by
    rw [← Function.iterate_succ_apply (stepX n) (n - 1) st, show (n - 1).succ = n by omega]
  rw [hiter]
  have hcases : stepX n st = .zero ∨
      ∃ r k, stepX n st = .elem r k 0 ∧ (r.1 = 0 ∨ r.1 = 2 ∨ 1 ≤ k.1) := by
    cases st with
    | zero => exact Or.inl rfl
    | one =>
      by_cases h0n : 0 < n - 1
      · exact Or.inr ⟨0, ⟨0, h0n⟩, by simp [stepX, h0n], Or.inl rfl⟩
      · exact Or.inl (by simp [stepX, h0n])
    | elem row k col =>
      dsimp only [stepX]; split_ifs with h1 hc1 hk1 hc0 hk2 <;>
        [exact Or.inr ⟨1, ⟨1, hk1⟩, rfl, Or.inr (Or.inr (by dsimp; omega))⟩;
         exact Or.inl rfl; exact Or.inl rfl;
         (refine Or.inr ⟨row, ⟨k.1 + 1, hk2⟩, rfl, ?_⟩
          fin_cases row <;> [exact Or.inl rfl; exact Or.inr (Or.inr (by dsimp; omega));
            exact Or.inr (Or.inl rfl)]);
         exact Or.inl rfl; exact Or.inl rfl]
  rcases hcases with h0 | ⟨r, k, hst, hreg⟩
  · rw [h0, iterate_stepX_zero]
  · rw [hst, iterate_stepX_elem_reg (n - 1) r k hreg]
    simp only [show ¬ (k.1 + (n - 1) < n - 1) by omega, ↓reduceDIte]

private lemma iterate_stepX_z {n : ℕ} (hn : 2 ≤ n) (st : State n) :
    (stepX n)^[n - 1] (stepZ n st) = .zero := by
  have h0n : 0 < n - 1 := by omega
  have hiter1 : ∀ x : State n, (stepX n)^[n - 1] x = (stepX n)^[n - 2] (stepX n x) := fun x ↦ by
    rw [← Function.iterate_succ_apply (stepX n) (n - 2) x, show (n - 2).succ = n - 1 by omega]
  cases st with
  | zero => exact iterate_stepX_zero n _
  | one =>
    change (stepX n)^[n - 1] (if h : 0 < n - 1 then .elem 2 ⟨0, h⟩ 0 else .zero) = .zero
    simp only [h0n, ↓reduceDIte, iterate_stepX_elem_reg (n - 1) 2 ⟨0, h0n⟩ (Or.inr (Or.inl rfl)),
      Nat.zero_add, lt_self_iff_false]
  | elem row k col =>
    dsimp only [stepZ]; split_ifs with h1 hc0 hc1
    · have hr1 : row = 1 := Fin.ext h1.1; have hk0 : k = ⟨0, h0n⟩ := Fin.ext h1.2
      subst hr1 hk0; rw [hiter1]
      change (stepX n)^[n - 2] (if hk : 1 < n - 1 then .elem 1 ⟨1, hk⟩ 0 else .zero) = .zero
      split_ifs with hk1
      · rw [iterate_stepX_elem_reg (n - 2) 1 ⟨1, hk1⟩ (Or.inr (Or.inr (by dsimp; omega)))]
        simp only [show ¬ (1 + (n - 2) < n - 1) by omega, ↓reduceDIte]
      · exact iterate_stepX_zero n _
    · exact iterate_stepX_zero n _
    · have hreg : row.1 = 0 ∨ row.1 = 2 ∨ 1 ≤ k.1 := by
        fin_cases row <;> [exact Or.inl rfl; exact Or.inr (Or.inr (by simp at h1; omega));
          exact Or.inr (Or.inl rfl)]
      rw [iterate_stepX_elem_reg (n - 1) row k hreg]
      simp only [show ¬ (k.1 + (n - 1) < n - 1) by omega, ↓reduceDIte]
    · exact iterate_stepX_zero n _

private lemma stepGen_respects {n : ℕ} (hn : 2 ≤ n) :
    ∀ u v, (u, v) ∈ leftCSRels n →
      SemigroupWithZeroPresentation.eval (stepGen n) u =
        SemigroupWithZeroPresentation.eval (stepGen n) v := by
  have h0n : 0 < n - 1 := by omega
  intro u v huv; apply Subtype.ext; apply EndRight.ext; intro st
  rcases huv with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · change stepZ n (stepY n (stepX n st)) = stepX n st
    cases st with
    | zero => rfl | one => simp [stepX, stepY, stepZ, h0n]
    | elem row k col => dsimp only [stepX]; split_ifs <;> simp [stepY, stepZ]
  · change stepY n (stepZ n (stepY n st)) = stepY n st
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, h0n]
    | elem row k col =>
      fin_cases row <;> fin_cases col <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, hk0]
  · change stepZ n (stepY n (stepZ n st)) = stepZ n st
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, h0n]
    | elem row k col =>
      fin_cases row <;> fin_cases col <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, hk0]
  · rw [SemigroupWithZeroPresentation.eval_zero, stepPowX_eval, show (n - 1) + 1 = n by omega]
    exact iterate_stepX_n hn st
  · change stepY n (stepY n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepY, h0n]
    | elem row k col =>
      fin_cases row <;> fin_cases col <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, hk0]
  · change stepZ n (stepZ n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepZ, h0n]
    | elem row k col =>
      fin_cases row <;> fin_cases col <;> by_cases hk0 : k.1 = 0 <;> simp [stepZ, hk0]
  · change stepZ n (stepX n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepZ, h0n]
    | elem row k col => dsimp only [stepX]; split_ifs <;> simp [stepZ]
  · change stepX n (stepY n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepY, h0n]
    | elem row k col =>
      fin_cases row <;> fin_cases col <;> by_cases hk0 : k.1 = 0 <;> simp [stepX, stepY, hk0]
  · rw [SemigroupWithZeroPresentation.eval_zero, WithZero.coe_mul, map_mul]
    change (SemigroupWithZeroPresentation.eval (stepGen n)
      (leftCSPowSucc .x (n - 2) : WithZero (FreeSemigroup LeftCSGen))).1.unop (stepZ n st) = .zero
    rw [stepPowX_eval, show (n - 2) + 1 = n - 1 by omega]; exact iterate_stepX_z hn st

private def toZeroEndHom {n : ℕ} (hn : 2 ≤ n) : LeftCSSemigroup n →ₙ* ZeroEnd n :=
  PresentedSemigroupWithZero.lift (stepGen n) (stepGen_respects hn)

private lemma toZeroEndHom_mul_apply {n : ℕ} (hn : 2 ≤ n) (a b : LeftCSSemigroup n)
    (st : State n) : (toZeroEndHom hn (a * b)).1.unop st =
      (toZeroEndHom hn b).1.unop ((toZeroEndHom hn a).1.unop st) := by rw [map_mul]; rfl

private def decodeState {n : ℕ} : State n → Option (Fin 3 × Fin (n - 1) × Fin 2)
  | .zero => none | .one => none | .elem r k c => some (r, k, c)
private def stateOfNF {n : ℕ} : Option (Fin 3 × Fin (n - 1) × Fin 2) → State n
  | none => .zero | some (r, k, c) => .elem r k c
private def stepNF {n : ℕ} (u : Option (Fin 3 × Fin (n - 1) × Fin 2)) (g : LeftCSGen) :
    Option (Fin 3 × Fin (n - 1) × Fin 2) := decodeState (step n (stateOfNF u) g)
private def toNF {n : ℕ} (hn : 2 ≤ n) (q : LeftCSSemigroup n) :
    Option (Fin 3 × Fin (n - 1) × Fin 2) := decodeState ((toZeroEndHom hn q).1.unop .one)

private def powX (n m : ℕ) : LeftCSSemigroup n :=
  PresentedSemigroupWithZero.mk (leftCSRels n) (leftCSPowSucc .x m)
private lemma powX_zero (n : ℕ) : powX n 0 = leftCSOf n .x := rfl
private lemma powX_succ (n m : ℕ) : powX n (m + 1) = powX n m * leftCSOf n .x := by
  change PresentedSemigroupWithZero.mk (leftCSRels n)
      (↑(leftCSPowSucc LeftCSGen.x m * FreeSemigroup.of LeftCSGen.x)) = _
  rw [WithZero.coe_mul, map_mul]; rfl

private lemma rel_triple {n : ℕ} (a b c : LeftCSGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c),
      ↑(FreeSemigroup.of a)) ∈ leftCSRels n) :
    leftCSOf n a * leftCSOf n b * leftCSOf n c = leftCSOf n a := by
  simpa only [leftCSOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using
    PresentedSemigroupWithZero.mk_eq_mk_of_mem h
private lemma rel_pair_zero {n : ℕ} (a b : LeftCSGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b),
      (0 : WithZero (FreeSemigroup LeftCSGen))) ∈ leftCSRels n) :
    leftCSOf n a * leftCSOf n b = 0 := by
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem h).trans
    (PresentedSemigroupWithZero.mk_zero (R := leftCSRels n))
  simpa only [leftCSOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using hm
private lemma rel_xyz (n : ℕ) : leftCSOf n .x * leftCSOf n .y * leftCSOf n .z = leftCSOf n .x :=
  rel_triple .x .y .z (by simp [leftCSRels])
private lemma rel_yzy_assoc (n : ℕ) :
    leftCSOf n .y * (leftCSOf n .z * leftCSOf n .y) = leftCSOf n .y := by
  rw [← mul_assoc]; exact rel_triple .y .z .y (by simp [leftCSRels])
private lemma rel_zyz_assoc (n : ℕ) :
    leftCSOf n .z * (leftCSOf n .y * leftCSOf n .z) = leftCSOf n .z := by
  rw [← mul_assoc]; exact rel_triple .z .y .z (by simp [leftCSRels])
private lemma rel_powX (n : ℕ) : powX n (n - 1) = 0 :=
  (PresentedSemigroupWithZero.mk_eq_mk_of_mem (R := leftCSRels n) (by simp [leftCSRels])).trans
    (PresentedSemigroupWithZero.mk_zero (R := leftCSRels n))
private lemma rel_z_powX (n : ℕ) : leftCSOf n .z * powX n (n - 2) = 0 := by
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem (show
    (↑(FreeSemigroup.of LeftCSGen.z * leftCSPowSucc LeftCSGen.x (n - 2)),
      (0 : WithZero (FreeSemigroup LeftCSGen))) ∈ leftCSRels n by simp [leftCSRels])).trans
    (PresentedSemigroupWithZero.mk_zero (R := leftCSRels n))
  simpa only [powX, leftCSOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using hm
private lemma rel_yy (n : ℕ) : leftCSOf n .y * leftCSOf n .y = 0 :=
  rel_pair_zero .y .y (by simp [leftCSRels])
private lemma rel_zz (n : ℕ) : leftCSOf n .z * leftCSOf n .z = 0 :=
  rel_pair_zero .z .z (by simp [leftCSRels])
private lemma rel_xz (n : ℕ) : leftCSOf n .x * leftCSOf n .z = 0 :=
  rel_pair_zero .x .z (by simp [leftCSRels])
private lemma rel_yx (n : ℕ) : leftCSOf n .y * leftCSOf n .x = 0 :=
  rel_pair_zero .y .x (by simp [leftCSRels])

private lemma powX_mul_z (n m : ℕ) : powX n m * leftCSOf n .z = 0 := by
  cases m with | zero => exact rel_xz n | succ m => rw [powX_succ, mul_assoc, rel_xz, mul_zero]
private lemma powX_mul_yz_assoc (n m : ℕ) :
    powX n m * (leftCSOf n .y * leftCSOf n .z) = powX n m := by
  cases m with
  | zero => rw [← mul_assoc]; exact rel_xyz n
  | succ m => rw [powX_succ, mul_assoc, ← mul_assoc (leftCSOf n .x), rel_xyz]

private def addCol (n : ℕ) (a : LeftCSSemigroup n) (c : Fin 2) : LeftCSSemigroup n :=
  if c.1 = 0 then a else a * leftCSOf n .y

/-- Canonical normal-form element in row `r`, level `k`, and column `c` of
`LeftCSSemigroup n`. -/
def leftCSElem (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) : LeftCSSemigroup n :=
  if r.1 = 0 then addCol n (powX n k.1) c
  else if r.1 = 1 then
    if k.1 = 0 then if c.1 = 0 then leftCSOf n .y else leftCSOf n .y * leftCSOf n .z
    else addCol n (leftCSOf n .y * leftCSOf n .z * powX n (k.1 - 1)) c
  else if k.1 = 0 then addCol n (leftCSOf n .z) c
  else addCol n (leftCSOf n .z * powX n (k.1 - 1)) c

private def ofNF (n : ℕ) : Option (Fin 3 × Fin (n - 1) × Fin 2) → LeftCSSemigroup n
  | none => 0 | some (r, k, c) => leftCSElem n r k c

private lemma toZeroEndHom_powX {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (st : State n) :
    (toZeroEndHom hn (powX n m)).1.unop st = (stepX n)^[m + 1] st :=
  stepPowX_eval m st

private lemma toZeroEndHom_addCol {n : ℕ} (hn : 2 ≤ n) (a : LeftCSSemigroup n)
    (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) (hreg : r.1 = 0 ∨ r.1 = 2 ∨ 1 ≤ k.1)
    (ha : (toZeroEndHom hn a).1.unop .one = .elem r k 0) :
    (toZeroEndHom hn (addCol n a c)).1.unop .one = .elem r k c := by
  have hk_not : ¬ (r.1 = 1 ∧ k.1 = 0) := by omega
  fin_cases c
  · exact ha
  · simp only [addCol, Nat.one_ne_zero, ↓reduceIte, toZeroEndHom_mul_apply, ha]
    change step n (.elem r k 0) .y = .elem r k 1; simp [step, stepY, hk_not]

private lemma toZeroEndHom_ofElem {n : ℕ} (hn : 2 ≤ n) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    (toZeroEndHom hn (leftCSElem n r k c)).1.unop .one = .elem r k c := by
  have h0n : 0 < n - 1 := by omega
  fin_cases r
  · refine toZeroEndHom_addCol hn (powX n k.1) 0 k c (Or.inl rfl) ?_
    rw [toZeroEndHom_powX, Function.iterate_succ_apply]; simp only [stepX, h0n, ↓reduceDIte]
    rw [iterate_stepX_elem_reg k.1 0 ⟨0, h0n⟩ (Or.inl rfl)]
    simp only [Nat.zero_add, k.isLt, ↓reduceDIte, Fin.eta]
  · by_cases hk0 : k.1 = 0
    · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
      fin_cases c
      · simp [leftCSElem,
          show ∀ g st, (toZeroEndHom hn (leftCSOf n g)).1.unop st = step n st g from
            fun _ _ ↦ rfl, step, stepY, h0n]
      · have he : leftCSElem n 1 ⟨0, h0n⟩ 1 = leftCSOf n .y * leftCSOf n .z := by
          simp only [leftCSElem, Fin.val_one, ↓reduceIte, one_ne_zero]
        change (toZeroEndHom hn (leftCSElem n 1 ⟨0, h0n⟩ 1)).1.unop .one = .elem 1 ⟨0, h0n⟩ 1
        rw [he, toZeroEndHom_mul_apply]
        simp [show ∀ g st, (toZeroEndHom hn (leftCSOf n g)).1.unop st = step n st g from
          fun _ _ ↦ rfl, step, stepY, stepZ, h0n]
    · have h1n : 1 < n - 1 := by omega
      simp only [leftCSElem, ↓reduceIte, hk0]
      refine toZeroEndHom_addCol hn _ 1 k c (Or.inr (Or.inr (by omega))) ?_
      rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_powX]
      simp only [show ∀ g st, (toZeroEndHom hn (leftCSOf n g)).1.unop st = step n st g from
        fun _ _ ↦ rfl, step, stepY, stepZ, h0n, ↓reduceDIte, Fin.val_one,
        and_self, ↓reduceIte, Function.iterate_succ_apply]
      change (stepX n)^[k.1 - 1] (stepX n (.elem 1 ⟨0, h0n⟩ 1)) = .elem 1 k 0
      simp only [stepX, Fin.val_one, and_self, ↓reduceIte, h1n, ↓reduceDIte,
        iterate_stepX_elem_reg (k.1 - 1) 1 ⟨1, h1n⟩ (Or.inr (Or.inr (by dsimp; omega))),
        show 1 + (k.1 - 1) < n - 1 by have := k.isLt; omega]
      congr 1; exact Fin.ext (by dsimp; omega)
  · by_cases hk0 : k.1 = 0
    · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
      simp only [leftCSElem, ↓reduceIte]
      refine toZeroEndHom_addCol hn _ 2 ⟨0, h0n⟩ c (Or.inr (Or.inl rfl)) ?_
      simp [show ∀ g st, (toZeroEndHom hn (leftCSOf n g)).1.unop st = step n st g from
        fun _ _ ↦ rfl, step, stepZ, h0n]
    · simp only [leftCSElem, ↓reduceIte, hk0]
      refine toZeroEndHom_addCol hn _ 2 k c (Or.inr (Or.inl rfl)) ?_
      rw [toZeroEndHom_mul_apply, toZeroEndHom_powX]
      simp only [show ∀ g st, (toZeroEndHom hn (leftCSOf n g)).1.unop st = step n st g from
        fun _ _ ↦ rfl, step, stepZ, h0n, ↓reduceDIte, show (k.1 - 1) + 1 = k.1 by omega,
        iterate_stepX_elem_reg k.1 2 ⟨0, h0n⟩ (Or.inr (Or.inl rfl)), Nat.zero_add, k.isLt, Fin.eta]

private lemma toNF_ofNF {n : ℕ} (hn : 2 ≤ n) (u : Option (Fin 3 × Fin (n - 1) × Fin 2)) :
    toNF hn (ofNF n u) = u := by
  cases u with
  | none => simp only [toNF, ofNF]; rfl
  | some p => rcases p with ⟨r, k, c⟩; simp only [toNF, ofNF, toZeroEndHom_ofElem, decodeState]

private lemma powX_mul_x_eq {n : ℕ} (k : Fin (n - 1)) :
    powX n k.1 * leftCSOf n .x = if k.1 + 1 < n - 1 then powX n (k.1 + 1) else 0 := by
  rw [← powX_succ]; split_ifs with hk <;> [rfl; rw [show k.1 + 1 = n - 1 by omega, rel_powX]]

private lemma z_powX_mul_x_eq {n : ℕ} (k : Fin (n - 1)) :
    (if k.1 = 0 then leftCSOf n .z else leftCSOf n .z * powX n (k.1 - 1)) * leftCSOf n .x =
      if k.1 + 1 < n - 1 then leftCSOf n .z * powX n k.1 else 0 := by
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, powX_zero]; split_ifs with hk1
    · rfl
    · simpa only [show n - 2 = 0 by omega, powX_zero] using rel_z_powX n
  · simp only [hk0, ↓reduceIte, mul_assoc, ← powX_succ, show k.1 - 1 + 1 = k.1 by omega]
    split_ifs with hk1 <;> [rfl; rw [show k.1 = n - 2 by omega, rel_z_powX]]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma ofElem_mul_x {n : ℕ} (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    leftCSElem n r k c * leftCSOf n .x = ofNF n (stepNF (some (r, k, c)) .x) := by
  have hp := powX_mul_x_eq k; have hz := z_powX_mul_x_eq k
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin2_cases c with rfl | rfl
  · rw [show leftCSElem n 0 k 0 = powX n k.1 by simp [leftCSElem, addCol], hp]
    by_cases hk : k.1 + 1 < n - 1 <;>
      simp [hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState, leftCSElem, addCol]
  · simp [leftCSElem, addCol, mul_assoc, rel_yx, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
  · by_cases hk0 : k.1 = 0
    · simp [leftCSElem, hk0, rel_yx, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
    · simp only [hk0, ↓reduceIte] at hz
      rw [show leftCSElem n 1 k 0 = leftCSOf n .y * (leftCSOf n .z * powX n (k.1 - 1)) by
        simp [leftCSElem, addCol, hk0, mul_assoc], mul_assoc, hz]
      by_cases hk : k.1 + 1 < n - 1
      · simp [hk, hk0, ofNF, stepNF, stateOfNF, step, stepX, decodeState, leftCSElem, addCol,
          mul_assoc]
      · simp [hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte] at hz
      rw [show leftCSElem n 1 k 1 = leftCSOf n .y * leftCSOf n .z by simp [leftCSElem, hk0],
        mul_assoc, hz]
      by_cases hk : 1 < n - 1
      · simp [hk0, hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState, leftCSElem, addCol,
          powX_zero, mul_assoc]
      · simp [hk0, hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
    · simp [leftCSElem, addCol, hk0, mul_assoc, rel_yx, ofNF, stepNF, stateOfNF, step, stepX,
        decodeState]
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte] at hz
      rw [show leftCSElem n 2 k 0 = leftCSOf n .z by simp [leftCSElem, addCol, hk0], hz]
      by_cases hk : 1 < n - 1
      · simp [hk0, hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState, leftCSElem, addCol,
          powX_zero]
      · simp [hk0, hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
    · simp only [hk0, ↓reduceIte] at hz
      rw [show leftCSElem n 2 k 0 = leftCSOf n .z * powX n (k.1 - 1) by
        simp [leftCSElem, addCol, hk0], hz]
      by_cases hk : k.1 + 1 < n - 1
      · simp [hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState, leftCSElem, addCol]
      · simp [hk, ofNF, stepNF, stateOfNF, step, stepX, decodeState]
  · by_cases hk0 : k.1 = 0 <;>
      simp [leftCSElem, addCol, hk0, ofNF, stepNF, stateOfNF, step, stepX, decodeState,
        mul_assoc, rel_yx]

private lemma ofNF_mul_of {n : ℕ} (u : Option (Fin 3 × Fin (n - 1) × Fin 2)) (g : LeftCSGen) :
    ofNF n u * leftCSOf n g = ofNF n (stepNF u g) := by
  cases u with
  | none => cases g <;> simp [ofNF, stepNF, stateOfNF, step, stepX, stepY, stepZ, decodeState]
  | some p =>
    rcases p with ⟨r, k, c⟩
    cases g with
    | x => exact ofElem_mul_x r k c
    | y => fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
      simp [ofNF, leftCSElem, addCol, hk0, stepNF, stateOfNF, step, stepY, decodeState, mul_assoc,
        rel_yy, rel_yzy_assoc]
    | z => fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
      simp [ofNF, leftCSElem, addCol, hk0, stepNF, stateOfNF, step, stepZ, decodeState, mul_assoc,
        powX_mul_z, powX_mul_yz_assoc, rel_zz, rel_zyz_assoc]

private def foldMul (n : ℕ) (q : LeftCSSemigroup n) : List LeftCSGen → LeftCSSemigroup n
  | [] => q | g :: gs => foldMul n (q * leftCSOf n g) gs

private lemma foldMul_mul_right (n : ℕ) (q₁ q₂ : LeftCSSemigroup n) (tl : List LeftCSGen) :
    foldMul n (q₁ * q₂) tl = q₁ * foldMul n q₂ tl := by
  induction tl generalizing q₂ with
  | nil => rfl
  | cons g gs ih => simp only [foldMul, mul_assoc, ih]

private lemma exists_ofNF {n : ℕ} (hn : 2 ≤ n) (q : LeftCSSemigroup n) : ∃ u, q = ofNF n u := by
  have h0n : 0 < n - 1 := by omega
  have hmk : ∀ hd tl, PresentedSemigroupWithZero.mk (leftCSRels n) (FreeSemigroup.mk hd tl) =
      foldMul n (leftCSOf n hd) tl := fun hd tl ↦ by
    induction tl generalizing hd with
    | nil => rfl
    | cons g gs ih =>
      change PresentedSemigroupWithZero.mk (leftCSRels n)
          ((FreeSemigroup.of hd * FreeSemigroup.mk g gs : FreeSemigroup LeftCSGen)) = _
      rw [WithZero.coe_mul, map_mul, ih g, ← foldMul_mul_right]; rfl
  have hfold : ∀ tl u, ∃ v, foldMul n (ofNF n u) tl = ofNF n v := fun tl u ↦ by
    induction tl generalizing u with
    | nil => exact ⟨u, rfl⟩
    | cons g gs ih => simp only [foldMul, ofNF_mul_of]; exact ih (stepNF u g)
  induction q using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => exact ⟨none, rfl⟩
  | coe w =>
    rcases w with ⟨hd, tl⟩; rw [hmk]
    have hgen : ∃ u, leftCSOf n hd = ofNF n u := by
      cases hd
      · exact ⟨some (0, ⟨0, h0n⟩, 0), by simp [ofNF, leftCSElem, addCol, powX_zero]⟩
      · exact ⟨some (1, ⟨0, h0n⟩, 0), by simp [ofNF, leftCSElem]⟩
      · exact ⟨some (2, ⟨0, h0n⟩, 0), by simp [ofNF, leftCSElem, addCol]⟩
    obtain ⟨u, hu⟩ := hgen; rw [hu]; exact hfold tl u

/-- Normal-form bijection `LeftCSSemigroup n ≃ Option (Fin 3 × Fin (n - 1) × Fin 2)`
($n \ge 2$). -/
noncomputable def leftCSSemigroupEquiv {n : ℕ} (hn : 2 ≤ n) :
    LeftCSSemigroup n ≃ Option (Fin 3 × Fin (n - 1) × Fin 2) where
  toFun := toNF hn
  invFun := ofNF n
  left_inv q := by obtain ⟨u, rfl⟩ := exists_ofNF hn q; rw [toNF_ofNF]
  right_inv u := toNF_ofNF hn u

/-- Finite structure on `LeftCSSemigroup n` for $n \ge 2$. -/
@[instance_reducible]
noncomputable def fintypeLeftCSSemigroup {n : ℕ} (hn : 2 ≤ n) : Fintype (LeftCSSemigroup n) :=
  Fintype.ofEquiv (Option (Fin 3 × Fin (n - 1) × Fin 2)) (leftCSSemigroupEquiv hn).symm

/-- Order of the presentation semigroup: $|S| = 6(n - 1) + 1$ for $n \ge 2$. -/
theorem leftCSSemigroup_card {n : ℕ} (hn : 2 ≤ n) :
    @Fintype.card (LeftCSSemigroup n) (fintypeLeftCSSemigroup hn) = 6 * (n - 1) + 1 := by
  let _ := fintypeLeftCSSemigroup hn
  rw [Fintype.card_congr (leftCSSemigroupEquiv hn), Fintype.card_option, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; ring

private lemma eq_iff_toZeroEndHom_one {n : ℕ} (hn : 2 ≤ n) {a b : LeftCSSemigroup n} :
    a = b ↔ (toZeroEndHom hn a).1.unop .one = (toZeroEndHom hn b).1.unop .one := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_ofNF hn a; obtain ⟨v, rfl⟩ := exists_ofNF hn b
  rw [← toNF_ofNF hn u, ← toNF_ofNF hn v]; exact congrArg (ofNF n) (congrArg decodeState h)

/-- Normal-form coordinates `(r, k, c)` determine `leftCSElem n r k c` injectively ($n \ge 2$). -/
theorem leftCSElem_inj {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Fin 3} {k₁ k₂ : Fin (n - 1)}
    {c₁ c₂ : Fin 2} :
    leftCSElem n r₁ k₁ c₁ = leftCSElem n r₂ k₂ c₂ ↔ r₁ = r₂ ∧ k₁ = k₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_ofElem, toZeroEndHom_ofElem] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- Every normal-form element `leftCSElem n r k c` is nonzero ($n \ge 2$). -/
theorem leftCSElem_ne_zero {n : ℕ} (hn : 2 ≤ n) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    leftCSElem n r k c ≠ 0 := by
  intro h0
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_ofElem] at h0
  change State.elem r k c = State.zero at h0; cases h0

/-- Exhaustiveness of `leftCSElem`: every element of `LeftCSSemigroup n` is `0` or
`leftCSElem n r k c`. -/
theorem exists_leftCSElem_or_zero {n : ℕ} (hn : 2 ≤ n) (s : LeftCSSemigroup n) :
    s = 0 ∨ ∃ r k c, s = leftCSElem n r k c := by
  obtain ⟨u, rfl⟩ := exists_ofNF hn s
  cases u with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- Normal-form expressions at $k = 0$ in terms of the generators $x, y, z$. -/
theorem leftCSElem_k0_eq {n : ℕ} (h0n : 0 < n - 1) :
    leftCSElem n 0 ⟨0, h0n⟩ 0 = leftCSOf n .x ∧
      leftCSElem n 0 ⟨0, h0n⟩ 1 = leftCSOf n .x * leftCSOf n .y ∧
      leftCSElem n 1 ⟨0, h0n⟩ 0 = leftCSOf n .y ∧
      leftCSElem n 1 ⟨0, h0n⟩ 1 = leftCSOf n .y * leftCSOf n .z ∧
      leftCSElem n 2 ⟨0, h0n⟩ 0 = leftCSOf n .z ∧
      leftCSElem n 2 ⟨0, h0n⟩ 1 = leftCSOf n .z * leftCSOf n .y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [leftCSElem, addCol, powX_zero]

/-- Right-multiplication of `leftCSElem` by generator `x`. -/
theorem leftCSElem_mul_x (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    leftCSElem n r k c * leftCSOf n .x =
      if r.1 = 1 ∧ k.1 = 0 then
        if c.1 = 1 then if hk : 1 < n - 1 then leftCSElem n 1 ⟨1, hk⟩ 0 else 0 else 0
      else if c.1 = 0 then
        if hk : k.1 + 1 < n - 1 then leftCSElem n r ⟨k.1 + 1, hk⟩ 0 else 0
      else 0 := by
  rw [show leftCSElem n r k c = ofNF n (some (r, k, c)) from rfl, ofNF_mul_of]
  simp only [stepNF, stateOfNF, step, stepX]; split_ifs <;> rfl

/-- Right-multiplication of `leftCSElem` by generator `y`. -/
theorem leftCSElem_mul_y (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    leftCSElem n r k c * leftCSOf n .y =
      if r.1 = 1 ∧ k.1 = 0 then if c.1 = 1 then leftCSElem n 1 k 0 else 0
      else if c.1 = 0 then leftCSElem n r k 1 else 0 := by
  rw [show leftCSElem n r k c = ofNF n (some (r, k, c)) from rfl, ofNF_mul_of]
  simp only [stepNF, stateOfNF, step, stepY]; split_ifs <;> rfl

/-- Right-multiplication of `leftCSElem` by generator `z`. -/
theorem leftCSElem_mul_z (n : ℕ) (r : Fin 3) (k : Fin (n - 1)) (c : Fin 2) :
    leftCSElem n r k c * leftCSOf n .z =
      if r.1 = 1 ∧ k.1 = 0 then if c.1 = 0 then leftCSElem n 1 k 1 else 0
      else if c.1 = 1 then leftCSElem n r k 0 else 0 := by
  rw [show leftCSElem n r k c = ofNF n (some (r, k, c)) from rfl, ofNF_mul_of]
  simp only [stepNF, stateOfNF, step, stepZ]; split_ifs <;> rfl

private lemma powX_succ_left (n m : ℕ) : powX n (m + 1) = leftCSOf n .x * powX n m := by
  induction m with
  | zero => rfl
  | succ m ih => conv_lhs => rw [powX_succ, ih, mul_assoc, ← powX_succ]

private lemma y_mul_powX (n m : ℕ) : leftCSOf n .y * powX n m = 0 := by
  cases m with
  | zero => exact rel_yx n
  | succ m => rw [powX_succ_left, ← mul_assoc, rel_yx, zero_mul]

private lemma addCol_zero (n : ℕ) (c : Fin 2) : addCol n 0 c = 0 := by
  fin_cases c <;> simp [addCol]

/-- Left-multiplication of `leftCSElem` by generators `x`, `y`, `z`. -/
theorem leftCSOf_mul_leftCSElem (n : ℕ) (g : LeftCSGen) (r : Fin 3) (k : Fin (n - 1))
    (c : Fin 2) :
    leftCSOf n g * leftCSElem n r k c =
      match g with
      | .x =>
        if r.1 = 0 then if hk : k.1 + 1 < n - 1 then leftCSElem n 0 ⟨k.1 + 1, hk⟩ c else 0
        else if r.1 = 1 then
          if k.1 = 0 then leftCSElem n 0 k ⟨1 - c.1, by omega⟩ else leftCSElem n 0 k c
        else 0
      | .y =>
        if r.1 = 2 then
          if k.1 = 0 then leftCSElem n 1 k ⟨1 - c.1, by omega⟩ else leftCSElem n 1 k c
        else 0
      | .z =>
        if r.1 = 0 then if hk : k.1 + 1 < n - 1 then leftCSElem n 2 ⟨k.1 + 1, hk⟩ c else 0
        else if r.1 = 1 then
          if k.1 = 0 then leftCSElem n 2 k ⟨1 - c.1, by omega⟩ else leftCSElem n 2 k c
        else 0 := by
  have hadd : ∀ a : LeftCSSemigroup n, leftCSOf n g * addCol n a c =
      addCol n (leftCSOf n g * a) c := fun a ↦ by fin_cases c <;> simp [addCol, mul_assoc]
  have hxyz : leftCSOf n .x * leftCSOf n .y * leftCSOf n .z = leftCSOf n .x := rel_xyz n
  have hklt := k.isLt
  cases g <;> rcases fin3_cases r with rfl | rfl | rfl
  · by_cases hk : k.1 + 1 < n - 1
    · simp [leftCSElem, hk, hadd, ← powX_succ_left]
    · rw [show leftCSElem n 0 k c = addCol n (powX n k.1) c by simp [leftCSElem], hadd,
        ← powX_succ_left, show k.1 + 1 = n - 1 by omega, rel_powX, addCol_zero]
      simp
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;>
        simp [leftCSElem, addCol, hk0, powX_zero, ← mul_assoc, hxyz]
    · simp only [leftCSElem, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0, hadd]
      rw [← mul_assoc (leftCSOf n .x), ← mul_assoc (leftCSOf n .x), hxyz, ← powX_succ_left,
        show k.1 - 1 + 1 = k.1 by omega]
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;> simp [leftCSElem, addCol, hk0, ← mul_assoc, rel_xz]
    · simp only [leftCSElem, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, hk0, hadd, ← mul_assoc, rel_xz, zero_mul, addCol_zero]
  · simp [leftCSElem, hadd, y_mul_powX, addCol_zero]
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;> simp [leftCSElem, hk0, ← mul_assoc, rel_yy]
    · simp [leftCSElem, hk0, hadd, ← mul_assoc, rel_yy, addCol_zero]
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;> simp [leftCSElem, addCol, hk0, rel_yzy_assoc]
    · simp only [leftCSElem, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hk0, hadd, ← mul_assoc]
  · by_cases hk : k.1 + 1 < n - 1
    · simp [leftCSElem, hk, hadd]
    · rw [show leftCSElem n 0 k c = addCol n (powX n k.1) c by simp [leftCSElem], hadd,
        show k.1 = n - 2 by omega, rel_z_powX, addCol_zero]
      simp [show ¬ ((n - 2 : ℕ) + 1 < n - 1) by omega]
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;> simp [leftCSElem, addCol, hk0, rel_zyz_assoc]
    · simp only [leftCSElem, Fin.val_one, Fin.val_two, Nat.one_ne_zero,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hk0, hadd]
      rw [← mul_assoc (leftCSOf n .z), rel_zyz_assoc]
  · by_cases hk0 : k.1 = 0
    · rcases fin2_cases c with rfl | rfl <;> simp [leftCSElem, addCol, hk0, ← mul_assoc, rel_zz]
    · simp only [leftCSElem, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, hk0, hadd, ← mul_assoc, rel_zz, zero_mul, addCol_zero]

end LeftIdealCS

end Papers.arxiv_2204_03377
