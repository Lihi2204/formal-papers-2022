module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.FrequentTransitions

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Shifted Polynomials and Transition Buckets

Defines real shifted quadratic forms (`Quad3`, `shiftPoly4R`, `quadField`), weighted step
polynomials `wPoly`, and proves bucketed vanishing identities (`bucketYT_vanish`, `bucketT_vanish`)
and weighted transition identities (`wSum_of_le2`, diagonal sum reduction) over `keys28ABC` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.FreqPart.Quad3`,
  `Papers.arxiv_2204_07676.FreqPart.evalQuad3`,
  `Papers.arxiv_2204_07676.FreqPart.evalPoly4R`,
  `Papers.arxiv_2204_07676.FreqPart.shiftPoly4R`,
  `Papers.arxiv_2204_07676.FreqPart.monPow`,
  `Papers.arxiv_2204_07676.FreqPart.quadField`,
  `Papers.arxiv_2204_07676.FreqPart.wPoly`.
* `Papers.arxiv_2204_07676.FreqPart.bucket_quadField_sum`,
  `Papers.arxiv_2204_07676.FreqPart.wSum_of_le2`,
  `Papers.arxiv_2204_07676.FreqPart.yt_bucket_zero`,
  `Papers.arxiv_2204_07676.FreqPart.t_bucket_zero`,
  `Papers.arxiv_2204_07676.FreqPart.wPoly_2_000`–`wPoly_1_200`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(weighted transition sums over Tables 7–9 used in the proof of Lemma 9,  and
).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

namespace FreqPart

open Finset
open scoped BigOperators

/-- Degree-`≤ 2` polynomial in three centered variables `(y, x, t)` over `ℝ`. -/
structure Quad3 where
  /-- Constant coefficient. -/ c : ℝ
  /-- Linear `y` coefficient. -/ y : ℝ
  /-- Linear `x` coefficient. -/ x : ℝ
  /-- Linear `t` coefficient. -/ t : ℝ
  /-- Quadratic `y^2` coefficient. -/ yy : ℝ
  /-- Quadratic `y * x` coefficient. -/ yx : ℝ
  /-- Quadratic `y * t` coefficient. -/ yt : ℝ
  /-- Quadratic `x^2` coefficient. -/ xx : ℝ
  /-- Quadratic `x * t` coefficient. -/ xt : ℝ
  /-- Quadratic `t^2` coefficient. -/ tt : ℝ

/-- Evaluate a three-variable quadratic `Quad3` at `(y, x, t) : ℝ³`. -/
def evalQuad3 (q : Quad3) (y x t : ℝ) : ℝ :=
  q.c + q.y * y + q.x * x + q.t * t + q.yy * y ^ 2 + q.yx * (y * x) +
    q.yt * (y * t) + q.xx * x ^ 2 + q.xt * (x * t) + q.tt * t ^ 2

/-- Evaluate a `Poly4` polynomial over `ℝ` at `(y, x, t, m) : ℝ⁴`. -/
def evalPoly4R (p : Poly4) (y x t m : ℝ) : ℝ :=
  (p.c : ℝ) + (p.x0 : ℝ) * y + (p.x1 : ℝ) * x + (p.x2 : ℝ) * t + (p.x3 : ℝ) * m +
    (p.x00 : ℝ) * y * y + (p.x01 : ℝ) * y * x + (p.x02 : ℝ) * y * t + (p.x03 : ℝ) * y * m +
    (p.x11 : ℝ) * x * x + (p.x12 : ℝ) * x * t + (p.x13 : ℝ) * x * m +
    (p.x22 : ℝ) * t * t + (p.x23 : ℝ) * t * m + (p.x33 : ℝ) * m * m

private lemma evalPoly4_spec (p : Poly4) (a b c d : ℤ) :
    evalPoly4 p a b c d = p.c + p.x0 * a + p.x1 * b + p.x2 * c + p.x3 * d +
      p.x00 * a * a + p.x01 * a * b + p.x02 * a * c + p.x03 * a * d +
      p.x11 * b * b + p.x12 * b * c + p.x13 * b * d +
      p.x22 * c * c + p.x23 * c * d + p.x33 * d * d := rfl

private lemma polyZero_spec :
    polyZero = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

private lemma polyAdd_spec (p q : Poly4) :
    polyAdd p q = ⟨p.c + q.c, p.x0 + q.x0, p.x1 + q.x1, p.x2 + q.x2, p.x3 + q.x3,
      p.x00 + q.x00, p.x01 + q.x01, p.x02 + q.x02, p.x03 + q.x03,
      p.x11 + q.x11, p.x12 + q.x12, p.x13 + q.x13,
      p.x22 + q.x22, p.x23 + q.x23, p.x33 + q.x33⟩ := rfl

private lemma polySMul_spec (k : ℤ) (p : Poly4) :
    polySMul k p = ⟨k * p.c, k * p.x0, k * p.x1, k * p.x2, k * p.x3,
      k * p.x00, k * p.x01, k * p.x02, k * p.x03,
      k * p.x11, k * p.x12, k * p.x13,
      k * p.x22, k * p.x23, k * p.x33⟩ := rfl

private lemma weightedStepYXT_spec (q : ℤ) (w : ℤ × ℤ × ℤ → ℤ) :
    weightedStepYXT q w = keys28ABC.foldl (fun acc k ↦
      polyAdd acc (polySMul (w (deltaYXT k)) (substYXT (stepPolySpec q k)))) polyZero := rfl

theorem cast_evalPoly4 (p : Poly4) (y x t m : ℤ) :
    (evalPoly4 p y x t m : ℝ) = evalPoly4R p y x t m := by
  rw [evalPoly4_spec]; dsimp only [evalPoly4R]; push_cast; ring

/-- Shift a `Poly4` around means `(y0, x0, t0)` at size `n0` to obtain a centered `Quad3`. -/
def shiftPoly4R (p : Poly4) (y0 x0 t0 n0 : ℝ) : Quad3 where
  c := evalPoly4R p y0 x0 t0 n0
  y := (p.x0 : ℝ) + 2 * (p.x00 : ℝ) * y0 + (p.x01 : ℝ) * x0 + (p.x02 : ℝ) * t0 + (p.x03 : ℝ) * n0
  x := (p.x1 : ℝ) + (p.x01 : ℝ) * y0 + 2 * (p.x11 : ℝ) * x0 + (p.x12 : ℝ) * t0 + (p.x13 : ℝ) * n0
  t := (p.x2 : ℝ) + (p.x02 : ℝ) * y0 + (p.x12 : ℝ) * x0 + 2 * (p.x22 : ℝ) * t0 + (p.x23 : ℝ) * n0
  yy := (p.x00 : ℝ)
  yx := (p.x01 : ℝ)
  yt := (p.x02 : ℝ)
  xx := (p.x11 : ℝ)
  xt := (p.x12 : ℝ)
  tt := (p.x22 : ℝ)

theorem evalQuad3_shiftPoly4R (p : Poly4) (y0 x0 t0 n0 y x t : ℝ) :
    evalQuad3 (shiftPoly4R p y0 x0 t0 n0) y x t = evalPoly4R p (y + y0) (x + x0) (t + t0) n0 := by
  dsimp only [evalQuad3, shiftPoly4R, evalPoly4R]; ring

/-- Exponent triple `(a, b, c)` corresponding to each of the `10` monomials of `Quad3`. -/
def monPow : Fin 10 → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0) | 3 => (0, 0, 1)
  | 4 => (2, 0, 0) | 5 => (1, 1, 0) | 6 => (1, 0, 1) | 7 => (0, 2, 0)
  | 8 => (0, 1, 1) | 9 => (0, 0, 2)

@[simp] theorem monPow_apply (m : Fin 10) :
    monPow m = match m with
      | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0) | 3 => (0, 0, 1)
      | 4 => (2, 0, 0) | 5 => (1, 1, 0) | 6 => (1, 0, 1) | 7 => (0, 2, 0)
      | 8 => (0, 1, 1) | 9 => (0, 0, 2) := by rfl

theorem monPow_le_two (m : Fin 10) :
    (monPow m).1 ≤ 2 ∧ (monPow m).2.1 ≤ 2 ∧ (monPow m).2.2 ≤ 2 := by
  fin_cases m <;> decide

/-- Coordinate accessor extracting the `m`-th monomial coefficient from a `Quad3`. -/
def quadField : Fin 10 → Quad3 → ℝ
  | 0 => Quad3.c | 1 => Quad3.y | 2 => Quad3.x | 3 => Quad3.t | 4 => Quad3.yy
  | 5 => Quad3.yx | 6 => Quad3.yt | 7 => Quad3.xx | 8 => Quad3.xt | 9 => Quad3.tt

theorem quadField_shiftPoly4R_0 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 0 (shiftPoly4R p y0 x0 t0 n0) = evalPoly4R p y0 x0 t0 n0 := by rfl

theorem quadField_shiftPoly4R_1 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 1 (shiftPoly4R p y0 x0 t0 n0) =
      (p.x0 : ℝ) + 2 * (p.x00 : ℝ) * y0 + (p.x01 : ℝ) * x0 + (p.x02 : ℝ) * t0 +
        (p.x03 : ℝ) * n0 := by rfl

theorem quadField_shiftPoly4R_2 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 2 (shiftPoly4R p y0 x0 t0 n0) =
      (p.x1 : ℝ) + (p.x01 : ℝ) * y0 + 2 * (p.x11 : ℝ) * x0 + (p.x12 : ℝ) * t0 +
        (p.x13 : ℝ) * n0 := by rfl

theorem quadField_shiftPoly4R_3 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 3 (shiftPoly4R p y0 x0 t0 n0) =
      (p.x2 : ℝ) + (p.x02 : ℝ) * y0 + (p.x12 : ℝ) * x0 + 2 * (p.x22 : ℝ) * t0 +
        (p.x23 : ℝ) * n0 := by rfl

theorem quadField_shiftPoly4R_4 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 4 (shiftPoly4R p y0 x0 t0 n0) = (p.x00 : ℝ) := by rfl

theorem quadField_shiftPoly4R_5 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 5 (shiftPoly4R p y0 x0 t0 n0) = (p.x01 : ℝ) := by rfl

theorem quadField_shiftPoly4R_6 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 6 (shiftPoly4R p y0 x0 t0 n0) = (p.x02 : ℝ) := by rfl

theorem quadField_shiftPoly4R_7 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 7 (shiftPoly4R p y0 x0 t0 n0) = (p.x11 : ℝ) := by rfl

theorem quadField_shiftPoly4R_8 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 8 (shiftPoly4R p y0 x0 t0 n0) = (p.x12 : ℝ) := by rfl

theorem quadField_shiftPoly4R_9 (p : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField 9 (shiftPoly4R p y0 x0 t0 n0) = (p.x22 : ℝ) := by rfl

theorem evalPoly4R_def (p : Poly4) (y x t m : ℝ) :
    evalPoly4R p y x t m =
      (p.c : ℝ) + (p.x0 : ℝ) * y + (p.x1 : ℝ) * x + (p.x2 : ℝ) * t + (p.x3 : ℝ) * m +
        (p.x00 : ℝ) * y * y + (p.x01 : ℝ) * y * x + (p.x02 : ℝ) * y * t + (p.x03 : ℝ) * y * m +
        (p.x11 : ℝ) * x * x + (p.x12 : ℝ) * x * t + (p.x13 : ℝ) * x * m +
        (p.x22 : ℝ) * t * t + (p.x23 : ℝ) * t * m + (p.x33 : ℝ) * m * m := by rfl

theorem evalQuad3_eq_sum (q : Quad3) (y x t : ℝ) :
    evalQuad3 q y x t = ∑ m : Fin 10, quadField m q * y ^ (monPow m).1 *
      x ^ (monPow m).2.1 * t ^ (monPow m).2.2 := by
  have h10 (f : Fin 10 → ℝ) : (∑ m : Fin 10, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl
  rw [h10]
  simp only [monPow, quadField, evalQuad3, pow_zero, pow_one, mul_one]
  ring

theorem quadField_shiftPoly4R_polyAdd (m : Fin 10) (p q : Poly4) (y0 x0 t0 n0 : ℝ) :
    quadField m (shiftPoly4R (polyAdd p q) y0 x0 t0 n0) =
      quadField m (shiftPoly4R p y0 x0 t0 n0) + quadField m (shiftPoly4R q y0 x0 t0 n0) := by
  have hpq : shiftPoly4R (polyAdd p q) y0 x0 t0 n0 =
      { c := (shiftPoly4R p y0 x0 t0 n0).c + (shiftPoly4R q y0 x0 t0 n0).c
        y := (shiftPoly4R p y0 x0 t0 n0).y + (shiftPoly4R q y0 x0 t0 n0).y
        x := (shiftPoly4R p y0 x0 t0 n0).x + (shiftPoly4R q y0 x0 t0 n0).x
        t := (shiftPoly4R p y0 x0 t0 n0).t + (shiftPoly4R q y0 x0 t0 n0).t
        yy := (shiftPoly4R p y0 x0 t0 n0).yy + (shiftPoly4R q y0 x0 t0 n0).yy
        yx := (shiftPoly4R p y0 x0 t0 n0).yx + (shiftPoly4R q y0 x0 t0 n0).yx
        yt := (shiftPoly4R p y0 x0 t0 n0).yt + (shiftPoly4R q y0 x0 t0 n0).yt
        xx := (shiftPoly4R p y0 x0 t0 n0).xx + (shiftPoly4R q y0 x0 t0 n0).xx
        xt := (shiftPoly4R p y0 x0 t0 n0).xt + (shiftPoly4R q y0 x0 t0 n0).xt
        tt := (shiftPoly4R p y0 x0 t0 n0).tt + (shiftPoly4R q y0 x0 t0 n0).tt } := by
    rw [polyAdd_spec]; dsimp only [shiftPoly4R, evalPoly4R]; congr 1 <;> push_cast <;> ring
  rw [hpq]; fin_cases m <;> rfl

theorem quadField_shiftPoly4R_polySMul (m : Fin 10) (c : ℤ) (p : Poly4)
    (y0 x0 t0 n0 : ℝ) :
    quadField m (shiftPoly4R (polySMul c p) y0 x0 t0 n0) =
      (c : ℝ) * quadField m (shiftPoly4R p y0 x0 t0 n0) := by
  have hcp : shiftPoly4R (polySMul c p) y0 x0 t0 n0 =
      { c := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).c
        y := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).y
        x := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).x
        t := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).t
        yy := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).yy
        yx := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).yx
        yt := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).yt
        xx := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).xx
        xt := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).xt
        tt := (c : ℝ) * (shiftPoly4R p y0 x0 t0 n0).tt } := by
    rw [polySMul_spec]; dsimp only [shiftPoly4R, evalPoly4R]; congr 1 <;> push_cast <;> ring
  rw [hcp]; fin_cases m <;> rfl

theorem quadField_shiftPoly4R_polyZero (m : Fin 10) (y0 x0 t0 n0 : ℝ) :
    quadField m (shiftPoly4R polyZero y0 x0 t0 n0) = 0 := by
  have hz : shiftPoly4R polyZero y0 x0 t0 n0 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [polyZero_spec]; dsimp only [shiftPoly4R, evalPoly4R]; congr 1 <;> push_cast <;> ring
  rw [hz]; fin_cases m <;> rfl

private lemma foldl_poly_quadField {α : Type*} (l : List α) (f : α → Poly4) (m : Fin 10)
    (y0 x0 t0 n0 : ℝ) (init : Poly4) :
    quadField m (shiftPoly4R (l.foldl (fun acc x ↦ polyAdd acc (f x)) init) y0 x0 t0 n0) =
      quadField m (shiftPoly4R init y0 x0 t0 n0) +
        (l.map fun x ↦ quadField m (shiftPoly4R (f x) y0 x0 t0 n0)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, quadField_shiftPoly4R_polyAdd, List.map_cons, List.sum_cons,
      add_assoc]

private lemma foldl_if_poly_quadField {α : Type*} (l : List α) (P : α → Bool) (f : α → Poly4)
    (m : Fin 10) (y0 x0 t0 n0 : ℝ) (init : Poly4) :
    quadField m (shiftPoly4R
      (l.foldl (fun acc x ↦ if P x then polyAdd acc (f x) else acc) init) y0 x0 t0 n0) =
      quadField m (shiftPoly4R init y0 x0 t0 n0) +
        (l.map fun x ↦ if P x then quadField m (shiftPoly4R (f x) y0 x0 t0 n0) else 0).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hP : P hd
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih init
    · simp only [↓reduceIte]; rw [ih, quadField_shiftPoly4R_polyAdd, add_assoc]

theorem sum_map_swap {α β : Type*} (l : List α) (b : List β) (F : α → β → ℝ) :
    (l.map fun x ↦ (b.map fun u ↦ F x u).sum).sum =
      (b.map fun u ↦ (l.map fun x ↦ F x u).sum).sum := by
  induction b with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    clear ih; induction l with
    | nil => simp
    | cons x xs ihl => simp only [List.map_cons, List.sum_cons]; linarith

theorem bucket_quadField_sum {α β : Type*} [DecidableEq β] (l : List α) (b : List β)
    (key : α → β) (hnd : b.Nodup) (hmem : ∀ x ∈ l, key x ∈ b) (f : α → Poly4) (g : β → ℝ)
    (m : Fin 10) (y0 x0 t0 n0 : ℝ) :
    (l.map fun x ↦ quadField m (shiftPoly4R (f x) y0 x0 t0 n0) * g (key x)).sum =
      (b.map fun u ↦ quadField m (shiftPoly4R
        (l.foldl (fun acc x ↦ if key x = u then polyAdd acc (f x) else acc) polyZero)
        y0 x0 t0 n0) * g u).sum := by
  have hitem (x : α) (hx : x ∈ l) (A : ℝ) :
      (b.map fun u ↦ (if decide (key x = u) then A else 0) * g u).sum = A * g (key x) := by
    have hmemx := hmem x hx
    clear hmem hx; induction b with
    | nil => cases hmemx
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      rcases eq_or_ne (key x) hd with heq | hne
      · have htl0 : (tl.map fun u ↦ (if decide (key x = u) then A else 0) * g u).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
            have : key x ≠ u := fun h ↦ hnd.1 (heq ▸ h ▸ hu)
            simp [this]
        rw [heq] at htl0 ⊢
        rw [htl0, add_zero]; simp
      · have hmemtl : key x ∈ tl := by
          rcases List.mem_cons.mp hmemx with h | h
          · exact absurd h hne
          · exact h
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        exact ih hnd.2 hmemtl
  have h1 : (l.map fun x ↦ quadField m (shiftPoly4R (f x) y0 x0 t0 n0) * g (key x)).sum =
      (l.map fun x ↦ (b.map fun u ↦ (if decide (key x = u) then
        quadField m (shiftPoly4R (f x) y0 x0 t0 n0) else 0) * g u).sum).sum := by
    congr 1; apply List.map_congr_left; intro x hx; exact (hitem x hx _).symm
  rw [h1, sum_map_swap]; congr 1; apply List.map_congr_left; intro u _
  have hfold_eq : l.foldl (fun acc x ↦ if key x = u then polyAdd acc (f x) else acc) polyZero =
      l.foldl (fun acc x ↦ if decide (key x = u) then polyAdd acc (f x) else acc) polyZero := by
    congr 1; funext acc x; simp only [decide_eq_true_eq]
  rw [hfold_eq, foldl_if_poly_quadField, quadField_shiftPoly4R_polyZero, zero_add]
  clear h1 hitem hfold_eq hmem; induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, decide_eq_true_eq] at ih ⊢
    rw [add_mul, ih, ite_mul, zero_mul]

theorem quadField_weightedStep (q : ℤ) (w : ℤ × ℤ × ℤ → ℤ) (m : Fin 10)
    (y0 x0 t0 n0 : ℝ) :
    (keys28ABC.map fun k ↦ quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
        (w (deltaYXT k) : ℝ)).sum =
      quadField m (shiftPoly4R (weightedStepYXT q w) y0 x0 t0 n0) := by
  rw [weightedStepYXT_spec, foldl_poly_quadField, quadField_shiftPoly4R_polyZero, zero_add]
  congr 1; apply List.map_congr_left; intro k _
  rw [quadField_shiftPoly4R_polySMul, mul_comm]

/-- List of reachable `(ΔY, ΔT)` pairs appearing in `keys28ABC`. -/
def ytPairs : List (ℤ × ℤ) :=
  [(-2, -1), (-2, 0), (-2, 1), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1)]

/-- List of reachable `ΔT` values appearing in `keys28ABC`. -/
def tVals : List ℤ := [-1, 0, 1]

theorem ytPairs_nodup : ytPairs.Nodup := by decide
theorem tVals_nodup : tVals.Nodup := by decide
theorem keys28ABC_yt_mem : ∀ k ∈ keys28ABC, ((deltaYXT k).1, (deltaYXT k).2.2) ∈ ytPairs := by
  decide
theorem keys28ABC_t_mem : ∀ k ∈ keys28ABC, (deltaYXT k).2.2 ∈ tVals := by decide

private def bucketYT (q : ℤ) (yt : ℤ × ℤ) : Poly4 :=
  keys28ABC.foldl (fun acc k ↦
    if ((deltaYXT k).1, (deltaYXT k).2.2) = yt then polyAdd acc (substYXT (stepPolySpec q k))
    else acc) polyZero

private def bucketYT_dX (q : ℤ) (yt : ℤ × ℤ) : Poly4 :=
  keys28ABC.foldl (fun acc k ↦
    if ((deltaYXT k).1, (deltaYXT k).2.2) = yt then
      polyAdd acc (polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec q k)))
    else acc) polyZero

private def bucketT (q : ℤ) (t : ℤ) : Poly4 :=
  keys28ABC.foldl (fun acc k ↦
    if (deltaYXT k).2.2 = t then polyAdd acc (substYXT (stepPolySpec q k)) else acc) polyZero

private def bucketT_dY (q : ℤ) (t : ℤ) : Poly4 :=
  keys28ABC.foldl (fun acc k ↦
    if (deltaYXT k).2.2 = t then
      polyAdd acc (polySMul (deltaYXT k).1 (substYXT (stepPolySpec q k)))
    else acc) polyZero

private def bucketT_dX (q : ℤ) (t : ℤ) : Poly4 :=
  keys28ABC.foldl (fun acc k ↦
    if (deltaYXT k).2.2 = t then
      polyAdd acc (polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec q k)))
    else acc) polyZero

private lemma bucketYT_vanish :
    ∀ q ∈ ([2, 1] : List ℤ), ∀ p ∈ ytPairs,
      (bucketYT q p).x1 = 0 ∧ (bucketYT q p).x01 = 0 ∧ (bucketYT q p).x11 = 0 ∧
        (bucketYT q p).x12 = 0 ∧ (bucketYT q p).x13 = 0 ∧ (bucketYT_dX q p).x11 = 0 := by
  decide

private lemma bucketT_vanish :
    ∀ q ∈ ([2, 1] : List ℤ), ∀ t ∈ tVals,
      (bucketT q t).x0 = 0 ∧ (bucketT q t).x00 = 0 ∧ (bucketT q t).x01 = 0 ∧
        (bucketT q t).x02 = 0 ∧ (bucketT q t).x03 = 0 ∧
        (bucketT_dY q t).x00 = 0 ∧ (bucketT_dX q t).x01 = 0 := by
  decide

theorem yt_bucket_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) {p : ℤ × ℤ} (hp : p ∈ ytPairs)
    {m : Fin 10} (hm : m = 2 ∨ m = 5 ∨ m = 7 ∨ m = 8) (y0 x0 t0 n0 : ℝ) :
    quadField m (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
      if ((deltaYXT k).1, (deltaYXT k).2.2) = p then polyAdd acc (substYXT (stepPolySpec q k))
      else acc) polyZero) y0 x0 t0 n0) = 0 := by
  obtain ⟨h1, h01, h11, h12, h13, _⟩ := bucketYT_vanish q hq p hp
  change quadField m (shiftPoly4R (bucketYT q p) y0 x0 t0 n0) = 0
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp [quadField, shiftPoly4R, h1, h01, h11, h12, h13]

theorem yt_dX_bucket_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) {p : ℤ × ℤ} (hp : p ∈ ytPairs)
    (y0 x0 t0 n0 : ℝ) :
    quadField 7 (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
      if ((deltaYXT k).1, (deltaYXT k).2.2) = p then
        polyAdd acc (polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec q k)))
      else acc) polyZero) y0 x0 t0 n0) = 0 := by
  have h11 := (bucketYT_vanish q hq p hp).2.2.2.2.2
  change quadField 7 (shiftPoly4R (bucketYT_dX q p) y0 x0 t0 n0) = 0
  simp [quadField, shiftPoly4R, h11]

theorem t_bucket_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) {v : ℤ} (hv : v ∈ tVals)
    {m : Fin 10} (hm : m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 6) (y0 x0 t0 n0 : ℝ) :
    quadField m (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
      if (deltaYXT k).2.2 = v then polyAdd acc (substYXT (stepPolySpec q k)) else acc) polyZero)
      y0 x0 t0 n0) = 0 := by
  obtain ⟨h0, h00, h01, h02, h03, _, _⟩ := bucketT_vanish q hq v hv
  change quadField m (shiftPoly4R (bucketT q v) y0 x0 t0 n0) = 0
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp [quadField, shiftPoly4R, h0, h00, h01, h02, h03]

theorem t_dY_bucket_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) {v : ℤ} (hv : v ∈ tVals)
    (y0 x0 t0 n0 : ℝ) :
    quadField 4 (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
      if (deltaYXT k).2.2 = v then
        polyAdd acc (polySMul (deltaYXT k).1 (substYXT (stepPolySpec q k)))
      else acc) polyZero) y0 x0 t0 n0) = 0 := by
  have h00 := (bucketT_vanish q hq v hv).2.2.2.2.2.1
  change quadField 4 (shiftPoly4R (bucketT_dY q v) y0 x0 t0 n0) = 0
  simp [quadField, shiftPoly4R, h00]

theorem t_dX_bucket_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) {v : ℤ} (hv : v ∈ tVals)
    (y0 x0 t0 n0 : ℝ) :
    quadField 5 (shiftPoly4R (keys28ABC.foldl (fun acc k ↦
      if (deltaYXT k).2.2 = v then
        polyAdd acc (polySMul (deltaYXT k).2.1 (substYXT (stepPolySpec q k)))
      else acc) polyZero) y0 x0 t0 n0) = 0 := by
  have h01 := (bucketT_vanish q hq v hv).2.2.2.2.2.2
  change quadField 5 (shiftPoly4R (bucketT_dX q v) y0 x0 t0 n0) = 0
  simp [quadField, shiftPoly4R, h01]

/-- Weighted one-step polynomial in `(Y, X, T, n)` with weights `ΔY^e1 * ΔX^e2 * ΔT^e3`. -/
def wPoly (q : ℤ) (e1 e2 e3 : ℕ) : Poly4 :=
  weightedStepYXT q (fun d ↦ d.1 ^ e1 * d.2.1 ^ e2 * d.2.2 ^ e3)

private def polyEqB (p q : Poly4) : Bool :=
  p.c == q.c && p.x0 == q.x0 && p.x1 == q.x1 && p.x2 == q.x2 && p.x3 == q.x3 &&
  p.x00 == q.x00 && p.x01 == q.x01 && p.x02 == q.x02 && p.x03 == q.x03 &&
  p.x11 == q.x11 && p.x12 == q.x12 && p.x13 == q.x13 &&
  p.x22 == q.x22 && p.x23 == q.x23 && p.x33 == q.x33

private lemma polyEqB_true {p q : Poly4} (h : polyEqB p q = true) : p = q := by
  cases p; cases q
  simp only [polyEqB, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

theorem wPoly_2_000 : wPoly 2 0 0 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_001 : wPoly 2 0 0 1 = ⟨0, 0, 0, 9, -1, 0, 0, 0, 0, 0, 0, 0, 0, -6, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_002 : wPoly 2 0 0 2 = ⟨0, 0, 0, -3, -1, 0, 0, 0, 0, 0, 0, 0, 18, -6, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_010 : wPoly 2 0 1 0 = ⟨0, 0, 25, -12, 0, 0, 0, 0, 0, 0, 0, -10, 0, 4, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_011 : wPoly 2 0 1 1 = ⟨0, 0, -9, 12, 0, 0, 0, 0, 0, 0, 30, -4, -12, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_020 :
    wPoly 2 0 2 0 = ⟨0, -102, -11, -20, 0, 0, 0, 0, 12, 50, -40, 2, 8, 4, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_100 : wPoly 2 1 0 0 = ⟨0, 49, 0, -4, 0, 0, 0, 0, -14, 0, 0, 0, 4, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_101 : wPoly 2 1 0 1 = ⟨0, 5, 0, 4, 0, 0, 0, 42, -8, 0, 0, 0, -4, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_110 :
    wPoly 2 1 1 0 = ⟨0, -150, 8, -8, 0, 0, 70, -28, 16, 0, -8, 0, 8, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_2_200 :
    wPoly 2 2 0 0 = ⟨0, -131, 0, -4, 0, 98, 0, -16, 14, 0, 0, 0, 4, 0, 0⟩ :=
  polyEqB_true (by decide)

theorem wPoly_1_000 : wPoly 1 0 0 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_001 : wPoly 1 0 0 1 = ⟨0, 0, 0, 9, -1, 0, 0, 0, 0, 0, 0, 0, 0, -6, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_002 : wPoly 1 0 0 2 = ⟨0, 0, 0, -3, -1, 0, 0, 0, 0, 0, 0, 0, 18, -6, 1⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_010 : wPoly 1 0 1 0 = ⟨0, 0, 25, -6, 0, 0, 0, 0, 0, 0, 0, -10, 0, 2, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_011 : wPoly 1 0 1 1 = ⟨0, 0, -9, 6, 0, 0, 0, 0, 0, 0, 30, -4, -6, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_020 :
    wPoly 1 0 2 0 = ⟨0, -102, -43, -8, 0, 0, 0, 0, 12, 50, -20, 6, 2, 2, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_100 : wPoly 1 1 0 0 = ⟨0, 49, 0, -1, 0, 0, 0, 0, -14, 0, 0, 0, 1, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_101 : wPoly 1 1 0 1 = ⟨0, 5, 0, 1, 0, 0, 0, 42, -8, 0, 0, 0, -1, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_110 :
    wPoly 1 1 1 0 = ⟨0, -170, 2, -2, 0, 0, 70, -14, 18, 0, -2, 0, 2, 0, 0⟩ :=
  polyEqB_true (by decide)
theorem wPoly_1_200 :
    wPoly 1 2 0 0 = ⟨0, -143, 0, -1, 0, 98, 0, -4, 14, 0, 0, 0, 1, 0, 0⟩ :=
  polyEqB_true (by decide)

theorem wSum_of_le2 (q : ℤ) (y0 x0 t0 dy dx dt n0 : ℝ) (m : Fin 10) (e1 e2 e3 : ℕ) :
    let W (a b c : ℕ) := quadField m (shiftPoly4R (wPoly q a b c) y0 x0 t0 n0)
    (keys28ABC.map fun k ↦
      quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
        (dy + ((deltaYXT k).1 : ℝ)) ^ e1 *
        (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
        (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3).sum =
      ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1), ∑ i3 ∈ Finset.range (e3 + 1),
        (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
          dy ^ (e1 - i1) * dx ^ (e2 - i2) * dt ^ (e3 - i3) * W i1 i2 i3 := by
  intro W
  have hpow (k : ℤ × ℤ × ℤ) :
      (dy + ((deltaYXT k).1 : ℝ)) ^ e1 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
          (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3 =
        ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1), ∑ i3 ∈ Finset.range (e3 + 1),
          (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
            dy ^ (e1 - i1) * dx ^ (e2 - i2) * dt ^ (e3 - i3) *
            ((((deltaYXT k).1 ^ i1 * (deltaYXT k).2.1 ^ i2 * (deltaYXT k).2.2 ^ i3 : ℤ)) : ℝ) := by
    rw [add_comm dy, add_pow, add_comm dx, add_pow, add_comm dt, add_pow]
    have h12 : (∑ m ∈ Finset.range (e1 + 1), ((deltaYXT k).1 : ℝ) ^ m * dy ^ (e1 - m) *
          (e1.choose m : ℝ)) *
        (∑ m ∈ Finset.range (e2 + 1), ((deltaYXT k).2.1 : ℝ) ^ m * dx ^ (e2 - m) *
          (e2.choose m : ℝ)) =
        ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1),
          (((deltaYXT k).1 : ℝ) ^ i1 * dy ^ (e1 - i1) * (e1.choose i1 : ℝ)) *
          (((deltaYXT k).2.1 : ℝ) ^ i2 * dx ^ (e2 - i2) * (e2.choose i2 : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ ↦ Finset.mul_sum _ _ _
    rw [h12, Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i2 _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i3 _ ↦ ?_
    push_cast; ring
  have h1 : (keys28ABC.map fun k ↦
        quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
          (dy + ((deltaYXT k).1 : ℝ)) ^ e1 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
          (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3).sum =
      (keys28ABC.map fun k ↦ ∑ i1 ∈ Finset.range (e1 + 1), ∑ i2 ∈ Finset.range (e2 + 1),
        ∑ i3 ∈ Finset.range (e3 + 1),
          (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
            dy ^ (e1 - i1) * dx ^ (e2 - i2) * dt ^ (e3 - i3) *
            (quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
              ((((deltaYXT k).1 ^ i1 * (deltaYXT k).2.1 ^ i2 *
                (deltaYXT k).2.2 ^ i3 : ℤ)) : ℝ))).sum := by
    congr 1; apply List.map_congr_left; intro k _
    have hassoc : quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
        (dy + ((deltaYXT k).1 : ℝ)) ^ e1 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
        (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3 =
      quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
        ((dy + ((deltaYXT k).1 : ℝ)) ^ e1 * (dx + ((deltaYXT k).2.1 : ℝ)) ^ e2 *
          (dt + ((deltaYXT k).2.2 : ℝ)) ^ e3) := by ring
    rw [hassoc, hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i1 _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i3 _ ↦ by ring
  rw [h1]
  have hswap1 (S : Finset ℕ) (F : ℤ × ℤ × ℤ → ℕ → ℝ) :
      (keys28ABC.map fun k ↦ ∑ u ∈ S, F k u).sum = ∑ u ∈ S, (keys28ABC.map fun k ↦ F k u).sum := by
    induction keys28ABC with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  rw [hswap1]; refine Finset.sum_congr rfl fun i1 _ ↦ ?_
  rw [hswap1]; refine Finset.sum_congr rfl fun i2 _ ↦ ?_
  rw [hswap1]; refine Finset.sum_congr rfl fun i3 _ ↦ ?_
  have hw := quadField_weightedStep q (fun d ↦ d.1 ^ i1 * d.2.1 ^ i2 * d.2.2 ^ i3) m y0 x0 t0 n0
  have hc : (keys28ABC.map fun k ↦
      (e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
        dy ^ (e1 - i1) * dx ^ (e2 - i2) * dt ^ (e3 - i3) *
        (quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
          ((((deltaYXT k).1 ^ i1 * (deltaYXT k).2.1 ^ i2 * (deltaYXT k).2.2 ^ i3 : ℤ)) : ℝ))).sum =
      ((e1.choose i1 : ℝ) * (e2.choose i2 : ℝ) * (e3.choose i3 : ℝ) *
        dy ^ (e1 - i1) * dx ^ (e2 - i2) * dt ^ (e3 - i3)) *
      (keys28ABC.map fun k ↦
        quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
          ((((deltaYXT k).1 ^ i1 * (deltaYXT k).2.1 ^ i2 *
            (deltaYXT k).2.2 ^ i3 : ℤ)) : ℝ)).sum := by
    clear h1 hswap1 hw; induction keys28ABC with
    | nil => simp
    | cons k ks ihk => simp only [List.map_cons, List.sum_cons, ihk]; ring
  rw [hc, hw]; rfl

theorem quadField_shiftPoly4R_wPoly_m3689_zero {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ))
    {m : Fin 10} (hm : m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 9) (y0 x0 t0 n0 : ℝ) {i1 i2 i3 : ℕ}
    (hi1 : i1 ≤ (monPow m).1) (hi2 : i2 ≤ (monPow m).2.1)
    (hi3 : if m = 9 then i3 ≤ 1 else i3 = 0) :
    quadField m (shiftPoly4R (wPoly q i1 i2 i3) y0 x0 t0 n0) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    obtain rfl : i2 = 0 := by omega
    subst hi3; simp [quadField, shiftPoly4R, wPoly_2_000]
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i2 = 0 := by omega
    subst hi3
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_2_000, wPoly_2_100]
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    subst hi3
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi2 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_2_000, wPoly_2_010]
  · simp only [↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    obtain rfl : i2 = 0 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi3 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_2_000, wPoly_2_001]
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    obtain rfl : i2 = 0 := by omega
    subst hi3; simp [quadField, shiftPoly4R, wPoly_1_000]
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i2 = 0 := by omega
    subst hi3
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_1_000, wPoly_1_100]
  · simp only [Fin.reduceEq, ↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    subst hi3
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi2 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_1_000, wPoly_1_010]
  · simp only [↓reduceIte, monPow] at hi1 hi2 hi3
    obtain rfl : i1 = 0 := by omega
    obtain rfl : i2 = 0 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi3 with rfl | rfl <;>
      simp [quadField, shiftPoly4R, wPoly_1_000, wPoly_1_001]

private lemma ite_choose_one (r : ℕ) :
    (if 1 ≤ r then (r.choose (r - 1) : ℝ) else 0) = (r : ℝ) := by
  rcases r with _ | r
  · simp
  · simp [Nat.choose_succ_self_right]

private lemma ite_choose_two (r : ℕ) :
    (if 2 ≤ r then (r.choose (r - 2) : ℝ) else 0) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  rcases r with _ | _ | r
  · simp
  · simp
  · simp only [show 2 ≤ r + 1 + 1 by omega, ↓reduceIte]
    rw [Nat.choose_symm (by omega), Nat.cast_choose_two]

private lemma ite_div_const {P : Prop} {dP : Decidable P} (a b : ℝ) :
    (@ite ℝ P dP (a / b) 0) = (@ite ℝ P dP a 0) / b := by
  by_cases hP : P <;> simp [hP]

private lemma ite_mul_const {P : Prop} {dP : Decidable P} (a c : ℝ) :
    (@ite ℝ P dP (a * c) 0) = (@ite ℝ P dP a 0) * c := by
  by_cases hP : P <;> simp [hP]

private lemma ite_and_choose_one (r s : ℕ) {d : Decidable (1 ≤ r ∧ 1 ≤ s)} :
    (@ite ℝ (1 ≤ r ∧ 1 ≤ s) d (r.choose (r - 1) : ℝ) 0) * (s.choose (s - 1) : ℝ) =
      (r : ℝ) * (s : ℝ) := by
  by_cases hr : 1 ≤ r <;> by_cases hs : 1 ≤ s
  · simp only [hr, hs, and_self, ↓reduceIte, Nat.choose_symm hr, Nat.choose_symm hs,
      Nat.choose_one_right]
  · obtain rfl : s = 0 := by omega
    simp [hr]
  · obtain rfl : r = 0 := by omega
    simp [hs]
  · obtain rfl : r = 0 := by omega
    simp

theorem sum_m_wSum_diag {q : ℤ} (hq : q ∈ ([2, 1] : List ℤ)) (y0 x0 t0 dy dx dt : ℝ)
    {n0 : ℝ} (hn0 : n0 ≠ 0) (r s t : ℕ) :
    (∑ m : Fin 10,
      if (monPow m).1 ≤ r ∧ (monPow m).2.1 ≤ s ∧ (monPow m).2.2 ≤ t then
        (r.choose (r - (monPow m).1) : ℝ) * (s.choose (s - (monPow m).2.1) : ℝ) *
          (t.choose (t - (monPow m).2.2) : ℝ) *
          (keys28ABC.map fun k ↦
            quadField m (shiftPoly4R (substYXT (stepPolySpec q k)) y0 x0 t0 n0) *
              (dy + ((deltaYXT k).1 : ℝ)) ^ (monPow m).1 *
              (dx + ((deltaYXT k).2.1 : ℝ)) ^ (monPow m).2.1 *
              (dt + ((deltaYXT k).2.2 : ℝ)) ^ (monPow m).2.2).sum / n0 ^ 2
      else 0) =
      (1 - (7 * (r : ℝ) + 5 * (s : ℝ) + 3 * (t : ℝ)) / n0) ^ 2 := by
  have h10 (f : Fin 10 → ℝ) : (∑ m : Fin 10, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl
  rw [h10]
  simp only [monPow, Nat.zero_le, Nat.sub_zero, Nat.choose_self, Nat.cast_one, true_and,
    and_true, mul_one, one_mul, ↓reduceIte]
  simp_rw [wSum_of_le2]
  simp only [ite_div_const, ite_mul_const, ite_and_choose_one, ite_choose_one, ite_choose_two]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp [Finset.sum_range_succ, Nat.choose_self, quadField, shiftPoly4R, evalPoly4R,
      wPoly_2_000, wPoly_2_100, wPoly_2_010, wPoly_2_001, wPoly_2_200, wPoly_2_110, wPoly_2_101,
      wPoly_2_020, wPoly_2_011, wPoly_2_002]
    field_simp [hn0]; ring
  · simp [Finset.sum_range_succ, Nat.choose_self, quadField, shiftPoly4R, evalPoly4R,
      wPoly_1_000, wPoly_1_100, wPoly_1_010, wPoly_1_001, wPoly_1_200, wPoly_1_110, wPoly_1_101,
      wPoly_1_020, wPoly_1_011, wPoly_1_002]
    field_simp [hn0]; ring

end FreqPart

end Papers.arxiv_2204_07676
