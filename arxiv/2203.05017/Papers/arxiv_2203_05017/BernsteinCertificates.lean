module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Bernstein Positivity and Root-Counting Certificates

This module provides reusable 1D and 2D homogeneous Bernstein positivity certificates
(`lHomShiftFast`, `lHomShift2DFast`, `lEval_pos_Icc`, `lEval2D_pos_Icc`), formal polynomial list
differentiation (`lDeriv1`, `lEval_hasDerivAt_lDeriv1`, `lEval2D_hasDerivAt_lDeriv1`), and
calculus-based root-counting bounds (`at_most_one_root_of_deriv_pos`,
`at_most_one_root_of_deriv_pos_at_roots`, `at_most_two_roots_of_deriv_strictMono`,
`at_most_two_roots_of_deriv_strictAnti`, `at_most_two_roots_of_convex_dip`,
`at_most_two_roots_of_concave_cap`) shared across the regime and solution-multiplicity
certificates of `Papers.arxiv_2203_05017`.

## Main declarations

* `Papers.arxiv_2203_05017.lEval`, `Papers.arxiv_2203_05017.lEval2D`:
  Horner evaluators for integer-coefficient 1D and 2D polynomials over `ℝ`.
* `Papers.arxiv_2203_05017.lHomShiftFast`, `Papers.arxiv_2203_05017.lHomShift2DFast`:
  `O(n)` homogeneous Bernstein coefficient transforms on `[p/q, r/q]` and
  `[px/qx, rx/qx] × [py/qy, ry/qy]`.
* `Papers.arxiv_2203_05017.lEval_pos_Icc`, `Papers.arxiv_2203_05017.lEval2D_pos_Icc`:
  strict positivity certificates from positive Bernstein transforms verified by `decide`.
* `Papers.arxiv_2203_05017.lDeriv1`, `Papers.arxiv_2203_05017.lEval2D_hasDerivAt_lDeriv1`:
  symbolic differentiation of coefficient lists and `HasDerivAt` soundness.
* `Papers.arxiv_2203_05017.at_most_one_root_of_deriv_pos_at_roots`,
  `Papers.arxiv_2203_05017.at_most_two_roots_of_convex_dip`:
  Rolle/convexity root-count upper bounds.

## Source correspondence

* Shared algebraic and analytic certification infrastructure supporting Subsections 4.1.1 and 4.3
  of `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_05017

/-! ### 1. Computational Bernstein Transform and Derivative Primitives -/

/-- Entrywise sum of two integer coefficient lists (zero-padded). -/
@[expose] def lAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: lAdd xs ys

/-- Integer scalar multiplication of a coefficient list. -/
@[expose] def lScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: lScale c xs

/-- Convolution product of two integer coefficient lists. -/
@[expose] def lMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => lAdd (lScale x ys) (0 :: lMul xs ys)

/-- Power of an integer coefficient list. -/
@[expose] def lPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => lMul xs (lPow xs n)

/-- Linear-time `O(n)` homogeneous Bernstein transform returning `(shifted, [q, q]^n)`. -/
@[expose] def lHomShiftAux (q p r : ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | [c] => ([c], [q, q])
  | c :: cs =>
    let res := lHomShiftAux q p r cs
    (lAdd (lScale c res.2) (lMul [p, r] res.1), lMul [q, q] res.2)

/-- `O(n)` 1D homogeneous Bernstein coefficient transform on `[p/q, r/q]`. -/
@[expose] def lHomShiftFast (q p r : ℤ) (xs : List ℤ) : List ℤ :=
  (lHomShiftAux q p r xs).1

/-- Row-wise sum of two 2D coefficient matrices. -/
@[expose] def lAdd2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], yss => yss
  | xss, [] => xss
  | xs :: xss, ys :: yss => lAdd xs ys :: lAdd2 xss yss

/-- Integer scalar multiplication of a 2D coefficient matrix. -/
@[expose] def lScale2 (c : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | xs :: xss => lScale c xs :: lScale2 c xss

/-- Outer product matrix `[b * xs | b ∈ ys]`. -/
@[expose] def outerProd (xs : List ℤ) : List ℤ → List (List ℤ)
  | [] => []
  | b :: bs => lScale b xs :: outerProd xs bs

/-- Polynomial multiplication along the outer (`y`) axis of a 2D coefficient matrix. -/
@[expose] def lMul2 : List ℤ → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: as, yss => lAdd2 (lScale2 a yss) ([] :: lMul2 as yss)

/-- Homogeneous Bernstein transform along the outer (`y`) axis of a 2D coefficient matrix. -/
@[expose] def lHomShiftY (q p r : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | [xs] => [xs]
  | xs :: xss =>
    lAdd2 (outerProd xs (lPow [q, q] xss.length)) (lMul2 [p, r] (lHomShiftY q p r xss))

/-- Fast 2D homogeneous Bernstein transform on `[px/qx, rx/qx] × [py/qy, ry/qy]`. -/
@[expose] def lHomShift2DFast (qx px rx qy py ry : ℤ) (xss : List (List ℤ)) : List (List ℤ) :=
  lHomShiftY qy py ry (xss.map (lHomShiftFast qx px rx))

/-- Recursive step helper for symbolic list differentiation. -/
@[expose] def lDerivStep (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => ((n : ℤ) * c) :: lDerivStep (n + 1) cs

/-- Formal derivative of a coefficient list. -/
@[expose] def lDeriv1 : List ℤ → List ℤ
  | [] => []
  | _ :: cs => lDerivStep 1 cs

@[simp] lemma lDerivStep_nil (n : ℕ) : lDerivStep n [] = [] := by rfl

@[simp] lemma lDerivStep_cons (n : ℕ) (c : ℤ) (cs : List ℤ) :
    lDerivStep n (c :: cs) = ((n : ℤ) * c) :: lDerivStep (n + 1) cs := by rfl

@[simp] lemma lDeriv1_nil : lDeriv1 [] = [] := by rfl

@[simp] lemma lDeriv1_cons (c : ℤ) (cs : List ℤ) :
    lDeriv1 (c :: cs) = lDerivStep 1 cs := by rfl

/-! ### 2. Evaluators and Derivative Identities -/

/-- Horner evaluation of a 1D integer coefficient list over `ℝ`. -/
def lEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * lEval cs x

@[simp] lemma lEval_nil (x : ℝ) : lEval [] x = 0 := by rfl

@[simp] lemma lEval_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    lEval (c :: cs) x = (c : ℝ) + x * lEval cs x := by rfl

/-- Horner evaluation of a 2D integer coefficient matrix over `ℝ`. -/
def lEval2D : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | xs :: xss, x, y => lEval xs x + y * lEval2D xss x y

@[simp] lemma lEval2D_nil (x y : ℝ) : lEval2D [] x y = 0 := by rfl

@[simp] lemma lEval2D_cons (xs : List ℤ) (xss : List (List ℤ)) (x y : ℝ) :
    lEval2D (xs :: xss) x y = lEval xs x + y * lEval2D xss x y := by rfl

lemma lEval_lScale (c : ℤ) (xs : List ℤ) (x : ℝ) :
    lEval (lScale c xs) x = (c : ℝ) * lEval xs x := by
  induction xs with
  | nil => simp [lScale]
  | cons a as ih => simp [lScale, ih]; ring

lemma lEval_cons_zero (xs : List ℤ) (x : ℝ) : lEval (0 :: xs) x = x * lEval xs x := by
  simp

lemma lEval2D_map_lScale (c : ℤ) (xss : List (List ℤ)) (x y : ℝ) :
    lEval2D (xss.map (lScale c)) x y = (c : ℝ) * lEval2D xss x y := by
  induction xss with
  | nil => simp
  | cons xs xss ih => simp [lEval_lScale, ih]; ring

lemma lEval2D_map_cons_zero (xss : List (List ℤ)) (x y : ℝ) :
    lEval2D (xss.map (0 :: ·)) x y = x * lEval2D xss x y := by
  induction xss with
  | nil => simp
  | cons xs xss ih => simp [ih]; ring

lemma continuous_lEval (xs : List ℤ) : Continuous fun x : ℝ ↦ lEval xs x := by
  induction xs with
  | nil => simp only [lEval_nil]; exact continuous_const
  | cons c cs ih => simp only [lEval_cons]; exact continuous_const.add (continuous_id.mul ih)

lemma continuous_lEval2D_fst (xss : List (List ℤ)) (y : ℝ) :
    Continuous fun x : ℝ ↦ lEval2D xss x y := by
  induction xss with
  | nil => simp only [lEval2D_nil]; exact continuous_const
  | cons xs xss ih =>
    simp only [lEval2D_cons]; exact (continuous_lEval xs).add (continuous_const.mul ih)

/-! ### 3. Soundness of 1D and 2D Homogeneous Bernstein Positivity Certificates -/

private def lHomShift (q p r : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: cs => lAdd (lScale c (lPow [q, q] cs.length)) (lMul [p, r] (lHomShift q p r cs))

private def lHomShift2D (qx px rx qy py ry : ℤ) (xss : List (List ℤ)) : List (List ℤ) :=
  lHomShiftY qy py ry (xss.map (lHomShift qx px rx))

private def lEvalHom : ℕ → List ℤ → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, c :: cs, u, v => (c : ℝ) * v ^ n + u * lEvalHom (n - 1) cs u v

private def lEvalHomX (nx : ℕ) : List (List ℤ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | xs :: xss, ux, vx, y => lEvalHom nx xs ux vx + y * lEvalHomX nx xss ux vx y

private def lEvalHom2D (nx ny : ℕ) : List (List ℤ) → ℝ → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _, _ => 0
  | xs :: xss, ux, vx, uy, vy =>
    lEvalHom nx xs ux vx * vy ^ ny + uy * lEvalHom2D nx (ny - 1) xss ux vx uy vy

private lemma lAdd_length (xs ys : List ℤ) : (lAdd xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd]
    | cons y ys => have := ih ys; simp only [lAdd, List.length_cons]; omega

private lemma lScale_length (c : ℤ) (xs : List ℤ) : (lScale c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lScale, ih]

private lemma lMul_pair_nonempty_length (a b : ℤ) {ys : List ℤ} (hy : ys ≠ []) :
    lMul [a, b] ys ≠ [] ∧ (lMul [a, b] ys).length ≤ ys.length + 1 := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons y ys' =>
    have h1 : lMul [a, b] (y :: ys') =
        lAdd (lScale a (y :: ys')) (0 :: lAdd (lScale b (y :: ys')) [0]) := by simp [lMul]
    have h2 : (lAdd (lScale b (y :: ys')) [0]).length ≤ ys'.length + 1 :=
      (lAdd_length _ _).trans (by rw [lScale_length]; simp)
    have h3 : (lMul [a, b] (y :: ys')).length ≤ ys'.length + 2 := by
      rw [h1]; exact (lAdd_length _ _).trans (by rw [lScale_length]; simp; omega)
    exact ⟨by rw [h1]; simp [lScale, lAdd], by simpa using h3⟩

private lemma lPow_nonempty_length (a b : ℤ) (n : ℕ) :
    lPow [a, b] n ≠ [] ∧ (lPow [a, b] n).length ≤ n + 1 := by
  induction n with
  | zero => simp [lPow]
  | succ n ih => have h := lMul_pair_nonempty_length a b ih.1; exact ⟨h.1, h.2.trans (by omega)⟩

private lemma lHomShift_nonempty_length (q p r : ℤ) (xs : List ℤ) (hxs : xs ≠ []) :
    lHomShift q p r xs ≠ [] ∧ (lHomShift q p r xs).length ≤ xs.length := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift]
    | cons d ds =>
      have hsub := ih (by simp)
      have hm := lMul_pair_nonempty_length p r hsub.1
      have hdef : lHomShift q p r (c :: d :: ds) =
          lAdd (lScale c (lPow [q, q] (d :: ds).length))
            (lMul [p, r] (lHomShift q p r (d :: ds))) := rfl
      have hadd : (lHomShift q p r (c :: d :: ds)).length ≤ (c :: d :: ds).length := by
        rw [hdef]; refine (lAdd_length _ _).trans (max_le ?_ ?_)
        · rw [lScale_length]; exact (lPow_nonempty_length q q _).2.trans (by simp)
        · exact hm.2.trans (by simp at hsub ⊢; omega)
      have hne : lHomShift q p r (c :: d :: ds) ≠ [] := by
        rw [hdef]
        cases hP : lScale c (lPow [q, q] (d :: ds).length) with
        | nil =>
          have h0 : (lScale c (lPow [q, q] (d :: ds).length)).length = 0 := by rw [hP]; rfl
          rw [lScale_length] at h0
          exact ((lPow_nonempty_length q q _).1 (List.length_eq_zero_iff.mp h0)).elim
        | cons u us =>
          cases hQ : lMul [p, r] (lHomShift q p r (d :: ds)) with
          | nil => exact (hm.1 hQ).elim
          | cons v vs => simp [lAdd]
      exact ⟨hne, hadd⟩

private lemma lAdd2_length (xss yss : List (List ℤ)) :
    (lAdd2 xss yss).length ≤ max xss.length yss.length := by
  induction xss generalizing yss with
  | nil => simp [lAdd2]
  | cons xs xss ih =>
    cases yss with
    | nil => simp [lAdd2]
    | cons ys yss => have := ih yss; simp only [lAdd2, List.length_cons]; omega

private lemma lScale2_length (c : ℤ) (xss : List (List ℤ)) :
    (lScale2 c xss).length = xss.length := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [lScale2, ih]

private lemma outerProd_length (xs ys : List ℤ) : (outerProd xs ys).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons b bs ih => simp [outerProd, ih]

private lemma lMul2_pair_nonempty_length (a b : ℤ) {yss : List (List ℤ)} (hy : yss ≠ []) :
    lMul2 [a, b] yss ≠ [] ∧ (lMul2 [a, b] yss).length ≤ yss.length + 1 := by
  cases yss with
  | nil => exact (hy rfl).elim
  | cons ys yss' =>
    have h1 : lMul2 [a, b] (ys :: yss') =
        lAdd2 (lScale2 a (ys :: yss')) ([] :: lAdd2 (lScale2 b (ys :: yss')) [[]]) := by
      simp [lMul2]
    have h2 : (lAdd2 (lScale2 b (ys :: yss')) [[]]).length ≤ yss'.length + 1 :=
      (lAdd2_length _ _).trans (by rw [lScale2_length]; simp)
    have h3 : (lMul2 [a, b] (ys :: yss')).length ≤ yss'.length + 2 := by
      rw [h1]; exact (lAdd2_length _ _).trans (by rw [lScale2_length]; simp; omega)
    exact ⟨by rw [h1]; simp [lScale2, lAdd2], by simpa using h3⟩

private lemma lHomShiftY_nonempty_length (q p r : ℤ) (xss : List (List ℤ)) (hx : xss ≠ []) :
    lHomShiftY q p r xss ≠ [] ∧ (lHomShiftY q p r xss).length ≤ xss.length := by
  induction xss with
  | nil => exact (hx rfl).elim
  | cons xs xss ih =>
    cases xss with
    | nil => simp [lHomShiftY]
    | cons ys yss =>
      have hsub := ih (by simp)
      have hm := lMul2_pair_nonempty_length p r hsub.1
      have hdef : lHomShiftY q p r (xs :: ys :: yss) =
          lAdd2 (outerProd xs (lPow [q, q] (ys :: yss).length))
            (lMul2 [p, r] (lHomShiftY q p r (ys :: yss))) := rfl
      have hadd : (lHomShiftY q p r (xs :: ys :: yss)).length ≤ (xs :: ys :: yss).length := by
        rw [hdef]; refine (lAdd2_length _ _).trans (max_le ?_ ?_)
        · rw [outerProd_length]; exact (lPow_nonempty_length q q _).2.trans (by simp)
        · exact hm.2.trans (by simp at hsub ⊢; omega)
      have hne : lHomShiftY q p r (xs :: ys :: yss) ≠ [] := by
        rw [hdef]
        cases hP : outerProd xs (lPow [q, q] (ys :: yss).length) with
        | nil =>
          have h0 : (outerProd xs (lPow [q, q] (ys :: yss).length)).length = 0 := by rw [hP]; rfl
          rw [outerProd_length] at h0
          exact ((lPow_nonempty_length q q _).1 (List.length_eq_zero_iff.mp h0)).elim
        | cons u us =>
          cases hQ : lMul2 [p, r] (lHomShiftY q p r (ys :: yss)) with
          | nil => exact (hm.1 hQ).elim
          | cons v vs => simp [lAdd2]
      exact ⟨hne, hadd⟩

private lemma lEvalHom_lAdd (n : ℕ) (xs ys : List ℤ) (u v : ℝ) :
    lEvalHom n (lAdd xs ys) u v = lEvalHom n xs u v + lEvalHom n ys u v := by
  induction xs generalizing n ys with
  | nil => simp [lAdd, lEvalHom]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lAdd, lEvalHom]
    | cons y ys => simp [lAdd, lEvalHom, ih (n - 1) ys]; ring

private lemma lEvalHom_lScale (n : ℕ) (c : ℤ) (xs : List ℤ) (u v : ℝ) :
    lEvalHom n (lScale c xs) u v = (c : ℝ) * lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp [lScale, lEvalHom]
  | cons x xs ih => simp [lScale, lEvalHom, ih (n - 1)]; ring

private lemma lEvalHom_succ (k : ℕ) (ys : List ℤ) (u v : ℝ) (hlen : ys.length ≤ k + 1) :
    lEvalHom (k + 1) ys u v = v * lEvalHom k ys u v := by
  induction ys generalizing k with
  | nil => simp [lEvalHom]
  | cons y ys ih =>
    cases ys with
    | nil => simp [lEvalHom, pow_succ]; ring
    | cons y' ys' =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
        have h1 : lEvalHom (k' + 1 + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1 + 1) + u * lEvalHom (k' + 1) (y' :: ys') u v := rfl
        have h2 : lEvalHom (k' + 1) (y :: y' :: ys') u v =
            (y : ℝ) * v ^ (k' + 1) + u * lEvalHom k' (y' :: ys') u v := rfl
        rw [h1, ih k' (by simpa using hlen), h2, pow_succ]; ring

private lemma lEvalHom_lMul (n m : ℕ) (xs ys : List ℤ) (u v : ℝ)
    (hx : xs.length ≤ n + 1) (hy : ys.length ≤ m + 1) :
    lEvalHom (n + m) (lMul xs ys) u v = lEvalHom n xs u v * lEvalHom m ys u v := by
  induction xs generalizing n with
  | nil => simp [lMul, lEvalHom]
  | cons x xs ih =>
    rw [lMul, lEvalHom_lAdd, lEvalHom_lScale]
    have hs : lEvalHom (n + m) ys u v = v ^ n * lEvalHom m ys u v := by
      clear hx ih; induction n with
      | zero => simp
      | succ n' ihn => rw [Nat.succ_add, lEvalHom_succ _ ys u v (by omega), ihn, pow_succ]; ring
    cases xs with
    | nil => simp [lMul, lEvalHom, hs]; ring
    | cons x' xs' =>
      cases n with
      | zero => simp at hx
      | succ n' =>
        have htail : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
            u * (lEvalHom n' (x' :: xs') u v * lEvalHom m ys u v) := by
          have hstep : lEvalHom (n' + 1 + m) (0 :: lMul (x' :: xs') ys) u v =
              (0 : ℝ) * v ^ (n' + 1 + m) +
                u * lEvalHom (n' + 1 + m - 1) (lMul (x' :: xs') ys) u v := by simp [lEvalHom]
          rw [hstep, show n' + 1 + m - 1 = n' + m by omega, ih n' (by simpa using hx)]; ring
        have hlhs : lEvalHom (n' + 1) (x :: x' :: xs') u v =
            (x : ℝ) * v ^ (n' + 1) + u * lEvalHom n' (x' :: xs') u v := rfl
        rw [hs, htail, hlhs]; ring

private lemma lEvalHom_lPow_add (q : ℤ) (n : ℕ) (u v : ℝ) :
    lEvalHom n (lPow [q, q] n) u v = ((q : ℝ) * (u + v)) ^ n := by
  induction n with
  | zero => simp [lPow, lEvalHom]
  | succ n ih =>
    rw [lPow, show n + 1 = 1 + n by omega,
      lEvalHom_lMul 1 n [q, q] (lPow [q, q] n) u v (by simp) (lPow_nonempty_length q q n).2, ih]
    simp only [lEvalHom, pow_succ]; ring

private lemma lEvalHom_lHomShift {q p r : ℤ} {u v : ℝ} (hne : (q : ℝ) * (u + v) ≠ 0)
    (xs : List ℤ) (hxs : xs ≠ []) :
    lEvalHom (xs.length - 1) (lHomShift q p r xs) u v =
      ((q : ℝ) * (u + v)) ^ (xs.length - 1) *
        lEval xs (((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))) := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShift, lEvalHom, lEval]
    | cons d ds =>
      simp only [lHomShift, List.length_cons, Nat.add_sub_cancel]
      rw [lEvalHom_lAdd, lEvalHom_lScale, lEvalHom_lPow_add]
      have hmul := lEvalHom_lMul 1 ds.length [p, r] (lHomShift q p r (d :: ds)) u v (by simp)
        ((lHomShift_nonempty_length q p r (d :: ds) (by simp)).2.trans (by simp))
      rw [show 1 + ds.length = ds.length + 1 by omega] at hmul
      rw [hmul, show ds.length = (d :: ds).length - 1 by simp, ih (by simp)]
      have hpr : lEvalHom 1 [p, r] u v = (p : ℝ) * v + (r : ℝ) * u := by
        simp only [lEvalHom, pow_one]; ring
      set x : ℝ := ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v))
      have hyx : ((q : ℝ) * (u + v)) * x = (p : ℝ) * v + (r : ℝ) * u := mul_div_cancel₀ _ hne
      have hev : lEval (c :: d :: ds) x = (c : ℝ) + x * lEval (d :: ds) x := rfl
      rw [hpr, hev, ← hyx]; ring

private lemma lEvalHom2D_lAdd2 (nx ny : ℕ) (xss yss : List (List ℤ)) (ux vx uy vy : ℝ) :
    lEvalHom2D nx ny (lAdd2 xss yss) ux vx uy vy =
      lEvalHom2D nx ny xss ux vx uy vy + lEvalHom2D nx ny yss ux vx uy vy := by
  induction xss generalizing ny yss with
  | nil => simp [lAdd2, lEvalHom2D]
  | cons xs xss ih =>
    cases yss with
    | nil => simp [lAdd2, lEvalHom2D]
    | cons ys yss => simp [lAdd2, lEvalHom2D, lEvalHom_lAdd, ih (ny - 1) yss]; ring

private lemma lEvalHom2D_lScale2 (nx ny : ℕ) (c : ℤ) (xss : List (List ℤ)) (ux vx uy vy : ℝ) :
    lEvalHom2D nx ny (lScale2 c xss) ux vx uy vy =
      (c : ℝ) * lEvalHom2D nx ny xss ux vx uy vy := by
  induction xss generalizing ny with
  | nil => simp [lScale2, lEvalHom2D]
  | cons xs xss ih => simp [lScale2, lEvalHom2D, lEvalHom_lScale, ih (ny - 1)]; ring

private lemma lEvalHom2D_outerProd (nx ny : ℕ) (xs ys : List ℤ) (ux vx uy vy : ℝ) :
    lEvalHom2D nx ny (outerProd xs ys) ux vx uy vy =
      lEvalHom nx xs ux vx * lEvalHom ny ys uy vy := by
  induction ys generalizing ny with
  | nil => simp [outerProd, lEvalHom2D, lEvalHom]
  | cons b bs ih =>
    simp only [outerProd, lEvalHom2D, lEvalHom, lEvalHom_lScale, ih (ny - 1)]; ring

private lemma lEvalHom2D_succ (nx k : ℕ) (yss : List (List ℤ)) (ux vx uy vy : ℝ)
    (hlen : yss.length ≤ k + 1) :
    lEvalHom2D nx (k + 1) yss ux vx uy vy = vy * lEvalHom2D nx k yss ux vx uy vy := by
  induction yss generalizing k with
  | nil => simp [lEvalHom2D]
  | cons ys yss ih =>
    cases yss with
    | nil => simp [lEvalHom2D, pow_succ]; ring
    | cons ys' yss' =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
        have h1 : lEvalHom2D nx (k' + 1 + 1) (ys :: ys' :: yss') ux vx uy vy =
            lEvalHom nx ys ux vx * vy ^ (k' + 1 + 1) +
              uy * lEvalHom2D nx (k' + 1) (ys' :: yss') ux vx uy vy := rfl
        have h2 : lEvalHom2D nx (k' + 1) (ys :: ys' :: yss') ux vx uy vy =
            lEvalHom nx ys ux vx * vy ^ (k' + 1) +
              uy * lEvalHom2D nx k' (ys' :: yss') ux vx uy vy := rfl
        rw [h1, ih k' (by simpa using hlen), h2, pow_succ]; ring

private lemma lEvalHom2D_lMul2 (nx m n : ℕ) (xs : List ℤ) (yss : List (List ℤ))
    (ux vx uy vy : ℝ) (hx : xs.length ≤ m + 1) (hy : yss.length ≤ n + 1) :
    lEvalHom2D nx (m + n) (lMul2 xs yss) ux vx uy vy =
      lEvalHom m xs uy vy * lEvalHom2D nx n yss ux vx uy vy := by
  induction xs generalizing m with
  | nil => simp [lMul2, lEvalHom2D, lEvalHom]
  | cons a as ih =>
    rw [lMul2, lEvalHom2D_lAdd2, lEvalHom2D_lScale2]
    have hs : lEvalHom2D nx (m + n) yss ux vx uy vy =
        vy ^ m * lEvalHom2D nx n yss ux vx uy vy := by
      clear hx ih; induction m with
      | zero => simp
      | succ m' ihm =>
        rw [Nat.succ_add, lEvalHom2D_succ nx _ yss ux vx uy vy (by omega), ihm, pow_succ]; ring
    cases as with
    | nil => simp [lMul2, lEvalHom2D, lEvalHom, hs]; ring
    | cons a' as' =>
      cases m with
      | zero => simp at hx
      | succ m' =>
        have htail : lEvalHom2D nx (m' + 1 + n) ([] :: lMul2 (a' :: as') yss) ux vx uy vy =
            uy * (lEvalHom m' (a' :: as') uy vy * lEvalHom2D nx n yss ux vx uy vy) := by
          have hstep : lEvalHom2D nx (m' + 1 + n) ([] :: lMul2 (a' :: as') yss) ux vx uy vy =
              0 * vy ^ (m' + 1 + n) +
                uy * lEvalHom2D nx (m' + 1 + n - 1) (lMul2 (a' :: as') yss) ux vx uy vy := by
            simp [lEvalHom2D, lEvalHom]
          rw [hstep, show m' + 1 + n - 1 = m' + n by omega, ih m' (by simpa using hx)]; ring
        have hlhs : lEvalHom (m' + 1) (a :: a' :: as') uy vy =
            (a : ℝ) * vy ^ (m' + 1) + uy * lEvalHom m' (a' :: as') uy vy := rfl
        rw [hs, htail, hlhs]; ring

private lemma lEvalHom2D_lHomShiftY (nx : ℕ) {q p r : ℤ} {ux vx uy vy : ℝ}
    (hne : (q : ℝ) * (uy + vy) ≠ 0) (yss : List (List ℤ)) (hyss : yss ≠ []) :
    lEvalHom2D nx (yss.length - 1) (lHomShiftY q p r yss) ux vx uy vy =
      ((q : ℝ) * (uy + vy)) ^ (yss.length - 1) *
        lEvalHomX nx yss ux vx (((p : ℝ) * vy + (r : ℝ) * uy) / ((q : ℝ) * (uy + vy))) := by
  induction yss with
  | nil => exact (hyss rfl).elim
  | cons xs xss ih =>
    cases xss with
    | nil => simp [lHomShiftY, lEvalHom2D, lEvalHomX]
    | cons ys yss =>
      simp only [lHomShiftY, List.length_cons, Nat.add_sub_cancel]
      rw [lEvalHom2D_lAdd2, lEvalHom2D_outerProd, lEvalHom_lPow_add]
      have hmul := lEvalHom2D_lMul2 nx 1 yss.length [p, r] (lHomShiftY q p r (ys :: yss))
        ux vx uy vy (by simp)
        ((lHomShiftY_nonempty_length q p r (ys :: yss) (by simp)).2.trans (by simp))
      rw [show 1 + yss.length = yss.length + 1 by omega] at hmul
      rw [hmul, show yss.length = (ys :: yss).length - 1 by simp, ih (by simp)]
      have hpr : lEvalHom 1 [p, r] uy vy = (p : ℝ) * vy + (r : ℝ) * uy := by
        simp only [lEvalHom, pow_one]; ring
      set y : ℝ := ((p : ℝ) * vy + (r : ℝ) * uy) / ((q : ℝ) * (uy + vy))
      have hyx : ((q : ℝ) * (uy + vy)) * y = (p : ℝ) * vy + (r : ℝ) * uy := mul_div_cancel₀ _ hne
      have hev : lEvalHomX nx (xs :: ys :: yss) ux vx y =
          lEvalHom nx xs ux vx + y * lEvalHomX nx (ys :: yss) ux vx y := rfl
      rw [hpr, hev, ← hyx]; ring

private lemma lEvalHomX_map_lHomShift (nx : ℕ) {q p r : ℤ} {ux vx y : ℝ}
    (hne : (q : ℝ) * (ux + vx) ≠ 0) (xss : List (List ℤ))
    (hrows : ∀ xs ∈ xss, xs.length = nx + 1) :
    lEvalHomX nx (xss.map (lHomShift q p r)) ux vx y =
      ((q : ℝ) * (ux + vx)) ^ nx *
        lEval2D xss (((p : ℝ) * vx + (r : ℝ) * ux) / ((q : ℝ) * (ux + vx))) y := by
  induction xss with
  | nil => simp [lEvalHomX, lEval2D]
  | cons xs xss ih =>
    have hlen := hrows xs (by simp)
    have hxs_ne : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have h1 := lEvalHom_lHomShift (q := q) (p := p) (r := r) (u := ux) (v := vx) hne xs hxs_ne
    rw [hlen, Nat.add_sub_cancel] at h1
    simp only [List.map_cons, lEvalHomX, lEval2D, h1, ih fun z hz ↦ hrows z (by simp [hz])]
    ring

private lemma lEvalHom_pos {n : ℕ} {xs : List ℤ} {u v : ℝ}
    (hlen : xs.length = n + 1) (hpos : xs.all (· > 0) = true)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < lEvalHom n xs u v := by
  induction xs generalizing n with
  | nil => simp at hlen
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    have hc : (0 : ℝ) < c := Int.cast_pos.mpr hpos.1
    cases cs with
    | nil =>
      have hn0 : n = 0 := by simp at hlen; omega
      subst hn0; simp [lEvalHom, hc]
    | cons d ds =>
      have hlen' : (d :: ds).length = (n - 1) + 1 := by simp at hlen ⊢; omega
      have htail := ih hlen' hpos.2
      rw [lEvalHom]
      rcases hu.eq_or_lt with rfl | hu_pos
      · have hv_pos : 0 < v := by linarith
        rw [zero_mul, add_zero]; positivity
      · have h1 : 0 ≤ (c : ℝ) * v ^ n := by positivity
        have h2 : 0 < u * lEvalHom (n - 1) (d :: ds) u v := mul_pos hu_pos htail
        linarith

private lemma lEvalHom2D_pos {nx ny : ℕ} {xss : List (List ℤ)} {ux vx uy vy : ℝ}
    (hlen : xss.length = ny + 1)
    (hpos : xss.all (fun xs ↦ xs.length == nx + 1 && xs.all (· > 0)) = true)
    (hux : 0 ≤ ux) (hvx : 0 ≤ vx) (huvx : 0 < ux + vx)
    (huy : 0 ≤ uy) (hvy : 0 ≤ vy) (huvy : 0 < uy + vy) :
    0 < lEvalHom2D nx ny xss ux vx uy vy := by
  induction xss generalizing ny with
  | nil => simp at hlen
  | cons xs xss ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hpos
    have hxs : 0 < lEvalHom nx xs ux vx := lEvalHom_pos hpos.1.1 hpos.1.2 hux hvx huvx
    cases xss with
    | nil =>
      have hn0 : ny = 0 := by simp at hlen; omega
      subst hn0; simp [lEvalHom2D, hxs]
    | cons ys yss =>
      have hlen' : (ys :: yss).length = (ny - 1) + 1 := by simp at hlen ⊢; omega
      have htail := ih hlen' hpos.2
      rw [lEvalHom2D]
      rcases huy.eq_or_lt with rfl | huy_pos
      · have hvy_pos : 0 < vy := by linarith
        rw [zero_mul, add_zero]; positivity
      · have h1 : 0 ≤ lEvalHom nx xs ux vx * vy ^ ny := by positivity
        have h2 : 0 < uy * lEvalHom2D nx (ny - 1) (ys :: yss) ux vx uy vy :=
          mul_pos huy_pos htail
        linarith

private lemma lHomShiftAux_eq (q p r : ℤ) (xs : List ℤ) (hxs : xs ≠ []) :
    (lHomShiftAux q p r xs).1 = lHomShift q p r xs ∧
      (lHomShiftAux q p r xs).2 = lPow [q, q] xs.length := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil => simp [lHomShiftAux, lHomShift, lPow, lMul, lScale, lAdd]
    | cons d ds =>
      obtain ⟨h1, h2⟩ := ih (by simp)
      dsimp only [lHomShiftAux, lHomShift, lPow]
      rw [h1, h2]; exact ⟨rfl, rfl⟩

private lemma lHomShift2DFast_eq {qx px rx qy py ry : ℤ} {xss : List (List ℤ)}
    (hne : ∀ xs ∈ xss, xs ≠ []) :
    lHomShift2DFast qx px rx qy py ry xss = lHomShift2D qx px rx qy py ry xss := by
  dsimp only [lHomShift2DFast, lHomShift2D, lHomShiftFast]
  congr 1
  exact List.map_congr_left fun xs hxs ↦ (lHomShiftAux_eq qx px rx xs (hne xs hxs)).1

/-- Strict positivity of `lEval xs x` on `[p/q, r/q]` from a positive 1D Bernstein transform. -/
lemma lEval_pos_Icc {xs : List ℤ} {q p r : ℤ}
    (hq : 0 < q) (hpr : p < r) (hne : xs ≠ [])
    (hcert : let res := lHomShiftFast q p r xs
      (res.length == xs.length && res.all (· > 0)) = true) :
    ∀ x ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q), 0 < lEval xs x := by
  intro x hx
  dsimp only [lHomShiftFast] at hcert
  rw [(lHomShiftAux_eq q p r xs hne).1] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hpR : (p : ℝ) < r := Int.cast_lt.mpr hpr
  set u : ℝ := (q : ℝ) * x - p; set v : ℝ := (r : ℝ) - (q : ℝ) * x
  have hu : 0 ≤ u := sub_nonneg.mpr (by have := (div_le_iff₀ hqR).mp hx.1; rwa [mul_comm] at this)
  have hv : 0 ≤ v := sub_nonneg.mpr (by have := (le_div_iff₀ hqR).mp hx.2; rwa [mul_comm])
  have huv : u + v = (r : ℝ) - p := by simp only [u, v]; ring
  have huv_pos : 0 < u + v := by linarith
  have hne_q : (q : ℝ) * (u + v) ≠ 0 := (mul_pos hqR huv_pos).ne'
  have hx_eq : ((p : ℝ) * v + (r : ℝ) * u) / ((q : ℝ) * (u + v)) = x := by
    rw [huv]; simp only [u, v]; field_simp [hqR.ne', (sub_pos.mpr hpR).ne']; ring
  have hlen : (lHomShift q p r xs).length = (xs.length - 1) + 1 := by
    rw [hcert.1]; cases xs with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  have hid := lEvalHom_lHomShift (q := q) (p := p) (r := r) (u := u) (v := v) hne_q xs hne
  rw [hx_eq] at hid
  have hpos := lEvalHom_pos hlen hcert.2 hu hv huv_pos
  rw [hid] at hpos
  have hpow : 0 < ((q : ℝ) * (u + v)) ^ (xs.length - 1) :=
    pow_pos (mul_pos hqR huv_pos) _
  exact (mul_pos_iff_of_pos_left hpow).mp hpos

/-- Strict positivity of `lEval2D xss x y` on `[px/qx, rx/qx] × [py/qy, ry/qy]` from a positive
2D Bernstein transform. -/
lemma lEval2D_pos_Icc {nx : ℕ} {xss : List (List ℤ)} {qx px rx qy py ry : ℤ}
    (hqx : 0 < qx) (hpx : px < rx) (hqy : 0 < qy) (hpy : py < ry) (hne : xss ≠ [])
    (hrows : xss.all (·.length == nx + 1) = true)
    (hcert : let res := lHomShift2DFast qx px rx qy py ry xss
      (res.length == xss.length &&
        res.all (fun xs ↦ xs.length == nx + 1 && xs.all (· > 0))) = true) :
    ∀ x ∈ Set.Icc ((px : ℝ) / qx) ((rx : ℝ) / qx),
      ∀ y ∈ Set.Icc ((py : ℝ) / qy) ((ry : ℝ) / qy), 0 < lEval2D xss x y := by
  intro x hx y hy
  have hrows' : ∀ xs ∈ xss, xs.length = nx + 1 := by
    simpa only [List.all_eq_true, beq_iff_eq] using hrows
  have hne_rows : ∀ xs ∈ xss, xs ≠ [] := fun xs hxs he ↦ by
    have := hrows' xs hxs; rw [he] at this; simp at this
  rw [lHomShift2DFast_eq hne_rows] at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hqxR : (0 : ℝ) < qx := Int.cast_pos.mpr hqx
  have hqyR : (0 : ℝ) < qy := Int.cast_pos.mpr hqy
  have hpxR : (px : ℝ) < rx := Int.cast_lt.mpr hpx
  have hpyR : (py : ℝ) < ry := Int.cast_lt.mpr hpy
  set ux : ℝ := (qx : ℝ) * x - px; set vx : ℝ := (rx : ℝ) - (qx : ℝ) * x
  set uy : ℝ := (qy : ℝ) * y - py; set vy : ℝ := (ry : ℝ) - (qy : ℝ) * y
  have hux : 0 ≤ ux :=
    sub_nonneg.mpr (by have := (div_le_iff₀ hqxR).mp hx.1; rwa [mul_comm] at this)
  have hvx : 0 ≤ vx := sub_nonneg.mpr (by have := (le_div_iff₀ hqxR).mp hx.2; rwa [mul_comm])
  have huy : 0 ≤ uy :=
    sub_nonneg.mpr (by have := (div_le_iff₀ hqyR).mp hy.1; rwa [mul_comm] at this)
  have hvy : 0 ≤ vy := sub_nonneg.mpr (by have := (le_div_iff₀ hqyR).mp hy.2; rwa [mul_comm])
  have huvx : ux + vx = (rx : ℝ) - px := by simp only [ux, vx]; ring
  have huvy : uy + vy = (ry : ℝ) - py := by simp only [uy, vy]; ring
  have huvx_pos : 0 < ux + vx := by linarith
  have huvy_pos : 0 < uy + vy := by linarith
  have hne_x : (qx : ℝ) * (ux + vx) ≠ 0 := (mul_pos hqxR huvx_pos).ne'
  have hne_y : (qy : ℝ) * (uy + vy) ≠ 0 := (mul_pos hqyR huvy_pos).ne'
  have hx_eq : ((px : ℝ) * vx + (rx : ℝ) * ux) / ((qx : ℝ) * (ux + vx)) = x := by
    rw [huvx]; simp only [ux, vx]; field_simp [hqxR.ne', (sub_pos.mpr hpxR).ne']; ring
  have hy_eq : ((py : ℝ) * vy + (ry : ℝ) * uy) / ((qy : ℝ) * (uy + vy)) = y := by
    rw [huvy]; simp only [uy, vy]; field_simp [hqyR.ne', (sub_pos.mpr hpyR).ne']; ring
  set yss := xss.map (lHomShift qx px rx)
  have hyss_ne : yss ≠ [] := by simpa [yss] using hne
  have hyss_len : yss.length = xss.length := by simp [yss]
  have hidY := lEvalHom2D_lHomShiftY nx (q := qy) (p := py) (r := ry)
    (ux := ux) (vx := vx) hne_y yss hyss_ne
  rw [hy_eq, hyss_len] at hidY
  have hidX := lEvalHomX_map_lHomShift nx (p := px) (r := rx) hne_x (y := y) xss hrows'
  rw [hx_eq] at hidX
  have hlen2 : (lHomShiftY qy py ry yss).length = (xss.length - 1) + 1 := by
    have : (lHomShiftY qy py ry yss).length = xss.length := hcert.1
    rw [this]; cases xss with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  have hpos2 := lEvalHom2D_pos hlen2 hcert.2 hux hvx huvx_pos huy hvy huvy_pos
  change 0 < lEvalHom2D nx (xss.length - 1) (lHomShiftY qy py ry yss) ux vx uy vy at hpos2
  rw [hidY, hidX] at hpos2
  have hpow_pos : 0 < ((qy : ℝ) * (uy + vy)) ^ (xss.length - 1) *
      ((qx : ℝ) * (ux + vx)) ^ nx :=
    mul_pos (pow_pos (mul_pos hqyR huvy_pos) _) (pow_pos (mul_pos hqxR huvx_pos) _)
  exact (mul_pos_iff_of_pos_left hpow_pos).mp (by linear_combination hpos2)

/-! ### 4. Symbolic Derivative Soundness and Root-Counting Bounds -/

private lemma lEval_lAdd (xs ys : List ℤ) (x : ℝ) :
    lEval (lAdd xs ys) x = lEval xs x + lEval ys x := by
  induction xs generalizing ys with
  | nil => simp [lAdd]
  | cons a as ih =>
    cases ys with
    | nil => simp [lAdd]
    | cons b bs => simp [lAdd, ih bs]; ring

private lemma lAdd_lDerivStep (n : ℕ) (xs : List ℤ) :
    lAdd xs (lDerivStep n xs) = lDerivStep (n + 1) xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons a as ih => dsimp only [lDerivStep, lAdd]; rw [ih (n + 1)]; congr 1; push_cast; ring

/-- `HasDerivAt` soundness for `lEval xs` differentiated via `lDeriv1`. -/
lemma lEval_hasDerivAt_lDeriv1 (xs : List ℤ) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ lEval xs z) (lEval (lDeriv1 xs) x) x := by
  induction xs with
  | nil => simpa [lDeriv1] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have hc : HasDerivAt (fun z : ℝ ↦ (c : ℝ) + z * lEval cs z)
        (0 + (1 * lEval cs x + x * lEval (lDeriv1 cs) x)) x :=
      (hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)
    have heq : 0 + (1 * lEval cs x + x * lEval (lDeriv1 cs) x) = lEval (lDeriv1 (c :: cs)) x := by
      cases cs with
      | nil => simp [lDeriv1, lDerivStep]
      | cons a as =>
        have hid : lDeriv1 (c :: a :: as) = lAdd (a :: as) (0 :: lDeriv1 (a :: as)) := by
          dsimp only [lDeriv1, lDerivStep, lAdd]; simp [← lAdd_lDerivStep]
        rw [hid, lEval_lAdd]; simp
    simpa only [lEval_cons, heq] using hc

/-- `HasDerivAt` soundness in the first argument for `lEval2D xss` via `xss.map lDeriv1`. -/
lemma lEval2D_hasDerivAt_lDeriv1 (xss : List (List ℤ)) (x y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ lEval2D xss z y) (lEval2D (xss.map lDeriv1) x y) x := by
  induction xss with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons xs xss ih =>
    simpa only [lEval2D_cons, List.map_cons] using
      (lEval_hasDerivAt_lDeriv1 xs x).fun_add (ih.const_mul y)

/-- At most one root on an interval where the derivative is strictly positive on the interior. -/
lemma at_most_one_root_of_deriv_pos {f : ℝ → ℝ} {p q r₁ r₂ : ℝ}
    (hf : ContinuousOn f (Set.Icc p q)) (hinc : ∀ x ∈ Set.Ioo p q, 0 < deriv f x)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₂ : r₂ ∈ Set.Icc p q) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) :
    r₁ = r₂ := by
  have hmono : StrictMonoOn f (Set.Icc p q) :=
    strictMonoOn_of_deriv_pos (convex_Icc p q) hf fun x hx ↦ by
      rw [interior_Icc] at hx; exact hinc x hx
  exact hmono.injOn hr₁ hr₂ (hz₁.trans hz₂.symm)

/-- At most one root on an interval where the derivative is strictly negative on the interior. -/
lemma at_most_one_root_of_deriv_neg {f : ℝ → ℝ} {p q r₁ r₂ : ℝ}
    (hf : ContinuousOn f (Set.Icc p q)) (hdec : ∀ x ∈ Set.Ioo p q, deriv f x < 0)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₂ : r₂ ∈ Set.Icc p q) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) :
    r₁ = r₂ := by
  have hanti : StrictAntiOn f (Set.Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hf fun x hx ↦ by
      rw [interior_Icc] at hx; exact hdec x hx
  exact hanti.injOn hr₁ hr₂ (hz₁.trans hz₂.symm)

/-- At most one root on `[p, q]` for a differentiable function whose derivative is strictly
positive at every root in `[p, q]`. -/
lemma at_most_one_root_of_deriv_pos_at_roots {f : ℝ → ℝ} {p q r₁ r₂ : ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ x ∈ Set.Icc p q, f x = 0 → 0 < deriv f x)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₂ : r₂ ∈ Set.Icc p q) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) :
    r₁ = r₂ := by
  have hno_lt : ∀ {a b : ℝ}, a ∈ Set.Icc p q → b ∈ Set.Icc p q →
      f a = 0 → f b = 0 → a < b → False := by
    intro a b ha hb hza hzb hlt
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hf a).hasDerivAt
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.mem_nhdsWithin_iff.mp (h1.eventually (Ioi_mem_nhds (hpos a ha hza)))
    set x₀ : ℝ := a + min (δ₁ / 2) ((b - a) / 2)
    have hx₀_mem : x₀ ∈ Set.Ioo a b :=
      ⟨by dsimp [x₀]; linarith [lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hlt))],
       by dsimp [x₀]; linarith [min_le_right (δ₁ / 2) ((b - a) / 2)]⟩
    have hx₀_dist : x₀ ∈ Metric.ball a δ₁ ∩ ({a}ᶜ : Set ℝ) := by
      refine ⟨?_, hx₀_mem.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀_mem.1)]
      dsimp [x₀]; linarith [min_le_left (δ₁ / 2) ((b - a) / 2)]
    have hslope₀ : 0 < slope f a x₀ := hball₁ hx₀_dist
    have hfx₀ : 0 < f x₀ := by
      rw [slope_def_field, hza, sub_zero] at hslope₀
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hx₀_mem.1)).mp hslope₀
    have h2 := hasDerivAt_iff_tendsto_slope.mp (hf b).hasDerivAt
    obtain ⟨δ₂, hδ₂, hball₂⟩ :=
      Metric.mem_nhdsWithin_iff.mp (h2.eventually (Ioi_mem_nhds (hpos b hb hzb)))
    set x₁ : ℝ := b - min (δ₂ / 2) ((b - x₀) / 2)
    have hx₁_mem : x₁ ∈ Set.Ioo x₀ b :=
      ⟨by dsimp [x₁]; linarith [min_le_right (δ₂ / 2) ((b - x₀) / 2), hx₀_mem.2],
       by dsimp [x₁]; linarith [lt_min (half_pos hδ₂) (half_pos (sub_pos.mpr hx₀_mem.2))]⟩
    have hx₁_dist : x₁ ∈ Metric.ball b δ₂ ∩ ({b}ᶜ : Set ℝ) := by
      refine ⟨?_, hx₁_mem.2.ne⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_mem.2)]
      dsimp [x₁]; linarith [min_le_left (δ₂ / 2) ((b - x₀) / 2)]
    have hslope₁ : 0 < slope f b x₁ := hball₂ hx₁_dist
    have hfx₁ : f x₁ < 0 := by
      have heq : f x₁ = slope f b x₁ * (x₁ - b) := by
        rw [slope_def_field, hzb, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₁_mem.2.ne)]
      rw [heq]
      exact mul_neg_of_pos_of_neg hslope₁ (sub_neg.mpr hx₁_mem.2)
    set S : Set ℝ := {x ∈ Set.Icc x₀ x₁ | f x ≤ 0}
    have hS_ne : S.Nonempty := ⟨x₁, ⟨hx₁_mem.1.le, le_rfl⟩, hfx₁.le⟩
    have hS_bdd : BddBelow S := ⟨x₀, fun _ hx ↦ hx.1.1⟩
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le hf.continuous continuous_const)
    set rStar : ℝ := sInf S
    have hrStar_mem : rStar ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hrStar_gt : x₀ < rStar := lt_of_le_of_ne hrStar_mem.1.1 fun h ↦ by
      have := hrStar_mem.2; rw [← h] at this; linarith
    have hfrStar : f rStar = 0 := by
      refine le_antisymm hrStar_mem.2 (not_lt.mp fun hlt0 ↦ ?_)
      obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp
        (hf.continuous.continuousAt.eventually (Iio_mem_nhds hlt0))
      set y : ℝ := rStar - min (δ₃ / 2) ((rStar - x₀) / 2)
      have hy_mem : y ∈ Set.Ioo x₀ rStar :=
        ⟨by dsimp [y]; linarith [min_le_right (δ₃ / 2) ((rStar - x₀) / 2), hrStar_gt],
         by dsimp [y]; linarith [lt_min (half_pos hδ₃) (half_pos (sub_pos.mpr hrStar_gt))]⟩
      have hy_ball : y ∈ Metric.ball rStar δ₃ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_mem.2)]
        dsimp [y]; linarith [min_le_left (δ₃ / 2) ((rStar - x₀) / 2)]
      have hfy : f y < 0 := hball₃ hy_ball
      have hyS : y ∈ S := ⟨⟨hy_mem.1.le, hy_mem.2.le.trans hrStar_mem.1.2⟩, hfy.le⟩
      exact absurd (csInf_le hS_bdd hyS) (not_le_of_gt hy_mem.2)
    have hrStar_Icc : rStar ∈ Set.Icc p q :=
      ⟨ha.1.trans (hx₀_mem.1.le.trans hrStar_gt.le),
        (hrStar_mem.1.2.trans hx₁_mem.2.le).trans hb.2⟩
    have hderiv_pos : 0 < deriv f rStar := hpos rStar hrStar_Icc hfrStar
    have h3 := hasDerivAt_iff_tendsto_slope.mp (hf rStar).hasDerivAt
    obtain ⟨δ₄, hδ₄, hball₄⟩ :=
      Metric.mem_nhdsWithin_iff.mp (h3.eventually (Ioi_mem_nhds hderiv_pos))
    set x₂ : ℝ := rStar - min (δ₄ / 2) ((rStar - x₀) / 2)
    have hx₂_mem : x₂ ∈ Set.Ioo x₀ rStar :=
      ⟨by dsimp [x₂]; linarith [min_le_right (δ₄ / 2) ((rStar - x₀) / 2), hrStar_gt],
       by dsimp [x₂]; linarith [lt_min (half_pos hδ₄) (half_pos (sub_pos.mpr hrStar_gt))]⟩
    have hx₂_dist : x₂ ∈ Metric.ball rStar δ₄ ∩ ({rStar}ᶜ : Set ℝ) := by
      refine ⟨?_, hx₂_mem.2.ne⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx₂_mem.2)]
      dsimp [x₂]; linarith [min_le_left (δ₄ / 2) ((rStar - x₀) / 2)]
    have hfx₂_pos : 0 < f x₂ := by
      by_contra! hle
      have hx₂S : x₂ ∈ S := ⟨⟨hx₂_mem.1.le, hx₂_mem.2.le.trans hrStar_mem.1.2⟩, hle⟩
      exact absurd (csInf_le hS_bdd hx₂S) (not_le_of_gt hx₂_mem.2)
    have hslope₂_pos : 0 < slope f rStar x₂ := hball₄ hx₂_dist
    rw [slope_def_field, hfrStar, sub_zero] at hslope₂_pos
    have hslope₂_neg : f x₂ / (x₂ - rStar) < 0 :=
      div_neg_of_pos_of_neg hfx₂_pos (sub_neg.mpr hx₂_mem.2)
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hno_lt hr₁ hr₂ hz₁ hz₂ h
  · exact hno_lt hr₂ hr₁ hz₂ hz₁ h

/-- At most two roots on `[p, q]` when `deriv (deriv f) > 0` on `(p, q)`. -/
lemma at_most_two_roots_of_deriv_strictMono {f : ℝ → ℝ} {p q r₁ r₂ r₃ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hcvx : ∀ x ∈ Set.Ioo p q, 0 < deriv (deriv f) x)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₃ : r₃ ∈ Set.Icc p q)
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) (hz₃ : f r₃ = 0) :
    False := by
  obtain ⟨c₁, hc₁_mem, hc₁⟩ :=
    exists_deriv_eq_zero hord.1 hf.continuous.continuousOn (hz₁.trans hz₂.symm)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ :=
    exists_deriv_eq_zero hord.2 hf.continuous.continuousOn (hz₂.trans hz₃.symm)
  have hc₁_mem' : c₁ ∈ Set.Icc p q :=
    ⟨hr₁.1.trans hc₁_mem.1.le, (hc₁_mem.2.trans hord.2).le.trans hr₃.2⟩
  have hc₂_mem' : c₂ ∈ Set.Icc p q :=
    ⟨hr₁.1.trans (hord.1.trans hc₂_mem.1).le, hc₂_mem.2.le.trans hr₃.2⟩
  have hmono : StrictMonoOn (deriv f) (Set.Icc p q) :=
    strictMonoOn_of_deriv_pos (convex_Icc p q) hdf.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact hcvx x hx
  linarith [hmono hc₁_mem' hc₂_mem' (lt_trans hc₁_mem.2 hc₂_mem.1)]

/-- At most two roots on `[p, q]` when `deriv (deriv f) < 0` on `(p, q)`. -/
lemma at_most_two_roots_of_deriv_strictAnti {f : ℝ → ℝ} {p q r₁ r₂ r₃ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hcv : ∀ x ∈ Set.Ioo p q, deriv (deriv f) x < 0)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₃ : r₃ ∈ Set.Icc p q)
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) (hz₃ : f r₃ = 0) :
    False := by
  obtain ⟨c₁, hc₁_mem, hc₁⟩ :=
    exists_deriv_eq_zero hord.1 hf.continuous.continuousOn (hz₁.trans hz₂.symm)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ :=
    exists_deriv_eq_zero hord.2 hf.continuous.continuousOn (hz₂.trans hz₃.symm)
  have hc₁_mem' : c₁ ∈ Set.Icc p q :=
    ⟨hr₁.1.trans hc₁_mem.1.le, (hc₁_mem.2.trans hord.2).le.trans hr₃.2⟩
  have hc₂_mem' : c₂ ∈ Set.Icc p q :=
    ⟨hr₁.1.trans (hord.1.trans hc₂_mem.1).le, hc₂_mem.2.le.trans hr₃.2⟩
  have hanti : StrictAntiOn (deriv f) (Set.Icc p q) :=
    strictAntiOn_of_deriv_neg (convex_Icc p q) hdf.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact hcv x hx
  linarith [hanti hc₁_mem' hc₂_mem' (lt_trans hc₁_mem.2 hc₂_mem.1)]

/-- At most two roots on `[p, q]` for a convex-dip profile (`f' < 0` on `(p, a)`, `f'' > 0` on
`(a, b)`, `f' > 0` on `(b, q)`). -/
lemma at_most_two_roots_of_convex_dip {f : ℝ → ℝ} {p a b q r₁ r₂ r₃ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hdec : ∀ x ∈ Set.Ioo p a, deriv f x < 0)
    (hcvx : ∀ x ∈ Set.Ioo a b, 0 < deriv (deriv f) x)
    (hinc : ∀ x ∈ Set.Ioo b q, 0 < deriv f x)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₃ : r₃ ∈ Set.Icc p q)
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) (hz₃ : f r₃ = 0) :
    False := by
  obtain ⟨c₁, hc₁_mem, hc₁⟩ :=
    exists_deriv_eq_zero hord.1 hf.continuous.continuousOn (hz₁.trans hz₂.symm)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ :=
    exists_deriv_eq_zero hord.2 hf.continuous.continuousOn (hz₂.trans hz₃.symm)
  have hc₁_ge : a ≤ c₁ := by
    by_contra! hlt
    exact absurd (hdec c₁ ⟨lt_of_le_of_lt hr₁.1 hc₁_mem.1, hlt⟩) (by linarith)
  have hc₂_le : c₂ ≤ b := by
    by_contra! hlt
    exact absurd (hinc c₂ ⟨hlt, lt_of_lt_of_le hc₂_mem.2 hr₃.2⟩) (by linarith)
  have hc_lt : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hmono : StrictMonoOn (deriv f) (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hdf.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact hcvx x hx
  have hlt_deriv : deriv f c₁ < deriv f c₂ :=
    hmono ⟨hc₁_ge, (hc_lt.trans_le hc₂_le).le⟩ ⟨hc₁_ge.trans hc_lt.le, hc₂_le⟩ hc_lt
  linarith

/-- At most two roots on `[p, q]` for a concave-cap profile (`f' > 0` on `(p, a)`, `f'' < 0` on
`(a, b)`, `f' < 0` on `(b, q)`). -/
lemma at_most_two_roots_of_concave_cap {f : ℝ → ℝ} {p a b q r₁ r₂ r₃ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hinc : ∀ x ∈ Set.Ioo p a, 0 < deriv f x)
    (hccv : ∀ x ∈ Set.Ioo a b, deriv (deriv f) x < 0)
    (hdec : ∀ x ∈ Set.Ioo b q, deriv f x < 0)
    (hr₁ : r₁ ∈ Set.Icc p q) (hr₃ : r₃ ∈ Set.Icc p q)
    (hord : r₁ < r₂ ∧ r₂ < r₃) (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) (hz₃ : f r₃ = 0) :
    False := by
  obtain ⟨c₁, hc₁_mem, hc₁⟩ :=
    exists_deriv_eq_zero hord.1 hf.continuous.continuousOn (hz₁.trans hz₂.symm)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ :=
    exists_deriv_eq_zero hord.2 hf.continuous.continuousOn (hz₂.trans hz₃.symm)
  have hc₁_ge : a ≤ c₁ := by
    by_contra! hlt
    exact absurd (hinc c₁ ⟨lt_of_le_of_lt hr₁.1 hc₁_mem.1, hlt⟩) (by linarith)
  have hc₂_le : c₂ ≤ b := by
    by_contra! hlt
    exact absurd (hdec c₂ ⟨hlt, lt_of_lt_of_le hc₂_mem.2 hr₃.2⟩) (by linarith)
  have hc_lt : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hanti : StrictAntiOn (deriv f) (Set.Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hdf.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; exact hccv x hx
  have hgt_deriv : deriv f c₂ < deriv f c₁ :=
    hanti ⟨hc₁_ge, (hc_lt.trans_le hc₂_le).le⟩ ⟨hc₁_ge.trans hc_lt.le, hc₂_le⟩ hc_lt
  linarith

end Papers.arxiv_2203_05017
