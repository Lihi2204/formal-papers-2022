module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.BerndtThetaIdentities
public import Papers.arxiv_2201_01642.ModularRelations

/-!
# Executable Polynomial Dissection Engine and Rogers–Ramanujan Parametrization of $\xi$

This module develops executable univariate and bivariate integer polynomial operations (`Poly1`,
`Poly2`, `dissectPoly2`) with evaluation homomorphisms into any commutative ring and a general
$5$-dissection bridge (`dissect_five_poly_mul_eval`) for series in $R(X^5)$ and $R(X^{10})$, and
establishes the rational parametrization `tangXi_eq_rogersRamanujan_quot` of Tang's Hauptmodul
$\xi(X)$ in terms of $R(X)$ and $R(X^2)$.

## Main declarations

* `Poly1`, `Poly2`, `dissectPoly2`, `dissect_five_poly_mul_eval`: executable univariate and
  bivariate integer polynomial operations and $5$-dissection bridge over any commutative ring.
* `tangXi_eq_rogersRamanujan_quot`: rational expression
  $4(R(X)^4 + R(X)^2 R(X^2) - R(X^2)^2) \xi(X) = R(X^2)^2 - R(X)^4$.

## Source correspondence

Supports Section 2 (`\eqref{three-defs}`, `\eqref{Mod-eq-CH}`, lines 211–261) of Dazhao Tang,
*A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions*,
`arXiv:2201.01642v1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

/-! ### Part 1: Executable Univariate and Bivariate Integer Polynomials -/

section PolynomialEngine

/-- Univariate integer polynomials represented as coefficient lists `[a₀, a₁, …]`. -/
abbrev Poly1 := List ℤ

/-- Evaluate a univariate integer polynomial `P` at `x : R`. -/
def Poly1.eval {R : Type*} [CommRing R] (P : Poly1) (x : R) : R :=
  match P with
  | [] => 0
  | a :: as => (a : R) + x * Poly1.eval as x

@[simp] theorem Poly1.eval_nil {R : Type*} [CommRing R] (x : R) :
    Poly1.eval [] x = 0 := rfl

@[simp] theorem Poly1.eval_cons {R : Type*} [CommRing R] (a : ℤ) (as : Poly1) (x : R) :
    Poly1.eval (a :: as) x = (a : R) + x * Poly1.eval as x := rfl

/-- Addition of univariate integer polynomials. -/
def Poly1.add : Poly1 → Poly1 → Poly1
  | [], Q => Q
  | P, [] => P
  | a :: as, b :: bs => (a + b) :: Poly1.add as bs

@[simp] theorem Poly1.add_nil_left (Q : Poly1) : Poly1.add [] Q = Q := rfl

@[simp] theorem Poly1.add_nil_right (P : Poly1) : Poly1.add P [] = P := by
  cases P <;> rfl

@[simp] theorem Poly1.add_cons_cons (a b : ℤ) (as bs : Poly1) :
    Poly1.add (a :: as) (b :: bs) = (a + b) :: Poly1.add as bs := rfl

/-- Multiplication of univariate integer polynomials. -/
def Poly1.mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: as, Q => Poly1.add (Q.map (a * ·)) (0 :: Poly1.mul as Q)

@[simp] theorem Poly1.mul_nil (Q : Poly1) : Poly1.mul [] Q = [] := rfl

@[simp] theorem Poly1.mul_cons (a : ℤ) (as Q : Poly1) :
    Poly1.mul (a :: as) Q = Poly1.add (Q.map (a * ·)) (0 :: Poly1.mul as Q) := rfl

/-- Power of a univariate integer polynomial. -/
def Poly1.pow (P : Poly1) : ℕ → Poly1
  | 0 => [1]
  | n + 1 => Poly1.mul P (Poly1.pow P n)

@[simp] theorem Poly1.pow_zero (P : Poly1) : Poly1.pow P 0 = [1] := rfl

@[simp] theorem Poly1.pow_succ (P : Poly1) (n : ℕ) :
    Poly1.pow P (n + 1) = Poly1.mul P (Poly1.pow P n) := rfl

@[simp] theorem Poly1.eval_add {R : Type*} [CommRing R] (P Q : Poly1) (x : R) :
    Poly1.eval (Poly1.add P Q) x = Poly1.eval P x + Poly1.eval Q x := by
  induction P generalizing Q with
  | nil => cases Q <;> simp
  | cons a as ih =>
    cases Q with
    | nil => simp
    | cons b bs => simp [ih]; ring

private lemma Poly1.eval_map_mul {R : Type*} [CommRing R] (a : ℤ) (Q : Poly1) (x : R) :
    Poly1.eval (Q.map (a * ·)) x = (a : R) * Poly1.eval Q x := by
  induction Q with
  | nil => simp
  | cons b bs ih => simp [ih]; ring

@[simp] theorem Poly1.eval_mul {R : Type*} [CommRing R] (P Q : Poly1) (x : R) :
    Poly1.eval (Poly1.mul P Q) x = Poly1.eval P x * Poly1.eval Q x := by
  induction P with
  | nil => simp
  | cons a as ih =>
    simp only [Poly1.mul_cons, Poly1.eval_add, Poly1.eval_map_mul, Poly1.eval_cons, ih]
    ring

@[simp] theorem Poly1.eval_pow {R : Type*} [CommRing R] (P : Poly1) (n : ℕ) (x : R) :
    Poly1.eval (Poly1.pow P n) x = Poly1.eval P x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, pow_succ']

theorem Poly1.eval_eq_sum {R : Type*} [CommRing R] (P : Poly1) (x : R) :
    Poly1.eval P x = ∑ i ∈ Finset.range P.length, (P.getD i 0 : R) * x ^ i := by
  induction P with
  | nil => simp
  | cons a as ih =>
    rw [Poly1.eval_cons, ih, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_succ']
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · ring

/-- Bivariate integer polynomials in `(u, v)` represented as lists of univariate `v`-polynomials. -/
abbrev Poly2 := List Poly1

/-- Evaluate a bivariate integer polynomial `P` at `(u, v) : R × R`. -/
def Poly2.eval {R : Type*} [CommRing R] (P : Poly2) (u v : R) : R :=
  match P with
  | [] => 0
  | p :: ps => Poly1.eval p v + u * Poly2.eval ps u v

@[simp] theorem Poly2.eval_nil {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval [] u v = 0 := rfl

@[simp] theorem Poly2.eval_cons {R : Type*} [CommRing R] (p : Poly1) (ps : Poly2) (u v : R) :
    Poly2.eval (p :: ps) u v = Poly1.eval p v + u * Poly2.eval ps u v := rfl

/-- Addition of bivariate integer polynomials. -/
def Poly2.add : Poly2 → Poly2 → Poly2
  | [], Q => Q
  | P, [] => P
  | p :: ps, q :: qs => Poly1.add p q :: Poly2.add ps qs

@[simp] theorem Poly2.add_nil_left (Q : Poly2) : Poly2.add [] Q = Q := rfl

@[simp] theorem Poly2.add_nil_right (P : Poly2) : Poly2.add P [] = P := by
  cases P <;> rfl

@[simp] theorem Poly2.add_cons_cons (p q : Poly1) (ps qs : Poly2) :
    Poly2.add (p :: ps) (q :: qs) = Poly1.add p q :: Poly2.add ps qs := rfl

/-- Negation of bivariate integer polynomials. -/
def Poly2.neg (P : Poly2) : Poly2 :=
  P.map (fun p ↦ p.map (-·))

@[simp] theorem Poly2.neg_nil : Poly2.neg [] = [] := rfl

@[simp] theorem Poly2.neg_cons (p : Poly1) (ps : Poly2) :
    Poly2.neg (p :: ps) = p.map (-·) :: Poly2.neg ps := rfl

/-- Subtraction of bivariate integer polynomials. -/
def Poly2.sub (P Q : Poly2) : Poly2 :=
  Poly2.add P (Poly2.neg Q)

theorem Poly2.sub_def (P Q : Poly2) : Poly2.sub P Q = Poly2.add P (Poly2.neg Q) := rfl

/-- Scalar multiplication of bivariate integer polynomials. -/
def Poly2.smul (c : ℤ) (P : Poly2) : Poly2 :=
  if c = 0 then [] else P.map (fun p ↦ p.map (c * ·))

theorem Poly2.smul_def (c : ℤ) (P : Poly2) :
    Poly2.smul c P = if c = 0 then [] else P.map (fun p ↦ p.map (c * ·)) := rfl

/-- Multiplication of bivariate integer polynomials. -/
def Poly2.mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | p :: ps, Q => Poly2.add (Q.map (Poly1.mul p)) ([] :: Poly2.mul ps Q)

@[simp] theorem Poly2.mul_nil (Q : Poly2) : Poly2.mul [] Q = [] := rfl

@[simp] theorem Poly2.mul_cons (p : Poly1) (ps Q : Poly2) :
    Poly2.mul (p :: ps) Q = Poly2.add (Q.map (Poly1.mul p)) ([] :: Poly2.mul ps Q) := rfl

/-- Power of a bivariate integer polynomial. -/
def Poly2.pow (P : Poly2) : ℕ → Poly2
  | 0 => [[1]]
  | n + 1 => Poly2.mul P (Poly2.pow P n)

@[simp] theorem Poly2.pow_zero (P : Poly2) : Poly2.pow P 0 = [[1]] := rfl

@[simp] theorem Poly2.pow_succ (P : Poly2) (n : ℕ) :
    Poly2.pow P (n + 1) = Poly2.mul P (Poly2.pow P n) := rfl

/-- Strip trailing zero coefficients from a univariate polynomial. -/
def Poly1.trim : Poly1 → Poly1
  | [] => []
  | a :: as =>
    let ts := Poly1.trim as
    if ts.isEmpty && a == 0 then [] else a :: ts

/-- Strip trailing zero rows/columns from a bivariate polynomial. -/
def Poly2.trim : Poly2 → Poly2
  | [] => []
  | p :: ps =>
    let tp := Poly1.trim p
    let tps := Poly2.trim ps
    if tps.isEmpty && tp.isEmpty then [] else tp :: tps

@[simp] theorem Poly1.eval_trim {R : Type*} [CommRing R] (P : Poly1) (x : R) :
    Poly1.eval (Poly1.trim P) x = Poly1.eval P x := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    dsimp [Poly1.trim]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨h1, rfl⟩
      simp only [Poly1.eval_nil, ← ih, h1, Int.cast_zero, mul_zero, add_zero]
    · simp [ih]

@[simp] theorem Poly2.eval_trim {R : Type*} [CommRing R] (P : Poly2) (u v : R) :
    Poly2.eval (Poly2.trim P) u v = Poly2.eval P u v := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    dsimp [Poly2.trim]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [← Poly1.eval_trim, h.2, Poly1.eval_nil, ← ih, h.1, Poly2.eval_nil, mul_zero, add_zero]
    · simp [ih]

@[simp] theorem Poly2.eval_add {R : Type*} [CommRing R] (P Q : Poly2) (u v : R) :
    Poly2.eval (Poly2.add P Q) u v = Poly2.eval P u v + Poly2.eval Q u v := by
  induction P generalizing Q with
  | nil => cases Q <;> simp [Poly2.add]
  | cons p ps ih =>
    cases Q with
    | nil => simp [Poly2.add]
    | cons q qs => simp [Poly2.add, ih]; ring

@[simp] theorem Poly2.eval_neg {R : Type*} [CommRing R] (P : Poly2) (u v : R) :
    Poly2.eval (Poly2.neg P) u v = -Poly2.eval P u v := by
  induction P with
  | nil => simp [Poly2.neg]
  | cons p ps ih =>
    have hp : Poly1.eval (p.map (-·)) v = -Poly1.eval p v := by
      induction p with
      | nil => simp
      | cons a as iha => simp [iha]; ring
    rw [Poly2.neg, List.map_cons, Poly2.eval_cons, hp, ← Poly2.neg, ih, Poly2.eval_cons]; ring

@[simp] theorem Poly2.eval_sub {R : Type*} [CommRing R] (P Q : Poly2) (u v : R) :
    Poly2.eval (Poly2.sub P Q) u v = Poly2.eval P u v - Poly2.eval Q u v := by
  simp [Poly2.sub, sub_eq_add_neg]

@[simp] theorem Poly2.eval_smul {R : Type*} [CommRing R] (c : ℤ) (P : Poly2) (u v : R) :
    Poly2.eval (Poly2.smul c P) u v = (c : R) * Poly2.eval P u v := by
  dsimp [Poly2.smul]; split_ifs with hc
  · subst hc; simp
  · induction P with
    | nil => simp
    | cons p ps ih => simp [Poly1.eval_map_mul, ih]; ring

private lemma Poly2.eval_map_mul {R : Type*} [CommRing R] (p : Poly1) (Q : Poly2) (u v : R) :
    Poly2.eval (Q.map (Poly1.mul p)) u v = Poly1.eval p v * Poly2.eval Q u v := by
  induction Q with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, Poly2.eval_cons, Poly1.eval_mul]
    rw [ih]; ring

@[simp] theorem Poly2.eval_mul {R : Type*} [CommRing R] (P Q : Poly2) (u v : R) :
    Poly2.eval (Poly2.mul P Q) u v = Poly2.eval P u v * Poly2.eval Q u v := by
  induction P with
  | nil => simp [Poly2.mul]
  | cons p ps ih =>
    simp only [Poly2.mul, Poly2.eval_add, Poly2.eval_map_mul, Poly2.eval_cons, Poly1.eval_nil,
      zero_add]
    rw [ih]; ring

@[simp] theorem Poly2.eval_pow {R : Type*} [CommRing R] (P : Poly2) (n : ℕ) (u v : R) :
    Poly2.eval (Poly2.pow P n) u v = Poly2.eval P u v ^ n := by
  induction n with
  | zero => simp [Poly2.pow]
  | succ n ih => rw [Poly2.pow, Poly2.eval_mul, ih, pow_succ']

/-- Monomial `c * u^i * v^j` as a `Poly2`. -/
def Poly2.monomial (i j : ℕ) (c : ℤ) : Poly2 :=
  List.replicate i [] ++ [List.replicate j 0 ++ [c]]

theorem Poly2.monomial_def (i j : ℕ) (c : ℤ) :
    Poly2.monomial i j c = List.replicate i [] ++ [List.replicate j 0 ++ [c]] := rfl

theorem Poly2.eval_monomial {R : Type*} [CommRing R] (i j : ℕ) (c : ℤ) (u v : R) :
    Poly2.eval (Poly2.monomial i j c) u v = (c : R) * u ^ i * v ^ j := by
  have hv : Poly1.eval (List.replicate j 0 ++ [c]) v = (c : R) * v ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ, List.cons_append, Poly1.eval_cons, ih, Int.cast_zero,
        zero_add, pow_succ']
      ring
  induction i with
  | zero => simpa [Poly2.monomial] using hv
  | succ i ih =>
    rw [Poly2.monomial, List.replicate_succ, List.cons_append]
    change Poly2.eval ([] :: Poly2.monomial i j c) u v = _
    rw [Poly2.eval_cons, ih, Poly1.eval_nil, zero_add]
    ring

/-- Polynomial `Q₁(t) = 1 + t + 2t² + 3t³ + 5t⁴ - 3t⁵ + 2t⁶ - t⁷ + t⁸` from `invPentagonalPoly`. -/
def q1Poly1 : Poly1 := [1, 1, 2, 3, 5, -3, 2, -1, 1]

/-- Polynomial `P₂(s) = 1 - s - s²` from the $5$-dissection of $E(X^2)$. -/
def p2Poly1 : Poly1 := [1, -1, -1]

/-- `NX = v - u^2`. -/
def pNX : Poly2 := [[0, 1], [], [-1]]

/-- `VP = v + u^2`. -/
def pVP : Poly2 := [[0, 1], [], [1]]

/-- `DX = u * v^2 * (v + u^2)`. -/
def pDX : Poly2 := [[], [0, 0, 0, 1], [], [0, 0, 1]]

/-- `NA1 = v^4 * VP^2 - 11 * u^4 * NX * v^2 * VP - u^8 * NX^2`. -/
def pNA1 : Poly2 :=
  Poly2.sub
    (Poly2.sub (Poly2.mul (Poly2.pow [[0, 1]] 4) (Poly2.pow pVP 2))
      (Poly2.smul 11 (Poly2.mul (Poly2.mul (Poly2.pow [[], [1]] 4) pNX)
        (Poly2.mul (Poly2.pow [[0, 1]] 2) pVP))))
    (Poly2.mul (Poly2.pow [[], [1]] 8) (Poly2.pow pNX 2))

/-- `NA2 = u^4 * VP^4 - 11 * NX^2 * v * u^2 * VP^2 - NX^4 * v^2`. -/
def pNA2 : Poly2 :=
  Poly2.sub
    (Poly2.sub (Poly2.mul (Poly2.pow [[], [1]] 4) (Poly2.pow pVP 4))
      (Poly2.smul 11 (Poly2.mul (Poly2.mul (Poly2.pow pNX 2) [[0, 1]])
        (Poly2.mul (Poly2.pow [[], [1]] 2) (Poly2.pow pVP 2)))))
    (Poly2.mul (Poly2.pow pNX 4) (Poly2.pow [[0, 1]] 2))

/-- `Nxi = v^2 - u^4`. -/
def pNxi : Poly2 := [[0, 0, 1], [], [], [], [-1]]

/-- `Dxi = 4 * (u^4 + u^2 * v - v^2)`. -/
def pDxi : Poly2 := [[0, 0, -4], [], [0, 4], [], [4]]

/-- `N15 = v^2 + 4 * u^2 * v - u^4`. -/
def pN15 : Poly2 := [[0, 0, 1], [], [0, 4], [], [-1]]

/-- `N14 = Dxi + 4 * Nxi`. -/
def pN14 : Poly2 := Poly2.add pDxi (Poly2.smul 4 pNxi)

@[simp] theorem eval_q1Poly1 {R : Type*} [CommRing R] (x : R) :
    Poly1.eval q1Poly1 x = 1 + x + 2 * x ^ 2 + 3 * x ^ 3 + 5 * x ^ 4 -
      3 * x ^ 5 + 2 * x ^ 6 - x ^ 7 + x ^ 8 := by
  dsimp only [q1Poly1, Poly1.eval]; ring

@[simp] theorem eval_p2Poly1 {R : Type*} [CommRing R] (x : R) :
    Poly1.eval p2Poly1 x = 1 - x - x ^ 2 := by
  dsimp only [p2Poly1, Poly1.eval]; ring

@[simp] theorem eval_pNX {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pNX u v = v - u ^ 2 := by
  dsimp only [pNX, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pVP {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pVP u v = v + u ^ 2 := by
  dsimp only [pVP, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pDX {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pDX u v = u * v ^ 2 * (v + u ^ 2) := by
  dsimp only [pDX, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pNA1 {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pNA1 u v = v ^ 4 * (v + u ^ 2) ^ 2 -
      11 * u ^ 4 * (v - u ^ 2) * v ^ 2 * (v + u ^ 2) - u ^ 8 * (v - u ^ 2) ^ 2 := by
  simp only [pNA1, Poly2.eval_sub, Poly2.eval_mul, Poly2.eval_pow, Poly2.eval_smul,
    eval_pVP, eval_pNX, Poly2.eval_cons, Poly2.eval_nil, Poly1.eval_cons, Poly1.eval_nil,
    Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  ring

@[simp] theorem eval_pNA2 {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pNA2 u v = u ^ 4 * (v + u ^ 2) ^ 4 -
      11 * (v - u ^ 2) ^ 2 * v * u ^ 2 * (v + u ^ 2) ^ 2 - (v - u ^ 2) ^ 4 * v ^ 2 := by
  simp only [pNA2, Poly2.eval_sub, Poly2.eval_mul, Poly2.eval_pow, Poly2.eval_smul,
    eval_pVP, eval_pNX, Poly2.eval_cons, Poly2.eval_nil, Poly1.eval_cons, Poly1.eval_nil,
    Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  ring

@[simp] theorem eval_pNxi {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pNxi u v = v ^ 2 - u ^ 4 := by
  dsimp only [pNxi, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pDxi {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pDxi u v = 4 * (u ^ 4 + u ^ 2 * v - v ^ 2) := by
  dsimp only [pDxi, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pN15 {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pN15 u v = v ^ 2 + 4 * u ^ 2 * v - u ^ 4 := by
  dsimp only [pN15, Poly2.eval, Poly1.eval]; ring

@[simp] theorem eval_pN14 {R : Type*} [CommRing R] (u v : R) :
    Poly2.eval pN14 u v = Poly2.eval pDxi u v + 4 * Poly2.eval pNxi u v := by
  dsimp only [pN14]; simp

/-- Slice of `(u, v)`-monomials with `m + i + 2 * j = 5 * q + r`. -/
def dissectSlice2 (m r : ℕ) (P Q : Poly1) (q : ℕ) : Poly2 :=
  let d := 5 * q + r
  (List.range P.length).foldl (fun accI i ↦
    let ci := P.getD i 0
    if ci == 0 then accI else
      (List.range Q.length).foldl (fun accJ j ↦
        let cj := Q.getD j 0
        if cj == 0 || m + i + 2 * j != d then accJ else
          Poly2.add accJ (Poly2.monomial i j (ci * cj))) accI) []

theorem dissectSlice2_def (m r : ℕ) (P Q : Poly1) (q : ℕ) :
    dissectSlice2 m r P Q q =
      (List.range P.length).foldl (fun accI i ↦
        let ci := P.getD i 0
        if ci == 0 then accI else
          (List.range Q.length).foldl (fun accJ j ↦
            let cj := Q.getD j 0
            if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
              Poly2.add accJ (Poly2.monomial i j (ci * cj))) accI) [] := rfl

/-- Maximum $q$-index in `dissectPoly2 m r P Q`. -/
def dissectMaxR (m : ℕ) (P Q : Poly1) : ℕ :=
  (m + P.length + 2 * Q.length) / 5

theorem dissectMaxR_def (m : ℕ) (P Q : Poly1) :
    dissectMaxR m P Q = (m + P.length + 2 * Q.length) / 5 := rfl

/-- Given `Poly1`s `P`, `Q` and residue `r < 5`, assemble the cleared `Poly2` for
`DX^maxR * dissect 5 r (X^m * P(X u) * Q(X^2 v))`. -/
def dissectPoly2 (m r : ℕ) (P Q : Poly1) : Poly2 :=
  let maxR := dissectMaxR m P Q
  (List.range (maxR + 1)).foldl (fun acc q ↦
    Poly2.add acc (Poly2.mul (dissectSlice2 m r P Q q)
      (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (maxR - q))))) []

theorem dissectPoly2_def (m r : ℕ) (P Q : Poly1) :
    dissectPoly2 m r P Q =
      (List.range (dissectMaxR m P Q + 1)).foldl (fun acc q ↦
        Poly2.add acc (Poly2.mul (dissectSlice2 m r P Q q)
          (Poly2.mul (Poly2.pow pNX q) (Poly2.pow pDX (dissectMaxR m P Q - q))))) [] := rfl

private lemma Poly2.add_nil (P : Poly2) : Poly2.add P [] = P := by
  cases P <;> simp [Poly2.add]

private lemma Poly2.add_assoc (P Q R : Poly2) :
    Poly2.add (Poly2.add P Q) R = Poly2.add P (Poly2.add Q R) := by
  induction P generalizing Q R with
  | nil => simp [Poly2.add]
  | cons p ps ih =>
    cases Q with
    | nil => simp [Poly2.add]
    | cons q qs =>
      cases R with
      | nil => simp [Poly2.add]
      | cons r rs =>
        simp only [Poly2.add, ih, List.cons.injEq, and_true]
        induction p generalizing q r with
        | nil => cases q <;> simp [Poly1.add]
        | cons a as iha =>
          cases q with
          | nil => simp [Poly1.add]
          | cons b bs =>
            cases r with
            | nil => simp [Poly1.add]
            | cons c cs => simp [Poly1.add, iha]; ring

theorem Poly2.eval_foldl_range {R : Type*} [CommRing R] (u v : R) (f : ℕ → Poly2) (n : ℕ) :
    ∀ init : Poly2,
      Poly2.eval ((List.range n).foldl (fun acc k ↦ Poly2.add acc (f k)) init) u v =
        Poly2.eval init u v + ∑ k ∈ Finset.range n, Poly2.eval (f k) u v := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Poly2.eval_add, Finset.sum_range_succ]
    rw [ih, _root_.add_assoc]

theorem eval_dissectSlice2 {R : Type*} [CommRing R] (m r : ℕ) (P Q : Poly1) (q : ℕ)
    (u v : R) :
    Poly2.eval (dissectSlice2 m r P Q q) u v =
      ∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
        if m + i + 2 * j = 5 * q + r then
          ((P.getD i 0 * Q.getD j 0 : ℤ) : R) * u ^ i * v ^ j
        else 0 := by
  dsimp only [dissectSlice2]
  have hinner : ∀ i : ℕ,
      Poly2.eval ((List.range Q.length).foldl (fun accJ j ↦
        let cj := Q.getD j 0
        if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
          Poly2.add accJ (Poly2.monomial i j (P.getD i 0 * cj))) []) u v =
      ∑ j ∈ Finset.range Q.length,
        if m + i + 2 * j = 5 * q + r then
          ((P.getD i 0 * Q.getD j 0 : ℤ) : R) * u ^ i * v ^ j
        else 0 := by
    intro i
    have h1 := Poly2.eval_foldl_range u v (fun j ↦
      let cj := Q.getD j 0
      if cj == 0 || m + i + 2 * j != 5 * q + r then [] else
        Poly2.monomial i j (P.getD i 0 * cj)) Q.length []
    have hstep : (List.range Q.length).foldl (fun accJ j ↦
        let cj := Q.getD j 0
        if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
          Poly2.add accJ (Poly2.monomial i j (P.getD i 0 * cj))) [] =
        (List.range Q.length).foldl (fun accJ j ↦
          Poly2.add accJ (let cj := Q.getD j 0
            if cj == 0 || m + i + 2 * j != 5 * q + r then [] else
              Poly2.monomial i j (P.getD i 0 * cj))) [] := by
      congr 1; funext accJ j
      by_cases h : (Q.getD j 0 == 0 || m + i + 2 * j != 5 * q + r) = true
      · simp only [h, ↓reduceIte, Poly2.add_nil]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [hstep, h1, Poly2.eval_nil, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; split_ifs with hcond hEq
    · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      rcases hcond with hcj | hne
      · simp only [List.getD_eq_getElem?_getD] at hcj
        simp [hcj]
      · exact False.elim (hne hEq)
    · exact Poly2.eval_nil u v
    · exact Poly2.eval_monomial i j (P.getD i 0 * Q.getD j 0) u v
    · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hcond
      exact absurd hcond.2 ‹_›
  have houter := Poly2.eval_foldl_range u v (fun i ↦
    let ci := P.getD i 0
    if ci == 0 then [] else
      (List.range Q.length).foldl (fun accJ j ↦
        let cj := Q.getD j 0
        if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
          Poly2.add accJ (Poly2.monomial i j (ci * cj))) []) P.length []
  have hstep2 : (List.range P.length).foldl (fun accI i ↦
      let ci := P.getD i 0
      if ci == 0 then accI else
        (List.range Q.length).foldl (fun accJ j ↦
          let cj := Q.getD j 0
          if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
            Poly2.add accJ (Poly2.monomial i j (ci * cj))) accI) [] =
      (List.range P.length).foldl (fun accI i ↦
        Poly2.add accI (let ci := P.getD i 0
          if ci == 0 then [] else
            (List.range Q.length).foldl (fun accJ j ↦
              let cj := Q.getD j 0
              if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
                Poly2.add accJ (Poly2.monomial i j (ci * cj))) [])) [] := by
    congr 1; funext accI i
    by_cases hci : (P.getD i 0 == 0) = true
    · simp only [hci, ↓reduceIte, Poly2.add_nil]
    · simp only [hci, Bool.false_eq_true, ↓reduceIte]
      have hfold_shift : ∀ (L : List ℕ) (init : Poly2),
          L.foldl (fun accJ j ↦
            let cj := Q.getD j 0
            if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
              Poly2.add accJ (Poly2.monomial i j (P.getD i 0 * cj))) init =
          Poly2.add init (L.foldl (fun accJ j ↦
            let cj := Q.getD j 0
            if cj == 0 || m + i + 2 * j != 5 * q + r then accJ else
              Poly2.add accJ (Poly2.monomial i j (P.getD i 0 * cj))) []) := by
        intro L
        induction L with
        | nil => intro init; simp
        | cons j js ih =>
          intro init
          dsimp only [List.foldl_cons]
          by_cases hcond : (Q.getD j 0 == 0 || m + i + 2 * j != 5 * q + r) = true
          · simp only [hcond, ↓reduceIte]; exact ih init
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Poly2.add]
            rw [ih, ih (Poly2.monomial i j (P.getD i 0 * Q.getD j 0)), Poly2.add_assoc]
      exact hfold_shift (List.range Q.length) accI
  rw [hstep2, houter, Poly2.eval_nil, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; split_ifs with hci
  · simp only [beq_iff_eq, List.getD_eq_getElem?_getD] at hci
    simp [hci]
  · exact hinner i

private lemma dissect_five_sum_mp {R : Type*} [CommRing R] (r : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → R⟦X⟧) :
    dissect 5 r (∑ i ∈ s, f i) = ∑ i ∈ s, dissect 5 r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dissect_add, ih]

private lemma dissect_five_X_pow_mul_expand_gen {R : Type*} [CommRing R] (r k : ℕ) (hr : r < 5)
    (g : R⟦X⟧) :
    dissect 5 r (X ^ k * expand 5 (NeZero.ne 5) g) =
      if k ≡ r [MOD 5] then g * X ^ (k / 5) else 0 := by
  have hk_lt : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hk_eq : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
  ext d
  rw [coeff_dissect, coeff_X_pow_mul']
  split_ifs with hle hmod hmod
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
    have hdvd : 5 ∣ 5 * d + r - k := ⟨d - k / 5, by omega⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, coeff_expand_mul, mul_comm g, coeff_X_pow_mul']
    have hq_ge : k / 5 ≤ d := by omega
    rw [ite_eq_left hq_ge]
    have hq_eq : q = d - k / 5 := by omega
    rw [hq_eq]
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
    have hndvd : ¬ (5 ∣ 5 * d + r - k) := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ hndvd, map_zero]
  · rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
    have hnot_le : ¬ (k / 5 ≤ d) := by omega
    rw [coeff_mul_X_pow', ite_eq_right hnot_le]
  · rfl

theorem dissect_five_poly_mul_eval {R : Type*} [CommRing R] (m r : ℕ) (hr : r < 5)
    (P Q : Poly1) (u v : R⟦X⟧)
    (hu : u ∈ Set.range (expand 5 (NeZero.ne 5)))
    (hv : v ∈ Set.range (expand 5 (NeZero.ne 5)))
    (hX5 : Poly2.eval pDX u v * (X : R⟦X⟧) ^ 5 = Poly2.eval pNX u v) :
    Poly2.eval pDX u v ^ dissectMaxR m P Q *
        expand 5 (NeZero.ne 5)
          (dissect 5 r ((X : R⟦X⟧) ^ m * Poly1.eval P (X * u) * Poly1.eval Q (X ^ 2 * v))) =
      Poly2.eval (dissectPoly2 m r P Q) u v := by
  rcases hu with ⟨u0, rfl⟩
  rcases hv with ⟨v0, rfl⟩
  set U := expand 5 (NeZero.ne 5) u0
  set V := expand 5 (NeZero.ne 5) v0
  have hterm : ∀ i j : ℕ,
      dissect 5 r ((X : R⟦X⟧) ^ m * ((P.getD i 0 : R⟦X⟧) * (X * U) ^ i) *
        ((Q.getD j 0 : R⟦X⟧) * (X ^ 2 * V) ^ j)) =
      if m + i + 2 * j ≡ r [MOD 5] then
        ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j *
          (X : R⟦X⟧) ^ ((m + i + 2 * j) / 5)
      else 0 := by
    intro i j
    have hrew : (X : R⟦X⟧) ^ m * ((P.getD i 0 : R⟦X⟧) * (X * U) ^ i) *
        ((Q.getD j 0 : R⟦X⟧) * (X ^ 2 * V) ^ j) =
        expand 5 (NeZero.ne 5) (((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j) *
          (X : R⟦X⟧) ^ (m + i + 2 * j) := by
      simp only [map_mul, map_pow, Int.cast_mul, map_intCast]
      rw [mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
      ring
    rw [hrew, mul_comm, dissect_five_X_pow_mul_expand_gen r (m + i + 2 * j) hr]
  have hexp_sum : dissect 5 r ((X : R⟦X⟧) ^ m * Poly1.eval P (X * U) * Poly1.eval Q (X ^ 2 * V)) =
      ∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
        ∑ q ∈ Finset.range (dissectMaxR m P Q + 1),
          (if m + i + 2 * j = 5 * q + r then
            ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
          else 0) * (X : R⟦X⟧) ^ q := by
    have hP : Poly1.eval P (X * U) =
        ∑ i ∈ Finset.range P.length, (P.getD i 0 : R⟦X⟧) * (X * U) ^ i :=
      Poly1.eval_eq_sum P (X * U)
    have hQ : Poly1.eval Q (X ^ 2 * V) =
        ∑ j ∈ Finset.range Q.length, (Q.getD j 0 : R⟦X⟧) * (X ^ 2 * V) ^ j :=
      Poly1.eval_eq_sum Q (X ^ 2 * V)
    rw [hP, hQ, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, dissect_five_sum_mp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dissect_five_sum_mp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hterm i j]
    rw [Finset.mem_range] at hi hj
    split_ifs with hmod
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
      have hq_lt : (m + i + 2 * j) / 5 ∈ Finset.range (dissectMaxR m P Q + 1) := by
        rw [Finset.mem_range, dissectMaxR]; omega
      rw [Finset.sum_eq_single ((m + i + 2 * j) / 5)]
      · have heq : m + i + 2 * j = 5 * ((m + i + 2 * j) / 5) + r := by omega
        rw [ite_eq_left heq]
      · intro q _ hne
        have hneq : m + i + 2 * j ≠ 5 * q + r := by omega
        rw [ite_eq_right hneq, zero_mul]
      · intro hmem; exact False.elim (hmem hq_lt)
    · symm; refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hneq : m + i + 2 * j ≠ 5 * q + r := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod; omega
      rw [ite_eq_right hneq, zero_mul]
  have hexp_sum'' : dissect 5 r ((X : R⟦X⟧) ^ m * Poly1.eval P (X * U) * Poly1.eval Q (X ^ 2 * V)) =
      ∑ q ∈ Finset.range (dissectMaxR m P Q + 1),
        (∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
          if m + i + 2 * j = 5 * q + r then
            ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
          else 0) * (X : R⟦X⟧) ^ q := by
    rw [hexp_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap1 :
        ∑ j ∈ Finset.range Q.length, ∑ i ∈ Finset.range P.length,
          ∑ q ∈ Finset.range (dissectMaxR m P Q + 1),
            (if m + i + 2 * j = 5 * q + r then
              ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
            else 0) * (X : R⟦X⟧) ^ q =
        ∑ q ∈ Finset.range (dissectMaxR m P Q + 1),
          ∑ j ∈ Finset.range Q.length, ∑ i ∈ Finset.range P.length,
            (if m + i + 2 * j = 5 * q + r then
              ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
            else 0) * (X : R⟦X⟧) ^ q := by
      have h1 : ∀ j ∈ Finset.range Q.length,
          ∑ i ∈ Finset.range P.length, ∑ q ∈ Finset.range (dissectMaxR m P Q + 1),
            (if m + i + 2 * j = 5 * q + r then
              ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
            else 0) * (X : R⟦X⟧) ^ q =
          ∑ q ∈ Finset.range (dissectMaxR m P Q + 1), ∑ i ∈ Finset.range P.length,
            (if m + i + 2 * j = 5 * q + r then
              ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
            else 0) * (X : R⟦X⟧) ^ q :=
        fun j _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp_sum'', map_sum, Finset.mul_sum]
  dsimp only [dissectPoly2]
  rw [Poly2.eval_foldl_range, Poly2.eval_nil, zero_add]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range] at hq
  rw [Poly2.eval_mul, Poly2.eval_mul, Poly2.eval_pow, Poly2.eval_pow, eval_dissectSlice2]
  have hexp_slice : expand 5 (NeZero.ne 5)
      ((∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
          if m + i + 2 * j = 5 * q + r then
            ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * u0 ^ i * v0 ^ j
          else 0) * (X : R⟦X⟧) ^ q) =
      (∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
        if m + i + 2 * j = 5 * q + r then
          ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * U ^ i * V ^ j
        else 0) * ((X : R⟦X⟧) ^ 5) ^ q := by
    rw [map_mul, map_sum, map_pow, expand_X]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [map_mul, map_mul, map_intCast, map_pow, map_pow]
    · simp
  rw [hexp_slice]
  have hpow_eq : Poly2.eval pDX U V ^ dissectMaxR m P Q * ((X : R⟦X⟧) ^ 5) ^ q =
      Poly2.eval pNX U V ^ q * Poly2.eval pDX U V ^ (dissectMaxR m P Q - q) := by
    have hsplit_pow : Poly2.eval pDX U V ^ dissectMaxR m P Q =
        Poly2.eval pDX U V ^ (dissectMaxR m P Q - q) * Poly2.eval pDX U V ^ q := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit_pow, mul_assoc, ← mul_pow, hX5, mul_comm]
  calc Poly2.eval pDX U V ^ dissectMaxR m P Q *
        ((∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
          if m + i + 2 * j = 5 * q + r then
            ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * U ^ i * V ^ j
          else 0) * ((X : R⟦X⟧) ^ 5) ^ q)
      = (∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
          if m + i + 2 * j = 5 * q + r then
            ((P.getD i 0 * Q.getD j 0 : ℤ) : R⟦X⟧) * U ^ i * V ^ j
          else 0) * (Poly2.eval pDX U V ^ dissectMaxR m P Q * ((X : R⟦X⟧) ^ 5) ^ q) := by ring
    _ = _ := by rw [hpow_eq]

end PolynomialEngine

/-! ### Part 2: Rogers–Ramanujan Rational Parametrization of $\xi(X)$ -/

section RogersRamanujanXi

private lemma tangXi_quad_equations_rat :
    let r := rogersRamanujan ℚ
    let s := expand 2 (NeZero.ne 2) r
    let E1 := pentagonalSeries ℚ
    let E2 := expand 2 (NeZero.ne 2) E1
    let E5 := expand 5 (NeZero.ne 5) E1
    let E10 := expand 10 (NeZero.ne 10) E1
    let txi : ℚ⟦X⟧ := E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5
    let A1 : ℚ⟦X⟧ := Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5
    let A2 : ℚ⟦X⟧ := Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5
    ((16 * A1 * X ^ 2 - 4 * A2 * X) * txi ^ 2 +
        (8 * A1 * X - A2 + 25 * X ^ 2) * txi + (A1 + 5 * X) = 0) ∧
    ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * txi ^ 2 +
        (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * txi +
        (-4 * A2 * X + 16 * A1 * X ^ 2) = 0) := by
  let : TopologicalSpace ℚ := ⊥
  have : DiscreteTopology ℚ := ⟨rfl⟩
  set r := rogersRamanujan ℚ
  set s := expand 2 (NeZero.ne 2) r
  set E1 := pentagonalSeries ℚ
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set txi : ℚ⟦X⟧ := E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5
  have hxi : tangXi ℚ = X * txi := by
    rw [tangXi_def]; dsimp only [E1, E2, E5, E10, txi]; ring
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries ℚ
  have huE2 : IsUnit E2 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 2)
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 5)
  have huE10 : IsUnit E10 := isUnit_expand_pentagonalSeries ℚ (NeZero.ne 10)
  have hu_txi : IsUnit txi := by
    dsimp only [txi]
    exact ((huE2.mul (huE10.pow 3)).mul ((isUnit_ringInverse.mpr huE1).pow 3)).mul
      (isUnit_ringInverse.mpr huE5)
  have hur : IsUnit r := isUnit_rogersRamanujan ℚ
  have hus : IsUnit s := (expand 2 (NeZero.ne 2)).isUnit_map hur
  have h14 := one_add_four_mul_tangXi ℚ
  have h15 := one_add_five_mul_tangXi ℚ
  rw [hxi] at h14 h15
  change 1 + 4 * (X * txi) = E2 ^ 2 * E5 ^ 4 * Ring.inverse (E1 ^ 4 * E10 ^ 2) at h14
  change 1 + 5 * (X * txi) = E2 ^ 5 * E5 * Ring.inverse (E1 ^ 5 * E10) at h15
  have hu4 : IsUnit (E1 ^ 4 * E10 ^ 2) := (huE1.pow 4).mul (huE10.pow 2)
  have hu5 : IsUnit (E1 ^ 5 * E10) := (huE1.pow 5).mul huE10
  have h14c : (1 + 4 * (X * txi)) * (E1 ^ 4 * E10 ^ 2) = E2 ^ 2 * E5 ^ 4 := by
    rw [h14, mul_assoc, Ring.inverse_mul_cancel _ hu4, mul_one]
  have h15c : (1 + 5 * (X * txi)) * (E1 ^ 5 * E10) = E2 ^ 5 * E5 := by
    rw [h15, mul_assoc, Ring.inverse_mul_cancel _ hu5, mul_one]
  set A1 : ℚ⟦X⟧ := Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5
  set A2 : ℚ⟦X⟧ := Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5
  have hA1_eta : A1 * E5 ^ 6 = E1 ^ 6 := by
    have h := pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six ℚ
    change E1 ^ 6 * Ring.inverse E5 ^ 6 = A1 at h
    calc A1 * E5 ^ 6 = E1 ^ 6 * (Ring.inverse E5 * E5) ^ 6 := by rw [← h]; ring
      _ = E1 ^ 6 := by rw [Ring.inverse_mul_cancel _ huE5, one_pow, mul_one]
  have hA2_eta : A2 * E10 ^ 6 = E2 ^ 6 := by
    have h2 := congrArg (expand 2 (NeZero.ne 2))
      (pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six ℚ)
    have hexp10 : expand 2 (NeZero.ne 2) E5 = E10 := by
      ext d; by_cases h2d : 2 ∣ d
      · obtain ⟨q, rfl⟩ := h2d
        change coeff (2 * q) (expand 2 (NeZero.ne 2) (expand 5 (NeZero.ne 5) E1)) =
          coeff (2 * q) (expand 10 (NeZero.ne 10) E1)
        rw [coeff_expand_mul]
        by_cases h5q : 5 ∣ q
        · obtain ⟨k, rfl⟩ := h5q
          rw [show 2 * (5 * k) = 10 * k by ring, coeff_expand_mul, coeff_expand_mul]
        · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
            coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨k, hk⟩ ↦ h5q ⟨k, by omega⟩]
      · change coeff d (expand 2 (NeZero.ne 2) (expand 5 (NeZero.ne 5) E1)) =
          coeff d (expand 10 (NeZero.ne 10) E1)
        rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
          coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨k, hk⟩ ↦ h2d ⟨5 * k, by omega⟩]
    have hinv5 : expand 2 (NeZero.ne 2) (Ring.inverse E5) = Ring.inverse E10 := by
      refine huE10.mul_left_cancel ?_
      have h1 := congrArg (expand 2 (NeZero.ne 2)) (Ring.mul_inverse_cancel _ huE5)
      rw [map_mul, hexp10, map_one] at h1; rwa [Ring.mul_inverse_cancel _ huE10]
    have hinvs : expand 2 (NeZero.ne 2) (Ring.inverse (rogersRamanujan ℚ)) = Ring.inverse s := by
      refine hus.mul_left_cancel ?_
      have h1 := congrArg (expand 2 (NeZero.ne 2)) (Ring.mul_inverse_cancel _ hur)
      rw [map_mul, map_one] at h1; rwa [Ring.mul_inverse_cancel _ hus]
    have hr2 : expand 2 (NeZero.ne 2) (rogersRamanujan ℚ) = s := rfl
    have hE12 : expand 2 (NeZero.ne 2) E1 = E2 := rfl
    rw [map_mul, map_pow, map_pow, hE12, hinv5, map_sub, map_sub, map_pow, hinvs,
      map_mul, map_ofNat, expand_X, map_mul, map_pow, expand_X, map_pow, hr2,
      ← pow_mul, show 2 * 2 = 4 by decide] at h2
    change E2 ^ 6 * Ring.inverse E10 ^ 6 = A2 at h2
    calc A2 * E10 ^ 6 = E2 ^ 6 * (Ring.inverse E10 * E10) ^ 6 := by rw [← h2]; ring
      _ = E2 ^ 6 := by rw [Ring.inverse_mul_cancel _ huE10, one_pow, mul_one]
  have htxi_c : txi * (E1 ^ 3 * E5) = E2 * E10 ^ 3 := by
    dsimp only [txi]
    calc _ = E2 * E10 ^ 3 * (Ring.inverse E1 * E1) ^ 3 * (Ring.inverse E5 * E5) := by ring
      _ = E2 * E10 ^ 3 := by
          rw [Ring.inverse_mul_cancel _ huE1, Ring.inverse_mul_cancel _ huE5,
            one_pow, mul_one, mul_one]
  have heq2 : A1 * (1 + 4 * X * txi) ^ 2 * txi - (1 + 5 * X * txi) = 0 := by
    have hunit : IsUnit (E1 ^ 11 * E5 ^ 7 * E10 ^ 4) :=
      ((huE1.pow 11).mul (huE5.pow 7)).mul (huE10.pow 4)
    refine hunit.mul_right_cancel ?_
    rw [zero_mul, show (1 + 4 * X * txi : ℚ⟦X⟧) = 1 + 4 * (X * txi) by ring,
      show (1 + 5 * X * txi : ℚ⟦X⟧) = 1 + 5 * (X * txi) by ring]
    calc (A1 * (1 + 4 * (X * txi)) ^ 2 * txi - (1 + 5 * (X * txi))) *
          (E1 ^ 11 * E5 ^ 7 * E10 ^ 4)
        = (A1 * E5 ^ 6) * ((1 + 4 * (X * txi)) * (E1 ^ 4 * E10 ^ 2)) ^ 2 *
            (txi * (E1 ^ 3 * E5)) -
          ((1 + 5 * (X * txi)) * (E1 ^ 5 * E10)) * (E1 ^ 6 * E5 ^ 7 * E10 ^ 3) := by ring
      _ = E1 ^ 6 * (E2 ^ 2 * E5 ^ 4) ^ 2 * (E2 * E10 ^ 3) -
          (E2 ^ 5 * E5) * (E1 ^ 6 * E5 ^ 7 * E10 ^ 3) := by rw [hA1_eta, h14c, h15c, htxi_c]
      _ = 0 := by ring
  have heq3 : A2 * (1 + 4 * X * txi) * txi ^ 2 - (1 + 5 * X * txi) ^ 2 = 0 := by
    have hunit : IsUnit (E1 ^ 10 * E5 ^ 2 * E10 ^ 8) :=
      ((huE1.pow 10).mul (huE5.pow 2)).mul (huE10.pow 8)
    refine hunit.mul_right_cancel ?_
    rw [zero_mul, show (1 + 4 * X * txi : ℚ⟦X⟧) = 1 + 4 * (X * txi) by ring,
      show (1 + 5 * X * txi : ℚ⟦X⟧) = 1 + 5 * (X * txi) by ring]
    calc (A2 * (1 + 4 * (X * txi)) * txi ^ 2 - (1 + 5 * (X * txi)) ^ 2) *
          (E1 ^ 10 * E5 ^ 2 * E10 ^ 8)
        = (A2 * E10 ^ 6) * ((1 + 4 * (X * txi)) * (E1 ^ 4 * E10 ^ 2)) *
            (txi * (E1 ^ 3 * E5)) ^ 2 -
          ((1 + 5 * (X * txi)) * (E1 ^ 5 * E10)) ^ 2 * (E5 ^ 2 * E10 ^ 6) := by ring
      _ = E2 ^ 6 * (E2 ^ 2 * E5 ^ 4) * (E2 * E10 ^ 3) ^ 2 -
          (E2 ^ 5 * E5) ^ 2 * (E5 ^ 2 * E10 ^ 6) := by rw [hA2_eta, h14c, h15c, htxi_c]
      _ = 0 := by ring
  refine ⟨?_, ?_⟩
  · have hq1 : ((16 * A1 * X ^ 2 - 4 * A2 * X) * txi ^ 2 +
        (8 * A1 * X - A2 + 25 * X ^ 2) * txi + (A1 + 5 * X)) * txi = 0 := by
      have hdiff : (A1 * (1 + 4 * X * txi) ^ 2 * txi - (1 + 5 * X * txi)) -
          (A2 * (1 + 4 * X * txi) * txi ^ 2 - (1 + 5 * X * txi) ^ 2) = 0 := by
        rw [heq2, heq3, sub_self]
      convert hdiff using 1; ring
    exact hu_txi.mul_right_cancel (hq1.trans (zero_mul txi).symm)
  · have hcomb : (4 * A2 * X) * (A1 * (1 + 4 * X * txi) ^ 2 * txi - (1 + 5 * X * txi)) -
        (16 * A1 * X ^ 2) * (A2 * (1 + 4 * X * txi) * txi ^ 2 - (1 + 5 * X * txi) ^ 2) = 0 := by
      rw [heq2, heq3]; ring
    convert hcomb using 1; ring

private lemma tangXi_nd_quad_equations_rat :
    let r := rogersRamanujan ℚ
    let s := expand 2 (NeZero.ne 2) r
    let A1 : ℚ⟦X⟧ := Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5
    let A2 : ℚ⟦X⟧ := Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5
    let D : ℚ⟦X⟧ := 4 * (r ^ 4 + r ^ 2 * s - s ^ 2)
    let N : ℚ⟦X⟧ := r * s ^ 2 * (s + r ^ 2) ^ 2
    ((16 * A1 * X ^ 2 - 4 * A2 * X) * N ^ 2 +
        (8 * A1 * X - A2 + 25 * X ^ 2) * N * D + (A1 + 5 * X) * D ^ 2 = 0) ∧
    ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * N ^ 2 +
        (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * N * D +
        (-4 * A2 * X + 16 * A1 * X ^ 2) * D ^ 2 = 0) := by
  let : TopologicalSpace ℚ := ⊥
  have : DiscreteTopology ℚ := ⟨rfl⟩
  set r := rogersRamanujan ℚ
  set s := expand 2 (NeZero.ne 2) r
  have hur : IsUnit r := isUnit_rogersRamanujan ℚ
  have hus : IsUnit s := (expand 2 (NeZero.ne 2)).isUnit_map hur
  have hri : r * Ring.inverse r = 1 := Ring.mul_inverse_cancel _ hur
  have hsi : s * Ring.inverse s = 1 := Ring.mul_inverse_cancel _ hus
  set M : ℚ⟦X⟧ := r * s ^ 2 * (s + r ^ 2)
  have hXM : X * M = s - r ^ 2 := by
    have h := rogersRamanujan_two_sub_sq ℚ
    change s - r ^ 2 = X * r * s ^ 2 * (s + r ^ 2) at h
    dsimp only [M]; linear_combination -h
  set P : ℚ⟦X⟧ := r ^ 4 + r ^ 2 * s - s ^ 2
  set Q : ℚ⟦X⟧ := s ^ 2 + 4 * r ^ 2 * s - r ^ 4
  set S : ℚ⟦X⟧ := s + r ^ 2
  set T : ℚ⟦X⟧ := s - r ^ 2
  set D : ℚ⟦X⟧ := 4 * P
  set N : ℚ⟦X⟧ := r * s ^ 2 * S ^ 2
  have huS : IsUnit S := by
    rw [isUnit_iff_constantCoeff]
    have hcc_r : constantCoeff r = 1 := constantCoeff_rogersRamanujan ℚ
    have hcc_s : constantCoeff s = 1 := by
      dsimp only [s]
      rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl,
        coeff_expand_mul, coeff_zero_eq_constantCoeff_apply]
      exact hcc_r
    dsimp only [S]
    simp only [map_add, map_pow, hcc_r, hcc_s]
    norm_num
  set A1 : ℚ⟦X⟧ := Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5
  set A2 : ℚ⟦X⟧ := Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5
  have hA1_fac : A1 * (r ^ 5 * s ^ 4 * S ^ 2) = P ^ 2 * Q := by
    refine (hur.pow 2).mul_left_cancel ?_
    calc r ^ 2 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2))
        = (Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5) * (r ^ 5 * M ^ 2) := by
            dsimp only [A1, M, S]; ring
      _ = (r * Ring.inverse r) ^ 5 * M ^ 2 - 11 * (X * M) * M * r ^ 5 -
            (X * M) ^ 2 * r ^ 10 := by ring
      _ = r ^ 2 * (P ^ 2 * Q) := by
            rw [hri, hXM]; dsimp only [M, T, P, Q]; ring
  have hA2_fac : A2 * (r ^ 4 * s ^ 5 * S ^ 4) = P * Q ^ 2 := by
    refine (hus.pow 8).mul_left_cancel ?_
    calc s ^ 8 * (A2 * (r ^ 4 * s ^ 5 * S ^ 4))
        = (Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5) * (s ^ 5 * M ^ 4) := by
            dsimp only [A2, M, S]; ring
      _ = (s * Ring.inverse s) ^ 5 * M ^ 4 - 11 * (X * M) ^ 2 * M ^ 2 * s ^ 5 -
            (X * M) ^ 4 * s ^ 10 := by ring
      _ = s ^ 8 * (P * Q ^ 2) := by
            rw [hsi, hXM]; dsimp only [M, T, P, Q]; ring
  refine ⟨?_, ?_⟩
  · have hunit : IsUnit (r ^ 5 * s ^ 5 * S ^ 4) :=
      ((hur.pow 5).mul (hus.pow 5)).mul (huS.pow 4)
    refine hunit.mul_right_cancel ?_
    rw [zero_mul]
    have hpoly1 :
        16 * (P ^ 2 * Q) * s * S ^ 4 * T ^ 2 -
        4 * (P * Q ^ 2) * r ^ 2 * s ^ 2 * S ^ 3 * T +
        8 * (P ^ 2 * Q) * s * S ^ 3 * T * D -
        (P * Q ^ 2) * r ^ 2 * s ^ 2 * S ^ 2 * D +
        25 * r ^ 4 * s ^ 3 * S ^ 4 * T ^ 2 * D +
        (P ^ 2 * Q) * s * S ^ 2 * D ^ 2 +
        5 * r ^ 4 * s ^ 3 * S ^ 3 * T * D ^ 2 = 0 := by
      dsimp only [P, Q, S, T, D]; ring
    calc ((16 * A1 * X ^ 2 - 4 * A2 * X) * N ^ 2 +
            (8 * A1 * X - A2 + 25 * X ^ 2) * N * D + (A1 + 5 * X) * D ^ 2) *
          (r ^ 5 * s ^ 5 * S ^ 4)
        = 16 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * s * S ^ 4 * (X * M) ^ 2 -
          4 * (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) * r ^ 2 * s ^ 2 * S ^ 3 * (X * M) +
          8 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * s * S ^ 3 * (X * M) * D -
          (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) * r ^ 2 * s ^ 2 * S ^ 2 * D +
          25 * r ^ 4 * s ^ 3 * S ^ 4 * (X * M) ^ 2 * D +
          (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * s * S ^ 2 * D ^ 2 +
          5 * r ^ 4 * s ^ 3 * S ^ 3 * (X * M) * D ^ 2 := by
            dsimp only [N, M, S]; ring
      _ = 0 := by rw [hA1_fac, hA2_fac, hXM]; exact hpoly1
  · have hunit : IsUnit (r ^ 9 * s ^ 9 * S ^ 8) :=
      ((hur.pow 9).mul (hus.pow 9)).mul (huS.pow 8)
    refine hunit.mul_right_cancel ?_
    rw [zero_mul]
    have hpoly2 :
        16 * (P ^ 2 * Q) * (P * Q ^ 2) * S ^ 4 * T ^ 2 +
        400 * (P ^ 2 * Q) * r ^ 2 * s * S ^ 6 * T ^ 4 +
        4 * (P ^ 2 * Q) * (P * Q ^ 2) * S ^ 3 * T * D -
        20 * (P * Q ^ 2) * r ^ 4 * s ^ 2 * S ^ 4 * T ^ 2 * D +
        160 * (P ^ 2 * Q) * r ^ 2 * s * S ^ 5 * T ^ 3 * D -
        4 * (P * Q ^ 2) * r ^ 4 * s ^ 2 * S ^ 3 * T * D ^ 2 +
        16 * (P ^ 2 * Q) * r ^ 2 * s * S ^ 4 * T ^ 2 * D ^ 2 = 0 := by
      dsimp only [P, Q, S, T, D]; ring
    calc ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * N ^ 2 +
            (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * N * D +
            (-4 * A2 * X + 16 * A1 * X ^ 2) * D ^ 2) *
          (r ^ 9 * s ^ 9 * S ^ 8)
        = 16 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) *
            S ^ 4 * (X * M) ^ 2 +
          400 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * r ^ 2 * s * S ^ 6 * (X * M) ^ 4 +
          4 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) *
            S ^ 3 * (X * M) * D -
          20 * (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) * r ^ 4 * s ^ 2 * S ^ 4 * (X * M) ^ 2 * D +
          160 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * r ^ 2 * s * S ^ 5 * (X * M) ^ 3 * D -
          4 * (A2 * (r ^ 4 * s ^ 5 * S ^ 4)) * r ^ 4 * s ^ 2 * S ^ 3 * (X * M) * D ^ 2 +
          16 * (A1 * (r ^ 5 * s ^ 4 * S ^ 2)) * r ^ 2 * s * S ^ 4 * (X * M) ^ 2 * D ^ 2 := by
            dsimp only [N, M, S]; ring
      _ = 0 := by rw [hA1_fac, hA2_fac, hXM]; exact hpoly2

private lemma tangXi_eq_rogersRamanujan_quot_rat :
    let r := rogersRamanujan ℚ
    let s := expand 2 (NeZero.ne 2) r
    4 * (r ^ 4 + r ^ 2 * s - s ^ 2) * tangXi ℚ = s ^ 2 - r ^ 4 := by
  let : TopologicalSpace ℚ := ⊥
  have : DiscreteTopology ℚ := ⟨rfl⟩
  set r := rogersRamanujan ℚ
  set s := expand 2 (NeZero.ne 2) r
  set E1 := pentagonalSeries ℚ
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set txi : ℚ⟦X⟧ := E2 * E10 ^ 3 * Ring.inverse E1 ^ 3 * Ring.inverse E5
  set A1 : ℚ⟦X⟧ := Ring.inverse r ^ 5 - 11 * X - X ^ 2 * r ^ 5
  set A2 : ℚ⟦X⟧ := Ring.inverse s ^ 5 - 11 * X ^ 2 - X ^ 4 * s ^ 5
  set D : ℚ⟦X⟧ := 4 * (r ^ 4 + r ^ 2 * s - s ^ 2)
  set N : ℚ⟦X⟧ := r * s ^ 2 * (s + r ^ 2) ^ 2
  obtain ⟨hq1', hq2⟩ := tangXi_quad_equations_rat
  obtain ⟨hq1_at_ND, hq2_at_ND⟩ := tangXi_nd_quad_equations_rat
  have hxi : tangXi ℚ = X * txi := by
    rw [tangXi_def]; dsimp only [E1, E2, E5, E10, txi]; ring
  have hur : IsUnit r := isUnit_rogersRamanujan ℚ
  have hus : IsUnit s := (expand 2 (NeZero.ne 2)).isUnit_map hur
  have hcc_r : constantCoeff r = 1 := constantCoeff_rogersRamanujan ℚ
  have hcc_s : constantCoeff s = 1 := by
    dsimp only [s]
    rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl,
      coeff_expand_mul, coeff_zero_eq_constantCoeff_apply]
    exact hcc_r
  have huD : IsUnit D := by
    rw [isUnit_iff_constantCoeff]
    dsimp only [D]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hcc_r, hcc_s]
    norm_num
  set v_lin : ℚ⟦X⟧ := 64 * A1 ^ 2 * A2 - 80 * A2 ^ 2 + 960 * A1 * A2 * X +
    640 * A1 ^ 2 * X ^ 2 + 10000 * A1 * X ^ 3
  have hv_lin_unit : IsUnit v_lin := by
    rw [isUnit_iff_constantCoeff]
    have hcc_ri : constantCoeff (Ring.inverse r) = 1 := by
      have h1 := congrArg constantCoeff (Ring.mul_inverse_cancel _ hur)
      rw [map_mul, hcc_r, one_mul, map_one] at h1; exact h1
    have hcc_si : constantCoeff (Ring.inverse s) = 1 := by
      have h1 := congrArg constantCoeff (Ring.mul_inverse_cancel _ hus)
      rw [map_mul, hcc_s, one_mul, map_one] at h1; exact h1
    have hcc_A1 : constantCoeff A1 = 1 := by dsimp only [A1]; simp [hcc_ri]
    have hcc_A2 : constantCoeff A2 = 1 := by dsimp only [A2]; simp [hcc_si]
    have hcc_vlin : constantCoeff v_lin = -16 := by
      dsimp only [v_lin]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, constantCoeff_X, hcc_A1, hcc_A2]
      norm_num
    rw [hcc_vlin]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdiff1 : (D * txi - N) * ((16 * A1 * X ^ 2 - 4 * A2 * X) * (D * txi + N) +
      (8 * A1 * X - A2 + 25 * X ^ 2) * D) = 0 := by
    have h1 : D ^ 2 * ((16 * A1 * X ^ 2 - 4 * A2 * X) * txi ^ 2 +
          (8 * A1 * X - A2 + 25 * X ^ 2) * txi + (A1 + 5 * X)) -
        ((16 * A1 * X ^ 2 - 4 * A2 * X) * N ^ 2 +
          (8 * A1 * X - A2 + 25 * X ^ 2) * N * D + (A1 + 5 * X) * D ^ 2) = 0 := by
      rw [hq1', hq1_at_ND]; ring
    convert h1 using 1; ring
  have hdiff2 : (D * txi - N) * ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * (D * txi + N) +
      (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * D) = 0 := by
    have h2 : D ^ 2 * ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * txi ^ 2 +
          (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * txi +
          (-4 * A2 * X + 16 * A1 * X ^ 2)) -
        ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * N ^ 2 +
          (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * N * D +
          (-4 * A2 * X + 16 * A1 * X ^ 2) * D ^ 2) = 0 := by
      rw [hq2, hq2_at_ND]; ring
    convert h2 using 1; ring
  have hlin_diff : X ^ 3 * (D * v_lin * (D * txi - N)) = 0 := by
    have h3 : (16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) *
          ((D * txi - N) * ((16 * A1 * X ^ 2 - 4 * A2 * X) * (D * txi + N) +
            (8 * A1 * X - A2 + 25 * X ^ 2) * D)) -
        (16 * A1 * X ^ 2 - 4 * A2 * X) *
          ((D * txi - N) * ((16 * A1 * A2 * X ^ 2 + 400 * A1 * X ^ 4) * (D * txi + N) +
            (4 * A2 * X * (A1 - 5 * X) + 160 * A1 * X ^ 3) * D)) = 0 := by
      rw [hdiff1, hdiff2]; ring
    convert h3 using 1
    dsimp only [v_lin]; ring
  have hlin_diff' : D * v_lin * (D * txi - N) = 0 := by
    ext d
    have hd := congrArg (coeff (d + 3)) hlin_diff
    rw [show (X : ℚ⟦X⟧) ^ 3 * (D * v_lin * (D * txi - N)) =
        (D * v_lin * (D * txi - N)) * X ^ 3 by ring,
      coeff_mul_X_pow, map_zero] at hd
    exact hd
  have hD_txi : D * txi - N = 0 :=
    (huD.mul hv_lin_unit).mul_left_cancel (hlin_diff'.trans (mul_zero _).symm)
  have htxi_eq : D * txi = N := sub_eq_zero.mp hD_txi
  have hXM : X * (r * s ^ 2 * (s + r ^ 2)) = s - r ^ 2 := by
    have h := rogersRamanujan_two_sub_sq ℚ
    change s - r ^ 2 = X * r * s ^ 2 * (s + r ^ 2) at h
    linear_combination -h
  rw [hxi]
  calc D * (X * txi) = X * (D * txi) := by ring
    _ = (X * (r * s ^ 2 * (s + r ^ 2))) * (s + r ^ 2) := by rw [htxi_eq]; dsimp only [N]; ring
    _ = s ^ 2 - r ^ 4 := by rw [hXM]; ring

/-- **Rogers–Ramanujan parametrization of $\xi(X)$**: over any commutative ring `R`,
$$4\left(R(X)^4 + R(X)^2 R(X^2) - R(X^2)^2\right) \xi(X) = R(X^2)^2 - R(X)^4.$$ -/
theorem tangXi_eq_rogersRamanujan_quot (R : Type*) [CommRing R] :
    let r := rogersRamanujan R
    let s := expand 2 (NeZero.ne 2) r
    4 * (r ^ 4 + r ^ 2 * s - s ^ 2) * tangXi R = s ^ 2 - r ^ 4 := by
  have hint :
      let r := rogersRamanujan ℤ
      let s := expand 2 (NeZero.ne 2) r
      4 * (r ^ 4 + r ^ 2 * s - s ^ 2) * tangXi ℤ = s ^ 2 - r ^ 4 := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_expand,
      map_rogersRamanujan ℤ (Int.castRingHom ℚ), map_tangXi ℤ (Int.castRingHom ℚ)]
    exact tangXi_eq_rogersRamanujan_quot_rat
  have h := congrArg (map (Int.castRingHom R)) hint
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_expand,
    map_rogersRamanujan ℤ (Int.castRingHom R), map_tangXi ℤ (Int.castRingHom R)] at h
  exact h

end RogersRamanujanXi

end Papers.arxiv_2201_01642
