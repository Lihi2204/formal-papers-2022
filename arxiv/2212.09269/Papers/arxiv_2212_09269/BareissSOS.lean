module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Integer Bareiss Schur-Complement and Bernstein Positivity Engine

Computable `List ℤ` polynomial arithmetic, Bernstein positivity certificates on `[0, numR / denR]`,
and inductive symmetric Bareiss Schur-complement reduction chains for certifying positive
semidefiniteness of univariate polynomial matrices in `arXiv:2212.09269v1` (Sections 6–7) via kernel
`decide`.

## Main declarations

* `evalPolyZ`, `polyTrimZ`, `polyAddZ`, `polyNegZ`, `polySubZ`, `polyScaleZ`, `polyMulZ`,
  `polyPowZ`, `polyEqZ`
* `bernsteinBasisPolyZ`, `bernsteinSumPolyZ`, `substScaledZ`, `checkBernsteinPosZ`,
  `pos_evalPolyZ_of_checkBernsteinPosZ`
* `isSymmPolyMatZ`, `bareissStepMatchZ`, `quadForm_nonneg_of_bareissStep`, `BareissChain`,
  `quadForm_nonneg_of_bareissChainZ`, `posSemidef_of_bareissChainZ`
* `schurBorderMatchZ`, `quadForm_border_nonnegZ`, `posSemidef_border_of_schurBorderMatchZ`

## Source correspondence (`arXiv:2212.09269v1`)

* Sections 6–7 (`n = 4` and `n = 5` polynomial matrix positivity certificates for `e = 2 - α`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

section IntegerPoly

/-- Remove trailing zero coefficients from an integer polynomial coefficient list. -/
def polyTrimZ : List ℤ → List ℤ
  | [] => []
  | c :: p =>
    match polyTrimZ p with
    | [] => if c = 0 then [] else [c]
    | q => c :: q

/-- Addition of integer polynomials represented as coefficient lists (constant term first). -/
def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddZ p q

/-- Negation of an integer polynomial coefficient list. -/
def polyNegZ (p : List ℤ) : List ℤ :=
  p.map (-·)

/-- Subtraction of integer polynomials represented as coefficient lists. -/
def polySubZ : List ℤ → List ℤ → List ℤ
  | [], q => polyNegZ q
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySubZ p q

/-- Scalar multiplication of an integer polynomial coefficient list by `c : ℤ`. -/
def polyScaleZ (c : ℤ) (p : List ℤ) : List ℤ :=
  if c == 0 then [] else p.map (c * ·)

/-- Multiplication of integer polynomials represented as coefficient lists. -/
def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | a :: p, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ p q)

/-- Natural-number power of an integer polynomial coefficient list. -/
def polyPowZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMulZ p (polyPowZ p n)

/-- Test whether every coefficient in an integer polynomial list is zero. -/
def polyIsZeroZ : List ℤ → Bool
  | [] => true
  | c :: p => (c == 0) && polyIsZeroZ p

/-- Test equality of two integer polynomial coefficient lists up to trailing zeros. -/
def polyEqZ : List ℤ → List ℤ → Bool
  | [], q => polyIsZeroZ q
  | a :: p, [] => (a == 0) && polyIsZeroZ p
  | a :: p, b :: q => (a == b) && polyEqZ p q

/-- Evaluate an integer polynomial coefficient list (constant term first) at `e : ℝ` using
Horner's rule. -/
noncomputable def evalPolyZ (p : List ℤ) (e : ℝ) : ℝ :=
  p.foldr (fun c acc ↦ (c : ℝ) + e * acc) 0

/-- Unfolding lemma for `evalPolyZ`. -/
theorem evalPolyZ_def (p : List ℤ) (e : ℝ) :
    evalPolyZ p e = p.foldr (fun c acc ↦ (c : ℝ) + e * acc) 0 := rfl

/-- Evaluation of the empty polynomial list is `0`. -/
@[simp] theorem evalPolyZ_nil (e : ℝ) : evalPolyZ [] e = 0 := rfl

/-- Horner evaluation step for `c :: p`. -/
@[simp] theorem evalPolyZ_cons (c : ℤ) (p : List ℤ) (e : ℝ) :
    evalPolyZ (c :: p) e = (c : ℝ) + e * evalPolyZ p e := rfl

/-- Evaluation of a constant singleton polynomial `[c]`. -/
theorem evalPolyZ_singleton (c : ℤ) (e : ℝ) : evalPolyZ [c] e = (c : ℝ) := by simp

/-- Trimming trailing zeros preserves real polynomial evaluation. -/
@[simp] theorem evalPolyZ_trim (p : List ℤ) (e : ℝ) :
    evalPolyZ (polyTrimZ p) e = evalPolyZ p e := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [polyTrimZ]
    cases h : polyTrimZ p with
    | nil =>
      rw [h, evalPolyZ_nil] at ih
      by_cases hc : c = 0 <;> simp [hc, ← ih]
    | cons _ _ => rw [h] at ih; simp [← ih]

/-- Real evaluation commutes with `polyAddZ`. -/
@[simp] theorem evalPolyZ_add (p q : List ℤ) (e : ℝ) :
    evalPolyZ (polyAddZ p q) e = evalPolyZ p e + evalPolyZ q e := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAddZ]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddZ]
    | cons b q => simp only [polyAddZ, evalPolyZ_cons, Int.cast_add, ih]; ring

/-- Real evaluation commutes with `polyNegZ`. -/
@[simp] theorem evalPolyZ_neg (p : List ℤ) (e : ℝ) :
    evalPolyZ (polyNegZ p) e = -evalPolyZ p e := by
  induction p with
  | nil => simp [polyNegZ]
  | cons a p ih =>
    simp only [polyNegZ, List.map_cons, evalPolyZ_cons, Int.cast_neg] at ih ⊢
    rw [ih]; ring

/-- Real evaluation commutes with `polySubZ`. -/
@[simp] theorem evalPolyZ_sub (p q : List ℤ) (e : ℝ) :
    evalPolyZ (polySubZ p q) e = evalPolyZ p e - evalPolyZ q e := by
  induction p generalizing q with
  | nil => cases q <;> simp [polySubZ]
  | cons a p ih =>
    cases q with
    | nil => simp [polySubZ]
    | cons b q => simp only [polySubZ, evalPolyZ_cons, Int.cast_sub, ih]; ring

/-- Real evaluation commutes with `polyScaleZ`. -/
@[simp] theorem evalPolyZ_scale (c : ℤ) (p : List ℤ) (e : ℝ) :
    evalPolyZ (polyScaleZ c p) e = (c : ℝ) * evalPolyZ p e := by
  by_cases hc : c = 0
  · subst hc; simp [polyScaleZ]
  · simp only [polyScaleZ, beq_iff_eq, hc, ↓reduceIte]
    induction p with
    | nil => simp
    | cons a p ih => simp only [List.map_cons, evalPolyZ_cons, Int.cast_mul, ih]; ring

/-- Real evaluation commutes with `polyMulZ`. -/
@[simp] theorem evalPolyZ_mul (p q : List ℤ) (e : ℝ) :
    evalPolyZ (polyMulZ p q) e = evalPolyZ p e * evalPolyZ q e := by
  induction p with
  | nil => simp [polyMulZ]
  | cons a p ih =>
    cases q with
    | nil => simp [polyMulZ]
    | cons b q =>
      simp only [polyMulZ, evalPolyZ_add, evalPolyZ_scale, evalPolyZ_cons, Int.cast_zero,
        zero_add, ih]
      ring

/-- Real evaluation commutes with `polyPowZ`. -/
@[simp] theorem evalPolyZ_pow (p : List ℤ) (n : ℕ) (e : ℝ) :
    evalPolyZ (polyPowZ p n) e = evalPolyZ p e ^ n := by
  induction n with
  | zero => simp [polyPowZ]
  | succ n ih => simp [polyPowZ, ih, pow_succ']

/-- If `polyIsZeroZ p = true`, then `evalPolyZ p e = 0` for all `e : ℝ`. -/
theorem evalPolyZ_eq_zero_of_polyIsZeroZ {p : List ℤ} (h : polyIsZeroZ p = true) (e : ℝ) :
    evalPolyZ p e = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [polyIsZeroZ, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

/-- If `polyEqZ p q = true`, then `evalPolyZ p e = evalPolyZ q e` for all `e : ℝ`. -/
theorem evalPolyZ_eq_of_polyEqZ {p q : List ℤ} (h : polyEqZ p q = true) (e : ℝ) :
    evalPolyZ p e = evalPolyZ q e := by
  induction p generalizing q with
  | nil => exact (evalPolyZ_eq_zero_of_polyIsZeroZ h e).symm
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [polyEqZ, Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1, evalPolyZ_eq_zero_of_polyIsZeroZ h.2 e]
    | cons b q =>
      simp only [polyEqZ, Bool.and_eq_true, beq_iff_eq] at h
      simp only [evalPolyZ_cons, h.1, ih h.2]

end IntegerPoly

section BernsteinPositivity

/-- Bernstein basis polynomial `(D.choose k) * t^k * (1 - t)^(D - k)` as an integer polynomial
coefficient list in `t`. -/
def bernsteinBasisPolyZ (D k : ℕ) : List ℤ :=
  polyScaleZ (Nat.choose D k : ℤ)
    (polyMulZ (polyPowZ [0, 1] k) (polyPowZ [1, -1] (D - k)))

/-- Auxiliary shifted Bernstein combination starting at basis index `k`. -/
def bernsteinSumAuxZ (D k : ℕ) : List ℤ → List ℤ
  | [] => []
  | b :: bs => polyAddZ (polyScaleZ b (bernsteinBasisPolyZ D k)) (bernsteinSumAuxZ D (k + 1) bs)

/-- Bernstein polynomial combination `∑ k, bs[k]! * B_{D,k}(t)` as an integer polynomial list. -/
def bernsteinSumPolyZ (D : ℕ) (bs : List ℤ) : List ℤ :=
  bernsteinSumAuxZ D 0 bs

/-- Rescaled polynomial `den^D * p((num / den) * t)` as an exact integer polynomial list in `t`,
valid when `p.length ≤ D + 1`. -/
def substScaledZ : ℕ → ℤ → ℤ → List ℤ → List ℤ
  | _, _, _, [] => []
  | 0, _, _, a :: _ => [a]
  | d + 1, num, den, a :: q => (a * den ^ (d + 1)) :: polyScaleZ num (substScaledZ d num den q)

/-- Boolean certificate checker verifying `0 < numR`, `0 < denR`, `0 < lcmB`, `p.length ≤ D + 1`,
`bs.length = D + 1`, positivity of all Bernstein coefficients `bs`, and exact polynomial equality
`lcmB * denR^D * p((numR / denR) * t) = ∑ k, bs[k] * C(D, k) * t^k * (1 - t)^(D - k)`. -/
def checkBernsteinPosZ (numR denR lcmB : ℤ) (D : ℕ) (p bs : List ℤ) : Bool :=
  decide (0 < numR) && decide (0 < denR) && decide (0 < lcmB) &&
    decide (p.length ≤ D + 1) && (bs.length == D + 1) &&
    bs.all (fun b ↦ decide (0 < b)) &&
    polyEqZ (polyScaleZ lcmB (substScaledZ D numR denR p)) (bernsteinSumPolyZ D bs)

/-- Real evaluation of `bernsteinBasisPolyZ D k` at `t`. -/
theorem evalPolyZ_bernsteinBasisPolyZ (D k : ℕ) (t : ℝ) :
    evalPolyZ (bernsteinBasisPolyZ D k) t =
      (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k) := by
  have h01 : evalPolyZ [0, 1] t = t := by simp
  have h11 : evalPolyZ [1, -1] t = 1 - t := by simp; ring
  simp only [bernsteinBasisPolyZ, evalPolyZ_scale, evalPolyZ_mul, evalPolyZ_pow, h01, h11]
  push_cast; ring

/-- Real evaluation of `bernsteinSumAuxZ D k bs` at `t`. -/
theorem evalPolyZ_bernsteinSumAuxZ (D k : ℕ) (bs : List ℤ) (t : ℝ) :
    evalPolyZ (bernsteinSumAuxZ D k bs) t =
      ∑ j ∈ Finset.range bs.length,
        (bs[j]! : ℝ) * evalPolyZ (bernsteinBasisPolyZ D (k + j)) t := by
  induction bs generalizing k with
  | nil => simp [bernsteinSumAuxZ]
  | cons b bs ih =>
    simp only [bernsteinSumAuxZ, evalPolyZ_add, evalPolyZ_scale, List.length_cons]
    rw [Finset.sum_range_succ', ih (k + 1), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Real evaluation of `bernsteinSumPolyZ D bs` at `t`. -/
theorem evalPolyZ_bernsteinSumPolyZ (D : ℕ) (bs : List ℤ) (t : ℝ) :
    evalPolyZ (bernsteinSumPolyZ D bs) t =
      ∑ k ∈ Finset.range bs.length,
        (bs[k]! : ℝ) * (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k) := by
  rw [bernsteinSumPolyZ, evalPolyZ_bernsteinSumAuxZ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zero_add, evalPolyZ_bernsteinBasisPolyZ]; ring

/-- Real evaluation of `substScaledZ D num den p` at `t` when `p.length ≤ D + 1` and
`(den : ℝ) ≠ 0`. -/
theorem evalPolyZ_substScaledZ {D : ℕ} {num den : ℤ} (hden : (den : ℝ) ≠ 0)
    {p : List ℤ} (hp : p.length ≤ D + 1) (t : ℝ) :
    evalPolyZ (substScaledZ D num den p) t =
      (den : ℝ) ^ D * evalPolyZ p ((num : ℝ) / (den : ℝ) * t) := by
  induction D generalizing p with
  | zero =>
    cases p with
    | nil => simp [substScaledZ]
    | cons a q =>
      have hq : q = [] := List.length_eq_zero_iff.mp (by simpa using hp)
      subst hq; simp [substScaledZ]
  | succ d ih =>
    cases p with
    | nil => simp [substScaledZ]
    | cons a q =>
      simp only [substScaledZ, evalPolyZ_cons, evalPolyZ_scale, ih (by simpa using hp)]
      push_cast; field_simp; ring

/-- Positivity of `evalPolyZ p e` on `[0, numR / denR]` from a verified Bernstein certificate. -/
theorem pos_evalPolyZ_of_checkBernsteinPosZ {numR denR lcmB : ℤ} {D : ℕ} {p bs : List ℤ}
    (h : checkBernsteinPosZ numR denR lcmB D p bs = true)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ))) :
    0 < evalPolyZ p e := by
  simp only [checkBernsteinPosZ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hnum, hden⟩, hlcm⟩, hlen_p⟩, hlen_bs⟩, hbs⟩, heq⟩
  have hnumR : (0 : ℝ) < (numR : ℝ) := Int.cast_pos.mpr hnum
  have hdenR : (0 : ℝ) < (denR : ℝ) := Int.cast_pos.mpr hden
  have hlcmR : (0 : ℝ) < (lcmB : ℝ) := Int.cast_pos.mpr hlcm
  let t : ℝ := e * (denR : ℝ) / (numR : ℝ)
  have ht0 : 0 ≤ t := by positivity [he.1]
  have ht1 : t ≤ 1 := (div_le_one hnumR).mpr ((le_div_iff₀ hdenR).mp he.2)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have het : (numR : ℝ) / (denR : ℝ) * t = e := by dsimp only [t]; field_simp
  have heval := evalPolyZ_eq_of_polyEqZ heq t
  rw [evalPolyZ_scale, evalPolyZ_substScaledZ hdenR.ne' hlen_p t, het,
    evalPolyZ_bernsteinSumPolyZ, hlen_bs] at heval
  have hsum_ge : (∑ k ∈ Finset.range (D + 1), (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k)) ≤
      ∑ k ∈ Finset.range (D + 1),
        (bs[k]! : ℝ) * (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < bs.length := hlen_bs ▸ Finset.mem_range.mp hk
    have hbk : (1 : ℝ) ≤ (bs[k]! : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt (getElem!_pos bs k hk_lt ▸ hbs _ (List.getElem_mem hk_lt))
    have hnn : 0 ≤ (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k) := by positivity
    calc (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k)
        = 1 * ((Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k)) := (one_mul _).symm
      _ ≤ (bs[k]! : ℝ) * ((Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k)) :=
          mul_le_mul_of_nonneg_right hbk hnn
      _ = _ := by ring
  have hbinom :
      (∑ k ∈ Finset.range (D + 1), (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k)) = 1 := by
    calc (∑ k ∈ Finset.range (D + 1), (Nat.choose D k : ℝ) * t ^ k * (1 - t) ^ (D - k))
        = ∑ k ∈ Finset.range (D + 1), t ^ k * (1 - t) ^ (D - k) * (Nat.choose D k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (t + (1 - t)) ^ D := (add_pow t (1 - t) D).symm
      _ = 1 := by simp
  have hprod : 0 < (lcmB : ℝ) * ((denR : ℝ) ^ D * evalPolyZ p e) := by linarith
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hprod hlcmR.le) (pow_pos hdenR D).le

end BernsteinPositivity

section BareissSchur

/-- Computable universal quantifier over `Fin m` for Boolean predicates. -/
def allFinBool : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f 0 && allFinBool m (fun i ↦ f i.succ)

/-- Characterization of `allFinBool m f = true`. -/
theorem allFinBool_iff {m : ℕ} {f : Fin m → Bool} :
    allFinBool m f = true ↔ ∀ i : Fin m, f i = true := by
  induction m with
  | zero => simp [allFinBool]
  | succ m ih => simp [allFinBool, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Check whether an `m × m` integer polynomial matrix is symmetric entrywise. -/
def isSymmPolyMatZ {m : ℕ} (A : Fin m → Fin m → List ℤ) : Bool :=
  allFinBool m fun i ↦ allFinBool m fun j ↦ polyEqZ (A i j) (A j i)

/-- Characterization of `isSymmPolyMatZ A = true`. -/
theorem isSymmPolyMatZ_iff {m : ℕ} {A : Fin m → Fin m → List ℤ} :
    isSymmPolyMatZ A = true ↔ ∀ i j : Fin m, polyEqZ (A i j) (A j i) = true := by
  simp [isSymmPolyMatZ, allFinBool_iff]

/-- Check the exact Bareiss determinant-step relation
`dPrev * A' i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ` for all `i, j : Fin m`. -/
def bareissStepMatchZ {m : ℕ} (dPrev : List ℤ)
    (A : Fin (m + 1) → Fin (m + 1) → List ℤ) (A' : Fin m → Fin m → List ℤ) : Bool :=
  allFinBool m fun i ↦ allFinBool m fun j ↦
    polyEqZ (polyMulZ dPrev (A' i j))
      (polySubZ (polyMulZ (A 0 0) (A i.succ j.succ)) (polyMulZ (A i.succ 0) (A 0 j.succ)))

/-- Characterization of `bareissStepMatchZ dPrev A A' = true`. -/
theorem bareissStepMatchZ_iff {m : ℕ} {dPrev : List ℤ}
    {A : Fin (m + 1) → Fin (m + 1) → List ℤ} {A' : Fin m → Fin m → List ℤ} :
    bareissStepMatchZ dPrev A A' = true ↔
      ∀ i j : Fin m,
        polyEqZ (polyMulZ dPrev (A' i j))
          (polySubZ (polyMulZ (A 0 0) (A i.succ j.succ))
            (polyMulZ (A i.succ 0) (A 0 j.succ))) = true := by
  simp [bareissStepMatchZ, allFinBool_iff]

/-- Inductive Bareiss reduction certificate proving positive semidefiniteness of a symmetric
`m × m` integer-polynomial matrix on `[0, numR / denR]`. -/
inductive BareissChain (numR denR : ℤ) :
    (m : ℕ) → List ℤ → (Fin m → Fin m → List ℤ) → Type where
  /-- Empty `0 × 0` base case. -/
  | nil (dPrev : List ℤ) (A : Fin 0 → Fin 0 → List ℤ) : BareissChain numR denR 0 dPrev A
  /-- Bareiss pivot and Schur-complement step from size `m + 1` down to `m`. -/
  | cons {m : ℕ} (dPrev : List ℤ) (A : Fin (m + 1) → Fin (m + 1) → List ℤ)
      (A' : Fin m → Fin m → List ℤ) (lcmB : ℤ) (D : ℕ) (bs : List ℤ)
      (hbern : checkBernsteinPosZ numR denR lcmB D (A 0 0) bs = true)
      (hstep : bareissStepMatchZ dPrev A A' = true)
      (hsym : isSymmPolyMatZ A = true)
      (rest : BareissChain numR denR m (A 0 0) A') :
      BareissChain numR denR (m + 1) dPrev A

/-- Check the bordered Schur-complement relation between an `(m + 1) × (m + 1)` symmetric matrix
`M` (with `M 0 0 = D0 * Mden`) and a factored `m × m` polynomial matrix `Q`:
`S0 * (D0 * Mden * M_{i+1,j+1} - M_{i+1,0} * M_{0,j+1}) = D0 * Mden^2 * e * Q_{i,j}`. -/
def schurBorderMatchZ {m : ℕ} (D0 Mden S0 : ℤ)
    (M : Fin (m + 1) → Fin (m + 1) → List ℤ) (Q : Fin m → Fin m → List ℤ) : Bool :=
  polyEqZ (M 0 0) [D0 * Mden] && isSymmPolyMatZ M &&
    allFinBool m fun i ↦ allFinBool m fun j ↦
      polyEqZ
        (polyScaleZ S0
          (polySubZ (polyScaleZ (D0 * Mden) (M i.succ j.succ))
            (polyMulZ (M i.succ 0) (M 0 j.succ))))
        (polyScaleZ (D0 * Mden * Mden) (0 :: Q i j))

/-- Inductive real Bareiss Schur-complement quadratic-form step: if `M 0 0 > 0`, `dp > 0`, `M` is
symmetric, `dp * N i j = M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ`, and `N` has
nonnegative quadratic form, then `M` has nonnegative quadratic form. -/
theorem quadForm_nonneg_of_bareissStep {m : ℕ}
    {M : Fin (m + 1) → Fin (m + 1) → ℝ} {N : Fin m → Fin m → ℝ}
    {dp : ℝ} (hdp : 0 < dp) (hdc : 0 < M 0 0)
    (hMsym : ∀ i j : Fin (m + 1), M i j = M j i)
    (hstep : ∀ i j : Fin m, dp * N i j = M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ)
    (hN : ∀ w : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * N i j * w j)
    (v : Fin (m + 1) → ℝ) :
    0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * M i j * v j := by
  let dc : ℝ := M 0 0
  let L : ℝ := ∑ j : Fin m, M 0 j.succ * v j.succ
  let qM : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * M i j * v j
  let qN : ℝ := ∑ i : Fin m, ∑ j : Fin m, v i.succ * N i j * v j.succ
  have hrow0 : (∑ j : Fin (m + 1), v 0 * M 0 j * v j) = v 0 * dc * v 0 + v 0 * L := by
    rw [Fin.sum_univ_succ]; congr 1
    dsimp only [L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcol0 : (∑ i : Fin m, v i.succ * M i.succ 0 * v 0) = v 0 * L := by
    dsimp only [L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hMsym i.succ 0]; ring
  have hqM : qM = v 0 * dc * v 0 + 2 * (v 0 * L) +
      ∑ i : Fin m, ∑ j : Fin m, v i.succ * M i.succ j.succ * v j.succ := by
    dsimp only [qM]; rw [Fin.sum_univ_succ, hrow0]
    simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib, hcol0]; ring
  have hLsq :
      L ^ 2 = ∑ i : Fin m, ∑ j : Fin m, v i.succ * (M i.succ 0 * M 0 j.succ) * v j.succ := by
    rw [sq]; dsimp only [L]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hMsym i.succ 0]; ring
  have hsub : dc * (∑ i : Fin m, ∑ j : Fin m, v i.succ * M i.succ j.succ * v j.succ) =
      dp * qN + L ^ 2 := by
    rw [Finset.mul_sum]
    have hs : ∀ i j : Fin m, dc * (v i.succ * M i.succ j.succ * v j.succ) =
        dp * (v i.succ * N i j * v j.succ) + v i.succ * (M i.succ 0 * M 0 j.succ) * v j.succ :=
      fun i j ↦ by
        have hij : dc * M i.succ j.succ = dp * N i j + M i.succ 0 * M 0 j.succ := by
          dsimp only [dc]; linarith [hstep i j]
        calc dc * (v i.succ * M i.succ j.succ * v j.succ)
            = v i.succ * (dc * M i.succ j.succ) * v j.succ := by ring
          _ = v i.succ * (dp * N i j + M i.succ 0 * M 0 j.succ) * v j.succ := by rw [hij]
          _ = _ := by ring
    simp_rw [Finset.mul_sum, hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← hLsq]; rfl
  have hid : dc * qM = (dc * v 0 + L) ^ 2 + dp * qN := by
    rw [hqM]
    calc dc * (v 0 * dc * v 0 + 2 * (v 0 * L) +
          ∑ i : Fin m, ∑ j : Fin m, v i.succ * M i.succ j.succ * v j.succ)
        = dc * (v 0 * dc * v 0 + 2 * (v 0 * L)) +
            dc * ∑ i : Fin m, ∑ j : Fin m, v i.succ * M i.succ j.succ * v j.succ := by ring
      _ = dc * (v 0 * dc * v 0 + 2 * (v 0 * L)) + (dp * qN + L ^ 2) := by rw [hsub]
      _ = (dc * v 0 + L) ^ 2 + dp * qN := by ring
  exact nonneg_of_mul_nonneg_right
    (hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdp.le (hN (fun i ↦ v i.succ)))) hdc

/-- General inductive soundness lemma for `BareissChain` with arbitrary positive `dPrev`. -/
theorem quadForm_nonneg_of_bareissChainZ_aux {numR denR : ℤ} {m : ℕ}
    {dPrev : List ℤ} {Q : Fin m → Fin m → List ℤ}
    (c : BareissChain numR denR m dPrev Q)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ)))
    (hdp : 0 < evalPolyZ dPrev e) (v : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i * evalPolyZ (Q i j) e * v j := by
  induction c with
  | nil _ _ => simp
  | cons dPrev A A' lcmB D bs hbern hstep hsym rest ih =>
    have hdc : 0 < evalPolyZ (A 0 0) e := pos_evalPolyZ_of_checkBernsteinPosZ hbern he
    have hAsym : ∀ i j, evalPolyZ (A i j) e = evalPolyZ (A j i) e := fun i j ↦
      evalPolyZ_eq_of_polyEqZ (isSymmPolyMatZ_iff.mp hsym i j) e
    have hAstep : ∀ i j, evalPolyZ dPrev e * evalPolyZ (A' i j) e =
        evalPolyZ (A 0 0) e * evalPolyZ (A i.succ j.succ) e -
          evalPolyZ (A i.succ 0) e * evalPolyZ (A 0 j.succ) e := fun i j ↦ by
      simpa using evalPolyZ_eq_of_polyEqZ (bareissStepMatchZ_iff.mp hstep i j) e
    exact quadForm_nonneg_of_bareissStep hdp hdc hAsym hAstep (ih hdc) v

/-- Universal soundness of a `BareissChain` certificate rooted at `dPrev = [1]`: for every
`e ∈ [0, numR / denR]`, the evaluated quadratic form of `Q` is nonnegative. -/
theorem quadForm_nonneg_of_bareissChainZ {numR denR : ℤ} {m : ℕ}
    {Q : Fin m → Fin m → List ℤ} (c : BareissChain numR denR m [1] Q)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ))) (v : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i * evalPolyZ (Q i j) e * v j :=
  quadForm_nonneg_of_bareissChainZ_aux c he (by simp) v

/-- Every matrix certified by a `BareissChain` is symmetric after polynomial evaluation. -/
theorem symm_of_bareissChainZ {numR denR : ℤ} {m : ℕ} {dPrev : List ℤ}
    {Q : Fin m → Fin m → List ℤ} (c : BareissChain numR denR m dPrev Q) (e : ℝ) :
    ∀ i j : Fin m, evalPolyZ (Q i j) e = evalPolyZ (Q j i) e := by
  cases c with
  | nil => intro i; exact i.elim0
  | cons _ _ _ _ _ _ _ _ hsym _ =>
    exact fun i j ↦ evalPolyZ_eq_of_polyEqZ (isSymmPolyMatZ_iff.mp hsym i j) e

/-- Bridge from a `BareissChain` certificate to `Matrix.PosSemidef`. -/
theorem posSemidef_of_bareissChainZ {numR denR : ℤ} {m : ℕ}
    {Q : Fin m → Fin m → List ℤ} (c : BareissChain numR denR m [1] Q)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ))) :
    (Matrix.of fun i j : Fin m ↦ evalPolyZ (Q i j) e).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; exact symm_of_bareissChainZ c e j i
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
      quadForm_nonneg_of_bareissChainZ c he v

/-- Schur-complement border lemma: if `M` has constant positive `(0, 0)` entry `D0` (after
dividing by `Mden > 0`), `schurBorderMatchZ D0 Mden S0 M Q = true`, and `Q` has a `BareissChain`
certificate on `[0, numR / denR]`, then `fun i j ↦ evalPolyZ (M i j) e / Mden` has nonnegative
quadratic form for every `e ∈ [0, numR / denR]`. -/
theorem quadForm_border_nonnegZ {numR denR D0 Mden S0 : ℤ} {m : ℕ}
    {M : Fin (m + 1) → Fin (m + 1) → List ℤ} {Q : Fin m → Fin m → List ℤ}
    (hD0 : 0 < D0) (hMden : 0 < Mden) (hS0 : 0 < S0)
    (hmatch : schurBorderMatchZ D0 Mden S0 M Q = true)
    (c : BareissChain numR denR m [1] Q)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ)))
    (v : Fin (m + 1) → ℝ) :
    0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      v i * (evalPolyZ (M i j) e / (Mden : ℝ)) * v j := by
  simp only [schurBorderMatchZ, Bool.and_eq_true, allFinBool_iff] at hmatch
  rcases hmatch with ⟨⟨h00, hMsym⟩, hborder⟩
  have hD0R : (0 : ℝ) < (D0 : ℝ) := Int.cast_pos.mpr hD0
  have hMdenR : (0 : ℝ) < (Mden : ℝ) := Int.cast_pos.mpr hMden
  have hS0R : (0 : ℝ) < (S0 : ℝ) := Int.cast_pos.mpr hS0
  let R : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ evalPolyZ (M i j) e / (Mden : ℝ)
  let N : Fin m → Fin m → ℝ := fun i j ↦ R 0 0 * R i.succ j.succ - R i.succ 0 * R 0 j.succ
  have hR00_eq : R 0 0 = (D0 : ℝ) := by
    have heq := evalPolyZ_eq_of_polyEqZ h00 e
    rw [evalPolyZ_singleton, Int.cast_mul] at heq
    dsimp only [R]; rw [heq]; field_simp
  have hRsym : ∀ i j : Fin (m + 1), R i j = R j i := fun i j ↦ by
    dsimp only [R]; rw [evalPolyZ_eq_of_polyEqZ (isSymmPolyMatZ_iff.mp hMsym i j) e]
  have hSN : ∀ i j : Fin m, (S0 : ℝ) * N i j = (D0 : ℝ) * e * evalPolyZ (Q i j) e := by
    intro i j
    have heq := evalPolyZ_eq_of_polyEqZ (hborder i j) e
    simp only [evalPolyZ_scale, evalPolyZ_sub, evalPolyZ_mul, evalPolyZ_cons, Int.cast_zero,
      zero_add, Int.cast_mul] at heq
    dsimp only [N]; rw [hR00_eq]; dsimp only [R]
    calc (S0 : ℝ) * ((D0 : ℝ) * (evalPolyZ (M i.succ j.succ) e / (Mden : ℝ)) -
          (evalPolyZ (M i.succ 0) e / (Mden : ℝ)) * (evalPolyZ (M 0 j.succ) e / (Mden : ℝ)))
        = ((S0 : ℝ) * ((D0 : ℝ) * (Mden : ℝ) * evalPolyZ (M i.succ j.succ) e -
            evalPolyZ (M i.succ 0) e * evalPolyZ (M 0 j.succ) e)) / (Mden : ℝ) ^ 2 := by
          field_simp
      _ = ((D0 : ℝ) * (Mden : ℝ) * (Mden : ℝ) * (e * evalPolyZ (Q i j) e)) / (Mden : ℝ) ^ 2 := by
          rw [heq]
      _ = (D0 : ℝ) * e * evalPolyZ (Q i j) e := by field_simp
  have hN_nonneg : ∀ w : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, w i * N i j * w j := by
    intro w
    have hscale : (S0 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, w i * N i j * w j) =
        (D0 : ℝ) * e * (∑ i : Fin m, ∑ j : Fin m, w i * evalPolyZ (Q i j) e * w j) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      calc (S0 : ℝ) * (w i * N i j * w j) = w i * ((S0 : ℝ) * N i j) * w j := by ring
        _ = w i * ((D0 : ℝ) * e * evalPolyZ (Q i j) e) * w j := by rw [hSN i j]
        _ = (D0 : ℝ) * e * (w i * evalPolyZ (Q i j) e * w j) := by ring
    exact nonneg_of_mul_nonneg_right (hscale ▸ mul_nonneg (mul_nonneg hD0R.le he.1)
      (quadForm_nonneg_of_bareissChainZ c he w)) hS0R
  exact quadForm_nonneg_of_bareissStep one_pos (hR00_eq ▸ hD0R) hRsym (fun i j ↦ by simp [N])
    hN_nonneg v

/-- Matrix `PosSemidef` version of `quadForm_border_nonnegZ`. -/
theorem posSemidef_border_of_schurBorderMatchZ {numR denR D0 Mden S0 : ℤ} {m : ℕ}
    {M : Fin (m + 1) → Fin (m + 1) → List ℤ} {Q : Fin m → Fin m → List ℤ}
    (hD0 : 0 < D0) (hMden : 0 < Mden) (hS0 : 0 < S0)
    (hmatch : schurBorderMatchZ D0 Mden S0 M Q = true)
    (c : BareissChain numR denR m [1] Q)
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) ((numR : ℝ) / (denR : ℝ))) :
    (Matrix.of fun i j : Fin (m + 1) ↦ evalPolyZ (M i j) e / (Mden : ℝ)).PosSemidef := by
  have hmatch' := hmatch
  simp only [schurBorderMatchZ, Bool.and_eq_true] at hmatch'
  have hMsym := hmatch'.1.2
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp [evalPolyZ_eq_of_polyEqZ (isSymmPolyMatZ_iff.mp hMsym j i) e]
  · simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
      quadForm_border_nonnegZ hD0 hMden hS0 hmatch c he v

end BareissSchur

end Papers.arxiv_2212_09269
