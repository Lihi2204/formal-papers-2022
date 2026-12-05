module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring

/-!
# Symbolic Polynomial Closure for Hörmander's Algorithm

This module defines little-endian symbolic univariate polynomials (`List A`), branch-free
even-power pseudo-remainders (`premPoly1`), list-access helpers (`getD_eq_getElem`,
`getD_eq_default`), and the stratified Hörmander closure (`ClosedSystem`, `buildClosedSystem`)
with explicit index backpointers (`SystemMeta`), together with a computable ring-operations
variant (`buildClosedSystemC`) used for quantifier elimination over `ℚ`.
-/

namespace Papers.arxiv_2209_03602.Hormander

public section

open Polynomial

/-! ### Part 1: Symbolic Univariate Polynomials (`List A`) and Even-Power Pseudo-Remainders -/

section Poly1

theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem getD_eq_default {α : Type*} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

/-- Evaluate a little-endian coefficient list `[a₀, a₁, …, a_k]` under a ring homomorphism
`φ : A →+* R` to the univariate polynomial `∑ i, C (φ aᵢ) * X^i` in `R[X]`. -/
@[expose] noncomputable def evalPoly1 {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) :
    List A → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (φ c) + Polynomial.X * evalPoly1 φ cs

@[simp]
theorem evalPoly1_nil {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) :
    evalPoly1 φ [] = 0 :=
  rfl

@[simp]
theorem evalPoly1_cons {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (c : A) (cs : List A) :
    evalPoly1 φ (c :: cs) = Polynomial.C (φ c) + Polynomial.X * evalPoly1 φ cs :=
  rfl

theorem coeff_evalPoly1 {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (cs : List A) (k : ℕ) :
    (evalPoly1 φ cs).coeff k = if h : k < cs.length then φ cs[k] else 0 := by
  induction cs generalizing k with
  | nil => simp [evalPoly1]
  | cons c cs ih =>
    cases k with
    | zero => simp [evalPoly1]
    | succ k =>
      simp only [evalPoly1, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.length_cons,
        Nat.succ_lt_succ_iff, List.getElem_cons_succ]

theorem coeff_evalPoly1_eq_getD {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (cs : List A) (k : ℕ) :
    (evalPoly1 φ cs).coeff k = φ (cs.getD k 0) := by
  rw [coeff_evalPoly1]
  by_cases h : k < cs.length
  · rw [dite_eq_left h, getD_eq_getElem _ _ h]
  · rw [dite_eq_right h, getD_eq_default _ _ (Nat.le_of_not_lt h), map_zero]

theorem evalPoly1_map {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (g : A →+* B) (ψ : B →+* R) (cs : List A) :
    evalPoly1 ψ (cs.map g) = evalPoly1 (ψ.comp g) cs := by
  induction cs with
  | nil => simp [evalPoly1]
  | cons c cs ih => simp [evalPoly1, ih]

theorem evalPoly1_eq_of_len_le_zero {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (cs : List A) (h : cs.length = 0) : evalPoly1 φ cs = 0 := by
  cases cs with
  | nil => rfl
  | cons _ _ => simp at h

theorem natDegree_evalPoly1_le {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (cs : List A) : (evalPoly1 φ cs).natDegree ≤ cs.length - 1 := by
  by_cases h0 : cs.length = 0
  · rw [evalPoly1_eq_of_len_le_zero φ cs h0]; simp
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_evalPoly1]
    simp only [show ¬ k < cs.length by omega, ↓reduceDIte]

theorem getLastD_eq_getD {A : Type*} (cs : List A) (d : A) (h : 0 < cs.length) :
    cs.getLastD d = cs.getD (cs.length - 1) d := by
  induction cs generalizing d with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have h1 : (a :: b :: t).getLastD d = (b :: t).getLastD a := rfl
      rw [h1, ih a (Nat.succ_pos _), getD_eq_getElem _ _ (by simp),
        getD_eq_getElem _ _ (by simp)]
      simp

theorem evalPoly1_dropLast_of_last_eq_zero {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (cs : List A) (hpos : 0 < cs.length) (hlast : φ (cs.getLastD 0) = 0) :
    evalPoly1 φ cs.dropLast = evalPoly1 φ cs := by
  ext k
  rw [coeff_evalPoly1_eq_getD, coeff_evalPoly1_eq_getD]
  by_cases hk : k < cs.length - 1
  · rw [getD_eq_getElem _ _ (by simp; omega), List.getElem_dropLast, getD_eq_getElem _ _ (by omega)]
  · rw [getD_eq_default _ _ (by simp; omega), map_zero]
    by_cases hk2 : k < cs.length
    · have hkeq : k = cs.length - 1 := by omega
      subst hkeq
      rw [← getLastD_eq_getD cs 0 hpos]
      exact hlast.symm
    · rw [getD_eq_default _ _ (by omega), map_zero]

theorem evalPoly1_ne_zero_of_last_ne_zero {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (cs : List A) (hpos : 0 < cs.length) (hlast : φ (cs.getLastD 0) ≠ 0) :
    evalPoly1 φ cs ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff (cs.length - 1)) hz
  rw [coeff_evalPoly1_eq_getD, coeff_zero, ← getLastD_eq_getD cs 0 hpos] at hc
  exact hlast hc

theorem natDegree_evalPoly1_of_last_ne_zero {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (cs : List A) (hpos : 0 < cs.length) (hlast : φ (cs.getLastD 0) ≠ 0) :
    (evalPoly1 φ cs).natDegree = cs.length - 1 := by
  apply le_antisymm (natDegree_evalPoly1_le φ cs)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [coeff_evalPoly1_eq_getD, ← getLastD_eq_getD cs 0 hpos]
  exact hlast

theorem leadingCoeff_evalPoly1_of_last_ne_zero {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (cs : List A) (hpos : 0 < cs.length) (hlast : φ (cs.getLastD 0) ≠ 0) :
    (evalPoly1 φ cs).leadingCoeff = φ (cs.getLastD 0) := by
  rw [Polynomial.leadingCoeff, natDegree_evalPoly1_of_last_ne_zero φ cs hpos hlast,
    coeff_evalPoly1_eq_getD, ← getLastD_eq_getD cs 0 hpos]

/-- Formal symbolic derivative of a little-endian coefficient list. -/
@[expose] def derivPoly1 {A : Type*} [CommRing A] (cs : List A) : List A :=
  List.ofFn fun i : Fin (cs.length - 1) ↦ ((i.1 + 1 : ℕ) : A) * cs.getD (i.1 + 1) 0

theorem derivPoly1_length {A : Type*} [CommRing A] (cs : List A) :
    (derivPoly1 cs).length = cs.length - 1 := by
  simp [derivPoly1]

theorem derivPoly1_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (cs : List A) : derivPoly1 (cs.map g) = (derivPoly1 cs).map g := by
  apply List.ext_getElem
  · simp [derivPoly1]
  · intro i h1 h2
    simp only [derivPoly1, List.getElem_ofFn, List.getElem_map, map_mul, map_natCast]
    congr 1
    by_cases hlt : i + 1 < cs.length
    · rw [getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
        getD_eq_getElem _ _ hlt]
    · rw [getD_eq_default _ _ (by simp; omega),
        getD_eq_default _ _ (by omega), map_zero]

theorem evalPoly1_derivPoly1 {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (cs : List A) : evalPoly1 φ (derivPoly1 cs) = (evalPoly1 φ cs).derivative := by
  ext k
  rw [coeff_evalPoly1_eq_getD, Polynomial.coeff_derivative, coeff_evalPoly1_eq_getD]
  by_cases h : k < cs.length - 1
  · have h1 : k + 1 < cs.length := by omega
    rw [getD_eq_getElem _ _ (by simp [derivPoly1, h])]
    simp only [derivPoly1, List.getElem_ofFn, map_mul, Nat.cast_add, Nat.cast_one, map_add,
      map_natCast, map_one, mul_comm]
  · have h1 : cs.length ≤ k + 1 := by omega
    rw [getD_eq_default _ _ (by simp [derivPoly1]; omega), getD_eq_default _ _ h1, map_zero,
      zero_mul]

/-- One step of branch-free even-power pseudo-reduction of `p` by `q`: computes
`b² * p - (b * a) * X^(p.length - q.length) * q` and drops the cancelled leading term. -/
@[expose] def stepRedPoly1 {A : Type*} [CommRing A] (p q : List A) : List A :=
  let a := p.getLastD 0
  let b := q.getLastD 0
  let s := p.length - q.length
  List.ofFn fun i : Fin (p.length - 1) ↦
    b * b * p.getD i.1 0 - if s ≤ i.1 then b * a * q.getD (i.1 - s) 0 else 0

theorem stepRedPoly1_length {A : Type*} [CommRing A] (p q : List A) :
    (stepRedPoly1 p q).length = p.length - 1 := by
  simp [stepRedPoly1]

theorem getD_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (cs : List A) (k : ℕ) : (cs.map g).getD k 0 = g (cs.getD k 0) := by
  by_cases h : k < cs.length
  · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map, getD_eq_getElem _ _ h]
  · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega), map_zero]

theorem getLastD_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (cs : List A) :
    (cs.map g).getLastD 0 = g (cs.getLastD 0) := by
  by_cases h : 0 < cs.length
  · rw [getLastD_eq_getD (cs.map g) 0 (by simpa using h), List.length_map,
      getD_map, ← getLastD_eq_getD cs 0 h]
  · cases cs with
    | nil => simp
    | cons _ _ => simp at h

theorem stepRedPoly1_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (p q : List A) : stepRedPoly1 (p.map g) (q.map g) = (stepRedPoly1 p q).map g := by
  apply List.ext_getElem
  · simp [stepRedPoly1]
  · intro i h1 h2
    simp only [stepRedPoly1, List.getElem_ofFn, List.getElem_map, List.length_map,
      getLastD_map, getD_map, map_sub, map_mul, Fin.val_cast]
    split_ifs
    · simp only [map_mul]
    · simp only [map_zero]

theorem evalPoly1_stepRedPoly1 {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (p q : List A) (hq : 1 ≤ q.length) (hle : q.length ≤ p.length) :
    evalPoly1 φ (stepRedPoly1 p q) =
      Polynomial.C (φ (q.getLastD 0) ^ 2) * evalPoly1 φ p -
        Polynomial.C (φ (q.getLastD 0) * φ (p.getLastD 0)) *
          Polynomial.X ^ (p.length - q.length) * evalPoly1 φ q := by
  have hp : 1 ≤ p.length := le_trans hq hle
  set s := p.length - q.length
  ext k
  rw [coeff_evalPoly1_eq_getD, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases hk : k < p.length - 1
  · rw [getD_eq_getElem _ _ (by simp [stepRedPoly1, hk])]
    simp only [stepRedPoly1, List.getElem_ofFn, map_sub, map_mul, coeff_evalPoly1_eq_getD]
    split_ifs
    · simp only [map_mul]; ring
    · simp only [map_zero, mul_zero]; ring
  · rw [getD_eq_default _ _ (by simp [stepRedPoly1]; omega), map_zero]
    by_cases hkeq : k = p.length - 1
    · subst hkeq
      have hsk : s ≤ p.length - 1 := by omega
      rw [ite_eq_left hsk, coeff_evalPoly1_eq_getD, coeff_evalPoly1_eq_getD,
        ← getLastD_eq_getD p 0 (by omega)]
      have hidx : p.length - 1 - s = q.length - 1 := by omega
      rw [hidx, ← getLastD_eq_getD q 0 (by omega)]
      ring
    · have hkgt : p.length ≤ k := by omega
      have hsk : s ≤ k := by omega
      have hkgtq : q.length ≤ k - s := by omega
      rw [ite_eq_left hsk, coeff_evalPoly1_eq_getD, coeff_evalPoly1_eq_getD,
        getD_eq_default _ _ hkgt, getD_eq_default _ _ hkgtq, map_zero]
      ring

/-- Auxiliary recursion performing `n + 1` even-power pseudo-remainder reduction steps. -/
@[expose] def premPoly1Aux {A : Type*} [CommRing A] : ℕ → List A → List A → List A
  | 0, p, q => stepRedPoly1 p q
  | n + 1, p, q => premPoly1Aux n (stepRedPoly1 p q) q

/-- Iterated branch-free even-power pseudo-remainder of `p` modulo `q` (`q.length ≤ p.length`). -/
@[expose] def premPoly1 {A : Type*} [CommRing A] (p q : List A) : List A :=
  premPoly1Aux (p.length - q.length) p q

theorem premPoly1Aux_length {A : Type*} [CommRing A] (n : ℕ) (p q : List A) :
    (premPoly1Aux n p q).length = p.length - (n + 1) := by
  induction n generalizing p with
  | zero => simp [premPoly1Aux, stepRedPoly1_length]
  | succ n ih =>
    simp only [premPoly1Aux, ih, stepRedPoly1_length]
    omega

theorem premPoly1_length {A : Type*} [CommRing A] (p q : List A)
    (hq : 1 ≤ q.length) (hle : q.length ≤ p.length) :
    (premPoly1 p q).length = q.length - 1 := by
  rw [premPoly1, premPoly1Aux_length]
  omega

theorem premPoly1Aux_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (n : ℕ) (p q : List A) :
    premPoly1Aux n (p.map g) (q.map g) = (premPoly1Aux n p q).map g := by
  induction n generalizing p with
  | zero => simp [premPoly1Aux, stepRedPoly1_map]
  | succ n ih => simp [premPoly1Aux, stepRedPoly1_map, ih]

theorem premPoly1_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (p q : List A) : premPoly1 (p.map g) (q.map g) = (premPoly1 p q).map g := by
  simp [premPoly1, premPoly1Aux_map]

theorem exists_quot_premPoly1Aux {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R)
    (n : ℕ) (p q : List A) (hq : 1 ≤ q.length) (hlen : p.length = q.length + n) :
    ∃ Q : Polynomial R,
      Polynomial.C (φ (q.getLastD 0) ^ (2 * (n + 1))) * evalPoly1 φ p =
        Q * evalPoly1 φ q + evalPoly1 φ (premPoly1Aux n p q) := by
  induction n generalizing p with
  | zero =>
    have hstep := evalPoly1_stepRedPoly1 φ p q hq (by omega)
    refine ⟨Polynomial.C (φ (q.getLastD 0) * φ (p.getLastD 0)) *
        Polynomial.X ^ (p.length - q.length), ?_⟩
    simp only [premPoly1Aux, hstep, Nat.zero_add, mul_one]
    ring
  | succ n ih =>
    have hstep := evalPoly1_stepRedPoly1 φ p q hq (by omega)
    have hlen' : (stepRedPoly1 p q).length = q.length + n := by
      rw [stepRedPoly1_length]; omega
    obtain ⟨Q', hQ'⟩ := ih (stepRedPoly1 p q) hlen'
    set b := φ (q.getLastD 0)
    set a := φ (p.getLastD 0)
    refine ⟨Q' + Polynomial.C (b ^ (2 * (n + 1))) *
        (Polynomial.C (b * a) * Polynomial.X ^ (p.length - q.length)), ?_⟩
    change Polynomial.C (b ^ (2 * (n + 2))) * evalPoly1 φ p =
      (Q' + Polynomial.C (b ^ (2 * (n + 1))) *
        (Polynomial.C (b * a) * Polynomial.X ^ (p.length - q.length))) * evalPoly1 φ q +
      evalPoly1 φ (premPoly1Aux n (stepRedPoly1 p q) q)
    have hpow : Polynomial.C (b ^ (2 * (n + 2))) =
        Polynomial.C (b ^ (2 * (n + 1))) * Polynomial.C (b ^ 2) := by
      rw [← map_mul]; congr 1; ring
    rw [hpow, mul_assoc]
    have h1 : Polynomial.C (b ^ (2 * (n + 1))) * (Polynomial.C (b ^ 2) * evalPoly1 φ p) =
        Polynomial.C (b ^ (2 * (n + 1))) * evalPoly1 φ (stepRedPoly1 p q) +
        Polynomial.C (b ^ (2 * (n + 1))) *
          (Polynomial.C (b * a) * Polynomial.X ^ (p.length - q.length)) * evalPoly1 φ q := by
      rw [hstep]; ring
    rw [h1, hQ']
    ring

theorem sign_eval_eq_sign_eval_premPoly1 {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (φ : A →+* R) (p q : List A) (hq : 1 ≤ q.length) (hle : q.length ≤ p.length)
    (hlast : φ (q.getLastD 0) ≠ 0) {r : R} (hroot : (evalPoly1 φ q).eval r = 0) :
    SignType.sign ((evalPoly1 φ p).eval r) =
      SignType.sign ((evalPoly1 φ (premPoly1 p q)).eval r) := by
  obtain ⟨Q, hQ⟩ := exists_quot_premPoly1Aux φ (p.length - q.length) p q hq (by omega)
  have hev := congrArg (fun f : Polynomial R ↦ f.eval r) hQ
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, hroot, mul_zero,
    zero_add] at hev
  change φ (q.getLastD 0) ^ (2 * (p.length - q.length + 1)) * (evalPoly1 φ p).eval r =
    (evalPoly1 φ (premPoly1 p q)).eval r at hev
  rw [← hev, sign_mul]
  have hpos : (0 : R) < φ (q.getLastD 0) ^ (2 * (p.length - q.length + 1)) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hlast) _
  rw [sign_pos hpos, one_mul]

end Poly1

/-! ### Part 2: Stratified Hörmander Closure with Explicit Index Backpointers -/

section Closure

/-- A finite list of symbolic univariate polynomials together with index backpointers for
`dropLast`, `derivPoly1`, and `premPoly1`. -/
structure ClosedSystem (A : Type*) where
  /-- List of symbolic univariate polynomials (coefficient lists). -/
  polys : List (List A)
  /-- Index of the leading-coefficient-dropped polynomial for entry `i`. -/
  dropIdx : ℕ → ℕ
  /-- Index of the formal derivative polynomial for entry `i`. -/
  derivIdx : ℕ → ℕ
  /-- Index of the pseudo-remainder of entry `i` modulo entry `j`. -/
  premIdx : ℕ → ℕ → ℕ

/-- Length-and-index metadata of a `ClosedSystem`, independent of the coefficient ring `A`. -/
structure SystemMeta where
  /-- Total number of polynomials in the system. -/
  size : ℕ
  /-- Formal coefficient-list length of entry `i`. -/
  len : ℕ → ℕ
  /-- Backpointer for leading-coefficient drops. -/
  dropIdx : ℕ → ℕ
  /-- Backpointer for formal derivatives. -/
  derivIdx : ℕ → ℕ
  /-- Backpointer for pseudo-remainders. -/
  premIdx : ℕ → ℕ → ℕ

/-- Extract coefficient-ring-independent `SystemMeta` from a `ClosedSystem`. -/
@[expose] def ClosedSystem.toMeta {A : Type*} (sys : ClosedSystem A) : SystemMeta where
  size := sys.polys.length
  len i := (sys.polys.getD i []).length
  dropIdx := sys.dropIdx
  derivIdx := sys.derivIdx
  premIdx := sys.premIdx

/-- Map all polynomial coefficients in a `ClosedSystem` along a ring homomorphism `g`. -/
@[expose] def mapClosedSystem {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (sys : ClosedSystem A) : ClosedSystem B where
  polys := sys.polys.map (List.map g)
  dropIdx := sys.dropIdx
  derivIdx := sys.derivIdx
  premIdx := sys.premIdx

theorem toMeta_mapClosedSystem {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (sys : ClosedSystem A) : (mapClosedSystem g sys).toMeta = sys.toMeta := by
  cases sys with | mk polys dropIdx derivIdx premIdx =>
  simp only [mapClosedSystem, ClosedSystem.toMeta, List.length_map]
  congr 1
  funext i
  by_cases h : i < polys.length
  · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.length_map,
      getD_eq_getElem _ _ h]
  · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega)]
    rfl

/-- Append leading-coefficient drops for every index in `xs` and record their backpointers. -/
@[expose] def closeLevelDrops {A : Type*} (xs : List ℕ) (sys : ClosedSystem A) : ClosedSystem A :=
  xs.foldl (fun s i ↦
    let idx := s.polys.length
    { s with
      polys := s.polys ++ [(s.polys.getD i []).dropLast]
      dropIdx := fun k ↦ if k == i then idx else s.dropIdx k }) sys

/-- Append formal derivatives for every index in `xs` and record their backpointers. -/
@[expose] def closeLevelDerivs {A : Type*} [CommRing A] (xs : List ℕ) (sys : ClosedSystem A) :
    ClosedSystem A :=
  xs.foldl (fun s i ↦
    let idx := s.polys.length
    { s with
      polys := s.polys ++ [derivPoly1 (s.polys.getD i [])]
      derivIdx := fun k ↦ if k == i then idx else s.derivIdx k }) sys

/-- Append pseudo-remainders for every index pair in `pairs` and record their backpointers. -/
@[expose] def closeLevelPrems {A : Type*} [CommRing A] (pairs : List (ℕ × ℕ))
    (sys : ClosedSystem A) : ClosedSystem A :=
  pairs.foldl (fun s pq ↦
    let idx := s.polys.length
    { s with
      polys := s.polys ++ [premPoly1 (s.polys.getD pq.1 []) (s.polys.getD pq.2 [])]
      premIdx := fun a b ↦ if a == pq.1 && b == pq.2 then idx else s.premIdx a b }) sys

/-- Close level `L = m + 2` (formal degree `m + 1`), adding only polynomials of length `m + 1`. -/
@[expose] def closeLevel {A : Type*} [CommRing A] (m : ℕ) (sys : ClosedSystem A) : ClosedSystem A :=
  let N := sys.polys.length
  let atL := (List.range N).filter (fun i ↦ (sys.polys.getD i []).length == m + 2)
  let geL := (List.range N).filter (fun i ↦ m + 2 ≤ (sys.polys.getD i []).length)
  let pairs := geL.flatMap fun i ↦ atL.map fun j ↦ (i, j)
  let s1 := closeLevelDrops atL sys
  let s2 := closeLevelDerivs atL s1
  closeLevelPrems pairs s2

/-- Iteratively close levels from formal degree `D` down to `1`. -/
@[expose] def hormanderCloseLoop {A : Type*} [CommRing A] : ℕ → ClosedSystem A → ClosedSystem A
  | 0, sys => sys
  | m + 1, sys => hormanderCloseLoop m (closeLevel m sys)

/-- Normalize input polynomials to length `≥ 1` (replacing `[]` with `[0]`) and construct their
Hörmander closure up to formal degree `D`. -/
@[expose] def buildClosedSystem {A : Type*} [CommRing A] (D : ℕ) (init : List (List A)) :
    ClosedSystem A :=
  let norm := init.map fun p ↦ if p.isEmpty then [0] else p
  hormanderCloseLoop D ⟨norm, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- Invariant stating that `sys` is Hörmander-closed for all lengths `> r + 1` up to `D + 1`. -/
structure IsClosedAbove {A : Type*} [CommRing A] (D r : ℕ) (sys : ClosedSystem A) :
    Prop where
  len_pos : ∀ i < sys.polys.length, 1 ≤ (sys.polys.getD i []).length
  len_le : ∀ i < sys.polys.length, (sys.polys.getD i []).length ≤ D + 1
  drop_ok : ∀ i < sys.polys.length, r + 2 ≤ (sys.polys.getD i []).length →
    sys.dropIdx i < sys.polys.length ∧
    sys.polys.getD (sys.dropIdx i) [] = (sys.polys.getD i []).dropLast
  deriv_ok : ∀ i < sys.polys.length, r + 2 ≤ (sys.polys.getD i []).length →
    sys.derivIdx i < sys.polys.length ∧
    sys.polys.getD (sys.derivIdx i) [] = derivPoly1 (sys.polys.getD i [])
  prem_ok : ∀ i < sys.polys.length, ∀ j < sys.polys.length,
    r + 2 ≤ (sys.polys.getD j []).length →
    (sys.polys.getD j []).length ≤ (sys.polys.getD i []).length →
    sys.premIdx i j < sys.polys.length ∧
    sys.polys.getD (sys.premIdx i j) [] = premPoly1 (sys.polys.getD i []) (sys.polys.getD j [])

theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h,
    getD_eq_getElem _ _ h]

theorem getD_append_singleton_self {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
  simp

theorem closeLevelDrops_spec {A : Type*} (L : ℕ) (hL : 1 ≤ L) (xs : List ℕ)
    (sys : ClosedSystem A)
    (hxs : ∀ i ∈ xs, i < sys.polys.length ∧ (sys.polys.getD i []).length = L + 1) :
    let s' := closeLevelDrops xs sys
    sys.polys.length ≤ s'.polys.length ∧
    (∀ k < sys.polys.length, s'.polys.getD k [] = sys.polys.getD k []) ∧
    (∀ k, sys.polys.length ≤ k → k < s'.polys.length → (s'.polys.getD k []).length = L) ∧
    (∀ i ∈ xs, s'.dropIdx i < s'.polys.length ∧
      s'.polys.getD (s'.dropIdx i) [] = (s'.polys.getD i []).dropLast) ∧
    (∀ i, i ∉ xs → s'.dropIdx i = sys.dropIdx i) ∧
    s'.derivIdx = sys.derivIdx ∧ s'.premIdx = sys.premIdx := by
  induction xs generalizing sys with
  | nil =>
    dsimp only [closeLevelDrops, List.foldl]
    refine ⟨le_refl _, fun _ _ ↦ rfl, fun k h1 h2 ↦ by omega, fun _ hi ↦ by simp at hi,
      fun _ _ ↦ rfl, rfl, rfl⟩
  | cons a xs ih =>
    let step : ClosedSystem A :=
      { sys with
        polys := sys.polys ++ [(sys.polys.getD a []).dropLast]
        dropIdx := fun k ↦ if k == a then sys.polys.length else sys.dropIdx k }
    have hs' : closeLevelDrops (a :: xs) sys = closeLevelDrops xs step := rfl
    dsimp only
    rw [hs']
    have ha := hxs a (List.mem_cons_self ..)
    have hstep_len : step.polys.length = sys.polys.length + 1 := by simp [step]
    have hxs' : ∀ i ∈ xs, i < step.polys.length ∧ (step.polys.getD i []).length = L + 1 := by
      intro i hi
      have h := hxs i (List.mem_cons_of_mem _ hi)
      refine ⟨by omega, ?_⟩
      rw [show step.polys.getD i [] = sys.polys.getD i [] from
        getD_append_left _ _ i [] h.1]
      exact h.2
    obtain ⟨hlen, hpref, hnew, hdrop, hnot, hder, hpr⟩ := ih step hxs'
    refine ⟨by omega, ?_, ?_, ?_, ?_, hder, hpr⟩
    · intro k hk
      rw [hpref k (by omega)]
      exact getD_append_left _ _ k [] hk
    · intro k hk1 hk2
      by_cases hk : k = sys.polys.length
      · subst hk
        rw [hpref _ (by omega)]
        change ((sys.polys ++ [(sys.polys.getD a []).dropLast]).getD sys.polys.length []).length = L
        rw [getD_append_singleton_self, List.length_dropLast, ha.2]
        omega
      · exact hnew k (by omega) hk2
    · intro i hi
      rcases List.mem_cons.1 hi with hia | hmem
      · subst hia
        by_cases hax : i ∈ xs
        · exact hdrop i hax
        · rw [hnot i hax]
          have hd : step.dropIdx i = sys.polys.length := by simp [step]
          rw [hd]
          refine ⟨by omega, ?_⟩
          rw [hpref sys.polys.length (by omega), hpref i (by omega)]
          change (sys.polys ++ [(sys.polys.getD i []).dropLast]).getD sys.polys.length [] =
            ((sys.polys ++ [(sys.polys.getD i []).dropLast]).getD i []).dropLast
          rw [getD_append_singleton_self, getD_append_left _ _ i [] ha.1]
      · exact hdrop i hmem
    · intro i hi
      have h1 : i ≠ a := fun h ↦ hi (h ▸ List.mem_cons_self ..)
      have h2 : i ∉ xs := fun h ↦ hi (List.mem_cons_of_mem _ h)
      rw [hnot i h2]
      simp [step, h1]

theorem closeLevelDerivs_spec {A : Type*} [CommRing A] (L : ℕ) (xs : List ℕ)
    (sys : ClosedSystem A)
    (hxs : ∀ i ∈ xs, i < sys.polys.length ∧ (sys.polys.getD i []).length = L + 1) :
    let s' := closeLevelDerivs xs sys
    sys.polys.length ≤ s'.polys.length ∧
    (∀ k < sys.polys.length, s'.polys.getD k [] = sys.polys.getD k []) ∧
    (∀ k, sys.polys.length ≤ k → k < s'.polys.length → (s'.polys.getD k []).length = L) ∧
    (∀ i ∈ xs, s'.derivIdx i < s'.polys.length ∧
      s'.polys.getD (s'.derivIdx i) [] = derivPoly1 (s'.polys.getD i [])) ∧
    (∀ i, i ∉ xs → s'.derivIdx i = sys.derivIdx i) ∧
    s'.dropIdx = sys.dropIdx ∧ s'.premIdx = sys.premIdx := by
  induction xs generalizing sys with
  | nil =>
    dsimp only [closeLevelDerivs, List.foldl]
    refine ⟨le_refl _, fun _ _ ↦ rfl, fun k h1 h2 ↦ by omega, fun _ hi ↦ by simp at hi,
      fun _ _ ↦ rfl, rfl, rfl⟩
  | cons a xs ih =>
    let step : ClosedSystem A :=
      { sys with
        polys := sys.polys ++ [derivPoly1 (sys.polys.getD a [])]
        derivIdx := fun k ↦ if k == a then sys.polys.length else sys.derivIdx k }
    have hs' : closeLevelDerivs (a :: xs) sys = closeLevelDerivs xs step := rfl
    dsimp only
    rw [hs']
    have ha := hxs a (List.mem_cons_self ..)
    have hstep_len : step.polys.length = sys.polys.length + 1 := by simp [step]
    have hxs' : ∀ i ∈ xs, i < step.polys.length ∧ (step.polys.getD i []).length = L + 1 := by
      intro i hi
      have h := hxs i (List.mem_cons_of_mem _ hi)
      refine ⟨by omega, ?_⟩
      rw [show step.polys.getD i [] = sys.polys.getD i [] from
        getD_append_left _ _ i [] h.1]
      exact h.2
    obtain ⟨hlen, hpref, hnew, hder, hnot, hdr, hpr⟩ := ih step hxs'
    refine ⟨by omega, ?_, ?_, ?_, ?_, hdr, hpr⟩
    · intro k hk
      rw [hpref k (by omega)]
      exact getD_append_left _ _ k [] hk
    · intro k hk1 hk2
      by_cases hk : k = sys.polys.length
      · subst hk
        rw [hpref _ (by omega)]
        change ((sys.polys ++ [derivPoly1 (sys.polys.getD a [])]).getD sys.polys.length []).length =
          L
        rw [getD_append_singleton_self, derivPoly1_length, ha.2]
        omega
      · exact hnew k (by omega) hk2
    · intro i hi
      rcases List.mem_cons.1 hi with hia | hmem
      · subst hia
        by_cases hax : i ∈ xs
        · exact hder i hax
        · rw [hnot i hax]
          have hd : step.derivIdx i = sys.polys.length := by simp [step]
          rw [hd]
          refine ⟨by omega, ?_⟩
          rw [hpref sys.polys.length (by omega), hpref i (by omega)]
          change (sys.polys ++ [derivPoly1 (sys.polys.getD i [])]).getD sys.polys.length [] =
            derivPoly1 ((sys.polys ++ [derivPoly1 (sys.polys.getD i [])]).getD i [])
          rw [getD_append_singleton_self, getD_append_left _ _ i [] ha.1]
      · exact hder i hmem
    · intro i hi
      have h1 : i ≠ a := fun h ↦ hi (h ▸ List.mem_cons_self ..)
      have h2 : i ∉ xs := fun h ↦ hi (List.mem_cons_of_mem _ h)
      rw [hnot i h2]
      simp [step, h1]

theorem closeLevelPrems_spec {A : Type*} [CommRing A] (L : ℕ) (hL : 1 ≤ L)
    (pairs : List (ℕ × ℕ)) (sys : ClosedSystem A)
    (hpairs : ∀ pq ∈ pairs, pq.1 < sys.polys.length ∧ pq.2 < sys.polys.length ∧
      (sys.polys.getD pq.2 []).length = L + 1 ∧
      L + 1 ≤ (sys.polys.getD pq.1 []).length) :
    let s' := closeLevelPrems pairs sys
    sys.polys.length ≤ s'.polys.length ∧
    (∀ k < sys.polys.length, s'.polys.getD k [] = sys.polys.getD k []) ∧
    (∀ k, sys.polys.length ≤ k → k < s'.polys.length → (s'.polys.getD k []).length = L) ∧
    (∀ pq ∈ pairs, s'.premIdx pq.1 pq.2 < s'.polys.length ∧
      s'.polys.getD (s'.premIdx pq.1 pq.2) [] =
        premPoly1 (s'.polys.getD pq.1 []) (s'.polys.getD pq.2 [])) ∧
    (∀ a b, (a, b) ∉ pairs → s'.premIdx a b = sys.premIdx a b) ∧
    s'.dropIdx = sys.dropIdx ∧ s'.derivIdx = sys.derivIdx := by
  induction pairs generalizing sys with
  | nil =>
    dsimp only [closeLevelPrems, List.foldl]
    refine ⟨le_refl _, fun _ _ ↦ rfl, fun k h1 h2 ↦ by omega, fun _ hi ↦ by simp at hi,
      fun _ _ _ ↦ rfl, rfl, rfl⟩
  | cons pq pairs ih =>
    let step : ClosedSystem A :=
      { sys with
        polys := sys.polys ++ [premPoly1 (sys.polys.getD pq.1 []) (sys.polys.getD pq.2 [])]
        premIdx := fun a b ↦
          if a == pq.1 && b == pq.2 then sys.polys.length else sys.premIdx a b }
    have hs' : closeLevelPrems (pq :: pairs) sys = closeLevelPrems pairs step := rfl
    dsimp only
    rw [hs']
    have hpq := hpairs pq (List.mem_cons_self ..)
    have hstep_len : step.polys.length = sys.polys.length + 1 := by simp [step]
    have hpairs' : ∀ rs ∈ pairs, rs.1 < step.polys.length ∧ rs.2 < step.polys.length ∧
        (step.polys.getD rs.2 []).length = L + 1 ∧
        L + 1 ≤ (step.polys.getD rs.1 []).length := by
      intro rs hrs
      have h := hpairs rs (List.mem_cons_of_mem _ hrs)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [show step.polys.getD rs.2 [] = sys.polys.getD rs.2 [] from
          getD_append_left _ _ rs.2 [] h.2.1]
        exact h.2.2.1
      · rw [show step.polys.getD rs.1 [] = sys.polys.getD rs.1 [] from
          getD_append_left _ _ rs.1 [] h.1]
        exact h.2.2.2
    obtain ⟨hlen, hpref, hnew, hpr, hnot, hdr, hder⟩ := ih step hpairs'
    refine ⟨by omega, ?_, ?_, ?_, ?_, hdr, hder⟩
    · intro k hk
      rw [hpref k (by omega)]
      exact getD_append_left _ _ k [] hk
    · intro k hk1 hk2
      by_cases hk : k = sys.polys.length
      · subst hk
        rw [hpref _ (by omega)]
        change ((sys.polys ++ [premPoly1 (sys.polys.getD pq.1 [])
          (sys.polys.getD pq.2 [])]).getD sys.polys.length []).length = L
        rw [getD_append_singleton_self, premPoly1_length _ _ (by omega) (by omega), hpq.2.2.1]
        omega
      · exact hnew k (by omega) hk2
    · intro rs hrs
      rcases List.mem_cons.1 hrs with hrs_eq | hmem
      · subst hrs_eq
        by_cases hmem2 : rs ∈ pairs
        · exact hpr rs hmem2
        · rw [hnot rs.1 rs.2 hmem2]
          have hd : step.premIdx rs.1 rs.2 = sys.polys.length := by simp [step]
          rw [hd]
          refine ⟨by omega, ?_⟩
          rw [hpref sys.polys.length (by omega), hpref rs.1 (by omega), hpref rs.2 (by omega)]
          change (sys.polys ++ [premPoly1 (sys.polys.getD rs.1 [])
            (sys.polys.getD rs.2 [])]).getD sys.polys.length [] =
            premPoly1 ((sys.polys ++ [premPoly1 (sys.polys.getD rs.1 [])
              (sys.polys.getD rs.2 [])]).getD rs.1 [])
              ((sys.polys ++ [premPoly1 (sys.polys.getD rs.1 [])
              (sys.polys.getD rs.2 [])]).getD rs.2 [])
          rw [getD_append_singleton_self, getD_append_left _ _ rs.1 [] hpq.1,
            getD_append_left _ _ rs.2 [] hpq.2.1]
      · exact hpr rs hmem
    · intro a b hab
      have h1 : (a, b) ≠ pq := fun h ↦ hab (h ▸ List.mem_cons_self ..)
      have h2 : (a, b) ∉ pairs := fun h ↦ hab (List.mem_cons_of_mem _ h)
      rw [hnot a b h2]
      simp only [step]
      have hcond : (a == pq.1 && b == pq.2) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_contra h
        push Not at h
        exact h1 (Prod.ext h.1 h.2)
      rw [hcond]; rfl

private theorem isClosedAbove_closeLevel {A : Type*} [CommRing A] {D m : ℕ} (hm : m < D)
    {sys : ClosedSystem A} (h : IsClosedAbove D (m + 1) sys) :
    IsClosedAbove D m (closeLevel m sys) ∧
    sys.polys.length ≤ (closeLevel m sys).polys.length ∧
    (∀ k < sys.polys.length, (closeLevel m sys).polys.getD k [] = sys.polys.getD k []) := by
  dsimp only [closeLevel]
  set N := sys.polys.length
  set atL := (List.range N).filter (fun i ↦ (sys.polys.getD i []).length == m + 2)
  set geL := (List.range N).filter (fun i ↦ m + 2 ≤ (sys.polys.getD i []).length)
  set pairs := geL.flatMap fun i ↦ atL.map fun j ↦ (i, j)
  have hatL : ∀ i ∈ atL, i < N ∧ (sys.polys.getD i []).length = m + 2 := by
    intro i hi
    simp only [atL, List.mem_filter, List.mem_range, beq_iff_eq] at hi
    exact hi
  obtain ⟨hl1, hp1, hn1, hd1, hnot1, hder1, hpr1⟩ :=
    closeLevelDrops_spec (m + 1) (Nat.succ_pos m) atL sys hatL
  set s1 := closeLevelDrops atL sys
  have hatL1 : ∀ i ∈ atL, i < s1.polys.length ∧ (s1.polys.getD i []).length = m + 2 := by
    intro i hi
    have h0 := hatL i hi
    exact ⟨by omega, by rw [hp1 i h0.1]; exact h0.2⟩
  obtain ⟨hl2, hp2, hn2, hder2, hnot2, hd2, hpr2⟩ := closeLevelDerivs_spec (m + 1) atL s1 hatL1
  set s2 := closeLevelDerivs atL s1
  have hpairs2 : ∀ pq ∈ pairs, pq.1 < s2.polys.length ∧ pq.2 < s2.polys.length ∧
      (s2.polys.getD pq.2 []).length = m + 2 ∧ m + 2 ≤ (s2.polys.getD pq.1 []).length := by
    intro pq hpq
    simp only [pairs, List.mem_flatMap, List.mem_map, geL, atL, List.mem_filter, List.mem_range,
      decide_eq_true_eq, beq_iff_eq] at hpq
    rcases hpq with ⟨i, ⟨hiN, hiL⟩, j, ⟨hjN, hjL⟩, hEq⟩
    cases hEq
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hp2 j (by omega), hp1 j hjN]; exact hjL
    · rw [hp2 i (by omega), hp1 i hiN]; exact hiL
  obtain ⟨hl3, hp3, hn3, hpr3, hnot3, hd3, hder3⟩ :=
    closeLevelPrems_spec (m + 1) (Nat.succ_pos m) pairs s2 hpairs2
  set s3 := closeLevelPrems pairs s2
  have hpref : ∀ k < N, s3.polys.getD k [] = sys.polys.getD k [] := fun k hk ↦ by
    rw [hp3 k (by omega), hp2 k (by omega), hp1 k hk]
  have hnewlen : ∀ k, N ≤ k → k < s3.polys.length → (s3.polys.getD k []).length = m + 1 := by
    intro k hk1 hk2
    by_cases h1 : k < s1.polys.length
    · rw [hp3 k (by omega), hp2 k (by omega)]; exact hn1 k hk1 h1
    · by_cases h2 : k < s2.polys.length
      · rw [hp3 k h2]; exact hn2 k (by omega) h2
      · exact hn3 k (by omega) hk2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by omega, hpref⟩
  · intro i hi
    by_cases hN : i < N
    · rw [hpref i hN]; exact h.len_pos i hN
    · rw [hnewlen i (by omega) hi]; omega
  · intro i hi
    by_cases hN : i < N
    · rw [hpref i hN]; exact h.len_le i hN
    · rw [hnewlen i (by omega) hi]; omega
  · intro i hi hlen
    have hiN : i < N := by
      by_contra hge
      have := hnewlen i (by omega) hi
      omega
    rw [hpref i hiN] at hlen
    rw [hd3, hd2]
    by_cases hEq : (sys.polys.getD i []).length = m + 2
    · have hi_mem : i ∈ atL := by
        simp only [atL, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hiN, hEq⟩
      obtain ⟨hidx, hval⟩ := hd1 i hi_mem
      refine ⟨by omega, ?_⟩
      rw [hp3 _ (by omega), hp2 _ (by omega), hval, hp1 i hiN, hpref i hiN]
    · have hgt : (m + 1) + 2 ≤ (sys.polys.getD i []).length := by omega
      have hnot_mem : i ∉ atL := by
        simp only [atL, List.mem_filter, List.mem_range, beq_iff_eq]; omega
      rw [hnot1 i hnot_mem]
      obtain ⟨hidx, hval⟩ := h.drop_ok i hiN hgt
      refine ⟨by omega, ?_⟩
      rw [hpref _ hidx, hpref i hiN, hval]
  · intro i hi hlen
    have hiN : i < N := by
      by_contra hge
      have := hnewlen i (by omega) hi
      omega
    rw [hpref i hiN] at hlen
    rw [hder3]
    by_cases hEq : (sys.polys.getD i []).length = m + 2
    · have hi_mem : i ∈ atL := by
        simp only [atL, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hiN, hEq⟩
      obtain ⟨hidx, hval⟩ := hder2 i hi_mem
      refine ⟨by omega, ?_⟩
      rw [hp3 _ hidx, hval, hp2 i (by omega), hp1 i hiN, hpref i hiN]
    · have hgt : (m + 1) + 2 ≤ (sys.polys.getD i []).length := by omega
      have hnot_mem : i ∉ atL := by
        simp only [atL, List.mem_filter, List.mem_range, beq_iff_eq]; omega
      rw [hnot2 i hnot_mem, hder1]
      obtain ⟨hidx, hval⟩ := h.deriv_ok i hiN hgt
      refine ⟨by omega, ?_⟩
      rw [hpref _ hidx, hpref i hiN, hval]
  · intro i hi j hj hjlen hij
    have hjN : j < N := by
      by_contra hge
      have := hnewlen j (by omega) hj
      omega
    have hiN : i < N := by
      by_contra hge
      have := hnewlen i (by omega) hi
      omega
    rw [hpref j hjN] at hjlen hij
    rw [hpref i hiN] at hij
    by_cases hEq : (sys.polys.getD j []).length = m + 2
    · have hp_mem : (i, j) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map, geL, atL, List.mem_filter,
          List.mem_range, decide_eq_true_eq, beq_iff_eq]
        exact ⟨i, ⟨hiN, by omega⟩, j, ⟨hjN, hEq⟩, rfl⟩
      exact hpr3 (i, j) hp_mem
    · have hgt : (m + 1) + 2 ≤ (sys.polys.getD j []).length := by omega
      have hnot_mem : (i, j) ∉ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map, geL, atL, List.mem_filter,
          List.mem_range, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨i', _, j', ⟨_, hj'⟩, hpair⟩
        cases hpair
        omega
      rw [hnot3 i j hnot_mem, hpr2, hpr1]
      obtain ⟨hidx, hval⟩ := h.prem_ok i hiN j hjN hgt hij
      refine ⟨by omega, ?_⟩
      rw [hpref _ hidx, hpref i hiN, hpref j hjN, hval]

private theorem isClosedAbove_hormanderCloseLoop {A : Type*} [CommRing A] (D : ℕ) :
    ∀ r ≤ D, ∀ sys : ClosedSystem A, IsClosedAbove D r sys →
      IsClosedAbove D 0 (hormanderCloseLoop r sys) ∧
      sys.polys.length ≤ (hormanderCloseLoop r sys).polys.length ∧
      (∀ k < sys.polys.length,
        (hormanderCloseLoop r sys).polys.getD k [] = sys.polys.getD k [])
  | 0, _, sys, h => ⟨h, le_refl _, fun _ _ ↦ rfl⟩
  | r + 1, hr, sys, h => by
    obtain ⟨h1, hlen1, hpref1⟩ := isClosedAbove_closeLevel (by omega : r < D) h
    obtain ⟨h2, hlen2, hpref2⟩ :=
      isClosedAbove_hormanderCloseLoop D r (by omega) (closeLevel r sys) h1
    refine ⟨h2, le_trans hlen1 hlen2, fun k hk ↦ ?_⟩
    rw [hormanderCloseLoop, hpref2 k (by omega), hpref1 k hk]

theorem isClosed_buildClosedSystem {A : Type*} [CommRing A] (D : ℕ) (init : List (List A))
    (hdeg : ∀ p ∈ init, p.length ≤ D + 1) :
    IsClosedAbove D 0 (buildClosedSystem D init) ∧
    init.length ≤ (buildClosedSystem D init).polys.length ∧
    ∀ k < init.length,
      (buildClosedSystem D init).polys.getD k [] =
        if (init.getD k []).isEmpty then [0] else init.getD k [] := by
  let norm := init.map fun p ↦ if p.isEmpty then [0] else p
  let base : ClosedSystem A := ⟨norm, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩
  have hbase : IsClosedAbove D D base := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [base, norm, List.length_map] at hi
      rw [getD_eq_getElem _ _ (by simp [base, norm, hi])]
      simp only [base, norm, List.getElem_map]
      split_ifs with he
      · simp
      · cases h : init[i] with
        | nil => simp [h] at he
        | cons _ _ => simp
    · intro i hi
      simp only [base, norm, List.length_map] at hi
      rw [getD_eq_getElem _ _ (by simp [base, norm, hi])]
      simp only [base, norm, List.getElem_map]
      split_ifs
      · simp
      · exact hdeg init[i] (List.getElem_mem hi)
    · intro i hi hlen
      have hle : (base.polys.getD i []).length ≤ D + 1 := by
        simp only [base, norm, List.length_map] at hi
        rw [getD_eq_getElem _ _ (by simp [base, norm, hi])]
        simp only [base, norm, List.getElem_map]
        split_ifs
        · simp
        · exact hdeg init[i] (List.getElem_mem hi)
      omega
    · intro i hi hlen
      have hle : (base.polys.getD i []).length ≤ D + 1 := by
        simp only [base, norm, List.length_map] at hi
        rw [getD_eq_getElem _ _ (by simp [base, norm, hi])]
        simp only [base, norm, List.getElem_map]
        split_ifs
        · simp
        · exact hdeg init[i] (List.getElem_mem hi)
      omega
    · intro i hi j hj hjlen _
      have hle : (base.polys.getD j []).length ≤ D + 1 := by
        simp only [base, norm, List.length_map] at hj
        rw [getD_eq_getElem _ _ (by simp [base, norm, hj])]
        simp only [base, norm, List.getElem_map]
        split_ifs
        · simp
        · exact hdeg init[j] (List.getElem_mem hj)
      omega
  obtain ⟨hclosed, hlen, hpref⟩ := isClosedAbove_hormanderCloseLoop D D (le_refl D) base hbase
  refine ⟨hclosed, by simpa [buildClosedSystem, base, norm] using hlen, fun k hk ↦ ?_⟩
  rw [buildClosedSystem, hpref k (by simpa [base, norm] using hk)]
  change norm.getD k [] = _
  rw [getD_eq_getElem _ _ (by simpa [norm] using hk),
    getD_eq_getElem _ _ hk]
  simp [norm]

theorem closeLevelDrops_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (xs : List ℕ)
    (sys : ClosedSystem A) :
    closeLevelDrops xs (mapClosedSystem g sys) = mapClosedSystem g (closeLevelDrops xs sys) := by
  induction xs generalizing sys with
  | nil => rfl
  | cons a xs ih =>
    let stepA : ClosedSystem A :=
      { sys with
        polys := sys.polys ++ [(sys.polys.getD a []).dropLast]
        dropIdx := fun k ↦ if k == a then sys.polys.length else sys.dropIdx k }
    let stepB : ClosedSystem B :=
      { mapClosedSystem g sys with
        polys := (mapClosedSystem g sys).polys ++
          [((mapClosedSystem g sys).polys.getD a []).dropLast]
        dropIdx := fun k ↦ if k == a then (mapClosedSystem g sys).polys.length
          else (mapClosedSystem g sys).dropIdx k }
    change closeLevelDrops xs stepB = mapClosedSystem g (closeLevelDrops xs stepA)
    have hstep : stepB = mapClosedSystem g stepA := by
      simp only [stepA, stepB, mapClosedSystem, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      have hget : (sys.polys.map (List.map g)).getD a [] = (sys.polys.getD a []).map g := by
        by_cases h : a < sys.polys.length
        · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
            getD_eq_getElem _ _ h]
        · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega),
            List.map_nil]
      rw [hget, List.map_dropLast]
    rw [hstep, ih stepA]

theorem closeLevelDerivs_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (xs : List ℕ) (sys : ClosedSystem A) :
    closeLevelDerivs xs (mapClosedSystem g sys) = mapClosedSystem g (closeLevelDerivs xs sys) := by
  induction xs generalizing sys with
  | nil => rfl
  | cons a xs ih =>
    let stepA : ClosedSystem A :=
      { sys with
        polys := sys.polys ++ [derivPoly1 (sys.polys.getD a [])]
        derivIdx := fun k ↦ if k == a then sys.polys.length else sys.derivIdx k }
    let stepB : ClosedSystem B :=
      { mapClosedSystem g sys with
        polys := (mapClosedSystem g sys).polys ++
          [derivPoly1 ((mapClosedSystem g sys).polys.getD a [])]
        derivIdx := fun k ↦ if k == a then (mapClosedSystem g sys).polys.length
          else (mapClosedSystem g sys).derivIdx k }
    change closeLevelDerivs xs stepB = mapClosedSystem g (closeLevelDerivs xs stepA)
    have hstep : stepB = mapClosedSystem g stepA := by
      simp only [stepA, stepB, mapClosedSystem, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      have hget : (sys.polys.map (List.map g)).getD a [] = (sys.polys.getD a []).map g := by
        by_cases h : a < sys.polys.length
        · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
            getD_eq_getElem _ _ h]
        · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega),
            List.map_nil]
      rw [hget, derivPoly1_map]
    rw [hstep, ih stepA]

theorem closeLevelPrems_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (pairs : List (ℕ × ℕ)) (sys : ClosedSystem A) :
    closeLevelPrems pairs (mapClosedSystem g sys) =
      mapClosedSystem g (closeLevelPrems pairs sys) := by
  induction pairs generalizing sys with
  | nil => rfl
  | cons pq pairs ih =>
    have hget : ∀ k, (sys.polys.map (List.map g)).getD k [] = (sys.polys.getD k []).map g := by
      intro k
      by_cases h : k < sys.polys.length
      · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
          getD_eq_getElem _ _ h]
      · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega),
          List.map_nil]
    let stepA : ClosedSystem A :=
      { sys with
        polys := sys.polys ++
          [premPoly1 (sys.polys.getD pq.1 []) (sys.polys.getD pq.2 [])]
        premIdx := fun a b ↦
          if a == pq.1 && b == pq.2 then sys.polys.length else sys.premIdx a b }
    let stepB : ClosedSystem B :=
      { mapClosedSystem g sys with
        polys := (mapClosedSystem g sys).polys ++
          [premPoly1 ((mapClosedSystem g sys).polys.getD pq.1 [])
            ((mapClosedSystem g sys).polys.getD pq.2 [])]
        premIdx := fun a b ↦
          if a == pq.1 && b == pq.2 then (mapClosedSystem g sys).polys.length
          else (mapClosedSystem g sys).premIdx a b }
    change closeLevelPrems pairs stepB = mapClosedSystem g (closeLevelPrems pairs stepA)
    have hstep : stepB = mapClosedSystem g stepA := by
      simp only [stepA, stepB, mapClosedSystem, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      rw [hget pq.1, hget pq.2, premPoly1_map]
    rw [hstep, ih stepA]

theorem closeLevel_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (m : ℕ) (sys : ClosedSystem A) :
    closeLevel m (mapClosedSystem g sys) = mapClosedSystem g (closeLevel m sys) := by
  have hlen : ∀ k, ((mapClosedSystem g sys).polys.getD k []).length =
      (sys.polys.getD k []).length := fun k ↦ by
    have := congrArg (fun M : SystemMeta ↦ M.len k) (toMeta_mapClosedSystem g sys)
    exact this
  have hsz : (mapClosedSystem g sys).polys.length = sys.polys.length := by
    simp [mapClosedSystem]
  dsimp only [closeLevel]
  rw [hsz]
  have hf1 : (List.range sys.polys.length).filter
      (fun i ↦ ((mapClosedSystem g sys).polys.getD i []).length == m + 2) =
      (List.range sys.polys.length).filter
        (fun i ↦ (sys.polys.getD i []).length == m + 2) := by
    congr 1; funext i; rw [hlen i]
  have hf2 : (List.range sys.polys.length).filter
      (fun i ↦ m + 2 ≤ ((mapClosedSystem g sys).polys.getD i []).length) =
      (List.range sys.polys.length).filter
        (fun i ↦ m + 2 ≤ (sys.polys.getD i []).length) := by
    congr 1; funext i; rw [hlen i]
  rw [hf1, hf2]
  exact (congrArg (closeLevelPrems _)
    (congrArg (closeLevelDerivs _) (closeLevelDrops_map g _ sys))).trans
    ((congrArg (closeLevelPrems _) (closeLevelDerivs_map g _ _)).trans
      (closeLevelPrems_map g _ _))

theorem buildClosedSystem_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : ℕ) (init : List (List A)) :
    buildClosedSystem D (init.map (List.map g)) =
      mapClosedSystem g (buildClosedSystem D init) := by
  have hnorm : (init.map (List.map g)).map (fun p ↦ if p.isEmpty then [0] else p) =
      (init.map (fun p ↦ if p.isEmpty then [0] else p)).map (List.map g) := by
    induction init with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, ih]
      cases p with
      | nil => simp
      | cons a l => simp
  have hloop : ∀ r (sys : ClosedSystem A),
      hormanderCloseLoop r (mapClosedSystem g sys) =
        mapClosedSystem g (hormanderCloseLoop r sys) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro sys
      simp only [hormanderCloseLoop, closeLevel_map, ih]
  simp only [buildClosedSystem, hnorm]
  exact hloop D ⟨init.map (fun p ↦ if p.isEmpty then [0] else p),
    fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩

end Closure

/-- Computable ring operations record (zero `Classical`) for executing `buildClosedSystem` on
`RatPoly n` directly. -/
structure CompRingOps (A : Type*) where
  /-- Additive identity element. -/
  zero : A
  /-- Binary addition. -/
  add : A → A → A
  /-- Binary subtraction. -/
  sub : A → A → A
  /-- Binary multiplication. -/
  mul : A → A → A
  /-- Natural-number cast into `A`. -/
  natCast : ℕ → A

/-- Computable symbolic derivative using `CompRingOps`. -/
@[expose] def derivPoly1C {A : Type*} (ops : CompRingOps A) (cs : List A) : List A :=
  List.ofFn fun i : Fin (cs.length - 1) ↦
    ops.mul (ops.natCast (i.1 + 1)) (cs.getD (i.1 + 1) ops.zero)

/-- Computable even-power single-step reduction using `CompRingOps`. -/
@[expose] def stepRedPoly1C {A : Type*} (ops : CompRingOps A) (p q : List A) : List A :=
  let a := p.getLastD ops.zero
  let b := q.getLastD ops.zero
  let s := p.length - q.length
  List.ofFn fun i : Fin (p.length - 1) ↦
    ops.sub (ops.mul (ops.mul b b) (p.getD i.1 ops.zero))
      (if s ≤ i.1 then ops.mul (ops.mul b a) (q.getD (i.1 - s) ops.zero) else ops.zero)

/-- Computable auxiliary recursion for even-power pseudo-remainder reduction. -/
@[expose] def premPoly1AuxC {A : Type*} (ops : CompRingOps A) : ℕ → List A → List A → List A
  | 0, p, q => stepRedPoly1C ops p q
  | n + 1, p, q => premPoly1AuxC ops n (stepRedPoly1C ops p q) q

/-- Computable iterated even-power pseudo-remainder using `CompRingOps`. -/
@[expose] def premPoly1C {A : Type*} (ops : CompRingOps A) (p q : List A) : List A :=
  premPoly1AuxC ops (p.length - q.length) p q

/-- Computable derivative closure pass at a level using `CompRingOps`. -/
@[expose] def closeLevelDerivsC {A : Type*} (ops : CompRingOps A) (xs : List ℕ)
    (sys : ClosedSystem A) : ClosedSystem A :=
  xs.foldl (fun s i ↦
    let idx := s.polys.length
    { s with
      polys := s.polys ++ [derivPoly1C ops (s.polys.getD i [])]
      derivIdx := fun k ↦ if k == i then idx else s.derivIdx k }) sys

/-- Computable pseudo-remainder closure pass at a level using `CompRingOps`. -/
@[expose] def closeLevelPremsC {A : Type*} (ops : CompRingOps A) (pairs : List (ℕ × ℕ))
    (sys : ClosedSystem A) : ClosedSystem A :=
  pairs.foldl (fun s pq ↦
    let idx := s.polys.length
    { s with
      polys := s.polys ++ [premPoly1C ops (s.polys.getD pq.1 []) (s.polys.getD pq.2 [])]
      premIdx := fun a b ↦ if a == pq.1 && b == pq.2 then idx else s.premIdx a b }) sys

/-- Computable single-level Hörmander closure step using `CompRingOps`. -/
@[expose] def closeLevelC {A : Type*} (ops : CompRingOps A) (m : ℕ) (sys : ClosedSystem A) :
    ClosedSystem A :=
  let N := sys.polys.length
  let atL := (List.range N).filter (fun i ↦ (sys.polys.getD i []).length == m + 2)
  let geL := (List.range N).filter (fun i ↦ m + 2 ≤ (sys.polys.getD i []).length)
  let pairs := geL.flatMap fun i ↦ atL.map fun j ↦ (i, j)
  let s1 := closeLevelDrops atL sys
  let s2 := closeLevelDerivsC ops atL s1
  closeLevelPremsC ops pairs s2

/-- Computable level-closure loop from formal degree `D` down to `1`. -/
@[expose] def hormanderCloseLoopC {A : Type*} (ops : CompRingOps A) :
    ℕ → ClosedSystem A → ClosedSystem A
  | 0, sys => sys
  | m + 1, sys => hormanderCloseLoopC ops m (closeLevelC ops m sys)

/-- Computable Hörmander closure builder using `CompRingOps`. -/
@[expose] def buildClosedSystemC {A : Type*} (ops : CompRingOps A) (D : ℕ) (init : List (List A)) :
    ClosedSystem A :=
  let norm := init.map fun p ↦ if p.isEmpty then [ops.zero] else p
  hormanderCloseLoopC ops D ⟨norm, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- Map all polynomial coefficients in a `ClosedSystem` along an arbitrary function `f`. -/
@[expose] def mapClosedSystemFn {A B : Type*} (f : A → B) (sys : ClosedSystem A) :
    ClosedSystem B where
  polys := sys.polys.map (List.map f)
  dropIdx := sys.dropIdx
  derivIdx := sys.derivIdx
  premIdx := sys.premIdx

theorem toMeta_mapClosedSystemFn {A B : Type*} (f : A → B) (sys : ClosedSystem A) :
    (mapClosedSystemFn f sys).toMeta = sys.toMeta := by
  cases sys with | mk polys dropIdx derivIdx premIdx =>
  simp only [mapClosedSystemFn, ClosedSystem.toMeta, List.length_map]
  congr 1
  funext i
  by_cases h : i < polys.length
  · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.length_map,
      getD_eq_getElem _ _ h]
  · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega)]
    rfl

theorem buildClosedSystemC_map {A B : Type*} [CommRing B] (ops : CompRingOps A)
    (f : A → B)
    (hzero : f ops.zero = 0)
    (hsub : ∀ a b, f (ops.sub a b) = f a - f b)
    (hmul : ∀ a b, f (ops.mul a b) = f a * f b)
    (hnat : ∀ k, f (ops.natCast k) = (k : B))
    (D : ℕ) (init : List (List A)) :
    mapClosedSystemFn f (buildClosedSystemC ops D init) =
      buildClosedSystem D (init.map (List.map f)) := by
  have hgetD : ∀ (l : List A) (k : ℕ), (l.map f).getD k 0 = f (l.getD k ops.zero) := by
    intro l k
    by_cases h : k < l.length
    · rw [getD_eq_getElem _ _ (by simpa using h), List.getElem_map, getD_eq_getElem _ _ h]
    · rw [getD_eq_default _ _ (by simp; omega), getD_eq_default _ _ (by omega), hzero]
  have hgetLastD : ∀ (l : List A), (l.map f).getLastD 0 = f (l.getLastD ops.zero) := by
    intro l
    by_cases h : 0 < l.length
    · rw [getLastD_eq_getD (l.map f) 0 (by simpa using h), List.length_map,
        hgetD, ← getLastD_eq_getD l ops.zero h]
    · cases l with
      | nil => simp [hzero]
      | cons _ _ => simp at h
  have hderiv : ∀ l : List A, (derivPoly1C ops l).map f = derivPoly1 (l.map f) := by
    intro l
    apply List.ext_getElem
    · simp [derivPoly1C, derivPoly1]
    · intro i h1 h2
      simp only [derivPoly1C, derivPoly1, List.getElem_map, List.getElem_ofFn, hmul, hnat, hgetD]
  have hstep : ∀ p q : List A,
      (stepRedPoly1C ops p q).map f = stepRedPoly1 (p.map f) (q.map f) := by
    intro p q
    apply List.ext_getElem
    · simp [stepRedPoly1C, stepRedPoly1]
    · intro i h1 h2
      simp only [stepRedPoly1C, stepRedPoly1, List.getElem_map, List.getElem_ofFn, List.length_map,
        hsub, hmul, hgetLastD, hgetD, Fin.val_cast]
      split_ifs
      · simp only [hmul]
      · simp only [hzero]
  have hpremAux : ∀ n p q,
      (premPoly1AuxC ops n p q).map f = premPoly1Aux n (p.map f) (q.map f) := by
    intro n
    induction n with
    | zero => intro p q; exact hstep p q
    | succ n ih =>
      intro p q
      simp only [premPoly1AuxC, premPoly1Aux, ih, hstep]
  have hprem : ∀ p q, (premPoly1C ops p q).map f = premPoly1 (p.map f) (q.map f) := by
    intro p q; simp [premPoly1C, premPoly1, hpremAux]
  have hgetP : ∀ (sys : ClosedSystem A) (k : ℕ),
      (mapClosedSystemFn f sys).polys.getD k [] = (sys.polys.getD k []).map f := by
    intro sys k
    by_cases h : k < sys.polys.length
    · rw [getD_eq_getElem _ _ (by simp [mapClosedSystemFn, h])]
      simp only [mapClosedSystemFn, List.getElem_map]
      rw [getD_eq_getElem _ _ h]
    · rw [getD_eq_default _ _ (by simp [mapClosedSystemFn]; omega),
        getD_eq_default _ _ (by omega), List.map_nil]
  have hdrops : ∀ xs sys,
      mapClosedSystemFn f (closeLevelDrops xs sys) =
        closeLevelDrops xs (mapClosedSystemFn f sys) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a xs ih =>
      intro sys
      let stepA : ClosedSystem A :=
        { sys with
          polys := sys.polys ++ [(sys.polys.getD a []).dropLast]
          dropIdx := fun k ↦ if k == a then sys.polys.length else sys.dropIdx k }
      let stepB : ClosedSystem B :=
        { mapClosedSystemFn f sys with
          polys := (mapClosedSystemFn f sys).polys ++
            [((mapClosedSystemFn f sys).polys.getD a []).dropLast]
          dropIdx := fun k ↦ if k == a then (mapClosedSystemFn f sys).polys.length
            else (mapClosedSystemFn f sys).dropIdx k }
      change mapClosedSystemFn f (closeLevelDrops xs stepA) = closeLevelDrops xs stepB
      rw [ih stepA]
      congr 1
      simp only [stepA, stepB, mapClosedSystemFn, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      have h1 := hgetP sys a
      simp only [mapClosedSystemFn] at h1
      rw [h1, List.map_dropLast]
  have hderivs : ∀ xs sys,
      mapClosedSystemFn f (closeLevelDerivsC ops xs sys) =
        closeLevelDerivs xs (mapClosedSystemFn f sys) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a xs ih =>
      intro sys
      let stepA : ClosedSystem A :=
        { sys with
          polys := sys.polys ++ [derivPoly1C ops (sys.polys.getD a [])]
          derivIdx := fun k ↦ if k == a then sys.polys.length else sys.derivIdx k }
      let stepB : ClosedSystem B :=
        { mapClosedSystemFn f sys with
          polys := (mapClosedSystemFn f sys).polys ++
            [derivPoly1 ((mapClosedSystemFn f sys).polys.getD a [])]
          derivIdx := fun k ↦ if k == a then (mapClosedSystemFn f sys).polys.length
            else (mapClosedSystemFn f sys).derivIdx k }
      change mapClosedSystemFn f (closeLevelDerivsC ops xs stepA) = closeLevelDerivs xs stepB
      rw [ih stepA]
      congr 1
      simp only [stepA, stepB, mapClosedSystemFn, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      have h1 := hgetP sys a
      simp only [mapClosedSystemFn] at h1
      rw [h1, hderiv]
  have hprems : ∀ pairs sys,
      mapClosedSystemFn f (closeLevelPremsC ops pairs sys) =
        closeLevelPrems pairs (mapClosedSystemFn f sys) := by
    intro pairs
    induction pairs with
    | nil => intro _; rfl
    | cons pq pairs ih =>
      intro sys
      let stepA : ClosedSystem A :=
        { sys with
          polys := sys.polys ++
            [premPoly1C ops (sys.polys.getD pq.1 []) (sys.polys.getD pq.2 [])]
          premIdx := fun a b ↦
            if a == pq.1 && b == pq.2 then sys.polys.length else sys.premIdx a b }
      let stepB : ClosedSystem B :=
        { mapClosedSystemFn f sys with
          polys := (mapClosedSystemFn f sys).polys ++
            [premPoly1 ((mapClosedSystemFn f sys).polys.getD pq.1 [])
              ((mapClosedSystemFn f sys).polys.getD pq.2 [])]
          premIdx := fun a b ↦
            if a == pq.1 && b == pq.2 then (mapClosedSystemFn f sys).polys.length
            else (mapClosedSystemFn f sys).premIdx a b }
      change mapClosedSystemFn f (closeLevelPremsC ops pairs stepA) = closeLevelPrems pairs stepB
      rw [ih stepA]
      congr 1
      simp only [stepA, stepB, mapClosedSystemFn, List.map_append, List.map_cons, List.map_nil,
        List.length_map]
      congr 1
      have h1 := hgetP sys pq.1
      have h2 := hgetP sys pq.2
      simp only [mapClosedSystemFn] at h1 h2
      rw [h1, h2, hprem]
  have hlevel : ∀ m sys,
      mapClosedSystemFn f (closeLevelC ops m sys) = closeLevel m (mapClosedSystemFn f sys) := by
    intro m sys
    have hlen : ∀ k, ((mapClosedSystemFn f sys).polys.getD k []).length =
        (sys.polys.getD k []).length := fun k ↦ by
      rw [hgetP, List.length_map]
    have hsz : (mapClosedSystemFn f sys).polys.length = sys.polys.length := by
      simp [mapClosedSystemFn]
    dsimp only [closeLevelC, closeLevel]
    rw [hsz]
    have hf1 : (List.range sys.polys.length).filter
        (fun i ↦ ((mapClosedSystemFn f sys).polys.getD i []).length == m + 2) =
        (List.range sys.polys.length).filter (fun i ↦ (sys.polys.getD i []).length == m + 2) := by
      congr 1; funext i; rw [hlen i]
    have hf2 : (List.range sys.polys.length).filter
        (fun i ↦ m + 2 ≤ ((mapClosedSystemFn f sys).polys.getD i []).length) =
        (List.range sys.polys.length).filter (fun i ↦ m + 2 ≤ (sys.polys.getD i []).length) := by
      congr 1; funext i; rw [hlen i]
    rw [hf1, hf2, hprems, hderivs, hdrops]
  have hloop : ∀ r sys,
      mapClosedSystemFn f (hormanderCloseLoopC ops r sys) =
        hormanderCloseLoop r (mapClosedSystemFn f sys) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih => intro sys; simp only [hormanderCloseLoopC, hormanderCloseLoop, ih, hlevel]
  have hnorm : (init.map (fun p ↦ if p.isEmpty then [ops.zero] else p)).map (List.map f) =
      (init.map (List.map f)).map (fun p ↦ if p.isEmpty then [0] else p) := by
    induction init with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, ih]
      cases p with
      | nil => simp [hzero]
      | cons a l => simp
  dsimp only [buildClosedSystemC, buildClosedSystem]
  rw [hloop]
  congr 1
  simp only [mapClosedSystemFn, hnorm]

end

end Papers.arxiv_2209_03602.Hormander
