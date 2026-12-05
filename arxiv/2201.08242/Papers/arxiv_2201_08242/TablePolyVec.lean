module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Prime.Defs

/-!
# Computable Polynomial-Vector Arithmetic and `AdjoinRoot` Helpers

This module provides computable `List ℕ` arithmetic modulo a prime `p` and a defining polynomial
modulo vector `mList`, a bridge `listToRoot` into `AdjoinRoot f` for polynomials `f : (ZMod p)[X]`,
and generic monicity, dimension, spanning, and degree-four irreducibility helpers for `AdjoinRoot`
field constructions, all proved under standard Lean axioms.

## Main declarations

* Computable vector operations in `ℕ`: `nvecZero`, `nvecOne`, `nvecAdd`, `nvecSmul`, `nvecNorm`,
  `nvecShiftX`, `nvecMul`, `nvecPow`, `nvecLinComb`, `xList`, and length preservation lemmas.
* `AdjoinRoot` evaluation bridge: `listToRoot`, `listToRoot_zero`, `listToRoot_one`,
  `listToRoot_add`, `listToRoot_smul`, `listToRoot_mul`, `listToRoot_pow`, `listToRoot_linComb`,
  `listToRoot_eq_sum`, `listToRoot_eq_zero_imp`, `root_pow_natDegree_eq_listToRoot`.
* Generic `AdjoinRoot` helpers: `adjoinRoot_monic_of_lt`, `finrank_adjoinRoot_eq_natDegree`,
  `span_pow_adjoinRoot_eq_top`, `irreducible_deg_four_of_check`.

## Source correspondence

* Support infrastructure for explicit finite-field computations in `arXiv:2201.08242`
  (`main.tex`, Section 5 ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

open Polynomial

/-! ### 1. Computable Polynomial-Vector Arithmetic in `AdjoinRoot` -/

section PolyVec

/-- Zero vector of length `d` represented as a list of `ℕ`. -/
@[expose] def nvecZero (d : ℕ) : List ℕ := List.replicate d 0

/-- Unit vector `[1, 0, ..., 0]` of length `d`. -/
@[expose] def nvecOne : ℕ → List ℕ
  | 0 => []
  | d + 1 => 1 :: List.replicate d 0

/-- Componentwise addition modulo `p` of two `List ℕ` vectors. -/
@[expose] def nvecAdd (p : ℕ) (u v : List ℕ) : List ℕ :=
  List.zipWith (fun a b ↦ (a + b) % p) u v

/-- Scalar multiplication modulo `p` of a `List ℕ` vector. -/
@[expose] def nvecSmul (p c : ℕ) (v : List ℕ) : List ℕ :=
  v.map fun x ↦ (c * x) % p

/-- Componentwise reduction modulo `p` of a `List ℕ` vector. -/
@[expose] def nvecNorm (p : ℕ) (v : List ℕ) : List ℕ :=
  v.map (· % p)

/-- Multiplication by `X` modulo the monic relation `X^d = listToRoot f mList` over `ZMod p`. -/
@[expose] def nvecShiftX (p : ℕ) (mList v : List ℕ) : List ℕ :=
  match v with
  | [] => []
  | _ =>
    let last := v.getLastD 0
    let body := 0 :: v.dropLast
    List.zipWith (fun a m ↦ (a + last * m) % p) body mList

/-- Auxiliary recursion for `nvecMul`. -/
@[expose] def nvecMulAux (p : ℕ) (mList : List ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, acc => nvecNorm p acc
  | c :: cs, sv, acc =>
    let acc' :=
      if c == 0 then acc else List.zipWith (fun a s ↦ a + c * s) acc sv
    nvecMulAux p mList cs (nvecShiftX p mList sv) acc'

/-- Multiplication of two `List ℕ` vectors modulo `p` and the defining polynomial vector `mList`. -/
@[expose] def nvecMul (p : ℕ) (mList u v : List ℕ) : List ℕ :=
  nvecMulAux p mList u v (nvecZero mList.length)

/-- Fuel-bounded repeated-squaring exponentiation for `nvecMul`. -/
@[expose] def nvecPowAux (p : ℕ) (mList v : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => nvecOne mList.length
  | fuel + 1, e =>
    if e == 0 then nvecOne mList.length
    else
      let sq := nvecPowAux p mList v fuel (e / 2)
      let sq2 := nvecMul p mList sq sq
      if e % 2 == 1 then nvecMul p mList sq2 v else sq2

/-- Repeated-squaring exponentiation `v ^ e` modulo `p` and `mList` for `e < 2 ^ 20`. -/
@[expose] def nvecPow (p : ℕ) (mList v : List ℕ) (e : ℕ) : List ℕ :=
  nvecPowAux p mList v 20 e

/-- Computable `ZMod p`-linear combination of a list of coefficient-vector pairs, skipping terms
whose coefficient vanishes modulo `p`. -/
@[expose] def nvecLinComb (p d : ℕ) : List ℕ → List (List ℕ) → List ℕ
  | [], _ => nvecZero d
  | _, [] => nvecZero d
  | c :: cs, v :: vs =>
    if c % p == 0 then nvecLinComb p d cs vs
    else nvecAdd p (nvecSmul p c v) (nvecLinComb p d cs vs)

/-- Coordinate list `[0, 1, 0, ..., 0]` of length `d` representing `AdjoinRoot.root f` for `2 ≤ d`.
-/
@[expose] def xList (d : ℕ) : List ℕ := 0 :: 1 :: List.replicate (d - 2) 0

/-- Evaluation of a coefficient list `[c₀, c₁, ...]` as `∑ cᵢ • (AdjoinRoot.root f) ^ i`. -/
noncomputable def listToRoot {p : ℕ} (f : (ZMod p)[X]) : List ℕ → AdjoinRoot f
  | [] => 0
  | c :: cs => AdjoinRoot.of f (c : ZMod p) + AdjoinRoot.root f * listToRoot f cs

/-- Empty list evaluates to `0` under `listToRoot`. -/
@[simp]
theorem listToRoot_nil {p : ℕ} (f : (ZMod p)[X]) : listToRoot f [] = 0 := by rw [listToRoot]

/-- Cons step for `listToRoot`. -/
@[simp]
theorem listToRoot_cons {p : ℕ} (f : (ZMod p)[X]) (c : ℕ) (cs : List ℕ) :
    listToRoot f (c :: cs) = AdjoinRoot.of f (c : ZMod p) + AdjoinRoot.root f * listToRoot f cs :=
  by rw [listToRoot]

/-- Evaluating a list of zeros under `listToRoot` yields `0`. -/
theorem listToRoot_replicate_zero {p : ℕ} (f : (ZMod p)[X]) :
    ∀ n, listToRoot f (List.replicate n 0) = 0
  | 0 => by simp
  | n + 1 => by
    simp only [List.replicate_succ, listToRoot_cons, Nat.cast_zero, map_zero, zero_add,
      listToRoot_replicate_zero f n, mul_zero]

/-- Evaluating `nvecZero d` under `listToRoot` yields `0`. -/
@[simp]
theorem listToRoot_zero {p : ℕ} (f : (ZMod p)[X]) (d : ℕ) :
    listToRoot f (nvecZero d) = 0 :=
  listToRoot_replicate_zero f d

/-- Evaluating `nvecOne d` under `listToRoot` yields `1` when `0 < d`. -/
theorem listToRoot_one {p d : ℕ} (f : (ZMod p)[X]) (hd : 0 < d) :
    listToRoot f (nvecOne d) = 1 := by
  cases d with
  | zero => omega
  | succ d' =>
    simp [nvecOne, listToRoot_replicate_zero]

/-- Evaluating `xList d` under `listToRoot` yields `AdjoinRoot.root f`. -/
theorem listToRoot_xList {p : ℕ} (f : (ZMod p)[X]) (d : ℕ) :
    listToRoot f (xList d) = AdjoinRoot.root f := by
  simp [xList, listToRoot_replicate_zero]

/-- Reduction modulo `p` does not change `listToRoot`. -/
theorem listToRoot_map_mod {p : ℕ} (f : (ZMod p)[X]) :
    ∀ v : List ℕ, listToRoot f (nvecNorm p v) = listToRoot f v
  | [] => by simp [nvecNorm]
  | c :: cs => by
    rw [nvecNorm, List.map_cons, listToRoot_cons, ZMod.natCast_mod]
    have ih := listToRoot_map_mod f cs
    rw [nvecNorm] at ih
    rw [ih, listToRoot_cons]

/-- `listToRoot` sends `nvecAdd p u v` to `listToRoot f u + listToRoot f v` when lengths match. -/
theorem listToRoot_add {p : ℕ} (f : (ZMod p)[X]) :
    ∀ {u v : List ℕ}, u.length = v.length →
      listToRoot f (nvecAdd p u v) = listToRoot f u + listToRoot f v
  | [], [], _ => by simp [nvecAdd]
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    rw [nvecAdd, List.zipWith_cons_cons, listToRoot_cons, ZMod.natCast_mod, Nat.cast_add, map_add]
    have ih := listToRoot_add f hlen
    rw [nvecAdd] at ih
    rw [ih, listToRoot_cons, listToRoot_cons]
    ring

private lemma listToRoot_zipWith_add_raw {p : ℕ} (f : (ZMod p)[X]) :
    ∀ {u v : List ℕ} (c : ℕ), u.length = v.length →
      listToRoot f (List.zipWith (fun a s ↦ a + c * s) u v) =
        listToRoot f u + AdjoinRoot.of f (c : ZMod p) * listToRoot f v
  | [], [], _, _ => by simp
  | a :: as, b :: bs, c, h => by
    have hlen : as.length = bs.length := by simpa using h
    simp only [List.zipWith_cons_cons, listToRoot_cons, Nat.cast_add, Nat.cast_mul, map_add,
      map_mul]
    rw [listToRoot_zipWith_add_raw f c hlen]
    ring

/-- `listToRoot` sends `nvecSmul p c v` to `AdjoinRoot.of f (c : ZMod p) * listToRoot f v`. -/
theorem listToRoot_smul {p : ℕ} (f : (ZMod p)[X]) (c : ℕ) :
    ∀ v : List ℕ, listToRoot f (nvecSmul p c v) = AdjoinRoot.of f (c : ZMod p) * listToRoot f v
  | [] => by simp [nvecSmul]
  | a :: as => by
    rw [nvecSmul, List.map_cons, listToRoot_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    have ih := listToRoot_smul f c as
    rw [nvecSmul] at ih
    rw [ih, listToRoot_cons]
    ring

private lemma listToRoot_append_singleton {p : ℕ} (f : (ZMod p)[X]) (a : ℕ) :
    ∀ u : List ℕ,
      listToRoot f (u ++ [a]) =
        listToRoot f u + AdjoinRoot.of f (a : ZMod p) * AdjoinRoot.root f ^ u.length
  | [] => by simp
  | b :: bs => by
    simp only [List.cons_append, listToRoot_cons, List.length_cons, pow_succ',
      listToRoot_append_singleton f a bs]
    ring

/-- Length of `nvecZero d`. -/
@[simp]
theorem nvecZero_length (d : ℕ) : (nvecZero d).length = d := List.length_replicate

/-- Length of `nvecOne d` when `0 < d`. -/
theorem nvecOne_length {d : ℕ} (hd : 0 < d) : (nvecOne d).length = d := by
  cases d with
  | zero => omega
  | succ d' => simp [nvecOne]

/-- Length of `nvecAdd p u v` when `u.length = v.length`. -/
theorem nvecAdd_length {p : ℕ} {u v : List ℕ} (h : u.length = v.length) :
    (nvecAdd p u v).length = u.length := by
  simp [nvecAdd, h]

/-- Length of `nvecSmul p c v`. -/
@[simp]
theorem nvecSmul_length {p c : ℕ} {v : List ℕ} : (nvecSmul p c v).length = v.length := by
  simp [nvecSmul]

/-- Length of `nvecNorm p v`. -/
@[simp]
theorem nvecNorm_length {p : ℕ} {v : List ℕ} : (nvecNorm p v).length = v.length := by
  simp [nvecNorm]

/-- Length of `xList d` when `2 ≤ d`. -/
theorem xList_length {d : ℕ} (hd : 2 ≤ d) : (xList d).length = d := by
  simp only [xList, List.length_cons, List.length_replicate]; omega

/-- Length of `nvecShiftX p mList v` when `v.length = mList.length`. -/
theorem nvecShiftX_length {p : ℕ} {mList v : List ℕ} (hm : v.length = mList.length) :
    (nvecShiftX p mList v).length = mList.length := by
  cases v with
  | nil => simp at hm; simp [nvecShiftX, ← hm]
  | cons a as =>
    simp only [nvecShiftX, List.length_zipWith, List.length_cons, List.length_dropLast]
    simp only [List.length_cons] at hm
    omega

/-- `nvecShiftX` corresponds to multiplication by `AdjoinRoot.root f`. -/
theorem listToRoot_shiftX {p d : ℕ} {f : (ZMod p)[X]} {mList v : List ℕ}
    (hd : 0 < d) (hm : mList.length = d) (hv : v.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList) :
    listToRoot f (nvecShiftX p mList v) = AdjoinRoot.root f * listToRoot f v := by
  cases hrev : v using List.reverseRecOn with
  | nil => subst hrev; simp at hv; omega
  | append_singleton u a =>
    have hulen : u.length = d - 1 := by simp [hrev] at hv; omega
    have hlen : (0 :: u).length = mList.length := by simp [hulen, hm]; omega
    have hzip :
        listToRoot f (List.zipWith (fun x m ↦ (x + a * m) % p) (0 :: u) mList) =
          listToRoot f (0 :: u) + AdjoinRoot.of f (a : ZMod p) * listToRoot f mList := by
      have hmod :
          List.zipWith (fun x m ↦ (x + a * m) % p) (0 :: u) mList =
            nvecNorm p (List.zipWith (fun x m ↦ x + a * m) (0 :: u) mList) := by
        simp [nvecNorm, List.map_zipWith]
      rw [hmod, listToRoot_map_mod, listToRoot_zipWith_add_raw f a hlen]
    have h0 : listToRoot f (0 :: u) = AdjoinRoot.root f * listToRoot f u := by
      simp
    cases u with
    | nil =>
      have hd1 : d = 1 := by simp [hrev] at hv; omega
      subst hd1
      have hshift : nvecShiftX p mList [a] =
          List.zipWith (fun x m ↦ (x + a * m) % p) [0] mList := rfl
      rw [List.nil_append, hshift, hzip]
      simp only [listToRoot_cons, listToRoot_nil, Nat.cast_zero, map_zero, zero_add, mul_zero,
        add_zero]
      rw [← hroot, pow_one]
      ring
    | cons b bs =>
      have hdrop : (b :: bs ++ [a]).dropLast = b :: bs := List.dropLast_concat
      have hlast : (b :: bs ++ [a]).getLastD 0 = a := List.getLastD_concat
      have hshift : nvecShiftX p mList (b :: (bs ++ [a])) =
          List.zipWith (fun x m ↦ (x + (b :: (bs ++ [a])).getLastD 0 * m) % p)
            (0 :: (b :: (bs ++ [a])).dropLast) mList := rfl
      rw [show b :: bs ++ [a] = b :: (bs ++ [a]) from rfl, hshift]
      change listToRoot f (List.zipWith (fun x m ↦ (x + (b :: bs ++ [a]).getLastD 0 * m) % p)
        (0 :: (b :: bs ++ [a]).dropLast) mList) =
        AdjoinRoot.root f * listToRoot f (b :: bs ++ [a])
      rw [hdrop, hlast, hzip, listToRoot_append_singleton, h0, ← hroot, mul_add,
        ← mul_assoc, mul_comm (AdjoinRoot.root f) (AdjoinRoot.of f _), mul_assoc, ← pow_succ']
      have hlen_eq : (b :: bs).length + 1 = d := by omega
      rw [hlen_eq]

/-- Length of `nvecMul p mList u v` when `mList.length = d` and `v.length = d`. -/
theorem nvecMul_length (p : ℕ) {d : ℕ} {mList u v : List ℕ} (hm : mList.length = d)
    (hv : v.length = d) : (nvecMul p mList u v).length = d := by
  have hgo : ∀ (cs sv acc : List ℕ), sv.length = d → acc.length = d →
      (nvecMulAux p mList cs sv acc).length = d := by
    intro cs
    induction cs with
    | nil => intro sv acc _ hacc; simpa [nvecMulAux] using hacc
    | cons c cs ih =>
      intro sv acc hsv hacc
      dsimp only [nvecMulAux]
      apply ih
      · exact (nvecShiftX_length (p := p) (hsv.trans hm.symm)).trans hm
      · split_ifs
        · exact hacc
        · simp [hacc, hsv]
  exact hgo u v (nvecZero mList.length) hv (by simp [nvecZero, hm])

/-- `listToRoot` is multiplicative with respect to `nvecMul`. -/
theorem listToRoot_mul {p d : ℕ} {f : (ZMod p)[X]} {mList u v : List ℕ}
    (hd : 0 < d) (hm : mList.length = d) (hv : v.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList) :
    listToRoot f (nvecMul p mList u v) = listToRoot f u * listToRoot f v := by
  have hgo : ∀ (cs sv acc : List ℕ), sv.length = d → acc.length = d →
      listToRoot f (nvecMulAux p mList cs sv acc) =
        listToRoot f acc + listToRoot f cs * listToRoot f sv := by
    intro cs
    induction cs with
    | nil =>
      intro sv acc _ _
      simp [nvecMulAux, listToRoot_map_mod]
    | cons c cs ih =>
      intro sv acc hsv hacc
      dsimp only [nvecMulAux]
      have hsv' : (nvecShiftX p mList sv).length = d :=
        (nvecShiftX_length (p := p) (hsv.trans hm.symm)).trans hm
      have hacc' :
          (if c == 0 then acc else List.zipWith (fun a s ↦ a + c * s) acc sv).length = d := by
        split_ifs <;> simp [hacc, hsv]
      rw [ih _ _ hsv' hacc', listToRoot_shiftX hd hm hsv hroot]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        simp only [hc0, listToRoot_cons, Nat.cast_zero, map_zero, zero_add]
        ring
      · rw [listToRoot_zipWith_add_raw f c (hacc.trans hsv.symm)]
        simp only [listToRoot_cons]
        ring
  have hres := hgo u v (nvecZero mList.length) hv (by simp [nvecZero, hm])
  simpa [nvecMul] using hres

private lemma nvecPowAux_length (p : ℕ) {d : ℕ} {mList v : List ℕ} (hd : 0 < d)
    (hm : mList.length = d) (hv : v.length = d) :
    ∀ fuel e, (nvecPowAux p mList v fuel e).length = d
  | 0, _ => by simp [nvecPowAux, hm, nvecOne_length hd]
  | fuel + 1, e => by
    dsimp only [nvecPowAux]
    split_ifs
    · simp [hm, nvecOne_length hd]
    · exact nvecMul_length p hm hv
    · exact nvecMul_length p hm (nvecPowAux_length p hd hm hv fuel (e / 2))

private lemma listToRoot_powAux {p d : ℕ} {f : (ZMod p)[X]} {mList v : List ℕ}
    (hd : 0 < d) (hm : mList.length = d) (hv : v.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList) :
    ∀ fuel e, e < 2 ^ fuel →
      listToRoot f (nvecPowAux p mList v fuel e) = listToRoot f v ^ e
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [nvecPowAux, hm, listToRoot_one f hd]
  | fuel + 1, e, he => by
    dsimp only [nvecPowAux]
    split_ifs with he0 he1
    · have h0 : e = 0 := beq_iff_eq.mp he0
      subst h0
      simp [hm, listToRoot_one f hd]
    · have he_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hsqLen := nvecPowAux_length p hd hm hv fuel (e / 2)
      rw [listToRoot_mul hd hm hv hroot, listToRoot_mul hd hm hsqLen hroot,
        listToRoot_powAux hd hm hv hroot fuel (e / 2) he_lt, ← pow_add, ← pow_succ]
      have hmod : e % 2 = 1 := beq_iff_eq.mp he1
      congr 1; omega
    · have he_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hsqLen := nvecPowAux_length p hd hm hv fuel (e / 2)
      rw [listToRoot_mul hd hm hsqLen hroot,
        listToRoot_powAux hd hm hv hroot fuel (e / 2) he_lt, ← pow_add]
      have hmod : e % 2 = 0 := by
        have hne : e % 2 ≠ 1 := fun h ↦ he1 (beq_iff_eq.mpr h)
        omega
      congr 1; omega

/-- `listToRoot` sends `nvecPow p mList v e` to `(listToRoot f v) ^ e` for `e < 2 ^ 20`. -/
theorem listToRoot_pow {p d : ℕ} {f : (ZMod p)[X]} {mList v : List ℕ}
    (hd : 0 < d) (hm : mList.length = d) (hv : v.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList) {e : ℕ} (he : e < 2 ^ 20) :
    listToRoot f (nvecPow p mList v e) = listToRoot f v ^ e :=
  listToRoot_powAux hd hm hv hroot 20 e he

/-- Length of `nvecPow p mList v e` when `0 < d`, `mList.length = d`, and `v.length = d`. -/
theorem nvecPow_length (p : ℕ) {d : ℕ} {mList v : List ℕ} (hd : 0 < d)
    (hm : mList.length = d) (hv : v.length = d) (e : ℕ) : (nvecPow p mList v e).length = d :=
  nvecPowAux_length p hd hm hv 20 e

/-- Length of `nvecLinComb p d cs vs` when all vectors in `vs` have length `d`. -/
theorem nvecLinComb_length (p d : ℕ) :
    ∀ (cs : List ℕ) (vs : List (List ℕ)), (∀ v ∈ vs, v.length = d) →
      (nvecLinComb p d cs vs).length = d
  | [], _, _ => nvecZero_length d
  | _ :: _, [], _ => nvecZero_length d
  | c :: cs, v :: vs, hvs => by
    have hv : v.length = d := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, w.length = d := fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw)
    dsimp only [nvecLinComb]
    split_ifs
    · exact nvecLinComb_length p d cs vs hvs'
    · rw [nvecAdd_length (by rw [nvecSmul_length, hv, nvecLinComb_length p d cs vs hvs']),
        nvecSmul_length, hv]

/-- `listToRoot` evaluates `nvecLinComb p d cs vs` to the corresponding `ZMod p`-linear combination
inside `AdjoinRoot f`. -/
theorem listToRoot_linComb {p d : ℕ} (f : (ZMod p)[X]) :
    ∀ (cs : List ℕ) (vs : List (List ℕ)), cs.length = vs.length → (∀ v ∈ vs, v.length = d) →
      listToRoot f (nvecLinComb p d cs vs) =
        ∑ r : Fin cs.length, AdjoinRoot.of f (cs[r.val] : ZMod p) * listToRoot f (vs[r.val]!)
  | [], [], _, _ => by simp [nvecLinComb]
  | c :: cs, v :: vs, hlen, hvs => by
    have hlen' : cs.length = vs.length := by simpa using hlen
    have hv : v.length = d := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs, w.length = d := fun w hw ↦ hvs w (List.mem_cons_of_mem _ hw)
    have ih := listToRoot_linComb f cs vs hlen' hvs'
    dsimp only [nvecLinComb]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, List.getElem!_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.getElem!_cons_succ]
    split_ifs with hc
    · have hcmod : c % p = 0 := beq_iff_eq.mp hc
      have hc0 : (c : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hcmod, Nat.cast_zero]
      rw [hc0, map_zero, zero_mul, zero_add]
      exact ih
    · have hadd := listToRoot_add f (p := p) (u := nvecSmul p c v)
        (v := nvecLinComb p d cs vs)
        (by rw [nvecSmul_length, hv, nvecLinComb_length p d cs vs hvs'])
      rw [hadd, listToRoot_smul, ih]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Sum representation of `listToRoot f v` over `Fin d`. -/
theorem listToRoot_eq_sum {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    ∀ {d : ℕ} (v : List ℕ), v.length = d →
      listToRoot f v = ∑ i : Fin d, AdjoinRoot.of f (v[i.val]! : ZMod p) * AdjoinRoot.root f ^ i.val
  | 0, [], _ => by simp
  | d + 1, c :: cs, hv => by
    have hcs : cs.length = d := by simpa using hv
    rw [Fin.sum_univ_succ, listToRoot_cons, listToRoot_eq_sum f cs hcs, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Injectivity of `listToRoot` on lists of length `d = f.natDegree` with entries `< p`. -/
theorem listToRoot_eq_zero_imp {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = d) {v : List ℕ} (hv : v.length = d)
    (hlt : ∀ x ∈ v, x < p) (h0 : listToRoot f v = 0) : v = nvecZero d := by
  let b := (AdjoinRoot.powerBasis' hf).basis
  have hdim : (AdjoinRoot.powerBasis' hf).dim = d := (AdjoinRoot.powerBasis'_dim hf).trans hdeg
  have hsum : ∑ i : Fin d, (v[i.val]! : ZMod p) • b (i.cast hdim.symm) = 0 := by
    rw [← h0, listToRoot_eq_sum f v hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    simp only [b, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
    rfl
  have hli : LinearIndependent (ZMod p) (fun i : Fin d ↦ b (i.cast hdim.symm)) :=
    b.linearIndependent.comp _ (Fin.cast_injective hdim.symm)
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun i ↦ (v[i.val]! : ZMod p)) hsum
  refine List.ext_get (by simp [nvecZero, hv]) fun i hi1 hi2 ↦ ?_
  have hi : i < d := by simpa [hv] using hi1
  have hci : (v[i]! : ZMod p) = 0 := hcoeff ⟨i, hi⟩
  have hv_mem : v[i] ∈ v := List.getElem_mem hi1
  have hvlt : v[i] < p := hlt v[i] hv_mem
  have hcast : (v[i] : ZMod p).val = 0 := by
    rw [show v[i]! = v[i] from getElem!_pos v i hi1] at hci
    simp [hci]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hvlt] at hcast
  simpa [nvecZero] using hcast

/-- Folding `nvecAdd p` over a list of fixed-length vectors corresponds to summing `listToRoot`. -/
theorem listToRoot_foldl_nvecAdd {p d : ℕ} {f : (ZMod p)[X]} :
    ∀ (xs : List (List ℕ)) (init : List ℕ), init.length = d → (∀ v ∈ xs, v.length = d) →
      listToRoot f (xs.foldl (nvecAdd p) init) =
        listToRoot f init + (xs.map (listToRoot f)).sum ∧
      (xs.foldl (nvecAdd p) init).length = d
  | [], init, hinit, _ => by simp [hinit]
  | x :: xs, init, hinit, hxs => by
    have hx : x.length = d := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ v ∈ xs, v.length = d := fun v hv ↦ hxs v (List.mem_cons_of_mem _ hv)
    have hstep : (nvecAdd p init x).length = d := by
      rw [nvecAdd_length (hinit.trans hx.symm), hinit]
    obtain ⟨ih1, ih2⟩ := listToRoot_foldl_nvecAdd xs (nvecAdd p init x) hstep hxs'
    refine ⟨?_, ih2⟩
    rw [List.foldl_cons, ih1, listToRoot_add f (hinit.trans hx.symm)]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Expresses `(AdjoinRoot.root f) ^ d` for a monic degree-`d` polynomial `f` as `listToRoot` of
its negated lower coefficients. -/
theorem root_pow_natDegree_eq_listToRoot {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = d) :
    AdjoinRoot.root f ^ d =
      listToRoot f (List.ofFn fun i : Fin d ↦ (-f.coeff i.val).val) := by
  let mList := List.ofFn fun i : Fin d ↦ (-f.coeff i.val).val
  have hm : mList.length = d := by simp [mList]
  have hsum : listToRoot f mList =
      - ∑ i : Fin d, AdjoinRoot.of f (f.coeff i.val) * AdjoinRoot.root f ^ i.val := by
    rw [listToRoot_eq_sum f mList hm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mList, map_neg, neg_mul]
  have hsum_f : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i := by
    rw [← hdeg, ← f.as_sum_range_C_mul_X_pow]
  have heval : AdjoinRoot.root f ^ d +
      ∑ i : Fin d, AdjoinRoot.of f (f.coeff i.val) * AdjoinRoot.root f ^ i.val = 0 := by
    let φ := eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f)
    have h0 : φ (∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i) = 0 := by
      change (∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i).eval₂
        (AdjoinRoot.of f) (AdjoinRoot.root f) = 0
      rw [← hsum_f]; exact AdjoinRoot.eval₂_root f
    rw [map_sum, Finset.sum_range_succ] at h0
    change ∑ x ∈ Finset.range d, (C (f.coeff x) * X ^ x).eval₂ (AdjoinRoot.of f)
      (AdjoinRoot.root f) + (C (f.coeff d) * X ^ d).eval₂ (AdjoinRoot.of f)
      (AdjoinRoot.root f) = 0 at h0
    rw [← hdeg, ← Polynomial.leadingCoeff, hf.leadingCoeff, eval₂_mul, eval₂_C, map_one, one_mul,
      eval₂_X_pow, hdeg, add_comm] at h0
    have hsum_range :
        ∑ i : Fin d, AdjoinRoot.of f (f.coeff i.val) * AdjoinRoot.root f ^ i.val =
          ∑ x ∈ Finset.range d,
            (C (f.coeff x) * X ^ x).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun x ↦ AdjoinRoot.of f (f.coeff x) * AdjoinRoot.root f ^ x) d]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [hsum_range, h0]
  rw [hsum]
  exact eq_neg_of_add_eq_zero_left heval

end PolyVec

/-! ### 2. Generic `AdjoinRoot` and Degree-Four Irreducibility Helpers -/

section AdjoinRootHelpers

/-- Monicity of `X ^ d + r` whenever `r.natDegree < d`. -/
theorem adjoinRoot_monic_of_lt {K : Type*} [CommRing K] {d : ℕ} {r : K[X]}
    (hr : r.natDegree < d) : (X ^ d + r).Monic :=
  monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr hr))

/-- Over a field `K`, the `K`-dimension of `AdjoinRoot f` for a monic polynomial `f` equals
`f.natDegree`. -/
theorem finrank_adjoinRoot_eq_natDegree {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    Module.finrank K (AdjoinRoot f) = f.natDegree := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis hf.ne_zero), AdjoinRoot.powerBasis_dim]

/-- Monic degree-two polynomials expand explicitly via their degree-1 and constant coefficients. -/
theorem eq_X_sq_add_C_mul_X_add_C_of_monic_of_natDegree_eq_two {K : Type*} [CommRing K]
    {q : K[X]} (hq : q.Monic) (hd : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext i
  rcases lt_trichotomy i 2 with hi | rfl | hi
  · interval_cases i <;> simp [coeff_X_pow, coeff_C, coeff_X]
  · have h2 : q.coeff 2 = 1 := by rw [← hd]; exact hq.leadingCoeff
    simp [h2, coeff_X_pow]
  · have hq0 : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hq0, coeff_X_pow, coeff_X, coeff_C, show i ≠ 2 by omega, show 1 ≠ i by omega,
      show i ≠ 0 by omega]

/-- Irreducibility criterion for monic degree-four polynomials over a field `K` via non-existence
of roots and quadratic factorizations. -/
theorem irreducible_deg_four_of_check {K : Type*} [Field K] (c3 c2 c1 c0 : K)
    (h1 : ∀ x : K, x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 ≠ 0)
    (h2 : ∀ a b : K,
      let u := c3 - a
      let v := c2 - b - a * u
      ¬ (a * v + b * u = c1 ∧ b * v = c0)) :
    Irreducible (X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by
  set f : K[X] := X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hlt_deg : (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).natDegree < 4 := by
    compute_degree!
  have hf_eq : f = X ^ 4 + (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by
    simp only [f]; ring
  have hf_monic : f.Monic := by
    rw [hf_eq]
    exact adjoinRoot_monic_of_lt hlt_deg
  have hf_deg : f.natDegree = 4 := by
    rw [hf_eq, natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hlt_deg),
      natDegree_X_pow]
  have hf1 : f ≠ 1 := fun hc ↦ by simp [hc] at hf_deg
  rw [hf_monic.irreducible_iff_lt_natDegree_lt hf1]
  intro q hq hqdeg hdvd
  rw [hf_deg, show (4 / 2 : ℕ) = 2 by decide, Finset.mem_Ioc] at hqdeg
  have hq12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hq12 with hd1 | hd2
  · have hqeq := hq.eq_X_add_C hd1
    have hroot : q.eval (-q.coeff 0) = 0 := by rw [hqeq]; simp
    rcases hdvd with ⟨r, hr⟩
    have hfroot : f.eval (-q.coeff 0) = 0 := by rw [hr, eval_mul, hroot, zero_mul]
    apply h1 (-q.coeff 0)
    simpa [f] using hfroot
  · rcases hdvd with ⟨r, hr⟩
    have hr_monic : r.Monic := hq.of_mul_monic_left (hr ▸ hf_monic)
    have hr_deg : r.natDegree = 2 := by
      have hmul := congrArg natDegree hr
      rw [hf_deg, hq.natDegree_mul' hr_monic.ne_zero, hd2] at hmul
      omega
    have hqeq := eq_X_sq_add_C_mul_X_add_C_of_monic_of_natDegree_eq_two hq hd2
    have hreq := eq_X_sq_add_C_mul_X_add_C_of_monic_of_natDegree_eq_two hr_monic hr_deg
    set a := q.coeff 1
    set b := q.coeff 0
    set u := r.coeff 1
    set v := r.coeff 0
    have expand : (X ^ 2 + C a * X + C b) * (X ^ 2 + C u * X + C v) =
        X ^ 4 + C (a + u) * X ^ 3 + C (b + v + a * u) * X ^ 2 +
          C (a * v + b * u) * X + C (b * v) := by
      simp only [map_add, map_mul]; ring
    have hr_exp : f = X ^ 4 + C (a + u) * X ^ 3 + C (b + v + a * u) * X ^ 2 +
        C (a * v + b * u) * X + C (b * v) := by
      rw [hr, hqeq, hreq, expand]
    have hcoeff3 : a + u = c3 := by
      have hc := congrArg (fun p : K[X] ↦ p.coeff 3) hr_exp
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
      simpa using hc.symm
    have hcoeff2 : b + v + a * u = c2 := by
      have hc := congrArg (fun p : K[X] ↦ p.coeff 2) hr_exp
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
      simpa using hc.symm
    have hcoeff1 : a * v + b * u = c1 := by
      have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hr_exp
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
      simpa using hc.symm
    have hcoeff0 : b * v = c0 := by
      have hc := congrArg (fun p : K[X] ↦ p.coeff 0) hr_exp
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
      simpa using hc.symm
    have hu_eq : u = c3 - a := by rw [← hcoeff3]; ring
    have hv_eq : v = c2 - b - a * (c3 - a) := by rw [← hu_eq, ← hcoeff2]; ring
    exact h2 a b ⟨by rw [← hv_eq, ← hu_eq]; exact hcoeff1, by rw [← hv_eq]; exact hcoeff0⟩

/-- The powers `1, ξ, ..., ξ ^ (d - 1)` of `ξ = AdjoinRoot.root f` span `AdjoinRoot f` over
`ZMod p`. -/
theorem span_pow_adjoinRoot_eq_top {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = d) :
    Submodule.span (ZMod p) (Set.range fun l : Fin d ↦ AdjoinRoot.root f ^ l.val) = ⊤ := by
  let b := (AdjoinRoot.powerBasis' hf).basis
  have hrange : Set.range (fun l : Fin d ↦ AdjoinRoot.root f ^ l.val) = Set.range b := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l.cast (by rw [AdjoinRoot.powerBasis'_dim, hdeg]), by
        simp [b, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]⟩
    · rintro ⟨l, rfl⟩
      exact ⟨l.cast (by rw [AdjoinRoot.powerBasis'_dim, hdeg]), by
        simp [b, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]⟩
  rw [hrange, b.span_eq]

end AdjoinRootHelpers

end Papers.arxiv_2201_08242
