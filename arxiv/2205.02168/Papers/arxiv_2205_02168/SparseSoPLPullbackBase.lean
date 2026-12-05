module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.SparseSoDPullback
public import Papers.arxiv_2205_02168.SparseSoPL

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Raw Embedding and Edge-Matching Helpers for `sparseSoPLCNF n` (Section 4.3)

Defines the `O(log n)`-degree Boolean embedding `embedSoPLToSparse` from `SoPL_n` into
`sparseSoPLCNF n`, its multilinear polynomial realization `embedSoPLPoly` over any commutative ring
`R`, and the edge-matching and helper lemmas used to decompose `sparseSoPLCNF n` clauses into
`soplCNF n` clauses.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section


public theorem dagColA_dagColOf {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    dagColA (dagColOf a m hm) = a := by
  ext; simp only [dagColA_eq_mk, dagColOf_eq_mk]
  rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, add_zero]

public theorem dagColM_dagColOf {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    dagColM (dagColOf a m hm) = m := by
  simp only [dagColM_eq_mod, dagColOf_eq_mk]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private theorem dagColA_mul_add_dagColM {n : ℕ} (c : Fin (dagCols n)) :
    (dagColA c).val * 2 ^ soplDagBits n + dagColM c = c.val := by
  rw [dagColA_val, dagColM_eq_mod, mul_comm]
  exact Nat.div_add_mod c.val (2 ^ soplDagBits n)

public theorem list_sum_flatMap_ring {α R : Type*} [CommRing R] (L : List α) (f : α → List R) :
    (L.flatMap f).sum = (L.map fun k => (f k).sum).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Raw value in `{0, 1, 2}` for the successor 2-bit block of DAG node `u` under `SoPL_n` input
`x`. -/
@[expose] public def embedSoPLSuccRaw (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : ℕ :=
  let b := soplDagBits n
  let a := dagColA u.2
  let m := dagColM u.2
  if hr : u.1.val + 1 < dagRows n then
    have hb : 0 < 2 * b := by simp only [b, soplDagBits_eq_max]; omega
    have hi1 : u.1.val / (2 * b) + 1 < n := by
      have h1 : u.1.val < (n - 1) * (2 * b) := by
        simp only [dagRows_eq_mul_add] at hr; dsimp only [b]; omega
      have h2 : u.1.val / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    let i : Fin n := ⟨u.1.val / (2 * b), by omega⟩
    let i1 : Fin n := ⟨u.1.val / (2 * b) + 1, hi1⟩
    let off := u.1.val % (2 * b)
    if off < b then
      match gridSucc x (i, a) with
      | some k =>
        if gridPred x (i1, k) = some a ∧ k.val % 2 ^ off = m then
          if k.val.testBit off then 2 else 1
        else 0
      | none => 0
    else
      let s := off - b
      match gridPred x (i1, a) with
      | some j =>
        if gridSucc x (i, j) = some a ∧ j.val / 2 ^ s = m then 1 else 0
      | none => 0
  else
    let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
    if m = 0 ∧ (gridSucc x (last, a)).isSome then 1 else 0

public theorem embedSoPLSuccRaw_eq_dite (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    embedSoPLSuccRaw n x u =
      let b := soplDagBits n
      let a := dagColA u.2
      let m := dagColM u.2
      if hr : u.1.val + 1 < dagRows n then
        have _hb : 0 < 2 * b := by have := soplDagBits_pos n; dsimp only [b]; omega
        have hi1 : u.1.val / (2 * b) + 1 < n := by
          have h1 : u.1.val < (n - 1) * (2 * b) := by
            simp only [dagRows_eq_mul_add] at hr; dsimp only [b]; omega
          have h2 : u.1.val / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          omega
        let i : Fin n := ⟨u.1.val / (2 * b), by omega⟩
        let i1 : Fin n := ⟨u.1.val / (2 * b) + 1, hi1⟩
        let off := u.1.val % (2 * b)
        if off < b then
          match gridSucc x (i, a) with
          | some k =>
            if gridPred x (i1, k) = some a ∧ k.val % 2 ^ off = m then
              if k.val.testBit off then 2 else 1
            else 0
          | none => 0
        else
          let s := off - b
          match gridPred x (i1, a) with
          | some j =>
            if gridSucc x (i, j) = some a ∧ j.val / 2 ^ s = m then 1 else 0
          | none => 0
      else
        let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
        if m = 0 ∧ (gridSucc x (last, a)).isSome then 1 else 0 := rfl

/-- Raw value in `{0, 1, 2}` for the predecessor 2-bit block of DAG node `v` under `SoPL_n` input
`x`. -/
@[expose] public def embedSoPLPredRaw (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (v : Fin (dagRows n) × Fin (dagCols n)) : ℕ :=
  let b := soplDagBits n
  let a := dagColA v.2
  let m := dagColM v.2
  if hpos : 0 < v.1.val then
    have hb : 0 < 2 * b := by simp only [b, soplDagBits_eq_max]; omega
    have hi1 : (v.1.val - 1) / (2 * b) + 1 < n := by
      have h1 : v.1.val - 1 < (n - 1) * (2 * b) := by
        have := v.1.isLt; simp only [dagRows_eq_mul_add] at this; dsimp only [b]; omega
      have h2 : (v.1.val - 1) / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    let i : Fin n := ⟨(v.1.val - 1) / (2 * b), by omega⟩
    let i1 : Fin n := ⟨(v.1.val - 1) / (2 * b) + 1, hi1⟩
    let off := (v.1.val - 1) % (2 * b)
    if off + 1 < b then
      match gridSucc x (i, a) with
      | some k =>
        if gridPred x (i1, k) = some a ∧ k.val % 2 ^ (off + 1) = m then 1 else 0
      | none => 0
    else if off + 1 = b then
      match gridPred x (i1, a) with
      | some j =>
        if gridSucc x (i, j) = some a ∧ j.val = m then 1 else 0
      | none => 0
    else
      let s := off - b
      match gridPred x (i1, a) with
      | some j =>
        if gridSucc x (i, j) = some a ∧ j.val / 2 ^ (s + 1) = m then
          if j.val.testBit s then 2 else 1
        else 0
      | none => 0
  else 0

public theorem embedSoPLPredRaw_eq_dite (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (v : Fin (dagRows n) × Fin (dagCols n)) :
    embedSoPLPredRaw n x v =
      let b := soplDagBits n
      let a := dagColA v.2
      let m := dagColM v.2
      if hpos : 0 < v.1.val then
        have _hb : 0 < 2 * b := by have := soplDagBits_pos n; dsimp only [b]; omega
        have hi1 : (v.1.val - 1) / (2 * b) + 1 < n := by
          have h1 : v.1.val - 1 < (n - 1) * (2 * b) := by
            have := v.1.isLt; simp only [dagRows_eq_mul_add] at this; dsimp only [b]; omega
          have h2 : (v.1.val - 1) / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          omega
        let i : Fin n := ⟨(v.1.val - 1) / (2 * b), by omega⟩
        let i1 : Fin n := ⟨(v.1.val - 1) / (2 * b) + 1, hi1⟩
        let off := (v.1.val - 1) % (2 * b)
        if off + 1 < b then
          match gridSucc x (i, a) with
          | some k =>
            if gridPred x (i1, k) = some a ∧ k.val % 2 ^ (off + 1) = m then 1 else 0
          | none => 0
        else if off + 1 = b then
          match gridPred x (i1, a) with
          | some j =>
            if gridSucc x (i, j) = some a ∧ j.val = m then 1 else 0
          | none => 0
        else
          let s := off - b
          match gridPred x (i1, a) with
          | some j =>
            if gridSucc x (i, j) = some a ∧ j.val / 2 ^ (s + 1) = m then
              if j.val.testBit s then 2 else 1
            else 0
          | none => 0
      else 0 := rfl

/-- Boolean embedding `SoPL_n → SparseSoPL_n`: encodes the 2-bit blocks from `embedSoPLSuccRaw`
and `embedSoPLPredRaw`. -/
@[expose] public def embedSoPLToSparse (n : ℕ) [NeZero n] (x : GridVar n → Bool) :
    SparseSoPLVar n → Bool
  | (false, u, t) => bitOfNat 2 (embedSoPLSuccRaw n x u) t
  | (true, v, t) => bitOfNat 2 (embedSoPLPredRaw n x v) t

public theorem embedSoPLSuccRaw_le_two (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    embedSoPLSuccRaw n x u ≤ 2 := by
  unfold embedSoPLSuccRaw
  dsimp only
  split_ifs
  · cases gridSucc x _ <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · cases gridPred x _ <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · omega
  · omega

private theorem embedSoPLPredRaw_le_two (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (v : Fin (dagRows n) × Fin (dagCols n)) :
    embedSoPLPredRaw n x v ≤ 2 := by
  unfold embedSoPLPredRaw
  dsimp only
  split_ifs
  · cases gridSucc x _ <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · cases gridPred x _ <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · cases gridPred x _ <;> dsimp only <;> first | omega | (split_ifs <;> omega)
  · omega

private theorem bitOfNat_two_eq (w : ℕ) (hw : w ≤ 2) (t : Fin 2) :
    bitOfNat 2 w t = if t.val = 0 then decide (w = 1) else decide (w = 2) := by
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl <;> fin_cases t <;> decide

/-- Polynomial realization of `embedSoPLToSparse n` over any commutative ring `R`: every variable
maps to a polynomial of total degree at most `2 * ptrBits n`. -/
public noncomputable def embedSoPLPoly (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    SparseSoPLVar n → MvPolynomial (GridVar n) R
  | (false, u, t) =>
    let b := soplDagBits n
    let a := dagColA u.2
    let m := dagColM u.2
    if hr : u.1.val + 1 < dagRows n then
      have hb : 0 < 2 * b := by simp only [b, soplDagBits_eq_max]; omega
      have hi1 : u.1.val / (2 * b) + 1 < n := by
        have h1 : u.1.val < (n - 1) * (2 * b) := by
          simp only [dagRows_eq_mul_add] at hr; dsimp only [b]; omega
        have h2 : u.1.val / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      let i : Fin n := ⟨u.1.val / (2 * b), by omega⟩
      let i1 : Fin n := ⟨u.1.val / (2 * b) + 1, hi1⟩
      let off := u.1.val % (2 * b)
      if off < b then
        ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
            k.val % 2 ^ off = m ∧ k.val.testBit off = (t.val != 0)),
          blockEqPoly (R := R) (gridSuccVar (i, a)) (k.val + 1) *
          blockEqPoly (R := R) (gridPredVar (i1, k)) (a.val + 1)
      else if t.val = 0 then
        let s := off - b
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val / 2 ^ s = m),
          blockEqPoly (R := R) (gridPredVar (i1, a)) (j.val + 1) *
          blockEqPoly (R := R) (gridSuccVar (i, j)) (a.val + 1)
      else 0
    else if t.val = 0 ∧ m = 0 then
      let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩
      ∑ k : Fin n, blockEqPoly (R := R) (gridSuccVar (last, a)) (k.val + 1)
    else 0
  | (true, v, t) =>
    let b := soplDagBits n
    let a := dagColA v.2
    let m := dagColM v.2
    if hpos : 0 < v.1.val then
      have hb : 0 < 2 * b := by simp only [b, soplDagBits_eq_max]; omega
      have hi1 : (v.1.val - 1) / (2 * b) + 1 < n := by
        have h1 : v.1.val - 1 < (n - 1) * (2 * b) := by
          have := v.1.isLt; simp only [dagRows_eq_mul_add] at this; dsimp only [b]; omega
        have h2 : (v.1.val - 1) / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      let i : Fin n := ⟨(v.1.val - 1) / (2 * b), by omega⟩
      let i1 : Fin n := ⟨(v.1.val - 1) / (2 * b) + 1, hi1⟩
      let off := (v.1.val - 1) % (2 * b)
      if off + 1 < b then
        if t.val = 0 then
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val % 2 ^ (off + 1) = m),
            blockEqPoly (R := R) (gridSuccVar (i, a)) (k.val + 1) *
            blockEqPoly (R := R) (gridPredVar (i1, k)) (a.val + 1)
        else 0
      else if off + 1 = b then
        if t.val = 0 then
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val = m),
            blockEqPoly (R := R) (gridPredVar (i1, a)) (j.val + 1) *
            blockEqPoly (R := R) (gridSuccVar (i, j)) (a.val + 1)
        else 0
      else
        let s := off - b
        ∑ j ∈ Finset.univ.filter (fun j : Fin n =>
            j.val / 2 ^ (s + 1) = m ∧ j.val.testBit s = (t.val != 0)),
          blockEqPoly (R := R) (gridPredVar (i1, a)) (j.val + 1) *
          blockEqPoly (R := R) (gridSuccVar (i, j)) (a.val + 1)
    else 0

public theorem totalDegree_embedSoPLPoly_le (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (v : SparseSoPLVar n) :
    (embedSoPLPoly R n v).totalDegree ≤ 2 * ptrBits n := by
  have hblk : ∀ (var : Fin (ptrBits n) → GridVar n) (w : ℕ),
      (blockEqPoly (R := R) var w).totalDegree ≤ ptrBits n := fun var w => by
    simp only [blockEqPoly_eq_toBoolPoly]
    have := Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause var w)
    rwa [length_blockNeClause] at this
  have hprod : ∀ (var1 var2 : Fin (ptrBits n) → GridVar n) (w1 w2 : ℕ),
      (blockEqPoly (R := R) var1 w1 * blockEqPoly (R := R) var2 w2).totalDegree ≤
        2 * ptrBits n := fun var1 var2 w1 w2 => by
    have := MvPolynomial.totalDegree_mul (blockEqPoly (R := R) var1 w1)
      (blockEqPoly (R := R) var2 w2)
    have h1 := hblk var1 w1
    have h2 := hblk var2 w2
    omega
  have hsum_prod : ∀ {α : Type} (s : Finset α)
      (f : α → MvPolynomial (GridVar n) R),
      (∀ k ∈ s, (f k).totalDegree ≤ 2 * ptrBits n) →
      (∑ k ∈ s, f k).totalDegree ≤ 2 * ptrBits n := fun s f hf =>
    le_trans (totalDegree_sum_le s f) (Finset.sup_le_iff.mpr hf)
  rcases v with ⟨isPred, u, t⟩
  cases isPred with
  | false =>
    dsimp only [embedSoPLPoly]
    by_cases hr : u.1.val + 1 < dagRows n
    · rw [dite_eq_left hr]
      by_cases hoff : u.1.val % (2 * soplDagBits n) < soplDagBits n
      · rw [ite_eq_left hoff]; exact hsum_prod _ _ fun _ _ => hprod _ _ _ _
      · rw [ite_eq_right hoff]
        by_cases ht0 : t.val = 0
        · rw [ite_eq_left ht0]; exact hsum_prod _ _ fun _ _ => hprod _ _ _ _
        · rw [ite_eq_right ht0]; simp
    · rw [dite_eq_right hr]
      by_cases htm : t.val = 0 ∧ dagColM u.2 = 0
      · rw [ite_eq_left htm]
        exact hsum_prod _ _ fun _ _ => le_trans (hblk _ _) (by omega)
      · rw [ite_eq_right htm]; simp
  | true =>
    dsimp only [embedSoPLPoly]
    by_cases hpos : 0 < u.1.val
    · rw [dite_eq_left hpos]
      by_cases h1 : (u.1.val - 1) % (2 * soplDagBits n) + 1 < soplDagBits n
      · rw [ite_eq_left h1]
        by_cases ht0 : t.val = 0
        · rw [ite_eq_left ht0]; exact hsum_prod _ _ fun _ _ => hprod _ _ _ _
        · rw [ite_eq_right ht0]; simp
      · rw [ite_eq_right h1]
        by_cases h2 : (u.1.val - 1) % (2 * soplDagBits n) + 1 = soplDagBits n
        · rw [ite_eq_left h2]
          by_cases ht0 : t.val = 0
          · rw [ite_eq_left ht0]; exact hsum_prod _ _ fun _ _ => hprod _ _ _ _
          · rw [ite_eq_right ht0]; simp
        · rw [ite_eq_right h2]; exact hsum_prod _ _ fun _ _ => hprod _ _ _ _
    · rw [dite_eq_right hpos]; simp

public theorem eval_blockEqPoly_gridSucc {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin n × Fin n) (k : Fin n) (x : GridVar n → Bool) :
    MvPolynomial.eval (bitPoint x) (blockEqPoly (R := R) (gridSuccVar u) (k.val + 1)) =
      if gridSucc x u = some k then 1 else 0 := by
  simp only [blockEqPoly_eq_toBoolPoly]
  rw [Clause.eval_toBoolPoly]
  have hiff := eval_blockNeClause_decodeOpt_eq_some (gridSuccVar u) k x
  by_cases hs : gridSucc x u = some k
  · have hf : (blockNeClause (gridSuccVar u) (k.val + 1)).eval x = false :=
      Bool.eq_false_iff.mpr (fun ht => (hiff.mp ht) hs)
    simp [hf, hs]
  · simp [hiff.mpr hs, hs]

public theorem eval_blockEqPoly_gridPred {R : Type*} [CommRing R] {n : ℕ}
    (u : Fin n × Fin n) (k : Fin n) (x : GridVar n → Bool) :
    MvPolynomial.eval (bitPoint x) (blockEqPoly (R := R) (gridPredVar u) (k.val + 1)) =
      if gridPred x u = some k then 1 else 0 := by
  simp only [blockEqPoly_eq_toBoolPoly]
  rw [Clause.eval_toBoolPoly]
  have hiff := eval_blockNeClause_decodeOpt_eq_some (gridPredVar u) k x
  by_cases hs : gridPred x u = some k
  · have hf : (blockNeClause (gridPredVar u) (k.val + 1)).eval x = false :=
      Bool.eq_false_iff.mpr (fun ht => (hiff.mp ht) hs)
    simp [hf, hs]
  · simp [hiff.mpr hs, hs]

private theorem eval_sum_succ_pred {R : Type*} [CommRing R] {n : ℕ}
    (i i1 a : Fin n) (P : Fin n → Prop) [DecidablePred P] (x : GridVar n → Bool) :
    MvPolynomial.eval (bitPoint x)
      (∑ k ∈ Finset.univ.filter P,
        blockEqPoly (R := R) (gridSuccVar (i, a)) (k.val + 1) *
        blockEqPoly (R := R) (gridPredVar (i1, k)) (a.val + 1)) =
    match gridSucc x (i, a) with
    | some k => if gridPred x (i1, k) = some a ∧ P k then 1 else 0
    | none => 0 := by
  rw [map_sum]
  have hterm : ∀ k : Fin n,
      MvPolynomial.eval (bitPoint x)
        (blockEqPoly (R := R) (gridSuccVar (i, a)) (k.val + 1) *
          blockEqPoly (R := R) (gridPredVar (i1, k)) (a.val + 1)) =
      if gridSucc x (i, a) = some k ∧ gridPred x (i1, k) = some a then 1 else 0 := fun k => by
    rw [map_mul, eval_blockEqPoly_gridSucc, eval_blockEqPoly_gridPred]
    by_cases h1 : gridSucc x (i, a) = some k <;> by_cases h2 : gridPred x (i1, k) = some a <;>
      simp [h1, h2]
  simp_rw [hterm]
  cases hs : gridSucc x (i, a) with
  | none => simp
  | some k =>
    by_cases hp : gridPred x (i1, k) = some a ∧ P k
    · rw [Finset.sum_eq_single k]
      · simp [hp]
      · intro k' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp.2⟩) hnot
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      by_cases heq : k = k'
      · subst heq
        have hPk : P k := (Finset.mem_filter.mp hk').2
        have hnp : ¬ gridPred x (i1, k) = some a := fun h => hp ⟨h, hPk⟩
        simp [hnp]
      · simp [heq]

private theorem eval_sum_pred_succ {R : Type*} [CommRing R] {n : ℕ}
    (i i1 a : Fin n) (Q : Fin n → Prop) [DecidablePred Q] (x : GridVar n → Bool) :
    MvPolynomial.eval (bitPoint x)
      (∑ j ∈ Finset.univ.filter Q,
        blockEqPoly (R := R) (gridPredVar (i1, a)) (j.val + 1) *
        blockEqPoly (R := R) (gridSuccVar (i, j)) (a.val + 1)) =
    match gridPred x (i1, a) with
    | some j => if gridSucc x (i, j) = some a ∧ Q j then 1 else 0
    | none => 0 := by
  rw [map_sum]
  have hterm : ∀ j : Fin n,
      MvPolynomial.eval (bitPoint x)
        (blockEqPoly (R := R) (gridPredVar (i1, a)) (j.val + 1) *
          blockEqPoly (R := R) (gridSuccVar (i, j)) (a.val + 1)) =
      if gridPred x (i1, a) = some j ∧ gridSucc x (i, j) = some a then 1 else 0 := fun j => by
    rw [map_mul, eval_blockEqPoly_gridPred, eval_blockEqPoly_gridSucc]
    by_cases h1 : gridPred x (i1, a) = some j <;> by_cases h2 : gridSucc x (i, j) = some a <;>
      simp [h1, h2]
  simp_rw [hterm]
  cases hp : gridPred x (i1, a) with
  | none => simp
  | some j =>
    by_cases hq : gridSucc x (i, j) = some a ∧ Q j
    · rw [Finset.sum_eq_single j]
      · simp [hq]
      · intro j' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq.2⟩) hnot
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun j' hj' => ?_
      by_cases heq : j = j'
      · subst heq
        have hQj : Q j := (Finset.mem_filter.mp hj').2
        have hns : ¬ gridSucc x (i, j) = some a := fun h => hq ⟨h, hQj⟩
        simp [hns]
      · simp [heq]

public theorem eval_embedSoPLPoly (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (v : SparseSoPLVar n) (x : GridVar n → Bool) :
    MvPolynomial.eval (bitPoint x) (embedSoPLPoly R n v) =
      bitVal R (embedSoPLToSparse n x v) := by
  rcases v with ⟨isPred, u, t⟩
  cases isPred with
  | false =>
    dsimp only [embedSoPLToSparse]
    rw [bitOfNat_two_eq _ (embedSoPLSuccRaw_le_two n x u) t]
    dsimp only [embedSoPLPoly, embedSoPLSuccRaw]
    by_cases hr : u.1.val + 1 < dagRows n
    · simp only [hr, ↓reduceDIte]
      by_cases hoff : u.1.val % (2 * soplDagBits n) < soplDagBits n
      · simp only [hoff, ↓reduceIte]
        rw [eval_sum_succ_pred]
        cases hs : gridSucc x _ with
        | none => fin_cases t <;> simp [bitVal]
        | some k =>
          fin_cases t <;>
            by_cases hc : gridPred x (⟨u.1.val / (2 * soplDagBits n) + 1, by
                have := u.1.isLt; simp only [dagRows_eq_mul_add] at hr
                have hb : 0 < 2 * soplDagBits n := by simp only [soplDagBits_eq_max]; omega
                have h1 : u.1.val < (n - 1) * (2 * soplDagBits n) := by omega
                have h2 : u.1.val / (2 * soplDagBits n) < n - 1 :=
                  Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩, k) =
                some (dagColA u.2) ∧
                k.val % 2 ^ (u.1.val % (2 * soplDagBits n)) = dagColM u.2 <;>
            cases hb : k.val.testBit (u.1.val % (2 * soplDagBits n)) <;>
            simp [hc, hb, bitVal]
      · simp only [hoff, ↓reduceIte]
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte]
          rw [eval_sum_pred_succ]
          cases hp : gridPred x _ with
          | none => simp [bitVal]
          | some j =>
            by_cases hc : gridSucc x (⟨u.1.val / (2 * soplDagBits n), by
                have := u.1.isLt; simp only [dagRows_eq_mul_add] at hr
                have hb : 0 < 2 * soplDagBits n := by simp only [soplDagBits_eq_max]; omega
                have h1 : u.1.val < (n - 1) * (2 * soplDagBits n) := by omega
                have h2 : u.1.val / (2 * soplDagBits n) < n - 1 :=
                  Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩, j) =
                some (dagColA u.2) ∧
                j.val / 2 ^ (u.1.val % (2 * soplDagBits n) - soplDagBits n) = dagColM u.2 <;>
              simp [hc, bitVal]
        · simp only [ht0, ↓reduceIte, map_zero]
          cases gridPred x _ with
          | none => simp [bitVal]
          | some j => dsimp only; split_ifs <;> simp [bitVal]
    · simp only [hr, ↓reduceDIte]
      by_cases htm : t.val = 0 ∧ dagColM u.2 = 0
      · simp only [htm, ↓reduceIte, true_and, map_sum]
        simp_rw [eval_blockEqPoly_gridSucc]
        cases hs : gridSucc x _ with
        | none => simp [bitVal]
        | some k =>
          simp only [Option.isSome_some, ↓reduceIte, bitVal]
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
      · simp only [htm, ↓reduceIte, map_zero]
        by_cases h0 : t.val = 0
        · have hne : dagColM u.2 ≠ 0 := fun h => htm ⟨h0, h⟩
          simp [h0, hne, bitVal]
        · simp only [h0, ↓reduceIte]; split_ifs <;> simp [bitVal]
  | true =>
    dsimp only [embedSoPLToSparse]
    rw [bitOfNat_two_eq _ (embedSoPLPredRaw_le_two n x u) t]
    dsimp only [embedSoPLPoly, embedSoPLPredRaw]
    by_cases hpos : 0 < u.1.val
    · simp only [hpos, ↓reduceDIte]
      by_cases h1 : (u.1.val - 1) % (2 * soplDagBits n) + 1 < soplDagBits n
      · simp only [h1, ↓reduceIte]
        by_cases ht1 : t.val = 0
        · simp only [ht1, ↓reduceIte]
          rw [eval_sum_succ_pred]
          cases gridSucc x _ with
          | none => simp [bitVal]
          | some k =>
            by_cases hc : gridPred x (⟨(u.1.val - 1) / (2 * soplDagBits n) + 1, by
                have := u.1.isLt; simp only [dagRows_eq_mul_add] at this
                have hb : 0 < 2 * soplDagBits n := by simp only [soplDagBits_eq_max]; omega
                have hlt : u.1.val - 1 < (n - 1) * (2 * soplDagBits n) := by omega
                have hd : (u.1.val - 1) / (2 * soplDagBits n) < n - 1 :=
                  Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩, k) =
                some (dagColA u.2) ∧
                k.val % 2 ^ ((u.1.val - 1) % (2 * soplDagBits n) + 1) = dagColM u.2 <;>
              simp [hc, bitVal]
        · simp only [ht1, ↓reduceIte, map_zero]
          cases gridSucc x _ with
          | none => simp [bitVal]
          | some k => dsimp only; split_ifs <;> simp [bitVal]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (u.1.val - 1) % (2 * soplDagBits n) + 1 = soplDagBits n
        · simp only [h2, ↓reduceIte]
          by_cases ht2 : t.val = 0
          · simp only [ht2, ↓reduceIte]
            rw [eval_sum_pred_succ]
            cases gridPred x _ with
            | none => simp [bitVal]
            | some j =>
              by_cases hc : gridSucc x (⟨(u.1.val - 1) / (2 * soplDagBits n), by
                  have := u.1.isLt; simp only [dagRows_eq_mul_add] at this
                  have hb : 0 < 2 * soplDagBits n := by simp only [soplDagBits_eq_max]; omega
                  have hlt : u.1.val - 1 < (n - 1) * (2 * soplDagBits n) := by omega
                  have hd : (u.1.val - 1) / (2 * soplDagBits n) < n - 1 :=
                    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩, j) =
                  some (dagColA u.2) ∧ j.val = dagColM u.2 <;>
                simp [hc, bitVal]
          · simp only [ht2, ↓reduceIte, map_zero]
            cases gridPred x _ with
            | none => simp [bitVal]
            | some j => dsimp only; split_ifs <;> simp [bitVal]
        · simp only [h2, ↓reduceIte]
          rw [eval_sum_pred_succ]
          cases gridPred x _ with
          | none => fin_cases t <;> simp [bitVal]
          | some j =>
            fin_cases t <;>
              by_cases hc : gridSucc x (⟨(u.1.val - 1) / (2 * soplDagBits n), by
                  have := u.1.isLt; simp only [dagRows_eq_mul_add] at this
                  have hb : 0 < 2 * soplDagBits n := by simp only [soplDagBits_eq_max]; omega
                  have hlt : u.1.val - 1 < (n - 1) * (2 * soplDagBits n) := by omega
                  have hd : (u.1.val - 1) / (2 * soplDagBits n) < n - 1 :=
                    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩, j) =
                  some (dagColA u.2) ∧
                  j.val / 2 ^ ((u.1.val - 1) % (2 * soplDagBits n) - soplDagBits n + 1) =
                    dagColM u.2 <;>
              cases hb : j.val.testBit
                  ((u.1.val - 1) % (2 * soplDagBits n) - soplDagBits n) <;>
              simp [hc, hb, bitVal]
    · simp only [hpos, ↓reduceDIte, map_zero]
      fin_cases t <;> simp [bitVal]

/-! ## Exact edge-matching and disjoint clause decomposition into `soplCNF n` -/

public theorem decodeNat_embedSucc (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    decodeNat (fun t => embedSoPLToSparse n x (sparseSoPLSuccVar u t)) =
      embedSoPLSuccRaw n x u := by
  have hlt : embedSoPLSuccRaw n x u < 2 ^ 2 := by
    have := embedSoPLSuccRaw_le_two n x u; omega
  exact decodeNat_bitOfNat hlt

public theorem decodeNat_embedPred (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (v : Fin (dagRows n) × Fin (dagCols n)) :
    decodeNat (fun t => embedSoPLToSparse n x (sparseSoPLPredVar v t)) =
      embedSoPLPredRaw n x v := by
  have hlt : embedSoPLPredRaw n x v < 2 ^ 2 := by
    have := embedSoPLPredRaw_le_two n x v; omega
  exact decodeNat_bitOfNat hlt

private theorem nat_mod_two_pow_succ (k off : ℕ) :
    k % 2 ^ (off + 1) = k % 2 ^ off + (if k.testBit off then 1 else 0) * 2 ^ off := by
  have h1 : k % 2 ^ (off + 1) = k % 2 ^ off + 2 ^ off * ((k / 2 ^ off) % 2) := by
    rw [pow_succ]
    have hdiv1 := Nat.div_add_mod k (2 ^ off)
    have hdiv2 := Nat.div_add_mod (k / 2 ^ off) 2
    have hlt1 : k % 2 ^ off < 2 ^ off := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt2 : (k / 2 ^ off) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : k = (2 ^ off * 2) * (k / 2 ^ off / 2) +
        (k % 2 ^ off + 2 ^ off * ((k / 2 ^ off) % 2)) := by
      calc k = 2 ^ off * (k / 2 ^ off) + k % 2 ^ off := hdiv1.symm
        _ = 2 ^ off * (2 * (k / 2 ^ off / 2) + (k / 2 ^ off) % 2) + k % 2 ^ off := by
            conv_lhs => rw [← hdiv2]
        _ = (2 ^ off * 2) * (k / 2 ^ off / 2) +
            (k % 2 ^ off + 2 ^ off * ((k / 2 ^ off) % 2)) := by ring
    have hlt_rem : k % 2 ^ off + 2 ^ off * ((k / 2 ^ off) % 2) < 2 ^ off * 2 := by
      have h2le : (k / 2 ^ off) % 2 ≤ 1 := by omega
      have hmle : 2 ^ off * ((k / 2 ^ off) % 2) ≤ 2 ^ off * 1 := Nat.mul_le_mul_left _ h2le
      omega
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  have hlt2 : (k / 2 ^ off) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hm : (k / 2 ^ off) % 2 = 1
  · simp [hm, mul_comm]
  · have h0 : (k / 2 ^ off) % 2 = 0 := by omega
    simp [h0]

public theorem nat_div_two_pow_eq (j s : ℕ) :
    j / 2 ^ s = 2 * (j / 2 ^ (s + 1)) + if j.testBit s then 1 else 0 := by
  have h1 : j / 2 ^ (s + 1) = (j / 2 ^ s) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv := Nat.div_add_mod (j / 2 ^ s) 2
  have hlt2 : (j / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hm : (j / 2 ^ s) % 2 = 1
  · simp only [hm, decide_true, ↓reduceIte]; omega
  · have h0 : (j / 2 ^ s) % 2 = 0 := by omega
    simp only [h0, show ¬ (0 = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Key structural invariant of `embedSoPLToSparse`: on every non-last layer `r + 1 < dagRows n`,
`embedSoPLSuccRaw` is nonzero iff `dagSuccTarget` matches a unique `c'` whose `embedSoPLPredRaw`
reciprocally points back to `(r, c)`. -/
public theorem embed_edge_matching (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (r : Fin (dagRows n)) (hr : r.val + 1 < dagRows n) (c : Fin (dagCols n)) :
    let e := embedSoPLToSparse n x
    let r1 : Fin (dagRows n) := ⟨r.val + 1, hr⟩
    (∀ d : Fin 2, sparseSoPLSuccDir e (r, c) = some d →
      ∃ c' : Fin (dagCols n), dagSuccTarget n (r, c) d = some c' ∧
        sparseSoPLPred e (r1, c') = some c) ∧
    (∀ c' : Fin (dagCols n), sparseSoPLPred e (r1, c') = some c →
      sparseSoPLSucc e (r, c) = some c') := by
  intro e r1
  let b := soplDagBits n
  have hb_pos : 0 < b := by simp only [b, soplDagBits_eq_max]; omega
  have hb2 : 0 < 2 * b := by omega
  have hi1 : r.val / (2 * b) + 1 < n := by
    have h1 : r.val < (n - 1) * (2 * b) := by
      simp only [dagRows_eq_mul_add] at hr; dsimp only [b]; omega
    have h2 : r.val / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  let i : Fin n := ⟨r.val / (2 * b), by omega⟩
  let i1 : Fin n := ⟨r.val / (2 * b) + 1, hi1⟩
  let off := r.val % (2 * b)
  have hpos1 : 0 < r1.val := Nat.succ_pos _
  have hsub1 : r1.val - 1 = r.val := Nat.add_sub_cancel r.val 1
  have hoff_lt : off < 2 * b := Nat.mod_lt _ hb2
  -- Characterize `sparseSoPLSuccDir e (r, c) = some d` via `embedSoPLSuccRaw`
  have hsd_iff : ∀ d : Fin 2, sparseSoPLSuccDir e (r, c) = some d ↔
      embedSoPLSuccRaw n x (r, c) = d.val + 1 := fun d => by
    simp only [sparseSoPLSuccDir_eq_decodeOpt]
    rw [decodeOpt_eq_some_iff, decodeNat_embedSucc]
  have hpd_iff : ∀ (c' : Fin (dagCols n)) (p : Fin 2),
      sparseSoPLPredDir e (r1, c') = some p ↔ embedSoPLPredRaw n x (r1, c') = p.val + 1 :=
    fun c' p => by
      simp only [sparseSoPLPredDir_eq_decodeOpt]
      rw [decodeOpt_eq_some_iff, decodeNat_embedPred]
  constructor
  · intro d hd
    rw [hsd_iff] at hd
    unfold embedSoPLSuccRaw at hd
    simp only [hr, ↓reduceDIte] at hd
    by_cases h1 : off + 1 < b
    · have hltb : r.val % (2 * soplDagBits n) < soplDagBits n := by dsimp only [b, off] at h1; omega
      simp only [hltb, ↓reduceIte] at hd
      cases hgs : gridSucc x (i, dagColA c) with
      | none => rw [hgs] at hd; simp at hd
      | some k =>
        rw [hgs] at hd; dsimp only at hd
        by_cases hcond : gridPred x (i1, k) = some (dagColA c) ∧ k.val % 2 ^ off = dagColM c
        · rw [ite_eq_left hcond] at hd
          have hd1 : d.val = if k.val.testBit off then 1 else 0 := by
            have := d.isLt
            cases hb : k.val.testBit off <;> simp [hb, off, b] at hd ⊢ <;> omega
          have hm_lt : dagColM c < 2 ^ off := by
            rw [← hcond.2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
          have hmod_succ : dagColM c + d.val * 2 ^ off = k.val % 2 ^ (off + 1) := by
            rw [← hcond.2, hd1, nat_mod_two_pow_succ]
          have hc'_lt : dagColM c + d.val * 2 ^ off < 2 ^ b := by
            rw [hmod_succ]
            exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
              (Nat.pow_le_pow_right (by decide) (by omega))
          let c' : Fin (dagCols n) := dagColOf (dagColA c) (dagColM c + d.val * 2 ^ off) hc'_lt
          have h1' : r.val % (2 * soplDagBits n) + 1 < soplDagBits n := h1
          have hm_lt' : dagColM c < 2 ^ (r.val % (2 * soplDagBits n)) := hm_lt
          refine ⟨c', ?_, ?_⟩
          · simp only [dagSuccTarget_eq_dite]
            simp only [hr, h1', hm_lt', ↓reduceDIte]
            rfl
          · simp only [sparseSoPLPred_eq_bind]
            have hp0 : sparseSoPLPredDir e (r1, c') = some 0 := by
              rw [hpd_iff]
              unfold embedSoPLPredRaw
              simp only [hpos1, ↓reduceDIte, hsub1, h1', ↓reduceIte]
              have hA : dagColA c' = dagColA c := dagColA_dagColOf _ _ _
              have hM : dagColM c' = k.val % 2 ^ (off + 1) := by
                rw [dagColM_dagColOf, hmod_succ]
              rw [hA, hM, hgs]; dsimp only
              have hc' : gridPred x (i1, k) = some (dagColA c) ∧
                  k.val % 2 ^ (off + 1) = k.val % 2 ^ (off + 1) := ⟨hcond.1, rfl⟩
              rw [ite_eq_left hc']; rfl
            rw [hp0, Option.bind_some]
            simp only [dagPredTarget_eq_dite]
            have hA : dagColA c' = dagColA c := dagColA_dagColOf _ _ _
            have hM : dagColM c' = k.val % 2 ^ (off + 1) := by
              rw [dagColM_dagColOf, hmod_succ]
            have hMlt : dagColM c' < 2 ^ (r.val % (2 * soplDagBits n) + 1) := by
              rw [hM]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            simp only [hpos1, hsub1, h1', Fin.val_zero, true_and, hMlt, ↓reduceDIte]
            congr 1
            have hmod_back : dagColM c' % 2 ^ (r.val % (2 * soplDagBits n)) = dagColM c := by
              change dagColM c' % 2 ^ off = dagColM c
              rw [hM, ← hcond.2]
              have hdvd : 2 ^ off ∣ 2 ^ (off + 1) := ⟨2, by rw [pow_succ]⟩
              exact Nat.mod_mod_of_dvd k.val hdvd
            apply Fin.ext
            simp only [dagColOf_eq_mk, hA, hmod_back]
            exact dagColA_mul_add_dagColM c
        · rw [ite_eq_right hcond] at hd; omega
    · by_cases h2 : off + 1 = b
      · have hltb : r.val % (2 * soplDagBits n) < soplDagBits n := by
          dsimp only [b, off] at h2; omega
        simp only [hltb, ↓reduceIte] at hd
        cases hgs : gridSucc x (i, dagColA c) with
        | none => rw [hgs] at hd; simp at hd
        | some k =>
          rw [hgs] at hd; dsimp only at hd
          by_cases hcond : gridPred x (i1, k) = some (dagColA c) ∧ k.val % 2 ^ off = dagColM c
          · rw [ite_eq_left hcond] at hd
            have hd1 : d.val = if k.val.testBit off then 1 else 0 := by
              have := d.isLt
              cases hb : k.val.testBit off <;> simp [hb, off, b] at hd ⊢ <;> omega
            have hm_lt : dagColM c < 2 ^ off := by
              rw [← hcond.2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            have hkval : dagColM c + d.val * 2 ^ (r.val % (2 * soplDagBits n)) = k.val := by
              change dagColM c + d.val * 2 ^ off = k.val
              rw [← hcond.2, hd1, ← nat_mod_two_pow_succ, h2]
              exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (le_two_pow_soplDagBits n))
            let c' : Fin (dagCols n) :=
              dagColOf k (dagColA c).val
                (lt_of_lt_of_le (dagColA c).isLt (le_two_pow_soplDagBits n))
            have h1' : ¬ (r.val % (2 * soplDagBits n) + 1 < soplDagBits n) := h1
            have h2' : r.val % (2 * soplDagBits n) + 1 = soplDagBits n := h2
            have hm_lt' : dagColM c < 2 ^ (r.val % (2 * soplDagBits n)) := hm_lt
            refine ⟨c', ?_, ?_⟩
            · simp only [dagSuccTarget_eq_dite]
              simp only [hr, h2', lt_irrefl, hm_lt', ↓reduceDIte]
              have hklt : dagColM c + d.val * 2 ^ (r.val % (2 * soplDagBits n)) < n := by
                rw [hkval]; exact k.isLt
              simp only [hklt, ↓reduceDIte]
              congr 1; apply Fin.ext; simp [dagColOf_eq_mk, c', hkval]
            · simp only [sparseSoPLPred_eq_bind]
              have hp0 : sparseSoPLPredDir e (r1, c') = some 0 := by
                rw [hpd_iff]
                unfold embedSoPLPredRaw
                simp only [hpos1, ↓reduceDIte, hsub1, h2', lt_irrefl, ↓reduceIte]
                have hA : dagColA c' = k := dagColA_dagColOf _ _ _
                have hM : dagColM c' = (dagColA c).val := dagColM_dagColOf _ _ _
                rw [hA, hM, hcond.1]; dsimp only
                have hc' : gridSucc x (i, dagColA c) = some k ∧
                    (dagColA c).val = (dagColA c).val := ⟨hgs, rfl⟩
                rw [ite_eq_left hc']; rfl
              rw [hp0, Option.bind_some]
              simp only [dagPredTarget_eq_dite]
              have hA : dagColA c' = k := dagColA_dagColOf _ _ _
              have hM : dagColM c' = (dagColA c).val := dagColM_dagColOf _ _ _
              have hMn : dagColM c' < n := by rw [hM]; exact (dagColA c).isLt
              simp only [hpos1, hsub1, h2', lt_irrefl, Fin.val_zero, true_and, hMn, ↓reduceDIte]
              congr 1
              apply Fin.ext
              have hmod_c : k.val % 2 ^ (r.val % (2 * soplDagBits n)) = dagColM c := hcond.2
              simp only [dagColOf_eq_mk, hA, hM, hmod_c]
              exact dagColA_mul_add_dagColM c
          · rw [ite_eq_right hcond] at hd; omega
      · have hnotb : ¬ r.val % (2 * soplDagBits n) < soplDagBits n := by
          dsimp only [b, off] at h1 h2; omega
        have h1' : ¬ (r.val % (2 * soplDagBits n) + 1 < soplDagBits n) := h1
        have h2' : ¬ (r.val % (2 * soplDagBits n) + 1 = soplDagBits n) := h2
        simp only [hnotb, ↓reduceIte] at hd
        cases hgp : gridPred x (i1, dagColA c) with
        | none => rw [hgp] at hd; simp at hd
        | some j =>
          rw [hgp] at hd; dsimp only at hd
          let s := off - b
          by_cases hcond : gridSucc x (i, j) = some (dagColA c) ∧ j.val / 2 ^ s = dagColM c
          · rw [ite_eq_left hcond] at hd
            have hd0 : d.val = 0 := by omega
            have hvalid : if s = 0 then dagColM c < n else dagColM c < 2 ^ (b - s) := by
              rw [← hcond.2]
              by_cases hs0 : s = 0
              · rw [ite_eq_left hs0, hs0]; simp [j.isLt]
              · rw [ite_eq_right hs0]
                have hjlt : j.val < 2 ^ b := lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n)
                have hpow : 2 ^ (b - s) * 2 ^ s = 2 ^ b := by
                  rw [← pow_add]; congr 1; omega
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpow])
            have hc'_lt : dagColM c / 2 < 2 ^ b :=
              lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.mod_lt _ (Nat.two_pow_pos _))
            let c' : Fin (dagCols n) := dagColOf (dagColA c) (dagColM c / 2) hc'_lt
            refine ⟨c', ?_, ?_⟩
            · simp only [dagSuccTarget_eq_dite]
              simp only [hr, h1', h2', hd0, true_and, ↓reduceDIte]
              have hv' : (if r.val % (2 * soplDagBits n) - soplDagBits n = 0 then dagColM c < n
                  else dagColM c < 2 ^ (soplDagBits n - (r.val % (2 * soplDagBits n) -
                    soplDagBits n))) := hvalid
              simp only [hv', ↓reduceDIte]
              rfl
            · simp only [sparseSoPLPred_eq_bind]
              let pdir : Fin 2 := if j.val.testBit s then 1 else 0
              have hdiv_s1 : dagColM c / 2 = j.val / 2 ^ (s + 1) := by
                rw [← hcond.2, pow_succ, Nat.div_div_eq_div_mul]
              have hpdir : sparseSoPLPredDir e (r1, c') = some pdir := by
                rw [hpd_iff]
                unfold embedSoPLPredRaw
                simp only [hpos1, ↓reduceDIte, hsub1, h1', h2', ↓reduceIte]
                have hA : dagColA c' = dagColA c := dagColA_dagColOf _ _ _
                have hM : dagColM c' = j.val / 2 ^ (s + 1) := by
                  rw [dagColM_dagColOf, hdiv_s1]
                rw [hA, hM, hgp]; dsimp only
                have hc' : gridSucc x (i, j) = some (dagColA c) ∧
                    j.val / 2 ^ (s + 1) = j.val / 2 ^ (s + 1) := ⟨hcond.1, rfl⟩
                rw [ite_eq_left hc']
                cases hb : j.val.testBit s <;>
                  (dsimp only [pdir, s, off, b] at hb ⊢; simp [hb])
              rw [hpdir, Option.bind_some]
              simp only [dagPredTarget_eq_dite]
              have hA : dagColA c' = dagColA c := dagColA_dagColOf _ _ _
              have hM : dagColM c' = j.val / 2 ^ (s + 1) := by
                rw [dagColM_dagColOf, hdiv_s1]
              have hq_eq : 2 * dagColM c' + pdir.val = dagColM c := by
                rw [hM, ← hcond.2, nat_div_two_pow_eq j.val s]
                dsimp only [pdir]
                cases j.val.testBit s <;> simp
              have hM_lt : dagColM c' < 2 ^ (b - (s + 1)) := by
                rw [hM]
                have hjlt : j.val < 2 ^ b := lt_of_lt_of_le j.isLt (le_two_pow_soplDagBits n)
                have hpow : 2 ^ (b - (s + 1)) * 2 ^ (s + 1) = 2 ^ b := by
                  rw [← pow_add]; congr 1; omega
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpow])
              have hq_valid : if s = 0 then 2 * dagColM c' + pdir.val < n
                  else 2 * dagColM c' + pdir.val < 2 ^ (b - s) := by
                rw [hq_eq]; exact hvalid
              simp only [hpos1, hsub1, h1', h2', ↓reduceDIte]
              have hcond_q : dagColM c' < 2 ^ (soplDagBits n -
                    (r.val % (2 * soplDagBits n) - soplDagBits n + 1)) ∧
                  (if r.val % (2 * soplDagBits n) - soplDagBits n = 0 then
                    2 * dagColM c' + pdir.val < n
                  else 2 * dagColM c' + pdir.val < 2 ^ (soplDagBits n -
                    (r.val % (2 * soplDagBits n) - soplDagBits n))) := ⟨hM_lt, hq_valid⟩
              simp only [hcond_q, and_self, ↓reduceDIte]
              congr 1; apply Fin.ext
              have hq_eq' : 2 * dagColM c' + pdir.val = dagColM c := hq_eq
              simp only [dagColOf_eq_mk, hA, hq_eq']
              exact dagColA_mul_add_dagColM c
          · rw [ite_eq_right hcond] at hd; omega
  · intro c' hp
    simp only [sparseSoPLPred_eq_bind] at hp
    cases hpd : sparseSoPLPredDir e (r1, c') with
    | none => simp [hpd] at hp
    | some p =>
      rw [hpd, Option.bind_some] at hp
      rw [hpd_iff] at hpd
      unfold embedSoPLPredRaw at hpd
      simp only [hpos1, ↓reduceDIte, hsub1] at hpd
      simp only [dagPredTarget_eq_dite] at hp
      simp only [hpos1, ↓reduceDIte, hsub1] at hp
      by_cases h1 : off + 1 < b
      · have h1' : r.val % (2 * soplDagBits n) + 1 < soplDagBits n := h1
        simp only [h1', ↓reduceIte] at hpd
        simp only [h1', ↓reduceDIte] at hp
        cases hgs : gridSucc x (i, dagColA c') with
        | none => rw [hgs] at hpd; simp at hpd
        | some k =>
          rw [hgs] at hpd; dsimp only at hpd
          by_cases hcond : gridPred x (i1, k) = some (dagColA c') ∧
              k.val % 2 ^ (off + 1) = dagColM c'
          · rw [ite_eq_left hcond] at hpd
            have hp0 : p.val = 0 := by omega
            have hMlt : dagColM c' < 2 ^ (r.val % (2 * soplDagBits n) + 1) := by
              change dagColM c' < 2 ^ (off + 1)
              rw [← hcond.2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            simp only [hp0, hMlt, and_self, ↓reduceDIte, Option.some.injEq] at hp
            have hA : dagColA c = dagColA c' := by
              rw [← hp, dagColA_dagColOf]
            have hM : dagColM c = k.val % 2 ^ off := by
              rw [← hp, dagColM_dagColOf, ← hcond.2]
              exact Nat.mod_mod_of_dvd k.val ⟨2, by rw [pow_succ]⟩
            let d : Fin 2 := if k.val.testBit off then 1 else 0
            have hsd : sparseSoPLSuccDir e (r, c) = some d := by
              rw [hsd_iff]
              unfold embedSoPLSuccRaw
              have hltb : r.val % (2 * soplDagBits n) < soplDagBits n := by
                dsimp only [b, off] at h1; omega
              simp only [hr, ↓reduceDIte, hltb, ↓reduceIte, hA, hM]
              rw [hgs]; dsimp only
              have hc' : gridPred x (i1, k) = some (dagColA c') ∧
                  k.val % 2 ^ off = k.val % 2 ^ off := ⟨hcond.1, rfl⟩
              rw [ite_eq_left hc']
              cases hb : k.val.testBit off <;>
                (dsimp only [d, off, b] at hb ⊢; simp [hb])
            simp only [sparseSoPLSucc_eq_bind]
            rw [hsd, Option.bind_some]
            simp only [dagSuccTarget_eq_dite]
            have hmlt : dagColM c < 2 ^ (r.val % (2 * soplDagBits n)) := by
              change dagColM c < 2 ^ off; rw [hM]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            simp only [hr, h1', hmlt, ↓reduceDIte]
            congr 1; apply Fin.ext
            have hstep : dagColM c + d.val * 2 ^ (r.val % (2 * soplDagBits n)) = dagColM c' := by
              change dagColM c + d.val * 2 ^ off = dagColM c'
              rw [hM, ← hcond.2, nat_mod_two_pow_succ]
              dsimp only [d]
              cases k.val.testBit off <;> simp
            simp only [dagColOf_eq_mk, hA, hstep]
            exact dagColA_mul_add_dagColM c'
          · rw [ite_eq_right hcond] at hpd; omega
      · by_cases h2 : off + 1 = b
        · have h1' : ¬ (r.val % (2 * soplDagBits n) + 1 < soplDagBits n) := h1
          have h2' : r.val % (2 * soplDagBits n) + 1 = soplDagBits n := h2
          simp only [h2', lt_irrefl, ↓reduceIte] at hpd
          simp only [h2', lt_irrefl, ↓reduceDIte] at hp
          cases hgp : gridPred x (i1, dagColA c') with
          | none => rw [hgp] at hpd; simp at hpd
          | some j =>
            rw [hgp] at hpd; dsimp only at hpd
            by_cases hcond : gridSucc x (i, j) = some (dagColA c') ∧ j.val = dagColM c'
            · rw [ite_eq_left hcond] at hpd
              have hp0 : p.val = 0 := by omega
              have hMn : dagColM c' < n := by rw [← hcond.2]; exact j.isLt
              simp only [hp0, hMn, and_self, ↓reduceDIte, Option.some.injEq] at hp
              have hA : dagColA c = j := by
                apply Fin.ext; rw [← hp, dagColA_dagColOf]; exact hcond.2.symm
              have hM : dagColM c = (dagColA c').val % 2 ^ off := by
                rw [← hp, dagColM_dagColOf]
              let k := dagColA c'
              let d : Fin 2 := if k.val.testBit off then 1 else 0
              have hsd : sparseSoPLSuccDir e (r, c) = some d := by
                rw [hsd_iff]
                unfold embedSoPLSuccRaw
                have hltb : r.val % (2 * soplDagBits n) < soplDagBits n := by
                  dsimp only [b, off] at h2; omega
                simp only [hr, ↓reduceDIte, hltb, ↓reduceIte, hA, hM]
                rw [hcond.1]; dsimp only
                have hc' : gridPred x (i1, k) = some j ∧
                    k.val % 2 ^ off = k.val % 2 ^ off := ⟨hgp, rfl⟩
                rw [ite_eq_left hc']
                cases hb : k.val.testBit off <;>
                  (dsimp only [d, off, b] at hb ⊢; simp [hb])
              simp only [sparseSoPLSucc_eq_bind]
              rw [hsd, Option.bind_some]
              simp only [dagSuccTarget_eq_dite]
              have hmlt : dagColM c < 2 ^ (r.val % (2 * soplDagBits n)) := by
                change dagColM c < 2 ^ off; rw [hM]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
              have hkval : dagColM c + d.val * 2 ^ (r.val % (2 * soplDagBits n)) = k.val := by
                change dagColM c + d.val * 2 ^ off = k.val
                rw [hM]
                have hst := nat_mod_two_pow_succ k.val off
                rw [h2, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt (le_two_pow_soplDagBits n))] at hst
                dsimp only [d, k] at hst ⊢
                cases hb : (dagColA c').val.testBit off
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hst
                  simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, zero_mul, add_zero]
                  omega
                · simp only [hb, ↓reduceIte, one_mul] at hst
                  simp only [↓reduceIte, Fin.val_one, one_mul]
                  omega
              have hklt : dagColM c + d.val * 2 ^ (r.val % (2 * soplDagBits n)) < n := by
                rw [hkval]; exact k.isLt
              simp only [hr, h2', lt_irrefl, hmlt, hklt, ↓reduceDIte]
              congr 1; apply Fin.ext
              simp only [dagColOf_eq_mk, hA, hkval, hcond.2]
              exact dagColA_mul_add_dagColM c'
            · rw [ite_eq_right hcond] at hpd; omega
        · have h1' : ¬ (r.val % (2 * soplDagBits n) + 1 < soplDagBits n) := h1
          have h2' : ¬ (r.val % (2 * soplDagBits n) + 1 = soplDagBits n) := h2
          simp only [h1', h2', ↓reduceIte] at hpd
          simp only [h1', h2', ↓reduceDIte] at hp
          let s := off - b
          cases hgp : gridPred x (i1, dagColA c') with
          | none => rw [hgp] at hpd; simp at hpd
          | some j =>
            rw [hgp] at hpd; dsimp only at hpd
            by_cases hcond : gridSucc x (i, j) = some (dagColA c') ∧
                j.val / 2 ^ (s + 1) = dagColM c'
            · rw [ite_eq_left hcond] at hpd
              have hpv : p.val = if j.val.testBit s then 1 else 0 := by
                have := p.isLt
                cases hb : j.val.testBit s <;> simp [hb, s, off, b] at hpd ⊢ <;> omega
              have hq_eq : 2 * dagColM c' + p.val = j.val / 2 ^ s := by
                rw [← hcond.2, hpv, ← nat_div_two_pow_eq]
              by_cases hqcond : dagColM c' < 2 ^ (b - (s + 1)) ∧
                  (if s = 0 then 2 * dagColM c' + p.val < n
                    else 2 * dagColM c' + p.val < 2 ^ (b - s))
              · have hqcond' : dagColM c' < 2 ^ (soplDagBits n -
                      (r.val % (2 * soplDagBits n) - soplDagBits n + 1)) ∧
                    (if r.val % (2 * soplDagBits n) - soplDagBits n = 0 then
                      2 * dagColM c' + p.val < n
                    else 2 * dagColM c' + p.val < 2 ^ (soplDagBits n -
                      (r.val % (2 * soplDagBits n) - soplDagBits n))) := hqcond
                rw [dite_eq_left hqcond'] at hp
                injection hp with hp'
                have hA : dagColA c = dagColA c' := by
                  rw [← hp', dagColA_dagColOf]
                have hM : dagColM c = j.val / 2 ^ s := by
                  rw [← hp', dagColM_dagColOf, hq_eq]
                have hsd : sparseSoPLSuccDir e (r, c) = some 0 := by
                  rw [hsd_iff]
                  unfold embedSoPLSuccRaw
                  have hnotb : ¬ r.val % (2 * soplDagBits n) < soplDagBits n := by
                    dsimp only [b, off] at h1 h2; omega
                  simp only [hr, ↓reduceDIte, hnotb, ↓reduceIte, hA, hM]
                  rw [hgp]; dsimp only
                  have hc' : gridSucc x (i, j) = some (dagColA c') ∧
                      j.val / 2 ^ s = j.val / 2 ^ s := ⟨hcond.1, rfl⟩
                  rw [ite_eq_left hc']; rfl
                simp only [sparseSoPLSucc_eq_bind]
                rw [hsd, Option.bind_some]
                simp only [dagSuccTarget_eq_dite]
                have hval : if r.val % (2 * soplDagBits n) - soplDagBits n = 0 then dagColM c < n
                    else dagColM c < 2 ^ (soplDagBits n -
                      (r.val % (2 * soplDagBits n) - soplDagBits n)) := by
                  change if s = 0 then dagColM c < n else dagColM c < 2 ^ (b - s)
                  rw [hM, ← hq_eq]; exact hqcond.2
                simp only [hr, h1', h2', Fin.val_zero, true_and, hval, ↓reduceDIte]
                congr 1; apply Fin.ext
                have hdiv : dagColM c / 2 = dagColM c' := by
                  rw [hM, ← hcond.2, pow_succ, Nat.div_div_eq_div_mul]
                simp only [dagColOf_eq_mk, hA, hdiv]
                exact dagColA_mul_add_dagColM c'
              · have hqcond' : ¬ (dagColM c' < 2 ^ (soplDagBits n -
                      (r.val % (2 * soplDagBits n) - soplDagBits n + 1)) ∧
                    (if r.val % (2 * soplDagBits n) - soplDagBits n = 0 then
                      2 * dagColM c' + p.val < n
                    else 2 * dagColM c' + p.val < 2 ^ (soplDagBits n -
                      (r.val % (2 * soplDagBits n) - soplDagBits n)))) := hqcond
                rw [dite_eq_right hqcond'] at hp; cases hp
            · rw [ite_eq_right hcond] at hpd; omega

/-- Exact active characterization of `embedSoPLToSparse` at macro-nodes `(i * 2b, (j, 0))` and at
all intermediate nodes. -/
public theorem embed_rawSucc_zero_iff (n : ℕ) [NeZero n] (x : GridVar n → Bool)
    (r : Fin (dagRows n)) (c : Fin (dagCols n)) :
    let b := soplDagBits n
    (r.val % (2 * b) = 0 → dagColM c = 0 →
      have hi : r.val / (2 * b) < n := by
        have := r.isLt; simp only [dagRows_eq_mul_add] at this
        have hb : 0 < 2 * b := by simp only [b, soplDagBits_eq_max]; omega
        have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        have hmul : (n - 1) * (2 * b) + 2 * b = n * (2 * b) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        have : r.val < n * (2 * b) := by dsimp only [b] at hmul hb ⊢; omega
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      (embedSoPLSuccRaw n x (r, c) = 0 ↔ ¬ gridActive x (⟨r.val / (2 * b), hi⟩, dagColA c))) := by
  intro b hmod0 hm0 hi
  unfold embedSoPLSuccRaw
  by_cases hr : r.val + 1 < dagRows n
  · have hmod0' : r.val % (2 * soplDagBits n) = 0 := hmod0
    have hb_pos : 0 < soplDagBits n := by simp only [soplDagBits_eq_max]; omega
    dsimp only
    rw [dite_eq_left hr, hmod0', ite_eq_left hb_pos]
    simp only [pow_zero, Nat.mod_one, hm0, and_true]
    have hi1 : r.val / (2 * b) + 1 < n := by
      have h1 : r.val < (n - 1) * (2 * b) := by
        simp only [dagRows_eq_mul_add] at hr; dsimp only [b]; omega
      have h2 : r.val / (2 * b) < n - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    simp only [gridActive_iff]
    simp only [hi1, ↓reduceDIte]
    cases hs : gridSucc x (⟨r.val / (2 * b), hi⟩, dagColA c) with
    | none => simp
    | some k =>
      simp only [Option.some.injEq, exists_eq_left']
      by_cases hp : gridPred x (⟨r.val / (2 * b) + 1, hi1⟩, k) = some (dagColA c)
      · have hp' : gridPred x (⟨r.val / (2 * soplDagBits n) + 1, hi1⟩, k) = some (dagColA c) := hp
        simp only [hp', hp, ↓reduceIte, not_true_eq_false, iff_false]
        cases k.val.testBit 0 <;> simp
      · rw [ite_eq_right hp]; simp [hp]
  · simp only [hr, ↓reduceDIte, hm0, true_and]
    have hr_last : r.val = (n - 1) * (2 * b) := by
      have := r.isLt; simp only [dagRows_eq_mul_add] at hr this; dsimp only [b]; omega
    have hdiv_last : r.val / (2 * b) = n - 1 := by
      rw [hr_last, Nat.mul_div_cancel _ (by simp only [b, soplDagBits_eq_max]; omega)]
    have hnot_lt : ¬ r.val / (2 * b) + 1 < n := by omega
    simp only [gridActive_iff]
    simp only [hnot_lt, ↓reduceDIte]
    have heq : (⟨r.val / (2 * b), hi⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩ := Fin.ext hdiv_last
    rw [heq]
    cases (gridSucc x _).isSome <;> simp

/-- Helper: map a duplicate-free sublist of `soplCNF n` to its corresponding `Finset` of clause
indices with identical sum of Boolean polynomial evaluations over any commutative ring `R`. -/
public theorem exists_finset_sum_soplCNF (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (L : List (Clause (GridVar n))) (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ soplCNF n) :
    ∃ S : Finset (Fin (soplCNF n).length),
      ∀ x : GridVar n → Bool,
        (L.map fun c => MvPolynomial.eval (bitPoint x) (c.toBoolPoly R)).sum =
        ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R) := by
  classical
  have hex : ∀ c ∈ L, ∃ idx : Fin (soplCNF n).length, (soplCNF n).get idx = c :=
    fun c hc => List.mem_iff_get.mp (hsub c hc)
  let pick (c : Clause (GridVar n)) : Option (Fin (soplCNF n).length) :=
    if h : c ∈ L then some (Classical.choose (hex c h)) else none
  let S : Finset (Fin (soplCNF n).length) :=
    (L.filterMap pick).toFinset
  have hnd_fm : (L.filterMap pick).Nodup := by
    have hgen : ∀ (xs : List (Clause (GridVar n))), xs.Nodup → (∀ c ∈ xs, c ∈ L) →
        (xs.filterMap pick).Nodup := by
      intro xs hxs hxsL
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hxs
        have haL : a ∈ L := hxsL a List.mem_cons_self
        have hp : pick a = some (Classical.choose (hex a haL)) := by simp [pick, haL]
        rw [List.filterMap_cons, hp]
        rw [List.nodup_cons]
        refine ⟨?_, ih hxs.2 (fun b hb => hxsL b (List.mem_cons_of_mem a hb))⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨b, hb_tl, hpb⟩
        have hbL : b ∈ L := hxsL b (List.mem_cons_of_mem a hb_tl)
        simp only [pick, hbL, ↓reduceDIte, Option.some.injEq] at hpb
        have hba : b = a := by
          have h1 := Classical.choose_spec (hex a haL)
          have h2 := Classical.choose_spec (hex b hbL)
          rw [hpb] at h2; exact h2.symm.trans h1
        exact hxs.1 (hba ▸ hb_tl)
    exact hgen L hnd (fun _ h => h)
  refine ⟨S, fun x => ?_⟩
  rw [List.sum_toFinset _ hnd_fm]
  have hgen : ∀ (xs : List (Clause (GridVar n))), (∀ c ∈ xs, c ∈ L) →
      (xs.map fun c => MvPolynomial.eval (bitPoint x) (c.toBoolPoly R)).sum =
      ((xs.filterMap pick).map fun idx =>
        MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly R)).sum := by
    intro xs hxsL
    induction xs with
    | nil => simp
    | cons a tl ih =>
      have haL : a ∈ L := hxsL a List.mem_cons_self
      have hp : pick a = some (Classical.choose (hex a haL)) := by simp [pick, haL]
      rw [List.map_cons, List.sum_cons, List.filterMap_cons, hp, List.map_cons, List.sum_cons,
        Classical.choose_spec (hex a haL), ih (fun b hb => hxsL b (List.mem_cons_of_mem a hb))]
  exact hgen L (fun _ h => h)

/-- Helper: injectivity of `blockNeClause` on valid values `< 2 ^ k`. -/
public theorem blockNeClause_inj {V : Type*} {k : ℕ} (var : Fin k → V)
    {w₁ w₂ : ℕ} (h1 : w₁ < 2 ^ k) (h2 : w₂ < 2 ^ k)
    (heq : blockNeClause var w₁ = blockNeClause var w₂) : w₁ = w₂ := by
  have hbits : bitOfNat k w₁ = bitOfNat k w₂ := by
    funext t
    have hlen1 : t.val < (blockNeClause var w₁).length := by
      rw [length_blockNeClause]; exact t.isLt
    have hlen2 : t.val < (blockNeClause var w₂).length := by
      rw [length_blockNeClause]; exact t.isLt
    have hget : (blockNeClause var w₁)[t.val]'hlen1 = (blockNeClause var w₂)[t.val]'hlen2 := by
      simp [heq]
    simp only [blockNeClause_eq_map, List.getElem_map, List.getElem_finRange, Prod.mk.injEq] at hget
    exact Bool.not_inj_iff.mp hget.2
  rw [← decodeNat_bitOfNat h1, ← decodeNat_bitOfNat h2, hbits]

end

end Papers.arxiv_2205_02168
