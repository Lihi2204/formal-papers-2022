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

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SoDReduction
public import Papers.arxiv_2205_02168.SoLReduction
public import Papers.arxiv_2205_02168.SparseSoD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams Pullback from `sparseSoDCNF N` to `sodCNF N`

This module defines the blockwise `O(log N)`-bit embedding `embedSoDToSparse` from `SoD_N` into
`sparseSoDCNF N` and proves `sa_pullback_sparseSoDCNF`: any degree-`d` real Sherali–Adams
refutation of `sparseSoDCNF N` pulls back to a degree-`(d + 2) * ptrBits N` Sherali–Adams
refutation of `sodCNF N` with identical conical junta evaluations on embedded inputs.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

/-! ## Blockwise embedding `SoD_N → SparseSoD_N` and SA pullback -/

/-- Boolean embedding of a `SoD_N` assignment into `SparseSoDVar N`: each variable of node
`(i, j, t, p)` depends ONLY on the `ptrBits N` bits of `sodSuccVar (i, j)`. -/
@[expose] public def embedSoDToSparse {N : ℕ} (x : SoDVar N → Bool) : SparseSoDVar N → Bool
  | (false, (i, j, ⟨t, p⟩)) =>
    match sodSucc x (i, j) with
    | none => false
    | some k => decide (k.val % 2 ^ t.val = p.val)
  | (true, (i, j, ⟨t, _⟩)) =>
    match sodSucc x (i, j) with
    | none => false
    | some k => k.val.testBit t.val

/-- Multilinear indicator polynomial of `blockNeClause var v` (`= 1` iff block `var` equals `v`). -/
@[expose] public noncomputable def blockEqPoly {V R : Type*} [CommRing R] {k : ℕ}
    (var : Fin k → V) (v : ℕ) : MvPolynomial V R :=
  (blockNeClause var v).toBoolPoly R

public theorem blockEqPoly_eq_toBoolPoly {V R : Type*} [CommRing R] {k : ℕ}
    (var : Fin k → V) (v : ℕ) :
    blockEqPoly (R := R) var v = (blockNeClause var v).toBoolPoly R := rfl

/-- Polynomial realization of `embedSoDToSparse` over `ℝ`: each `SparseSoDVar N` is mapped to an
`MvPolynomial (SoDVar N) ℝ` of degree at most `ptrBits N`. -/
public noncomputable def sparseToSoDPoly (N : ℕ) : SparseSoDVar N → MvPolynomial (SoDVar N) ℝ
  | (false, (i, j, ⟨t, p⟩)) =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val % 2 ^ t.val = p.val),
      blockEqPoly (sodSuccVar (i, j)) (k.val + 1)
  | (true, (i, j, ⟨t, _⟩)) =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val.testBit t.val = true),
      blockEqPoly (sodSuccVar (i, j)) (k.val + 1)

public theorem totalDegree_sparseToSoDPoly_le (N : ℕ) (v : SparseSoDVar N) :
    (sparseToSoDPoly N v).totalDegree ≤ ptrBits N := by
  rcases v with ⟨b, i, j, t, p⟩
  cases b <;> dsimp only [sparseToSoDPoly] <;>
  · refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro k _
    have h := Clause.totalDegree_toBoolPoly_le (R := ℝ)
      (blockNeClause (sodSuccVar (i, j)) (k.val + 1))
    rwa [length_blockNeClause] at h

public theorem eval_sparseToSoDPoly (N : ℕ) (v : SparseSoDVar N) (x : SoDVar N → Bool) :
    MvPolynomial.eval (bitPoint x) (sparseToSoDPoly N v) = bitVal ℝ (embedSoDToSparse x v) := by
  have heq_ind : ∀ (i j k : Fin N),
      MvPolynomial.eval (bitPoint x) (blockEqPoly (R := ℝ) (sodSuccVar (i, j)) (k.val + 1)) =
        if sodSucc x (i, j) = some k then 1 else 0 := by
    intro i j k
    unfold blockEqPoly
    rw [Clause.eval_toBoolPoly]
    have hiff := eval_blockNeClause_decodeOpt_eq_some (sodSuccVar (i, j)) k x
    by_cases hs : sodSucc x (i, j) = some k
    · have hf : (blockNeClause (sodSuccVar (i, j)) (k.val + 1)).eval x = false := by
        rw [← Bool.not_eq_true]
        intro ht
        exact (hiff.mp ht) hs
      simp [hf, hs]
    · have ht : (blockNeClause (sodSuccVar (i, j)) (k.val + 1)).eval x = true := hiff.mpr hs
      simp [ht, hs]
  rcases v with ⟨b, i, j, t, p⟩
  cases b with
  | false =>
    dsimp only [sparseToSoDPoly, embedSoDToSparse]
    rw [map_sum]
    simp_rw [heq_ind]
    cases hs : sodSucc x (i, j) with
    | none => simp [bitVal]
    | some k =>
      simp only [Option.some.injEq]
      by_cases hp : k.val % 2 ^ t.val = p.val
      · rw [Finset.sum_eq_single k]
        · simp [hp, bitVal]
        · intro k' _ hne; simp [Ne.symm hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hp, bitVal]
        · intro k' hk'
          have hne : k ≠ k' := fun heq => hp (heq ▸ (Finset.mem_filter.mp hk').2)
          simp [hne]
  | true =>
    dsimp only [sparseToSoDPoly, embedSoDToSparse]
    rw [map_sum]
    simp_rw [heq_ind]
    cases hs : sodSucc x (i, j) with
    | none => simp [bitVal]
    | some k =>
      simp only [Option.some.injEq]
      by_cases hb : k.val.testBit t.val = true
      · rw [Finset.sum_eq_single k]
        · simp [hb, bitVal]
        · intro k' _ hne; simp [Ne.symm hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hb⟩) hnot
      · have hbf : k.val.testBit t.val = false := Bool.eq_false_iff.mpr hb
        rw [Finset.sum_eq_zero]
        · simp [hbf, bitVal]
        · intro k' hk'
          have hne : k ≠ k' := fun heq => hb (heq ▸ (Finset.mem_filter.mp hk').2)
          simp [hne]

/-- Expand a single literal of `SparseSoDVar N` into a nonnegative list of `ptrBits N`-literal
conjunctions over `SoDVar N` (one for each `w < 2 ^ ptrBits N` where the literal holds). -/
public def pullSparseLit {N : ℕ} (l : Literal (SparseSoDVar N)) :
    List (List (Literal (SoDVar N))) :=
  let (b, i, j, ⟨t, p⟩) := l.1
  let validVal (w : ℕ) : Bool :=
    let val : Bool :=
      if _h : 0 < w ∧ w ≤ N then
        if b then (w - 1).testBit t.val
        else decide ((w - 1) % 2 ^ t.val = p.val)
      else false
    val == l.2
  ((List.range (2 ^ ptrBits N)).filter validVal).map fun w =>
    (blockNeClause (sodSuccVar (i, j)) w).map Std.Sat.Literal.negate

private theorem eval_pullSparseLit {N : ℕ} (l : Literal (SparseSoDVar N)) (x : SoDVar N → Bool) :
    ((pullSparseLit l).map fun t =>
      (if ∀ l' ∈ t, Literal.eval x l' = true then (1 : ℝ) else 0)).sum =
      if Literal.eval (embedSoDToSparse x) l = true then 1 else 0 := by
  rcases l with ⟨⟨b, i, j, ⟨t, p⟩⟩, pol⟩
  let u := (i, j)
  let raw : ℕ := decodeNat (fun s => x (sodSuccVar u s))
  have hraw_lt : raw < 2 ^ ptrBits N := decodeNat_lt _
  have hmatch_iff : ∀ w < 2 ^ ptrBits N,
      (∀ l' ∈ (blockNeClause (sodSuccVar u) w).map Std.Sat.Literal.negate,
        Literal.eval x l' = true) ↔ raw = w := by
    intro w hw
    have h1 : (∀ l' ∈ (blockNeClause (sodSuccVar u) w).map Std.Sat.Literal.negate,
        Literal.eval x l' = true) ↔ (blockNeClause (sodSuccVar u) w).eval x = false := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Literal.eval_negate, Bool.not_eq_true']
      constructor
      · intro h
        rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
        rintro ⟨l', hl', hxl'⟩
        have hf := h l' hl'
        have ht := (Literal.eval_eq_true_iff x l').mpr hxl'
        rw [hf] at ht
        exact Bool.false_ne_true ht
      · intro h l' hl'
        rw [← Bool.not_eq_true]
        intro ht
        have hct : (blockNeClause (sodSuccVar u) w).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l', hl', (Literal.eval_eq_true_iff x l').mp ht⟩
        rw [h] at hct
        exact Bool.false_ne_true hct
    rw [h1, ← Bool.not_eq_true, eval_blockNeClause_iff, not_not, decodeNat_eq_iff _ hw]
  have hval_eq :
      (if _h : 0 < raw ∧ raw ≤ N then
        if b then (raw - 1).testBit t.val
        else decide ((raw - 1) % 2 ^ t.val = p.val)
      else false) = embedSoDToSparse x (b, i, j, ⟨t, p⟩) := by
    change (if _h : 0 < decodeNat (fun s => x ((i, j), s)) ∧
        decodeNat (fun s => x ((i, j), s)) ≤ N then
      if b then (decodeNat (fun s => x ((i, j), s)) - 1).testBit t.val
      else decide ((decodeNat (fun s => x ((i, j), s)) - 1) % 2 ^ t.val = p.val)
    else false) = embedSoDToSparse x (b, i, j, ⟨t, p⟩)
    cases b <;> simp only [embedSoDToSparse, sodSucc_eq_decodeOpt, decodeOpt_eq_dite] <;>
      (by_cases hr : 0 < decodeNat (fun s => x ((i, j), s)) ∧
          decodeNat (fun s => x ((i, j), s)) ≤ N <;>
        simp [hr])
  let validVal : ℕ → Bool := fun w =>
    (if _h : 0 < w ∧ w ≤ N then
      if b then (w - 1).testBit t.val
      else decide ((w - 1) % 2 ^ t.val = p.val)
    else false) == pol
  have hsum_range : ∀ (l : List ℕ), l.Nodup → (∀ w ∈ l, w < 2 ^ ptrBits N) →
      (l.map fun w =>
        if ∀ l' ∈ (blockNeClause (sodSuccVar u) w).map Std.Sat.Literal.negate,
            Literal.eval x l' = true then (1 : ℝ) else 0).sum =
      if raw ∈ l then 1 else 0 := by
    intro l hnd hlt
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      have ha_lt := hlt a List.mem_cons_self
      rw [ih hnd.2 (fun w hw => hlt w (List.mem_cons_of_mem a hw))]
      by_cases hra : raw = a
      · subst hra
        rw [ite_eq_left_iff.mpr (fun h => (h ((hmatch_iff raw ha_lt).mpr rfl)).elim)]
        simp only [hnd.1, true_or, ↓reduceIte, add_zero]
      · rw [ite_eq_right_iff.mpr (fun h => (hra ((hmatch_iff a ha_lt).mp h)).elim)]
        simp only [hra, false_or, zero_add]
  unfold pullSparseLit
  dsimp only
  rw [List.map_map]
  have hres := hsum_range ((List.range (2 ^ ptrBits N)).filter validVal)
    ((List.nodup_range).filter _)
    (fun w hw => List.mem_range.mp (List.mem_filter.mp hw).1)
  have hmem_iff : raw ∈ (List.range (2 ^ ptrBits N)).filter validVal ↔
      Literal.eval (embedSoDToSparse x) ((b, i, j, ⟨t, p⟩), pol) = true := by
    rw [List.mem_filter, List.mem_range]
    simp only [hraw_lt, true_and, validVal, hval_eq, Literal.eval]
  change ((List.filter validVal (List.range (2 ^ ptrBits N))).map fun w =>
    if ∀ l' ∈ (blockNeClause (sodSuccVar u) w).map Std.Sat.Literal.negate,
      Literal.eval x l' = true then (1 : ℝ) else 0).sum = _
  rw [hres]
  by_cases hm : raw ∈ (List.range (2 ^ ptrBits N)).filter validVal
  · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim),
      ite_eq_left_iff.mpr (fun h => (h (hmem_iff.mp hm)).elim)]
  · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim),
      ite_eq_right_iff.mpr (fun h => (hm (hmem_iff.mpr h)).elim)]

/-- Expand a conjunction of literals over `SparseSoDVar N` into a nonnegative list of conjunctions
over `SoDVar N` of length at most `ts.length * ptrBits N`. -/
public def pullSparseTerm {N : ℕ} :
    List (Literal (SparseSoDVar N)) → List (List (Literal (SoDVar N)))
  | [] => [[]]
  | l :: ls =>
    (pullSparseLit l).flatMap fun t1 =>
      (pullSparseTerm ls).map fun t2 => t1 ++ t2

private theorem length_mem_pullSparseTerm {N : ℕ} (ls : List (Literal (SparseSoDVar N)))
    {t : List (Literal (SoDVar N))} (ht : t ∈ pullSparseTerm ls) :
    t.length ≤ ls.length * ptrBits N := by
  induction ls generalizing t with
  | nil =>
    simp only [pullSparseTerm, List.mem_singleton] at ht
    subst ht; simp
  | cons l ls ih =>
    simp only [pullSparseTerm, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨t1, ht1, t2, ht2, rfl⟩
    have h1 : t1.length = ptrBits N := by
      unfold pullSparseLit at ht1
      dsimp only at ht1
      rw [List.mem_map] at ht1
      rcases ht1 with ⟨w, _, rfl⟩
      simp [length_blockNeClause]
    have h2 := ih ht2
    simp only [List.length_append, List.length_cons, h1]
    have : (ls.length + 1) * ptrBits N = ls.length * ptrBits N + ptrBits N := Nat.succ_mul _ _
    omega

private theorem eval_pullSparseTerm {N : ℕ} (ls : List (Literal (SparseSoDVar N)))
    (x : SoDVar N → Bool) :
    ((pullSparseTerm ls).map fun t =>
      (if ∀ l' ∈ t, Literal.eval x l' = true then (1 : ℝ) else 0)).sum =
      if ∀ l ∈ ls, Literal.eval (embedSoDToSparse x) l = true then 1 else 0 := by
  induction ls with
  | nil => simp [pullSparseTerm]
  | cons l ls ih =>
    dsimp only [pullSparseTerm]
    rw [List.map_flatMap, list_sum_flatMap]
    have hstep :
        ((pullSparseLit l).map fun t1 =>
          (((pullSparseTerm ls).map fun t2 => t1 ++ t2).map fun t =>
            if ∀ l' ∈ t, Literal.eval x l' = true then (1 : ℝ) else 0).sum).sum =
        ((pullSparseLit l).map fun t1 =>
          (if ∀ l' ∈ t1, Literal.eval x l' = true then (1 : ℝ) else 0) *
          ((pullSparseTerm ls).map fun t2 =>
            if ∀ l' ∈ t2, Literal.eval x l' = true then (1 : ℝ) else 0).sum).sum := by
      congr 1
      refine List.map_congr_left fun t1 _ => ?_
      rw [List.map_map]
      have hinner : ∀ t2,
          (if ∀ l' ∈ t1 ++ t2, Literal.eval x l' = true then (1 : ℝ) else 0) =
          (if ∀ l' ∈ t1, Literal.eval x l' = true then (1 : ℝ) else 0) *
          (if ∀ l' ∈ t2, Literal.eval x l' = true then (1 : ℝ) else 0) := by
        intro t2
        by_cases h1 : ∀ l' ∈ t1, Literal.eval x l' = true
        · by_cases h2 : ∀ l' ∈ t2, Literal.eval x l' = true
          · have h12 : ∀ l' ∈ t1 ++ t2, Literal.eval x l' = true := by
              intro l' hl'
              rcases List.mem_append.mp hl' with h | h
              · exact h1 l' h
              · exact h2 l' h
            rw [ite_eq_left_iff.mpr (fun h => (h h12).elim),
              ite_eq_left_iff.mpr (fun h => (h h1).elim),
              ite_eq_left_iff.mpr (fun h => (h h2).elim), mul_one]
          · have h12 : ¬ ∀ l' ∈ t1 ++ t2, Literal.eval x l' = true := fun h =>
              h2 (fun l' hl' => h l' (List.mem_append_right t1 hl'))
            rw [ite_eq_right_iff.mpr (fun h => (h12 h).elim),
              ite_eq_left_iff.mpr (fun h => (h h1).elim),
              ite_eq_right_iff.mpr (fun h => (h2 h).elim), mul_zero]
        · have h12 : ¬ ∀ l' ∈ t1 ++ t2, Literal.eval x l' = true := fun h =>
            h1 (fun l' hl' => h l' (List.mem_append_left t2 hl'))
          rw [ite_eq_right_iff.mpr (fun h => (h12 h).elim),
            ite_eq_right_iff.mpr (fun h => (h1 h).elim), zero_mul]
      have hmul_sum : ∀ (L : List (List (Literal (SoDVar N)))) (c : ℝ),
          (L.map fun t2 => c * (if ∀ l' ∈ t2, Literal.eval x l' = true then (1 : ℝ) else 0)).sum =
          c * (L.map fun t2 =>
            if ∀ l' ∈ t2, Literal.eval x l' = true then (1 : ℝ) else 0).sum := by
        intro L c
        induction L with
        | nil => simp
        | cons a tl ihl => simp only [List.map_cons, List.sum_cons, ihl, mul_add]
      simp_rw [Function.comp_def, hinner]
      exact hmul_sum (pullSparseTerm ls)
        (if ∀ l' ∈ t1, Literal.eval x l' = true then (1 : ℝ) else 0)
    rw [hstep]
    have hfactor : ∀ (L : List (List (Literal (SoDVar N)))) (c : ℝ),
        (L.map fun t1 =>
          (if ∀ l' ∈ t1, Literal.eval x l' = true then (1 : ℝ) else 0) * c).sum =
        (L.map fun t1 =>
          if ∀ l' ∈ t1, Literal.eval x l' = true then (1 : ℝ) else 0).sum * c := by
      intro L c
      induction L with
      | nil => simp
      | cons a tl ihl => simp only [List.map_cons, List.sum_cons, ihl, add_mul]
    rw [hfactor, eval_pullSparseLit, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hl : Literal.eval (embedSoDToSparse x) l = true
    · by_cases hls : ∀ l' ∈ ls, Literal.eval (embedSoDToSparse x) l' = true
      · rw [ite_eq_left_iff.mpr (fun h => (h hl).elim),
          ite_eq_left_iff.mpr (fun h => (h hls).elim),
          ite_eq_left_iff.mpr (fun h => (h ⟨hl, hls⟩).elim), mul_one]
      · rw [ite_eq_left_iff.mpr (fun h => (h hl).elim),
          ite_eq_right_iff.mpr (fun h => (hls h).elim),
          ite_eq_right_iff.mpr (fun h => (hls h.2).elim), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => (hl h).elim), zero_mul,
        ite_eq_right_iff.mpr (fun h => (hl h.1).elim)]

/-- Pull back a real conical junta on `SparseSoDVar N` to a real conical junta on `SoDVar N` with
identical evaluations on `embedSoDToSparse x` and degree scaled by `ptrBits N`. -/
public def pullSparseJunta {N : ℕ} (J : ConicalJunta (SparseSoDVar N)) :
    ConicalJunta (SoDVar N) where
  terms := J.terms.flatMap fun p => (pullSparseTerm p.2).map fun t => (p.1, t)
  nonneg q hq := by
    simp only [List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨p, hp, t, _, rfl⟩
    exact J.nonneg p hp

public theorem eval_pullSparseJunta {N : ℕ} (J : ConicalJunta (SparseSoDVar N))
    (x : SoDVar N → Bool) :
    (pullSparseJunta J).eval x = J.eval (embedSoDToSparse x) := by
  simp only [ConicalJunta.eval_eq_sum, pullSparseJunta]
  rw [List.map_flatMap, list_sum_flatMap]
  have h1 : ∀ (L : List (ℝ × List (Literal (SparseSoDVar N)))),
      (L.map fun p =>
        (((pullSparseTerm p.2).map fun t => (p.1, t)).map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x l = true then (1 : ℝ) else 0).sum).sum =
      (L.map fun p =>
        p.1 * if ∀ l ∈ p.2, Literal.eval (embedSoDToSparse x) l = true then 1 else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      congr 1
      rw [List.map_map]
      have hsc : ∀ (ts : List (List (Literal (SoDVar N)))),
          (ts.map fun t =>
            p.1 * if ∀ l ∈ t, Literal.eval x l = true then (1 : ℝ) else 0).sum =
          p.1 * (ts.map fun t =>
            if ∀ l ∈ t, Literal.eval x l = true then (1 : ℝ) else 0).sum := by
        intro ts
        induction ts with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha, mul_add]
      change ((pullSparseTerm p.2).map fun t =>
        p.1 * if ∀ l ∈ t, Literal.eval x l = true then (1 : ℝ) else 0).sum = _
      rw [hsc (pullSparseTerm p.2), eval_pullSparseTerm]
  have hlhs_congr :
      (J.terms.map fun a =>
        ((List.map (fun t => (a.1, t)) (pullSparseTerm a.2)).map fun p =>
          p.1 * @ite ℝ (∀ l ∈ p.2, Literal.eval x l = true)
            (List.decidableBAll (fun l => Literal.eval x l = true) p.2) 1 0).sum).sum =
      (J.terms.map fun p =>
        ((List.map (fun t => (p.1, t)) (pullSparseTerm p.2)).map fun q =>
          q.1 * @ite ℝ (∀ l ∈ q.2, Literal.eval x l = true)
            Fintype.decidableForallFintype 1 0).sum).sum := by
    congr 1
    refine List.map_congr_left fun a _ => ?_
    congr 1
    refine List.map_congr_left fun q _ => ?_
    congr 1
    split_ifs <;> rfl
  refine hlhs_congr.trans ((h1 J.terms).trans ?_)
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  split_ifs <;> rfl

public theorem degree_pullSparseJunta_le {N : ℕ} (J : ConicalJunta (SparseSoDVar N)) :
    (pullSparseJunta J).degree ≤ J.degree * ptrBits N := by
  have hfold : ∀ {α : Type} (L : List (ℝ × List α)) (D : ℕ),
      (∀ p ∈ L, p.2.length ≤ D) ↔ L.foldr (fun p acc => max p.2.length acc) 0 ≤ D := by
    intro α L D
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.mem_cons, forall_eq_or_imp, List.foldr_cons, max_le_iff, ih]
  simp only [ConicalJunta.degree_eq_foldr]
  rw [← hfold]
  intro q hq
  simp only [pullSparseJunta, List.mem_flatMap, List.mem_map] at hq
  rcases hq with ⟨p, hp, t, ht, rfl⟩
  have h1 := length_mem_pullSparseTerm p.2 ht
  have h2 : p.2.length ≤ J.degree := ((hfold J.terms J.degree).mpr le_rfl) p hp
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- Every clause of `sparseSoDCNF N` evaluated on `embedSoDToSparse x` either vanishes identically
or equals a sum of clauses of `sodCNF N` (each of length `≤ 2 * ptrBits N`). -/
private theorem sparse_clause_decomp {N : ℕ} [NeZero N] (c : Clause (SparseSoDVar N))
    (hc : c ∈ sparseSoDCNF N) :
    ∃ idxs : Finset (Fin (sodCNF N).length), ∀ x : SoDVar N → Bool,
      MvPolynomial.eval (bitPoint (embedSoDToSparse x)) (c.toBoolPoly ℝ) =
        ∑ idx ∈ idxs, MvPolynomial.eval (bitPoint x) (((sodCNF N).get idx).toBoolPoly ℝ) := by
  classical
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let z : Fin N := ⟨0, hn⟩
  let last : Fin N := ⟨N - 1, Nat.sub_lt hn zero_lt_one⟩
  have heval_act : ∀ (u : SparseNode N) (x : SoDVar N → Bool),
      embedSoDToSparse x (sparseActVar u) = true ↔
        ∃ k : Fin N, sodSucc x (u.1, u.2.1) = some k ∧
          k.val % 2 ^ u.2.2.1.val = u.2.2.2.val := by
    intro ⟨i, j, t, p⟩ x
    simp only [sparseActVar_eq_pair, embedSoDToSparse]
    cases hs : sodSucc x (i, j) with
    | none => simp
    | some k => simp
  have heval_dir : ∀ (u : SparseNode N) (x : SoDVar N → Bool),
      embedSoDToSparse x (sparseDirVar u) = true ↔
        ∃ k : Fin N, sodSucc x (u.1, u.2.1) = some k ∧
          k.val.testBit u.2.2.1.val = true := by
    intro ⟨i, j, t, p⟩ x
    simp only [sparseDirVar_eq_pair, embedSoDToSparse]
    cases hs : sodSucc x (i, j) with
    | none => simp
    | some k => simp
  -- Helper: sum of `blockNeClause (sodSuccVar u) w` over `w ∈ sodNullVals N` equals `1 - sodActive`
  have hnull_sum : ∀ (u : Fin N × Fin N) (x : SoDVar N → Bool),
      ((sodNullVals N).map fun w =>
        MvPolynomial.eval (bitPoint x) ((blockNeClause (sodSuccVar u) w).toBoolPoly ℝ)).sum =
      if sodActive x u then 0 else 1 := by
    intro u x
    let raw := decodeNat (fun s => x (sodSuccVar u s))
    have hraw_lt : raw < 2 ^ ptrBits N := decodeNat_lt _
    have hnd : (sodNullVals N).Nodup := by
      simp only [sodNullVals_eq_cons]
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_range.filter _⟩
      simp [List.mem_filter]
    have hlt_all : ∀ w ∈ sodNullVals N, w < 2 ^ ptrBits N := by
      intro w hw
      simp only [sodNullVals_eq_cons, List.mem_cons, List.mem_filter, List.mem_range] at hw
      rcases hw with rfl | ⟨h1, _⟩
      · exact Nat.two_pow_pos _
      · exact h1
    have hgen : ∀ (L : List ℕ), L.Nodup → (∀ w ∈ L, w < 2 ^ ptrBits N) →
        (L.map fun w =>
          MvPolynomial.eval (bitPoint x) ((blockNeClause (sodSuccVar u) w).toBoolPoly ℝ)).sum =
        if raw ∈ L then 1 else 0 := by
      intro L hLnd hLlt
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hLnd
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        rw [ih hLnd.2 (fun w hw => hLlt w (List.mem_cons_of_mem a hw)), Clause.eval_toBoolPoly]
        have ha_lt := hLlt a List.mem_cons_self
        have heq_iff : (blockNeClause (sodSuccVar u) a).eval x = false ↔ raw = a := by
          rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, decodeNat_eq_iff _ ha_lt]
        by_cases hra : raw = a
        · subst hra
          have hf := heq_iff.mpr rfl
          simp only [hf, Bool.false_eq_true, hLnd.1, true_or, ↓reduceIte, add_zero]
        · have ht : (blockNeClause (sodSuccVar u) a).eval x = true := by
            by_contra hnt; simp only [Bool.not_eq_true] at hnt; exact hra (heq_iff.mp hnt)
          simp only [ht, hra, false_or, ↓reduceIte, zero_add]
    rw [hgen (sodNullVals N) hnd hlt_all]
    have hmem_null : raw ∈ sodNullVals N ↔ ¬ sodActive x u := by
      simp only [sodNullVals_eq_cons, sodActive_iff, sodSucc_eq_decodeOpt, decodeOpt_eq_dite]
      simp only [raw, sodSuccVar_apply] at hraw_lt ⊢
      simp only [List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq]
      split_ifs with hcond
      · simp only [Option.isSome_some, not_true_eq_false, iff_false]
        rintro (h0 | ⟨_, hgt⟩) <;> omega
      · simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, iff_true]
        by_cases h0 : decodeNat (fun s => x (u, s)) = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hraw_lt, by omega⟩
    by_cases hact : sodActive x u
    · simp [hact, mt hmem_null.mp (not_not.mpr hact)]
    · simp [hact, hmem_null.mpr hact]
  -- Helper: injectivity of `w ↦ blockNeClause var w` on `w < 2 ^ k`
  have hbn_inj : ∀ {k : ℕ} (var : Fin k → SoDVar N) {w₁ w₂ : ℕ},
      w₁ < 2 ^ k → w₂ < 2 ^ k → blockNeClause var w₁ = blockNeClause var w₂ → w₁ = w₂ := by
    intro k var w₁ w₂ h1 h2 heq
    have hbits : bitOfNat k w₁ = bitOfNat k w₂ := by
      funext t
      have hlen1 : t.val < (blockNeClause var w₁).length := by
        simp [length_blockNeClause, t.isLt]
      have hlen2 : t.val < (blockNeClause var w₂).length := by
        simp [length_blockNeClause, t.isLt]
      have hget : (blockNeClause var w₁)[t.val]'hlen1 = (blockNeClause var w₂)[t.val]'hlen2 := by
        simp [heq]
      simp only [blockNeClause_eq_map, List.getElem_map, List.getElem_finRange,
        Prod.mk.injEq] at hget
      have hnot := hget.2
      cases hb1 : w₁.testBit t.val <;> cases hb2 : w₂.testBit t.val <;> simp_all [bitOfNat_apply]
    have := congrArg decodeNat hbits
    rwa [decodeNat_bitOfNat h1, decodeNat_bitOfNat h2] at this
  -- Lift a duplicate-free list of clauses of `sodCNF N` to `Finset (Fin (sodCNF N).length)`
  have hlist_to_finset : ∀ (L : List (Clause (SoDVar N))),
      L.Nodup → (∀ c' ∈ L, c' ∈ sodCNF N) →
      ∃ idxs : Finset (Fin (sodCNF N).length),
        (∀ idx ∈ idxs, (sodCNF N).get idx ∈ L) ∧
        ∀ x : SoDVar N → Bool,
          (L.map fun c' => MvPolynomial.eval (bitPoint x) (c'.toBoolPoly ℝ)).sum =
            ∑ idx ∈ idxs, MvPolynomial.eval (bitPoint x) (((sodCNF N).get idx).toBoolPoly ℝ) := by
    intro L hnd hsub
    induction L with
    | nil => exact ⟨∅, by simp, fun _ => by simp⟩
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨idxs, hidxs_mem, hidxs_sum⟩ :=
        ih hnd.2 (fun c' hc' => hsub c' (List.mem_cons_of_mem a hc'))
      have ha_mem := hsub a List.mem_cons_self
      rcases List.mem_iff_get.mp ha_mem with ⟨ia, hia⟩
      have hia_not : ia ∉ idxs := fun hin => hnd.1 (hia ▸ hidxs_mem ia hin)
      refine ⟨insert ia idxs, ?_, fun x => by
        rw [List.map_cons, List.sum_cons, Finset.sum_insert hia_not, hia, hidxs_sum x]⟩
      intro idx hidx
      rcases Finset.mem_insert.mp hidx with rfl | hidx
      · rw [hia]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (hidxs_mem idx hidx)
  have hnull_nd : (sodNullVals N).Nodup := by
    simp only [sodNullVals_eq_cons]
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_range.filter _⟩
    simp [List.mem_filter]
  have hnull_lt : ∀ w ∈ sodNullVals N, w < 2 ^ ptrBits N := by
    intro w hw
    simp only [sodNullVals_eq_cons, List.mem_cons, List.mem_filter, List.mem_range] at hw
    rcases hw with rfl | ⟨h1, _⟩
    · exact Nat.two_pow_pos _
    · exact h1
  simp only [sparseSoDCNF_eq_cons] at hc
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hc
  rcases hc with rfl | ⟨j, rfl⟩ | ⟨i, hi⟩
  · -- Source clause `[(act (0, 0), true)]`: maps to `srcClauses` of `sodCNF N`
    let L : List (Clause (SoDVar N)) :=
      (sodNullVals N).map fun w => blockNeClause (sodSuccVar (z, z)) w
    have hLnd : L.Nodup := by
      refine hnull_nd.map_on ?_
      intro w₁ hw₁ w₂ hw₂ heq
      exact hbn_inj (sodSuccVar (z, z)) (hnull_lt w₁ hw₁) (hnull_lt w₂ hw₂) heq
    have hLsub : ∀ c' ∈ L, c' ∈ sodCNF N := by
      intro c' hc'
      simp only [L, List.mem_map] at hc'
      rcases hc' with ⟨w, hw, rfl⟩
      simp only [sodCNF_eq_append]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩))
    obtain ⟨idxs, _, hsum⟩ := hlist_to_finset L hLnd hLsub
    refine ⟨idxs, fun x => ?_⟩
    rw [← hsum x]
    simp only [L, List.map_map]
    have hsum' := hnull_sum (z, z) x
    change _ = ((sodNullVals N).map fun w =>
      MvPolynomial.eval (bitPoint x) ((blockNeClause (sodSuccVar (z, z)) w).toBoolPoly ℝ)).sum
    rw [hsum', Clause.eval_toBoolPoly]
    have hact_iff : embedSoDToSparse x (sparseActVar (sparseMacro z z)) = true ↔
        sodActive x (z, z) := by
      rw [heval_act]
      simp [sparseMacro_eq_tuple, sodActive_iff, Option.isSome_iff_exists, Nat.mod_one]
    by_cases hact : sodActive x (z, z)
    · have hcl : Clause.eval (embedSoDToSparse x)
          [(sparseActVar (sparseMacro z z), true)] = true := by
        rw [Clause.eval_eq_true_iff]
        exact ⟨_, List.mem_cons_self, hact_iff.mpr hact⟩
      rw [ite_eq_left_iff.mpr (fun h => (h hcl).elim),
        ite_eq_left_iff.mpr (fun h => (h hact).elim)]
    · have hcl : Clause.eval (embedSoDToSparse x)
          [(sparseActVar (sparseMacro z z), true)] = false := by
        rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
        rintro ⟨l, hl, hxl⟩; simp only [List.mem_singleton] at hl; subst hl
        exact hact (hact_iff.mp hxl)
      rw [ite_eq_right_iff.mpr (fun h => (Bool.false_ne_true (hcl.symm.trans h)).elim),
        ite_eq_right_iff.mpr (fun h => (hact h).elim)]
  · -- Last-row clause `[(act (last, j), false)]`: maps to `lastRowClauses` of `sodCNF N`
    let L : List (Clause (SoDVar N)) :=
      (List.finRange N).map fun k => blockNeClause (sodSuccVar (last, j)) (k.val + 1)
    have hLnd : L.Nodup := by
      refine (List.nodup_finRange N).map_on ?_
      intro k₁ _ k₂ _ heq
      have h1 : k₁.val + 1 < 2 ^ ptrBits N := by have := lt_two_pow_ptrBits N; omega
      have h2 : k₂.val + 1 < 2 ^ ptrBits N := by have := lt_two_pow_ptrBits N; omega
      have hv := hbn_inj (sodSuccVar (last, j)) h1 h2 heq
      exact Fin.ext (by omega)
    have hLsub : ∀ c' ∈ L, c' ∈ sodCNF N := by
      intro c' hc'
      simp only [L, List.mem_map] at hc'
      rcases hc' with ⟨k, _, rfl⟩
      simp only [sodCNF_eq_append]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨j, k, rfl⟩)
    obtain ⟨idxs, _, hsum⟩ := hlist_to_finset L hLnd hLsub
    refine ⟨idxs, fun x => ?_⟩
    rw [← hsum x]
    simp only [L, List.map_map, Function.comp_def]
    have hsum_k :
        ((List.finRange N).map fun k =>
          MvPolynomial.eval (bitPoint x)
            ((blockNeClause (sodSuccVar (last, j)) (k.val + 1)).toBoolPoly ℝ)).sum =
        if sodActive x (last, j) then 1 else 0 := by
      rw [← Fin.sum_univ_def]
      have hterm : ∀ k : Fin N,
          MvPolynomial.eval (bitPoint x)
            ((blockNeClause (sodSuccVar (last, j)) (k.val + 1)).toBoolPoly ℝ) =
          if sodSucc x (last, j) = some k then 1 else 0 := by
        intro k
        rw [Clause.eval_toBoolPoly]
        have hiff := eval_blockNeClause_decodeOpt_eq_some (sodSuccVar (last, j)) k x
        by_cases hs : sodSucc x (last, j) = some k
        · have hf : (blockNeClause (sodSuccVar (last, j)) (k.val + 1)).eval x = false :=
            Bool.eq_false_iff.mpr (fun ht => (hiff.mp ht) hs)
          simp [hf, hs]
        · simp [hiff.mpr hs, hs]
      simp_rw [hterm]
      cases hs : sodSucc x (last, j) with
      | none => simp [sodActive_iff, hs]
      | some k =>
        simp only [sodActive_iff, hs, Option.isSome_some, ↓reduceIte, Option.some.injEq]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hsum_k, Clause.eval_toBoolPoly]
    have hact_iff : embedSoDToSparse x (sparseActVar (sparseMacro last j)) = true ↔
        sodActive x (last, j) := by
      rw [heval_act]
      simp [sparseMacro_eq_tuple, sodActive_iff, Option.isSome_iff_exists, Nat.mod_one]
    by_cases hact : sodActive x (last, j)
    · have hcl : Clause.eval (embedSoDToSparse x)
          [(sparseActVar (sparseMacro last j), false)] = false := by
        rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
        rintro ⟨l, hl, hxl⟩; simp only [List.mem_singleton] at hl; subst hl
        have ht := hact_iff.mpr hact
        simp [ht] at hxl
      rw [ite_eq_right_iff.mpr (fun h => (Bool.false_ne_true (hcl.symm.trans h)).elim),
        ite_eq_left_iff.mpr (fun h => (h hact).elim)]
    · have hcl : Clause.eval (embedSoDToSparse x)
          [(sparseActVar (sparseMacro last j), false)] = true := by
        rw [Clause.eval_eq_true_iff]
        refine ⟨_, List.mem_cons_self, ?_⟩
        have hf : embedSoDToSparse x (sparseActVar (sparseMacro last j)) = false :=
          Bool.eq_false_iff.mpr (mt hact_iff.mp hact)
        simp [hf]
      rw [ite_eq_left_iff.mpr (fun h => (h hcl).elim),
        ite_eq_right_iff.mpr (fun h => (hact h).elim)]
  · -- Step clauses
    by_cases hlt : i.val + 1 < N
    · simp only [hlt, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, t, p, hp⟩
      let u : SparseNode N := (i, j, ⟨t, p⟩)
      by_cases ht : t.val + 1 < sparseBits N
      · -- Internal tree transition: always satisfied on `embedSoDToSparse x`!
        simp only [ht, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        refine ⟨∅, fun x => ?_⟩
        simp only [Finset.sum_empty, Clause.eval_toBoolPoly]
        suffices hsat : c.eval (embedSoDToSparse x) = true by simp [hsat]
        rcases hp with rfl | rfl
        · rw [Clause.eval_eq_true_iff]
          by_cases hact : embedSoDToSparse x (sparseActVar u) = true
          · rcases (heval_act u x).mp hact with ⟨k, hsk, hmod⟩
            dsimp only [u] at hsk hmod
            by_cases hbit : k.val.testBit t.val = true
            · exact ⟨(sparseDirVar u, true), by simp [u],
                (heval_dir u x).mpr ⟨k, hsk, hbit⟩⟩
            · have hbf : k.val.testBit t.val = false := Bool.eq_false_iff.mpr hbit
              refine ⟨(sparseActVar (sparseChild i j t ht p false), true), by simp, ?_⟩
              rw [heval_act]
              refine ⟨k, hsk, ?_⟩
              simp only [sparseChild_eq_tuple, Bool.false_eq_true, ↓reduceIte]
              have hdiv : k.val % 2 ^ (t.val + 1) = k.val % 2 ^ t.val := by
                have h1 : k.val % 2 ^ (t.val + 1) =
                    k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2) := by
                  rw [pow_succ]
                  have hdiv1 := Nat.div_add_mod k.val (2 ^ t.val)
                  have hdiv2 := Nat.div_add_mod (k.val / 2 ^ t.val) 2
                  have hlt1 : k.val % 2 ^ t.val < 2 ^ t.val := Nat.mod_lt _ (Nat.two_pow_pos _)
                  have hlt2 : (k.val / 2 ^ t.val) % 2 < 2 := Nat.mod_lt _ (by decide)
                  have hdecomp : k.val = (2 ^ t.val * 2) * (k.val / 2 ^ t.val / 2) +
                      (k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2)) := by
                    calc k.val = 2 ^ t.val * (k.val / 2 ^ t.val) + k.val % 2 ^ t.val := hdiv1.symm
                      _ = 2 ^ t.val * (2 * (k.val / 2 ^ t.val / 2) + (k.val / 2 ^ t.val) % 2) +
                            k.val % 2 ^ t.val := by conv_lhs => rw [← hdiv2]
                      _ = (2 ^ t.val * 2) * (k.val / 2 ^ t.val / 2) +
                            (k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2)) := by ring
                  have hlt_rem :
                      k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2) <
                        2 ^ t.val * 2 := by
                    nlinarith
                  conv_lhs => rw [hdecomp]
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
                have htb : (k.val / 2 ^ t.val) % 2 = 0 := by
                  rw [Nat.testBit_eq_decide_div_mod_eq] at hbf
                  have hne1 : (k.val / 2 ^ t.val) % 2 ≠ 1 := by simpa using hbf
                  omega
                rw [h1, htb, mul_zero, add_zero]
              rw [hdiv, hmod]; simp
          · exact ⟨(sparseActVar u, false), by simp [u], Bool.eq_false_iff.mpr hact⟩
        · rw [Clause.eval_eq_true_iff]
          by_cases hact : embedSoDToSparse x (sparseActVar u) = true
          · rcases (heval_act u x).mp hact with ⟨k, hsk, hmod⟩
            dsimp only [u] at hsk hmod
            by_cases hbit : k.val.testBit t.val = true
            · refine ⟨(sparseActVar (sparseChild i j t ht p true), true), by simp, ?_⟩
              rw [heval_act]
              refine ⟨k, hsk, ?_⟩
              simp only [sparseChild_eq_tuple, ↓reduceIte]
              have hdiv : k.val % 2 ^ (t.val + 1) = k.val % 2 ^ t.val + 2 ^ t.val := by
                have h1 : k.val % 2 ^ (t.val + 1) =
                    k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2) := by
                  rw [pow_succ]
                  have hdiv1 := Nat.div_add_mod k.val (2 ^ t.val)
                  have hdiv2 := Nat.div_add_mod (k.val / 2 ^ t.val) 2
                  have hlt1 : k.val % 2 ^ t.val < 2 ^ t.val := Nat.mod_lt _ (Nat.two_pow_pos _)
                  have hlt2 : (k.val / 2 ^ t.val) % 2 < 2 := Nat.mod_lt _ (by decide)
                  have hdecomp : k.val = (2 ^ t.val * 2) * (k.val / 2 ^ t.val / 2) +
                      (k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2)) := by
                    calc k.val = 2 ^ t.val * (k.val / 2 ^ t.val) + k.val % 2 ^ t.val := hdiv1.symm
                      _ = 2 ^ t.val * (2 * (k.val / 2 ^ t.val / 2) + (k.val / 2 ^ t.val) % 2) +
                            k.val % 2 ^ t.val := by conv_lhs => rw [← hdiv2]
                      _ = (2 ^ t.val * 2) * (k.val / 2 ^ t.val / 2) +
                            (k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2)) := by ring
                  have hlt_rem :
                      k.val % 2 ^ t.val + 2 ^ t.val * ((k.val / 2 ^ t.val) % 2) <
                        2 ^ t.val * 2 := by
                    nlinarith
                  conv_lhs => rw [hdecomp]
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
                have htb : (k.val / 2 ^ t.val) % 2 = 1 := by
                  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
                  simpa using hbit
                rw [h1, htb, mul_one]
              rw [hdiv, hmod]
            · exact ⟨(sparseDirVar u, false), by simp [u], by
                rw [← Bool.not_eq_true]
                intro hd
                rcases (heval_dir u x).mp hd with ⟨k', hsk', hbit'⟩
                dsimp only [u] at hsk'
                rw [hsk] at hsk'
                injection hsk' with hkk
                subst hkk
                exact hbit hbit'⟩
          · exact ⟨(sparseActVar u, false), by simp [u], Bool.eq_false_iff.mpr hact⟩
      · -- Leaf transition (`t.val + 1 = sparseBits N`)
        simp only [ht, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        have hteq : t.val + 1 = sparseBits N := by have := t.isLt; omega
        have hrecon : ∀ (k : Fin N) (bit : Bool),
            k.val % 2 ^ t.val = p.val → k.val.testBit t.val = bit →
            k.val = p.val + if bit then 2 ^ t.val else 0 := by
          intro k bit hmod hbit
          have hklt : k.val < 2 ^ (t.val + 1) := by
            rw [hteq]
            exact lt_of_lt_of_le k.isLt (le_two_pow_sparseBits N)
          have h1 : k.val = k.val % 2 ^ t.val + 2 ^ t.val * (k.val / 2 ^ t.val) := by
            have := Nat.mod_add_div k.val (2 ^ t.val)
            omega
          have hq : k.val / 2 ^ t.val < 2 := by
            rw [pow_succ] at hklt
            exact Nat.div_lt_of_lt_mul (by omega)
          have hqm : (k.val / 2 ^ t.val) % 2 = k.val / 2 ^ t.val := Nat.mod_eq_of_lt hq
          rw [Nat.testBit_eq_decide_div_mod_eq, hqm] at hbit
          cases bit with
          | false =>
            have hne1 : k.val / 2 ^ t.val ≠ 1 := by simpa using hbit
            have h0 : k.val / 2 ^ t.val = 0 := by omega
            rw [h1, hmod, h0]; simp
          | true =>
            have h1' : k.val / 2 ^ t.val = 1 := by simpa using hbit
            rw [h1, hmod, h1']; simp
        let i1 : Fin N := ⟨i.val + 1, hlt⟩
        -- Handle both `bit = false` (`k0 = p.val`) and `bit = true` (`k1 = p.val + 2 ^ t.val`)
        have hleaf_case : ∀ (bit : Bool),
            let kVal := p.val + if bit then 2 ^ t.val else 0
            let cl : Clause (SparseSoDVar N) :=
              if hk : kVal < N then
                [(sparseActVar u, false), (sparseDirVar u, !bit),
                  (sparseActVar (sparseMacro i1 ⟨kVal, hk⟩), true)]
              else [(sparseActVar u, false), (sparseDirVar u, !bit)]
            ∃ idxs : Finset (Fin (sodCNF N).length), ∀ x : SoDVar N → Bool,
              MvPolynomial.eval (bitPoint (embedSoDToSparse x)) (cl.toBoolPoly ℝ) =
                ∑ idx ∈ idxs,
                  MvPolynomial.eval (bitPoint x) (((sodCNF N).get idx).toBoolPoly ℝ) := by
          intro bit kVal cl
          by_cases hk : kVal < N
          · let kFin : Fin N := ⟨kVal, hk⟩
            let L : List (Clause (SoDVar N)) :=
              (sodNullVals N).map fun w =>
                blockNeClause (sodSuccVar (i, j)) (kFin.val + 1) ++
                blockNeClause (sodSuccVar (i1, kFin)) w
            have hLnd : L.Nodup := by
              refine hnull_nd.map_on ?_
              intro w₁ hw₁ w₂ hw₂ heq
              have hdrop := List.append_cancel_left heq
              exact hbn_inj (sodSuccVar (i1, kFin)) (hnull_lt w₁ hw₁) (hnull_lt w₂ hw₂) hdrop
            have hLsub : ∀ c' ∈ L, c' ∈ sodCNF N := by
              intro c' hc'
              simp only [L, List.mem_map] at hc'
              rcases hc' with ⟨w, hw, rfl⟩
              simp only [sodCNF_eq_append]
              simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
              refine Or.inr ⟨i, ?_⟩
              simp only [hlt, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_finRange,
                true_and]
              exact ⟨j, kFin, w, hw, rfl⟩
            obtain ⟨idxs, _, hsum⟩ := hlist_to_finset L hLnd hLsub
            refine ⟨idxs, fun x => ?_⟩
            rw [← hsum x]
            have hcl_eq : cl = [(sparseActVar u, false), (sparseDirVar u, !bit),
                (sparseActVar (sparseMacro i1 kFin), true)] := by
              dsimp only [cl]; simp only [hk, ↓reduceDIte]; rfl
            rw [hcl_eq, Clause.eval_toBoolPoly]
            have hrhs :
                (L.map fun c' => MvPolynomial.eval (bitPoint x) (c'.toBoolPoly ℝ)).sum =
                if sodSucc x (i, j) = some kFin ∧ ¬ sodActive x (i1, kFin) then 1 else 0 := by
              simp only [L, List.map_map, Function.comp_def, Clause.toBoolPoly_append, map_mul]
              have hfactor : ∀ (ws : List ℕ) (a : ℝ),
                  (ws.map fun w => a * MvPolynomial.eval (bitPoint x)
                    ((blockNeClause (sodSuccVar (i1, kFin)) w).toBoolPoly ℝ)).sum =
                  a * (ws.map fun w => MvPolynomial.eval (bitPoint x)
                    ((blockNeClause (sodSuccVar (i1, kFin)) w).toBoolPoly ℝ)).sum := by
                intro ws a
                induction ws with
                | nil => simp
                | cons w wt ihw => simp [ihw, mul_add]
              rw [hfactor, hnull_sum (i1, kFin) x, Clause.eval_toBoolPoly]
              have hiff := eval_blockNeClause_decodeOpt_eq_some (sodSuccVar (i, j)) kFin x
              by_cases hs : sodSucc x (i, j) = some kFin
              · have hf : (blockNeClause (sodSuccVar (i, j)) (kFin.val + 1)).eval x = false :=
                  Bool.eq_false_iff.mpr (fun ht => (hiff.mp ht) hs)
                by_cases hact : sodActive x (i1, kFin) <;> simp [hf, hs, hact]
              · simp [hiff.mpr hs, hs]
            rw [hrhs]
            have hfail_iff :
                Clause.eval (embedSoDToSparse x) [(sparseActVar u, false), (sparseDirVar u, !bit),
                  (sparseActVar (sparseMacro i1 kFin), true)] = false ↔
                sodSucc x (i, j) = some kFin ∧ ¬ sodActive x (i1, kFin) := by
              rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
              simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, not_or]
              have hact_next :
                  embedSoDToSparse x (sparseActVar (sparseMacro i1 kFin)) = true ↔
                    sodActive x (i1, kFin) := by
                rw [heval_act]; simp [sparseMacro_eq_tuple, sodActive_iff,
                  Option.isSome_iff_exists, Nat.mod_one]
              constructor
              · rintro ⟨h1, h2, h3⟩
                have hact_u : embedSoDToSparse x (sparseActVar u) = true := by
                  cases hv : embedSoDToSparse x (sparseActVar u)
                  · exact (h1 (by simp [hv])).elim
                  · rfl
                rcases (heval_act u x).mp hact_u with ⟨k, hsk, hmod⟩
                dsimp only [u] at hsk hmod
                have hdir_u : embedSoDToSparse x (sparseDirVar u) = bit := by
                  cases hv : embedSoDToSparse x (sparseDirVar u) <;> cases bit
                  · rfl
                  · exact (h2 (by simp [hv])).elim
                  · exact (h2 (by simp [hv])).elim
                  · rfl
                have hbit_k : k.val.testBit t.val = bit := by
                  have hd : embedSoDToSparse x (sparseDirVar u) = k.val.testBit t.val := by
                    simp [sparseDirVar_eq_pair, u, embedSoDToSparse, hsk]
                  rw [← hd, hdir_u]
                have hk_eq : k = kFin := Fin.ext (hrecon k bit hmod hbit_k)
                exact ⟨hk_eq ▸ hsk, fun ha => h3 (by simp [hact_next.mpr ha])⟩
              · rintro ⟨hsk, hnact⟩
                have hmod : kFin.val % 2 ^ t.val = p.val := by
                  dsimp only [kFin, kVal]
                  cases bit
                  · simp [Nat.mod_eq_of_lt p.isLt]
                  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
                have hbit_k : kFin.val.testBit t.val = bit := by
                  dsimp only [kFin, kVal]
                  rw [Nat.testBit_eq_decide_div_mod_eq]
                  cases bit
                  · simp [Nat.div_eq_of_lt p.isLt]
                  · have hdiv : (p.val + 2 ^ t.val) / 2 ^ t.val = 1 := by
                      rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt p.isLt]
                    simp [hdiv]
                refine ⟨?_, ?_, fun ha => hnact (hact_next.mp (by simpa using ha))⟩
                · intro hfalse
                  have ht' := (heval_act u x).mpr ⟨kFin, hsk, hmod⟩
                  rw [hfalse] at ht'; exact Bool.false_ne_true ht'
                · intro hneg
                  have hd : embedSoDToSparse x (sparseDirVar u) = bit := by
                    simp [sparseDirVar_eq_pair, u, embedSoDToSparse, hsk, hbit_k]
                  rw [hd] at hneg
                  cases bit <;> simp at hneg
            by_cases hcond : sodSucc x (i, j) = some kFin ∧ ¬ sodActive x (i1, kFin)
            · have hf := hfail_iff.mpr hcond
              rw [ite_eq_right_iff.mpr (fun h => (Bool.false_ne_true (hf.symm.trans h)).elim),
                ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
            · have ht' : Clause.eval (embedSoDToSparse x) [(sparseActVar u, false),
                  (sparseDirVar u, !bit), (sparseActVar (sparseMacro i1 kFin), true)] = true := by
                by_contra hnt; simp only [Bool.not_eq_true] at hnt
                exact hcond (hfail_iff.mp hnt)
              rw [ite_eq_left_iff.mpr (fun h => (h ht').elim),
                ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
          · -- Out-of-range `kVal ≥ N`: clause is always satisfied on `embedSoDToSparse x`!
            refine ⟨∅, fun x => ?_⟩
            simp only [Finset.sum_empty, Clause.eval_toBoolPoly]
            have hcl_eq : cl = [(sparseActVar u, false), (sparseDirVar u, !bit)] := by
              dsimp only [cl]; simp only [hk, ↓reduceDIte]
            rw [hcl_eq]
            suffices hsat : Clause.eval (embedSoDToSparse x)
                [(sparseActVar u, false), (sparseDirVar u, !bit)] = true by
              simp only [hsat, ↓reduceIte]
            rw [Clause.eval_eq_true_iff]
            by_cases hact : embedSoDToSparse x (sparseActVar u) = true
            · rcases (heval_act u x).mp hact with ⟨k, hsk, hmod⟩
              dsimp only [u] at hsk hmod
              refine ⟨(sparseDirVar u, !bit), by simp, ?_⟩
              have hd : embedSoDToSparse x (sparseDirVar u) = k.val.testBit t.val := by
                simp [sparseDirVar_eq_pair, u, embedSoDToSparse, hsk]
              rw [hd]
              by_contra hne
              have hbit_eq : k.val.testBit t.val = bit := by
                cases hv : k.val.testBit t.val <;> cases bit
                · rfl
                · exact (hne (by simp [hv])).elim
                · exact (hne (by simp [hv])).elim
                · rfl
              have hkeq := hrecon k bit hmod hbit_eq
              exact hk (by dsimp only [kVal]; rw [← hkeq]; exact k.isLt)
            · exact ⟨(sparseActVar u, false), by simp, Bool.eq_false_iff.mpr hact⟩
        rcases hp with rfl | rfl
        · simpa using hleaf_case false
        · simpa using hleaf_case true
    · simp only [hlt, ↓reduceDIte, List.not_mem_nil] at hi

/-- Pullback of a real Sherali–Adams refutation from `sparseSoDCNF N` to `sodCNF N`: preserves
conical junta evaluation on `embedSoDToSparse x` and scales degree by `ptrBits N`. -/
public theorem sa_pullback_sparseSoDCNF {N d : ℕ} [NeZero N]
    (π : SARefutation (sparseSoDCNF N)) (hd : π.HasDegree d) :
    ∃ π' : SARefutation (sodCNF N),
      π'.HasDegree (d * ptrBits N + 2 * ptrBits N) ∧
      ∀ x : SoDVar N → Bool, π'.junta.eval x = π.junta.eval (embedSoDToSparse x) := by
  classical
  let sub : MvPolynomial (SparseSoDVar N) ℝ →ₐ[ℝ] MvPolynomial (SoDVar N) ℝ :=
    MvPolynomial.bind₁ (sparseToSoDPoly N)
  have hsub_eval : ∀ (p : MvPolynomial (SparseSoDVar N) ℝ) (x : SoDVar N → Bool),
      MvPolynomial.eval (bitPoint x) (sub p) =
        MvPolynomial.eval (bitPoint (embedSoDToSparse x)) p := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C a => simp [sub]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p v ihp =>
      simp [sub, map_mul, ihp, MvPolynomial.bind₁_X_right, eval_sparseToSoDPoly N v x]
  have hsub_deg : ∀ p : MvPolynomial (SparseSoDVar N) ℝ,
      (sub p).totalDegree ≤ ptrBits N * p.totalDegree :=
    totalDegree_bind₁_le (sparseToSoDPoly N) (totalDegree_sparseToSoDPoly_le N)
  -- For each clause `i` of `sparseSoDCNF N`, pick its corresponding `Finset` of `sodCNF N` indices.
  let mapIdx : Fin (sparseSoDCNF N).length → Finset (Fin (sodCNF N).length) := fun i =>
    Classical.choose (sparse_clause_decomp ((sparseSoDCNF N).get i) (List.get_mem _ _))
  have hmapIdx : ∀ (i : Fin (sparseSoDCNF N).length) (x : SoDVar N → Bool),
      MvPolynomial.eval (bitPoint (embedSoDToSparse x)) (((sparseSoDCNF N).get i).toBoolPoly ℝ) =
        ∑ j ∈ mapIdx i, MvPolynomial.eval (bitPoint x) (((sodCNF N).get j).toBoolPoly ℝ) :=
    fun i => Classical.choose_spec
      (sparse_clause_decomp ((sparseSoDCNF N).get i) (List.get_mem _ _))
  let poly' : Fin (sodCNF N).length → MvPolynomial (SoDVar N) ℝ := fun j =>
    ∑ i ∈ Finset.univ.filter (fun i => j ∈ mapIdx i), sub (π.poly i)
  let π' : SARefutation (sodCNF N) := {
    poly := poly'
    junta := pullSparseJunta π.junta
    refutes := fun x => by
      rw [eval_pullSparseJunta, ← π.refutes (embedSoDToSparse x)]
      trans (∑ j : Fin (sodCNF N).length,
          ∑ i ∈ Finset.univ.filter (fun i => j ∈ mapIdx i),
            MvPolynomial.eval (bitPoint x) (sub (π.poly i)) *
            MvPolynomial.eval (bitPoint x) (((sodCNF N).get j).toBoolPoly ℝ))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_sum, Finset.sum_mul]
      · calc (∑ j : Fin (sodCNF N).length,
                ∑ i ∈ Finset.univ.filter (fun i => j ∈ mapIdx i),
                  MvPolynomial.eval (bitPoint x) (sub (π.poly i)) *
                  MvPolynomial.eval (bitPoint x) (((sodCNF N).get j).toBoolPoly ℝ))
            = ∑ j : Fin (sodCNF N).length, ∑ i : Fin (sparseSoDCNF N).length,
                if j ∈ mapIdx i then
                  MvPolynomial.eval (bitPoint x) (sub (π.poly i)) *
                  MvPolynomial.eval (bitPoint x) (((sodCNF N).get j).toBoolPoly ℝ)
                else 0 := Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
          _ = ∑ i : Fin (sparseSoDCNF N).length, ∑ j : Fin (sodCNF N).length,
                if j ∈ mapIdx i then
                  MvPolynomial.eval (bitPoint x) (sub (π.poly i)) *
                  MvPolynomial.eval (bitPoint x) (((sodCNF N).get j).toBoolPoly ℝ)
                else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_filter, map_mul, hmapIdx i x, Finset.mul_sum]
                refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
                rw [hsub_eval]
  }
  refine ⟨π', ⟨?_, ?_⟩, fun x => eval_pullSparseJunta π.junta x⟩
  · intro j _
    have hdeg_p : (poly' j).totalDegree ≤ d * ptrBits N := by
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro i _
      by_cases h0 : π.poly i = 0
      · simp [h0]
      · have h1 := hsub_deg (π.poly i)
        have h2 := hd.1 i h0
        have h3 : (π.poly i).totalDegree ≤ d := by omega
        calc (sub (π.poly i)).totalDegree ≤ ptrBits N * (π.poly i).totalDegree := h1
          _ ≤ ptrBits N * d := Nat.mul_le_mul_left _ h3
          _ = d * ptrBits N := Nat.mul_comm _ _
    have hcl_len : ((sodCNF N).get j).length ≤ 2 * ptrBits N :=
      sodCNF_width_le N (List.get_mem _ _)
    change (poly' j).totalDegree + ((sodCNF N).get j).length ≤ d * ptrBits N + 2 * ptrBits N
    omega
  · calc (pullSparseJunta π.junta).degree
        ≤ π.junta.degree * ptrBits N := degree_pullSparseJunta_le π.junta
      _ ≤ d * ptrBits N := Nat.mul_le_mul_right _ hd.2
      _ ≤ d * ptrBits N + 2 * ptrBits N := Nat.le_add_right _ _

end

end Papers.arxiv_2205_02168
