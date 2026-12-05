module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Papers.arxiv_2212_01301.EffectiveSemilinearOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List

/-!
# Computable Signed-Integer Arithmetic, Worklists, and Raw Half-Space Expansion

This module provides the `Primrec` / `Computable` foundation for the effective Ito disjoint
proper semilinear decomposition used in Section 3 (`main.tex:532-546`): signed integers encoded
as pairs `ZPair := ℕ × ℕ`, raw list index editing, a generic `PFun.fix` worklist combinator, and
the `Primrec₂` one-step half-space cutter `cutExpand`.

## Main definitions

- `ZPair`, `zVal`, `zZero`, `zNeg`, `zAdd`, `zSub`, `zMul`, `zSum`, `zPairOfInt`.
- `rawVecScale`, `rawVecDotZ`, `listEraseAt`, `listSetAt`.
- `worklistStep`, `worklistFix`: generic `PFun.fix` worklist evaluator.
- `CutTask`, `cutTaskSet`, `rawSupportCard`, `posIndices`, `negIndices`, `cutSliceChildren`,
  `cutShearAChildren`, `cutShearBChildren`, `cutExpand`.

## Main results

- `list_getD_eq_getElem`: safe `List.getD` to `List.getElem` projection helper used across raw
  vector, matrix, and period-list proofs.
- `partrec_worklistFix`, `worklistFix_nil`, `worklistFix_cons`, `worklistFix_append`.
- `primrec₂_cutExpand`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability

/-- Height-0 composition helper preventing kernel delta-unfolding of large `Primrec` defs. -/
theorem primrec_comp_barrier {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f (g a)) :=
  hf.comp hg

/-! ### Signed Integers Encoded as `ℕ × ℕ` -/

/-- A signed integer represented as a pair `(pos, neg) : ℕ × ℕ` denoting `(pos : ℤ) - (neg : ℤ)`. -/
abbrev ZPair := ℕ × ℕ

/-- The integer value of a `ZPair`. -/
def zVal (z : ZPair) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)

/-- Zero as a `ZPair`. -/
def zZero : ZPair := (0, 0)

/-- Negation on `ZPair`. -/
def zNeg (z : ZPair) : ZPair := (z.2, z.1)

/-- Addition on `ZPair`. -/
def zAdd (a b : ZPair) : ZPair := (a.1 + b.1, a.2 + b.2)

/-- Subtraction on `ZPair`. -/
def zSub (a b : ZPair) : ZPair := (a.1 + b.2, a.2 + b.1)

/-- Multiplication on `ZPair`. -/
def zMul (a b : ZPair) : ZPair := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Sum of a list of `ZPair`s. -/
def zSum (l : List ZPair) : ZPair := l.foldl zAdd zZero

/-- Encode an integer `z : ℤ` into a `ZPair`. -/
def zPairOfInt (z : ℤ) : ZPair := (z.toNat, (-z).toNat)

theorem zVal_apply (z : ZPair) : zVal z = (z.1 : ℤ) - (z.2 : ℤ) := by rfl

theorem zVal_nat (m : ℕ) : zVal (m, 0) = (m : ℤ) := by simp [zVal]

theorem zVal_zZero : zVal zZero = 0 := by simp [zVal, zZero]

theorem zVal_zNeg (z : ZPair) : zVal (zNeg z) = -zVal z := by
  simp [zVal, zNeg]

theorem zVal_zAdd (a b : ZPair) : zVal (zAdd a b) = zVal a + zVal b := by
  simp only [zVal, zAdd, Nat.cast_add]; ring

theorem zVal_zSub (a b : ZPair) : zVal (zSub a b) = zVal a - zVal b := by
  simp only [zVal, zSub, Nat.cast_add]; ring

theorem zVal_zMul (a b : ZPair) : zVal (zMul a b) = zVal a * zVal b := by
  simp only [zVal, zMul, Nat.cast_add, Nat.cast_mul]; ring

theorem zVal_zPairOfInt (z : ℤ) : zVal (zPairOfInt z) = z := by
  simp only [zVal, zPairOfInt]; omega

theorem zVal_zSum (l : List ZPair) : zVal (zSum l) = (l.map zVal).sum := by
  suffices ∀ init : ZPair, zVal (l.foldl zAdd init) = zVal init + (l.map zVal).sum by
    simpa [zSum, zVal_zZero] using this zZero
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, zVal_zAdd]
    ring

theorem zVal_eq_iff (a b : ZPair) : zVal a = zVal b ↔ a.1 + b.2 = b.1 + a.2 := by
  simp only [zVal]; omega

theorem zVal_nonneg_iff (a : ZPair) : 0 ≤ zVal a ↔ a.2 ≤ a.1 := by
  simp only [zVal]; omega

theorem zVal_pos_iff (a : ZPair) : 0 < zVal a ↔ a.2 < a.1 := by
  simp only [zVal]; omega

theorem zVal_neg_iff (a : ZPair) : zVal a < 0 ↔ a.1 < a.2 := by
  simp only [zVal]; omega

theorem zVal_dvd_iff {D : ℕ} (hD : 0 < D) (a : ZPair) :
    (D : ℤ) ∣ zVal a ↔ a.1 % D = a.2 % D := by
  simp only [zVal]
  have haZ : (D : ℤ) * ((a.1 / D : ℕ) : ℤ) + ((a.1 % D : ℕ) : ℤ) = (a.1 : ℤ) := by
    exact_mod_cast Nat.div_add_mod a.1 D
  have hbZ : (D : ℤ) * ((a.2 / D : ℕ) : ℤ) + ((a.2 % D : ℕ) : ℤ) = (a.2 : ℤ) := by
    exact_mod_cast Nat.div_add_mod a.2 D
  constructor
  · intro ⟨k, hk⟩
    have hq : ((a.1 % D : ℕ) : ℤ) - ((a.2 % D : ℕ) : ℤ) =
        (D : ℤ) * (k - (a.1 / D : ℕ) + (a.2 / D : ℕ)) := by linarith
    have hlt1 : ((a.1 % D : ℕ) : ℤ) < (D : ℤ) := by exact_mod_cast Nat.mod_lt a.1 hD
    have hlt2 : ((a.2 % D : ℕ) : ℤ) < (D : ℤ) := by exact_mod_cast Nat.mod_lt a.2 hD
    have hq0 : k - (a.1 / D : ℕ) + (a.2 / D : ℕ) = 0 := by nlinarith
    have heqZ : ((a.1 % D : ℕ) : ℤ) = ((a.2 % D : ℕ) : ℤ) := by rw [hq0, mul_zero] at hq; linarith
    exact Int.ofNat.inj heqZ
  · intro heq
    refine ⟨(a.1 / D : ℕ) - (a.2 / D : ℕ), ?_⟩
    have heqZ : ((a.1 % D : ℕ) : ℤ) = ((a.2 % D : ℕ) : ℤ) := by exact_mod_cast heq
    linarith

theorem primrec_zNeg : Primrec zNeg := Primrec.snd.pair Primrec.fst

theorem primrec₂_zAdd : Primrec₂ zAdd :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec₂_zSub : Primrec₂ zSub :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

theorem primrec₂_zMul : Primrec₂ zMul := by
  have ha1 : Primrec (fun p : ZPair × ZPair => p.1.1) := Primrec.fst.comp Primrec.fst
  have ha2 : Primrec (fun p : ZPair × ZPair => p.1.2) := Primrec.snd.comp Primrec.fst
  have hb1 : Primrec (fun p : ZPair × ZPair => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb2 : Primrec (fun p : ZPair × ZPair => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp ha1 hb1) (Primrec.nat_mul.comp ha2 hb2)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha1 hb2) (Primrec.nat_mul.comp ha2 hb1))

theorem primrec_zSum : Primrec zSum := by
  unfold zSum
  have hstep : Primrec₂ (fun (_ : List ZPair) (p : ZPair × ZPair) => zAdd p.1 p.2) :=
    primrec₂_zAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.id (Primrec.const zZero) hstep

/-! ### Raw Vector Scaling, Dot Products, and Index Editing -/

/-- Scale a `RawVec` by a scalar `c : ℕ` in dimension `d`. -/
def rawVecScale (d c : ℕ) (v : RawVec) : RawVec :=
  (List.range d).map fun i => c * v.getD i 0

theorem rawVecToFun_scale (d c : ℕ) (v : RawVec) :
    rawVecToFun d (rawVecScale d c v) = c • rawVecToFun d v := by
  funext i
  rw [rawVecToFun_apply, Pi.smul_apply, smul_eq_mul, rawVecToFun_apply]
  simp [rawVecScale, List.getD_eq_getElem?_getD, i.2]

theorem primrec₂_rawVecScale (d : ℕ) : Primrec₂ (rawVecScale d) := by
  unfold rawVecScale
  refine Primrec.list_map (Primrec.const (List.range d)) ?_
  exact Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- Signed dot product `∑ j < d, a[j] * v[j]` returning a `ZPair`. -/
def rawVecDotZ (d : ℕ) (a : List ZPair) (v : RawVec) : ZPair :=
  zSum ((List.range d).map fun j => zMul (a.getD j zZero) (v.getD j 0, 0))

theorem zVal_rawVecDotZ (d : ℕ) (a : List ZPair) (v : RawVec) :
    zVal (rawVecDotZ d a v) =
      ∑ j : Fin d, zVal (a.getD j.1 zZero) * (rawVecToFun d v j : ℤ) := by
  unfold rawVecDotZ
  rw [zVal_zSum, List.map_map]
  have hsum : ∀ (n : ℕ) (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, zVal_zMul, rawVecToFun_apply]
  simp [zVal]

theorem primrec₂_rawVecDotZ (d : ℕ) : Primrec₂ (rawVecDotZ d) := by
  unfold rawVecDotZ
  refine primrec_zSum.comp (Primrec.list_map (Primrec.const (List.range d)) ?_)
  have ha : Primrec (fun p : (List ZPair × RawVec) × ℕ => p.1.1.getD p.2 zZero) :=
    (Primrec.list_getD zZero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hv : Primrec (fun p : (List ZPair × RawVec) × ℕ => (p.1.2.getD p.2 0, 0)) :=
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair (Primrec.const 0)
  exact primrec₂_zMul.comp ha hv

/-- Remove index `j` from a list of length `k` (padding missing entries with `default`). -/
def listEraseAt {α : Type*} (default : α) (k : ℕ) (l : List α) (j : ℕ) : List α :=
  ((List.range k).filter fun i => decide (i ≠ j)).map fun i => l.getD i default

/-- Replace index `j` with `v` in a list of length `k` (padding missing entries with `default`). -/
def listSetAt {α : Type*} (default : α) (k : ℕ) (l : List α) (j : ℕ) (v : α) : List α :=
  (List.range k).map fun i => if i = j then v else l.getD i default

theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem range_filter_ne_eq (n : ℕ) (j : Fin (n + 1)) :
    (List.range (n + 1)).filter (fun i => decide (i ≠ j.1)) =
      (List.finRange n).map fun t => (j.succAbove t).1 := by
  have hsplit : List.range (n + 1) = List.range j.1 ++ [j.1] ++
      (List.range (n - j.1)).map (fun t => j.1 + 1 + t) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp; omega
    · simp only [List.getElem_range]
      by_cases hi1 : i < j.1
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases hi2 : i = j.1
        · subst hi2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
  have hsplit_eq : (List.range (n + 1)).filter (fun i => decide (i ≠ j.1)) =
      List.range j.1 ++ (List.range (n - j.1)).map (fun t => j.1 + 1 + t) := by
    rw [hsplit, List.filter_append, List.filter_append]
    have h1 : (List.range j.1).filter (fun i => decide (i ≠ j.1)) = List.range j.1 :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (ne_of_lt (List.mem_range.mp hx))
    have h2 : ([j.1]).filter (fun i => decide (i ≠ j.1)) = [] := by simp
    have h3 : ((List.range (n - j.1)).map (fun t => j.1 + 1 + t)).filter
        (fun i => decide (i ≠ j.1)) = (List.range (n - j.1)).map (fun t => j.1 + 1 + t) :=
      List.filter_eq_self.mpr fun x hx => by
        rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
        exact decide_eq_true (by omega)
    rw [h1, h2, h3, List.append_nil]
  rw [hsplit_eq]
  refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
  have ht : t < n := by simpa using h2
  rw [List.getElem_map, List.getElem_finRange]
  simp only [Fin.succAbove]
  split_ifs with hlt
  · have hlt' : t < j.1 := by simpa [Fin.lt_def] using hlt
    rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    rfl
  · have hge : ¬ t < j.1 := by simpa [Fin.lt_def] using hlt
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_range, List.getElem_map, List.getElem_range, Fin.val_succ, Fin.val_cast]
    omega

theorem listEraseAt_length {α : Type*} (default : α) {n : ℕ} (l : List α) (j : Fin (n + 1)) :
    (listEraseAt default (n + 1) l j.1).length = n := by
  rw [listEraseAt, List.length_map, range_filter_ne_eq n j, List.length_map, List.length_finRange]

theorem listEraseAt_getElem {α : Type*} (default : α) {n : ℕ} (l : List α) (j : Fin (n + 1))
    (t : Fin n) :
    (listEraseAt default (n + 1) l j.1)[t.1]'(by rw [listEraseAt_length]; exact t.2) =
      l.getD (j.succAbove t).1 default := by
  simp only [listEraseAt, List.getElem_map]
  congr 1
  have h := congrArg (fun xs : List ℕ => xs.getD t.1 0) (range_filter_ne_eq n j)
  have h1 : ((List.range (n + 1)).filter (fun i => decide (i ≠ j.1))).getD t.1 0 =
      ((List.range (n + 1)).filter (fun i => decide (i ≠ j.1)))[t.1]'(by
        rw [range_filter_ne_eq n j]; simp [t.2]) :=
    list_getD_eq_getElem _ _ _ _
  have h2 : ((List.finRange n).map fun s => (j.succAbove s).1).getD t.1 0 =
      (j.succAbove t).1 := by
    rw [list_getD_eq_getElem _ _ _ (by simp [t.2]), List.getElem_map, List.getElem_finRange]
    rfl
  exact h1.symm.trans (h.trans h2)

theorem listEraseAt_getD {α : Type*} (default : α) {n : ℕ} (l : List α) (j : Fin (n + 1))
    (t : Fin n) :
    (listEraseAt default (n + 1) l j.1).getD t.1 default = l.getD (j.succAbove t).1 default := by
  have hlt : t.1 < (listEraseAt default (n + 1) l j.1).length := by
    rw [listEraseAt_length]; exact t.2
  rw [list_getD_eq_getElem _ _ _ hlt, listEraseAt_getElem]

theorem listSetAt_length {α : Type*} (default : α) (k : ℕ) (l : List α) (j : ℕ) (v : α) :
    (listSetAt default k l j v).length = k := by
  simp [listSetAt]

theorem listSetAt_getElem {α : Type*} (default : α) {k : ℕ} (l : List α) (j : ℕ) (v : α)
    (t : Fin k) :
    (listSetAt default k l j v)[t.1]'(by rw [listSetAt_length]; exact t.2) =
      if t.1 = j then v else l.getD t.1 default := by
  simp [listSetAt]

theorem listSetAt_getD {α : Type*} (default : α) {k : ℕ} (l : List α) (j : ℕ) (v : α)
    (t : Fin k) :
    (listSetAt default k l j v).getD t.1 default =
      if t.1 = j then v else l.getD t.1 default := by
  have hlt : t.1 < (listSetAt default k l j v).length := by
    rw [listSetAt_length]; exact t.2
  rw [list_getD_eq_getElem _ _ _ hlt, listSetAt_getElem]

theorem primrec_listEraseAt {α : Type*} [Primcodable α] (default : α) :
    Primrec (fun p : (ℕ × List α) × ℕ => listEraseAt default p.1.1 p.1.2 p.2) := by
  unfold listEraseAt
  have hrange : Primrec (fun p : (ℕ × List α) × ℕ => List.range p.1.1) :=
    Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)
  have hrel : PrimrecRel (fun (i : ℕ) (p : (ℕ × List α) × ℕ) => i ≠ p.2) :=
    (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.snd.comp Primrec.snd)).not
  have hfilt : Primrec (fun p : (ℕ × List α) × ℕ =>
      (List.range p.1.1).filter fun i => decide (i ≠ p.2)) :=
    (PrimrecRel.listFilter hrel).comp hrange Primrec.id
  exact Primrec.list_map hfilt
    ((Primrec.list_getD default).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem primrec_listSetAt {α : Type*} [Primcodable α] (default : α) :
    Primrec (fun p : ((ℕ × List α) × ℕ) × α => listSetAt default p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  unfold listSetAt
  have hrange : Primrec (fun p : ((ℕ × List α) × ℕ) × α => List.range p.1.1.1) :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  refine Primrec.list_map hrange ?_
  have hcond : PrimrecPred (fun q : (((ℕ × List α) × ℕ) × α) × ℕ => q.2 = q.1.1.2) :=
    PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact Primrec.ite hcond (Primrec.snd.comp Primrec.fst)
    ((Primrec.list_getD default).comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)

/-! ### Generic `PFun.fix` Worklist Combinator -/

/-- One-step list deconstruction (`Primrec`). -/
private def listUncons {α : Type*} : List α → Option (α × List α)
  | [] => none
  | a :: as => some (a, as)

private theorem primrec_listUncons {α : Type*} [Primcodable α] :
    Primrec (listUncons : List α → Option (α × List α)) := by
  have h : (listUncons : List α → Option (α × List α)) = fun l =>
      List.casesOn l none fun a as => some (a, as) := by
    funext l; cases l <;> rfl
  rw [h]
  exact Primrec.list_casesOn Primrec.id (Primrec.const none)
    (Primrec.option_some.comp Primrec.snd)

/-- Single step of a worklist machine expanding the head task and updating the accumulator. -/
def worklistStep {Task Acc : Type*} (expand : Task → Acc → List Task × Acc) :
    List Task × Acc → Acc ⊕ (List Task × Acc)
  | ([], acc) => Sum.inl acc
  | (t :: rest, acc) =>
      let p := expand t acc
      Sum.inr (p.1 ++ rest, p.2)

/-- Iterated partial evaluation of a worklist machine via `PFun.fix`. -/
def worklistFix {Task Acc : Type*} (expand : Task → Acc → List Task × Acc) :
    List Task × Acc →. Acc :=
  PFun.fix fun s => Part.some (worklistStep expand s)

theorem computable_worklistStep {Task Acc : Type*} [Primcodable Task] [Primcodable Acc]
    {expand : Task → Acc → List Task × Acc} (hexp : Computable₂ expand) :
    Computable (worklistStep expand) := by
  have heq : worklistStep expand = fun s : List Task × Acc =>
      Option.casesOn (listUncons s.1) (Sum.inl s.2) fun p =>
        Sum.inr ((expand p.1 s.2).1 ++ p.2, (expand p.1 s.2).2) := by
    funext ⟨l, a⟩; cases l <;> rfl
  rw [heq]
  have hu : Computable (fun s : List Task × Acc => listUncons s.1) :=
    (primrec_listUncons.to_comp).comp Computable.fst
  have hnil : Computable (fun s : List Task × Acc => (Sum.inl s.2 : Acc ⊕ (List Task × Acc))) :=
    Computable.sumInl.comp Computable.snd
  have hcons : Computable₂ (fun (s : List Task × Acc) (p : Task × List Task) =>
      (Sum.inr ((expand p.1 s.2).1 ++ p.2, (expand p.1 s.2).2) : Acc ⊕ (List Task × Acc))) := by
    have hq : Computable (fun x : (List Task × Acc) × (Task × List Task) =>
        expand x.2.1 x.1.2) :=
      hexp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)
    have hlist : Computable (fun x : (List Task × Acc) × (Task × List Task) =>
        (expand x.2.1 x.1.2).1 ++ x.2.2) :=
      Computable.list_append.comp (Computable.fst.comp hq) (Computable.snd.comp Computable.snd)
    exact Computable.sumInr.comp (hlist.pair (Computable.snd.comp hq))
  exact Computable.option_casesOn hu hnil hcons

theorem partrec_worklistFix {Task Acc : Type*} [Primcodable Task] [Primcodable Acc]
    {expand : Task → Acc → List Task × Acc} (hexp : Computable₂ expand) :
    Partrec (worklistFix expand) :=
  Partrec.fix (computable_worklistStep hexp).partrec

theorem worklistFix_nil {Task Acc : Type*} (expand : Task → Acc → List Task × Acc) (acc : Acc) :
    acc ∈ worklistFix expand ([], acc) :=
  PFun.fix_stop (Part.mem_some _)

theorem worklistFix_cons {Task Acc : Type*} (expand : Task → Acc → List Task × Acc)
    (t : Task) (rest : List Task) (acc : Acc) :
    worklistFix expand (t :: rest, acc) =
      worklistFix expand ((expand t acc).1 ++ rest, (expand t acc).2) :=
  PFun.fix_fwd_eq (Part.mem_some _)

theorem worklistFix_append {Task Acc : Type*} (expand : Task → Acc → List Task × Acc)
    {l₁ l₂ : List Task} {acc acc₁ : Acc}
    (h : acc₁ ∈ worklistFix expand (l₁, acc)) :
    worklistFix expand (l₁ ++ l₂, acc) = worklistFix expand (l₂, acc₁) := by
  have hgen : ∀ s : List Task × Acc, acc₁ ∈ worklistFix expand s →
      worklistFix expand (s.1 ++ l₂, s.2) = worklistFix expand (l₂, acc₁) := by
    intro s hs
    refine PFun.fixInduction (f := fun s => Part.some (worklistStep expand s)) hs ?_
    intro ⟨l, a⟩ hmem ih
    cases l with
    | nil =>
      have ha : a ∈ worklistFix expand ([], a) := worklistFix_nil expand a
      have heq : a = acc₁ := Part.mem_unique ha hmem
      subst heq; rfl
    | cons t rest =>
      have hfwd : Sum.inr ((expand t a).1 ++ rest, (expand t a).2) ∈
          Part.some (worklistStep expand (t :: rest, a)) := Part.mem_some _
      rw [List.cons_append, worklistFix_cons, ← List.append_assoc]
      exact ih ((expand t a).1 ++ rest, (expand t a).2) hfwd
  exact hgen (l₁, acc) h

/-! ### Raw Half-Space Cutting Step (`cutExpand`) -/

/-- A raw half-space cutting task `(r, const, coeff)` representing the restriction of `r` to
multiplicity vectors `x` satisfying `0 ≤ zVal const + ∑ i, zVal (coeff[i]) * x i`. -/
abbrev CutTask := RawLin × ZPair × List ZPair

/-- The set of vectors in `Fin d → ℕ` represented by a `CutTask`. -/
def cutTaskSet (d : ℕ) (task : CutTask) : Set (Fin d → ℕ) :=
  let r := rawLinToRep d task.1
  { v | ∃ x : Fin r.periods.length → ℕ,
      v = r.base + r.periodLin x ∧
      0 ≤ zVal task.2.1 +
        ∑ i : Fin r.periods.length, zVal (task.2.2.getD i.1 zZero) * (x i : ℤ) }

/-- Number of nonzero period coefficients in a `CutTask`. -/
def rawSupportCard (k : ℕ) (coeff : List ZPair) : ℕ :=
  ((List.range k).filter fun i => decide (zVal (coeff.getD i zZero) ≠ 0)).length

/-- Positive-coefficient indices `< k` of `coeff`. -/
def posIndices (k : ℕ) (coeff : List ZPair) : List ℕ :=
  (List.range k).filter fun i => decide ((coeff.getD i zZero).2 < (coeff.getD i zZero).1)

/-- Negative-coefficient indices `< k` of `coeff`. -/
def negIndices (k : ℕ) (coeff : List ZPair) : List ℕ :=
  (List.range k).filter fun i => decide ((coeff.getD i zZero).1 < (coeff.getD i zZero).2)

/-- Children for the slice-by-coordinate branch (`x j = 0, ..., B - 1`). -/
def cutSliceChildren (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair)
    (j B : ℕ) : List CutTask :=
  let ps' := listEraseAt [] r.2.length r.2 j
  let a' := listEraseAt zZero r.2.length a j
  let pj := r.2.getD j []
  let aj := a.getD j zZero
  (List.range B).map fun m =>
    ((rawVecAdd d r.1 (rawVecScale d m pj), ps'), zAdd c (zMul aj (m, 0)), a')

/-- Region-A sheared children (`p * x_i ≥ q * x_j`) for indices `(i, j)`. -/
def cutShearAChildren (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair)
    (i j : ℕ) : List CutTask :=
  let ai := a.getD i zZero
  let aj := a.getD j zZero
  let p := ai.1 - ai.2
  let q := aj.2 - aj.1
  let pi := r.2.getD i []
  let pj := r.2.getD j []
  let pij := rawVecAdd d (rawVecScale d q pi) (rawVecScale d p pj)
  let psA := listSetAt [] r.2.length r.2 j pij
  let aA := listSetAt zZero r.2.length a j zZero
  (List.range p).map fun rem =>
    let cr := (q * rem + p - 1) / p
    let bA := rawVecAdd d (rawVecAdd d r.1 (rawVecScale d cr pi)) (rawVecScale d rem pj)
    let cA := zAdd (zAdd c (zMul ai (cr, 0))) (zMul aj (rem, 0))
    ((bA, psA), cA, aA)

/-- Region-B sheared children (`q * x_j ≥ p * x_i + 1`) for indices `(i, j)`. -/
def cutShearBChildren (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair)
    (i j : ℕ) : List CutTask :=
  let ai := a.getD i zZero
  let aj := a.getD j zZero
  let p := ai.1 - ai.2
  let q := aj.2 - aj.1
  let pi := r.2.getD i []
  let pj := r.2.getD j []
  let pij := rawVecAdd d (rawVecScale d q pi) (rawVecScale d p pj)
  let psB := listSetAt [] r.2.length r.2 i pij
  let aB := listSetAt zZero r.2.length a i zZero
  (List.range q).map fun rem =>
    let dr := (p * rem + q) / q
    let bB := rawVecAdd d (rawVecAdd d r.1 (rawVecScale d rem pi)) (rawVecScale d dr pj)
    let cB := zAdd (zAdd c (zMul ai (rem, 0))) (zMul aj (dr, 0))
    ((bB, psB), cB, aB)

/-- One-step worklist expansion for `rawCutHalfspaceFn`. -/
def cutExpand (d : ℕ) (task : CutTask) (acc : RawSL) : List CutTask × RawSL :=
  let r := task.1
  let c := task.2.1
  let a := task.2.2
  let k := r.2.length
  match posIndices k a, negIndices k a with
  | [], [] => if c.2 ≤ c.1 then ([], r :: acc) else ([], acc)
  | [], j :: _ =>
      if c.1 < c.2 then ([], acc)
      else
        let q := (a.getD j zZero).2 - (a.getD j zZero).1
        let B := (c.1 - c.2) / q + 1
        (cutSliceChildren d r c a j B, acc)
  | i :: _, [] =>
      if c.2 ≤ c.1 then ([], r :: acc)
      else
        let p := (a.getD i zZero).1 - (a.getD i zZero).2
        let M := (c.2 - c.1 + p - 1) / p
        let tail : RawLin := (rawVecAdd d r.1 (rawVecScale d M (r.2.getD i [])), r.2)
        (cutSliceChildren d r c a i M, tail :: acc)
  | i :: _, j :: _ =>
      (cutShearAChildren d r c a i j ++ cutShearBChildren d r c a i j, acc)

private theorem primrec₂_posIndices : Primrec₂ posIndices := by
  unfold posIndices
  have hrel : PrimrecRel (fun (i : ℕ) (p : ℕ × List ZPair) =>
      (p.2.getD i zZero).2 < (p.2.getD i zZero).1) :=
    PrimrecRel.comp Primrec.nat_lt
      (Primrec.snd.comp ((Primrec.list_getD zZero).comp (Primrec.snd.comp Primrec.snd) Primrec.fst))
      (Primrec.fst.comp ((Primrec.list_getD zZero).comp (Primrec.snd.comp Primrec.snd) Primrec.fst))
  exact (PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp Primrec.fst) Primrec.id

private theorem primrec₂_negIndices : Primrec₂ negIndices := by
  unfold negIndices
  have hrel : PrimrecRel (fun (i : ℕ) (p : ℕ × List ZPair) =>
      (p.2.getD i zZero).1 < (p.2.getD i zZero).2) :=
    PrimrecRel.comp Primrec.nat_lt
      (Primrec.fst.comp ((Primrec.list_getD zZero).comp (Primrec.snd.comp Primrec.snd) Primrec.fst))
      (Primrec.snd.comp ((Primrec.list_getD zZero).comp (Primrec.snd.comp Primrec.snd) Primrec.fst))
  exact (PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp Primrec.fst) Primrec.id

private lemma primrec_cutTask_r : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1) :=
  Primrec.fst.comp Primrec.fst

private lemma primrec_cutTask_c : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)

private lemma primrec_cutTask_a : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)

private lemma primrec_cutTask_len : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.length) :=
  Primrec.list_length.comp (Primrec.snd.comp primrec_cutTask_r)

private theorem primrec_cutSliceChildren (d : ℕ) :
    Primrec (fun p : CutTask × (ℕ × ℕ) =>
      cutSliceChildren d p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold cutSliceChildren
  have hj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hps' : Primrec (fun p : CutTask × (ℕ × ℕ) => listEraseAt [] p.1.1.2.length p.1.1.2 p.2.1) :=
    primrec_comp_barrier (primrec_listEraseAt ([] : RawVec))
      ((primrec_cutTask_len.pair (Primrec.snd.comp primrec_cutTask_r)).pair hj)
  have ha' : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      listEraseAt zZero p.1.1.2.length p.1.2.2 p.2.1) :=
    primrec_comp_barrier (primrec_listEraseAt zZero)
      ((primrec_cutTask_len.pair primrec_cutTask_a).pair hj)
  have hpj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.getD p.2.1 []) :=
    (Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp primrec_cutTask_r) hj
  have haj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2.getD p.2.1 zZero) :=
    (Primrec.list_getD zZero).comp primrec_cutTask_a hj
  refine Primrec.list_map (Primrec.list_range.comp hB) ?_
  have hb' : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      rawVecAdd d q.1.1.1.1 (rawVecScale d q.2 (q.1.1.1.2.getD q.1.2.1 []))) :=
    (primrec₂_rawVecAdd d).comp (Primrec.fst.comp (primrec_cutTask_r.comp Primrec.fst))
      ((primrec₂_rawVecScale d).comp Primrec.snd (hpj.comp Primrec.fst))
  have hc' : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      zAdd q.1.1.2.1 (zMul (q.1.1.2.2.getD q.1.2.1 zZero) (q.2, 0))) :=
    primrec₂_zAdd.comp (primrec_cutTask_c.comp Primrec.fst)
      (primrec₂_zMul.comp (haj.comp Primrec.fst) (Primrec.snd.pair (Primrec.const 0)))
  exact (hb'.pair (hps'.comp Primrec.fst)).pair (hc'.pair (ha'.comp Primrec.fst))

private theorem primrec_cutShearAChildren (d : ℕ) :
    Primrec (fun p : CutTask × (ℕ × ℕ) =>
      cutShearAChildren d p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold cutShearAChildren
  have hi : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hai : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2.getD p.2.1 zZero) :=
    (Primrec.list_getD zZero).comp primrec_cutTask_a hi
  have haj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2.getD p.2.2 zZero) :=
    (Primrec.list_getD zZero).comp primrec_cutTask_a hj
  have hp : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      (p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2) :=
    Primrec.nat_sub.comp (Primrec.fst.comp hai) (Primrec.snd.comp hai)
  have hq : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      (p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp haj) (Primrec.fst.comp haj)
  have hpi : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.getD p.2.1 []) :=
    (Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp primrec_cutTask_r) hi
  have hpj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.getD p.2.2 []) :=
    (Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp primrec_cutTask_r) hj
  have hpij : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      rawVecAdd d
        (rawVecScale d ((p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1)
          (p.1.1.2.getD p.2.1 []))
        (rawVecScale d ((p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2)
          (p.1.1.2.getD p.2.2 []))) :=
    (primrec₂_rawVecAdd d).comp ((primrec₂_rawVecScale d).comp hq hpi)
      ((primrec₂_rawVecScale d).comp hp hpj)
  have hpsA : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      listSetAt [] p.1.1.2.length p.1.1.2 p.2.2
        (rawVecAdd d
          (rawVecScale d ((p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1)
            (p.1.1.2.getD p.2.1 []))
          (rawVecScale d ((p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2)
            (p.1.1.2.getD p.2.2 [])))) :=
    primrec_comp_barrier (primrec_listSetAt ([] : RawVec))
      (((primrec_cutTask_len.pair (Primrec.snd.comp primrec_cutTask_r)).pair hj).pair hpij)
  have haA : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      listSetAt zZero p.1.1.2.length p.1.2.2 p.2.2 zZero) :=
    primrec_comp_barrier (primrec_listSetAt zZero)
      (((primrec_cutTask_len.pair primrec_cutTask_a).pair hj).pair (Primrec.const zZero))
  refine Primrec.list_map (Primrec.list_range.comp hp) ?_
  have hcr : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      (((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1) * q.2 +
        ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) - 1) /
        ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2)) :=
    Primrec.nat_div.comp
      (Primrec.nat_sub.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (hq.comp Primrec.fst) Primrec.snd)
          (hp.comp Primrec.fst))
        (Primrec.const 1))
      (hp.comp Primrec.fst)
  have hbA : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      rawVecAdd d
        (rawVecAdd d q.1.1.1.1
          (rawVecScale d
            ((((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1) * q.2 +
              ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) - 1) /
              ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2))
            (q.1.1.1.2.getD q.1.2.1 [])))
        (rawVecScale d q.2 (q.1.1.1.2.getD q.1.2.2 []))) :=
    (primrec₂_rawVecAdd d).comp
      ((primrec₂_rawVecAdd d).comp (Primrec.fst.comp (primrec_cutTask_r.comp Primrec.fst))
        ((primrec₂_rawVecScale d).comp hcr (hpi.comp Primrec.fst)))
      ((primrec₂_rawVecScale d).comp Primrec.snd (hpj.comp Primrec.fst))
  have hcA : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      zAdd
        (zAdd q.1.1.2.1
          (zMul (q.1.1.2.2.getD q.1.2.1 zZero)
            ((((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1) * q.2 +
              ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) - 1) /
              ((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2), 0)))
        (zMul (q.1.1.2.2.getD q.1.2.2 zZero) (q.2, 0))) :=
    primrec₂_zAdd.comp
      (primrec₂_zAdd.comp (primrec_cutTask_c.comp Primrec.fst)
        (primrec₂_zMul.comp (hai.comp Primrec.fst) (hcr.pair (Primrec.const 0))))
      (primrec₂_zMul.comp (haj.comp Primrec.fst) (Primrec.snd.pair (Primrec.const 0)))
  exact (hbA.pair (hpsA.comp Primrec.fst)).pair (hcA.pair (haA.comp Primrec.fst))

private theorem primrec_cutShearBChildren (d : ℕ) :
    Primrec (fun p : CutTask × (ℕ × ℕ) =>
      cutShearBChildren d p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold cutShearBChildren
  have hi : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hai : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2.getD p.2.1 zZero) :=
    (Primrec.list_getD zZero).comp primrec_cutTask_a hi
  have haj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.2.2.getD p.2.2 zZero) :=
    (Primrec.list_getD zZero).comp primrec_cutTask_a hj
  have hp : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      (p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2) :=
    Primrec.nat_sub.comp (Primrec.fst.comp hai) (Primrec.snd.comp hai)
  have hq : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      (p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp haj) (Primrec.fst.comp haj)
  have hpi : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.getD p.2.1 []) :=
    (Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp primrec_cutTask_r) hi
  have hpj : Primrec (fun p : CutTask × (ℕ × ℕ) => p.1.1.2.getD p.2.2 []) :=
    (Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp primrec_cutTask_r) hj
  have hpij : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      rawVecAdd d
        (rawVecScale d ((p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1)
          (p.1.1.2.getD p.2.1 []))
        (rawVecScale d ((p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2)
          (p.1.1.2.getD p.2.2 []))) :=
    (primrec₂_rawVecAdd d).comp ((primrec₂_rawVecScale d).comp hq hpi)
      ((primrec₂_rawVecScale d).comp hp hpj)
  have hpsB : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      listSetAt [] p.1.1.2.length p.1.1.2 p.2.1
        (rawVecAdd d
          (rawVecScale d ((p.1.2.2.getD p.2.2 zZero).2 - (p.1.2.2.getD p.2.2 zZero).1)
            (p.1.1.2.getD p.2.1 []))
          (rawVecScale d ((p.1.2.2.getD p.2.1 zZero).1 - (p.1.2.2.getD p.2.1 zZero).2)
            (p.1.1.2.getD p.2.2 [])))) :=
    primrec_comp_barrier (primrec_listSetAt ([] : RawVec))
      (((primrec_cutTask_len.pair (Primrec.snd.comp primrec_cutTask_r)).pair hi).pair hpij)
  have haB : Primrec (fun p : CutTask × (ℕ × ℕ) =>
      listSetAt zZero p.1.1.2.length p.1.2.2 p.2.1 zZero) :=
    primrec_comp_barrier (primrec_listSetAt zZero)
      (((primrec_cutTask_len.pair primrec_cutTask_a).pair hi).pair (Primrec.const zZero))
  refine Primrec.list_map (Primrec.list_range.comp hq) ?_
  have hdr : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      (((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) * q.2 +
        ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1)) /
        ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1)) :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (hp.comp Primrec.fst) Primrec.snd)
        (hq.comp Primrec.fst))
      (hq.comp Primrec.fst)
  have hbB : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      rawVecAdd d
        (rawVecAdd d q.1.1.1.1 (rawVecScale d q.2 (q.1.1.1.2.getD q.1.2.1 [])))
        (rawVecScale d
          ((((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) * q.2 +
            ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1)) /
            ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1))
          (q.1.1.1.2.getD q.1.2.2 []))) :=
    (primrec₂_rawVecAdd d).comp
      ((primrec₂_rawVecAdd d).comp (Primrec.fst.comp (primrec_cutTask_r.comp Primrec.fst))
        ((primrec₂_rawVecScale d).comp Primrec.snd (hpi.comp Primrec.fst)))
      ((primrec₂_rawVecScale d).comp hdr (hpj.comp Primrec.fst))
  have hcB : Primrec (fun q : (CutTask × (ℕ × ℕ)) × ℕ =>
      zAdd
        (zAdd q.1.1.2.1 (zMul (q.1.1.2.2.getD q.1.2.1 zZero) (q.2, 0)))
        (zMul (q.1.1.2.2.getD q.1.2.2 zZero)
          ((((q.1.1.2.2.getD q.1.2.1 zZero).1 - (q.1.1.2.2.getD q.1.2.1 zZero).2) * q.2 +
            ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1)) /
            ((q.1.1.2.2.getD q.1.2.2 zZero).2 - (q.1.1.2.2.getD q.1.2.2 zZero).1), 0))) :=
    primrec₂_zAdd.comp
      (primrec₂_zAdd.comp (primrec_cutTask_c.comp Primrec.fst)
        (primrec₂_zMul.comp (hai.comp Primrec.fst) (Primrec.snd.pair (Primrec.const 0))))
      (primrec₂_zMul.comp (haj.comp Primrec.fst) (hdr.pair (Primrec.const 0)))
  exact (hbB.pair (hpsB.comp Primrec.fst)).pair (hcB.pair (haB.comp Primrec.fst))

private def cutNegBranch (d : ℕ) (p : CutTask × RawSL) (j : ℕ) : List CutTask × RawSL :=
  if p.1.2.1.1 < p.1.2.1.2 then ([], p.2)
  else
    let q := (p.1.2.2.getD j zZero).2 - (p.1.2.2.getD j zZero).1
    let B := (p.1.2.1.1 - p.1.2.1.2) / q + 1
    (cutSliceChildren d p.1.1 p.1.2.1 p.1.2.2 j B, p.2)

private def cutPosOnlyBranch (d : ℕ) (q : (CutTask × RawSL) × ℕ) : List CutTask × RawSL :=
  if q.1.1.2.1.2 ≤ q.1.1.2.1.1 then ([], q.1.1.1 :: q.1.2)
  else
    let p' := (q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2
    let M := (q.1.1.2.1.2 - q.1.1.2.1.1 + p' - 1) / p'
    let tail : RawLin := (rawVecAdd d q.1.1.1.1 (rawVecScale d M (q.1.1.1.2.getD q.2 [])),
      q.1.1.1.2)
    (cutSliceChildren d q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 M, tail :: q.1.2)

private def cutBothBranch (d : ℕ) (q : (CutTask × RawSL) × ℕ) (j : ℕ) : List CutTask × RawSL :=
  (cutShearAChildren d q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 j ++
    cutShearBChildren d q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 j, q.1.2)

private theorem primrec₂_cutNegBranch (d : ℕ) : Primrec₂ (cutNegBranch d) := by
  unfold cutNegBranch
  have hcond : PrimrecPred (fun q : (CutTask × RawSL) × ℕ => q.1.1.2.1.1 < q.1.1.2.1.2) :=
    PrimrecRel.comp Primrec.nat_lt
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have haj : Primrec (fun q : (CutTask × RawSL) × ℕ => q.1.1.2.2.getD q.2 zZero) :=
    (Primrec.list_getD zZero).comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  have hq : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      (q.1.1.2.2.getD q.2 zZero).2 - (q.1.1.2.2.getD q.2 zZero).1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp haj) (Primrec.fst.comp haj)
  have hB : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      (q.1.1.2.1.1 - q.1.1.2.1.2) /
        ((q.1.1.2.2.getD q.2 zZero).2 - (q.1.1.2.2.getD q.2 zZero).1) + 1) :=
    Primrec.succ.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
      hq)
  have hch : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      cutSliceChildren d q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
        ((q.1.1.2.1.1 - q.1.1.2.1.2) /
          ((q.1.1.2.2.getD q.2 zZero).2 - (q.1.1.2.2.getD q.2 zZero).1) + 1)) :=
    primrec_comp_barrier (primrec_cutSliceChildren d)
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair hB))
  exact Primrec.ite hcond ((Primrec.const ([] : List CutTask)).pair (Primrec.snd.comp Primrec.fst))
    (hch.pair (Primrec.snd.comp Primrec.fst))

private theorem primrec_cutPosOnlyBranch (d : ℕ) : Primrec (cutPosOnlyBranch d) := by
  unfold cutPosOnlyBranch
  have hcond : PrimrecPred (fun q : (CutTask × RawSL) × ℕ => q.1.1.2.1.2 ≤ q.1.1.2.1.1) :=
    PrimrecRel.comp Primrec.nat_le
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hai : Primrec (fun q : (CutTask × RawSL) × ℕ => q.1.1.2.2.getD q.2 zZero) :=
    (Primrec.list_getD zZero).comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  have hp' : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      (q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2) :=
    Primrec.nat_sub.comp (Primrec.fst.comp hai) (Primrec.snd.comp hai)
  have hM : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      (q.1.1.2.1.2 - q.1.1.2.1.1 +
        ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2) - 1) /
        ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2)) :=
    Primrec.nat_div.comp
      (Primrec.nat_sub.comp
        (Primrec.nat_add.comp
          (Primrec.nat_sub.comp
            (Primrec.snd.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.fst.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
          hp')
        (Primrec.const 1))
      hp'
  have hpi : Primrec (fun q : (CutTask × RawSL) × ℕ => q.1.1.1.2.getD q.2 []) :=
    (Primrec.list_getD ([] : RawVec)).comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  have htail : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      (rawVecAdd d q.1.1.1.1 (rawVecScale d
        ((q.1.1.2.1.2 - q.1.1.2.1.1 +
          ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2) - 1) /
          ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2))
        (q.1.1.1.2.getD q.2 [])), q.1.1.1.2)) :=
    ((primrec₂_rawVecAdd d).comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      ((primrec₂_rawVecScale d).comp hM hpi)).pair
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hch : Primrec (fun q : (CutTask × RawSL) × ℕ =>
      cutSliceChildren d q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2
        ((q.1.1.2.1.2 - q.1.1.2.1.1 +
          ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2) - 1) /
          ((q.1.1.2.2.getD q.2 zZero).1 - (q.1.1.2.2.getD q.2 zZero).2))) :=
    primrec_comp_barrier (primrec_cutSliceChildren d)
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair hM))
  exact Primrec.ite hcond
    ((Primrec.const ([] : List CutTask)).pair
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)))
    (hch.pair (Primrec.list_cons.comp htail (Primrec.snd.comp Primrec.fst)))

private theorem primrec₂_cutBothBranch (d : ℕ) : Primrec₂ (cutBothBranch d) := by
  unfold cutBothBranch
  have harg : Primrec (fun x : ((CutTask × RawSL) × ℕ) × ℕ => (x.1.1.1, (x.1.2, x.2))) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact (Primrec.list_append.comp
    (primrec_comp_barrier (primrec_cutShearAChildren d) harg)
    (primrec_comp_barrier (primrec_cutShearBChildren d) harg)).pair
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))

theorem primrec₂_cutExpand (d : ℕ) : Primrec₂ (cutExpand d) := by
  have heq : (fun p : CutTask × RawSL => cutExpand d p.1 p.2) = fun p =>
      Option.casesOn (posIndices p.1.1.2.length p.1.2.2).head?
        (Option.casesOn (negIndices p.1.1.2.length p.1.2.2).head?
          (if p.1.2.1.2 ≤ p.1.2.1.1 then ([], p.1.1 :: p.2) else ([], p.2))
          (cutNegBranch d p))
        fun i =>
          Option.casesOn (negIndices p.1.1.2.length p.1.2.2).head?
            (cutPosOnlyBranch d (p, i))
            (cutBothBranch d (p, i)) := by
    funext ⟨⟨r, c, a⟩, acc⟩
    simp only [cutExpand, cutNegBranch, cutPosOnlyBranch, cutBothBranch]
    cases posIndices r.2.length a <;> cases negIndices r.2.length a <;> rfl
  change Primrec (fun p : CutTask × RawSL => cutExpand d p.1 p.2)
  rw [heq]
  have hpos : Primrec (fun p : CutTask × RawSL => (posIndices p.1.1.2.length p.1.2.2).head?) :=
    Primrec.list_head?.comp
      (primrec₂_posIndices.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hneg : Primrec (fun p : CutTask × RawSL => (negIndices p.1.1.2.length p.1.2.2).head?) :=
    Primrec.list_head?.comp
      (primrec₂_negIndices.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hbase : Primrec (fun p : CutTask × RawSL =>
      if p.1.2.1.2 ≤ p.1.2.1.1 then (([] : List CutTask), p.1.1 :: p.2) else ([], p.2)) :=
    Primrec.ite
      (PrimrecRel.comp Primrec.nat_le
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      ((Primrec.const ([] : List CutTask)).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      ((Primrec.const ([] : List CutTask)).pair Primrec.snd)
  exact Primrec.option_casesOn hpos
    (Primrec.option_casesOn hneg hbase (primrec₂_cutNegBranch d))
    (Primrec.option_casesOn (hneg.comp Primrec.fst) (primrec_cutPosOnlyBranch d)
      (primrec₂_cutBothBranch d))

/-! ### Semantic API Lemmas for `cutExpand` and `rawSupportCard` -/

theorem mem_cutTaskSet {d : ℕ} {task : CutTask} {v : Fin d → ℕ} :
    v ∈ cutTaskSet d task ↔
      ∃ x : Fin (rawLinToRep d task.1).periods.length → ℕ,
        v = (rawLinToRep d task.1).base + (rawLinToRep d task.1).periodLin x ∧
        0 ≤ zVal task.2.1 +
          ∑ i : Fin (rawLinToRep d task.1).periods.length,
            zVal (task.2.2.getD i.1 zZero) * (x i : ℤ) :=
  Iff.rfl

theorem mem_posIndices {k : ℕ} {coeff : List ZPair} {i : ℕ} :
    i ∈ posIndices k coeff ↔ i < k ∧ (coeff.getD i zZero).2 < (coeff.getD i zZero).1 := by
  simp [posIndices]

theorem mem_negIndices {k : ℕ} {coeff : List ZPair} {i : ℕ} :
    i ∈ negIndices k coeff ↔ i < k ∧ (coeff.getD i zZero).1 < (coeff.getD i zZero).2 := by
  simp [negIndices]

theorem cutSliceChildren_eq (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (j B : ℕ) :
    cutSliceChildren d r c a j B =
      (List.range B).map fun m =>
        ((rawVecAdd d r.1 (rawVecScale d m (r.2.getD j [])),
          listEraseAt [] r.2.length r.2 j),
          zAdd c (zMul (a.getD j zZero) (m, 0)),
          listEraseAt zZero r.2.length a j) := by rfl

theorem cutShearAChildren_eq (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (i j : ℕ) :
    cutShearAChildren d r c a i j =
      let ai := a.getD i zZero
      let aj := a.getD j zZero
      let p := ai.1 - ai.2
      let q := aj.2 - aj.1
      let pi := r.2.getD i []
      let pj := r.2.getD j []
      let pij := rawVecAdd d (rawVecScale d q pi) (rawVecScale d p pj)
      let psA := listSetAt [] r.2.length r.2 j pij
      let aA := listSetAt zZero r.2.length a j zZero
      (List.range p).map fun rem =>
        let cr := (q * rem + p - 1) / p
        let bA := rawVecAdd d (rawVecAdd d r.1 (rawVecScale d cr pi)) (rawVecScale d rem pj)
        let cA := zAdd (zAdd c (zMul ai (cr, 0))) (zMul aj (rem, 0))
        ((bA, psA), cA, aA) := by rfl

theorem cutShearBChildren_eq (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (i j : ℕ) :
    cutShearBChildren d r c a i j =
      let ai := a.getD i zZero
      let aj := a.getD j zZero
      let p := ai.1 - ai.2
      let q := aj.2 - aj.1
      let pi := r.2.getD i []
      let pj := r.2.getD j []
      let pij := rawVecAdd d (rawVecScale d q pi) (rawVecScale d p pj)
      let psB := listSetAt [] r.2.length r.2 i pij
      let aB := listSetAt zZero r.2.length a i zZero
      (List.range q).map fun rem =>
        let dr := (p * rem + q) / q
        let bB := rawVecAdd d (rawVecAdd d r.1 (rawVecScale d rem pi)) (rawVecScale d dr pj)
        let cB := zAdd (zAdd c (zMul ai (rem, 0))) (zMul aj (dr, 0))
        ((bB, psB), cB, aB) := by rfl

theorem cutExpand_nil_nil (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (acc : RawSL)
    (hpos : posIndices r.2.length a = []) (hneg : negIndices r.2.length a = []) :
    cutExpand d (r, c, a) acc = if c.2 ≤ c.1 then ([], r :: acc) else ([], acc) := by
  simp [cutExpand, hpos, hneg]

theorem cutExpand_nil_cons (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (acc : RawSL)
    {j : ℕ} {negRest : List ℕ}
    (hpos : posIndices r.2.length a = []) (hneg : negIndices r.2.length a = j :: negRest) :
    cutExpand d (r, c, a) acc =
      if c.1 < c.2 then ([], acc)
      else
        let q := (a.getD j zZero).2 - (a.getD j zZero).1
        let B := (c.1 - c.2) / q + 1
        (cutSliceChildren d r c a j B, acc) := by
  simp [cutExpand, hpos, hneg]

theorem cutExpand_cons_nil (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (acc : RawSL)
    {i : ℕ} {posRest : List ℕ}
    (hpos : posIndices r.2.length a = i :: posRest) (hneg : negIndices r.2.length a = []) :
    cutExpand d (r, c, a) acc =
      if c.2 ≤ c.1 then ([], r :: acc)
      else
        let p := (a.getD i zZero).1 - (a.getD i zZero).2
        let M := (c.2 - c.1 + p - 1) / p
        let tail : RawLin := (rawVecAdd d r.1 (rawVecScale d M (r.2.getD i [])), r.2)
        (cutSliceChildren d r c a i M, tail :: acc) := by
  simp [cutExpand, hpos, hneg]

theorem cutExpand_cons_cons (d : ℕ) (r : RawLin) (c : ZPair) (a : List ZPair) (acc : RawSL)
    {i j : ℕ} {posRest negRest : List ℕ}
    (hpos : posIndices r.2.length a = i :: posRest)
    (hneg : negIndices r.2.length a = j :: negRest) :
    cutExpand d (r, c, a) acc =
      (cutShearAChildren d r c a i j ++ cutShearBChildren d r c a i j, acc) := by
  simp [cutExpand, hpos, hneg]

theorem rawSupportCard_eraseAt_lt {n : ℕ} (a : List ZPair) (j : Fin (n + 1))
    (hj : zVal (a.getD j.1 zZero) ≠ 0) :
    rawSupportCard n (listEraseAt zZero (n + 1) a j.1) < rawSupportCard (n + 1) a := by
  unfold rawSupportCard
  have hcard : ∀ (k : ℕ) (l : List ZPair),
      ((List.range k).filter fun i => decide (zVal (l.getD i zZero) ≠ 0)).length =
        (Finset.univ.filter fun i : Fin k => zVal (l.getD i.1 zZero) ≠ 0).card := by
    intro k l
    have hnodup : ((List.range k).filter fun i => decide (zVal (l.getD i zZero) ≠ 0)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hi)).1⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)
      (fun a _ b _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr i.2, decide_eq_true (Finset.mem_filter.mp hi).2⟩), rfl⟩)
  rw [hcard, hcard]
  have himg : (Finset.univ.filter fun t : Fin n =>
        zVal ((listEraseAt zZero (n + 1) a j.1).getD t.1 zZero) ≠ 0).card =
      ((Finset.univ.filter fun t : Fin n =>
        zVal ((listEraseAt zZero (n + 1) a j.1).getD t.1 zZero) ≠ 0).image j.succAbove).card :=
    (Finset.card_image_of_injective _ Fin.succAbove_right_injective).symm
  rw [himg]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rwa [listEraseAt_getD] at ht
  · intro heq
    have hmem : j ∈ Finset.univ.filter (fun i : Fin (n + 1) => zVal (a.getD i.1 zZero) ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    exact Fin.succAbove_ne j t ht

theorem rawSupportCard_setZero_lt {k : ℕ} (a : List ZPair) (j : Fin k)
    (hj : zVal (a.getD j.1 zZero) ≠ 0) :
    rawSupportCard k (listSetAt zZero k a j.1 zZero) < rawSupportCard k a := by
  unfold rawSupportCard
  have hcard : ∀ (l : List ZPair),
      ((List.range k).filter fun i => decide (zVal (l.getD i zZero) ≠ 0)).length =
        (Finset.univ.filter fun i : Fin k => zVal (l.getD i.1 zZero) ≠ 0).card := by
    intro l
    have hnodup : ((List.range k).filter fun i => decide (zVal (l.getD i zZero) ≠ 0)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hi)).1⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)
      (fun a _ b _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr i.2, decide_eq_true (Finset.mem_filter.mp hi).2⟩), rfl⟩)
  rw [hcard, hcard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [listSetAt_getD] at ht
    by_cases htj : t.1 = j.1
    · simp [htj, zVal_zZero] at ht
    · simpa [htj] using ht
  · intro heq
    have hmem : j ∈ Finset.univ.filter (fun i : Fin k => zVal (a.getD i.1 zZero) ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [← heq] at hmem
    have hval := (Finset.mem_filter.mp hmem).2
    rw [listSetAt_getD] at hval
    simp [zVal_zZero] at hval

end Papers.arxiv_2212_01301
