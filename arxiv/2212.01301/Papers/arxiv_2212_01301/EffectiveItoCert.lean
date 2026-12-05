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

public import Papers.arxiv_2212_01301.EffectiveItoBase
public import Papers.arxiv_2212_01301.ItoDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List

/-!
# Computable Period-Basis Certificate Search and Properization

This module proves the effective version of Ito's (1969) theorem on raw semilinear
representations (`exists_computable_rawDisjointProper`) and formalizes the effective statement of
the Section 3 decomposition proposition (`main.tex:532-539`): given any effectively semilinear
family `ℱ`, there is a computable procedure mapping codes of languages `L ∈ ℱ` to raw
representations of pairwise-disjoint proper (simple) linear sets `A_1, ..., A_k` whose union is
the Parikh image of `L`, such that every piece `{ w ∈ L | parikh w ∈ A_i }` lies in `F̂_NCM(ℱ)`.

## Main definitions

- `RawMat`, `BasisCert`, `DepCert`, `PeriodCert`, `findPeriodCertFn`.
- `rawProperizeFn`, `rawFilterHalfspaceFn`, `rawFilterNotAllHalfspacesFn`, `rawSplitMod`,
  `rawProperSdiffProperFn`, `rawProperSdiffListFn`, `rawItoDecompFn`.

## Main results

- `exists_computable_rawDisjointProper`: effective Ito disjoint simple-set decomposition on `RawSL`.
- `prop_disjoint_simple_decomp_effective`: effective Proposition (`main.tex:532`) for any
  effectively semilinear language representation.
- `prop_disjoint_simple_decomp_effectiveTrio`: specialization to any `EffectiveTrio ℱ`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability

/-! ### Certificate Search for Period Basis Matrix vs. Linear Dependence -/

/-- Raw `d × d` integer matrix represented as a list of rows of `ZPair`s. -/
abbrev RawMat := List (List ZPair)

/-- Properness certificate `(M, A, D)` with `A * M = M * A = D • I`. -/
abbrev BasisCert := RawMat × RawMat × ℕ

/-- Non-properness certificate `(u, v)` with disjoint supports, `u ≠ 0`, and
`∑ u_i p_i = ∑ v_i p_i`. -/
abbrev DepCert := List ℕ × List ℕ

/-- Disjoint sum of a properness basis certificate and a linear-dependence certificate. -/
abbrev PeriodCert := BasisCert ⊕ DepCert

/-- Lookup entry `(i, j)` of a `RawMat` (defaulting to `zZero`). -/
def rawMatGet (M : RawMat) (i j : ℕ) : ZPair :=
  (M.getD i []).getD j zZero

/-- Decode a `RawMat` into a `Fin d → Fin d → ℤ` matrix. -/
def rawMatToFun (d : ℕ) (M : RawMat) : Fin d → Fin d → ℤ :=
  fun i j => zVal (rawMatGet M i.1 j.1)

theorem rawMatToFun_apply (d : ℕ) (M : RawMat) (i j : Fin d) :
    rawMatToFun d M i j = zVal (rawMatGet M i.1 j.1) := by rfl

/-- Encode a `Fin d → Fin d → ℤ` matrix into a `RawMat`. -/
def rawMatOfFun (d : ℕ) (M : Fin d → Fin d → ℤ) : RawMat :=
  (List.range d).map fun i => (List.range d).map fun j =>
    if h : i < d ∧ j < d then zPairOfInt (M ⟨i, h.1⟩ ⟨j, h.2⟩) else zZero

theorem rawMatToFun_ofFun {d : ℕ} (M : Fin d → Fin d → ℤ) :
    rawMatToFun d (rawMatOfFun d M) = M := by
  funext i j
  simp [rawMatToFun, rawMatGet, rawMatOfFun, List.getD_eq_getElem?_getD, i.2, j.2, zVal_zPairOfInt]

/-- Entry `(i, k)` of the `d × d` product `A * B`. -/
def rawMatMulEntry (d : ℕ) (A B : RawMat) (i k : ℕ) : ZPair :=
  zSum ((List.range d).map fun j => zMul (rawMatGet A i j) (rawMatGet B j k))

private theorem zVal_rawMatMulEntry (d : ℕ) (A B : RawMat) (i k : Fin d) :
    zVal (rawMatMulEntry d A B i.1 k.1) =
      ∑ j : Fin d, rawMatToFun d A i j * rawMatToFun d B j k := by
  unfold rawMatMulEntry
  rw [zVal_zSum, List.map_map]
  have hsum : ∀ (n : ℕ) (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ j : Fin n, f j.1 := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.comp_apply, zVal_zMul, rawMatToFun, rawMatToFun]

/-- Decidable equality check on `ZPair`. -/
def zEqBool (a b : ZPair) : Bool :=
  decide (a.1 + b.2 = b.1 + a.2)

private theorem zEqBool_eq_true (a b : ZPair) : zEqBool a b = true ↔ zVal a = zVal b := by
  simp [zEqBool, zVal_eq_iff]

/-- Decidable check for a `BasisCert`. -/
def isBasisCert (d : ℕ) (ps : List RawVec) (cert : BasisCert) : Bool :=
  let M := cert.1
  let A := cert.2.1
  let D := cert.2.2
  decide (ps.length ≤ d) && decide (0 < D) &&
    ((List.range d).all fun row =>
      (List.range ps.length).all fun col =>
        zEqBool (rawMatGet M row col) ((ps.getD col []).getD row 0, 0)) &&
    ((List.range d).all fun i =>
      (List.range d).all fun k =>
        zEqBool (rawMatMulEntry d A M i k) (if i = k then (D, 0) else zZero)) &&
    ((List.range d).all fun i =>
      (List.range d).all fun k =>
        zEqBool (rawMatMulEntry d M A i k) (if i = k then (D, 0) else zZero))

/-- Decidable check for a `DepCert`. -/
def isDepCert (d : ℕ) (ps : List RawVec) (cert : DepCert) : Bool :=
  let u := cert.1
  let v := cert.2
  decide (u.length = ps.length) && decide (v.length = ps.length) &&
    ((List.range ps.length).any fun i => decide (0 < u.getD i 0)) &&
    ((List.range ps.length).all fun i => decide (u.getD i 0 = 0 ∨ v.getD i 0 = 0)) &&
    ((List.range d).all fun j =>
      decide ((rawVecLinComb d u ps).getD j 0 = (rawVecLinComb d v ps).getD j 0))

theorem primrec_bool_of_pred {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) := by
  have h : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a; split_ifs with ha
    · exact decide_eq_true ha
    · exact decide_eq_false ha
  rw [h]
  exact Primrec.ite hp (Primrec.const true) (Primrec.const false)

private theorem primrec₂_bool_and : Primrec₂ (and : Bool → Bool → Bool) := by
  have h : (fun p : Bool × Bool => p.1 && p.2) = fun p => if p.1 = true then p.2 else false := by
    funext ⟨a, b⟩; cases a <;> rfl
  change Primrec (fun p : Bool × Bool => p.1 && p.2)
  rw [h]
  exact Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)

theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).all (g a)) := by
  have h : (fun a => (f a).all (g a)) = fun a =>
      (f a).foldl (fun acc b => acc && g a b) true := by
    funext a
    suffices ∀ (l : List β) (init : Bool),
        l.foldl (fun acc b => acc && g a b) init = (init && l.all (g a)) by
      simpa using (this (f a) true).symm
    intro l
    induction l with
    | nil => intro init; simp
    | cons b l ih =>
      intro init
      rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  rw [h]
  have hstep : Primrec₂ (fun (a : α) (p : Bool × β) => p.1 && g a p.2) :=
    primrec₂_bool_and.comp (Primrec.fst.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl hf (Primrec.const true) hstep

theorem primrec_rawMatGet :
    Primrec (fun p : (RawMat × ℕ) × ℕ => rawMatGet p.1.1 p.1.2 p.2) := by
  unfold rawMatGet
  exact (Primrec.list_getD zZero).comp
    ((Primrec.list_getD ([] : List ZPair)).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))
    Primrec.snd

private theorem primrec_rawMatMulEntry (d : ℕ) :
    Primrec (fun p : ((RawMat × RawMat) × ℕ) × ℕ =>
      rawMatMulEntry d p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  unfold rawMatMulEntry
  refine primrec_zSum.comp (Primrec.list_map (Primrec.const (List.range d)) ?_)
  have hA : Primrec (fun q : (((RawMat × RawMat) × ℕ) × ℕ) × ℕ =>
      rawMatGet q.1.1.1.1 q.1.1.2 q.2) :=
    primrec_comp_barrier primrec_rawMatGet
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
  have hB : Primrec (fun q : (((RawMat × RawMat) × ℕ) × ℕ) × ℕ =>
      rawMatGet q.1.1.1.2 q.2 q.1.2) :=
    primrec_comp_barrier primrec_rawMatGet
      (((Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        Primrec.snd).pair (Primrec.snd.comp Primrec.fst))
  exact primrec₂_zMul.comp hA hB

private theorem primrec₂_zEqBool : Primrec₂ zEqBool := by
  unfold zEqBool
  exact primrec_bool_of_pred (PrimrecRel.comp Primrec.eq
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

private theorem primrec₂_isBasisCert (d : ℕ) : Primrec₂ (isBasisCert d) := by
  unfold isBasisCert
  have hps : Primrec (fun p : List RawVec × BasisCert => p.1) := Primrec.fst
  have hM : Primrec (fun p : List RawVec × BasisCert => p.2.1) := Primrec.fst.comp Primrec.snd
  have hA : Primrec (fun p : List RawVec × BasisCert => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hD : Primrec (fun p : List RawVec × BasisCert => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hc1 : Primrec (fun p : List RawVec × BasisCert => decide (p.1.length ≤ d)) :=
    primrec_bool_of_pred
      (PrimrecRel.comp Primrec.nat_le (Primrec.list_length.comp hps) (Primrec.const d))
  have hc2 : Primrec (fun p : List RawVec × BasisCert => decide (0 < p.2.2.2)) :=
    primrec_bool_of_pred (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) hD)
  have hc3 : Primrec (fun p : List RawVec × BasisCert =>
      (List.range d).all fun row =>
        (List.range p.1.length).all fun col =>
          zEqBool (rawMatGet p.2.1 row col) ((p.1.getD col []).getD row 0, 0)) := by
    refine primrec_list_all (Primrec.const (List.range d)) ?_
    refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp
      (hps.comp Primrec.fst))) ?_
    have hlhs : Primrec (fun q : ((List RawVec × BasisCert) × ℕ) × ℕ =>
        rawMatGet q.1.1.2.1 q.1.2 q.2) :=
      primrec_comp_barrier primrec_rawMatGet
        (((hM.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair
          Primrec.snd)
    have hrhs : Primrec (fun q : ((List RawVec × BasisCert) × ℕ) × ℕ =>
        ((q.1.1.1.getD q.2 []).getD q.1.2 0, 0)) :=
      ((Primrec.list_getD 0).comp
        ((Primrec.list_getD ([] : RawVec)).comp
          (hps.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).pair (Primrec.const 0)
    exact primrec₂_zEqBool.comp hlhs hrhs
  have hmulChk : ∀ (f1 f2 : List RawVec × BasisCert → RawMat), Primrec f1 → Primrec f2 →
      Primrec (fun p : List RawVec × BasisCert =>
        (List.range d).all fun i =>
          (List.range d).all fun k =>
            zEqBool (rawMatMulEntry d (f1 p) (f2 p) i k)
              (if i = k then (p.2.2.2, 0) else zZero)) := by
    intro f1 f2 hf1 hf2
    refine primrec_list_all (Primrec.const (List.range d)) ?_
    refine primrec_list_all (Primrec.const (List.range d)) ?_
    have hp0 : Primrec (fun q : ((List RawVec × BasisCert) × ℕ) × ℕ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hlhs : Primrec (fun q : ((List RawVec × BasisCert) × ℕ) × ℕ =>
        rawMatMulEntry d (f1 q.1.1) (f2 q.1.1) q.1.2 q.2) :=
      primrec_comp_barrier (f := fun p => rawMatMulEntry d p.1.1.1 p.1.1.2 p.1.2 p.2)
        (primrec_rawMatMulEntry d)
        ((((hf1.comp hp0).pair (hf2.comp hp0)).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    have hrhs : Primrec (fun q : ((List RawVec × BasisCert) × ℕ) × ℕ =>
        if q.1.2 = q.2 then (q.1.1.2.2.2, 0) else zZero) :=
      Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.snd.comp Primrec.fst) Primrec.snd)
        ((hD.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const 0)) (Primrec.const zZero)
    exact primrec₂_zEqBool.comp hlhs hrhs
  have hc4 := hmulChk _ _ hA hM
  have hc5 := hmulChk _ _ hM hA
  exact primrec₂_bool_and.comp
    (primrec₂_bool_and.comp (primrec₂_bool_and.comp (primrec₂_bool_and.comp hc1 hc2) hc3) hc4) hc5

private theorem primrec₂_isDepCert (d : ℕ) : Primrec₂ (isDepCert d) := by
  unfold isDepCert
  have hps : Primrec (fun p : List RawVec × DepCert => p.1) := Primrec.fst
  have hu : Primrec (fun p : List RawVec × DepCert => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : List RawVec × DepCert => p.2.2) := Primrec.snd.comp Primrec.snd
  have hc1 : Primrec (fun p : List RawVec × DepCert => decide (p.2.1.length = p.1.length)) :=
    primrec_bool_of_pred
      (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp hu) (Primrec.list_length.comp hps))
  have hc2 : Primrec (fun p : List RawVec × DepCert => decide (p.2.2.length = p.1.length)) :=
    primrec_bool_of_pred
      (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp hv) (Primrec.list_length.comp hps))
  have hc3 : Primrec (fun p : List RawVec × DepCert =>
      (List.range p.1.length).any fun i => decide (0 < p.2.1.getD i 0)) := by
    refine Primrec.list_any (Primrec.list_range.comp (Primrec.list_length.comp hps)) ?_
    exact primrec_bool_of_pred (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0)
      ((Primrec.list_getD 0).comp (hu.comp Primrec.fst) Primrec.snd))
  have hc4 : Primrec (fun p : List RawVec × DepCert =>
      (List.range p.1.length).all fun i =>
        decide (p.2.1.getD i 0 = 0 ∨ p.2.2.getD i 0 = 0)) := by
    refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hps)) ?_
    have hp1 : PrimrecPred (fun q : (List RawVec × DepCert) × ℕ => q.1.2.1.getD q.2 0 = 0) :=
      PrimrecRel.comp Primrec.eq ((Primrec.list_getD 0).comp (hu.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
    have hp2 : PrimrecPred (fun q : (List RawVec × DepCert) × ℕ => q.1.2.2.getD q.2 0 = 0) :=
      PrimrecRel.comp Primrec.eq ((Primrec.list_getD 0).comp (hv.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
    exact primrec_bool_of_pred (hp1.or hp2)
  have hc5 : Primrec (fun p : List RawVec × DepCert =>
      (List.range d).all fun j =>
        decide ((rawVecLinComb d p.2.1 p.1).getD j 0 = (rawVecLinComb d p.2.2 p.1).getD j 0)) := by
    refine primrec_list_all (Primrec.const (List.range d)) ?_
    have hl : Primrec (fun q : (List RawVec × DepCert) × ℕ =>
        (rawVecLinComb d q.1.2.1 q.1.1).getD q.2 0) :=
      (Primrec.list_getD 0).comp
        ((primrec₂_rawVecLinComb d).comp (hu.comp Primrec.fst) (hps.comp Primrec.fst)) Primrec.snd
    have hr : Primrec (fun q : (List RawVec × DepCert) × ℕ =>
        (rawVecLinComb d q.1.2.2 q.1.1).getD q.2 0) :=
      (Primrec.list_getD 0).comp
        ((primrec₂_rawVecLinComb d).comp (hv.comp Primrec.fst) (hps.comp Primrec.fst)) Primrec.snd
    exact primrec_bool_of_pred (PrimrecRel.comp Primrec.eq hl hr)
  exact primrec₂_bool_and.comp
    (primrec₂_bool_and.comp (primrec₂_bool_and.comp (primrec₂_bool_and.comp hc1 hc2) hc3) hc4) hc5

theorem isBasisCert_spec {d : ℕ} {ps : List RawVec} {M A : RawMat} {D : ℕ}
    (h : isBasisCert d ps (M, A, D) = true) (b : RawVec) :
    let r := rawLinToRep d (b, ps)
    r.periods.length ≤ d ∧ 0 < D ∧
    (∀ (row col : Fin d) (hc : col.1 < r.periods.length),
      rawMatToFun d M row col = ((r.periods[col.1]'hc) row : ℤ)) ∧
    (∀ i k : Fin d, ∑ j : Fin d, rawMatToFun d A i j * rawMatToFun d M j k =
      if i = k then (D : ℤ) else 0) ∧
    (∀ i k : Fin d, ∑ j : Fin d, rawMatToFun d M i j * rawMatToFun d A j k =
      if i = k then (D : ℤ) else 0) := by
  have hlen_r : (rawLinToRep d (b, ps)).periods.length = ps.length := by
    rw [rawLinToRep_periods, List.length_map]
  simp only [isBasisCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    zEqBool_eq_true] at h
  obtain ⟨⟨⟨⟨hle, hD⟩, hcol⟩, hAM⟩, hMA⟩ := h
  refine ⟨by omega, hD, fun row col hc => ?_, fun i k => ?_, fun i k => ?_⟩
  · have hc' : col.1 < ps.length := by omega
    have h1 := hcol row.1 row.2 col.1 hc'
    rw [rawMatToFun, h1, zVal_nat]
    congr 1
    have hper := rawLinToRep_periods d (b, ps)
    have hget : (rawLinToRep d (b, ps)).periods.getD col.1 0 =
        (ps.map (rawVecToFun d)).getD col.1 0 := congrArg (fun l => l.getD col.1 0) hper
    rw [list_getD_eq_getElem _ _ _ hc, list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map]
      at hget
    rw [hget, rawVecToFun_apply, list_getD_eq_getElem _ _ _ hc']
  · have h1 := hAM i.1 i.2 k.1 k.2
    rw [← zVal_rawMatMulEntry, h1]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, zVal_nat]
    · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      simp [hik, hne, zVal_zZero]
  · have h1 := hMA i.1 i.2 k.1 k.2
    rw [← zVal_rawMatMulEntry, h1]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte, zVal_nat]
    · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
      simp [hik, hne, zVal_zZero]

theorem isDepCert_spec {d : ℕ} {ps : List RawVec} {u v : List ℕ}
    (h : isDepCert d ps (u, v) = true) :
    u.length = ps.length ∧ v.length = ps.length ∧
    (∃ i : Fin ps.length, 0 < u.getD i.1 0) ∧
    (∀ i : Fin ps.length, u.getD i.1 0 = 0 ∨ v.getD i.1 0 = 0) ∧
    (∑ i : Fin ps.length, u.getD i.1 0 • rawVecToFun d ps[i] =
      ∑ i : Fin ps.length, v.getD i.1 0 • rawVecToFun d ps[i]) := by
  simp only [isDepCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hu, hv⟩, ⟨i, hi, hui⟩⟩, hdisj⟩, hcomb⟩ := h
  refine ⟨hu, hv, ⟨⟨i, hi⟩, hui⟩, fun k => hdisj k.1 k.2, ?_⟩
  rw [← rawVecToFun_linComb, ← rawVecToFun_linComb]
  funext j
  rw [rawVecToFun_apply, rawVecToFun_apply]
  exact hcomb j.1 j.2

private def periodCertOpt (d : ℕ) (ps : List RawVec) (n : ℕ) : Option PeriodCert :=
  (Encodable.decode (α := PeriodCert) n).bind fun c =>
    match c with
    | Sum.inl b => if isBasisCert d ps b then some (Sum.inl b) else none
    | Sum.inr dep => if isDepCert d ps dep then some (Sum.inr dep) else none

private theorem computable₂_periodCertOpt (d : ℕ) : Computable₂ (periodCertOpt d) := by
  unfold periodCertOpt
  have hdec : Computable (fun p : List RawVec × ℕ => Encodable.decode (α := PeriodCert) p.2) :=
    Computable.decode.comp Computable.snd
  have hbody : Computable₂ (fun (p : List RawVec × ℕ) (c : PeriodCert) =>
      match c with
      | Sum.inl b => if isBasisCert d p.1 b then some (Sum.inl b) else none
      | Sum.inr dep => if isDepCert d p.1 dep then some (Sum.inr dep) else none) := by
    have heq : (fun (p : List RawVec × ℕ) (c : PeriodCert) =>
        match c with
        | Sum.inl b => if isBasisCert d p.1 b then some (Sum.inl b) else none
        | Sum.inr dep => if isDepCert d p.1 dep then some (Sum.inr dep) else none) =
      fun p c => Sum.casesOn c
        (fun b => if isBasisCert d p.1 b = true then some (Sum.inl b) else none)
        (fun dep => if isDepCert d p.1 dep = true then some (Sum.inr dep) else none) := by
      funext p c; cases c <;> simp
    rw [heq]
    have hL : Computable₂ (fun (p : List RawVec × ℕ) (b : BasisCert) =>
        if isBasisCert d p.1 b = true then some (Sum.inl b : PeriodCert) else none) :=
      (Computable.cond
        ((primrec₂_isBasisCert d).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp (Computable.sumInl.comp Computable.snd))
        (Computable.const none)).of_eq fun x => by dsimp only; cases isBasisCert d x.1.1 x.2 <;> rfl
    have hR : Computable₂ (fun (p : List RawVec × ℕ) (dep : DepCert) =>
        if isDepCert d p.1 dep = true then some (Sum.inr dep : PeriodCert) else none) :=
      (Computable.cond
        ((primrec₂_isDepCert d).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp (Computable.sumInr.comp Computable.snd))
        (Computable.const none)).of_eq fun x => by dsimp only; cases isDepCert d x.1.1 x.2 <;> rfl
    exact Computable.sumCasesOn Computable.snd
      (hL.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (hR.comp (Computable.fst.comp Computable.fst) Computable.snd)
  exact Computable.option_bind hdec hbody

private theorem periodCertOpt_dom (d : ℕ) (ps : List RawVec) :
    (Nat.rfindOpt (periodCertOpt d ps)).Dom := by
  rw [Nat.rfindOpt_dom]
  by_cases hprop : (rawLinToRep d ([], ps)).IsProper
  · obtain ⟨hm_le, M, A, D, hD, hMcol, hAM, hMA⟩ := exists_int_basis_matrix_pair hprop
    let cert : PeriodCert := Sum.inl (rawMatOfFun d M, rawMatOfFun d A, D)
    refine ⟨Encodable.encode cert, cert, ?_⟩
    change periodCertOpt d ps (Encodable.encode cert) = some cert
    simp only [periodCertOpt, Encodable.encodek, Option.bind_some, cert]
    have hlen_r : (rawLinToRep d ([], ps)).periods.length = ps.length := by
      rw [rawLinToRep_periods, List.length_map]
    have hps_le : ps.length ≤ d := by omega
    have hchk : isBasisCert d ps (rawMatOfFun d M, rawMatOfFun d A, D) = true := by
      simp only [isBasisCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        zEqBool_eq_true]
      refine ⟨⟨⟨⟨hps_le, hD⟩, fun row hrow col hcol => ?_⟩,
        fun i hi k hk => ?_⟩, fun i hi k hk => ?_⟩
      · have h1 := hMcol ⟨row, hrow⟩ ⟨col, lt_of_lt_of_le hcol hps_le⟩
          (show col < (rawLinToRep d ([], ps)).periods.length by rw [hlen_r]; exact hcol)
        have hMget : zVal (rawMatGet (rawMatOfFun d M) row col) =
            M ⟨row, hrow⟩ ⟨col, lt_of_lt_of_le hcol hps_le⟩ := by
          simpa [rawMatToFun] using
            congrFun (congrFun (rawMatToFun_ofFun M) ⟨row, hrow⟩) ⟨col, lt_of_lt_of_le hcol hps_le⟩
        rw [hMget, h1, zVal_nat]
        congr 1
        have hper := rawLinToRep_periods d ([], ps)
        have hget : (rawLinToRep d ([], ps)).periods.getD col 0 =
            (ps.map (rawVecToFun d)).getD col 0 := congrArg (fun l => l.getD col 0) hper
        rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by simpa),
          List.getElem_map] at hget
        rw [hget, rawVecToFun_apply, list_getD_eq_getElem _ _ _ hcol]
      · rw [zVal_rawMatMulEntry d _ _ ⟨i, hi⟩ ⟨k, hk⟩, rawMatToFun_ofFun, rawMatToFun_ofFun,
          hAM ⟨i, hi⟩ ⟨k, hk⟩]
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, zVal_nat]
        · have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
          simp [hik, hne, zVal_zZero]
      · rw [zVal_rawMatMulEntry d _ _ ⟨i, hi⟩ ⟨k, hk⟩, rawMatToFun_ofFun, rawMatToFun_ofFun,
          hMA ⟨i, hi⟩ ⟨k, hk⟩]
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, zVal_nat]
        · have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
          simp [hik, hne, zVal_zZero]
    simp [hchk]
  · rw [LinearRep.isProper_iff] at hprop
    have hnot : ∃ c₁ c₂ : Fin ps.length → ℕ, c₁ ≠ c₂ ∧
        ∑ i : Fin ps.length, c₁ i • rawVecToFun d ps[i] =
          ∑ i : Fin ps.length, c₂ i • rawVecToFun d ps[i] := by
      by_contra hall
      push Not at hall
      apply hprop
      intro f₁ f₂ hlin
      have hlen : (rawLinToRep d ([], ps)).periods.length = ps.length := by
        rw [rawLinToRep_periods, List.length_map]
      let c₁ : Fin ps.length → ℕ := fun i => f₁ ((finCongr hlen).symm i)
      let c₂ : Fin ps.length → ℕ := fun i => f₂ ((finCongr hlen).symm i)
      have hsum : ∀ (f : Fin (rawLinToRep d ([], ps)).periods.length →₀ ℕ),
          (Finsupp.linearCombination ℕ fun i => (rawLinToRep d ([], ps)).periods[i]) f =
            ∑ i : Fin ps.length, f ((finCongr hlen).symm i) • rawVecToFun d ps[i] := by
        intro f
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => ?_
        have hper := rawLinToRep_periods d ([], ps)
        have hget : (rawLinToRep d ([], ps)).periods.getD i.1 0 =
            (ps.map (rawVecToFun d)).getD i.1 0 := congrArg (fun l => l.getD i.1 0) hper
        rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa [hlen] using i.2),
          List.getElem_map] at hget
        simp only [Equiv.symm_apply_apply]
        change f i • (rawLinToRep d ([], ps)).periods[i.1] = f i • rawVecToFun d ps[i.1]
        rw [hget]
      rw [hsum f₁, hsum f₂] at hlin
      have hc : c₁ = c₂ := by by_contra hne; exact hall c₁ c₂ hne hlin
      ext i
      have hi := congrFun hc (finCongr hlen i)
      simpa [c₁, c₂] using hi
    obtain ⟨c₁, c₂, hne, hsum⟩ := hnot
    let u₀ : Fin ps.length → ℕ := fun i => c₁ i - c₂ i
    let v₀ : Fin ps.length → ℕ := fun i => c₂ i - c₁ i
    have huv_sum : ∑ i : Fin ps.length, u₀ i • rawVecToFun d ps[i] =
        ∑ i : Fin ps.length, v₀ i • rawVecToFun d ps[i] := by
      let m : Fin ps.length → ℕ := fun i => min (c₁ i) (c₂ i)
      have h1 : ∀ i, u₀ i + m i = c₁ i := fun i => by dsimp only [u₀, m]; omega
      have h2 : ∀ i, v₀ i + m i = c₂ i := fun i => by dsimp only [v₀, m]; omega
      have hadd : (∑ i : Fin ps.length, u₀ i • rawVecToFun d ps[i]) +
            (∑ i : Fin ps.length, m i • rawVecToFun d ps[i]) =
          (∑ i : Fin ps.length, v₀ i • rawVecToFun d ps[i]) +
            (∑ i : Fin ps.length, m i • rawVecToFun d ps[i]) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc ∑ i : Fin ps.length, (u₀ i • rawVecToFun d ps[i] + m i • rawVecToFun d ps[i])
            = ∑ i : Fin ps.length, c₁ i • rawVecToFun d ps[i] :=
                Finset.sum_congr rfl fun i _ => by rw [← add_smul, h1 i]
          _ = ∑ i : Fin ps.length, c₂ i • rawVecToFun d ps[i] := hsum
          _ = ∑ i : Fin ps.length, (v₀ i • rawVecToFun d ps[i] + m i • rawVecToFun d ps[i]) :=
                Finset.sum_congr rfl fun i _ => by rw [← add_smul, h2 i]
      exact add_right_cancel hadd
    have hex_nz : (∃ i : Fin ps.length, 0 < u₀ i) ∨ (∃ i : Fin ps.length, 0 < v₀ i) := by
      by_contra hno
      push Not at hno
      apply hne
      funext i
      have h1 := hno.1 i; have h2 := hno.2 i
      dsimp only [u₀, v₀] at h1 h2; omega
    have hex_pair : ∃ u v : Fin ps.length → ℕ, (∃ i, 0 < u i) ∧ (∀ i, u i = 0 ∨ v i = 0) ∧
        ∑ i : Fin ps.length, u i • rawVecToFun d ps[i] =
          ∑ i : Fin ps.length, v i • rawVecToFun d ps[i] := by
      rcases hex_nz with hu | hv
      · exact ⟨u₀, v₀, hu, fun i => by dsimp only [u₀, v₀]; omega, huv_sum⟩
      · exact ⟨v₀, u₀, hv, fun i => by dsimp only [u₀, v₀]; omega, huv_sum.symm⟩
    obtain ⟨u, v, ⟨i₀, hi₀⟩, hdisj, huv⟩ := hex_pair
    let cert : PeriodCert := Sum.inr (List.ofFn u, List.ofFn v)
    refine ⟨Encodable.encode cert, cert, ?_⟩
    change periodCertOpt d ps (Encodable.encode cert) = some cert
    simp only [periodCertOpt, Encodable.encodek, Option.bind_some, cert]
    have hchk : isDepCert d ps (List.ofFn u, List.ofFn v) = true := by
      simp only [isDepCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
        List.mem_range, List.length_ofFn]
      refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨i₀.1, i₀.2, ?_⟩⟩, fun i hi => ?_⟩, fun j hj => ?_⟩
      · rw [list_getD_eq_getElem _ _ _ (by simp [i₀.2]), List.getElem_ofFn]; exact hi₀
      · rw [list_getD_eq_getElem _ _ _ (by simp [hi]), list_getD_eq_getElem _ _ _ (by simp [hi]),
          List.getElem_ofFn, List.getElem_ofFn]
        exact hdisj ⟨i, hi⟩
      · have h1 := congrFun (rawVecToFun_linComb d (List.ofFn u) ps) ⟨j, hj⟩
        have h2 := congrFun (rawVecToFun_linComb d (List.ofFn v) ps) ⟨j, hj⟩
        rw [rawVecToFun_apply] at h1 h2
        rw [h1, h2]
        have hu_sum : ∑ i : Fin ps.length, (List.ofFn u).getD i.1 0 • rawVecToFun d ps[i] =
            ∑ i : Fin ps.length, u i • rawVecToFun d ps[i] :=
          Finset.sum_congr rfl fun i _ => by
            rw [list_getD_eq_getElem _ _ _ (by simp [i.2]), List.getElem_ofFn]
        have hv_sum : ∑ i : Fin ps.length, (List.ofFn v).getD i.1 0 • rawVecToFun d ps[i] =
            ∑ i : Fin ps.length, v i • rawVecToFun d ps[i] :=
          Finset.sum_congr rfl fun i _ => by
            rw [list_getD_eq_getElem _ _ _ (by simp [i.2]), List.getElem_ofFn]
        exact congrFun (hu_sum.trans (huv.trans hv_sum.symm)) ⟨j, hj⟩
    simp [hchk]

/-- Total computable finder returning either a basis-matrix certificate (proving properness) or a
disjoint-support linear-dependence certificate for a raw period list. -/
def findPeriodCertFn (d : ℕ) (ps : List RawVec) : PeriodCert :=
  (Nat.rfindOpt (periodCertOpt d ps)).get (periodCertOpt_dom d ps)

theorem computable_findPeriodCertFn (d : ℕ) : Computable (findPeriodCertFn d) :=
  (Partrec.rfindOpt (computable₂_periodCertOpt d)).of_eq fun ps =>
    (Part.some_get (periodCertOpt_dom d ps)).symm

theorem findPeriodCertFn_spec (d : ℕ) (ps : List RawVec) :
    match findPeriodCertFn d ps with
    | Sum.inl b => isBasisCert d ps b = true
    | Sum.inr dep => isDepCert d ps dep = true := by
  have hmem : findPeriodCertFn d ps ∈ Nat.rfindOpt (periodCertOpt d ps) :=
    Part.get_mem (periodCertOpt_dom d ps)
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  change periodCertOpt d ps n = some (findPeriodCertFn d ps) at hn
  unfold periodCertOpt at hn
  cases hdec : Encodable.decode (α := PeriodCert) n with
  | none => rw [hdec] at hn; cases hn
  | some c =>
    rw [hdec, Option.bind_some] at hn
    cases c with
    | inl b =>
      dsimp only at hn
      split_ifs at hn with hchk
      injection hn with heq; rw [← heq]; exact hchk
    | inr dep =>
      dsimp only at hn
      split_ifs at hn with hchk
      injection hn with heq; rw [← heq]; exact hchk

/-! ### Computable Properization (`rawProperizeFn`) -/

/-- One-step worklist expansion splitting a non-proper `RawLin` along a dependence certificate. -/
def properizeExpand (d : ℕ) (r : RawLin) (acc : RawSL) : RawSL × RawSL :=
  match findPeriodCertFn d r.2 with
  | Sum.inl _ => ([], r :: acc)
  | Sum.inr dep =>
      let children := (List.range r.2.length).flatMap fun i =>
        (List.range (dep.1.getD i 0)).map fun t =>
          (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
           listEraseAt [] r.2.length r.2 i)
      (children, acc)

private theorem computable₂_properizeExpand (d : ℕ) : Computable₂ (properizeExpand d) := by
  have heq : (fun p : RawLin × RawSL => properizeExpand d p.1 p.2) = fun p =>
      Sum.casesOn (findPeriodCertFn d p.1.2)
        (fun _ => ([], p.1 :: p.2))
        (fun dep =>
          ((List.range p.1.2.length).flatMap fun i =>
            (List.range (dep.1.getD i 0)).map fun t =>
              (rawVecAdd d p.1.1 (rawVecScale d t (p.1.2.getD i [])),
               listEraseAt [] p.1.2.length p.1.2 i), p.2)) := by
    funext ⟨r, acc⟩; simp only [properizeExpand]; cases findPeriodCertFn d r.2 <;> rfl
  change Computable (fun p : RawLin × RawSL => properizeExpand d p.1 p.2)
  rw [heq]
  have hf : Computable (fun p : RawLin × RawSL => findPeriodCertFn d p.1.2) :=
    (computable_findPeriodCertFn d).comp (Computable.snd.comp Computable.fst)
  have hL : Computable₂ (fun (p : RawLin × RawSL) (_ : BasisCert) =>
      (([] : RawSL), p.1 :: p.2)) :=
    (Computable.const ([] : RawSL)).pair
      (Computable.list_cons.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
  have hR : Primrec₂ (fun (p : RawLin × RawSL) (dep : DepCert) =>
      ((List.range p.1.2.length).flatMap fun i =>
        (List.range (dep.1.getD i 0)).map fun t =>
          (rawVecAdd d p.1.1 (rawVecScale d t (p.1.2.getD i [])),
           listEraseAt [] p.1.2.length p.1.2 i), p.2)) := by
    have hch : Primrec (fun q : (RawLin × RawSL) × DepCert =>
        (List.range q.1.1.2.length).flatMap fun i =>
          (List.range (q.2.1.getD i 0)).map fun t =>
            (rawVecAdd d q.1.1.1 (rawVecScale d t (q.1.1.2.getD i [])),
             listEraseAt [] q.1.1.2.length q.1.1.2 i)) := by
      refine Primrec.list_flatMap
        (Primrec.list_range.comp (Primrec.list_length.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) ?_
      have hlen : Primrec (fun x : ((RawLin × RawSL) × DepCert) × ℕ =>
          x.1.2.1.getD x.2 0) :=
        (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
      have her : Primrec (fun x : ((RawLin × RawSL) × DepCert) × ℕ =>
          listEraseAt [] x.1.1.1.2.length x.1.1.1.2 x.2) :=
        primrec_comp_barrier (primrec_listEraseAt ([] : RawVec))
          (((Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
            Primrec.fst)))).pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
            Primrec.fst)))).pair Primrec.snd)
      refine Primrec.list_map (Primrec.list_range.comp hlen) ?_
      have hb : Primrec (fun y : (((RawLin × RawSL) × DepCert) × ℕ) × ℕ =>
          rawVecAdd d y.1.1.1.1.1 (rawVecScale d y.2 (y.1.1.1.1.2.getD y.1.2 []))) :=
        (primrec₂_rawVecAdd d).comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          ((primrec₂_rawVecScale d).comp Primrec.snd
            ((Primrec.list_getD ([] : RawVec)).comp
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
                (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp Primrec.fst)))
      exact hb.pair (her.comp Primrec.fst)
    exact hch.pair (Primrec.snd.comp Primrec.fst)
  exact Computable.sumCasesOn hf hL hR.to_comp

private theorem rawProperize_split_eval {d : ℕ} (r : RawLin) {u v : List ℕ}
    (hdep : isDepCert d r.2 (u, v) = true) :
    let children := (List.range r.2.length).flatMap fun i =>
      (List.range (u.getD i 0)).map fun t =>
        (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
         listEraseAt [] r.2.length r.2 i)
    SemilinearRep.eval (rawSLToRep d children) = (rawLinToRep d r).eval := by
  intro children
  obtain ⟨_, _, ⟨i₀, hi₀⟩, hdisj, huv_sum⟩ := isDepCert_spec hdep
  obtain ⟨n, hrlen⟩ : ∃ n, r.2.length = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := i₀.2; omega)
  have hlen : (rawLinToRep d r).periods.length = n + 1 := by
    rw [rawLinToRep_periods, List.length_map, hrlen]
  have hper_get : ∀ i : Fin r.2.length,
      (rawLinToRep d r).periods[(finCongr hlen).symm ⟨i.1, by omega⟩] = rawVecToFun d r.2[i] := by
    intro i
    have hper := rawLinToRep_periods d r
    have hget : (rawLinToRep d r).periods.getD i.1 0 = (r.2.map (rawVecToFun d)).getD i.1 0 :=
      congrArg (fun l => l.getD i.1 0) hper
    rw [list_getD_eq_getElem _ _ _ (by omega), list_getD_eq_getElem _ _ _ (by simp),
      List.getElem_map] at hget
    exact hget
  ext x
  simp only [children, SemilinearRep.mem_eval, rawSLToRep_eq_map, List.mem_map, List.mem_flatMap,
    List.mem_range, LinearRep.mem_eval]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, hi, t, _, rfl⟩, rfl⟩, y, rfl⟩
    let jF : Fin (n + 1) := ⟨i, by omega⟩
    let r' : RawLin := (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
      listEraseAt [] (n + 1) r.2 i)
    have hlen_er : (listEraseAt [] r.2.length r.2 i).length = n := by
      rw [hrlen]; exact listEraseAt_length [] r.2 jF
    have hlen' : (rawLinToRep d r').periods.length = n := by
      rw [rawLinToRep_periods, List.length_map]; exact listEraseAt_length [] r.2 jF
    let y' : Fin n → ℕ := fun s => y ((finCongr (by rw [hrlen]; exact hlen')).symm s)
    refine ⟨(jF.insertNth (α := fun _ => ℕ) t y') ∘ finCongr hlen, ?_⟩
    have hbase : (rawLinToRep d r').base =
        (rawLinToRep d r).base + t • rawVecToFun d (r.2.getD i []) := by
      rw [rawLinToRep_base, rawLinToRep_base, rawVecToFun_add, rawVecToFun_scale]
    have h1 : (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
          listEraseAt [] r.2.length r.2 i)).base +
        ∑ k, y k • (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
          listEraseAt [] r.2.length r.2 i)).periods[k] =
        (rawLinToRep d r).base + t • rawVecToFun d (r.2.getD i []) +
          ∑ s : Fin n, y' s • rawVecToFun d (r.2.getD (jF.succAbove s).1 []) := by
      rw [show (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
          listEraseAt [] r.2.length r.2 i)).base = (rawLinToRep d r').base by rw [hrlen], hbase]
      congr 1
      refine Finset.sum_equiv (finCongr (by rw [hrlen]; exact hlen')) (by simp) fun k _ => ?_
      have hk : k.1 < n := by
        have h1 := k.2
        have h2 : (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
            listEraseAt [] r.2.length r.2 i)).periods.length =
            (listEraseAt [] r.2.length r.2 i).length := by
          rw [rawLinToRep_periods, List.length_map]
        rw [hlen_er] at h2; omega
      have hget : (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
            listEraseAt [] r.2.length r.2 i)).periods[k] =
          rawVecToFun d (r.2.getD (jF.succAbove ⟨k.1, hk⟩).1 []) := by
        have hper := rawLinToRep_periods d (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
          listEraseAt [] r.2.length r.2 i)
        have hg := congrArg (fun l => l.getD k.1 0) hper
        have hmlen : k.1 < ((listEraseAt [] r.2.length r.2 i).map (rawVecToFun d)).length := by
          rw [List.length_map, hlen_er]; exact hk
        rw [list_getD_eq_getElem _ _ _ k.2, list_getD_eq_getElem _ _ _ hmlen,
          List.getElem_map] at hg
        change (rawLinToRep d _).periods[k.1] = _
        rw [hg]
        have he := listEraseAt_getElem [] r.2 jF ⟨k.1, hk⟩
        simpa [hrlen, jF] using congrArg (rawVecToFun d) he
      rw [hget]
      have hkf : (⟨k.1, hk⟩ : Fin n) = finCongr (by rw [hrlen]; exact hlen') k := by ext; rfl
      simp only [y', Equiv.symm_apply_apply, hkf]
    rw [h1, add_assoc]
    congr 1
    let g : Fin (n + 1) → (Fin d → ℕ) := fun k =>
      jF.insertNth (α := fun _ => ℕ) t y' k • rawVecToFun d (r.2.getD k.1 [])
    have h2 : ∑ k : Fin (rawLinToRep d r).periods.length,
          ((jF.insertNth (α := fun _ => ℕ) t y') ∘ finCongr hlen) k •
            (rawLinToRep d r).periods[k] =
        ∑ k : Fin (n + 1), g k := by
      refine Finset.sum_equiv (finCongr hlen) (by simp) fun k _ => ?_
      have hk : k.1 < r.2.length := by
        have h1 := k.2
        have h2 : (rawLinToRep d r).periods.length = r.2.length := by
          rw [rawLinToRep_periods, List.length_map]
        omega
      have hp := hper_get ⟨k.1, hk⟩
      simp only [g, Function.comp_apply]
      congr 1
      have hk_eq : (finCongr hlen).symm ⟨k.1, by omega⟩ = k := by ext; rfl
      have hp' : (rawLinToRep d r).periods[k] =
          rawVecToFun d r.2[(⟨k.1, hk⟩ : Fin r.2.length)] := by
        simpa [hk_eq] using hp
      rw [hp']
      change rawVecToFun d (r.2[k.1]'hk) = rawVecToFun d (r.2.getD k.1 [])
      rw [list_getD_eq_getElem _ _ _ hk]
    rw [h2, Fin.sum_univ_succAbove g jF]
    simp [g, jF]
  · rintro ⟨c, rfl⟩
    let c' : Fin r.2.length → ℕ := fun i => c ((finCongr hlen).symm ⟨i.1, by omega⟩)
    have hsum_c : ∑ k : Fin (rawLinToRep d r).periods.length, c k • (rawLinToRep d r).periods[k] =
        ∑ i : Fin r.2.length, c' i • rawVecToFun d r.2[i] := by
      refine Finset.sum_equiv (finCongr (by rw [rawLinToRep_periods, List.length_map]))
        (by simp) fun k _ => ?_
      have hk : k.1 < r.2.length := by
        have h1 := k.2
        have h2 : (rawLinToRep d r).periods.length = r.2.length := by
          rw [rawLinToRep_periods, List.length_map]
        omega
      have hp := hper_get ⟨k.1, hk⟩
      have hk_eq : (finCongr hlen).symm ⟨k.1, by omega⟩ = k := by ext; rfl
      have hp' : (rawLinToRep d r).periods[k] =
          rawVecToFun d r.2[(⟨k.1, hk⟩ : Fin r.2.length)] := by
        simpa [hk_eq] using hp
      have hke : (finCongr (by rw [rawLinToRep_periods, List.length_map]) k : Fin r.2.length) =
          ⟨k.1, hk⟩ := by ext; rfl
      rw [hke, hp']
      simp only [c', hk_eq]
    -- Reduce `∑_{u_i > 0} c'_i` until some `i` has `c'_i < u_i`.
    have hred : ∀ (S : ℕ) (f : Fin r.2.length → ℕ),
        (∑ i ∈ Finset.univ.filter (fun i : Fin r.2.length => 0 < u.getD i.1 0), f i) ≤ S →
        ∃ (f' : Fin r.2.length → ℕ) (i : Fin r.2.length),
          f' i < u.getD i.1 0 ∧
          ∑ k : Fin r.2.length, f' k • rawVecToFun d r.2[k] =
            ∑ k : Fin r.2.length, f k • rawVecToFun d r.2[k] := by
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ihS =>
        intro f hfS
        by_cases hex : ∃ i : Fin r.2.length, f i < u.getD i.1 0
        · rcases hex with ⟨i, hi⟩; exact ⟨f, i, hi, rfl⟩
        · push Not at hex
          let f' : Fin r.2.length → ℕ := fun i => f i - u.getD i.1 0 + v.getD i.1 0
          have hf'_sum : ∑ k : Fin r.2.length, f' k • rawVecToFun d r.2[k] =
              ∑ k : Fin r.2.length, f k • rawVecToFun d r.2[k] := by
            have hadd : (∑ k : Fin r.2.length, f' k • rawVecToFun d r.2[k]) +
                  (∑ k : Fin r.2.length, u.getD k.1 0 • rawVecToFun d r.2[k]) =
                (∑ k : Fin r.2.length, f k • rawVecToFun d r.2[k]) +
                  (∑ k : Fin r.2.length, v.getD k.1 0 • rawVecToFun d r.2[k]) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← add_smul, ← add_smul]
              congr 1
              have hge := hex k
              dsimp only [f']; omega
            rw [← huv_sum] at hadd
            exact add_right_cancel hadd
          have hf'_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin r.2.length => 0 < u.getD i.1 0),
                f' i) <
              ∑ i ∈ Finset.univ.filter (fun i : Fin r.2.length => 0 < u.getD i.1 0), f i := by
            refine Finset.sum_lt_sum (fun i hi => ?_)
              ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, ?_⟩
            · have hui : 0 < u.getD i.1 0 := (Finset.mem_filter.mp hi).2
              have hv0 : v.getD i.1 0 = 0 := (hdisj i).resolve_left (by omega)
              dsimp only [f']; omega
            · have hv0 : v.getD i₀.1 0 = 0 := (hdisj i₀).resolve_left (by omega)
              have hge := hex i₀
              dsimp only [f']; omega
          obtain ⟨f'', i, hi, hfeq⟩ := ihS _ (by omega) f' le_rfl
          exact ⟨f'', i, hi, hfeq.trans hf'_sum⟩
    obtain ⟨f', i, hfi, hf'_eq⟩ := hred _ c' le_rfl
    let jF : Fin (n + 1) := ⟨i.1, by omega⟩
    let r' : RawLin := (rawVecAdd d r.1 (rawVecScale d (f' i) (r.2.getD i.1 [])),
      listEraseAt [] r.2.length r.2 i.1)
    have her_eq : listEraseAt [] r.2.length r.2 i.1 = listEraseAt [] (n + 1) r.2 jF.1 :=
      congrArg (fun m => listEraseAt [] m r.2 i.1) hrlen
    have her_len : (listEraseAt [] r.2.length r.2 i.1).length = n := by
      rw [her_eq]; exact listEraseAt_length [] r.2 jF
    have hlen' : (rawLinToRep d r').periods.length = n := by
      rw [rawLinToRep_periods, List.length_map]; exact her_len
    refine ⟨rawLinToRep d r', ⟨r', ⟨i.1, i.2, f' i, hfi, rfl⟩, rfl⟩,
      fun k => f' ⟨(jF.succAbove (finCongr hlen' k)).1, by omega⟩, ?_⟩
    rw [hsum_c, ← hf'_eq]
    have hbase : (rawLinToRep d r').base =
        (rawLinToRep d r).base + f' i • rawVecToFun d (r.2.getD i.1 []) := by
      rw [rawLinToRep_base, rawLinToRep_base, rawVecToFun_add, rawVecToFun_scale]
    rw [hbase, add_assoc]
    congr 1
    let g : Fin (n + 1) → (Fin d → ℕ) := fun k => f' ⟨k.1, by omega⟩ • rawVecToFun d r.2[k.1]
    have h1 : ∑ k : Fin r.2.length, f' k • rawVecToFun d r.2[k] = ∑ k : Fin (n + 1), g k :=
      Finset.sum_equiv (finCongr hrlen) (by simp) fun _ _ => rfl
    rw [h1, Fin.sum_univ_succAbove g jF]
    simp only [g, jF]
    congr 1
    · rw [list_getD_eq_getElem _ _ _ i.2]
    · refine (Finset.sum_equiv (finCongr hlen') (by simp) fun k _ => ?_).symm
      have hper := rawLinToRep_periods d r'
      have hg := congrArg (fun l => l.getD k.1 0) hper
      have hk : k.1 < n := by have := k.2; omega
      have hk_er : k.1 < (listEraseAt [] r.2.length r.2 i.1).length := her_len.symm ▸ hk
      have hmlen : k.1 < (r'.2.map (rawVecToFun d)).length := by
        rw [List.length_map]; exact hk_er
      rw [list_getD_eq_getElem _ _ _ k.2, list_getD_eq_getElem _ _ _ hmlen, List.getElem_map] at hg
      change _ • (rawLinToRep d r').periods[k.1] = _
      rw [hg]
      have he := listEraseAt_getElem [] r.2 jF (finCongr hlen' k)
      have hhe : (listEraseAt [] r.2.length r.2 i.1)[k.1]'hk_er =
          r.2.getD (jF.succAbove (finCongr hlen' k)).1 [] := by
        simp only [her_eq]; exact he
      change f' _ • rawVecToFun d ((listEraseAt [] r.2.length r.2 i.1)[k.1]'hk_er) = _
      rw [hhe, list_getD_eq_getElem _ _ _ (by omega)]

private theorem rawProperize_ind (d : ℕ) (m : ℕ) :
    ∀ r : RawLin, r.2.length = m → ∀ acc : RawSL,
      ∃ out : RawSL,
        out ++ acc ∈ worklistFix (properizeExpand d) ([r], acc) ∧
        SemilinearRep.eval (rawSLToRep d out) = (rawLinToRep d r).eval ∧
        (∀ u ∈ rawSLToRep d out, u.IsProper) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hm acc
    have hstep : worklistFix (properizeExpand d) ([r], acc) =
        worklistFix (properizeExpand d) (properizeExpand d r acc) := by
      simpa using worklistFix_cons (properizeExpand d) r [] acc
    rw [hstep]
    unfold properizeExpand
    have hspec := findPeriodCertFn_spec d r.2
    cases hcert : findPeriodCertFn d r.2 with
    | inl b =>
      rw [hcert] at hspec
      rcases b with ⟨M, A, D⟩
      obtain ⟨hle, hD, hcol, hAM, _⟩ := isBasisCert_spec hspec r.1
      have hprop : (rawLinToRep d r).IsProper :=
        isProper_of_int_basis_matrix hle hD hcol hAM
      refine ⟨[r], worklistFix_nil (properizeExpand d) (r :: acc),
        by simp [rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons, SemilinearRep.eval_nil],
        fun u hu => by
          simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hu
          exact hu ▸ hprop⟩
    | inr dep =>
      rw [hcert] at hspec
      rcases dep with ⟨u, v⟩
      let children : RawSL := (List.range r.2.length).flatMap fun i =>
        (List.range (u.getD i 0)).map fun t =>
          (rawVecAdd d r.1 (rawVecScale d t (r.2.getD i [])),
           listEraseAt [] r.2.length r.2 i)
      have hchild_len : ∀ c ∈ children, c.2.length < m := by
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨i, hi, hc'⟩
        rcases List.mem_map.mp hc' with ⟨t, _, rfl⟩
        have hi_lt : i < r.2.length := List.mem_range.mp hi
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.2.length ≠ 0)
        have hlen := listEraseAt_length [] r.2 (⟨i, by omega⟩ : Fin (n + 1))
        dsimp only
        rw [hn, hlen]
        omega
      have hlist : ∀ (cs : RawSL), (∀ c ∈ cs, c.2.length < m) → ∀ acc₀ : RawSL,
          ∃ out : RawSL,
            out ++ acc₀ ∈ worklistFix (properizeExpand d) (cs, acc₀) ∧
            SemilinearRep.eval (rawSLToRep d out) = SemilinearRep.eval (rawSLToRep d cs) ∧
            (∀ w ∈ rawSLToRep d out, w.IsProper) := by
        intro cs
        induction cs with
        | nil =>
          intro _ acc₀
          exact ⟨[], by simpa using worklistFix_nil (properizeExpand d) acc₀,
            by simp [rawSLToRep_nil], fun w hw => by rw [rawSLToRep_nil] at hw; cases hw⟩
        | cons c rest ihr =>
          intro hall acc₀
          obtain ⟨out₁, hmem₁, heval₁, hprop₁⟩ :=
            ih c.2.length (hall c List.mem_cons_self) c rfl acc₀
          obtain ⟨out₂, hmem₂, heval₂, hprop₂⟩ :=
            ihr (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (out₁ ++ acc₀)
          refine ⟨out₂ ++ out₁, ?_, ?_, ?_⟩
          · have happ : worklistFix (properizeExpand d) (c :: rest, acc₀) =
                worklistFix (properizeExpand d) (rest, out₁ ++ acc₀) := by
              simpa using worklistFix_append (properizeExpand d) (l₁ := [c]) (l₂ := rest) hmem₁
            rw [happ, List.append_assoc]; exact hmem₂
          · rw [rawSLToRep_append, SemilinearRep.eval_append, heval₂, heval₁, rawSLToRep_cons,
              SemilinearRep.eval_cons, Set.union_comm]
          · intro w hw
            rw [rawSLToRep_append] at hw
            rcases List.mem_append.mp hw with h2 | h1
            · exact hprop₂ w h2
            · exact hprop₁ w h1
      obtain ⟨out, hmem, heval, hprop⟩ := hlist children hchild_len acc
      refine ⟨out, hmem, heval.trans (rawProperize_split_eval r hspec), hprop⟩

private theorem rawProperize_dom (d : ℕ) (r : RawLin) :
    (worklistFix (properizeExpand d) ([r], [])).Dom := by
  obtain ⟨out, hmem, _⟩ := rawProperize_ind d _ r rfl []
  exact Part.dom_iff_mem.mpr ⟨out ++ [], hmem⟩

/-- Total computable properization of a single `RawLin`. -/
def rawProperizeLinFn (d : ℕ) (r : RawLin) : RawSL :=
  (worklistFix (properizeExpand d) ([r], [])).get (rawProperize_dom d r)

theorem computable_rawProperizeLinFn (d : ℕ) : Computable (rawProperizeLinFn d) := by
  have hpart : Partrec (fun r : RawLin => worklistFix (properizeExpand d) ([r], [])) :=
    (partrec_worklistFix (computable₂_properizeExpand d)).comp
      ((Computable.list_cons.comp Computable.id (Computable.const [])).pair
        (Computable.const ([] : RawSL)))
  exact hpart.of_eq fun r => (Part.some_get (rawProperize_dom d r)).symm

private theorem rawProperizeLinFn_spec (d : ℕ) (r : RawLin) :
    SemilinearRep.eval (rawSLToRep d (rawProperizeLinFn d r)) = (rawLinToRep d r).eval ∧
    (∀ u ∈ rawSLToRep d (rawProperizeLinFn d r), u.IsProper) := by
  obtain ⟨out, hmem, heval, hprop⟩ := rawProperize_ind d _ r rfl []
  have hget : rawProperizeLinFn d r = out := by
    have hmem' : rawProperizeLinFn d r ∈ worklistFix (properizeExpand d) ([r], []) :=
      Part.get_mem (rawProperize_dom d r)
    simpa using Part.mem_unique hmem' hmem
  rw [hget]; exact ⟨heval, hprop⟩

/-- Total computable properization of a `RawSL`. -/
def rawProperizeFn (d : ℕ) (S : RawSL) : RawSL :=
  S.flatMap (rawProperizeLinFn d)

theorem computable_rawProperizeFn (d : ℕ) : Computable (rawProperizeFn d) :=
  Computable.list_flatMap Computable.id ((computable_rawProperizeLinFn d).comp Computable.snd)

theorem rawProperizeFn_spec (d : ℕ) (S : RawSL) :
    SemilinearRep.eval (rawSLToRep d (rawProperizeFn d S)) =
      SemilinearRep.eval (rawSLToRep d S) ∧
    (∀ u ∈ rawSLToRep d (rawProperizeFn d S), u.IsProper) := by
  refine ⟨?_, ?_⟩
  · rw [rawProperizeFn, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    ext v
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr, hv⟩
      rw [(rawProperizeLinFn_spec d r).1] at hv
      exact SemilinearRep.mem_eval.mpr
        ⟨rawLinToRep d r, by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr, hv⟩
    · intro hv
      rcases SemilinearRep.mem_eval.mp hv with ⟨_, hr_mem, hvr⟩
      rw [rawSLToRep_eq_map] at hr_mem
      rcases List.mem_map.mp hr_mem with ⟨r, hr, rfl⟩
      exact ⟨r, hr, (rawProperizeLinFn_spec d r).1.symm ▸ hvr⟩
  · intro u hu
    rw [rawProperizeFn, rawSLToRep_flatMap] at hu
    rcases List.mem_flatMap.mp hu with ⟨r, _, hu'⟩
    exact (rawProperizeLinFn_spec d r).2 u hu'

end Papers.arxiv_2212_01301
