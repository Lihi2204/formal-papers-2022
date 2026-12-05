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

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2212_01301.EffectiveSemilinear

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sections
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Primitive-Recursive Semilinear Operations

This module provides `Primcodable` raw encodings of semilinear representations (`RawVec`,
`RawLin`, `RawSL`) together with `Primrec` operations and semantic correctness theorems used
to prove effective semilinearity and decidability of emptiness, infiniteness, and membership
in `F̂_NCM(ℱ)` (Corollary `main.tex:495`, and Section 6 Corollaries `main.tex:1078` and
`main.tex:1203`).

## Main definitions

- `RawVec`, `RawLin`, `RawSL`, `rawVecToFun`, `rawLinToRep`, `rawSLToRep`.
- `rawSLIsEmpty`, `rawSLIsInfinite`, `rawSLAdd`, `rawSLClosure`, `rawSLMapWeak`,
  `rawLinFilterEq`, `rawSLFilterEqPairs`, `kleeneStarRawSL`.
- `weakVecMap`, `weakCodingHom`.

## Main results

- `primrec_rawSLIsEmpty`, `primrec_rawSLIsInfinite`, `primrec₂_rawSLAdd`,
  `primrec_rawSLClosure`, `primrec_rawSLMapWeak`, `primrec_rawSLFilterEqPairs`,
  `primrec₂_kleeneStarRawSL`.
- `rawSLIsEmpty_iff`, `rawSLIsInfinite_iff`, `eval_rawSLAdd`, `eval_rawSLClosure`,
  `eval_rawSLMapWeak`, `eval_rawLinFilterEq`, `eval_rawSLFilterEqPairs`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

private lemma sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-! ### Raw Computable Semilinear Encodings -/

/-- Raw vector encoding in `ℕ^d` as a list of natural numbers (padded with `0`). -/
abbrev RawVec := List ℕ

/-- Raw linear-set encoding: `(base, periods)`. -/
abbrev RawLin := RawVec × List RawVec

/-- Raw semilinear-set encoding as a finite list of raw linear sets. -/
abbrev RawSL := List RawLin

/-- Decode a `RawVec` into `Fin d → ℕ`. -/
def rawVecToFun (d : ℕ) (v : RawVec) : Fin d → ℕ :=
  fun i => v.getD i.1 0

theorem rawVecToFun_apply (d : ℕ) (v : RawVec) (i : Fin d) :
    rawVecToFun d v i = v.getD i.1 0 := by rfl

/-- Decode a `RawLin` into a `LinearRep d`. -/
def rawLinToRep (d : ℕ) (r : RawLin) : LinearRep d :=
  ⟨rawVecToFun d r.1, r.2.map (rawVecToFun d)⟩

theorem rawLinToRep_base (d : ℕ) (r : RawLin) :
    (rawLinToRep d r).base = rawVecToFun d r.1 := by rfl

theorem rawLinToRep_periods (d : ℕ) (r : RawLin) :
    (rawLinToRep d r).periods = r.2.map (rawVecToFun d) := by rfl

/-- Decode a `RawSL` into a `SemilinearRep d`. -/
def rawSLToRep (d : ℕ) (rs : RawSL) : SemilinearRep d :=
  rs.map (rawLinToRep d)

theorem rawSLToRep_flatMap {α : Type*} (d : ℕ) (l : List α) (f : α → RawSL) :
    rawSLToRep d (l.flatMap f) = l.flatMap fun a => rawSLToRep d (f a) := by
  simp [rawSLToRep, List.map_flatMap]

theorem rawSLToRep_eq_map (d : ℕ) (rs : RawSL) :
    rawSLToRep d rs = rs.map (rawLinToRep d) := by rfl

/-- Encode a vector `Fin d → ℕ` into a `RawVec` of length `d`. -/
def rawVecOfFun (d : ℕ) (f : Fin d → ℕ) : RawVec :=
  (List.range d).map fun i => if h : i < d then f ⟨i, h⟩ else 0

/-- Encode a `LinearRep d` into a `RawLin`. -/
def rawLinOfRep {d : ℕ} (r : LinearRep d) : RawLin :=
  (rawVecOfFun d r.base, r.periods.map (rawVecOfFun d))

/-- Encode a `SemilinearRep d` into a `RawSL`. -/
def rawSLOfRep {d : ℕ} (rs : SemilinearRep d) : RawSL :=
  rs.map rawLinOfRep

theorem rawVecToFun_ofFun {d : ℕ} (f : Fin d → ℕ) :
    rawVecToFun d (rawVecOfFun d f) = f := by
  funext i
  simp [rawVecToFun, rawVecOfFun, List.getD_eq_getElem?_getD, i.2]

theorem rawLinToRep_ofRep {d : ℕ} (r : LinearRep d) :
    rawLinToRep d (rawLinOfRep r) = r := by
  ext i
  · exact congrFun (rawVecToFun_ofFun r.base) i
  · simp [rawLinToRep, rawLinOfRep, List.map_map, Function.comp_def, rawVecToFun_ofFun]

theorem rawSLToRep_ofRep {d : ℕ} (rs : SemilinearRep d) :
    rawSLToRep d (rawSLOfRep rs) = rs := by
  simp [rawSLToRep, rawSLOfRep, List.map_map, Function.comp_def, rawLinToRep_ofRep]

theorem rawSLToRep_nil (d : ℕ) : rawSLToRep d [] = [] := by rfl

theorem rawSLToRep_cons (d : ℕ) (r : RawLin) (rs : RawSL) :
    rawSLToRep d (r :: rs) = rawLinToRep d r :: rawSLToRep d rs := by rfl

theorem rawSLToRep_append (d : ℕ) (rs₁ rs₂ : RawSL) :
    rawSLToRep d (rs₁ ++ rs₂) = rawSLToRep d rs₁ ++ rawSLToRep d rs₂ :=
  List.map_append

/-! ### Raw Vector & Semilinear Operations (`Primrec` + Semantics) -/

/-- Zero vector of dimension `d`. -/
def rawVecZero (d : ℕ) : RawVec := List.replicate d 0

theorem rawVecToFun_zero (d : ℕ) : rawVecToFun d (rawVecZero d) = 0 := by
  funext i
  simp [rawVecToFun, rawVecZero, List.getD_eq_getElem?_getD, i.2]

/-- Coordinatewise addition of `RawVec`s in dimension `d`. -/
def rawVecAdd (d : ℕ) (u v : RawVec) : RawVec :=
  (List.range d).map fun i => u.getD i 0 + v.getD i 0

theorem rawVecToFun_add (d : ℕ) (u v : RawVec) :
    rawVecToFun d (rawVecAdd d u v) = rawVecToFun d u + rawVecToFun d v := by
  funext i
  simp [rawVecToFun, rawVecAdd, List.getD_eq_getElem?_getD, i.2]

theorem primrec₂_rawVecAdd (d : ℕ) : Primrec₂ (rawVecAdd d) := by
  unfold rawVecAdd
  refine Primrec.list_map (Primrec.const (List.range d)) ?_
  have h1 : Primrec (fun p : (RawVec × RawVec) × ℕ => p.1.1.getD p.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h2 : Primrec (fun p : (RawVec × RawVec) × ℕ => p.1.2.getD p.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.nat_add.comp h1 h2

/-- Linear combination `∑ i, cs[i] • vs[i]` in dimension `d`. -/
def rawVecLinComb (d : ℕ) (cs : List ℕ) (vs : List RawVec) : RawVec :=
  (List.range d).map fun j =>
    ((List.range vs.length).map fun i => cs.getD i 0 * (vs.getD i []).getD j 0).sum

theorem rawVecToFun_linComb (d : ℕ) (cs : List ℕ) (vs : List RawVec) :
    rawVecToFun d (rawVecLinComb d cs vs) =
      ∑ i : Fin vs.length, cs.getD i.1 0 • rawVecToFun d vs[i] := by
  funext j
  simp only [rawVecToFun, rawVecLinComb, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.2, Option.map_some, Option.getD_some, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

theorem primrec₂_rawVecLinComb (d : ℕ) : Primrec₂ (rawVecLinComb d) := by
  unfold rawVecLinComb
  refine Primrec.list_map (Primrec.const (List.range d)) ?_
  have hlen : Primrec (fun p : (List ℕ × List RawVec) × ℕ => List.range p.1.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  have hinner : Primrec (fun p : (List ℕ × List RawVec) × ℕ =>
      (List.range p.1.2.length).map fun i => p.1.1.getD i 0 * (p.1.2.getD i []).getD p.2 0) := by
    refine Primrec.list_map hlen ?_
    have hc : Primrec (fun q : ((List ℕ × List RawVec) × ℕ) × ℕ => q.1.1.1.getD q.2 0) :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have hv : Primrec (fun q : ((List ℕ × List RawVec) × ℕ) × ℕ => q.1.1.2.getD q.2 []) :=
      (Primrec.list_getD ([] : RawVec)).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have hvj : Primrec (fun q : ((List ℕ × List RawVec) × ℕ) × ℕ =>
        (q.1.1.2.getD q.2 []).getD q.1.2 0) :=
      (Primrec.list_getD 0).comp hv (Primrec.snd.comp Primrec.fst)
    exact Primrec.nat_mul.comp hc hvj
  exact (Primrec.list_sum_of_add Primrec.nat_add).comp hinner

/-- Decidable emptiness check on `RawSL`. -/
def rawSLIsEmpty (rs : RawSL) : Bool := rs.isEmpty

theorem primrec_rawSLIsEmpty : Primrec rawSLIsEmpty := by
  have h : rawSLIsEmpty = fun rs : RawSL => if rs = ([] : RawSL) then true else false := by
    funext rs; cases rs <;> rfl
  rw [h]
  exact Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const ([] : RawSL)))
    (Primrec.const true) (Primrec.const false)

theorem rawSLIsEmpty_iff (d : ℕ) (rs : RawSL) :
    rawSLIsEmpty rs = true ↔ SemilinearRep.eval (rawSLToRep d rs) = ∅ := by
  cases rs with
  | nil => simp [rawSLIsEmpty, rawSLToRep_nil, SemilinearRep.eval_nil]
  | cons r rs =>
    simp only [rawSLIsEmpty, List.isEmpty_cons, Bool.false_eq_true, false_iff]
    intro hemp
    have hmem : (rawLinToRep d r).base ∈ SemilinearRep.eval (rawSLToRep d (r :: rs)) :=
      SemilinearRep.mem_eval.mpr
        ⟨rawLinToRep d r, by rw [rawSLToRep_cons]; exact List.mem_cons_self,
          (rawLinToRep d r).base_mem_eval⟩
    rw [hemp] at hmem
    exact hmem

/-- Decidable infiniteness check on `RawSL` in dimension `d`. -/
def rawSLIsInfinite (d : ℕ) (rs : RawSL) : Bool :=
  rs.any fun r => r.2.any fun p => (List.range d).any fun i => decide (p.getD i 0 ≠ 0)

theorem primrec_rawSLIsInfinite (d : ℕ) : Primrec (rawSLIsInfinite d) := by
  unfold rawSLIsInfinite
  refine Primrec.list_any Primrec.id ?_
  refine Primrec.list_any (Primrec.snd.comp Primrec.snd) ?_
  refine Primrec.list_any (Primrec.const (List.range d)) ?_
  have hget : Primrec (fun q : ((RawSL × RawLin) × RawVec) × ℕ => q.1.2.getD q.2 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hpred : PrimrecPred (fun q : ((RawSL × RawLin) × RawVec) × ℕ => q.1.2.getD q.2 0 ≠ 0) :=
    (PrimrecRel.comp Primrec.eq hget (Primrec.const 0)).not
  have hite : Primrec₂ (fun (p : (RawSL × RawLin) × RawVec) (i : ℕ) =>
      if p.2.getD i 0 ≠ 0 then true else false) :=
    Primrec.ite hpred (Primrec.const true) (Primrec.const false)
  have hEq : (fun (p : (RawSL × RawLin) × RawVec) (i : ℕ) => decide (p.2.getD i 0 ≠ 0)) =
      (fun (p : (RawSL × RawLin) × RawVec) (i : ℕ) =>
        if p.2.getD i 0 ≠ 0 then true else false) := by
    funext p i; split_ifs with h
    · exact decide_eq_true h
    · exact decide_eq_false h
  rw [hEq]
  exact hite

theorem rawSLIsInfinite_iff (d : ℕ) (rs : RawSL) :
    rawSLIsInfinite d rs = true ↔ (SemilinearRep.eval (rawSLToRep d rs)).Infinite := by
  simp only [rawSLIsInfinite, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, p, hp, i, hi, hne⟩
    rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
    have hidx' : idx < (rawLinToRep d r).periods.length := by simpa [rawLinToRep] using hidx
    have hinj : Function.Injective
        (fun n : ℕ => (rawLinToRep d r).base + n • (rawLinToRep d r).periods[idx]) := by
      intro m n hmn
      have h1 := add_left_cancel hmn
      have h2 := congrFun h1 ⟨i, hi⟩
      simp only [Pi.smul_apply, smul_eq_mul, rawLinToRep, List.getElem_map, rawVecToFun] at h2
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) h2
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    refine SemilinearRep.mem_eval.mpr ⟨rawLinToRep d r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    classical
    refine LinearRep.mem_eval.mpr ⟨Pi.single ⟨idx, hidx'⟩ n, ?_⟩
    rw [Finset.sum_eq_single ⟨idx, hidx'⟩]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro hinf
    by_contra hall
    push Not at hall
    have hfin : (SemilinearRep.eval (rawSLToRep d rs)).Finite := by
      refine ((rawSLToRep d rs).finite_toSet.image LinearRep.base).subset ?_
      intro v hv
      rcases SemilinearRep.mem_eval.mp hv with ⟨r', hr', hv'⟩
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rcases LinearRep.mem_eval.mp hv' with ⟨c, rfl⟩
      have hzero : ∀ idx : Fin (rawLinToRep d r).periods.length,
          (rawLinToRep d r).periods[idx] = 0 := by
        intro idx
        funext j
        have hmem : r.2[idx.1]'(by simpa [rawLinToRep] using idx.2) ∈ r.2 :=
          List.getElem_mem _
        have h0 := hall r hr _ hmem j.1 j.2
        change ((r.2.map (rawVecToFun d))[idx.1]'(by simpa [rawLinToRep] using idx.2)) j = 0
        rw [List.getElem_map]
        exact h0
      have hsum : ∑ idx : Fin (rawLinToRep d r).periods.length,
          c idx • (rawLinToRep d r).periods[idx] = 0 :=
        Finset.sum_eq_zero fun idx _ => by rw [hzero idx, smul_zero]
      rw [hsum, add_zero]
      exact ⟨rawLinToRep d r, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩
    exact hinf hfin

/-- Minkowski sum of two `RawSL`s in dimension `d`. -/
def rawSLAdd (d : ℕ) (rs₁ rs₂ : RawSL) : RawSL :=
  rs₁.flatMap fun r₁ => rs₂.map fun r₂ => (rawVecAdd d r₁.1 r₂.1, r₁.2 ++ r₂.2)

theorem primrec₂_rawSLAdd (d : ℕ) : Primrec₂ (rawSLAdd d) := by
  unfold rawSLAdd
  refine Primrec.list_flatMap Primrec.fst ?_
  refine Primrec.list_map (Primrec.snd.comp Primrec.fst) ?_
  have hb : Primrec (fun q : ((RawSL × RawSL) × RawLin) × RawLin =>
      rawVecAdd d q.1.2.1 q.2.1) :=
    (primrec₂_rawVecAdd d).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun q : ((RawSL × RawSL) × RawLin) × RawLin => q.1.2.2 ++ q.2.2) :=
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  exact hb.pair hp

theorem eval_rawSLAdd (d : ℕ) (rs₁ rs₂ : RawSL) :
    SemilinearRep.eval (rawSLToRep d (rawSLAdd d rs₁ rs₂)) =
      SemilinearRep.eval (rawSLToRep d rs₁) + SemilinearRep.eval (rawSLToRep d rs₂) := by
  classical
  ext v
  simp only [rawSLToRep, rawSLAdd, SemilinearRep.mem_eval, List.mem_map, List.mem_flatMap,
    Set.mem_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨r₁, hr₁, r₂, hr₂, rfl⟩, rfl⟩, hv⟩
    rw [LinearRep.eval_eq_vadd_closure] at hv
    rcases hv with ⟨y, hy, rfl⟩
    have hcoe : (((rawLinToRep d (rawVecAdd d r₁.1 r₂.1, r₁.2 ++ r₂.2)).periods).toFinset :
          Set (Fin d → ℕ)) =
        (((rawLinToRep d r₁).periods).toFinset : Set (Fin d → ℕ)) ∪
          (((rawLinToRep d r₂).periods).toFinset : Set (Fin d → ℕ)) := by
      ext x; simp [rawLinToRep]
    rw [hcoe, AddSubmonoid.closure_union, SetLike.mem_coe, AddSubmonoid.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    refine ⟨(rawLinToRep d r₁).base + y₁,
      ⟨rawLinToRep d r₁, ⟨r₁, hr₁, rfl⟩, ?_⟩,
      (rawLinToRep d r₂).base + y₂,
      ⟨rawLinToRep d r₂, ⟨r₂, hr₂, rfl⟩, ?_⟩, ?_⟩
    · rw [LinearRep.eval_eq_vadd_closure]; exact ⟨y₁, hy₁, rfl⟩
    · rw [LinearRep.eval_eq_vadd_closure]; exact ⟨y₂, hy₂, rfl⟩
    · simp only [vadd_eq_add, rawLinToRep, rawVecToFun_add]; abel
  · rintro ⟨v₁, ⟨_, ⟨r₁, hr₁, rfl⟩, hv₁⟩, v₂, ⟨_, ⟨r₂, hr₂, rfl⟩, hv₂⟩, rfl⟩
    rw [LinearRep.eval_eq_vadd_closure] at hv₁ hv₂
    rcases hv₁ with ⟨y₁, hy₁, rfl⟩
    rcases hv₂ with ⟨y₂, hy₂, rfl⟩
    refine ⟨rawLinToRep d (rawVecAdd d r₁.1 r₂.1, r₁.2 ++ r₂.2),
      ⟨_, ⟨r₁, hr₁, r₂, hr₂, rfl⟩, rfl⟩, ?_⟩
    rw [LinearRep.eval_eq_vadd_closure]
    refine ⟨y₁ + y₂, ?_, ?_⟩
    · have hcoe : (((rawLinToRep d (rawVecAdd d r₁.1 r₂.1, r₁.2 ++ r₂.2)).periods).toFinset :
            Set (Fin d → ℕ)) =
          (((rawLinToRep d r₁).periods).toFinset : Set (Fin d → ℕ)) ∪
            (((rawLinToRep d r₂).periods).toFinset : Set (Fin d → ℕ)) := by
        ext x; simp [rawLinToRep]
      rw [hcoe, AddSubmonoid.closure_union, SetLike.mem_coe, AddSubmonoid.mem_sup]
      exact ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    · simp only [vadd_eq_add, rawLinToRep, rawVecToFun_add]; abel

/-- Additive submonoid closure of a `RawSL` in dimension `d`. -/
def rawSLClosure (d : ℕ) (rs : RawSL) : RawSL :=
  rs.foldl (fun acc r => rawSLAdd d [(rawVecZero d, []), (r.1, r.1 :: r.2)] acc)
    [(rawVecZero d, [])]

theorem primrec_rawSLClosure (d : ℕ) : Primrec (rawSLClosure d) := by
  unfold rawSLClosure
  have hleft : Primrec (fun q : RawSL × (RawSL × RawLin) =>
      [(rawVecZero d, ([] : List RawVec)), (q.2.2.1, q.2.2.1 :: q.2.2.2)]) := by
    have hr : Primrec (fun q : RawSL × (RawSL × RawLin) => (q.2.2.1, q.2.2.1 :: q.2.2.2)) :=
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact Primrec.list_cons.comp (Primrec.const (rawVecZero d, ([] : List RawVec)))
      (Primrec.list_cons.comp hr (Primrec.const ([] : RawSL)))
  have hstep : Primrec₂ (fun (_ : RawSL) (p : RawSL × RawLin) =>
      rawSLAdd d [(rawVecZero d, ([] : List RawVec)), (p.2.1, p.2.1 :: p.2.2)] p.1) :=
    (primrec₂_rawSLAdd d).comp hleft (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (β := RawLin) Primrec.id
    (Primrec.const [(rawVecZero d, ([] : List RawVec))]) hstep).of_eq fun _ => rfl

private lemma eval_rawSL_singleton_zero (d : ℕ) :
    SemilinearRep.eval (rawSLToRep d [(rawVecZero d, [])]) = {0} := by
  ext v
  simp [rawSLToRep, rawLinToRep, rawVecToFun_zero, SemilinearRep.mem_eval, LinearRep.mem_eval]

private lemma eval_rawSL_single_closure (d : ℕ) (r : RawLin) :
    SemilinearRep.eval (rawSLToRep d [(rawVecZero d, []), (r.1, r.1 :: r.2)]) =
      (AddSubmonoid.closure (rawLinToRep d r).eval : Set (Fin d → ℕ)) := by
  classical
  have h1 : SemilinearRep.eval (rawSLToRep d [(rawVecZero d, []), (r.1, r.1 :: r.2)]) =
      {0} ∪ (rawLinToRep d (r.1, r.1 :: r.2)).eval := by
    ext v
    simp only [rawSLToRep, List.map_cons, List.map_nil, SemilinearRep.eval_cons,
      SemilinearRep.eval_nil, Set.union_empty, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; simpa [rawLinToRep, rawVecToFun_zero, LinearRep.mem_eval] using h
      · exact Or.inr h
    · rintro (rfl | h)
      · left
        have h0 : (0 : Fin d → ℕ) = (rawLinToRep d (rawVecZero d, [])).base := by
          simp [rawLinToRep, rawVecToFun_zero]
        rw [h0]
        exact (rawLinToRep d (rawVecZero d, [])).base_mem_eval
      · exact Or.inr h
  rw [h1]
  ext v
  simp only [Set.mem_union, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro (rfl | hv)
    · exact AddSubmonoid.zero_mem _
    · rw [LinearRep.eval_eq_vadd_closure] at hv
      rcases hv with ⟨y, hy, rfl⟩
      let r' := rawLinToRep d r
      have hshift : ∀ z, (∃ a ∈ r'.eval, ∃ s ∈ AddSubmonoid.closure r'.eval, z = a + s) →
          ∃ a' ∈ r'.eval, ∃ s' ∈ AddSubmonoid.closure r'.eval, z + y = a' + s' := by
        induction hy using AddSubmonoid.closure_induction with
        | mem p hp =>
          rintro z ⟨a, ha, s, hs, rfl⟩
          simp only [Finset.mem_coe, List.mem_toFinset, rawLinToRep, List.map_cons,
            List.mem_cons] at hp
          rcases hp with rfl | hp'
          · refine ⟨a, ha, s + r'.base,
              add_mem hs (AddSubmonoid.subset_closure r'.base_mem_eval), by abel⟩
          · have hap : a + p ∈ r'.eval := by
              rw [LinearRep.eval_eq_vadd_closure] at ha ⊢
              rcases ha with ⟨w, hw, rfl⟩
              refine ⟨w + p, add_mem hw (AddSubmonoid.subset_closure ?_),
                by simp only [vadd_eq_add]; abel⟩
              simpa [r', rawLinToRep] using hp'
            exact ⟨a + p, hap, s, hs, by abel⟩
        | zero => intro z hz; simpa using hz
        | add y₁ y₂ _ _ ih₁ ih₂ =>
          intro z hz
          obtain ⟨a₁, ha₁, s₁, hs₁, h1⟩ := ih₁ z hz
          obtain ⟨a₂, ha₂, s₂, hs₂, h2⟩ := ih₂ (z + y₁) ⟨a₁, ha₁, s₁, hs₁, h1⟩
          exact ⟨a₂, ha₂, s₂, hs₂, by rw [← add_assoc, h2]⟩
      obtain ⟨a', ha', s', hs', heq⟩ := hshift r'.base
        ⟨r'.base, r'.base_mem_eval, 0, AddSubmonoid.zero_mem _, (add_zero _).symm⟩
      change r'.base + y ∈ AddSubmonoid.closure r'.eval
      rw [heq]
      exact add_mem (AddSubmonoid.subset_closure ha') hs'
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem x hx =>
      right
      rw [LinearRep.eval_eq_vadd_closure] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      refine AddSubmonoid.closure_mono ?_ hy
      intro p hp
      simp only [Finset.mem_coe, List.mem_toFinset, rawLinToRep, List.map_cons,
        List.mem_cons] at hp ⊢
      exact Or.inr hp
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | hx <;> rcases ihy with rfl | hy
      · exact Or.inl (add_zero 0)
      · exact Or.inr (by simpa using hy)
      · exact Or.inr (by simpa using hx)
      · right
        rw [LinearRep.eval_eq_vadd_closure] at hx hy ⊢
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        refine ⟨(rawLinToRep d r).base + (a + b), ?_, by simp only [vadd_eq_add, rawLinToRep]; abel⟩
        have hb_mem : (rawLinToRep d r).base ∈ AddSubmonoid.closure
            (((rawLinToRep d (r.1, r.1 :: r.2)).periods).toFinset : Set (Fin d → ℕ)) :=
          AddSubmonoid.subset_closure (by simp [rawLinToRep])
        exact add_mem hb_mem (add_mem ha hb)

theorem eval_rawSLClosure (d : ℕ) (rs : RawSL) :
    SemilinearRep.eval (rawSLToRep d (rawSLClosure d rs)) =
      (AddSubmonoid.closure (SemilinearRep.eval (rawSLToRep d rs)) : Set (Fin d → ℕ)) := by
  classical
  have haux : ∀ (l : RawSL) (acc : RawSL),
      SemilinearRep.eval (rawSLToRep d
        (l.foldl (fun a r => rawSLAdd d [(rawVecZero d, []), (r.1, r.1 :: r.2)] a) acc)) =
      (AddSubmonoid.closure (SemilinearRep.eval (rawSLToRep d l)) : Set (Fin d → ℕ)) +
        SemilinearRep.eval (rawSLToRep d acc) := by
    intro l
    induction l with
    | nil =>
      intro acc
      have h0 : (AddSubmonoid.closure (SemilinearRep.eval (rawSLToRep d [])) : Set (Fin d → ℕ)) =
          {0} := by
        rw [rawSLToRep_nil, SemilinearRep.eval_nil, AddSubmonoid.closure_empty]
        ext v; simp
      rw [List.foldl_nil, h0, Set.singleton_add]
      ext v; simp
    | cons r l ih =>
      intro acc
      simp only [List.foldl_cons, ih, eval_rawSLAdd, eval_rawSL_single_closure]
      have hcl : (AddSubmonoid.closure (SemilinearRep.eval (rawSLToRep d (r :: l))) :
            Set (Fin d → ℕ)) =
          (AddSubmonoid.closure (SemilinearRep.eval (rawSLToRep d l)) : Set (Fin d → ℕ)) +
            (AddSubmonoid.closure (rawLinToRep d r).eval : Set (Fin d → ℕ)) := by
        rw [rawSLToRep_cons, SemilinearRep.eval_cons, Set.union_comm, AddSubmonoid.closure_union]
        ext v
        simp only [SetLike.mem_coe, AddSubmonoid.mem_sup, Set.mem_add]
      rw [hcl, add_assoc]
  rw [rawSLClosure, haux, eval_rawSL_singleton_zero, Set.add_singleton]
  ext v; simp

/-- Weak-coding pushforward on `RawVec`: for fixed `h : Fin d₁ → Option (Fin d₂)`, maps a vector
`v` in `ℕ^{d₁}` to `j ↦ ∑_{i : h i = some j} v[i]` in `ℕ^{d₂}`. -/
def rawVecMapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) (v : RawVec) : RawVec :=
  (List.range d₂).map fun j =>
    ((List.range d₁).map fun i =>
      if hi : i < d₁ then
        match h ⟨i, hi⟩ with
        | some j' => if j'.1 = j then v.getD i 0 else 0
        | none => 0
      else 0).sum

/-- Weak-coding pushforward on `RawSL`. -/
def rawSLMapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) (rs : RawSL) : RawSL :=
  rs.map fun r => (rawVecMapWeak d₁ d₂ h r.1, r.2.map (rawVecMapWeak d₁ d₂ h))

theorem primrec_rawVecMapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) :
    Primrec (rawVecMapWeak d₁ d₂ h) := by
  let pred : ℕ → ℕ → Bool := fun j i =>
    if hi : i < d₁ then
      match h ⟨i, hi⟩ with
      | some j' => decide (j'.1 = j)
      | none => false
    else false
  let table : List (List ℕ) := (List.range d₂).map fun j => (List.range d₁).filter (pred j)
  have hEq : rawVecMapWeak d₁ d₂ h = fun v =>
      table.map fun idxs => (idxs.map fun i => v.getD i 0).sum := by
    funext v
    simp only [rawVecMapWeak, table, List.map_map, Function.comp_def]
    refine List.map_congr_left fun j _ => ?_
    have hlist : ∀ l : List ℕ,
        (l.map fun i =>
          if hi : i < d₁ then
            match h ⟨i, hi⟩ with
            | some j' => if j'.1 = j then v.getD i 0 else 0
            | none => 0
          else 0).sum =
        ((l.filter (pred j)).map fun i => v.getD i 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hi : i < d₁
        · have hpi : pred j i = match h ⟨i, hi⟩ with
              | some j' => decide (j'.1 = j)
              | none => false := by simp [pred, hi]
          rw [hpi]
          simp only [hi, ↓reduceDIte]
          cases h ⟨i, hi⟩ with
          | none => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [ih]
          | some j' =>
            by_cases hj : j'.1 = j
            · simp only [hj, ↓reduceIte, decide_true, List.map_cons, List.sum_cons]; rw [ih]
            · simp only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.zero_add]; rw [ih]
        · have hpi : pred j i = false := by simp [pred, hi]
          rw [hpi]
          simp only [hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [ih]
    exact hlist (List.range d₁)
  rw [hEq]
  refine Primrec.list_map (Primrec.const table) ?_
  have hinner : Primrec (fun p : RawVec × List ℕ => p.2.map fun i => p.1.getD i 0) :=
    Primrec.list_map Primrec.snd ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd)
  exact (Primrec.list_sum_of_add Primrec.nat_add).comp hinner

theorem primrec_rawSLMapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) :
    Primrec (rawSLMapWeak d₁ d₂ h) := by
  unfold rawSLMapWeak
  refine Primrec.list_map Primrec.id ?_
  have hb : Primrec (fun p : RawSL × RawLin => rawVecMapWeak d₁ d₂ h p.2.1) :=
    (primrec_rawVecMapWeak d₁ d₂ h).comp (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun p : RawSL × RawLin => p.2.2.map (rawVecMapWeak d₁ d₂ h)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd)
      ((primrec_rawVecMapWeak d₁ d₂ h).comp Primrec.snd)
  exact hb.pair hp

/-- Linear map on `ℕ`-vectors induced by `h : Fin d₁ → Option (Fin d₂)`. -/
def weakVecMap {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) (v : Fin d₁ → ℕ) : Fin d₂ → ℕ :=
  fun j => ∑ i : Fin d₁, if h i = some j then v i else 0

theorem rawVecToFun_mapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) (v : RawVec) :
    rawVecToFun d₂ (rawVecMapWeak d₁ d₂ h v) = weakVecMap h (rawVecToFun d₁ v) := by
  funext j
  simp only [rawVecToFun, rawVecMapWeak, weakVecMap, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.2, Option.map_some, Option.getD_some]
  rw [sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, ↓reduceDIte]
  cases hi : h i with
  | none => simp
  | some j' =>
    by_cases heq : j' = j
    · subst heq; simp
    · have hne : j'.1 ≠ j.1 := fun h1 => heq (Fin.ext h1)
      simp [heq, hne]

theorem weakVecMap_add {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) (u v : Fin d₁ → ℕ) :
    weakVecMap h (u + v) = weakVecMap h u + weakVecMap h v := by
  funext j
  simp only [weakVecMap, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega

theorem weakVecMap_smul {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) (c : ℕ) (v : Fin d₁ → ℕ) :
    weakVecMap h (c • v) = c • weakVecMap h v := by
  funext j
  simp only [weakVecMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

theorem weakVecMap_sum {d₁ d₂ : ℕ} {ι : Type*} (s : Finset ι)
    (h : Fin d₁ → Option (Fin d₂)) (f : ι → Fin d₁ → ℕ) :
    weakVecMap h (∑ i ∈ s, f i) = ∑ i ∈ s, weakVecMap h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext j; simp [weakVecMap]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weakVecMap_add, ih]

theorem eval_rawSLMapWeak (d₁ d₂ : ℕ) (h : Fin d₁ → Option (Fin d₂)) (rs : RawSL) :
    SemilinearRep.eval (rawSLToRep d₂ (rawSLMapWeak d₁ d₂ h rs)) =
      weakVecMap h '' SemilinearRep.eval (rawSLToRep d₁ rs) := by
  ext w
  simp only [SemilinearRep.mem_eval, rawSLToRep, rawSLMapWeak, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hw⟩
    rcases LinearRep.mem_eval.mp hw with ⟨c, rfl⟩
    have hlen : ((rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1,
        r.2.map (rawVecMapWeak d₁ d₂ h))).periods).length = (rawLinToRep d₁ r).periods.length := by
      simp [rawLinToRep]
    let c' : Fin (rawLinToRep d₁ r).periods.length → ℕ := fun i => c (i.cast hlen.symm)
    refine ⟨(rawLinToRep d₁ r).base + ∑ i, c' i • (rawLinToRep d₁ r).periods[i],
      ⟨rawLinToRep d₁ r, ⟨r, hr, rfl⟩, LinearRep.mem_eval.mpr ⟨c', rfl⟩⟩, ?_⟩
    rw [weakVecMap_add, weakVecMap_sum]
    have hbase : weakVecMap h (rawLinToRep d₁ r).base =
        (rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1, r.2.map (rawVecMapWeak d₁ d₂ h))).base := by
      simp [rawLinToRep, rawVecToFun_mapWeak]
    rw [hbase]
    congr 1
    refine Finset.sum_equiv (finCongr hlen.symm) (by simp) fun i _ => ?_
    rw [weakVecMap_smul]
    congr 1
    have hi : i.1 < r.2.length := by simpa [rawLinToRep] using i.2
    have hL : (rawLinToRep d₁ r).periods[i] = rawVecToFun d₁ r.2[i.1] := by
      change (r.2.map (rawVecToFun d₁))[i.1]'(by simpa) = _
      exact List.getElem_map (f := rawVecToFun d₁)
    have hR : (rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1,
          r.2.map (rawVecMapWeak d₁ d₂ h))).periods[finCongr hlen.symm i] =
        rawVecToFun d₂ (rawVecMapWeak d₁ d₂ h r.2[i.1]) := by
      change ((r.2.map (rawVecMapWeak d₁ d₂ h)).map (rawVecToFun d₂))[i.1]'(by simpa) = _
      simp [List.getElem_map]
    rw [hL, hR, rawVecToFun_mapWeak]
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, hv⟩, rfl⟩
    rcases LinearRep.mem_eval.mp hv with ⟨c, rfl⟩
    have hlen : (rawLinToRep d₁ r).periods.length =
        ((rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1,
          r.2.map (rawVecMapWeak d₁ d₂ h))).periods).length := by
      simp [rawLinToRep]
    refine ⟨rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1, r.2.map (rawVecMapWeak d₁ d₂ h)),
      ⟨_, ⟨r, hr, rfl⟩, rfl⟩, LinearRep.mem_eval.mpr ⟨fun i => c (i.cast hlen.symm), ?_⟩⟩
    rw [weakVecMap_add, weakVecMap_sum]
    have hbase : weakVecMap h (rawLinToRep d₁ r).base =
        (rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1, r.2.map (rawVecMapWeak d₁ d₂ h))).base := by
      simp [rawLinToRep, rawVecToFun_mapWeak]
    rw [hbase]
    congr 1
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => ?_
    rw [weakVecMap_smul]
    congr 1
    have hi : i.1 < r.2.length := by simpa [rawLinToRep] using i.2
    have hL : (rawLinToRep d₁ r).periods[i] = rawVecToFun d₁ r.2[i.1] := by
      change (r.2.map (rawVecToFun d₁))[i.1]'(by simpa) = _
      exact List.getElem_map (f := rawVecToFun d₁)
    have hR : (rawLinToRep d₂ (rawVecMapWeak d₁ d₂ h r.1,
          r.2.map (rawVecMapWeak d₁ d₂ h))).periods[finCongr hlen i] =
        rawVecToFun d₂ (rawVecMapWeak d₁ d₂ h r.2[i.1]) := by
      change ((r.2.map (rawVecMapWeak d₁ d₂ h)).map (rawVecToFun d₂))[i.1]'(by simpa) = _
      simp [List.getElem_map]
    rw [hL, hR, rawVecToFun_mapWeak]

/-- Homomorphism induced by `h : Fin d₁ → Option (Fin d₂)`. -/
def weakCodingHom {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) : Language.Hom (Fin d₁) (Fin d₂) :=
  Language.Hom.lift fun a => (h a).toList

theorem weakCodingHom_singleton {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) (a : Fin d₁) :
    weakCodingHom h [a] = (h a).toList := by
  simp [weakCodingHom, Language.Hom.lift_eq_flatMap]

theorem isWeakCoding_weakCodingHom {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) :
    IsWeakCoding (weakCodingHom h) := by
  rw [isWeakCoding_iff]
  intro a
  simp only [weakCodingHom, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  cases h a <;> simp

theorem parikh_weakCodingHom {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂)) (w : List (Fin d₁)) :
    parikh (weakCodingHom h w) = weakVecMap h (parikh w) := by
  induction w with
  | nil =>
    funext j; simp [weakVecMap]
  | cons a w ih =>
    rw [Language.Hom.map_cons, parikh_append, ih, parikh_cons, weakVecMap_add]
    congr 1
    funext j
    simp only [weakCodingHom, weakVecMap, Language.Hom.lift_eq_flatMap, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [Finset.sum_eq_single a]
    · simp only [parikh_singleton_self]
      cases ha : h a with
      | none => simp
      | some j' =>
        by_cases hj : j' = j
        · subst hj; simp
        · simp [hj]
    · intro b _ hba
      simp [parikh_singleton_ne hba]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem

theorem parikhImage_image_weakCodingHom {d₁ d₂ : ℕ} (h : Fin d₁ → Option (Fin d₂))
    (L : Language (Fin d₁)) :
    parikhImage (L.image (weakCodingHom h)) = weakVecMap h '' parikhImage L := by
  ext v
  simp only [mem_parikhImage, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨parikh w, ⟨w, hw, rfl⟩, (parikh_weakCodingHom h w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨weakCodingHom h w, ⟨w, hw, rfl⟩, parikh_weakCodingHom h w⟩

/-! ### Pure-`ℕ` Primitive-Recursive Single-Equation Filter (`x p = x q`) -/

/-- The coordinate value `(∑ i, cs[i] * ps[i])[t]`. -/
private def evalCoord (cs : List ℕ) (ps : List RawVec) (t : ℕ) : ℕ :=
  ((List.range ps.length).map fun i => cs.getD i 0 * (ps.getD i []).getD t 0).sum

private lemma evalCoord_eq_sum (cs : List ℕ) (ps : List RawVec) (t : ℕ) :
    evalCoord cs ps t = ∑ i : Fin ps.length, cs.getD i.1 0 * ps[i].getD t 0 := by
  unfold evalCoord
  rw [sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

private lemma primrec_evalCoord (t : ℕ) :
    Primrec₂ (fun (cs : List ℕ) (ps : List RawVec) => evalCoord cs ps t) := by
  unfold evalCoord
  have hlen : Primrec (fun p : List ℕ × List RawVec => List.range p.2.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  have hmap : Primrec (fun p : List ℕ × List RawVec =>
      (List.range p.2.length).map fun i => p.1.getD i 0 * (p.2.getD i []).getD t 0) := by
    refine Primrec.list_map hlen ?_
    have hc : Primrec (fun q : (List ℕ × List RawVec) × ℕ => q.1.1.getD q.2 0) :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hv : Primrec (fun q : (List ℕ × List RawVec) × ℕ => (q.1.2.getD q.2 []).getD t 0) :=
      (Primrec.list_getD 0).comp
        ((Primrec.list_getD ([] : RawVec)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const t)
    exact Primrec.nat_mul.comp hc hv
  exact (Primrec.list_sum_of_add Primrec.nat_add).comp hmap

/-- The finite box `{0, ..., B}^k` as a list of length-`k` lists of `ℕ`. -/
private def natBox (k B : ℕ) : List (List ℕ) :=
  (List.replicate k (List.range (B + 1))).sections

private lemma primrec₂_natBox : Primrec₂ natBox := by
  unfold natBox
  have hrep : Primrec (fun p : ℕ × ℕ => List.replicate p.1 (List.range (p.2 + 1))) :=
    Primrec.list_replicate.comp Primrec.fst
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
  exact Primrec.list_sections.comp hrep

private lemma mem_natBox {k B : ℕ} {cs : List ℕ} :
    cs ∈ natBox k B ↔ cs.length = k ∧ ∀ x ∈ cs, x ≤ B := by
  simp only [natBox, List.mem_sections_replicate, List.mem_range, Nat.lt_succ_iff]

/-- Bound `M = 1 + max_{u ∈ ps} max(u[p], u[q])` for `rawLinFilterEq`. -/
private def maxEntryBound (p q : ℕ) (ps : List RawVec) : ℕ :=
  1 + ps.foldl (fun m u => max m (max (u.getD p 0) (u.getD q 0))) 0

private lemma primrec_maxEntryBound (p q : ℕ) : Primrec (maxEntryBound p q) := by
  unfold maxEntryBound
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  have hfold : Primrec (fun ps : List RawVec =>
      ps.foldl (fun m u => max m (max (u.getD p 0) (u.getD q 0))) 0) := by
    have hp : Primrec (fun x : List RawVec × (ℕ × RawVec) => x.2.2.getD p 0) :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const p)
    have hq : Primrec (fun x : List RawVec × (ℕ × RawVec) => x.2.2.getD q 0) :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const q)
    have hstep : Primrec₂ (fun (_ : List RawVec) (x : ℕ × RawVec) =>
        max x.1 (max (x.2.getD p 0) (x.2.getD q 0))) :=
      hmax.comp (Primrec.fst.comp Primrec.snd) (hmax.comp hp hq)
    exact (Primrec.list_foldl (β := RawVec) Primrec.id (Primrec.const 0) hstep).of_eq fun _ => rfl
  exact Primrec.nat_add.comp (Primrec.const 1) hfold

private lemma lt_maxEntryBound {p q : ℕ} {ps : List RawVec} {u : RawVec} (hu : u ∈ ps) :
    u.getD p 0 < maxEntryBound p q ps ∧ u.getD q 0 < maxEntryBound p q ps := by
  have hfold_ge : ∀ (l : List RawVec) (init : ℕ),
      init ≤ l.foldl (fun m u => max m (max (u.getD p 0) (u.getD q 0))) init ∧
      ∀ v ∈ l, max (v.getD p 0) (v.getD q 0) ≤
        l.foldl (fun m u => max m (max (u.getD p 0) (u.getD q 0))) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max init (max (a.getD p 0) (a.getD q 0)))
      refine ⟨le_trans (le_max_left _ _) h1, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvl
      · exact le_trans (le_max_right _ _) h1
      · exact h2 v hvl
  have hle := (hfold_ge ps 0).2 u hu
  unfold maxEntryBound
  omega

/-- Pure-`ℕ` computable intersection of a single raw linear set `r` with `{ x | x p = x q }`
(where `p, q < d`). -/
def rawLinFilterEq (d p q : ℕ) (r : RawLin) : RawSL :=
  let M := maxEntryBound p q r.2
  let bHom := r.2.length * M * M
  let bBase := max (r.1.getD p 0) (r.1.getD q 0) + bHom
  let homCands := (natBox r.2.length bHom).filter fun cs =>
    decide (evalCoord cs r.2 p = evalCoord cs r.2 q)
  let baseCands := (natBox r.2.length bBase).filter fun cs =>
    decide (r.1.getD p 0 + evalCoord cs r.2 p = r.1.getD q 0 + evalCoord cs r.2 q)
  let homVecs := homCands.map fun cs => rawVecLinComb d cs r.2
  baseCands.map fun cs => (rawVecAdd d r.1 (rawVecLinComb d cs r.2), homVecs)

theorem primrec_rawLinFilterEq (d p q : ℕ) : Primrec (rawLinFilterEq d p q) := by
  unfold rawLinFilterEq
  have hM : Primrec (fun r : RawLin => maxEntryBound p q r.2) :=
    (primrec_maxEntryBound p q).comp Primrec.snd
  have hk : Primrec (fun r : RawLin => r.2.length) := Primrec.list_length.comp Primrec.snd
  have hbHom : Primrec (fun r : RawLin => r.2.length * maxEntryBound p q r.2 *
      maxEntryBound p q r.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp hk hM) hM
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  have hbp : Primrec (fun r : RawLin => r.1.getD p 0) :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const p)
  have hbq : Primrec (fun r : RawLin => r.1.getD q 0) :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.const q)
  have hbBase : Primrec (fun r : RawLin => max (r.1.getD p 0) (r.1.getD q 0) +
      r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2) :=
    Primrec.nat_add.comp (hmax.comp hbp hbq) hbHom
  have hboxHom : Primrec (fun r : RawLin => natBox r.2.length
      (r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2)) :=
    primrec₂_natBox.comp hk hbHom
  have hboxBase : Primrec (fun r : RawLin => natBox r.2.length
      (max (r.1.getD p 0) (r.1.getD q 0) +
        r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2)) :=
    primrec₂_natBox.comp hk hbBase
  have hhomCands : Primrec (fun r : RawLin => (natBox r.2.length
      (r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2)).filter fun cs =>
      decide (evalCoord cs r.2 p = evalCoord cs r.2 q)) := by
    have hrel : PrimrecRel (fun (cs : List ℕ) (r : RawLin) =>
        evalCoord cs r.2 p = evalCoord cs r.2 q) :=
      PrimrecRel.comp Primrec.eq
        ((primrec_evalCoord p).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        ((primrec_evalCoord q).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    exact (PrimrecRel.listFilter hrel).comp hboxHom Primrec.id
  have hbaseCands : Primrec (fun r : RawLin => (natBox r.2.length
      (max (r.1.getD p 0) (r.1.getD q 0) +
        r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2)).filter fun cs =>
      decide (r.1.getD p 0 + evalCoord cs r.2 p = r.1.getD q 0 + evalCoord cs r.2 q)) := by
    have hrel : PrimrecRel (fun (cs : List ℕ) (r : RawLin) =>
        r.1.getD p 0 + evalCoord cs r.2 p = r.1.getD q 0 + evalCoord cs r.2 q) :=
      PrimrecRel.comp Primrec.eq
        (Primrec.nat_add.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd)
            (Primrec.const p))
          ((primrec_evalCoord p).comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_add.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd)
            (Primrec.const q))
          ((primrec_evalCoord q).comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    exact (PrimrecRel.listFilter hrel).comp hboxBase Primrec.id
  have hhomVecs : Primrec (fun r : RawLin =>
      ((natBox r.2.length
        (r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2)).filter fun cs =>
        decide (evalCoord cs r.2 p = evalCoord cs r.2 q)).map fun cs =>
        rawVecLinComb d cs r.2) :=
    Primrec.list_map hhomCands ((primrec₂_rawVecLinComb d).comp Primrec.snd
      (Primrec.snd.comp Primrec.fst))
  refine Primrec.list_map hbaseCands ?_
  have hbaseVec : Primrec (fun x : RawLin × List ℕ =>
      rawVecAdd d x.1.1 (rawVecLinComb d x.2 x.1.2)) :=
    (primrec₂_rawVecAdd d).comp (Primrec.fst.comp Primrec.fst)
      ((primrec₂_rawVecLinComb d).comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact hbaseVec.pair (hhomVecs.comp Primrec.fst)

private def homCandsList (p q : ℕ) (ps : List RawVec) : List (List ℕ) :=
  (natBox ps.length (ps.length * maxEntryBound p q ps * maxEntryBound p q ps)).filter fun cs =>
    decide (evalCoord cs ps p = evalCoord cs ps q)

private def baseCandsList (p q : ℕ) (r : RawLin) : List (List ℕ) :=
  let bBase := max (r.1.getD p 0) (r.1.getD q 0) +
    r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2
  (natBox r.2.length bBase).filter fun cs =>
    decide (r.1.getD p 0 + evalCoord cs r.2 p = r.1.getD q 0 + evalCoord cs r.2 q)

private lemma rawLinFilterEq_eq (d p q : ℕ) (r : RawLin) :
    rawLinFilterEq d p q r = (baseCandsList p q r).map fun cs =>
      (rawVecAdd d r.1 (rawVecLinComb d cs r.2),
        (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2) := rfl

private lemma mem_homCandsList_eq {p q : ℕ} {ps : List RawVec} {cs : List ℕ}
    (h : cs ∈ homCandsList p q ps) : evalCoord cs ps p = evalCoord cs ps q := by
  simp only [homCandsList, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

private lemma eval_rawLinToRep_comb (d : ℕ) (b : RawVec) (ps : List RawVec)
    (a : Fin (rawLinToRep d (b, ps)).periods.length → ℕ) (t : Fin d) :
    ((rawLinToRep d (b, ps)).base +
        ∑ m, a m • (rawLinToRep d (b, ps)).periods[m]) t =
      b.getD t.1 0 + ∑ m : Fin ps.length,
        a (m.cast (by simp [rawLinToRep])) * ps[m].getD t.1 0 := by
  have hlen : (rawLinToRep d (b, ps)).periods.length = ps.length := by simp [rawLinToRep]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_equiv (finCongr hlen) (by simp) fun m _ => ?_
  have hm : m.1 < ps.length := by simpa [rawLinToRep] using m.2
  have hget : (rawLinToRep d (b, ps)).periods[m] t = ps[m.1].getD t.1 0 := by
    change ((ps.map (rawVecToFun d))[m.1]'(by simpa)) t = _
    rw [List.getElem_map]; rfl
  rw [hget]
  rfl

private lemma rawLinFilterEq_base_bound_side {p q : ℕ} {r : RawLin} {f : Fin r.2.length → ℕ}
    (hfEq : r.1.getD p 0 + ∑ i : Fin r.2.length, f i * r.2[i].getD p 0 =
      r.1.getD q 0 + ∑ i : Fin r.2.length, f i * r.2[i].getD q 0)
    (hzero : ∀ i : Fin r.2.length, r.2[i].getD p 0 = r.2[i].getD q 0 → f i = 0)
    (hsmall : ∀ i : Fin r.2.length, r.2[i].getD q 0 < r.2[i].getD p 0 →
      f i < maxEntryBound p q r.2)
    (i : Fin r.2.length) :
    f i ≤ r.1.getD p 0 + r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 := by
  have hsum_diff : r.1.getD p 0 + ∑ j : Fin r.2.length, f j * (r.2[j].getD p 0 - r.2[j].getD q 0) =
      r.1.getD q 0 + ∑ j : Fin r.2.length, f j * (r.2[j].getD q 0 - r.2[j].getD p 0) := by
    have h1 : ∀ j : Fin r.2.length,
        f j * r.2[j].getD p 0 + f j * (r.2[j].getD q 0 - r.2[j].getD p 0) =
        f j * r.2[j].getD q 0 + f j * (r.2[j].getD p 0 - r.2[j].getD q 0) := by
      intro j
      by_cases hle : r.2[j].getD p 0 ≤ r.2[j].getD q 0
      · rw [Nat.sub_eq_zero_of_le hle, mul_zero, add_zero, ← mul_add, Nat.add_sub_cancel' hle]
      · push Not at hle
        rw [Nat.sub_eq_zero_of_le (le_of_lt hle), mul_zero, add_zero, ← mul_add,
          Nat.add_sub_cancel' (le_of_lt hle)]
    have hsum : ∑ j : Fin r.2.length,
          (f j * r.2[j].getD p 0 + f j * (r.2[j].getD q 0 - r.2[j].getD p 0)) =
        ∑ j : Fin r.2.length,
          (f j * r.2[j].getD q 0 + f j * (r.2[j].getD p 0 - r.2[j].getD q 0)) :=
      Finset.sum_congr rfl fun j _ => h1 j
    simp only [Finset.sum_add_distrib] at hsum
    omega
  have hsum_pos_le : ∑ j : Fin r.2.length, f j * (r.2[j].getD p 0 - r.2[j].getD q 0) ≤
      r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 := by
    have hterm : ∀ j : Fin r.2.length,
        f j * (r.2[j].getD p 0 - r.2[j].getD q 0) ≤
          maxEntryBound p q r.2 * maxEntryBound p q r.2 := fun j => by
      by_cases hgt : r.2[j].getD q 0 < r.2[j].getD p 0
      · have hfj := hsmall j hgt
        have hlt := (lt_maxEntryBound (p := p) (q := q) (List.getElem_mem j.2)).1
        exact Nat.mul_le_mul (le_of_lt hfj) (Nat.le_trans (Nat.sub_le _ _) (le_of_lt hlt))
      · rw [Nat.sub_eq_zero_of_le (not_lt.mp hgt), mul_zero]; exact Nat.zero_le _
    calc ∑ j : Fin r.2.length, f j * (r.2[j].getD p 0 - r.2[j].getD q 0)
        ≤ ∑ _j : Fin r.2.length, maxEntryBound p q r.2 * maxEntryBound p q r.2 :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = r.2.length * (maxEntryBound p q r.2 * maxEntryBound p q r.2) := by simp
      _ = r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 := (mul_assoc _ _ _).symm
  by_cases h1 : r.2[i].getD q 0 < r.2[i].getD p 0
  · have hM_le : maxEntryBound p q r.2 ≤
        r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h0 => by have := i.2; omega))
        (Nat.le_mul_of_pos_right _ (by simp [maxEntryBound]))
    exact le_trans (le_of_lt (hsmall i h1)) (le_trans hM_le (Nat.le_add_left _ _))
  · by_cases h2 : r.2[i].getD p 0 < r.2[i].getD q 0
    · have hle_term : f i ≤ f i * (r.2[i].getD q 0 - r.2[i].getD p 0) :=
        Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h2)
      have hle_sum : f i * (r.2[i].getD q 0 - r.2[i].getD p 0) ≤
          ∑ j : Fin r.2.length, f j * (r.2[j].getD q 0 - r.2[j].getD p 0) :=
        Finset.single_le_sum
          (f := fun j : Fin r.2.length => f j * (r.2[j].getD q 0 - r.2[j].getD p 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hle_rhs : ∑ j : Fin r.2.length, f j * (r.2[j].getD q 0 - r.2[j].getD p 0) ≤
          r.1.getD p 0 + ∑ j : Fin r.2.length, f j * (r.2[j].getD p 0 - r.2[j].getD q 0) :=
        le_trans (Nat.le_add_left _ _) (le_of_eq hsum_diff.symm)
      exact le_trans hle_term
        (le_trans hle_sum (le_trans hle_rhs (Nat.add_le_add_left hsum_pos_le _)))
    · rw [hzero i (by omega)]; exact Nat.zero_le _

private lemma maxEntryBound_comm (p q : ℕ) (ps : List RawVec) :
    maxEntryBound p q ps = maxEntryBound q p ps := by
  unfold maxEntryBound
  congr 1
  have h : ∀ (l : List RawVec) (init : ℕ),
      l.foldl (fun m u => max m (max (u.getD p 0) (u.getD q 0))) init =
      l.foldl (fun m u => max m (max (u.getD q 0) (u.getD p 0))) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih => intro init; simp only [List.foldl_cons, max_comm (a.getD p 0)]; exact ih _
  exact h ps 0

private lemma rawLinFilterEq_decomp (p q : ℕ) (r : RawLin) :
    ∀ (S : ℕ) (f : Fin r.2.length → ℕ), ∑ i, f i ≤ S →
      r.1.getD p 0 + ∑ i : Fin r.2.length, f i * r.2[i].getD p 0 =
        r.1.getD q 0 + ∑ i : Fin r.2.length, f i * r.2[i].getD q 0 →
      ∃ (cs₀ : List ℕ) (a : Fin (homCandsList p q r.2).length → ℕ),
        cs₀ ∈ baseCandsList p q r ∧
        ∀ i : Fin r.2.length, f i = cs₀.getD i.1 0 +
          ∑ m : Fin (homCandsList p q r.2).length, a m * (homCandsList p q r.2)[m].getD i.1 0 := by
  classical
  have hgetD_ofFn : ∀ (f : Fin r.2.length → ℕ) (i : Fin r.2.length),
      (List.ofFn f).getD i.1 0 = f i := fun f i => by
    simp [List.getD_eq_getElem?_getD, i.2]
  have heval_ofFn : ∀ (f : Fin r.2.length → ℕ) (t : ℕ),
      evalCoord (List.ofFn f) r.2 t = ∑ i : Fin r.2.length, f i * r.2[i].getD t 0 := fun f t => by
    rw [evalCoord_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hgetD_ofFn]
  have hmem_box_ofFn : ∀ (f : Fin r.2.length → ℕ) (B : ℕ),
      (∀ i, f i ≤ B) → List.ofFn f ∈ natBox r.2.length B :=
    fun f B hB => mem_natBox.mpr ⟨by simp, fun x hx => by
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hB i⟩
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ihS =>
    intro f hfS hfEq
    by_cases hA : ∃ i : Fin r.2.length, r.2[i].getD p 0 = r.2[i].getD q 0 ∧ 1 ≤ f i
    · rcases hA with ⟨i₀, hi_eq, hi_pos⟩
      let hvec : Fin r.2.length → ℕ := fun i => if i = i₀ then 1 else 0
      let f' : Fin r.2.length → ℕ := fun i => f i - hvec i
      have hM_pos : 1 ≤ maxEntryBound p q r.2 := by simp [maxEntryBound]
      have hk_pos : 1 ≤ r.2.length := Nat.pos_of_ne_zero (fun h0 => by have := i₀.2; omega)
      have hbHom_ge1 : 1 ≤ r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 :=
        Nat.mul_pos (Nat.mul_pos hk_pos hM_pos) hM_pos
      have hh_mem : List.ofFn hvec ∈ homCandsList p q r.2 := by
        simp only [homCandsList, List.mem_filter, decide_eq_true_eq]
        refine ⟨hmem_box_ofFn hvec _ fun i => by dsimp only [hvec]; split_ifs <;> omega, ?_⟩
        rw [heval_ofFn, heval_ofFn]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [hvec]; split_ifs with h
        · subst h; rw [hi_eq]
        · simp
      rcases List.mem_iff_getElem.mp hh_mem with ⟨m₀, hm₀, hcm₀⟩
      have hf'_sum : ∑ i, f' i < ∑ i, f i := by
        refine Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨i₀, Finset.mem_univ _, ?_⟩
        dsimp only [f', hvec]; simp; omega
      have hf'_eq : r.1.getD p 0 + ∑ i : Fin r.2.length, f' i * r.2[i].getD p 0 =
          r.1.getD q 0 + ∑ i : Fin r.2.length, f' i * r.2[i].getD q 0 := by
        have hsplit : ∀ t, ∑ i : Fin r.2.length, f i * r.2[i].getD t 0 =
            (∑ i : Fin r.2.length, f' i * r.2[i].getD t 0) + r.2[i₀].getD t 0 := by
          intro t
          have hpt : ∀ i : Fin r.2.length, f i * r.2[i].getD t 0 =
              f' i * r.2[i].getD t 0 + hvec i * r.2[i].getD t 0 := fun i => by
            dsimp only [f', hvec]; split_ifs with h
            · subst h; rw [← Nat.add_mul, Nat.sub_add_cancel hi_pos]
            · simp
          simp_rw [hpt]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i₀]
          · simp [hvec]
          · intro i _ hi; simp [hvec, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hp_s := hsplit p; have hq_s := hsplit q
        omega
      obtain ⟨cs₀, a, hcs₀, ha⟩ := ihS (∑ i, f' i) (by omega) f' le_rfl hf'_eq
      let m₀' : Fin (homCandsList p q r.2).length := ⟨m₀, hm₀⟩
      refine ⟨cs₀, fun m => a m + if m = m₀' then 1 else 0, hcs₀, fun i => ?_⟩
      have hsum_add : ∑ m : Fin (homCandsList p q r.2).length,
            (a m + if m = m₀' then 1 else 0) * (homCandsList p q r.2)[m].getD i.1 0 =
          (∑ m : Fin (homCandsList p q r.2).length, a m * (homCandsList p q r.2)[m].getD i.1 0) +
            (homCandsList p q r.2)[m₀].getD i.1 0 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single m₀']
        · simp [m₀']
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_add, ← add_assoc, ← ha i, hcm₀, hgetD_ofFn]
      dsimp only [f', hvec]; split_ifs with h
      · subst h; omega
      · omega
    by_cases hB :
        (∃ i : Fin r.2.length, r.2[i].getD q 0 < r.2[i].getD p 0 ∧ maxEntryBound p q r.2 ≤ f i) ∧
        (∃ j : Fin r.2.length, r.2[j].getD p 0 < r.2[j].getD q 0 ∧ maxEntryBound p q r.2 ≤ f j)
    · rcases hB with ⟨⟨i₀, hi_gt, hi_ge⟩, ⟨j₀, hj_gt, hj_ge⟩⟩
      have hij_ne : i₀ ≠ j₀ := fun h => by subst h; omega
      let δi := r.2[i₀].getD p 0 - r.2[i₀].getD q 0
      let δj := r.2[j₀].getD q 0 - r.2[j₀].getD p 0
      have hlt_i : r.2[i₀].getD p 0 < maxEntryBound p q r.2 ∧
          r.2[i₀].getD q 0 < maxEntryBound p q r.2 :=
        lt_maxEntryBound (p := p) (q := q) (List.getElem_mem i₀.2)
      have hlt_j : r.2[j₀].getD p 0 < maxEntryBound p q r.2 ∧
          r.2[j₀].getD q 0 < maxEntryBound p q r.2 :=
        lt_maxEntryBound (p := p) (q := q) (List.getElem_mem j₀.2)
      have hδi_lt : δi < maxEntryBound p q r.2 := by dsimp only [δi]; omega
      have hδj_lt : δj < maxEntryBound p q r.2 := by dsimp only [δj]; omega
      have hδi_pos : 1 ≤ δi := by dsimp only [δi]; omega
      have hδj_pos : 1 ≤ δj := by dsimp only [δj]; omega
      let hvec : Fin r.2.length → ℕ := fun i =>
        if i = i₀ then δj else if i = j₀ then δi else 0
      let f' : Fin r.2.length → ℕ := fun i => f i - hvec i
      have hM_le_bHom :
          maxEntryBound p q r.2 ≤ r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 := by
        have hk_pos : 1 ≤ r.2.length := Nat.pos_of_ne_zero (fun h0 => by have := i₀.2; omega)
        have hM_pos : 1 ≤ maxEntryBound p q r.2 := by simp [maxEntryBound]
        exact le_trans (Nat.le_mul_of_pos_left _ hk_pos) (Nat.le_mul_of_pos_right _ hM_pos)
      have hbal : ∑ i : Fin r.2.length, hvec i * r.2[i].getD p 0 =
          ∑ i : Fin r.2.length, hvec i * r.2[i].getD q 0 := by
        have hsum_h : ∀ t, ∑ i : Fin r.2.length, hvec i * r.2[i].getD t 0 =
            δj * r.2[i₀].getD t 0 + δi * r.2[j₀].getD t 0 := by
          intro t
          rw [Finset.sum_eq_add i₀ j₀ hij_ne]
          · simp [hvec, hij_ne.symm]
          · intro i _ ⟨hi1, hi2⟩; simp [hvec, hi1, hi2]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_h p, hsum_h q]
        have h1 : r.2[i₀].getD p 0 = r.2[i₀].getD q 0 + δi := by dsimp only [δi]; omega
        have h2 : r.2[j₀].getD q 0 = r.2[j₀].getD p 0 + δj := by dsimp only [δj]; omega
        rw [h1, h2]; ring
      have hh_mem : List.ofFn hvec ∈ homCandsList p q r.2 := by
        simp only [homCandsList, List.mem_filter, decide_eq_true_eq]
        refine ⟨hmem_box_ofFn hvec _ fun i => by dsimp only [hvec]; split_ifs <;> omega, ?_⟩
        rw [heval_ofFn, heval_ofFn]; exact hbal
      rcases List.mem_iff_getElem.mp hh_mem with ⟨m₀, hm₀, hcm₀⟩
      have hf'_sum : ∑ i, f' i < ∑ i, f i := by
        refine Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨i₀, Finset.mem_univ _, ?_⟩
        dsimp only [f', hvec]; simp; omega
      have hf'_eq : r.1.getD p 0 + ∑ i : Fin r.2.length, f' i * r.2[i].getD p 0 =
          r.1.getD q 0 + ∑ i : Fin r.2.length, f' i * r.2[i].getD q 0 := by
        have hsplit : ∀ t, ∑ i : Fin r.2.length, f i * r.2[i].getD t 0 =
            (∑ i : Fin r.2.length, f' i * r.2[i].getD t 0) +
              (∑ i : Fin r.2.length, hvec i * r.2[i].getD t 0) := by
          intro t
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : hvec i ≤ f i := by
            dsimp only [hvec]; split_ifs with h1 h2
            · subst h1; omega
            · subst h2; omega
            · exact Nat.zero_le _
          rw [← Nat.add_mul, Nat.sub_add_cancel hle]
        have hp_s := hsplit p; have hq_s := hsplit q
        omega
      obtain ⟨cs₀, a, hcs₀, ha⟩ := ihS (∑ i, f' i) (by omega) f' le_rfl hf'_eq
      let m₀' : Fin (homCandsList p q r.2).length := ⟨m₀, hm₀⟩
      refine ⟨cs₀, fun m => a m + if m = m₀' then 1 else 0, hcs₀, fun i => ?_⟩
      have hsum_add : ∑ m : Fin (homCandsList p q r.2).length,
            (a m + if m = m₀' then 1 else 0) * (homCandsList p q r.2)[m].getD i.1 0 =
          (∑ m : Fin (homCandsList p q r.2).length, a m * (homCandsList p q r.2)[m].getD i.1 0) +
            (homCandsList p q r.2)[m₀].getD i.1 0 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single m₀']
        · simp [m₀']
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_add, ← add_assoc, ← ha i, hcm₀, hgetD_ofFn]
      dsimp only [f', hvec]; split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · omega
    have hzero_eq : ∀ i : Fin r.2.length, r.2[i].getD p 0 = r.2[i].getD q 0 → f i = 0 := by
      intro i hi; by_contra hne; exact hA ⟨i, hi, Nat.pos_of_ne_zero hne⟩
    have hf_le_bBase : ∀ i : Fin r.2.length, f i ≤ max (r.1.getD p 0) (r.1.getD q 0) +
        r.2.length * maxEntryBound p q r.2 * maxEntryBound p q r.2 := by
      have hnotB :
          (∀ i : Fin r.2.length, r.2[i].getD q 0 < r.2[i].getD p 0 →
            f i < maxEntryBound p q r.2) ∨
          (∀ j : Fin r.2.length, r.2[j].getD p 0 < r.2[j].getD q 0 →
            f j < maxEntryBound p q r.2) := by
        by_contra h; push Not at h; exact hB h
      rcases hnotB with hpos_small | hneg_small
      · exact fun i => le_trans (rawLinFilterEq_base_bound_side hfEq hzero_eq hpos_small i)
          (Nat.add_le_add_right (le_max_left _ _) _)
      · intro i
        have hzero' : ∀ j : Fin r.2.length, r.2[j].getD q 0 = r.2[j].getD p 0 → f j = 0 :=
          fun j hj => hzero_eq j hj.symm
        have hsmall' : ∀ j : Fin r.2.length, r.2[j].getD p 0 < r.2[j].getD q 0 →
            f j < maxEntryBound q p r.2 := by
          rw [maxEntryBound_comm q p]; exact hneg_small
        have hle := rawLinFilterEq_base_bound_side hfEq.symm hzero' hsmall' i
        rw [maxEntryBound_comm q p] at hle
        exact le_trans hle (Nat.add_le_add_right (le_max_right _ _) _)
    refine ⟨List.ofFn f, 0, ?_, fun i => by simp⟩
    simp only [baseCandsList, List.mem_filter, decide_eq_true_eq]
    exact ⟨hmem_box_ofFn f _ hf_le_bBase, by rw [heval_ofFn, heval_ofFn]; exact hfEq⟩

theorem eval_rawLinFilterEq {d p q : ℕ} (hp : p < d) (hq : q < d) (r : RawLin) :
    SemilinearRep.eval (rawSLToRep d (rawLinFilterEq d p q r)) =
      (rawLinToRep d r).eval ∩ { v : Fin d → ℕ | v ⟨p, hp⟩ = v ⟨q, hq⟩ } := by
  classical
  have hcomb_coord : ∀ (cs : List ℕ) (t : Fin d),
      (rawVecLinComb d cs r.2).getD t.1 0 = evalCoord cs r.2 t.1 := fun cs t => by
    have h := congrFun (rawVecToFun_linComb d cs r.2) t
    rw [evalCoord_eq_sum]
    simpa [rawVecToFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hadd_getD : ∀ (u v : RawVec) (t : Fin d),
      (rawVecAdd d u v).getD t.1 0 = u.getD t.1 0 + v.getD t.1 0 := fun u v t => by
    simpa [rawVecToFun] using congrFun (rawVecToFun_add d u v) t
  have hlen_hom : ∀ cs₀ : List ℕ,
      (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
        (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).periods.length =
      (homCandsList p q r.2).length := fun cs₀ => by simp [rawLinToRep]
  have hlin_eval : ∀ (cs₀ : List ℕ)
      (a : Fin (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
        (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).periods.length → ℕ)
      (t : Fin d),
      ((rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
          (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).base +
          ∑ m, a m • (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
            (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).periods[m]) t =
        r.1.getD t.1 0 + evalCoord cs₀ r.2 t.1 +
          ∑ m : Fin (homCandsList p q r.2).length,
            a (m.cast (hlen_hom cs₀).symm) * evalCoord (homCandsList p q r.2)[m] r.2 t.1 := by
    intro cs₀ a t
    rw [eval_rawLinToRep_comb, hadd_getD, hcomb_coord]
    congr 1
    have hlen : ((homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2).length =
        (homCandsList p q r.2).length := by simp
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun m _ => ?_
    have hget : ((homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)[m].getD t.1 0 =
        evalCoord (homCandsList p q r.2)[m.cast hlen] r.2 t.1 := by
      simp only [Fin.getElem_fin, List.getElem_map]
      exact hcomb_coord _ t
    rw [hget]
    simp
  rw [rawLinFilterEq_eq]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, SemilinearRep.mem_eval, rawSLToRep, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨cs₀, hcs₀, rfl⟩, rfl⟩, hv⟩
    rcases LinearRep.mem_eval.mp hv with ⟨a, rfl⟩
    have hbase_eq : r.1.getD p 0 + evalCoord cs₀ r.2 p = r.1.getD q 0 + evalCoord cs₀ r.2 q := by
      simp only [baseCandsList, List.mem_filter, decide_eq_true_eq] at hcs₀
      exact hcs₀.2
    let coeff : Fin r.2.length → ℕ := fun i =>
      cs₀.getD i.1 0 + ∑ m : Fin (homCandsList p q r.2).length,
        a (m.cast (hlen_hom cs₀).symm) * (homCandsList p q r.2)[m].getD i.1 0
    have hv_eq : (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
          (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).base +
        ∑ m, a m • (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
          (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2)).periods[m] =
        (rawLinToRep d r).base + ∑ i : Fin (rawLinToRep d r).periods.length,
          coeff (i.cast (by simp [rawLinToRep])) • (rawLinToRep d r).periods[i] := by
      funext t
      rw [hlin_eval cs₀ a t, eval_rawLinToRep_comb, evalCoord_eq_sum, add_assoc]
      congr 1
      have hswap : ∑ m : Fin (homCandsList p q r.2).length,
            a (m.cast (hlen_hom cs₀).symm) * evalCoord (homCandsList p q r.2)[m] r.2 t.1 =
          ∑ i : Fin r.2.length, (∑ m : Fin (homCandsList p q r.2).length,
            a (m.cast (hlen_hom cs₀).symm) * (homCandsList p q r.2)[m].getD i.1 0) *
              r.2[i].getD t.1 0 := by
        simp_rw [evalCoord_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coeff, add_mul]
    refine ⟨LinearRep.mem_eval.mpr ⟨fun i => coeff (i.cast (by simp [rawLinToRep])), hv_eq⟩, ?_⟩
    rw [hlin_eval cs₀ a ⟨p, hp⟩, hlin_eval cs₀ a ⟨q, hq⟩]
    change (r.1.getD p 0 + evalCoord cs₀ r.2 p) + _ = (r.1.getD q 0 + evalCoord cs₀ r.2 q) + _
    rw [hbase_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact mem_homCandsList_eq (List.getElem_mem m.2)
  · rintro ⟨hv, heq⟩
    rcases LinearRep.mem_eval.mp hv with ⟨c, rfl⟩
    let f₀ : Fin r.2.length → ℕ := fun i => c (i.cast (by simp [rawLinToRep]))
    have hc_eq : r.1.getD p 0 + ∑ i : Fin r.2.length, f₀ i * r.2[i].getD p 0 =
        r.1.getD q 0 + ∑ i : Fin r.2.length, f₀ i * r.2[i].getD q 0 := by
      have hp' := eval_rawLinToRep_comb d r.1 r.2 c ⟨p, hp⟩
      have hq' := eval_rawLinToRep_comb d r.1 r.2 c ⟨q, hq⟩
      rw [← hp', ← hq']; exact heq
    obtain ⟨cs₀, a, hcs₀, ha⟩ := rawLinFilterEq_decomp p q r (∑ i, f₀ i) f₀ le_rfl hc_eq
    refine ⟨rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d cs₀ r.2),
        (homCandsList p q r.2).map fun hcs => rawVecLinComb d hcs r.2),
      ⟨_, ⟨cs₀, hcs₀, rfl⟩, rfl⟩,
      LinearRep.mem_eval.mpr ⟨fun m => a (m.cast (hlen_hom cs₀)), ?_⟩⟩
    funext t
    rw [hlin_eval cs₀ _ t, eval_rawLinToRep_comb, evalCoord_eq_sum, add_assoc]
    congr 1
    have hswap : ∑ m : Fin (homCandsList p q r.2).length,
          a m * evalCoord (homCandsList p q r.2)[m] r.2 t.1 =
        ∑ i : Fin r.2.length, (∑ m : Fin (homCandsList p q r.2).length,
          a m * (homCandsList p q r.2)[m].getD i.1 0) * r.2[i].getD t.1 0 := by
      simp_rw [evalCoord_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hcast_id : ∀ m : Fin (homCandsList p q r.2).length,
        a ((m.cast (hlen_hom cs₀).symm).cast (hlen_hom cs₀)) = a m := fun m => by congr 1
    simp_rw [hcast_id, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← ha i]

/-- Filter a `RawSL` by a finite list of coordinate equalities `x p = x q`. -/
def rawSLFilterEqPairs (d : ℕ) (pairs : List (ℕ × ℕ)) (rs : RawSL) : RawSL :=
  pairs.foldl (fun acc pq => acc.flatMap (rawLinFilterEq d pq.1 pq.2)) rs

theorem primrec_rawSLFilterEqPairs (d : ℕ) (pairs : List (ℕ × ℕ)) :
    Primrec (rawSLFilterEqPairs d pairs) := by
  induction pairs with
  | nil => exact Primrec.id.of_eq fun _ => rfl
  | cons pq rest ih =>
    have hstep : Primrec (fun rs : RawSL => rs.flatMap (rawLinFilterEq d pq.1 pq.2)) :=
      Primrec.list_flatMap Primrec.id ((primrec_rawLinFilterEq d pq.1 pq.2).comp Primrec.snd)
    have hEq : rawSLFilterEqPairs d (pq :: rest) =
        fun rs => rawSLFilterEqPairs d rest (rs.flatMap (rawLinFilterEq d pq.1 pq.2)) := rfl
    rw [hEq]
    exact ih.comp hstep

theorem eval_rawSLFilterEqPairs {d : ℕ} (pairs : List (ℕ × ℕ))
    (hpairs : ∀ pq ∈ pairs, pq.1 < d ∧ pq.2 < d) (rs : RawSL) :
    SemilinearRep.eval (rawSLToRep d (rawSLFilterEqPairs d pairs rs)) =
      SemilinearRep.eval (rawSLToRep d rs) ∩
        { v : Fin d → ℕ | ∀ pq ∈ pairs, ∀ (h1 : pq.1 < d) (h2 : pq.2 < d),
          v ⟨pq.1, h1⟩ = v ⟨pq.2, h2⟩ } := by
  induction pairs generalizing rs with
  | nil =>
    ext v; simp [rawSLFilterEqPairs]
  | cons pq rest ih =>
    have hpq := hpairs pq List.mem_cons_self
    have hrest : ∀ pq' ∈ rest, pq'.1 < d ∧ pq'.2 < d := fun pq' h =>
      hpairs pq' (List.mem_cons_of_mem _ h)
    change SemilinearRep.eval (rawSLToRep d
        (rawSLFilterEqPairs d rest (rs.flatMap (rawLinFilterEq d pq.1 pq.2)))) = _
    rw [ih hrest]
    have hflat : SemilinearRep.eval (rawSLToRep d (rs.flatMap (rawLinFilterEq d pq.1 pq.2))) =
        SemilinearRep.eval (rawSLToRep d rs) ∩
          { v : Fin d → ℕ | v ⟨pq.1, hpq.1⟩ = v ⟨pq.2, hpq.2⟩ } := by
      have h1 : rawSLToRep d (rs.flatMap (rawLinFilterEq d pq.1 pq.2)) =
          rs.flatMap fun r => rawSLToRep d (rawLinFilterEq d pq.1 pq.2 r) := by
        simp [rawSLToRep, List.map_flatMap]
      rw [h1, SemilinearRep.eval_flatMap]
      ext v
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, hv⟩
        rw [eval_rawLinFilterEq hpq.1 hpq.2] at hv
        exact ⟨SemilinearRep.mem_eval.mpr ⟨rawLinToRep d r, List.mem_map.mpr ⟨r, hr, rfl⟩, hv.1⟩,
          hv.2⟩
      · rintro ⟨hv, heq⟩
        rcases SemilinearRep.mem_eval.mp hv with ⟨_, hr', hvr⟩
        rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
        refine ⟨r, hr, ?_⟩
        rw [eval_rawLinFilterEq hpq.1 hpq.2]
        exact ⟨hvr, heq⟩
    rw [hflat]
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro ⟨⟨hv, heq0⟩, hrest_eq⟩
      refine ⟨hv, fun pq' hpq' h1 h2 => ?_⟩
      rcases hpq' with rfl | hmem
      · exact heq0
      · exact hrest_eq pq' hmem h1 h2
    · rintro ⟨hv, hall⟩
      exact ⟨⟨hv, hall pq (Or.inl rfl) hpq.1 hpq.2⟩,
        fun pq' hmem h1 h2 => hall pq' (Or.inr hmem) h1 h2⟩

/-! ### Floyd–Warshall Kleene Star on `RawSL` Matrices -/

/-- One Floyd–Warshall relaxation step over intermediate state `k` on an `n × n` `RawSL` matrix
stored as a flat list of length `n * n`. -/
def fwStepRawSL (d n k : ℕ) (mat : List RawSL) : List RawSL :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      mat.getD (i * n + j) [] ++
        rawSLAdd d (mat.getD (i * n + k) [])
          (rawSLAdd d (rawSLClosure d (mat.getD (k * n + k) [])) (mat.getD (k * n + j) []))

/-- Initial matrix `M_0[i, j] = (if i = j then [(0, [])] else []) ++ mat[i, j]`. -/
def fwInitRawSL (d n : ℕ) (mat : List RawSL) : List RawSL :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      (if i = j then [(rawVecZero d, [])] else []) ++ mat.getD (i * n + j) []

/-- Iterate `fwStepRawSL` for `k = 0, ..., m - 1`. -/
def fwIterRawSL (d n : ℕ) : ℕ → List RawSL → List RawSL
  | 0, mat => fwInitRawSL d n mat
  | m + 1, mat => fwStepRawSL d n m (fwIterRawSL d n m mat)

/-- Floyd–Warshall Kleene star of an `n × n` `RawSL` matrix. -/
def kleeneStarRawSL (d n : ℕ) (mat : List RawSL) : List RawSL :=
  fwIterRawSL d n n mat

theorem primrec_fwStepRawSL (d : ℕ) :
    Primrec (fun p : (ℕ × ℕ) × List RawSL => fwStepRawSL d p.1.1 p.1.2 p.2) := by
  unfold fwStepRawSL
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  refine Primrec.list_map (Primrec.list_range.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  have hn : Primrec (fun q : (((ℕ × ℕ) × List RawSL) × ℕ) × ℕ => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hk : Primrec (fun q : (((ℕ × ℕ) × List RawSL) × ℕ) × ℕ => q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hmat : Primrec (fun q : (((ℕ × ℕ) × List RawSL) × ℕ) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun q : (((ℕ × ℕ) × List RawSL) × ℕ) × ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun q : (((ℕ × ℕ) × List RawSL) × ℕ) × ℕ => q.2) := Primrec.snd
  have hij := (Primrec.list_getD ([] : RawSL)).comp hmat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hj)
  have hik := (Primrec.list_getD ([] : RawSL)).comp hmat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hk)
  have hkk := (Primrec.list_getD ([] : RawSL)).comp hmat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hn) hk)
  have hkj := (Primrec.list_getD ([] : RawSL)).comp hmat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hn) hj)
  exact Primrec.list_append.comp hij
    ((primrec₂_rawSLAdd d).comp hik
      ((primrec₂_rawSLAdd d).comp ((primrec_rawSLClosure d).comp hkk) hkj))

theorem primrec_fwInitRawSL (d : ℕ) :
    Primrec₂ (fwInitRawSL d) := by
  unfold fwInitRawSL
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
  have hn : Primrec (fun q : ((ℕ × List RawSL) × ℕ) × ℕ => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hmat : Primrec (fun q : ((ℕ × List RawSL) × ℕ) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun q : ((ℕ × List RawSL) × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun q : ((ℕ × List RawSL) × ℕ) × ℕ => q.2) := Primrec.snd
  have hdiag : Primrec (fun q : ((ℕ × List RawSL) × ℕ) × ℕ =>
      if q.1.2 = q.2 then [(rawVecZero d, ([] : List RawVec))] else ([] : RawSL)) :=
    Primrec.ite (PrimrecRel.comp Primrec.eq hi hj)
      (Primrec.const [(rawVecZero d, ([] : List RawVec))]) (Primrec.const ([] : RawSL))
  have hij := (Primrec.list_getD ([] : RawSL)).comp hmat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hj)
  exact Primrec.list_append.comp hdiag hij

theorem primrec₂_kleeneStarRawSL (d : ℕ) : Primrec₂ (kleeneStarRawSL d) := by
  have hiter : Primrec (fun p : (ℕ × List RawSL) × ℕ => fwIterRawSL d p.1.1 p.2 p.1.2) := by
    have hrec : Primrec (fun p : (ℕ × List RawSL) × ℕ =>
        p.2.rec (motive := fun _ => List RawSL) (fwInitRawSL d p.1.1 p.1.2)
          (fun y IH => fwStepRawSL d p.1.1 y IH)) :=
      Primrec.nat_rec (f := fun a : ℕ × List RawSL => fwInitRawSL d a.1 a.2)
        (g := fun a (p : ℕ × List RawSL) => fwStepRawSL d a.1 p.1 p.2)
        (primrec_fwInitRawSL d)
        ((primrec_fwStepRawSL d).comp
          (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.snd.comp Primrec.snd)))
    refine hrec.of_eq fun ⟨⟨n, mat⟩, m⟩ => ?_
    induction m with
    | zero => rfl
    | succ m ih => simp only [fwIterRawSL]; exact congrArg (fwStepRawSL d n m) ih
  exact hiter.comp (Primrec.id.pair Primrec.fst)

theorem getD_rect_flatMap {α : Type*} (m d : ℕ) (f : ℕ → ℕ → α) (defv : α)
    {i j : ℕ} (hi : i < m) (hj : j < d) :
    ((List.range m).flatMap fun q => (List.range d).map fun a => f q a).getD (i * d + j) defv =
      f i j := by
  induction m generalizing f i with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hj]), List.getElem?_map,
        List.getElem?_range hj]; rfl
    | succ i =>
      have hidx : (i + 1) * d + j = d + (i * d + j) := by ring
      rw [hidx, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left]
      simpa [Function.comp_def, List.getD_eq_getElem?_getD] using
        ih (fun q a => f (q + 1) a) (by omega)

theorem fwInitRawSL_getD {d n i j : ℕ} (hi : i < n) (hj : j < n) (mat : List RawSL) :
    (fwInitRawSL d n mat).getD (i * n + j) [] =
      (if i = j then [(rawVecZero d, [])] else []) ++ mat.getD (i * n + j) [] :=
  getD_rect_flatMap n n _ [] hi hj

theorem fwStepRawSL_getD {d n k i j : ℕ} (hi : i < n) (hj : j < n) (mat : List RawSL) :
    (fwStepRawSL d n k mat).getD (i * n + j) [] =
      mat.getD (i * n + j) [] ++
        rawSLAdd d (mat.getD (i * n + k) [])
          (rawSLAdd d (rawSLClosure d (mat.getD (k * n + k) [])) (mat.getD (k * n + j) [])) :=
  getD_rect_flatMap n n _ [] hi hj

theorem fwIterRawSL_zero (d n : ℕ) (mat : List RawSL) :
    fwIterRawSL d n 0 mat = fwInitRawSL d n mat := by rfl

theorem fwIterRawSL_succ (d n m : ℕ) (mat : List RawSL) :
    fwIterRawSL d n (m + 1) mat = fwStepRawSL d n m (fwIterRawSL d n m mat) := by rfl

theorem kleeneStarRawSL_eq (d n : ℕ) (mat : List RawSL) :
    kleeneStarRawSL d n mat = fwIterRawSL d n n mat := by rfl

end Papers.arxiv_2212_01301
