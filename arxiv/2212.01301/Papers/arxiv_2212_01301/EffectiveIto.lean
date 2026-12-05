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

public import Papers.arxiv_2212_01301.EffectiveClosure
public import Papers.arxiv_2212_01301.EffectiveItoCert
public import Papers.arxiv_2212_01301.EffectiveItoCut

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Effective Ito Disjoint Simple-Set Decomposition (Section 3 Proposition `main.tex:532`)

This module proves the effective version of Ito's (1969) theorem on raw semilinear
representations (`exists_computable_rawDisjointProper`) and formalizes the effective statement of
the Section 3 decomposition proposition (`main.tex:532-539`): given any effectively semilinear
family `ℱ`, there is a computable procedure mapping codes of languages `L ∈ ℱ` to raw
representations of pairwise-disjoint proper (simple) linear sets `A_1, ..., A_k` whose union is
the Parikh image of `L`, such that every piece `{ w ∈ L | parikh w ∈ A_i }` lies in `F̂_NCM(ℱ)`.

## Main definitions

- `rawFilterHalfspaceFn`, `rawFilterNotAllHalfspacesFn`, `rawSplitMod`, `basisHalfspaces`,
  `allRowsDvd`, `rawProperSdiffProperFn`, `rawProperSdiffListFn`, `rawItoDecompFn`.

## Main results

- `exists_computable_rawDisjointProper`: effective Ito disjoint simple-set decomposition on `RawSL`.
- `prop_disjoint_simple_decomp_effective`: effective Proposition (`main.tex:532`) for any
  effectively semilinear language representation.
- `prop_disjoint_simple_decomp_effectiveTrio`: specialization to any `EffectiveTrio ℱ`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language

/-! ### Computable Half-Space Filtering, Modulo Splitting, and Proper Difference -/

/-- Computable intersection of a `RawSL` with `{ x | 0 ≤ zVal h.1 + ∑ j, zVal (h.2[j]) * x j }`. -/
def rawFilterHalfspaceFn (d : ℕ) (rs : RawSL) (h : ZPair × List ZPair) : RawSL :=
  rs.flatMap fun r =>
    rawCutHalfspaceFn d
      (r, zAdd h.1 (rawVecDotZ d h.2 r.1), r.2.map fun p => rawVecDotZ d h.2 p)

theorem computable₂_rawFilterHalfspaceFn (d : ℕ) : Computable₂ (rawFilterHalfspaceFn d) := by
  unfold rawFilterHalfspaceFn
  refine Computable.list_flatMap Computable.fst ?_
  have hr : Computable (fun q : (RawSL × (ZPair × List ZPair)) × RawLin => q.2) := Computable.snd
  have hc0 : Computable (fun q : (RawSL × (ZPair × List ZPair)) × RawLin =>
      zAdd q.1.2.1 (rawVecDotZ d q.1.2.2 q.2.1)) :=
    primrec₂_zAdd.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      ((primrec₂_rawVecDotZ d).to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
  have ha : Computable (fun q : (RawSL × (ZPair × List ZPair)) × RawLin =>
      q.2.2.map fun p => rawVecDotZ d q.1.2.2 p) :=
    Computable.list_map (Computable.snd.comp Computable.snd)
      ((primrec₂_rawVecDotZ d).to_comp.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd)
  exact (computable_rawCutHalfspaceFn d).comp (hr.pair (hc0.pair ha))

private theorem rawFilterHalfspaceFn_spec (d : ℕ) (rs : RawSL) (c : ZPair) (a : List ZPair) :
    SemilinearRep.eval (rawSLToRep d (rawFilterHalfspaceFn d rs (c, a))) =
      SemilinearRep.eval (rawSLToRep d rs) ∩
        { x : Fin d → ℕ | 0 ≤ zVal c + ∑ j : Fin d, zVal (a.getD j.1 zZero) * (x j : ℤ) } ∧
    ((∀ r ∈ rawSLToRep d rs, r.IsProper) →
      ∀ u ∈ rawSLToRep d (rawFilterHalfspaceFn d rs (c, a)), u.IsProper) ∧
    ((∀ r ∈ rawSLToRep d rs, r.IsProper) → SemilinearRep.IsPairwiseDisjoint (rawSLToRep d rs) →
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawFilterHalfspaceFn d rs (c, a)))) := by
  have hsingle : ∀ r : RawLin,
      cutTaskSet d (r, zAdd c (rawVecDotZ d a r.1), r.2.map fun p => rawVecDotZ d a p) =
        (rawLinToRep d r).eval ∩
          { x : Fin d → ℕ | 0 ≤ zVal c + ∑ j : Fin d, zVal (a.getD j.1 zZero) * (x j : ℤ) } := by
    intro r
    have hlin : ∀ y : Fin (rawLinToRep d r).periods.length → ℕ,
        zVal (zAdd c (rawVecDotZ d a r.1)) +
          ∑ i : Fin (rawLinToRep d r).periods.length,
            zVal ((r.2.map fun p => rawVecDotZ d a p).getD i.1 zZero) * (y i : ℤ) =
        zVal c + ∑ j : Fin d, zVal (a.getD j.1 zZero) *
          (((rawLinToRep d r).base + (rawLinToRep d r).periodLin y) j : ℤ) := by
      intro y
      have hlen : (rawLinToRep d r).periods.length = r.2.length := by
        rw [rawLinToRep_periods, List.length_map]
      rw [zVal_zAdd, zVal_rawVecDotZ]
      have hsum_i : ∑ i : Fin (rawLinToRep d r).periods.length,
            zVal ((r.2.map fun p => rawVecDotZ d a p).getD i.1 zZero) * (y i : ℤ) =
          ∑ j : Fin d, zVal (a.getD j.1 zZero) *
            (((rawLinToRep d r).periodLin y) j : ℤ) := by
        have hpt : ∀ i : Fin (rawLinToRep d r).periods.length,
            zVal ((r.2.map fun p => rawVecDotZ d a p).getD i.1 zZero) =
              ∑ j : Fin d, zVal (a.getD j.1 zZero) * ((rawLinToRep d r).periods[i] j : ℤ) := by
          intro i
          have hi : i.1 < r.2.length := by omega
          rw [list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map, zVal_rawVecDotZ]
          have hper := rawLinToRep_periods d r
          have hg := congrArg (fun l => l.getD i.1 0) hper
          rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa),
            List.getElem_map] at hg
          change ∑ j : Fin d, zVal (a.getD j.1 zZero) * ((rawVecToFun d (r.2[i.1]'hi)) j : ℤ) =
            ∑ j : Fin d, zVal (a.getD j.1 zZero) * (((rawLinToRep d r).periods[i.1]'i.2) j : ℤ)
          rw [hg]
        simp_rw [hpt, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearRep.periodLin_apply, Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring
      rw [hsum_i, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply, Nat.cast_add, mul_add, rawLinToRep_base]
    ext x
    simp only [mem_cutTaskSet, Set.mem_inter_iff, LinearRep.mem_eval, ← LinearRep.periodLin_apply,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl, hle⟩
      exact ⟨⟨y, rfl⟩, by rw [← hlin y]; exact hle⟩
    · rintro ⟨⟨y, rfl⟩, hle⟩
      exact ⟨y, rfl, by rw [hlin y]; exact hle⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [rawFilterHalfspaceFn, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, hx⟩
      rw [(rawCutHalfspaceFn_spec d _).1, hsingle r] at hx
      exact ⟨SemilinearRep.mem_eval.mpr ⟨rawLinToRep d r,
        by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr, hx.1⟩, hx.2⟩
    · rintro ⟨hx, hxc⟩
      rw [SemilinearRep.mem_eval, rawSLToRep_eq_map] at hx
      rcases hx with ⟨_, hr', hxr⟩
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      refine ⟨r, hr, ?_⟩
      rw [(rawCutHalfspaceFn_spec d _).1, hsingle r]
      exact ⟨hxr, hxc⟩
  · intro hprop u hu
    rw [rawFilterHalfspaceFn, rawSLToRep_flatMap] at hu
    rcases List.mem_flatMap.mp hu with ⟨r, hr, hu'⟩
    exact (rawCutHalfspaceFn_spec d _).2.1
      (hprop (rawLinToRep d r) (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr)) u hu'
  · intro hprop hdisj
    rw [rawFilterHalfspaceFn, rawSLToRep_flatMap]
    have hpw : rs.Pairwise
        (fun r₁ r₂ => Disjoint (rawLinToRep d r₁).eval (rawLinToRep d r₂).eval) :=
      (List.pairwise_map (R := fun u₁ u₂ : LinearRep d => Disjoint u₁.eval u₂.eval)).mp
        (by rw [← rawSLToRep_eq_map]; exact SemilinearRep.isPairwiseDisjoint_iff.mp hdisj)
    refine isPairwiseDisjoint_flatMap (dom := fun r => (rawLinToRep d r).eval) ?_ ?_ hpw
    · intro r _ x hx
      rw [(rawCutHalfspaceFn_spec d _).1, hsingle r] at hx; exact hx.1
    · intro r hr
      exact (rawCutHalfspaceFn_spec d _).2.2
        (hprop (rawLinToRep d r) (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr))

/-- Computable intersection of `rs` with the complement of the intersection of half-spaces `hs`. -/
def rawFilterNotAllHalfspacesFn (d : ℕ) (rs : RawSL) (hs : List (ZPair × List ZPair)) : RawSL :=
  (hs.foldl (fun (st : RawSL × RawSL) (h : ZPair × List ZPair) =>
    (rawFilterHalfspaceFn d st.1 h,
     st.2 ++ rawFilterHalfspaceFn d st.1 (zSub (zNeg h.1) (1, 0), h.2.map zNeg))) (rs, [])).2

theorem computable₂_rawFilterNotAllHalfspacesFn (d : ℕ) :
    Computable₂ (rawFilterNotAllHalfspacesFn d) := by
  let step : (RawSL × RawSL) → (ZPair × List ZPair) → (RawSL × RawSL) := fun st h =>
    (rawFilterHalfspaceFn d st.1 h,
     st.2 ++ rawFilterHalfspaceFn d st.1 (zSub (zNeg h.1) (1, 0), h.2.map zNeg))
  have hcur : Computable (fun q : (RawSL × RawSL) × (ZPair × List ZPair) =>
      rawFilterHalfspaceFn d q.1.1 q.2) :=
    (computable₂_rawFilterHalfspaceFn d).comp
      (Computable.fst.comp Computable.fst) Computable.snd
  have hneg : Computable (fun q : (RawSL × RawSL) × (ZPair × List ZPair) =>
      (zSub (zNeg q.2.1) (1, 0), q.2.2.map zNeg)) :=
    (primrec₂_zSub.to_comp.comp
      (primrec_zNeg.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.const ((1, 0) : ZPair))).pair
      (Computable.list_map (Computable.snd.comp Computable.snd)
        (primrec_zNeg.to_comp.comp Computable.snd))
  have hnegFilt : Computable (fun q : (RawSL × RawSL) × (ZPair × List ZPair) =>
      rawFilterHalfspaceFn d q.1.1 (zSub (zNeg q.2.1) (1, 0), q.2.2.map zNeg)) :=
    (computable₂_rawFilterHalfspaceFn d).comp
      (Computable.fst.comp Computable.fst) hneg
  have hstep : Computable₂ step :=
    hcur.pair (Computable.list_append.comp (Computable.snd.comp Computable.fst) hnegFilt)
  have hlist : Computable (fun p : RawSL × List (ZPair × List ZPair) => p.2) := Computable.snd
  have hinit : Computable (fun p : RawSL × List (ZPair × List ZPair) =>
      (p.1, ([] : RawSL))) :=
    Computable.fst.pair (Computable.const ([] : RawSL))
  have hstep' : Computable₂ (fun (_ : RawSL × List (ZPair × List ZPair))
      (q : (RawSL × RawSL) × (ZPair × List ZPair)) => step q.1 q.2) :=
    hstep.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have hfold : Computable (fun p : RawSL × List (ZPair × List ZPair) =>
      p.2.foldl step (p.1, ([] : RawSL))) :=
    Computable.list_foldl hlist hinit hstep'
  exact Computable.snd.comp hfold

private theorem rawFilterNotAllHalfspacesFn_spec (d : ℕ) (rs : RawSL)
    (hs : List (ZPair × List ZPair)) :
    SemilinearRep.eval (rawSLToRep d (rawFilterNotAllHalfspacesFn d rs hs)) =
      SemilinearRep.eval (rawSLToRep d rs) ∩
        { x : Fin d → ℕ | ∃ h ∈ hs,
          ¬ (0 ≤ zVal h.1 + ∑ j : Fin d, zVal (h.2.getD j.1 zZero) * (x j : ℤ)) } ∧
    ((∀ r ∈ rawSLToRep d rs, r.IsProper) →
      ∀ u ∈ rawSLToRep d (rawFilterNotAllHalfspacesFn d rs hs), u.IsProper) ∧
    ((∀ r ∈ rawSLToRep d rs, r.IsProper) → SemilinearRep.IsPairwiseDisjoint (rawSLToRep d rs) →
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawFilterNotAllHalfspacesFn d rs hs))) := by
  let step : (RawSL × RawSL) → (ZPair × List ZPair) → (RawSL × RawSL) := fun st h =>
    (rawFilterHalfspaceFn d st.1 h,
     st.2 ++ rawFilterHalfspaceFn d st.1 (zSub (zNeg h.1) (1, 0), h.2.map zNeg))
  suffices ∀ (cur done : RawSL),
      let res := (hs.foldl step (cur, done)).2
      SemilinearRep.eval (rawSLToRep d res) =
        SemilinearRep.eval (rawSLToRep d done) ∪
          (SemilinearRep.eval (rawSLToRep d cur) ∩
            { x : Fin d → ℕ | ∃ h ∈ hs,
              ¬ (0 ≤ zVal h.1 + ∑ j : Fin d, zVal (h.2.getD j.1 zZero) * (x j : ℤ)) }) ∧
      ((∀ r ∈ rawSLToRep d cur, r.IsProper) → (∀ r ∈ rawSLToRep d done, r.IsProper) →
        ∀ u ∈ rawSLToRep d res, u.IsProper) ∧
      ((∀ r ∈ rawSLToRep d cur, r.IsProper) → (∀ r ∈ rawSLToRep d done, r.IsProper) →
        SemilinearRep.IsPairwiseDisjoint (rawSLToRep d cur) →
        SemilinearRep.IsPairwiseDisjoint (rawSLToRep d done) →
        Disjoint (SemilinearRep.eval (rawSLToRep d done)) (SemilinearRep.eval (rawSLToRep d cur)) →
        SemilinearRep.IsPairwiseDisjoint (rawSLToRep d res)) by
    have h0 := this rs []
    refine ⟨by simpa [rawFilterNotAllHalfspacesFn, step, rawSLToRep_nil, SemilinearRep.eval_nil]
        using h0.1,
      fun hprop => h0.2.1 hprop (fun _ hu => by rw [rawSLToRep_nil] at hu; cases hu),
      fun hprop hdisj => h0.2.2 hprop (fun _ hu => by rw [rawSLToRep_nil] at hu; cases hu) hdisj
        (by rw [rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_nil)
        (by rw [rawSLToRep_nil, SemilinearRep.eval_nil]; exact Set.empty_disjoint _)⟩
  induction hs with
  | nil =>
    intro cur done
    exact ⟨by ext x; simp, fun _ hd => hd, fun _ _ _ hd _ => hd⟩
  | cons h rest ih =>
    intro cur done
    rcases h with ⟨c, a⟩
    let cur' := rawFilterHalfspaceFn d cur (c, a)
    let negPart := rawFilterHalfspaceFn d cur (zSub (zNeg c) (1, 0), a.map zNeg)
    have hneg_iff : ∀ x : Fin d → ℕ,
        0 ≤ zVal (zSub (zNeg c) (1, 0)) +
            ∑ j : Fin d, zVal ((a.map zNeg).getD j.1 zZero) * (x j : ℤ) ↔
          ¬ (0 ≤ zVal c + ∑ j : Fin d, zVal (a.getD j.1 zZero) * (x j : ℤ)) := by
      intro x
      have h1 : zVal (zSub (zNeg c) (1, 0)) = -zVal c - 1 := by
        rw [zVal_zSub, zVal_zNeg, zVal_nat]; norm_num
      have h2 : ∑ j : Fin d, zVal ((a.map zNeg).getD j.1 zZero) * (x j : ℤ) =
          -(∑ j : Fin d, zVal (a.getD j.1 zZero) * (x j : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hget : zVal ((a.map zNeg).getD j.1 zZero) = -zVal (a.getD j.1 zZero) := by
          by_cases hj : j.1 < a.length
          · rw [list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map,
              list_getD_eq_getElem _ _ _ hj, zVal_zNeg]
          · have h1' : (a.map zNeg).getD j.1 zZero = zZero := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using not_lt.mp hj),
                Option.getD_none]
            have h2' : a.getD j.1 zZero = zZero := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                Option.getD_none]
            rw [h1', h2', zVal_zZero, neg_zero]
        rw [hget, neg_mul]
      rw [h1, h2]; omega
    have hcur_spec := rawFilterHalfspaceFn_spec d cur c a
    have hneg_spec := rawFilterHalfspaceFn_spec d cur (zSub (zNeg c) (1, 0)) (a.map zNeg)
    have hih := ih cur' (done ++ negPart)
    refine ⟨?_, ?_, ?_⟩
    · change SemilinearRep.eval (rawSLToRep d ((rest.foldl step (cur', done ++ negPart)).2)) = _
      rw [hih.1, rawSLToRep_append, SemilinearRep.eval_append, hcur_spec.1, hneg_spec.1]
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons,
        exists_eq_or_imp, hneg_iff]
      constructor
      · rintro ((hd | ⟨hc, hnp⟩) | ⟨⟨hc, _⟩, hr⟩)
        · exact Or.inl hd
        · exact Or.inr ⟨hc, Or.inl hnp⟩
        · exact Or.inr ⟨hc, Or.inr hr⟩
      · rintro (hd | ⟨hc, hnp | hr⟩)
        · exact Or.inl (Or.inl hd)
        · exact Or.inl (Or.inr ⟨hc, hnp⟩)
        · by_cases hp : 0 ≤ zVal c + ∑ j : Fin d, zVal (a.getD j.1 zZero) * (x j : ℤ)
          · exact Or.inr ⟨⟨hc, hp⟩, hr⟩
          · exact Or.inl (Or.inr ⟨hc, hp⟩)
    · intro hpc hpd
      exact hih.2.1 (hcur_spec.2.1 hpc) fun u hu => by
        rw [rawSLToRep_append] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hpd u h1
        · exact hneg_spec.2.1 hpc u h2
    · intro hpc hpd hdc hdd hdisj_dc
      have hdisj_cn : Disjoint (SemilinearRep.eval (rawSLToRep d negPart))
          (SemilinearRep.eval (rawSLToRep d cur')) := by
        rw [hneg_spec.1, hcur_spec.1, Set.disjoint_left]
        rintro x ⟨_, h1⟩ ⟨_, h2⟩
        exact (hneg_iff x).mp h1 h2
      have hdd' : SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (done ++ negPart)) := by
        rw [rawSLToRep_append, SemilinearRep.isPairwiseDisjoint_iff, List.pairwise_append]
        refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp hdd,
          SemilinearRep.isPairwiseDisjoint_iff.mp (hneg_spec.2.2 hpc hdc), fun u₁ hu₁ u₂ hu₂ => ?_⟩
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have h1 : x ∈ SemilinearRep.eval (rawSLToRep d done) :=
          SemilinearRep.mem_eval.mpr ⟨u₁, hu₁, hx₁⟩
        have h2 : x ∈ SemilinearRep.eval (rawSLToRep d negPart) :=
          SemilinearRep.mem_eval.mpr ⟨u₂, hu₂, hx₂⟩
        rw [hneg_spec.1] at h2
        exact Set.disjoint_left.mp hdisj_dc h1 h2.1
      have hdisj' : Disjoint (SemilinearRep.eval (rawSLToRep d (done ++ negPart)))
          (SemilinearRep.eval (rawSLToRep d cur')) := by
        rw [rawSLToRep_append, SemilinearRep.eval_append, Set.disjoint_union_left]
        refine ⟨?_, hdisj_cn⟩
        rw [hcur_spec.1]
        exact hdisj_dc.mono_right Set.inter_subset_left
      exact hih.2.2 (hcur_spec.2.1 hpc)
        (fun u hu => by
          rw [rawSLToRep_append] at hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hpd u h1
          · exact hneg_spec.2.1 hpc u h2)
        (hcur_spec.2.2 hpc hdc) hdd' hdisj'

/-- Raw modulo-`D` splitting of a `RawLin` into `D^{r.2.length}` residue classes. -/
def rawSplitMod (d D : ℕ) (r : RawLin) : RawSL :=
  ((List.replicate r.2.length (List.range D)).sections).map fun rem =>
    (rawVecAdd d r.1 (rawVecLinComb d rem r.2), r.2.map (rawVecScale d D))

theorem primrec₂_rawSplitMod (d : ℕ) : Primrec₂ (rawSplitMod d) := by
  unfold rawSplitMod
  have hsecs : Primrec (fun p : ℕ × RawLin =>
      (List.replicate p.2.2.length (List.range p.1)).sections) :=
    Primrec.list_sections.comp (Primrec.list_replicate.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_range.comp Primrec.fst))
  have hpers : Primrec (fun p : ℕ × RawLin => p.2.2.map (rawVecScale d p.1)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.snd)
      ((primrec₂_rawVecScale d).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine Primrec.list_map hsecs ?_
  have hb : Primrec (fun q : (ℕ × RawLin) × List ℕ =>
      rawVecAdd d q.1.2.1 (rawVecLinComb d q.2 q.1.2.2)) :=
    (primrec₂_rawVecAdd d).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      ((primrec₂_rawVecLinComb d).comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact hb.pair (hpers.comp Primrec.fst)

private theorem rawSplitMod_spec {d D : ℕ} (hD : 0 < D) (r : RawLin) :
    SemilinearRep.eval (rawSLToRep d (rawSplitMod d D r)) = (rawLinToRep d r).eval ∧
    ((rawLinToRep d r).IsProper → ∀ u ∈ rawSLToRep d (rawSplitMod d D r), u.IsProper) ∧
    ((rawLinToRep d r).IsProper →
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawSplitMod d D r))) ∧
    (∀ u ∈ rawSLToRep d (rawSplitMod d D r), ∀ x ∈ u.eval,
      ∃ v : Fin d → ℕ, x = u.base + D • v) := by
  have hlen : (rawLinToRep d r).periods.length = r.2.length := by
    rw [rawLinToRep_periods, List.length_map]
  have hper_eq : ∀ rem : List ℕ,
      (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
        r.2.map (rawVecScale d D))).periods =
      (rawLinToRep d r).periods.map (fun v => D • v) := by
    intro rem
    rw [rawLinToRep_periods, rawLinToRep_periods, List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, rawVecToFun_scale]
  have hlen_rem : ∀ rem : List ℕ,
      (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
        r.2.map (rawVecScale d D))).periods.length = (rawLinToRep d r).periods.length := fun rem =>
    by rw [hper_eq rem, List.length_map]
  have hsum_piece : ∀ (rem : List ℕ)
      (q : Fin (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
        r.2.map (rawVecScale d D))).periods.length → ℕ),
      (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
          r.2.map (rawVecScale d D))).base +
        ∑ i, q i • (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
          r.2.map (rawVecScale d D))).periods[i] =
      (rawLinToRep d r).base +
        (rawLinToRep d r).periodLin
          (fun i => rem.getD i.1 0 + D * q ⟨i.1, (hlen_rem rem).symm ▸ i.2⟩) := by
    intro rem q
    rw [rawLinToRep_base, rawLinToRep_base, rawVecToFun_add, rawVecToFun_linComb, add_assoc,
      LinearRep.periodLin_apply]
    congr 1
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · refine (Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => ?_).symm
      have hi : i.1 < r.2.length := by omega
      have hper := rawLinToRep_periods d r
      have hg := congrArg (fun l => l.getD i.1 0) hper
      rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map]
        at hg
      change rem.getD i.1 0 * ((rawLinToRep d r).periods[i.1]'i.2) j =
        rem.getD i.1 0 * rawVecToFun d (r.2[i.1]'hi) j
      rw [hg]
    · have hlen_q := hlen_rem rem
      refine Finset.sum_equiv (finCongr hlen_q) (by simp) fun i _ => ?_
      have hi : i.1 < (rawLinToRep d r).periods.length := hlen_q ▸ i.2
      have hp : (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
          r.2.map (rawVecScale d D))).periods[i] =
          D • (rawLinToRep d r).periods[finCongr hlen_q i] := by
        have hg := congrArg (fun l => l.getD i.1 0) (hper_eq rem)
        rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map]
          at hg
        exact hg
      rw [hp, Pi.smul_apply, smul_eq_mul]
      have hqi : q ⟨(finCongr hlen_q i).1, by have := (finCongr hlen_q i).2; omega⟩ = q i :=
        congrArg q (Fin.ext rfl)
      rw [hqi, ← mul_assoc, mul_comm (q i) D]; rfl
  have hnodup_secs : ((List.replicate r.2.length (List.range D)).sections).Nodup := by
    suffices ∀ k : ℕ, ((List.replicate k (List.range D)).sections).Nodup from this r.2.length
    intro k
    induction k with
    | zero => simp [List.sections]
    | succ k ih =>
      rw [List.replicate_succ]
      simp only [List.sections]
      rw [List.nodup_flatMap]
      refine ⟨fun f _ => List.nodup_range.map (fun _ _ h => by injection h), ?_⟩
      refine ih.imp fun {f₁ f₂} hne x hx1 hx2 => ?_
      rcases List.mem_map.mp hx1 with ⟨a₁, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨a₂, _, heq⟩
      injection heq with _ hf; exact hne hf.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [rawSplitMod, rawSLToRep_eq_map, SemilinearRep.mem_eval, List.mem_map,
      LinearRep.mem_eval]
    constructor
    · rintro ⟨_, ⟨_, ⟨rem, _, rfl⟩, rfl⟩, q, rfl⟩
      refine ⟨fun i => rem.getD i.1 0 + D * q ⟨i.1, (hlen_rem rem).symm ▸ i.2⟩, ?_⟩
      rw [hsum_piece rem q, LinearRep.periodLin_apply]
    · rintro ⟨c, rfl⟩
      let rem : List ℕ := List.ofFn fun i : Fin r.2.length => c ((finCongr hlen).symm i) % D
      have hrem_mem : rem ∈ (List.replicate r.2.length (List.range D)).sections := by
        rw [List.mem_sections_replicate]
        refine ⟨by simp [rem], fun y hy => ?_⟩
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
        exact List.mem_range.mpr (Nat.mod_lt _ hD)
      let r' : RawLin := (rawVecAdd d r.1 (rawVecLinComb d rem r.2), r.2.map (rawVecScale d D))
      have hlen' : (rawLinToRep d r').periods.length = (rawLinToRep d r).periods.length :=
        hlen_rem rem
      refine ⟨rawLinToRep d r', ⟨r', ⟨rem, hrem_mem, rfl⟩, rfl⟩,
        fun i => c (finCongr hlen' i) / D, ?_⟩
      rw [hsum_piece rem _, LinearRep.periodLin_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hi : i.1 < r.2.length := by omega
      have hget : rem.getD i.1 0 = c i % D := by
        rw [list_getD_eq_getElem _ _ _ (by simp [rem, hi]), List.getElem_ofFn]
        congr 2
      have hci : c (finCongr hlen' ⟨i.1, by omega⟩) = c i := congrArg c (Fin.ext rfl)
      rw [hget, hci, Nat.mod_add_div]
  · intro hr u hu
    rw [rawSplitMod, rawSLToRep_eq_map, List.map_map] at hu
    rcases List.mem_map.mp hu with ⟨rem, _, rfl⟩
    let scHom : (Fin d → ℕ) →+ (Fin d → ℕ) :=
      { toFun := fun v => D • v, map_zero' := smul_zero D, map_add' := smul_add D }
    have hsc_inj : Function.Injective scHom := fun x y hxy => by
      ext j; exact Nat.eq_of_mul_eq_mul_left hD (congrFun hxy j)
    exact LinearRep.isProper_of_periods_eq
      ((LinearRep.mapAffine_periods 0 scHom (rawLinToRep d r)).trans (hper_eq rem).symm)
      (hr.mapAffine (shift := 0) hsc_inj)
  · intro hr
    rw [rawSplitMod, rawSLToRep_eq_map, List.map_map, SemilinearRep.isPairwiseDisjoint_iff,
      List.pairwise_map]
    refine hnodup_secs.imp_of_mem fun {rem₁ rem₂} h₁ h₂ hne => ?_
    rw [List.mem_sections_replicate] at h₁ h₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [Function.comp_apply] at hx₁ hx₂
    rcases LinearRep.mem_eval.mp hx₁ with ⟨q₁, hx₁⟩
    rcases LinearRep.mem_eval.mp hx₂ with ⟨q₂, hx₂⟩
    rw [hsum_piece rem₁ q₁] at hx₁
    rw [hsum_piece rem₂ q₂] at hx₂
    have hcoeff := LinearRep.periodLin_injective hr (add_left_cancel (hx₁.symm.trans hx₂))
    apply hne
    refine List.ext_getElem (h₁.1.trans h₂.1.symm) fun i hi₁ hi₂ => ?_
    have hi : i < r.2.length := by omega
    have hv := congrFun hcoeff ⟨i, by omega⟩
    have hmod := congrArg (· % D) hv
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
    have hg1 : rem₁.getD i 0 = rem₁[i]'hi₁ := list_getD_eq_getElem _ _ _ hi₁
    have hg2 : rem₂.getD i 0 = rem₂[i]'hi₂ := list_getD_eq_getElem _ _ _ hi₂
    rw [hg1, hg2, Nat.mod_eq_of_lt (List.mem_range.mp (h₁.2 _ (List.getElem_mem hi₁))),
      Nat.mod_eq_of_lt (List.mem_range.mp (h₂.2 _ (List.getElem_mem hi₂)))] at hmod
    exact hmod
  · intro u hu x hx
    rw [rawSplitMod, rawSLToRep_eq_map, List.map_map] at hu
    rcases List.mem_map.mp hu with ⟨rem, _, rfl⟩
    dsimp only [Function.comp_apply] at hx ⊢
    rcases LinearRep.mem_eval.mp hx with ⟨q, rfl⟩
    have hlen_q := hlen_rem rem
    refine ⟨∑ i : Fin (rawLinToRep d r).periods.length,
        q ((finCongr hlen_q).symm i) • (rawLinToRep d r).periods[i], ?_⟩
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_equiv (finCongr hlen_q) (by simp) fun i _ => ?_
    have hi : i.1 < (rawLinToRep d r).periods.length := hlen_q ▸ i.2
    have hp : (rawLinToRep d (rawVecAdd d r.1 (rawVecLinComb d rem r.2),
        r.2.map (rawVecScale d D))).periods[i] =
        D • (rawLinToRep d r).periods[finCongr hlen_q i] := by
      have hg := congrArg (fun l => l.getD i.1 0) (hper_eq rem)
      rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa), List.getElem_map]
        at hg
      exact hg
    rw [hp]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
    exact mul_left_comm (q i) D _

/-- Computable half-space list encoding the cone & hyperplane constraints of `(A, r₂)`. -/
def basisHalfspaces (d : ℕ) (A : RawMat) (r₂ : RawLin) : List (ZPair × List ZPair) :=
  (List.range d).flatMap fun i =>
    let rowA : List ZPair := (List.range d).map fun j => rawMatGet A i j
    let ci : ZPair := zNeg (rawVecDotZ d rowA r₂.1)
    if i < r₂.2.length then [(ci, rowA)] else [(ci, rowA), (zNeg ci, rowA.map zNeg)]

private theorem primrec₂_basisHalfspaces (d : ℕ) : Primrec₂ (basisHalfspaces d) := by
  unfold basisHalfspaces
  refine Primrec.list_flatMap (Primrec.const (List.range d)) ?_
  have hrowA : Primrec (fun q : (RawMat × RawLin) × ℕ =>
      (List.range d).map fun j => rawMatGet q.1.1 q.2 j) :=
    Primrec.list_map (Primrec.const (List.range d))
      (primrec_comp_barrier primrec_rawMatGet
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hci : Primrec (fun q : (RawMat × RawLin) × ℕ =>
      zNeg (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1 q.2 j) q.1.2.1)) :=
    primrec_zNeg.comp
      ((primrec₂_rawVecDotZ d).comp hrowA
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have hcond : PrimrecPred (fun q : (RawMat × RawLin) × ℕ => q.2 < q.1.2.2.length) :=
    PrimrecRel.comp Primrec.nat_lt Primrec.snd
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hp1 : Primrec (fun q : (RawMat × RawLin) × ℕ =>
      [(zNeg (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1 q.2 j) q.1.2.1),
        (List.range d).map fun j => rawMatGet q.1.1 q.2 j)]) :=
    Primrec.list_cons.comp (hci.pair hrowA) (Primrec.const [])
  have hnegA : Primrec (fun q : (RawMat × RawLin) × ℕ =>
      ((List.range d).map fun j => rawMatGet q.1.1 q.2 j).map zNeg) :=
    Primrec.list_map hrowA (primrec_zNeg.comp Primrec.snd)
  have hp2 : Primrec (fun q : (RawMat × RawLin) × ℕ =>
      [(zNeg (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1 q.2 j) q.1.2.1),
        (List.range d).map fun j => rawMatGet q.1.1 q.2 j),
       (zNeg (zNeg (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1 q.2 j) q.1.2.1)),
        ((List.range d).map fun j => rawMatGet q.1.1 q.2 j).map zNeg)]) :=
    Primrec.list_cons.comp (hci.pair hrowA)
      (Primrec.list_cons.comp ((primrec_zNeg.comp hci).pair hnegA) (Primrec.const []))
  exact Primrec.ite hcond hp1 hp2

/-- Computable divisibility check `∀ i < r₂.2.length, D ∣ (A *ᵥ (r'.base - r₂.base)) i`. -/
def allRowsDvd (d : ℕ) (A : RawMat) (D : ℕ) (r' r₂ : RawLin) : Bool :=
  (List.range r₂.2.length).all fun i =>
    let rowA := (List.range d).map fun j => rawMatGet A i j
    let y := zSub (rawVecDotZ d rowA r'.1) (rawVecDotZ d rowA r₂.1)
    decide (y.1 % D = y.2 % D)

private theorem primrec₂_allRowsDvd (d : ℕ) :
    Primrec₂ (fun (a : RawMat × ℕ) (b : RawLin × RawLin) =>
      allRowsDvd d a.1 a.2 b.1 b.2) := by
  change Primrec (fun p : (RawMat × ℕ) × (RawLin × RawLin) =>
    allRowsDvd d p.1.1 p.1.2 p.2.1 p.2.2)
  unfold allRowsDvd
  refine primrec_list_all
    (Primrec.list_range.comp (Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) ?_
  have hrowA : Primrec (fun q : ((RawMat × ℕ) × (RawLin × RawLin)) × ℕ =>
      (List.range d).map fun j => rawMatGet q.1.1.1 q.2 j) :=
    Primrec.list_map (Primrec.const (List.range d))
      (primrec_comp_barrier primrec_rawMatGet
        (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hy : Primrec (fun q : ((RawMat × ℕ) × (RawLin × RawLin)) × ℕ =>
      zSub (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1.1 q.2 j) q.1.2.1.1)
        (rawVecDotZ d ((List.range d).map fun j => rawMatGet q.1.1.1 q.2 j) q.1.2.2.1)) :=
    primrec₂_zSub.comp
      ((primrec₂_rawVecDotZ d).comp hrowA
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      ((primrec₂_rawVecDotZ d).comp hrowA
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hD : Primrec (fun q : ((RawMat × ℕ) × (RawLin × RawLin)) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact primrec_bool_of_pred (PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp (Primrec.fst.comp hy) hD)
    (Primrec.nat_mod.comp (Primrec.snd.comp hy) hD))

/-- Computable difference of two proper raw linear sets `r₁.eval \ r₂.eval`. -/
def rawProperSdiffProperFn (d : ℕ) (r₁ r₂ : RawLin) : RawSL :=
  match findPeriodCertFn d r₂.2 with
  | Sum.inr _ => []
  | Sum.inl cert =>
      let A := cert.2.1
      let D := cert.2.2
      let hs := basisHalfspaces d A r₂
      (rawSplitMod d D r₁).flatMap fun r' =>
        if allRowsDvd d A D r' r₂ then rawFilterNotAllHalfspacesFn d [r'] hs else [r']

theorem computable₂_rawProperSdiffProperFn (d : ℕ) :
    Computable₂ (rawProperSdiffProperFn d) := by
  have heq : (fun p : RawLin × RawLin => rawProperSdiffProperFn d p.1 p.2) = fun p =>
      Sum.casesOn (findPeriodCertFn d p.2.2)
        (fun cert =>
          (rawSplitMod d cert.2.2 p.1).flatMap fun r' =>
            if allRowsDvd d cert.2.1 cert.2.2 r' p.2 = true
            then rawFilterNotAllHalfspacesFn d [r'] (basisHalfspaces d cert.2.1 p.2)
            else [r'])
        (fun _ => []) := by
    funext ⟨r₁, r₂⟩
    simp only [rawProperSdiffProperFn]
    cases findPeriodCertFn d r₂.2 <;> simp
  change Computable (fun p : RawLin × RawLin => rawProperSdiffProperFn d p.1 p.2)
  rw [heq]
  have hf : Computable (fun p : RawLin × RawLin => findPeriodCertFn d p.2.2) :=
    (computable_findPeriodCertFn d).comp (Computable.snd.comp Computable.snd)
  have hL : Computable₂ (fun (p : RawLin × RawLin) (cert : BasisCert) =>
      (rawSplitMod d cert.2.2 p.1).flatMap fun r' =>
        if allRowsDvd d cert.2.1 cert.2.2 r' p.2 = true
        then rawFilterNotAllHalfspacesFn d [r'] (basisHalfspaces d cert.2.1 p.2)
        else [r']) := by
    have hsplit_c : Computable (fun q : (RawLin × RawLin) × BasisCert =>
        rawSplitMod d q.2.2.2 q.1.1) :=
      (primrec₂_rawSplitMod d).to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (Computable.fst.comp Computable.fst)
    have hcond_a : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        (q.1.2.2.1, q.1.2.2.2)) :=
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    have hcond_b : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        (q.2, q.1.1.2)) :=
      Computable.snd.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hcond := (primrec₂_allRowsDvd d).to_comp.comp hcond_a hcond_b
    have hsing : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        ([q.2] : RawSL)) :=
      Computable.list_cons.comp Computable.snd (Computable.const ([] : RawSL))
    have hhs : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        basisHalfspaces d q.1.2.2.1 q.1.1.2) :=
      (primrec₂_basisHalfspaces d).to_comp.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hT : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        rawFilterNotAllHalfspacesFn d [q.2] (basisHalfspaces d q.1.2.2.1 q.1.1.2)) :=
      (computable₂_rawFilterNotAllHalfspacesFn d).comp hsing hhs
    have hbody : Computable (fun q : ((RawLin × RawLin) × BasisCert) × RawLin =>
        if allRowsDvd d q.1.2.2.1 q.1.2.2.2 q.2 q.1.1.2 = true
        then rawFilterNotAllHalfspacesFn d [q.2] (basisHalfspaces d q.1.2.2.1 q.1.1.2)
        else [q.2]) :=
      (Computable.cond hcond hT hsing).of_eq fun x => by
        dsimp only; cases allRowsDvd d x.1.2.2.1 x.1.2.2.2 x.2 x.1.1.2 <;> rfl
    exact Computable.list_flatMap hsplit_c hbody
  exact Computable.sumCasesOn hf hL (Computable.const ([] : RawSL)).to₂

private theorem rawProperSdiffProperFn_spec {d : ℕ} {r₁ r₂ : RawLin}
    (hr₁ : (rawLinToRep d r₁).IsProper) (hr₂ : (rawLinToRep d r₂).IsProper) :
    SemilinearRep.eval (rawSLToRep d (rawProperSdiffProperFn d r₁ r₂)) =
      (rawLinToRep d r₁).eval \ (rawLinToRep d r₂).eval ∧
    (∀ u ∈ rawSLToRep d (rawProperSdiffProperFn d r₁ r₂), u.IsProper) ∧
    SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawProperSdiffProperFn d r₁ r₂)) := by
  have hspec := findPeriodCertFn_spec d r₂.2
  unfold rawProperSdiffProperFn
  cases hcert : findPeriodCertFn d r₂.2 with
  | inr dep =>
    exfalso
    rw [hcert] at hspec
    obtain ⟨_, _, ⟨i₀, hi₀⟩, hdisj, huv_sum⟩ := isDepCert_spec hspec
    have hlen : (rawLinToRep d r₂).periods.length = r₂.2.length := by
      rw [rawLinToRep_periods, List.length_map]
    let c₁ : Fin (rawLinToRep d r₂).periods.length → ℕ := fun i => dep.1.getD i.1 0
    let c₂ : Fin (rawLinToRep d r₂).periods.length → ℕ := fun i => dep.2.getD i.1 0
    have hpl : (rawLinToRep d r₂).periodLin c₁ = (rawLinToRep d r₂).periodLin c₂ := by
      rw [LinearRep.periodLin_apply, LinearRep.periodLin_apply]
      have h1 : ∀ c : List ℕ, ∑ i : Fin (rawLinToRep d r₂).periods.length,
            c.getD i.1 0 • (rawLinToRep d r₂).periods[i] =
          ∑ i : Fin r₂.2.length, c.getD i.1 0 • rawVecToFun d r₂.2[i] := fun c =>
        Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => by
          have hi : i.1 < r₂.2.length := by omega
          have hper := rawLinToRep_periods d r₂
          have hg := congrArg (fun l => l.getD i.1 0) hper
          rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa),
            List.getElem_map] at hg
          change c.getD i.1 0 • (rawLinToRep d r₂).periods[i.1]'i.2 =
            c.getD i.1 0 • rawVecToFun d (r₂.2[i.1]'hi)
          rw [hg]
      rw [h1 dep.1, h1 dep.2, huv_sum]
    have hceq := LinearRep.periodLin_injective hr₂ hpl
    have h0 := congrFun hceq ((finCongr hlen).symm i₀)
    have h0' : dep.1.getD i₀.1 0 = dep.2.getD i₀.1 0 := h0
    have hdisj0 := hdisj i₀
    omega
  | inl cert =>
    rw [hcert] at hspec
    rcases cert with ⟨M, A, D⟩
    obtain ⟨hle, hD, hcol, hAM, hMA⟩ := isBasisCert_spec hspec r₂.1
    have hchar := mem_eval_iff_of_int_basis_matrix hle hD hcol hAM hMA
    have hlen₂ : (rawLinToRep d r₂).periods.length = r₂.2.length := by
      rw [rawLinToRep_periods, List.length_map]
    have hlen₂' : (rawLinToRep d (r₂.1, r₂.2)).periods.length = r₂.2.length := hlen₂
    have hle_r₂ : r₂.2.length ≤ d := by omega
    let yOf : (Fin d → ℕ) → Fin d → ℤ := fun x i =>
      ∑ j : Fin d, rawMatToFun d A i j * ((x j : ℤ) - ((rawLinToRep d r₂).base j : ℤ))
    have hrow_dot : ∀ (i : Fin d) (v : RawVec),
        zVal (rawVecDotZ d ((List.range d).map fun j => rawMatGet A i.1 j) v) =
          ∑ j : Fin d, rawMatToFun d A i j * (rawVecToFun d v j : ℤ) := by
      intro i v
      rw [zVal_rawVecDotZ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [list_getD_eq_getElem _ _ _ (by simp [j.2]), List.getElem_map, List.getElem_range,
        rawMatToFun_apply]
    have hrow_lin : ∀ (i : Fin d) (x : Fin d → ℕ),
        let rowA := (List.range d).map fun j => rawMatGet A i.1 j
        zVal (zNeg (rawVecDotZ d rowA r₂.1)) +
            ∑ j : Fin d, zVal (rowA.getD j.1 zZero) * (x j : ℤ) = yOf x i := by
      intro i x rowA
      rw [zVal_zNeg, hrow_dot i r₂.1]
      have h1 : ∑ j : Fin d, zVal (rowA.getD j.1 zZero) * (x j : ℤ) =
          ∑ j : Fin d, rawMatToFun d A i j * (x j : ℤ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [list_getD_eq_getElem _ _ _ (by simp [rowA, j.2]), List.getElem_map,
            List.getElem_range, rawMatToFun_apply]
      rw [h1]
      dsimp only [yOf]
      rw [rawLinToRep_base]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hhs_iff : ∀ x : Fin d → ℕ,
        (∀ h ∈ basisHalfspaces d A r₂,
          0 ≤ zVal h.1 + ∑ j : Fin d, zVal (h.2.getD j.1 zZero) * (x j : ℤ)) ↔
        (∀ i : Fin d, i.1 < r₂.2.length → 0 ≤ yOf x i) ∧
        (∀ i : Fin d, r₂.2.length ≤ i.1 → yOf x i = 0) := by
      intro x
      simp only [basisHalfspaces, List.mem_flatMap, List.mem_range]
      constructor
      · intro hall
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · let rowA := (List.range d).map fun j => rawMatGet A i.1 j
          have h1 := hall (zNeg (rawVecDotZ d rowA r₂.1), rowA) ⟨i.1, i.2, by simp [rowA, hi]⟩
          rw [hrow_lin i x] at h1
          exact h1
        · have hnot : ¬ i.1 < r₂.2.length := not_lt.mpr hi
          let rowA := (List.range d).map fun j => rawMatGet A i.1 j
          have h1 := hall (zNeg (rawVecDotZ d rowA r₂.1), rowA) ⟨i.1, i.2, by simp [rowA, hnot]⟩
          have h2 := hall (zNeg (zNeg (rawVecDotZ d rowA r₂.1)), rowA.map zNeg)
            ⟨i.1, i.2, by simp [rowA, hnot]⟩
          rw [hrow_lin i x] at h1
          have h2' : 0 ≤ -yOf x i := by
            have hneg_sum : ∑ j : Fin d,
                zVal ((rowA.map zNeg).getD j.1 zZero) * (x j : ℤ) =
                -(∑ j : Fin d, zVal (rowA.getD j.1 zZero) * (x j : ℤ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [list_getD_eq_getElem _ _ _ (by simp [rowA, j.2]), List.getElem_map,
                list_getD_eq_getElem _ _ _ (by simp [rowA, j.2]), zVal_zNeg, neg_mul]
            rw [zVal_zNeg, hneg_sum] at h2
            have := hrow_lin i x
            linarith
          linarith
      · rintro ⟨hlow, hhigh⟩ h ⟨i, hi_d, hmem⟩
        let iF : Fin d := ⟨i, hi_d⟩
        by_cases hi : i < r₂.2.length
        · simp only [hi, ↓reduceIte, List.mem_singleton] at hmem; subst hmem
          rw [hrow_lin iF x]; exact hlow iF hi
        · simp only [hi, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          have h0 := hhigh iF (not_lt.mp hi)
          rcases hmem with rfl | rfl
          · rw [hrow_lin iF x, h0]
          · let rowA := (List.range d).map fun j => rawMatGet A i j
            have hneg_sum : ∑ j : Fin d,
                zVal ((rowA.map zNeg).getD j.1 zZero) * (x j : ℤ) =
                -(∑ j : Fin d, zVal (rowA.getD j.1 zZero) * (x j : ℤ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [list_getD_eq_getElem _ _ _ (by simp [rowA, j.2]), List.getElem_map,
                list_getD_eq_getElem _ _ _ (by simp [rowA, j.2]), zVal_zNeg, neg_mul]
            rw [zVal_zNeg, hneg_sum]
            have := hrow_lin iF x
            linarith
    have hallDvd_iff : ∀ r' : RawLin,
        allRowsDvd d A D r' r₂ = true ↔
          ∀ i : Fin d, i.1 < r₂.2.length → (D : ℤ) ∣ yOf (rawLinToRep d r').base i := by
      intro r'
      simp only [allRowsDvd, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro hall i hi
        have h1 := hall i.1 hi
        have hdvd := (zVal_dvd_iff hD _).mpr h1
        rw [zVal_zSub, hrow_dot i r'.1, hrow_dot i r₂.1] at hdvd
        have heq : (∑ j : Fin d, rawMatToFun d A i j * (rawVecToFun d r'.1 j : ℤ)) -
            (∑ j : Fin d, rawMatToFun d A i j * (rawVecToFun d r₂.1 j : ℤ)) =
            yOf (rawLinToRep d r').base i := by
          simp only [yOf, rawLinToRep_base, mul_sub, Finset.sum_sub_distrib]
        rwa [heq] at hdvd
      · intro hall i hi
        have hi_d : i < d := by omega
        have hdvd := hall ⟨i, hi_d⟩ hi
        refine (zVal_dvd_iff hD _).mp ?_
        rw [zVal_zSub, hrow_dot ⟨i, hi_d⟩ r'.1, hrow_dot ⟨i, hi_d⟩ r₂.1]
        have heq : (∑ j : Fin d, rawMatToFun d A ⟨i, hi_d⟩ j * (rawVecToFun d r'.1 j : ℤ)) -
            (∑ j : Fin d, rawMatToFun d A ⟨i, hi_d⟩ j * (rawVecToFun d r₂.1 j : ℤ)) =
            yOf (rawLinToRep d r').base ⟨i, hi_d⟩ := by
          simp only [yOf, rawLinToRep_base, mul_sub, Finset.sum_sub_distrib]
        rwa [heq]
    have hsplit := rawSplitMod_spec (d := d) hD r₁
    let pieceFn : RawLin → RawSL := fun r' =>
      if allRowsDvd d A D r' r₂ then rawFilterNotAllHalfspacesFn d [r'] (basisHalfspaces d A r₂)
      else [r']
    have hpiece_eval : ∀ r' ∈ rawSplitMod d D r₁,
        SemilinearRep.eval (rawSLToRep d (pieceFn r')) =
          (rawLinToRep d r').eval \ (rawLinToRep d r₂).eval := by
      intro r' hr'
      have hdvd_const : ∀ x ∈ (rawLinToRep d r').eval, ∀ i : Fin d,
          (D : ℤ) ∣ yOf x i ↔ (D : ℤ) ∣ yOf (rawLinToRep d r').base i := by
        intro x hx i
        obtain ⟨v, rfl⟩ := hsplit.2.2.2 (rawLinToRep d r')
          (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr') x hx
        have heq : yOf ((rawLinToRep d r').base + D • v) i =
            yOf (rawLinToRep d r').base i +
              (D : ℤ) * ∑ j : Fin d, rawMatToFun d A i j * (v j : ℤ) := by
          simp only [yOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
            Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact dvd_add_left (dvd_mul_right _ _)
      dsimp only [pieceFn]
      split_ifs with hdvd
      · rw [(rawFilterNotAllHalfspacesFn_spec d [r'] _).1, rawSLToRep_cons, rawSLToRep_nil,
          SemilinearRep.eval_cons, SemilinearRep.eval_nil, Set.union_empty]
        have hall_dvd := (hallDvd_iff r').mp hdvd
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨hx, h, hh, hnot⟩
          refine ⟨hx, fun hxr₂ => ?_⟩
          obtain ⟨hlow, hhigh⟩ := (hchar x).mp hxr₂
          have hall := (hhs_iff x).mpr ⟨fun i hi => (hlow i (by omega)).1,
            fun i hi => hhigh i (by omega)⟩
          exact hnot (hall h hh)
        · rintro ⟨hx, hnotr₂⟩
          refine ⟨hx, ?_⟩
          by_contra hno
          push Not at hno
          obtain ⟨hlow, hhigh⟩ := (hhs_iff x).mp hno
          exact hnotr₂ ((hchar x).mpr ⟨fun i hi => ⟨hlow i (by omega),
            (hdvd_const x hx i).mpr (hall_dvd i (by omega))⟩, fun i hi => hhigh i (by omega)⟩)
      · rw [rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons, SemilinearRep.eval_nil,
          Set.union_empty]
        ext x
        simp only [Set.mem_sdiff]
        refine ⟨fun hx => ⟨hx, fun hxr₂ => ?_⟩, And.left⟩
        obtain ⟨hlow, _⟩ := (hchar x).mp hxr₂
        have hall_dvd : ∀ i : Fin d, i.1 < r₂.2.length → (D : ℤ) ∣ yOf (rawLinToRep d r').base i :=
          fun i hi => (hdvd_const x hx i).mp (hlow i (by omega)).2
        exact hdvd ((hallDvd_iff r').mpr hall_dvd)
    refine ⟨?_, ?_, ?_⟩
    · rw [rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
      ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff]
      constructor
      · rintro ⟨r', hr', hx⟩
        change x ∈ SemilinearRep.eval (rawSLToRep d (pieceFn r')) at hx
        rw [hpiece_eval r' hr'] at hx
        exact ⟨hsplit.1 ▸ SemilinearRep.mem_eval.mpr
          ⟨rawLinToRep d r', by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr', hx.1⟩, hx.2⟩
      · rintro ⟨hx₁, hx₂⟩
        rw [← hsplit.1, SemilinearRep.mem_eval] at hx₁
        rcases hx₁ with ⟨_, hr'_mem, hxr'⟩
        rw [rawSLToRep_eq_map] at hr'_mem
        rcases List.mem_map.mp hr'_mem with ⟨r', hr', rfl⟩
        exact ⟨r', hr', (hpiece_eval r' hr').symm ▸ ⟨hxr', hx₂⟩⟩
    · intro u hu
      rw [rawSLToRep_flatMap] at hu
      rcases List.mem_flatMap.mp hu with ⟨r', hr', hu'⟩
      have hr'_prop : (rawLinToRep d r').IsProper :=
        hsplit.2.1 hr₁ _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr')
      dsimp only at hu'
      split_ifs at hu'
      · exact (rawFilterNotAllHalfspacesFn_spec d [r'] _).2.1
          (fun w hw => by
            simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hw
            exact hw ▸ hr'_prop) u hu'
      · simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hu'
        exact hu' ▸ hr'_prop
    · rw [rawSLToRep_flatMap]
      have hdj := SemilinearRep.isPairwiseDisjoint_iff.mp (hsplit.2.2.1 hr₁)
      rw [rawSLToRep_eq_map] at hdj
      have hpw : (rawSplitMod d D r₁).Pairwise
          (fun a b => Disjoint (rawLinToRep d a).eval (rawLinToRep d b).eval) :=
        (List.pairwise_map (R := fun u₁ u₂ : LinearRep d => Disjoint u₁.eval u₂.eval)).mp hdj
      refine isPairwiseDisjoint_flatMap (dom := fun r' => (rawLinToRep d r').eval) ?_ ?_ hpw
      · intro r' hr' x hx
        change x ∈ SemilinearRep.eval (rawSLToRep d (pieceFn r')) at hx
        rw [hpiece_eval r' hr'] at hx; exact hx.1
      · intro r' hr'
        have hr'_prop : (rawLinToRep d r').IsProper :=
          hsplit.2.1 hr₁ _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hr')
        dsimp only
        split_ifs
        · exact (rawFilterNotAllHalfspacesFn_spec d [r'] _).2.2
            (fun w hw => by
              simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hw
              exact hw ▸ hr'_prop)
            (by rw [rawSLToRep_cons, rawSLToRep_nil]
                exact SemilinearRep.isPairwiseDisjoint_singleton _)
        · rw [rawSLToRep_cons, rawSLToRep_nil]
          exact SemilinearRep.isPairwiseDisjoint_singleton _

/-- Computable difference of a proper `RawLin` minus a list of proper `RawLin`s. -/
def rawProperSdiffListFn (d : ℕ) (r : RawLin) (us : RawSL) : RawSL :=
  us.foldl (fun cur u => cur.flatMap fun s => rawProperSdiffProperFn d s u) [r]

theorem computable₂_rawProperSdiffListFn (d : ℕ) : Computable₂ (rawProperSdiffListFn d) := by
  have hf : Computable (fun p : RawLin × RawSL => p.2) := Computable.snd
  have hg : Computable (fun p : RawLin × RawSL => ([p.1] : RawSL)) :=
    Computable.list_cons.comp Computable.fst (Computable.const ([] : RawSL))
  have hh_body : Computable (fun q : ((RawLin × RawSL) × (RawSL × RawLin)) × RawLin =>
      rawProperSdiffProperFn d q.2 q.1.2.2) :=
    (computable₂_rawProperSdiffProperFn d).comp Computable.snd
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hh : Computable₂ (fun (_ : RawLin × RawSL) (q : RawSL × RawLin) =>
      q.1.flatMap fun s => rawProperSdiffProperFn d s q.2) :=
    Computable.list_flatMap (Computable.fst.comp Computable.snd) hh_body
  exact Computable.list_foldl hf hg hh

private theorem rawProperSdiffListFn_spec {d : ℕ} {r : RawLin}
    (hr : (rawLinToRep d r).IsProper) (us : RawSL) (hus : ∀ u ∈ rawSLToRep d us, u.IsProper) :
    SemilinearRep.eval (rawSLToRep d (rawProperSdiffListFn d r us)) =
      (rawLinToRep d r).eval \ SemilinearRep.eval (rawSLToRep d us) ∧
    (∀ w ∈ rawSLToRep d (rawProperSdiffListFn d r us), w.IsProper) ∧
    SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawProperSdiffListFn d r us)) := by
  suffices ∀ (cur : RawSL), (∀ s ∈ rawSLToRep d cur, s.IsProper) →
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d cur) →
      let res := us.foldl (fun cur u => cur.flatMap fun s => rawProperSdiffProperFn d s u) cur
      SemilinearRep.eval (rawSLToRep d res) =
        SemilinearRep.eval (rawSLToRep d cur) \ SemilinearRep.eval (rawSLToRep d us) ∧
      (∀ w ∈ rawSLToRep d res, w.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d res) by
    have h0 := this [r]
      (fun s hs => by
        simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hs
        exact hs ▸ hr)
      (by rw [rawSLToRep_cons, rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_singleton _)
    simpa [rawProperSdiffListFn, rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons,
      SemilinearRep.eval_nil] using h0
  induction us with
  | nil =>
    intro cur hpc hdc
    exact ⟨by simp [rawSLToRep_nil, SemilinearRep.eval_nil], hpc, hdc⟩
  | cons u us ih =>
    intro cur hpc hdc
    have hu_prop : (rawLinToRep d u).IsProper :=
      hus _ (by rw [rawSLToRep_cons]; exact List.mem_cons_self)
    have hus' : ∀ w ∈ rawSLToRep d us, w.IsProper := fun w hw =>
      hus w (by rw [rawSLToRep_cons]; exact List.mem_cons_of_mem _ hw)
    let cur' := cur.flatMap fun s => rawProperSdiffProperFn d s u
    have hcur'_eval : SemilinearRep.eval (rawSLToRep d cur') =
        SemilinearRep.eval (rawSLToRep d cur) \ (rawLinToRep d u).eval := by
      rw [rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
      ext x
      simp only [Set.mem_iUnion, Set.mem_sdiff]
      constructor
      · rintro ⟨s, hs, hx⟩
        have hs_prop : (rawLinToRep d s).IsProper :=
          hpc _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs)
        rw [(rawProperSdiffProperFn_spec hs_prop hu_prop).1] at hx
        exact ⟨SemilinearRep.mem_eval.mpr ⟨rawLinToRep d s,
          by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs, hx.1⟩, hx.2⟩
      · rintro ⟨hx, hxu⟩
        rw [SemilinearRep.mem_eval, rawSLToRep_eq_map] at hx
        rcases hx with ⟨_, hs', hxs⟩
        rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
        have hs_prop : (rawLinToRep d s).IsProper :=
          hpc _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs)
        refine ⟨s, hs, ?_⟩
        rw [(rawProperSdiffProperFn_spec hs_prop hu_prop).1]
        exact ⟨hxs, hxu⟩
    have hcur'_prop : ∀ w ∈ rawSLToRep d cur', w.IsProper := by
      intro w hw
      rw [rawSLToRep_flatMap] at hw
      rcases List.mem_flatMap.mp hw with ⟨s, hs, hw'⟩
      have hs_prop : (rawLinToRep d s).IsProper :=
        hpc _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs)
      exact (rawProperSdiffProperFn_spec hs_prop hu_prop).2.1 w hw'
    have hcur'_disj : SemilinearRep.IsPairwiseDisjoint (rawSLToRep d cur') := by
      rw [rawSLToRep_flatMap]
      have hpw : cur.Pairwise
          (fun s₁ s₂ => Disjoint (rawLinToRep d s₁).eval (rawLinToRep d s₂).eval) :=
        (List.pairwise_map (R := fun u₁ u₂ : LinearRep d => Disjoint u₁.eval u₂.eval)).mp
          (by rw [← rawSLToRep_eq_map]; exact SemilinearRep.isPairwiseDisjoint_iff.mp hdc)
      refine isPairwiseDisjoint_flatMap (dom := fun s => (rawLinToRep d s).eval) ?_ ?_ hpw
      · intro s hs x hx
        have hs_prop : (rawLinToRep d s).IsProper :=
          hpc _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs)
        rw [(rawProperSdiffProperFn_spec hs_prop hu_prop).1] at hx; exact hx.1
      · intro s hs
        have hs_prop : (rawLinToRep d s).IsProper :=
          hpc _ (by rw [rawSLToRep_eq_map]; exact List.mem_map_of_mem hs)
        exact (rawProperSdiffProperFn_spec hs_prop hu_prop).2.2
    have hih := ih hus' cur' hcur'_prop hcur'_disj
    refine ⟨?_, hih.2.1, hih.2.2⟩
    change SemilinearRep.eval (rawSLToRep d (us.foldl _ cur')) = _
    rw [hih.1, hcur'_eval, rawSLToRep_cons, SemilinearRep.eval_cons, Set.sdiff_sdiff]

/-- Total computable Ito disjoint proper decomposition on `RawSL`. -/
def rawItoDecompFn (d : ℕ) (S : RawSL) : RawSL :=
  (rawProperizeFn d S).foldl (fun acc r => rawProperSdiffListFn d r acc ++ acc) []

theorem computable_rawItoDecompFn (d : ℕ) : Computable (rawItoDecompFn d) := by
  have hg : Computable (fun _ : RawSL => ([] : RawSL)) := Computable.const ([] : RawSL)
  have hh_diff : Computable (fun p : RawSL × (RawSL × RawLin) =>
      rawProperSdiffListFn d p.2.2 p.2.1) :=
    (computable₂_rawProperSdiffListFn d).comp
      (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)
  have hh : Computable₂ (fun (_ : RawSL) (q : RawSL × RawLin) =>
      rawProperSdiffListFn d q.2 q.1 ++ q.1) :=
    Computable.list_append.comp hh_diff (Computable.fst.comp Computable.snd)
  exact Computable.list_foldl (computable_rawProperizeFn d) hg hh

/-- **Effective Ito's Theorem (1969)** (cited in Section 3, `main.tex:543-545`): for every
dimension `d`, there exists a computable function `f : RawSL → RawSL` transforming any raw
semilinear representation `S` into an equivalent representation of pairwise-disjoint proper
(simple) linear sets. -/
theorem exists_computable_rawDisjointProper (d : ℕ) :
    ∃ f : RawSL → RawSL, Computable f ∧
      ∀ S : RawSL,
        let rs := rawSLToRep d (f S)
        SemilinearRep.eval rs = SemilinearRep.eval (rawSLToRep d S) ∧
        (∀ r ∈ rs, r.IsProper) ∧
        SemilinearRep.IsPairwiseDisjoint rs := by
  refine ⟨rawItoDecompFn d, computable_rawItoDecompFn d, fun S => ?_⟩
  obtain ⟨hP_eval, hP_prop⟩ := rawProperizeFn_spec d S
  suffices ∀ (L acc : RawSL), (∀ r ∈ rawSLToRep d L, r.IsProper) →
      (∀ u ∈ rawSLToRep d acc, u.IsProper) → SemilinearRep.IsPairwiseDisjoint (rawSLToRep d acc) →
      let res := L.foldl (fun acc r => rawProperSdiffListFn d r acc ++ acc) acc
      SemilinearRep.eval (rawSLToRep d res) =
        SemilinearRep.eval (rawSLToRep d L) ∪ SemilinearRep.eval (rawSLToRep d acc) ∧
      (∀ w ∈ rawSLToRep d res, w.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d res) by
    have h0 := this (rawProperizeFn d S) [] hP_prop
      (fun _ hu => by rw [rawSLToRep_nil] at hu; cases hu)
      (by rw [rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_nil)
    refine ⟨?_, h0.2.1, h0.2.2⟩
    simpa [rawItoDecompFn, rawSLToRep_nil, SemilinearRep.eval_nil, hP_eval] using h0.1
  intro L
  induction L with
  | nil =>
    intro acc _ hpa hda
    exact ⟨by simp [rawSLToRep_nil, SemilinearRep.eval_nil], hpa, hda⟩
  | cons r rest ih =>
    intro acc hL hpa hda
    have hr_prop : (rawLinToRep d r).IsProper :=
      hL _ (by rw [rawSLToRep_cons]; exact List.mem_cons_self)
    have hrest_prop : ∀ u ∈ rawSLToRep d rest, u.IsProper := fun u hu =>
      hL u (by rw [rawSLToRep_cons]; exact List.mem_cons_of_mem _ hu)
    obtain ⟨hd_eval, hd_prop, hd_disj⟩ := rawProperSdiffListFn_spec hr_prop acc hpa
    let acc' := rawProperSdiffListFn d r acc ++ acc
    have hacc'_prop : ∀ w ∈ rawSLToRep d acc', w.IsProper := fun w hw => by
      rw [rawSLToRep_append] at hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact hd_prop w h1
      · exact hpa w h2
    have hacc'_disj : SemilinearRep.IsPairwiseDisjoint (rawSLToRep d acc') := by
      rw [rawSLToRep_append, SemilinearRep.isPairwiseDisjoint_iff, List.pairwise_append]
      refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp hd_disj,
        SemilinearRep.isPairwiseDisjoint_iff.mp hda, fun u₁ hu₁ u₂ hu₂ => ?_⟩
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hm₁ : x ∈ SemilinearRep.eval (rawSLToRep d (rawProperSdiffListFn d r acc)) :=
        SemilinearRep.mem_eval.mpr ⟨u₁, hu₁, hx₁⟩
      rw [hd_eval] at hm₁
      exact hm₁.2 (SemilinearRep.mem_eval.mpr ⟨u₂, hu₂, hx₂⟩)
    have hih := ih acc' hrest_prop hacc'_prop hacc'_disj
    refine ⟨?_, hih.2.1, hih.2.2⟩
    change SemilinearRep.eval (rawSLToRep d (rest.foldl _ acc')) = _
    rw [hih.1, rawSLToRep_append, SemilinearRep.eval_append, hd_eval, Set.sdiff_union_self,
      rawSLToRep_cons, SemilinearRep.eval_cons]
    ext x; simp [or_left_comm, or_assoc]

/-! ### Effective Section 3 Decomposition Proposition (`main.tex:532`) -/

/-- **Effective Proposition (`main.tex:532`)**: Let `ℱ` be a language family whose languages over
`Fin d` are represented by `Primcodable` codes `Code` with a computable Parikh representation
`parikhFn`. There exists a computable function `decompFn : Code → RawSL` producing, for each code
`c`, a finite list of pairwise-disjoint proper (simple) linear sets `rs = rawSLToRep d (decompFn c)`
whose union is `parikhImage (decode c)` and such that every piece
`L_r = { w ∈ decode c | parikh w ∈ r.eval }` belongs to `F̂_NCM(ℱ)` (partitioning `decode c` into
pairwise-disjoint languages). -/
theorem prop_disjoint_simple_decomp_effective {ℱ : LanguageFamily}
    {Code : Type} [Primcodable Code] {d : ℕ}
    (decode : Code → Language (Fin d))
    (hsound : ∀ c, decode c ∈ ℱ.mem (Fin d))
    (parikhFn : Code → RawSL)
    (hcomp : Computable parikhFn)
    (hspec : ∀ c, SemilinearRep.eval (rawSLToRep d (parikhFn c)) = parikhImage (decode c)) :
    ∃ decompFn : Code → RawSL, Computable decompFn ∧
      ∀ c : Code,
        let rs := rawSLToRep d (decompFn c)
        SemilinearRep.eval rs = parikhImage (decode c) ∧
        (∀ r ∈ rs, r.IsProper) ∧
        SemilinearRep.IsPairwiseDisjoint rs ∧
        (∀ r ∈ rs,
          ({ w ∈ decode c | parikh w ∈ r.eval } : Language (Fin d)) ∈
            (aflNcmClosure ℱ).mem (Fin d)) ∧
        (rs.Pairwise fun r₁ r₂ =>
          Disjoint ({ w ∈ decode c | parikh w ∈ r₁.eval } : Set (List (Fin d)))
            ({ w ∈ decode c | parikh w ∈ r₂.eval } : Set (List (Fin d)))) ∧
        (∀ w : List (Fin d), w ∈ decode c ↔ ∃ r ∈ rs, w ∈ decode c ∧ parikh w ∈ r.eval) := by
  obtain ⟨f, hf, hf_spec⟩ := exists_computable_rawDisjointProper d
  refine ⟨fun c => f (parikhFn c), hf.comp hcomp, fun c => ?_⟩
  obtain ⟨heval, hprop, hdisj⟩ := hf_spec (parikhFn c)
  rw [hspec c] at heval
  refine ⟨heval, hprop, hdisj, ?_, ?_, ?_⟩
  · intro r _
    have hL_mem : decode c ∈ (aflNcmClosure ℱ).mem (Fin d) := le_aflNcmClosure ℱ (Fin d) (hsound c)
    have hpre_ncm : ({ w : List (Fin d) | parikh w ∈ r.eval } : Language (Fin d)) ∈
        ncmFamily.mem (Fin d) := by
      simpa using preimage_parikh_linearRep_mem_ncmFamily (Equiv.refl (Fin d)) r
    exact aflNcmClosure_inter_ncm hL_mem hpre_ncm
  · exact (SemilinearRep.isPairwiseDisjoint_iff.mp hdisj).imp fun hdj =>
      Set.disjoint_left.mpr fun w hw₁ hw₂ => by
        rw [Set.mem_ofPred_eq] at hw₁ hw₂
        exact Set.disjoint_left.mp hdj hw₁.2 hw₂.2
  · intro w
    constructor
    · intro hw
      have hv : parikh w ∈ parikhImage (decode c) := mem_parikhImage.mpr ⟨w, hw, rfl⟩
      rw [← heval, SemilinearRep.mem_eval] at hv
      rcases hv with ⟨r, hr, hvr⟩
      exact ⟨r, hr, hw, hvr⟩
    · rintro ⟨_, _, hw, _⟩; exact hw

/-- Specialization of `prop_disjoint_simple_decomp_effective` to any `EffectiveTrio ℱ`
(with `effRegTrio` providing a concrete non-vacuity witness). -/
theorem prop_disjoint_simple_decomp_effectiveTrio {ℱ : LanguageFamily}
    (E : EffectiveTrio ℱ) (d : ℕ) :
    let _ := E.primcodable d
    ∃ decompFn : E.Code d → RawSL, Computable decompFn ∧
      ∀ c : E.Code d,
        let rs := rawSLToRep d (decompFn c)
        SemilinearRep.eval rs = parikhImage (E.decode c) ∧
        (∀ r ∈ rs, r.IsProper) ∧
        SemilinearRep.IsPairwiseDisjoint rs ∧
        (∀ r ∈ rs,
          ({ w ∈ E.decode c | parikh w ∈ r.eval } : Language (Fin d)) ∈
            (aflNcmClosure ℱ).mem (Fin d)) ∧
        (rs.Pairwise fun r₁ r₂ =>
          Disjoint ({ w ∈ E.decode c | parikh w ∈ r₁.eval } : Set (List (Fin d)))
            ({ w ∈ E.decode c | parikh w ∈ r₂.eval } : Set (List (Fin d)))) ∧
        (∀ w : List (Fin d), w ∈ E.decode c ↔ ∃ r ∈ rs, w ∈ E.decode c ∧ parikh w ∈ r.eval) := by
  let _ := E.primcodable d
  exact prop_disjoint_simple_decomp_effective E.decode E.sound (E.parikhFn d)
    (E.computable_parikhFn d) E.parikhFn_spec

end Papers.arxiv_2212_01301
