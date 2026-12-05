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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness and Totality of Computable Raw Half-Space Cutting

This module proves termination, exactness, properness preservation, and pairwise disjointness
for the worklist-based computable half-space cutter `rawCutHalfspaceFn` built on `cutExpand`
from `EffectiveItoBase`.

## Main definitions

- `rawCutHalfspaceFn`: total computable half-space cutter `CutTask → RawSL`.

## Main results

- `computable_rawCutHalfspaceFn`: `Computable (rawCutHalfspaceFn d)`.
- `rawCutHalfspaceFn_spec`: exact evaluation (`cutTaskSet`), properness preservation, and
  pairwise disjointness of `rawCutHalfspaceFn d`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability

private lemma rawLinToRep_periods_len (d : ℕ) (r : RawLin) :
    (rawLinToRep d r).periods.length = r.2.length := by
  rw [rawLinToRep_periods, List.length_map]

private lemma rawLinToRep_periods_getElem (d : ℕ) (r : RawLin)
    (i : Fin (rawLinToRep d r).periods.length) :
    (rawLinToRep d r).periods[i] = rawVecToFun d (r.2.getD i.1 []) := by
  have hi : i.1 < r.2.length := by
    have h1 := i.2; have h2 := rawLinToRep_periods_len d r; omega
  have h1 : (rawLinToRep d r).periods[i] = (r.2.map (rawVecToFun d))[i.1]'(by simpa) := by
    have hper := rawLinToRep_periods d r
    have hget : (rawLinToRep d r).periods.getD i.1 0 = (r.2.map (rawVecToFun d)).getD i.1 0 :=
      congrArg (fun l => l.getD i.1 0) hper
    rw [list_getD_eq_getElem _ _ _ i.2, list_getD_eq_getElem _ _ _ (by simpa)] at hget
    exact hget
  rw [h1, List.getElem_map, list_getD_eq_getElem _ _ _ hi]

/-! ### Generic Worklist-Children Induction Lemma -/

private theorem worklistFix_children_run {d : ℕ} (cs : List CutTask)
    (hcs : ∀ t ∈ cs, ∀ acc : RawSL, ∃ out : RawSL,
      out ++ acc ∈ worklistFix (cutExpand d) ([t], acc) ∧
      SemilinearRep.eval (rawSLToRep d out) = cutTaskSet d t ∧
      ((rawLinToRep d t.1).IsProper → ∀ u ∈ rawSLToRep d out, u.IsProper) ∧
      ((rawLinToRep d t.1).IsProper → SemilinearRep.IsPairwiseDisjoint (rawSLToRep d out))) :
    ∀ acc : RawSL, ∃ out : RawSL,
      out ++ acc ∈ worklistFix (cutExpand d) (cs, acc) ∧
      SemilinearRep.eval (rawSLToRep d out) = ⋃ t ∈ cs, cutTaskSet d t ∧
      ((∀ t ∈ cs, (rawLinToRep d t.1).IsProper) → ∀ u ∈ rawSLToRep d out, u.IsProper) ∧
      ((∀ t ∈ cs, (rawLinToRep d t.1).IsProper) →
        cs.Pairwise (fun t₁ t₂ => Disjoint (cutTaskSet d t₁) (cutTaskSet d t₂)) →
        SemilinearRep.IsPairwiseDisjoint (rawSLToRep d out)) := by
  induction cs with
  | nil =>
    intro acc
    refine ⟨[], by simpa using worklistFix_nil (cutExpand d) acc,
      by simp [rawSLToRep_nil, SemilinearRep.eval_nil],
      fun _ u hu => (by rw [rawSLToRep_nil] at hu; cases hu),
      fun _ _ => (by rw [rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_nil)⟩
  | cons t rest ih =>
    intro acc
    obtain ⟨out₁, hmem₁, heval₁, hprop₁, hdisj₁⟩ := hcs t List.mem_cons_self acc
    obtain ⟨out₂, hmem₂, heval₂, hprop₂, hdisj₂⟩ :=
      ih (fun s hs => hcs s (List.mem_cons_of_mem _ hs)) (out₁ ++ acc)
    refine ⟨out₂ ++ out₁, ?_, ?_, ?_, ?_⟩
    · have happ : worklistFix (cutExpand d) (t :: rest, acc) =
          worklistFix (cutExpand d) (rest, out₁ ++ acc) := by
        simpa using worklistFix_append (cutExpand d) (l₁ := [t]) (l₂ := rest) hmem₁
      rw [happ, List.append_assoc]
      exact hmem₂
    · rw [rawSLToRep_append, SemilinearRep.eval_append, heval₂, heval₁]
      ext v; simp [or_comm]
    · intro hall u hu
      rw [rawSLToRep_append] at hu
      rcases List.mem_append.mp hu with h2 | h1
      · exact hprop₂ (fun s hs => hall s (List.mem_cons_of_mem _ hs)) u h2
      · exact hprop₁ (hall t List.mem_cons_self) u h1
    · intro hall hpw
      rw [List.pairwise_cons] at hpw
      rw [rawSLToRep_append, SemilinearRep.isPairwiseDisjoint_iff, List.pairwise_append]
      refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp
          (hdisj₂ (fun s hs => hall s (List.mem_cons_of_mem _ hs)) hpw.2),
        SemilinearRep.isPairwiseDisjoint_iff.mp (hdisj₁ (hall t List.mem_cons_self)), ?_⟩
      intro u₂ hu₂ u₁ hu₁
      rw [Set.disjoint_left]
      intro x hx₂ hx₁
      have hm₂ : x ∈ ⋃ s ∈ rest, cutTaskSet d s := by
        rw [← heval₂]; exact SemilinearRep.mem_eval.mpr ⟨u₂, hu₂, hx₂⟩
      have hm₁ : x ∈ cutTaskSet d t := by
        rw [← heval₁]; exact SemilinearRep.mem_eval.mpr ⟨u₁, hu₁, hx₁⟩
      simp only [Set.mem_iUnion] at hm₂
      rcases hm₂ with ⟨s, hs, hxs⟩
      exact Set.disjoint_left.mp (hpw.1 s hs) hm₁ hxs

/-! ### Coordinate-Slice Lemmas (Shared by Negative-Only and Positive-Only Branches) -/

private theorem rawLin_slice_periodLin {d n : ℕ} (r : RawLin) (hrlen : r.2.length = n + 1)
    (j : Fin (n + 1)) (m : ℕ) (y : Fin n → ℕ) :
    let r' : RawLin := (rawVecAdd d r.1 (rawVecScale d m (r.2.getD j.1 [])),
      listEraseAt [] (n + 1) r.2 j.1)
    have hlen' : (rawLinToRep d r').periods.length = n := by
      rw [rawLinToRep_periods_len]; exact listEraseAt_length [] r.2 j
    have hlen : (rawLinToRep d r).periods.length = n + 1 := by
      rw [rawLinToRep_periods_len, hrlen]
    (rawLinToRep d r').base + (rawLinToRep d r').periodLin (y ∘ finCongr hlen') =
      (rawLinToRep d r).base + (rawLinToRep d r).periodLin ((j.insertNth m y) ∘ finCongr hlen) := by
  intro r' hlen' hlen
  rw [LinearRep.periodLin_apply, LinearRep.periodLin_apply]
  have hbase : (rawLinToRep d r').base =
      (rawLinToRep d r).base + m • rawVecToFun d (r.2.getD j.1 []) := by
    rw [rawLinToRep_base, rawLinToRep_base, rawVecToFun_add, rawVecToFun_scale]
  rw [hbase, add_assoc]
  congr 1
  let g : Fin (n + 1) → (Fin d → ℕ) := fun k =>
    (j.insertNth (α := fun _ => ℕ) m y k) • rawVecToFun d (r.2.getD k.1 [])
  have hsum_rhs : ∑ i : Fin (rawLinToRep d r).periods.length,
        ((j.insertNth m y) ∘ finCongr hlen) i • (rawLinToRep d r).periods[i] =
      m • rawVecToFun d (r.2.getD j.1 []) +
        ∑ t : Fin n, y t • rawVecToFun d (r.2.getD (j.succAbove t).1 []) := by
    have hrew : ∑ i : Fin (rawLinToRep d r).periods.length,
          ((j.insertNth m y) ∘ finCongr hlen) i • (rawLinToRep d r).periods[i] =
        ∑ k : Fin (n + 1), g k := by
      refine Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => ?_
      rw [rawLinToRep_periods_getElem d r i]
      rfl
    rw [hrew, Fin.sum_univ_succAbove g j]
    simp [g]
  rw [hsum_rhs]
  congr 1
  refine Finset.sum_equiv (finCongr hlen') (by simp) fun i _ => ?_
  rw [rawLinToRep_periods_getElem d r' i]
  have hget := listEraseAt_getD [] r.2 j (finCongr hlen' i)
  exact congrArg (fun v => y (finCongr hlen' i) • rawVecToFun d v) hget

private theorem rawLin_slice_isProper {d n : ℕ} {r : RawLin} (hr : (rawLinToRep d r).IsProper)
    (hrlen : r.2.length = n + 1) (j : Fin (n + 1)) (m : ℕ) :
    (rawLinToRep d (rawVecAdd d r.1 (rawVecScale d m (r.2.getD j.1 [])),
      listEraseAt [] (n + 1) r.2 j.1)).IsProper := by
  let r' : RawLin := (rawVecAdd d r.1 (rawVecScale d m (r.2.getD j.1 [])),
    listEraseAt [] (n + 1) r.2 j.1)
  have hlen' : (rawLinToRep d r').periods.length = n := by
    rw [rawLinToRep_periods_len]; exact listEraseAt_length [] r.2 j
  have hlen : (rawLinToRep d r).periods.length = n + 1 := by
    rw [rawLinToRep_periods_len, hrlen]
  change (rawLinToRep d r').IsProper
  rw [LinearRep.isProper_iff]
  intro f₁ f₂ hlin
  have heq : (rawLinToRep d r').periodLin (fun i => f₁ i) =
      (rawLinToRep d r').periodLin (fun i => f₂ i) := by
    simpa [LinearRep.periodLin_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype] using hlin
  have hadd := congrArg ((rawLinToRep d r').base + ·) heq
  have hf1 : (fun i => f₁ i) =
      (fun t : Fin n => f₁ ((finCongr hlen').symm t)) ∘ finCongr hlen' := by
    funext i; simp
  have hf2 : (fun i => f₂ i) =
      (fun t : Fin n => f₂ ((finCongr hlen').symm t)) ∘ finCongr hlen' := by
    funext i; simp
  rw [hf1, hf2, rawLin_slice_periodLin r hrlen j m, rawLin_slice_periodLin r hrlen j m] at hadd
  have hpinj := LinearRep.periodLin_injective hr (add_left_cancel hadd)
  ext i
  let t : Fin n := finCongr hlen' i
  have hval := congrFun hpinj ((finCongr hlen).symm (j.succAbove t))
  simpa [t] using hval

private theorem cutTaskSet_slice {d n : ℕ} (r : RawLin) (hrlen : r.2.length = n + 1)
    (c : ZPair) (a : List ZPair) (j : Fin (n + 1)) (m : ℕ) :
    have hlen : (rawLinToRep d r).periods.length = n + 1 := by
      rw [rawLinToRep_periods_len, hrlen]
    cutTaskSet d ((rawVecAdd d r.1 (rawVecScale d m (r.2.getD j.1 [])),
      listEraseAt [] (n + 1) r.2 j.1), zAdd c (zMul (a.getD j.1 zZero) (m, 0)),
      listEraseAt zZero (n + 1) a j.1) =
    { v | ∃ x : Fin (rawLinToRep d r).periods.length → ℕ,
        x ((finCongr hlen).symm j) = m ∧
        v = (rawLinToRep d r).base + (rawLinToRep d r).periodLin x ∧
        0 ≤ zVal c + ∑ i : Fin (rawLinToRep d r).periods.length,
          zVal (a.getD i.1 zZero) * (x i : ℤ) } := by
  intro hlen
  let r' : RawLin := (rawVecAdd d r.1 (rawVecScale d m (r.2.getD j.1 [])),
    listEraseAt [] (n + 1) r.2 j.1)
  have hlen' : (rawLinToRep d r').periods.length = n := by
    rw [rawLinToRep_periods_len]; exact listEraseAt_length [] r.2 j
  have hsum_ins : ∀ y : Fin n → ℕ,
      ∑ i : Fin (rawLinToRep d r).periods.length,
        zVal (a.getD i.1 zZero) * (((j.insertNth m y) ∘ finCongr hlen) i : ℤ) =
      zVal (a.getD j.1 zZero) * (m : ℤ) +
        ∑ i : Fin (rawLinToRep d r').periods.length,
          zVal ((listEraseAt zZero (n + 1) a j.1).getD i.1 zZero) *
            ((y ∘ finCongr hlen') i : ℤ) := by
    intro y
    let g : Fin (n + 1) → ℤ := fun k =>
      zVal (a.getD k.1 zZero) * ((j.insertNth (α := fun _ => ℕ) m y k : ℕ) : ℤ)
    have h1 : ∑ i : Fin (rawLinToRep d r).periods.length,
          zVal (a.getD i.1 zZero) * (((j.insertNth m y) ∘ finCongr hlen) i : ℤ) =
        ∑ k : Fin (n + 1), g k :=
      Finset.sum_equiv (finCongr hlen) (by simp) fun _ _ => rfl
    rw [h1, Fin.sum_univ_succAbove g j]
    simp only [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    refine (Finset.sum_equiv (finCongr hlen') (by simp) fun i _ => ?_).symm
    have hget := listEraseAt_getD zZero a j (finCongr hlen' i)
    simp only [Function.comp_apply, finCongr_apply, Fin.val_cast] at hget ⊢
    rw [hget]
  ext v
  simp only [mem_cutTaskSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl, hy_le⟩
    let y' : Fin n → ℕ := y ∘ (finCongr hlen').symm
    have hy_eq : y = y' ∘ finCongr hlen' := by funext i; simp [y']
    refine ⟨(j.insertNth m y') ∘ finCongr hlen, by simp, ?_, ?_⟩
    · rw [hy_eq]; exact rawLin_slice_periodLin r hrlen j m y'
    · rw [hsum_ins y']
      rw [zVal_zAdd, zVal_zMul, zVal_nat, hy_eq] at hy_le
      linarith
  · rintro ⟨x, hxj, rfl, hx_le⟩
    let y' : Fin n → ℕ := fun t => x ((finCongr hlen).symm (j.succAbove t))
    have hins : (j.insertNth m y') ∘ finCongr hlen = x := by
      funext i
      have hiF : finCongr hlen i = j ∨ ∃ t : Fin n, finCongr hlen i = j.succAbove t := by
        by_cases h : finCongr hlen i = j
        · exact Or.inl h
        · exact Or.inr ((Fin.exists_succAbove_eq h).imp fun _ ht => ht.symm)
      rcases hiF with heq | ⟨t, heq⟩
      · simp only [Function.comp_apply, heq, Fin.insertNth_apply_same]
        have hi_j : i = (finCongr hlen).symm j := (finCongr hlen).injective (by simp [heq])
        rw [hi_j, hxj]
      · simp only [Function.comp_apply, heq, Fin.insertNth_apply_succAbove, y']
        congr 1; exact (finCongr hlen).injective (by simp [heq])
    refine ⟨y' ∘ finCongr hlen', ?_, ?_⟩
    · have hpl := rawLin_slice_periodLin (d := d) r hrlen j m y'
      dsimp only at hpl
      rw [hins] at hpl
      exact hpl.symm
    · have hsi := hsum_ins y'
      rw [hins] at hsi
      rw [zVal_zAdd, zVal_zMul, zVal_nat]
      linarith

/-! ### Symmetric Shearing Lemmas (Shared by Region A and Region B) -/

/-- Generic single-coordinate shear: replaces period `b` with `v • p_a + u • p_b` and shifts base
by `sa • p_a + sb • p_b`. -/
private theorem rawLin_shear_periodLin {d k : ℕ} (r : RawLin) (hrlen : r.2.length = k)
    (aIdx bIdx : Fin k) (hab : aIdx ≠ bIdx) (u v sa sb : ℕ)
    (baseVec : RawVec)
    (hbase_eq : rawVecToFun d baseVec =
      rawVecToFun d r.1 + sa • rawVecToFun d (r.2.getD aIdx.1 []) +
        sb • rawVecToFun d (r.2.getD bIdx.1 []))
    (combVec : RawVec)
    (hcomb_eq : rawVecToFun d combVec =
      v • rawVecToFun d (r.2.getD aIdx.1 []) + u • rawVecToFun d (r.2.getD bIdx.1 []))
    (y : Fin k → ℕ) :
    let rS : RawLin := (baseVec, listSetAt [] k r.2 bIdx.1 combVec)
    have hlen : (rawLinToRep d r).periods.length = k := by rw [rawLinToRep_periods_len, hrlen]
    have hlenS : (rawLinToRep d rS).periods.length = k := by
      rw [rawLinToRep_periods_len]; exact listSetAt_length [] k r.2 bIdx.1 combVec
    (rawLinToRep d rS).base + (rawLinToRep d rS).periodLin (y ∘ finCongr hlenS) =
      (rawLinToRep d r).base + (rawLinToRep d r).periodLin
        ((fun t : Fin k =>
            if t = aIdx then sa + v * y bIdx + y aIdx
            else if t = bIdx then sb + u * y bIdx
            else y t) ∘ finCongr hlen) := by
  intro rS hlen hlenS
  have hget_rS : ∀ t : Fin k,
      (rawLinToRep d rS).periods[(finCongr hlenS).symm t] =
        if t = bIdx then v • rawVecToFun d (r.2.getD aIdx.1 []) +
            u • rawVecToFun d (r.2.getD bIdx.1 [])
        else rawVecToFun d (r.2.getD t.1 []) := by
    intro t
    rw [rawLinToRep_periods_getElem d rS ((finCongr hlenS).symm t)]
    have hset := listSetAt_getD [] r.2 bIdx.1 combVec t
    change rawVecToFun d ((listSetAt [] k r.2 bIdx.1 combVec).getD t.1 []) = _
    rw [hset]
    by_cases ht : t = bIdx
    · subst ht; simp [hcomb_eq]
    · have hne : t.1 ≠ bIdx.1 := fun h => ht (Fin.ext h)
      simp [ht, hne]
  ext coord
  rw [LinearRep.periodLin_apply, LinearRep.periodLin_apply]
  have hbase_rS : (rawLinToRep d rS).base =
      (rawLinToRep d r).base + sa • rawVecToFun d (r.2.getD aIdx.1 []) +
        sb • rawVecToFun d (r.2.getD bIdx.1 []) := by
    rw [rawLinToRep_base, rawLinToRep_base]; exact hbase_eq
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbase_rS]
  rw [add_assoc, add_assoc]
  congr 1
  have hLHS : ∑ i : Fin (rawLinToRep d rS).periods.length,
        (y ∘ finCongr hlenS) i * (rawLinToRep d rS).periods[i] coord =
      y aIdx * rawVecToFun d (r.2.getD aIdx.1 []) coord +
      y bIdx * (v * rawVecToFun d (r.2.getD aIdx.1 []) coord +
        u * rawVecToFun d (r.2.getD bIdx.1 []) coord) +
      ∑ t ∈ (Finset.univ.erase aIdx).erase bIdx,
        y t * rawVecToFun d (r.2.getD t.1 []) coord := by
    have h1 : ∑ i : Fin (rawLinToRep d rS).periods.length,
          (y ∘ finCongr hlenS) i * (rawLinToRep d rS).periods[i] coord =
        ∑ t : Fin k, y t * (rawLinToRep d rS).periods[(finCongr hlenS).symm t] coord :=
      Finset.sum_equiv (finCongr hlenS) (by simp) fun i _ => by
        simp only [Function.comp_apply]
        congr 2
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ aIdx),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ bIdx⟩),
      hget_rS aIdx, hget_rS bIdx]
    simp only [hab, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : t ≠ bIdx := (Finset.mem_erase.mp ht).1
    rw [hget_rS t]; simp [hne]
  have hRHS : ∑ i : Fin (rawLinToRep d r).periods.length,
        ((fun t : Fin k =>
            if t = aIdx then sa + v * y bIdx + y aIdx
            else if t = bIdx then sb + u * y bIdx
            else y t) ∘ finCongr hlen) i * (rawLinToRep d r).periods[i] coord =
      (sa + v * y bIdx + y aIdx) * rawVecToFun d (r.2.getD aIdx.1 []) coord +
      (sb + u * y bIdx) * rawVecToFun d (r.2.getD bIdx.1 []) coord +
      ∑ t ∈ (Finset.univ.erase aIdx).erase bIdx,
        y t * rawVecToFun d (r.2.getD t.1 []) coord := by
    have h1 : ∑ i : Fin (rawLinToRep d r).periods.length,
          ((fun t : Fin k =>
              if t = aIdx then sa + v * y bIdx + y aIdx
              else if t = bIdx then sb + u * y bIdx
              else y t) ∘ finCongr hlen) i * (rawLinToRep d r).periods[i] coord =
        ∑ t : Fin k,
          (if t = aIdx then sa + v * y bIdx + y aIdx
           else if t = bIdx then sb + u * y bIdx
           else y t) * rawVecToFun d (r.2.getD t.1 []) coord :=
      Finset.sum_equiv (finCongr hlen) (by simp) fun i _ => by
        rw [rawLinToRep_periods_getElem d r i]; rfl
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ aIdx),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ bIdx⟩)]
    simp only [hab.symm, ↓reduceIte, ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hnb : t ≠ bIdx := (Finset.mem_erase.mp ht).1
    have hna : t ≠ aIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp [hna, hnb]
  rw [hLHS, hRHS]
  ring

private theorem rawLin_shear_isProper {d k : ℕ} {r : RawLin} (hr : (rawLinToRep d r).IsProper)
    (hrlen : r.2.length = k) (aIdx bIdx : Fin k) (hab : aIdx ≠ bIdx) {u : ℕ} (hu : 0 < u)
    (v sa sb : ℕ) (baseVec : RawVec)
    (hbase_eq : rawVecToFun d baseVec =
      rawVecToFun d r.1 + sa • rawVecToFun d (r.2.getD aIdx.1 []) +
        sb • rawVecToFun d (r.2.getD bIdx.1 []))
    (combVec : RawVec)
    (hcomb_eq : rawVecToFun d combVec =
      v • rawVecToFun d (r.2.getD aIdx.1 []) + u • rawVecToFun d (r.2.getD bIdx.1 [])) :
    (rawLinToRep d (baseVec, listSetAt [] k r.2 bIdx.1 combVec)).IsProper := by
  let rS : RawLin := (baseVec, listSetAt [] k r.2 bIdx.1 combVec)
  have hlen : (rawLinToRep d r).periods.length = k := by rw [rawLinToRep_periods_len, hrlen]
  have hlenS : (rawLinToRep d rS).periods.length = k := by
    rw [rawLinToRep_periods_len]; exact listSetAt_length [] k r.2 bIdx.1 combVec
  rw [LinearRep.isProper_iff]
  intro f₁ f₂ hlin
  have heq : (rawLinToRep d rS).periodLin (fun t => f₁ t) =
      (rawLinToRep d rS).periodLin (fun t => f₂ t) := by
    simpa [LinearRep.periodLin_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype] using hlin
  have hadd := congrArg ((rawLinToRep d rS).base + ·) heq
  let y₁ : Fin k → ℕ := fun t => f₁ ((finCongr hlenS).symm t)
  let y₂ : Fin k → ℕ := fun t => f₂ ((finCongr hlenS).symm t)
  have hf1 : (fun i => f₁ i) = y₁ ∘ finCongr hlenS := by funext i; simp [y₁]
  have hf2 : (fun i => f₂ i) = y₂ ∘ finCongr hlenS := by funext i; simp [y₂]
  rw [hf1, hf2,
    rawLin_shear_periodLin r hrlen aIdx bIdx hab u v sa sb baseVec hbase_eq combVec hcomb_eq y₁,
    rawLin_shear_periodLin r hrlen aIdx bIdx hab u v sa sb baseVec hbase_eq combVec hcomb_eq y₂]
    at hadd
  have hpinj := LinearRep.periodLin_injective hr (add_left_cancel hadd)
  have hb_eq : y₁ bIdx = y₂ bIdx := by
    have hv := congrFun hpinj ((finCongr hlen).symm bIdx)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hab.symm, ↓reduceIte] at hv
    exact Nat.eq_of_mul_eq_mul_left hu (add_left_cancel hv)
  have ha_eq : y₁ aIdx = y₂ aIdx := by
    have hv := congrFun hpinj ((finCongr hlen).symm aIdx)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, ↓reduceIte] at hv
    have hsub : v * y₁ bIdx + y₁ aIdx = v * y₂ bIdx + y₂ aIdx := by omega
    rw [hb_eq] at hsub; exact add_left_cancel hsub
  ext i
  have ht : ∀ t : Fin k, y₁ t = y₂ t := fun t => by
    by_cases hta : t = aIdx
    · subst hta; exact ha_eq
    · by_cases htb : t = bIdx
      · subst htb; exact hb_eq
      · have hv := congrFun hpinj ((finCongr hlen).symm t)
        simpa [hta, htb] using hv
  simpa [y₁, y₂] using ht (finCongr hlenS i)

/-- Generic sheared task set characterization (covers both Region A and Region B). -/
private theorem cutTaskSet_shear {d k : ℕ} (r : RawLin) (hrlen : r.2.length = k)
    (c : ZPair) (a : List ZPair) (aIdx bIdx : Fin k) (hab : aIdx ≠ bIdx)
    {u : ℕ} (v rem sa : ℕ) (hrem : rem < u)
    (hcoeff_cancel : zVal (a.getD aIdx.1 zZero) * (v : ℤ) +
      zVal (a.getD bIdx.1 zZero) * (u : ℤ) = 0)
    (cS : ZPair)
    (hcS_eq : zVal cS = zVal c + zVal (a.getD aIdx.1 zZero) * (sa : ℤ) +
      zVal (a.getD bIdx.1 zZero) * (rem : ℤ))
    (baseVec : RawVec)
    (hbase_eq : rawVecToFun d baseVec =
      rawVecToFun d r.1 + sa • rawVecToFun d (r.2.getD aIdx.1 []) +
        rem • rawVecToFun d (r.2.getD bIdx.1 []))
    (combVec : RawVec)
    (hcomb_eq : rawVecToFun d combVec =
      v • rawVecToFun d (r.2.getD aIdx.1 []) + u • rawVecToFun d (r.2.getD bIdx.1 []))
    (P : ℕ → ℕ → Prop)
    (hP_fwd : ∀ ya yb : ℕ, P (sa + v * yb + ya) (rem + u * yb))
    (hP_bwd : ∀ xa xb : ℕ, xb % u = rem → P xa xb → sa + v * (xb / u) ≤ xa) :
    have hlen : (rawLinToRep d r).periods.length = k := by rw [rawLinToRep_periods_len, hrlen]
    cutTaskSet d ((baseVec, listSetAt [] k r.2 bIdx.1 combVec), cS,
        listSetAt zZero k a bIdx.1 zZero) =
      { w | ∃ x : Fin (rawLinToRep d r).periods.length → ℕ,
          x ((finCongr hlen).symm bIdx) % u = rem ∧
          P (x ((finCongr hlen).symm aIdx)) (x ((finCongr hlen).symm bIdx)) ∧
          w = (rawLinToRep d r).base + (rawLinToRep d r).periodLin x ∧
          0 ≤ zVal c + ∑ t : Fin (rawLinToRep d r).periods.length,
            zVal (a.getD t.1 zZero) * (x t : ℤ) } := by
  intro hlen
  let rS : RawLin := (baseVec, listSetAt [] k r.2 bIdx.1 combVec)
  have hlenS : (rawLinToRep d rS).periods.length = k := by
    rw [rawLinToRep_periods_len]; exact listSetAt_length [] k r.2 bIdx.1 combVec
  have hlin : ∀ y : Fin k → ℕ,
      zVal cS + ∑ i : Fin (rawLinToRep d rS).periods.length,
        zVal ((listSetAt zZero k a bIdx.1 zZero).getD i.1 zZero) * ((y ∘ finCongr hlenS) i : ℤ) =
      zVal c + ∑ i : Fin (rawLinToRep d r).periods.length,
        zVal (a.getD i.1 zZero) *
          (((fun t : Fin k =>
              if t = aIdx then sa + v * y bIdx + y aIdx
              else if t = bIdx then rem + u * y bIdx
              else y t) ∘ finCongr hlen) i : ℤ) := by
    intro y
    have h1 : ∑ i : Fin (rawLinToRep d rS).periods.length,
          zVal ((listSetAt zZero k a bIdx.1 zZero).getD i.1 zZero) *
            ((y ∘ finCongr hlenS) i : ℤ) =
        zVal (a.getD aIdx.1 zZero) * (y aIdx : ℤ) +
        ∑ t ∈ (Finset.univ.erase aIdx).erase bIdx, zVal (a.getD t.1 zZero) * (y t : ℤ) := by
      have heq1 : ∑ i : Fin (rawLinToRep d rS).periods.length,
            zVal ((listSetAt zZero k a bIdx.1 zZero).getD i.1 zZero) *
              ((y ∘ finCongr hlenS) i : ℤ) =
          ∑ t : Fin k, zVal ((listSetAt zZero k a bIdx.1 zZero).getD t.1 zZero) * (y t : ℤ) :=
        Finset.sum_equiv (finCongr hlenS) (by simp) fun _ _ => rfl
      rw [heq1, ← Finset.add_sum_erase _ _ (Finset.mem_univ aIdx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ bIdx⟩),
        listSetAt_getD zZero a bIdx.1 zZero aIdx, listSetAt_getD zZero a bIdx.1 zZero bIdx]
      have hne : aIdx.1 ≠ bIdx.1 := fun h => hab (Fin.ext h)
      simp only [hne, ↓reduceIte, zVal_zZero, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hnb : t.1 ≠ bIdx.1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      rw [listSetAt_getD zZero a bIdx.1 zZero t]; simp [hnb]
    have h2 : ∑ i : Fin (rawLinToRep d r).periods.length,
          zVal (a.getD i.1 zZero) *
            (((fun t : Fin k =>
                if t = aIdx then sa + v * y bIdx + y aIdx
                else if t = bIdx then rem + u * y bIdx
                else y t) ∘ finCongr hlen) i : ℤ) =
        zVal (a.getD aIdx.1 zZero) * ((sa + v * y bIdx + y aIdx : ℕ) : ℤ) +
        zVal (a.getD bIdx.1 zZero) * ((rem + u * y bIdx : ℕ) : ℤ) +
        ∑ t ∈ (Finset.univ.erase aIdx).erase bIdx, zVal (a.getD t.1 zZero) * (y t : ℤ) := by
      have heq2 : ∑ i : Fin (rawLinToRep d r).periods.length,
            zVal (a.getD i.1 zZero) *
              (((fun t : Fin k =>
                  if t = aIdx then sa + v * y bIdx + y aIdx
                  else if t = bIdx then rem + u * y bIdx
                  else y t) ∘ finCongr hlen) i : ℤ) =
          ∑ t : Fin k, zVal (a.getD t.1 zZero) *
            ((if t = aIdx then sa + v * y bIdx + y aIdx
              else if t = bIdx then rem + u * y bIdx
              else y t : ℕ) : ℤ) :=
        Finset.sum_equiv (finCongr hlen) (by simp) fun _ _ => rfl
      rw [heq2, ← Finset.add_sum_erase _ _ (Finset.mem_univ aIdx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ bIdx⟩)]
      simp only [hab.symm, ↓reduceIte, ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hnb : t ≠ bIdx := (Finset.mem_erase.mp ht).1
      have hna : t ≠ aIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp [hna, hnb]
    rw [h1, h2, hcS_eq]
    have hmul : zVal (a.getD aIdx.1 zZero) * ((sa + v * y bIdx + y aIdx : ℕ) : ℤ) +
        zVal (a.getD bIdx.1 zZero) * ((rem + u * y bIdx : ℕ) : ℤ) =
        zVal (a.getD aIdx.1 zZero) * (sa : ℤ) + zVal (a.getD bIdx.1 zZero) * (rem : ℤ) +
          zVal (a.getD aIdx.1 zZero) * (y aIdx : ℤ) +
          (zVal (a.getD aIdx.1 zZero) * (v : ℤ) + zVal (a.getD bIdx.1 zZero) * (u : ℤ)) *
            (y bIdx : ℤ) := by push_cast; ring
    rw [hmul, hcoeff_cancel, zero_mul, add_zero]
    ring
  ext w
  simp only [mem_cutTaskSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl, hy_le⟩
    let y' : Fin k → ℕ := y ∘ (finCongr hlenS).symm
    have hy_eq : y = y' ∘ finCongr hlenS := by funext i; simp [y']
    refine ⟨(fun t : Fin k =>
        if t = aIdx then sa + v * y' bIdx + y' aIdx
        else if t = bIdx then rem + u * y' bIdx
        else y' t) ∘ finCongr hlen, ?_, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, hab.symm, ↓reduceIte]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, hab.symm, ↓reduceIte]
      exact hP_fwd (y' aIdx) (y' bIdx)
    · rw [hy_eq]
      exact rawLin_shear_periodLin r hrlen aIdx bIdx hab u v sa rem baseVec hbase_eq combVec
        hcomb_eq y'
    · rw [hy_eq] at hy_le
      rw [← hlin y']; exact hy_le
  · rintro ⟨x, hmod, hP, rfl, hx_le⟩
    let xa := x ((finCongr hlen).symm aIdx)
    let xb := x ((finCongr hlen).symm bIdx)
    have hxb_eq : xb = rem + u * (xb / u) := by rw [← hmod, Nat.mod_add_div]
    have hsa_le : sa + v * (xb / u) ≤ xa := hP_bwd xa xb hmod hP
    let y' : Fin k → ℕ := fun t =>
      if t = aIdx then xa - (sa + v * (xb / u))
      else if t = bIdx then xb / u
      else x ((finCongr hlen).symm t)
    have hxy : ((fun t : Fin k =>
        if t = aIdx then sa + v * y' bIdx + y' aIdx
        else if t = bIdx then rem + u * y' bIdx
        else y' t) ∘ finCongr hlen) = x := by
      funext i
      let t := finCongr hlen i
      have hi : i = (finCongr hlen).symm t := (finCongr hlen).symm_apply_apply i |>.symm
      rw [hi]
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      by_cases hta : t = aIdx
      · subst hta; simp only [↓reduceIte, y', hab.symm]; change _ = xa; omega
      · by_cases htb : t = bIdx
        · subst htb; simp only [hab.symm, ↓reduceIte, y']; exact hxb_eq.symm
        · simp [hta, htb, y']
    refine ⟨y' ∘ finCongr hlenS, ?_, ?_⟩
    · have hpl := rawLin_shear_periodLin r hrlen aIdx bIdx hab u v sa rem baseVec hbase_eq combVec
        hcomb_eq y'
      dsimp only at hpl
      rw [hxy] at hpl
      exact hpl.symm
    · rw [hlin y', hxy]; exact hx_le

/-! ### Strong Induction on `rawSupportCard` and Total `rawCutHalfspaceFn` -/

private theorem rawCutHalfspace_ind (d : ℕ) (sc : ℕ) :
    ∀ task : CutTask, rawSupportCard task.1.2.length task.2.2 = sc →
      ∀ acc : RawSL, ∃ out : RawSL,
        out ++ acc ∈ worklistFix (cutExpand d) ([task], acc) ∧
        SemilinearRep.eval (rawSLToRep d out) = cutTaskSet d task ∧
        ((rawLinToRep d task.1).IsProper → ∀ u ∈ rawSLToRep d out, u.IsProper) ∧
        ((rawLinToRep d task.1).IsProper →
          SemilinearRep.IsPairwiseDisjoint (rawSLToRep d out)) := by
  induction sc using Nat.strong_induction_on with
  | ind sc ih =>
    intro ⟨r, c, a⟩ hsc acc
    have hstep_eq : worklistFix (cutExpand d) ([(r, c, a)], acc) =
        worklistFix (cutExpand d) (cutExpand d (r, c, a) acc) := by
      simpa using worklistFix_cons (cutExpand d) (r, c, a) [] acc
    rw [hstep_eq]
    cases hpos : posIndices r.2.length a with
    | nil =>
      cases hneg : negIndices r.2.length a with
      | nil =>
        rw [cutExpand_nil_nil d r c a acc hpos hneg]
        have hall0 : ∀ i : Fin (rawLinToRep d r).periods.length,
            zVal (a.getD i.1 zZero) = 0 := by
          intro i
          have hi : i.1 < r.2.length := by
            have h1 := i.2; have h2 := rawLinToRep_periods_len d r; omega
          have hnp : ¬ (a.getD i.1 zZero).2 < (a.getD i.1 zZero).1 := by
            intro hlt
            have hmem : i.1 ∈ posIndices r.2.length a := mem_posIndices.mpr ⟨hi, hlt⟩
            rw [hpos] at hmem; cases hmem
          have hnn : ¬ (a.getD i.1 zZero).1 < (a.getD i.1 zZero).2 := by
            intro hlt
            have hmem : i.1 ∈ negIndices r.2.length a := mem_negIndices.mpr ⟨hi, hlt⟩
            rw [hneg] at hmem; cases hmem
          rw [zVal_apply]; omega
        split_ifs with hc
        · refine ⟨[r], worklistFix_nil (cutExpand d) (r :: acc), ?_,
            fun hr u hu => (by
              simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hu
              exact hu ▸ hr),
            fun _ => (by
              rw [rawSLToRep_cons, rawSLToRep_nil]
              exact SemilinearRep.isPairwiseDisjoint_singleton _)⟩
          ext v
          simp only [rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons,
            SemilinearRep.eval_nil, Set.union_empty, mem_cutTaskSet, LinearRep.mem_eval,
            LinearRep.periodLin_apply]
          have hzc : 0 ≤ zVal c := (zVal_nonneg_iff c).mpr hc
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨x, rfl, ?_⟩
            have hz : ∑ i : Fin (rawLinToRep d r).periods.length,
                zVal (a.getD i.1 zZero) * (x i : ℤ) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hall0 i, zero_mul]
            rw [hz, add_zero]; exact hzc
          · rintro ⟨x, rfl, _⟩; exact ⟨x, rfl⟩
        · refine ⟨[], worklistFix_nil (cutExpand d) acc, ?_,
            fun _ u hu => (by rw [rawSLToRep_nil] at hu; cases hu),
            fun _ => (by rw [rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_nil)⟩
          ext v
          simp only [rawSLToRep_nil, SemilinearRep.eval_nil, Set.mem_empty_iff_false,
            mem_cutTaskSet, false_iff, not_exists, not_and]
          intro x _ hle
          have hz : ∑ i : Fin (rawLinToRep d r).periods.length,
              zVal (a.getD i.1 zZero) * (x i : ℤ) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hall0 i, zero_mul]
          rw [hz, add_zero, zVal_nonneg_iff] at hle
          exact hc hle
      | cons j negRest =>
        rw [cutExpand_nil_cons d r c a acc hpos hneg]
        have hj_mem : j ∈ negIndices r.2.length a := by rw [hneg]; exact List.mem_cons_self
        obtain ⟨hj_lt, hj_neg⟩ := mem_negIndices.mp hj_mem
        have hall_le : ∀ i : Fin (rawLinToRep d r).periods.length,
            zVal (a.getD i.1 zZero) ≤ 0 := by
          intro i
          have hi : i.1 < r.2.length := by
            have h1 := i.2; have h2 := rawLinToRep_periods_len d r; omega
          have hnp : ¬ (a.getD i.1 zZero).2 < (a.getD i.1 zZero).1 := by
            intro hlt
            have hmem : i.1 ∈ posIndices r.2.length a := mem_posIndices.mpr ⟨hi, hlt⟩
            rw [hpos] at hmem; cases hmem
          rw [zVal_apply]; omega
        split_ifs with hc
        · refine ⟨[], worklistFix_nil (cutExpand d) acc, ?_,
            fun _ u hu => (by rw [rawSLToRep_nil] at hu; cases hu),
            fun _ => (by rw [rawSLToRep_nil]; exact SemilinearRep.isPairwiseDisjoint_nil)⟩
          ext v
          simp only [rawSLToRep_nil, SemilinearRep.eval_nil, Set.mem_empty_iff_false,
            mem_cutTaskSet, false_iff, not_exists, not_and]
          intro x _ hle
          have hsum_le : ∑ i : Fin (rawLinToRep d r).periods.length,
              zVal (a.getD i.1 zZero) * (x i : ℤ) ≤ 0 :=
            Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hall_le i) (by omega)
          have hcn : zVal c < 0 := (zVal_neg_iff c).mpr hc
          linarith
        · obtain ⟨n, hrlen⟩ : ∃ n, r.2.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          let jF : Fin (n + 1) := ⟨j, by omega⟩
          have hlen : (rawLinToRep d r).periods.length = n + 1 := by
            rw [rawLinToRep_periods_len, hrlen]
          let jR : Fin (rawLinToRep d r).periods.length := (finCongr hlen).symm jF
          let q := (a.getD j zZero).2 - (a.getD j zZero).1
          let B := (c.1 - c.2) / q + 1
          have hq_pos : 0 < q := by dsimp only [q]; omega
          have hzaj : zVal (a.getD j zZero) = -(q : ℤ) := by
            rw [zVal_apply]; dsimp only [q]; omega
          have hcs_run := worklistFix_children_run (d := d) (cutSliceChildren d r c a j B)
            (fun t ht => by
              rw [cutSliceChildren_eq] at ht
              rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
              have hlt_sc : rawSupportCard (listEraseAt [] r.2.length r.2 j).length
                  (listEraseAt zZero r.2.length a j) < sc := by
                rw [← hsc, hrlen, listEraseAt_length [] r.2 jF]
                exact rawSupportCard_eraseAt_lt a jF (by rw [show jF.1 = j from rfl, hzaj]; omega)
              exact ih _ hlt_sc _ rfl) acc
          obtain ⟨out, hmem, heval, hprop, hdisj⟩ := hcs_run
          have hslice := fun m => cutTaskSet_slice (d := d) r hrlen c a jF m
          refine ⟨out, hmem, ?_, ?_, ?_⟩
          · rw [heval]
            ext v
            simp only [cutSliceChildren_eq, Set.mem_iUnion, List.mem_map, List.mem_range,
              exists_prop]
            constructor
            · rintro ⟨_, ⟨m, _, rfl⟩, hv⟩
              rw [hrlen, hslice m] at hv
              rcases hv with ⟨x, _, rfl, hle⟩
              exact mem_cutTaskSet.mpr ⟨x, rfl, hle⟩
            · intro hv
              rcases mem_cutTaskSet.mp hv with ⟨x, rfl, hle⟩
              have hxj_lt : x jR < B := by
                have hrest : ∑ i ∈ Finset.univ.erase jR,
                    zVal (a.getD i.1 zZero) * (x i : ℤ) ≤ 0 :=
                  Finset.sum_nonpos fun i _ =>
                    mul_nonpos_of_nonpos_of_nonneg (hall_le i) (by omega)
                have hsplit := Finset.add_sum_erase Finset.univ
                  (fun i : Fin (rawLinToRep d r).periods.length =>
                    zVal (a.getD i.1 zZero) * (x i : ℤ)) (Finset.mem_univ jR)
                have hjR1 : jR.1 = j := rfl
                rw [hjR1, hzaj] at hsplit
                have hzc : zVal c = ((c.1 - c.2 : ℕ) : ℤ) := by
                  rw [zVal_apply]; omega
                have hmulZ : ((q * x jR : ℕ) : ℤ) ≤ ((c.1 - c.2 : ℕ) : ℤ) := by
                  push_cast; linarith
                have hmul : q * x jR ≤ c.1 - c.2 := by exact_mod_cast hmulZ
                have hle_div : x jR ≤ (c.1 - c.2) / q :=
                  (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; exact hmul)
                dsimp only [B]; omega
              refine ⟨_, ⟨x jR, hxj_lt, rfl⟩, ?_⟩
              rw [hrlen, hslice (x jR)]
              exact ⟨x, rfl, rfl, hle⟩
          · intro hr
            refine hprop fun t ht => ?_
            rw [cutSliceChildren_eq] at ht
            rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
            rw [hrlen]; exact rawLin_slice_isProper hr hrlen jF m
          · intro hr
            refine hdisj (fun t ht => ?_) ?_
            · rw [cutSliceChildren_eq] at ht
              rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
              rw [hrlen]; exact rawLin_slice_isProper hr hrlen jF m
            · rw [cutSliceChildren_eq, List.pairwise_map]
              refine List.Pairwise.imp (fun {m₁ m₂} hne => ?_) List.nodup_range
              rw [hrlen, hslice m₁, hslice m₂, Set.disjoint_left]
              rintro v ⟨x₁, hx₁, rfl, _⟩ ⟨x₂, hx₂, hv, _⟩
              have hxeq := LinearRep.periodLin_injective hr (add_left_cancel hv)
              exact hne (hx₁.symm.trans ((congrFun hxeq jR).trans hx₂))
    | cons i posRest =>
      have hi_mem : i ∈ posIndices r.2.length a := by rw [hpos]; exact List.mem_cons_self
      obtain ⟨hi_lt, hi_pos⟩ := mem_posIndices.mp hi_mem
      let p := (a.getD i zZero).1 - (a.getD i zZero).2
      have hp_pos : 0 < p := by dsimp only [p]; omega
      have hzai : zVal (a.getD i zZero) = (p : ℤ) := by
        rw [zVal_apply]; dsimp only [p]; omega
      cases hneg : negIndices r.2.length a with
      | nil =>
        rw [cutExpand_cons_nil d r c a acc hpos hneg]
        have hall_ge : ∀ t : Fin (rawLinToRep d r).periods.length,
            0 ≤ zVal (a.getD t.1 zZero) := by
          intro t
          have ht : t.1 < r.2.length := by
            have h1 := t.2; have h2 := rawLinToRep_periods_len d r; omega
          have hnn : ¬ (a.getD t.1 zZero).1 < (a.getD t.1 zZero).2 := by
            intro hlt
            have hmem : t.1 ∈ negIndices r.2.length a := mem_negIndices.mpr ⟨ht, hlt⟩
            rw [hneg] at hmem; cases hmem
          exact (zVal_nonneg_iff _).mpr (not_lt.mp hnn)
        split_ifs with hc
        · refine ⟨[r], worklistFix_nil (cutExpand d) (r :: acc), ?_,
            fun hr u hu => (by
              simp only [rawSLToRep_cons, rawSLToRep_nil, List.mem_singleton] at hu
              exact hu ▸ hr),
            fun _ => (by
              rw [rawSLToRep_cons, rawSLToRep_nil]
              exact SemilinearRep.isPairwiseDisjoint_singleton _)⟩
          ext v
          simp only [rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons,
            SemilinearRep.eval_nil, Set.union_empty, mem_cutTaskSet, LinearRep.mem_eval,
            LinearRep.periodLin_apply]
          have hzc : 0 ≤ zVal c := (zVal_nonneg_iff c).mpr hc
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨x, rfl, ?_⟩
            have hsum_ge : 0 ≤ ∑ t : Fin (rawLinToRep d r).periods.length,
                zVal (a.getD t.1 zZero) * (x t : ℤ) :=
              Finset.sum_nonneg fun t _ => mul_nonneg (hall_ge t) (by omega)
            linarith
          · rintro ⟨x, rfl, _⟩; exact ⟨x, rfl⟩
        · obtain ⟨n, hrlen⟩ : ∃ n, r.2.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          let iF : Fin (n + 1) := ⟨i, by omega⟩
          have hlen : (rawLinToRep d r).periods.length = n + 1 := by
            rw [rawLinToRep_periods_len, hrlen]
          let iR : Fin (rawLinToRep d r).periods.length := (finCongr hlen).symm iF
          let M := (c.2 - c.1 + p - 1) / p
          let tail : RawLin := (rawVecAdd d r.1 (rawVecScale d M (r.2.getD i [])), r.2)
          have hcs_run := worklistFix_children_run (d := d) (cutSliceChildren d r c a i M)
            (fun t ht => by
              rw [cutSliceChildren_eq] at ht
              rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
              have hlt_sc : rawSupportCard (listEraseAt [] r.2.length r.2 i).length
                  (listEraseAt zZero r.2.length a i) < sc := by
                rw [← hsc, hrlen, listEraseAt_length [] r.2 iF]
                exact rawSupportCard_eraseAt_lt a iF (by rw [show iF.1 = i from rfl, hzai]; omega)
              exact ih _ hlt_sc _ rfl) (tail :: acc)
          obtain ⟨out, hmem, heval, hprop, hdisj⟩ := hcs_run
          have hslice := fun m => cutTaskSet_slice (d := d) r hrlen c a iF m
          have htail_eval : (rawLinToRep d tail).eval =
              { v | ∃ x : Fin (rawLinToRep d r).periods.length → ℕ,
                  M ≤ x iR ∧ v = (rawLinToRep d r).base + (rawLinToRep d r).periodLin x } := by
            ext v
            simp only [LinearRep.mem_eval, Set.mem_ofPred_eq]
            have hper_eq : (rawLinToRep d tail).periods = (rawLinToRep d r).periods := by
              rw [rawLinToRep_periods, rawLinToRep_periods]
            have hlen_t : (rawLinToRep d tail).periods.length = (rawLinToRep d r).periods.length :=
              congrArg List.length hper_eq
            have hbase_eq : (rawLinToRep d tail).base =
                (rawLinToRep d r).base + M • (rawLinToRep d r).periods[iR] := by
              rw [rawLinToRep_base, rawLinToRep_base, rawVecToFun_add, rawVecToFun_scale,
                rawLinToRep_periods_getElem d r iR]
              rfl
            have hget_t : ∀ t : Fin (rawLinToRep d tail).periods.length,
                (rawLinToRep d tail).periods[t] = (rawLinToRep d r).periods[finCongr hlen_t t] := by
              intro t
              rw [rawLinToRep_periods_getElem d tail t, rawLinToRep_periods_getElem d r _]
              rfl
            constructor
            · rintro ⟨y, rfl⟩
              refine ⟨fun t => y ((finCongr hlen_t).symm t) + if t = iR then M else 0, by simp, ?_⟩
              rw [hbase_eq, add_assoc, LinearRep.periodLin_apply]
              congr 1
              simp_rw [add_smul, Finset.sum_add_distrib]
              rw [add_comm (M • _)]
              congr 1
              · refine Finset.sum_equiv (finCongr hlen_t) (by simp) fun t _ => ?_
                rw [hget_t t, Equiv.symm_apply_apply]
              · rw [Finset.sum_eq_single iR]
                · simp
                · intro t _ ht; simp [ht]
                · intro h; exact absurd (Finset.mem_univ _) h
            · rintro ⟨x, hge, rfl⟩
              refine ⟨fun t => let t' := finCongr hlen_t t
                  if t' = iR then x t' - M else x t', ?_⟩
              rw [hbase_eq, add_assoc, LinearRep.periodLin_apply]
              congr 1
              have hrew : ∑ t : Fin (rawLinToRep d tail).periods.length,
                    (if finCongr hlen_t t = iR then x (finCongr hlen_t t) - M
                     else x (finCongr hlen_t t)) • (rawLinToRep d tail).periods[t] =
                  ∑ t : Fin (rawLinToRep d r).periods.length,
                    (if t = iR then x t - M else x t) • (rawLinToRep d r).periods[t] :=
                Finset.sum_equiv (finCongr hlen_t) (by simp) fun t _ => by rw [hget_t t]
              rw [hrew]
              have hpt : ∀ t : Fin (rawLinToRep d r).periods.length,
                  x t • (rawLinToRep d r).periods[t] =
                    (if t = iR then M else 0) • (rawLinToRep d r).periods[t] +
                    (if t = iR then x t - M else x t) • (rawLinToRep d r).periods[t] := by
                intro t
                by_cases ht : t = iR
                · subst ht; simp only [↓reduceIte]; rw [← add_smul, Nat.add_sub_cancel' hge]
                · simp [ht]
              have hsum_split : ∑ t : Fin (rawLinToRep d r).periods.length,
                    x t • (rawLinToRep d r).periods[t] =
                  (∑ t : Fin (rawLinToRep d r).periods.length,
                    (if t = iR then M else 0) • (rawLinToRep d r).periods[t]) +
                  (∑ t : Fin (rawLinToRep d r).periods.length,
                    (if t = iR then x t - M else x t) • (rawLinToRep d r).periods[t]) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun t _ => hpt t
              rw [hsum_split]
              congr 1
              rw [Finset.sum_eq_single iR]
              · simp
              · intro t _ ht; simp [ht]
              · intro h; exact absurd (Finset.mem_univ _) h
          refine ⟨out ++ [tail], ?_, ?_, ?_, ?_⟩
          · rw [List.append_assoc]; exact hmem
          · rw [rawSLToRep_append, rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_append,
              SemilinearRep.eval_cons, SemilinearRep.eval_nil, Set.union_empty, heval, htail_eval]
            ext v
            simp only [cutSliceChildren_eq, Set.mem_union, Set.mem_iUnion, List.mem_map,
              List.mem_range, exists_prop, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨_, ⟨m, _, rfl⟩, hv⟩ | ⟨x, hge, rfl⟩)
              · rw [hrlen, hslice m] at hv
                rcases hv with ⟨x, _, rfl, hle⟩
                exact mem_cutTaskSet.mpr ⟨x, rfl, hle⟩
              · refine mem_cutTaskSet.mpr ⟨x, rfl, ?_⟩
                have hMmul : c.2 - c.1 ≤ p * M := by
                  have hlt := Nat.lt_div_mul_add (a := c.2 - c.1 + p - 1) hp_pos
                  have hcomm : (c.2 - c.1 + p - 1) / p * p = p * M := Nat.mul_comm _ _
                  omega
                have h2 : c.2 - c.1 ≤ p * x iR := le_trans hMmul (Nat.mul_le_mul_left p hge)
                have h3 : ((c.2 - c.1 : ℕ) : ℤ) ≤ ((p * x iR : ℕ) : ℤ) := by exact_mod_cast h2
                have hrest : 0 ≤ ∑ t ∈ Finset.univ.erase iR,
                    zVal (a.getD t.1 zZero) * (x t : ℤ) :=
                  Finset.sum_nonneg fun t _ => mul_nonneg (hall_ge t) (by omega)
                have hsplit := Finset.add_sum_erase Finset.univ
                  (fun t : Fin (rawLinToRep d r).periods.length =>
                    zVal (a.getD t.1 zZero) * (x t : ℤ)) (Finset.mem_univ iR)
                have hiR1 : iR.1 = i := rfl
                rw [hiR1, hzai] at hsplit
                have hzc : zVal c = -((c.2 - c.1 : ℕ) : ℤ) := by
                  rw [zVal_apply]; omega
                push_cast at h3
                linarith
            · intro hv
              rcases mem_cutTaskSet.mp hv with ⟨x, rfl, hle⟩
              by_cases hlt : x iR < M
              · left
                refine ⟨_, ⟨x iR, hlt, rfl⟩, ?_⟩
                rw [hrlen, hslice (x iR)]
                exact ⟨x, rfl, rfl, hle⟩
              · right; exact ⟨x, not_lt.mp hlt, rfl⟩
          · intro hr u hu
            rw [rawSLToRep_append, rawSLToRep_cons, rawSLToRep_nil] at hu
            rcases List.mem_append.mp hu with h1 | h2
            · refine hprop (fun t ht => ?_) u h1
              rw [cutSliceChildren_eq] at ht
              rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
              rw [hrlen]; exact rawLin_slice_isProper hr hrlen iF m
            · simp only [List.mem_singleton] at h2; subst h2
              exact LinearRep.isProper_of_periods_eq
                (by rw [rawLinToRep_periods, rawLinToRep_periods]) hr
          · intro hr
            rw [rawSLToRep_append, rawSLToRep_cons, rawSLToRep_nil,
              SemilinearRep.isPairwiseDisjoint_iff, List.pairwise_append]
            refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp (hdisj (fun t ht => ?_) ?_),
              List.pairwise_singleton _ _, ?_⟩
            · rw [cutSliceChildren_eq] at ht
              rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
              rw [hrlen]; exact rawLin_slice_isProper hr hrlen iF m
            · rw [cutSliceChildren_eq, List.pairwise_map]
              refine List.Pairwise.imp (fun {m₁ m₂} hne => ?_) List.nodup_range
              rw [hrlen, hslice m₁, hslice m₂, Set.disjoint_left]
              rintro v ⟨x₁, hx₁, rfl, _⟩ ⟨x₂, hx₂, hv, _⟩
              have hxeq := LinearRep.periodLin_injective hr (add_left_cancel hv)
              exact hne (hx₁.symm.trans ((congrFun hxeq iR).trans hx₂))
            · intro u₁ hu₁ u₂ hu₂
              simp only [List.mem_singleton] at hu₂; subst hu₂
              rw [Set.disjoint_left]
              intro v hv₁ hv₂
              have hm₁ : v ∈ ⋃ t ∈ cutSliceChildren d r c a i M, cutTaskSet d t := by
                rw [← heval]; exact SemilinearRep.mem_eval.mpr ⟨u₁, hu₁, hv₁⟩
              simp only [cutSliceChildren_eq, Set.mem_iUnion, List.mem_map, List.mem_range,
                exists_prop] at hm₁
              rcases hm₁ with ⟨_, ⟨m, hm, rfl⟩, hv⟩
              rw [hrlen, hslice m] at hv
              rw [htail_eval] at hv₂
              rcases hv with ⟨x₁, hx₁, rfl, _⟩
              rcases hv₂ with ⟨x₂, hx₂, heq⟩
              have hxeq := LinearRep.periodLin_injective hr (add_left_cancel heq)
              have hval := congrFun hxeq iR
              have hm' : m < M := hm
              have hx₁' : x₁ iR = m := hx₁
              omega
      | cons j negRest =>
        rw [cutExpand_cons_cons d r c a acc hpos hneg]
        have hj_mem : j ∈ negIndices r.2.length a := by rw [hneg]; exact List.mem_cons_self
        obtain ⟨hj_lt, hj_neg⟩ := mem_negIndices.mp hj_mem
        have hij_ne : i ≠ j := fun h => by subst h; omega
        let k := r.2.length
        let iF : Fin k := ⟨i, hi_lt⟩
        let jF : Fin k := ⟨j, hj_lt⟩
        have hijF : iF ≠ jF := fun h => hij_ne (congrArg Fin.val h)
        let q := (a.getD j zZero).2 - (a.getD j zZero).1
        have hq_pos : 0 < q := by dsimp only [q]; omega
        have hzaj : zVal (a.getD j zZero) = -(q : ℤ) := by
          rw [zVal_apply]; dsimp only [q]; omega
        have hlen : (rawLinToRep d r).periods.length = k := by rw [rawLinToRep_periods_len]
        let iR : Fin (rawLinToRep d r).periods.length := (finCongr hlen).symm iF
        let jR : Fin (rawLinToRep d r).periods.length := (finCongr hlen).symm jF
        let pij := rawVecAdd d (rawVecScale d q (r.2.getD i [])) (rawVecScale d p (r.2.getD j []))
        have hpij_A : rawVecToFun d pij =
            q • rawVecToFun d (r.2.getD iF.1 []) + p • rawVecToFun d (r.2.getD jF.1 []) := by
          simp [pij, iF, jF, rawVecToFun_add, rawVecToFun_scale]
        have hpij_B : rawVecToFun d pij =
            p • rawVecToFun d (r.2.getD jF.1 []) + q • rawVecToFun d (r.2.getD iF.1 []) := by
          rw [hpij_A, add_comm]
        have hcs_run := worklistFix_children_run (d := d)
          (cutShearAChildren d r c a i j ++ cutShearBChildren d r c a i j)
          (fun t ht => by
            rcases List.mem_append.mp ht with htA | htB
            · rw [cutShearAChildren_eq] at htA
              rcases List.mem_map.mp htA with ⟨rem, _, rfl⟩
              have hlt_sc : rawSupportCard (listSetAt [] k r.2 j pij).length
                  (listSetAt zZero k a j zZero) < sc := by
                rw [← hsc, listSetAt_length]
                exact rawSupportCard_setZero_lt a jF (by rw [show jF.1 = j from rfl, hzaj]; omega)
              exact ih _ hlt_sc _ rfl
            · rw [cutShearBChildren_eq] at htB
              rcases List.mem_map.mp htB with ⟨rem, _, rfl⟩
              have hlt_sc : rawSupportCard (listSetAt [] k r.2 i pij).length
                  (listSetAt zZero k a i zZero) < sc := by
                rw [← hsc, listSetAt_length]
                exact rawSupportCard_setZero_lt a iF (by rw [show iF.1 = i from rfl, hzai]; omega)
              exact ih _ hlt_sc _ rfl) acc
        obtain ⟨out, hmem, heval, hprop, hdisj⟩ := hcs_run
        have hA_eq : ∀ rem < p,
            let cr := (q * rem + p - 1) / p
            cutTaskSet d
              ((rawVecAdd d (rawVecAdd d r.1 (rawVecScale d cr (r.2.getD i [])))
                  (rawVecScale d rem (r.2.getD j [])),
                listSetAt [] k r.2 j pij),
                zAdd (zAdd c (zMul (a.getD i zZero) (cr, 0))) (zMul (a.getD j zZero) (rem, 0)),
                listSetAt zZero k a j zZero) =
            { w | ∃ x : Fin (rawLinToRep d r).periods.length → ℕ,
                x jR % p = rem ∧ q * x jR ≤ p * x iR ∧
                w = (rawLinToRep d r).base + (rawLinToRep d r).periodLin x ∧
                0 ≤ zVal c + ∑ t : Fin (rawLinToRep d r).periods.length,
                  zVal (a.getD t.1 zZero) * (x t : ℤ) } := by
          intro rem hrem cr
          exact cutTaskSet_shear r rfl c a iF jF hijF q rem cr hrem
            (by
              change zVal (a.getD i zZero) * (q : ℤ) + zVal (a.getD j zZero) * (p : ℤ) = 0
              rw [hzai, hzaj]; ring)
            _ (by rw [zVal_zAdd, zVal_zAdd, zVal_zMul, zVal_zMul, zVal_nat, zVal_nat])
            _ (by rw [rawVecToFun_add, rawVecToFun_add, rawVecToFun_scale, rawVecToFun_scale])
            pij hpij_A (fun xa xb => q * xb ≤ p * xa)
            (fun ya yb => by
              have hceil : q * rem ≤ p * cr := by
                have hlt := Nat.lt_div_mul_add (a := q * rem + p - 1) hp_pos
                have hcomm : (q * rem + p - 1) / p * p = p * cr := Nat.mul_comm _ _
                omega
              nlinarith)
            (fun xa xb hmod hle => by
              have hxb : xb = rem + p * (xb / p) := by rw [← hmod, Nat.mod_add_div]
              have h1 : q * rem + p * (q * (xb / p)) ≤ p * xa := by
                have : q * xb = q * rem + p * (q * (xb / p)) := by
                  conv_lhs => rw [hxb]
                  ring
                omega
              have hdiv : p * cr ≤ q * rem + p - 1 := Nat.mul_div_le (q * rem + p - 1) p
              have h2 : p * (cr + q * (xb / p)) ≤ p * xa + (p - 1) := by rw [mul_add]; omega
              by_contra hlt_xa
              push Not at hlt_xa
              have h3 : p * (xa + 1) ≤ p * (cr + q * (xb / p)) := Nat.mul_le_mul_left p hlt_xa
              rw [mul_add, mul_one] at h3; omega)
        have hB_eq : ∀ rem < q,
            let dr := (p * rem + q) / q
            cutTaskSet d
              ((rawVecAdd d (rawVecAdd d r.1 (rawVecScale d rem (r.2.getD i [])))
                  (rawVecScale d dr (r.2.getD j [])),
                listSetAt [] k r.2 i pij),
                zAdd (zAdd c (zMul (a.getD i zZero) (rem, 0))) (zMul (a.getD j zZero) (dr, 0)),
                listSetAt zZero k a i zZero) =
            { w | ∃ x : Fin (rawLinToRep d r).periods.length → ℕ,
                x iR % q = rem ∧ p * x iR < q * x jR ∧
                w = (rawLinToRep d r).base + (rawLinToRep d r).periodLin x ∧
                0 ≤ zVal c + ∑ t : Fin (rawLinToRep d r).periods.length,
                  zVal (a.getD t.1 zZero) * (x t : ℤ) } := by
          intro rem hrem dr
          exact cutTaskSet_shear r rfl c a jF iF hijF.symm p rem dr hrem
            (by
              change zVal (a.getD j zZero) * (p : ℤ) + zVal (a.getD i zZero) * (q : ℤ) = 0
              rw [hzai, hzaj]; ring)
            _ (by
                rw [zVal_zAdd, zVal_zAdd, zVal_zMul, zVal_zMul, zVal_nat, zVal_nat]
                dsimp only [iF, jF]; ring)
            _ (by
                rw [rawVecToFun_add, rawVecToFun_add, rawVecToFun_scale, rawVecToFun_scale,
                  add_right_comm])
            pij hpij_B (fun xb xa => p * xa < q * xb)
            (fun yb ya => by
              have hceil : p * rem + 1 ≤ q * dr := by
                have hlt := Nat.lt_div_mul_add (a := p * rem + q) hq_pos
                have hcomm : (p * rem + q) / q * q = q * dr := Nat.mul_comm _ _
                omega
              nlinarith)
            (fun xb xa hmod hlt => by
              have hxa : xa = rem + q * (xa / q) := by rw [← hmod, Nat.mod_add_div]
              have h1 : p * rem + 1 + q * (p * (xa / q)) ≤ q * xb := by
                have : p * xa = p * rem + q * (p * (xa / q)) := by
                  conv_lhs => rw [hxa]
                  ring
                omega
              have hdiv : q * dr ≤ p * rem + q := Nat.mul_div_le (p * rem + q) q
              have h2 : q * (dr + p * (xa / q)) ≤ q * xb + (q - 1) := by rw [mul_add]; omega
              by_contra hlt_xb
              push Not at hlt_xb
              have h3 : q * (xb + 1) ≤ q * (dr + p * (xa / q)) := Nat.mul_le_mul_left q hlt_xb
              rw [mul_add, mul_one] at h3; omega)
        have hall_prop : (rawLinToRep d r).IsProper →
            ∀ t ∈ cutShearAChildren d r c a i j ++ cutShearBChildren d r c a i j,
              (rawLinToRep d t.1).IsProper := by
          intro hr t ht
          rcases List.mem_append.mp ht with htA | htB
          · rw [cutShearAChildren_eq] at htA
            rcases List.mem_map.mp htA with ⟨rem, _, rfl⟩
            exact rawLin_shear_isProper hr rfl iF jF hijF hp_pos q _ rem _
              (by rw [rawVecToFun_add, rawVecToFun_add, rawVecToFun_scale, rawVecToFun_scale])
              pij hpij_A
          · rw [cutShearBChildren_eq] at htB
            rcases List.mem_map.mp htB with ⟨rem, _, rfl⟩
            exact rawLin_shear_isProper hr rfl jF iF hijF.symm hq_pos p _ rem _
              (by
                rw [rawVecToFun_add, rawVecToFun_add, rawVecToFun_scale, rawVecToFun_scale,
                  add_right_comm]) pij hpij_B
        refine ⟨out, hmem, ?_, fun hr => hprop (hall_prop hr), fun hr => hdisj (hall_prop hr) ?_⟩
        · rw [heval]
          ext v
          simp only [Set.mem_iUnion, List.mem_append, cutShearAChildren_eq, cutShearBChildren_eq,
            List.mem_map, List.mem_range, exists_prop]
          constructor
          · rintro ⟨_, (⟨rem, hrem, rfl⟩ | ⟨rem, hrem, rfl⟩), hv⟩
            · rw [hA_eq rem hrem] at hv
              rcases hv with ⟨x, _, _, rfl, hle⟩; exact mem_cutTaskSet.mpr ⟨x, rfl, hle⟩
            · rw [hB_eq rem hrem] at hv
              rcases hv with ⟨x, _, _, rfl, hle⟩; exact mem_cutTaskSet.mpr ⟨x, rfl, hle⟩
          · intro hv
            rcases mem_cutTaskSet.mp hv with ⟨x, rfl, hle⟩
            by_cases hcmp : q * x jR ≤ p * x iR
            · refine ⟨_, Or.inl ⟨x jR % p, Nat.mod_lt _ hp_pos, rfl⟩, ?_⟩
              rw [hA_eq _ (Nat.mod_lt _ hp_pos)]
              exact ⟨x, rfl, hcmp, rfl, hle⟩
            · refine ⟨_, Or.inr ⟨x iR % q, Nat.mod_lt _ hq_pos, rfl⟩, ?_⟩
              rw [hB_eq _ (Nat.mod_lt _ hq_pos)]
              exact ⟨x, rfl, not_le.mp hcmp, rfl, hle⟩
        · rw [List.pairwise_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [cutShearAChildren_eq, List.pairwise_map]
            refine List.Pairwise.imp_of_mem (fun {r₁ r₂} h₁ h₂ hne => ?_) List.nodup_range
            rw [hA_eq r₁ (List.mem_range.mp h₁), hA_eq r₂ (List.mem_range.mp h₂), Set.disjoint_left]
            rintro v ⟨x₁, hm₁, _, rfl, _⟩ ⟨x₂, hm₂, _, hv, _⟩
            have hxeq := LinearRep.periodLin_injective hr (add_left_cancel hv)
            exact hne (hm₁.symm.trans ((congrArg (· % p) (congrFun hxeq jR)).trans hm₂))
          · rw [cutShearBChildren_eq, List.pairwise_map]
            refine List.Pairwise.imp_of_mem (fun {r₁ r₂} h₁ h₂ hne => ?_) List.nodup_range
            rw [hB_eq r₁ (List.mem_range.mp h₁), hB_eq r₂ (List.mem_range.mp h₂), Set.disjoint_left]
            rintro v ⟨x₁, hm₁, _, rfl, _⟩ ⟨x₂, hm₂, _, hv, _⟩
            have hxeq := LinearRep.periodLin_injective hr (add_left_cancel hv)
            exact hne (hm₁.symm.trans ((congrArg (· % q) (congrFun hxeq iR)).trans hm₂))
          · intro t₁ ht₁ t₂ ht₂
            rw [cutShearAChildren_eq] at ht₁
            rw [cutShearBChildren_eq] at ht₂
            rcases List.mem_map.mp ht₁ with ⟨r₁, hr₁, rfl⟩
            rcases List.mem_map.mp ht₂ with ⟨r₂, hr₂, rfl⟩
            rw [hA_eq r₁ (List.mem_range.mp hr₁), hB_eq r₂ (List.mem_range.mp hr₂),
              Set.disjoint_left]
            rintro v ⟨x₁, _, hle₁, rfl, _⟩ ⟨x₂, _, hlt₂, hv, _⟩
            have hxeq := LinearRep.periodLin_injective hr (add_left_cancel hv)
            rw [congrFun hxeq iR, congrFun hxeq jR] at hle₁
            omega

private theorem rawCutHalfspace_dom (d : ℕ) (task : CutTask) :
    (worklistFix (cutExpand d) ([task], [])).Dom := by
  obtain ⟨out, hmem, _⟩ := rawCutHalfspace_ind d _ task rfl []
  exact Part.dom_iff_mem.mpr ⟨out ++ [], hmem⟩

/-- Total computable half-space cutter on `CutTask` in dimension `d`. -/
def rawCutHalfspaceFn (d : ℕ) (task : CutTask) : RawSL :=
  (worklistFix (cutExpand d) ([task], [])).get (rawCutHalfspace_dom d task)

theorem computable_rawCutHalfspaceFn (d : ℕ) : Computable (rawCutHalfspaceFn d) := by
  have hpart : Partrec (fun task : CutTask => worklistFix (cutExpand d) ([task], [])) :=
    (partrec_worklistFix (primrec₂_cutExpand d).to_comp).comp
      ((Computable.list_cons.comp Computable.id (Computable.const [])).pair
        (Computable.const ([] : RawSL)))
  exact hpart.of_eq fun task => (Part.some_get (rawCutHalfspace_dom d task)).symm

theorem rawCutHalfspaceFn_spec (d : ℕ) (task : CutTask) :
    SemilinearRep.eval (rawSLToRep d (rawCutHalfspaceFn d task)) = cutTaskSet d task ∧
    ((rawLinToRep d task.1).IsProper →
      ∀ u ∈ rawSLToRep d (rawCutHalfspaceFn d task), u.IsProper) ∧
    ((rawLinToRep d task.1).IsProper →
      SemilinearRep.IsPairwiseDisjoint (rawSLToRep d (rawCutHalfspaceFn d task))) := by
  obtain ⟨out, hmem, heval, hprop, hdisj⟩ := rawCutHalfspace_ind d _ task rfl []
  have hget : rawCutHalfspaceFn d task = out := by
    have hmem' : rawCutHalfspaceFn d task ∈ worklistFix (cutExpand d) ([task], []) :=
      Part.get_mem (rawCutHalfspace_dom d task)
    have heq := Part.mem_unique hmem' hmem
    simpa using heq
  rw [hget]
  exact ⟨heval, hprop, hdisj⟩

end Papers.arxiv_2212_01301
