module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.IntervalExchange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Partial Integer Interval Exchange Algorithm (Lemma 2)

This module formalizes Section 3 (Lemma 2, `lem:partial-alg`) of David Eppstein's
*Reflections in an octagonal mirror maze* (`arXiv:2206.11413`): reducing the iterated partial
integer interval exchange transformation problem on `[0, M)` with `k` intervals and `m_miss`
missing elements to a complete integer interval exchange transformation `f̄` on
`[0, M * m_miss + M + m_miss)` with at most `3 k + 3` intervals, recovering both the exit value
`y ∉ dom(f)` and the exact step count `t < M` in time `O(k² log M + log² M)`.

## Main definitions

* `Papers.arxiv_2206_11413.completePartialIET`: Eppstein's four-part completion `f̄` of a
  `PartialIET` with `0 < m_miss` to a `CompleteIET` on `[0, M * m_miss + M + m_miss)`.
* `Papers.arxiv_2206_11413.solvePartialIET`: computes `(y, t)` where `y` is the unique exit
  outside `dom(f)` reached from `x ∉ codom(f)` in `t` steps.
* `Papers.arxiv_2206_11413.solvePartialIETTimeM`: `TimeM ℕ`-instrumented solver.
* `Papers.arxiv_2206_11413.eppsteinExamplePartial`: the 15-element example from Section 3.

## Main results

* `Papers.arxiv_2206_11413.solvePartialIET_correct` (Lemma 2, `lem:partial-alg`):
  for any `x < f.rangeLen` with `¬ f.inCodomain x`, `solvePartialIET f x = (y, t)` satisfies
  `t < f.rangeLen ∧ y < f.rangeLen ∧ f.ReachesIn t x y ∧ ¬ f.inDomain y`.
* `Papers.arxiv_2206_11413.solvePartialIETTimeM_time_le`:
  explicit `O(m² log M + log² M)` time bound for `solvePartialIETTimeM`.
-/

public section

namespace Papers.arxiv_2206_11413

open Cslib.Algorithms.Lean

/-! ### Interval Sorting and Gap Extraction -/

/-- Insert a `(start, len)` interval into a list sorted by `start`. -/
@[expose] def insertInterval (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertInterval iv t

theorem insertInterval_nil (iv : ℕ × ℕ) : insertInterval iv [] = [iv] := rfl

theorem insertInterval_cons (iv h : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    insertInterval iv (h :: t) =
      if iv.1 ≤ h.1 then iv :: h :: t else h :: insertInterval iv t := rfl

/-- Insertion sort of `(start, len)` intervals by `start`. -/
@[expose] def sortIntervals : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | h :: t => insertInterval h (sortIntervals t)

theorem sortIntervals_nil : sortIntervals [] = [] := rfl

theorem sortIntervals_cons (h : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    sortIntervals (h :: t) = insertInterval h (sortIntervals t) := rfl

/-- Extract maximal non-empty gap intervals `(start, len)` in `[cur, M)` outside a list of sorted
disjoint intervals. -/
@[expose] def extractGapsAux (cur M : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => if cur < M then [(cur, M - cur)] else []
  | (s, l) :: rest =>
    let tail := extractGapsAux (s + l) M rest
    if cur < s then (cur, s - cur) :: tail else tail

theorem extractGapsAux_nil (cur M : ℕ) :
    extractGapsAux cur M [] = if cur < M then [(cur, M - cur)] else [] := rfl

theorem extractGapsAux_cons (cur M s l : ℕ) (rest : List (ℕ × ℕ)) :
    extractGapsAux cur M ((s, l) :: rest) =
      let tail := extractGapsAux (s + l) M rest
      if cur < s then (cur, s - cur) :: tail else tail := rfl

/-- Maximal non-empty gaps in `[0, M)` outside `ivs` (after sorting by start). -/
@[expose] def extractGaps (M : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  extractGapsAux 0 M (sortIntervals ivs)

/-- Pack source gap intervals into bands mapping each gap contiguously into `[offset, ...)`. -/
@[expose] def packSrcGaps (offset : ℕ) : List (ℕ × ℕ) → List Band
  | [] => []
  | (s, l) :: rest => Band.mk s offset l :: packSrcGaps (offset + l) rest

theorem packSrcGaps_nil (offset : ℕ) : packSrcGaps offset [] = [] := rfl

theorem packSrcGaps_cons (offset s l : ℕ) (rest : List (ℕ × ℕ)) :
    packSrcGaps offset ((s, l) :: rest) = Band.mk s offset l :: packSrcGaps (offset + l) rest := rfl

/-- Pack target gap intervals into bands mapping `[offset, ...)` contiguously into each gap. -/
@[expose] def packTgtGaps (offset : ℕ) : List (ℕ × ℕ) → List Band
  | [] => []
  | (t, l) :: rest => Band.mk offset t l :: packTgtGaps (offset + l) rest

theorem packTgtGaps_nil (offset : ℕ) : packTgtGaps offset [] = [] := rfl

theorem packTgtGaps_cons (offset t l : ℕ) (rest : List (ℕ × ℕ)) :
    packTgtGaps offset ((t, l) :: rest) = Band.mk offset t l :: packTgtGaps (offset + l) rest := rfl

/-- Inverse lookup in a list of gap bands: find the band whose target contains `y` and return
`b.invApply y`. -/
@[expose] def invEvalGapBands (y : ℕ) : List Band → ℕ
  | [] => y
  | b :: bs =>
    if b.tgtStart ≤ y ∧ y < b.tgtStart + b.len then b.invApply y else invEvalGapBands y bs

theorem invEvalGapBands_nil (y : ℕ) : invEvalGapBands y [] = y := rfl

theorem invEvalGapBands_cons (y : ℕ) (b : Band) (bs : List Band) :
    invEvalGapBands y (b :: bs) =
      if b.tgtStart ≤ y ∧ y < b.tgtStart + b.len then b.invApply y else invEvalGapBands y bs := rfl

/-- Number of missing elements `M - ∑ b.len` outside the domain (and codomain) of `f`. -/
@[expose] def PartialIET.missingCount (f : PartialIET) : ℕ :=
  f.rangeLen - (f.bands.map fun b => b.len).sum

/-- Raw band list of Eppstein's four-part completion `f̄` (when `0 < f.missingCount`). -/
@[expose] def completePartialIETBands (f : PartialIET) : List Band :=
  let M := f.rangeLen
  let m := f.missingCount
  let srcGaps := extractGaps M (f.bands.map fun b => (b.srcStart, b.len))
  let tgtGaps := extractGaps M (f.bands.map fun b => (b.tgtStart, b.len))
  let part2 := packSrcGaps M srcGaps
  let part3 := if 0 < M * m then [Band.mk M (M + m) (M * m)] else []
  let part4 := packTgtGaps (M * m + M) tgtGaps
  f.bands ++ part2 ++ part3 ++ part4

/-- Extended range length `M * m_miss + M + m_miss` of Eppstein's completion `f̄`. -/
@[expose] def completePartialIETRange (f : PartialIET) : ℕ :=
  let M := f.rangeLen
  let m := f.missingCount
  M * m + M + m

theorem completePartialIETRange_eq (f : PartialIET) :
    completePartialIETRange f = f.rangeLen * f.missingCount + f.rangeLen + f.missingCount := rfl

/-! ### Correctness of Sorting and Gap Extraction -/

/-- Well-formedness of a list of positive-length pairwise-disjoint intervals inside `[0, M)`. -/
private structure ValidIntervals (M : ℕ) (ivs : List (ℕ × ℕ)) : Prop where
  len_pos : ∀ iv ∈ ivs, 0 < iv.2
  le_M : ∀ iv ∈ ivs, iv.1 + iv.2 ≤ M
  disj : ∀ (i j : Fin ivs.length), i ≠ j →
    ∀ x, ¬ ((ivs[i].1 ≤ x ∧ x < ivs[i].1 + ivs[i].2) ∧
            (ivs[j].1 ≤ x ∧ x < ivs[j].1 + ivs[j].2))

private theorem insertInterval_perm (iv : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    List.Perm (insertInterval iv l) (iv :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    simp only [insertInterval]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons h ih).trans (List.Perm.swap iv h t)

private theorem sortIntervals_perm (l : List (ℕ × ℕ)) : List.Perm (sortIntervals l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih => exact (insertInterval_perm h _).trans (List.Perm.cons h ih)

private theorem insertInterval_sorted (iv : ℕ × ℕ) {l : List (ℕ × ℕ)}
    (hs : l.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval iv l).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction l with
  | nil => simp [insertInterval]
  | cons h t ih =>
    rw [List.pairwise_cons] at hs
    simp only [insertInterval]
    split_ifs with hle
    · exact List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hle
        · exact le_trans hle (hs.1 x hxt), List.pairwise_cons.mpr hs⟩
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hs.2⟩
      have hmem := (insertInterval_perm iv t).subset hx
      rcases List.mem_cons.mp hmem with rfl | hxt
      · omega
      · exact hs.1 x hxt

private theorem sortIntervals_sorted (l : List (ℕ × ℕ)) :
    (sortIntervals l).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction l with
  | nil => simp [sortIntervals]
  | cons h t ih => exact insertInterval_sorted h ih

private theorem validIntervals_of_perm {M : ℕ} {l₁ l₂ : List (ℕ × ℕ)}
    (hp : List.Perm l₁ l₂) (hv : ValidIntervals M l₂) : ValidIntervals M l₁ := by
  have hnodup2 : l₂.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    by_contra hne
    dsimp only at heq
    have hpos := hv.len_pos _ (List.getElem_mem i.2)
    have hdisj := hv.disj i j hne l₂[i.1].1
    simp only [Fin.getElem_fin] at hdisj
    exact hdisj ⟨⟨le_refl _, by omega⟩, ⟨by rw [← heq], by rw [← heq]; omega⟩⟩
  have hnodup1 : l₁.Nodup := hp.nodup_iff.mpr hnodup2
  refine ⟨fun iv hiv => hv.len_pos iv (hp.subset hiv),
    fun iv hiv => hv.le_M iv (hp.subset hiv), ?_⟩
  intro i j hij x ⟨hi, hj⟩
  have hne_val : l₁[i] ≠ l₁[j] := fun heq => hij (List.nodup_iff_injective_getElem.mp hnodup1 heq)
  obtain ⟨i₂, hi₂, heqi⟩ := List.getElem_of_mem (hp.subset (List.getElem_mem i.2))
  obtain ⟨j₂, hj₂, heqj⟩ := List.getElem_of_mem (hp.subset (List.getElem_mem j.2))
  have hij₂ : (⟨i₂, hi₂⟩ : Fin l₂.length) ≠ ⟨j₂, hj₂⟩ := fun h => by
    have : i₂ = j₂ := congrArg Fin.val h
    subst this; exact hne_val (heqi.symm.trans heqj)
  exact hv.disj ⟨i₂, hi₂⟩ ⟨j₂, hj₂⟩ hij₂ x
    ⟨by simpa [heqi] using hi, by simpa [heqj] using hj⟩

/-- Sorted pairwise-disjoint positive-length intervals are strictly ordered end-to-start. -/
private theorem sorted_valid_end_le {M : ℕ} {l : List (ℕ × ℕ)}
    (hv : ValidIntervals M l) (hs : l.Pairwise (fun a b => a.1 ≤ b.1)) :
    l.Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hs ⊢
    have hv_as : ValidIntervals M as :=
      ⟨fun x hx => hv.len_pos x (List.mem_cons_of_mem _ hx),
       fun x hx => hv.le_M x (List.mem_cons_of_mem _ hx),
       fun i j hij => hv.disj i.succ j.succ (by simpa using hij)⟩
    refine ⟨fun b hb => ?_, ih hv_as hs.2⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hle := hs.1 as[k] hb
    have hpos := hv.len_pos as[k] (List.mem_cons_of_mem _ hb)
    by_contra hgt; push Not at hgt
    have hdisj := hv.disj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) as[k].1
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hdisj
    exact hdisj ⟨⟨hle, hgt⟩, ⟨le_refl _, by omega⟩⟩

/-- Key invariant for `extractGapsAux cur M l` on end-to-start ordered intervals in `[cur, M)`. -/
private theorem extractGapsAux_spec (M : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), cur ≤ M →
      (∀ iv ∈ l, 0 < iv.2 ∧ cur ≤ iv.1 ∧ iv.1 + iv.2 ≤ M) →
      l.Pairwise (fun a b => a.1 + a.2 ≤ b.1) →
      let gaps := extractGapsAux cur M l
      gaps.length ≤ l.length + 1 ∧
      (∀ g ∈ gaps, 0 < g.2 ∧ cur ≤ g.1 ∧ g.1 + g.2 ≤ M) ∧
      gaps.Pairwise (fun a b => a.1 + a.2 ≤ b.1) ∧
      (gaps.map Prod.snd).sum + (l.map Prod.snd).sum = M - cur ∧
      (∀ x, cur ≤ x → x < M →
        ((∃ iv ∈ l, iv.1 ≤ x ∧ x < iv.1 + iv.2) ↔
          ¬ ∃ g ∈ gaps, g.1 ≤ x ∧ x < g.1 + g.2)) := by
  intro l
  induction l with
  | nil =>
    intro cur hcur _ _
    simp only [extractGapsAux]
    by_cases hlt : cur < M
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp, fun g hg => ?_, List.pairwise_singleton _ _, by simp,
        fun x hx1 hx2 => ?_⟩
      · simp only [List.mem_singleton] at hg
        subst hg
        exact ⟨by omega, le_refl _, by omega⟩
      · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_not]
        exact ⟨(cur, M - cur), List.mem_singleton_self _, hx1, by omega⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp, fun g hg => (List.not_mem_nil hg).elim, List.Pairwise.nil, by simp; omega,
        fun x hx1 hx2 => by omega⟩
  | cons iv rest ih =>
    rcases iv with ⟨s, len⟩
    intro cur hcur hdom hpw
    rw [List.pairwise_cons] at hpw
    have hiv := hdom (s, len) List.mem_cons_self
    have hrest_dom : ∀ p ∈ rest, 0 < p.2 ∧ s + len ≤ p.1 ∧ p.1 + p.2 ≤ M := fun p hp =>
      ⟨(hdom p (List.mem_cons_of_mem _ hp)).1, hpw.1 p hp,
       (hdom p (List.mem_cons_of_mem _ hp)).2.2⟩
    obtain ⟨hlen, hgdom, hgpw, hgsum, hgcov⟩ := ih (s + len) hiv.2.2 hrest_dom hpw.2
    simp only [extractGapsAux]
    by_cases hlt : cur < s
    · simp only [hlt, ↓reduceIte, List.length_cons, List.mem_cons, List.pairwise_cons,
        List.map_cons, List.sum_cons]
      refine ⟨by omega, ?_, ?_, by omega, ?_⟩
      · intro g hg
        rcases hg with rfl | hgt
        · exact ⟨by omega, le_refl _, by omega⟩
        · have := hgdom g hgt; exact ⟨this.1, by omega, this.2.2⟩
      · exact ⟨fun g hg => by have := hgdom g hg; omega, hgpw⟩
      · intro x hx1 hx2
        by_cases hx_s : x < s
        · constructor
          · rintro ⟨iv, hiv', h1, h2⟩
            rcases hiv' with rfl | hrest
            · omega
            · have := hrest_dom iv hrest; omega
          · intro hnot
            exact absurd ⟨(cur, s - cur), Or.inl rfl, hx1, by omega⟩ hnot
        · by_cases hx_end : x < s + len
          · constructor
            · intro _; rintro ⟨g, hg, hg1, hg2⟩
              rcases hg with rfl | hgt
              · dsimp only at hg1 hg2; omega
              · have := hgdom g hgt; omega
            · intro _; exact ⟨(s, len), Or.inl rfl, by omega, hx_end⟩
          · have htail := hgcov x (by omega) hx2
            constructor
            · rintro ⟨iv, hiv', h1, h2⟩ ⟨g, hg, hg1, hg2⟩
              rcases hg with rfl | hgt
              · dsimp only at hg1 hg2; omega
              · rcases hiv' with rfl | hrest
                · omega
                · exact htail.mp ⟨iv, hrest, h1, h2⟩ ⟨g, hgt, hg1, hg2⟩
            · intro hnot
              have hnot_tail : ¬ ∃ g ∈ extractGapsAux (s + len) M rest,
                  g.1 ≤ x ∧ x < g.1 + g.2 := fun ⟨g, hg, h1, h2⟩ =>
                hnot ⟨g, Or.inr hg, h1, h2⟩
              obtain ⟨iv, hiv', h1, h2⟩ := htail.mpr hnot_tail
              exact ⟨iv, Or.inr hiv', h1, h2⟩
    · simp only [hlt, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]
      have hcur_eq : cur = s := by omega
      refine ⟨by omega, fun g hg => ?_, hgpw, by omega, ?_⟩
      · have := hgdom g hg; exact ⟨this.1, by omega, this.2.2⟩
      · intro x hx1 hx2
        by_cases hx_end : x < s + len
        · constructor
          · intro _; rintro ⟨g, hg, hg1, hg2⟩
            have := hgdom g hg; omega
          · intro _; exact ⟨(s, len), List.mem_cons_self, by omega, hx_end⟩
        · have htail := hgcov x (by omega) hx2
          constructor
          · rintro ⟨iv, hiv', h1, h2⟩
            rcases List.mem_cons.mp hiv' with rfl | hrest
            · omega
            · exact htail.mp ⟨iv, hrest, h1, h2⟩
          · intro hnot
            obtain ⟨iv, hiv', h1, h2⟩ := htail.mpr hnot
            exact ⟨iv, List.mem_cons_of_mem _ hiv', h1, h2⟩

private theorem sum_band_len_le (f : PartialIET) :
    (f.bands.map fun b => b.len).sum ≤ f.rangeLen := by
  let ivs := f.bands.map fun b => (b.srcStart, b.len)
  have hv : ValidIntervals f.rangeLen ivs := by
    refine ⟨?_, ?_, ?_⟩
    · intro iv hiv; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.len_pos b hb
    · intro iv hiv; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.src_le b hb
    · intro i j hij x ⟨hi, hj⟩
      have hij' : (⟨i.1, by simpa [ivs] using i.2⟩ : Fin f.bands.length) ≠
          ⟨j.1, by simpa [ivs] using j.2⟩ :=
        fun h => hij (Fin.ext (congrArg (fun k : Fin f.bands.length => k.1) h))
      exact f.src_disjoint _ _ hij' x
        ⟨(Band.inSrc_iff _ _).mpr (by simpa [ivs] using hi),
         (Band.inSrc_iff _ _).mpr (by simpa [ivs] using hj)⟩
  have hperm := sortIntervals_perm ivs
  have hv_s := validIntervals_of_perm hperm hv
  have hpw := sorted_valid_end_le hv_s (sortIntervals_sorted ivs)
  have hspec := extractGapsAux_spec f.rangeLen (sortIntervals ivs) 0 (Nat.zero_le _)
    (fun iv hiv => ⟨hv_s.len_pos iv hiv, Nat.zero_le _, hv_s.le_M iv hiv⟩) hpw
  have hsum_eq : ((sortIntervals ivs).map Prod.snd).sum = (f.bands.map fun b => b.len).sum := by
    rw [(hperm.map Prod.snd).sum_eq]
    simp only [ivs, List.map_map]; rfl
  have hsum := hspec.2.2.2.1
  omega

private theorem packSrcGaps_spec :
    ∀ (gaps : List (ℕ × ℕ)) (off : ℕ),
      (∀ g ∈ gaps, 0 < g.2) →
      gaps.Pairwise (fun a b => a.1 + a.2 ≤ b.1) →
      let bs := packSrcGaps off gaps
      let total := (gaps.map Prod.snd).sum
      bs.length = gaps.length ∧
      (∀ b ∈ bs, 0 < b.len ∧ off ≤ b.tgtStart ∧ b.tgtStart + b.len ≤ off + total) ∧
      (∀ b ∈ bs, (b.srcStart, b.len) ∈ gaps) ∧
      (∀ (i j : Fin bs.length), i ≠ j →
        ∀ x, ¬ (bs[i].inSrc x ∧ bs[j].inSrc x)) ∧
      (∀ (i j : Fin bs.length), i ≠ j →
        ∀ y, ¬ (bs[i].inTgt y ∧ bs[j].inTgt y)) ∧
      (∀ x, (∃ b ∈ bs, b.inSrc x) ↔ (∃ g ∈ gaps, g.1 ≤ x ∧ x < g.1 + g.2)) ∧
      (∀ y, (∃ b ∈ bs, b.inTgt y) ↔ (off ≤ y ∧ y < off + total)) := by
  intro gaps
  induction gaps with
  | nil =>
    intro off _ _
    simp [packSrcGaps]
  | cons g gs ih =>
    rcases g with ⟨s, l⟩
    intro off hpos hpw
    rw [List.pairwise_cons] at hpw
    have hl_pos : 0 < l := hpos (s, l) List.mem_cons_self
    obtain ⟨hlen, hdom, hmem_g, hsdisj, htdisj, hscov, htcov⟩ :=
      ih (off + l) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hpw.2
    simp only [packSrcGaps, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact ⟨hl_pos, le_refl _, by dsimp only; omega⟩
      · have := hdom b hbs; exact ⟨this.1, by omega, by omega⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem_g b hbs)
    · intro i j hij x ⟨hi, hj⟩
      have hi' := (Band.inSrc_iff _ _).mp hi
      have hj' := (Band.inSrc_iff _ _).mp hj
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j' =>
          have hmem := hmem_g _ (List.getElem_mem j'.2)
          have hle := hpw.1 _ hmem
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hle
          omega
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hmem := hmem_g _ (List.getElem_mem i'.2)
          have hle := hpw.1 _ hmem
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hle
          omega
        | succ j' =>
          exact hsdisj i' j' (fun h => hij (congrArg Fin.succ h)) x ⟨hi, hj⟩
    · intro i j hij y ⟨hi, hj⟩
      have hi' := (Band.inTgt_iff _ _).mp hi
      have hj' := (Band.inTgt_iff _ _).mp hj
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j' =>
          have hbd := hdom _ (List.getElem_mem j'.2)
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hbd
          omega
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hbd := hdom _ (List.getElem_mem i'.2)
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hbd
          omega
        | succ j' =>
          exact htdisj i' j' (fun h => hij (congrArg Fin.succ h)) y ⟨hi, hj⟩
    · intro x
      constructor
      · rintro ⟨b, hb, hbx⟩
        rcases List.mem_cons.mp hb with rfl | hbs
        · exact ⟨(s, l), List.mem_cons_self, (Band.inSrc_iff _ _).mp hbx⟩
        · obtain ⟨g', hg', h1, h2⟩ := (hscov x).mp ⟨b, hbs, hbx⟩
          exact ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩
      · rintro ⟨g', hg', h1, h2⟩
        rcases List.mem_cons.mp hg' with rfl | hgs
        · exact ⟨Band.mk s off l, List.mem_cons_self, (Band.inSrc_iff _ _).mpr ⟨h1, h2⟩⟩
        · obtain ⟨b, hb, hbx⟩ := (hscov x).mpr ⟨g', hgs, h1, h2⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
    · intro y
      constructor
      · rintro ⟨b, hb, hby⟩
        have hby' := (Band.inTgt_iff _ _).mp hby
        rcases List.mem_cons.mp hb with rfl | hbs
        · dsimp only at hby' ⊢; omega
        · have := (htcov y).mp ⟨b, hbs, hby⟩; omega
      · rintro ⟨hy1, hy2⟩
        by_cases hyl : y < off + l
        · exact ⟨Band.mk s off l, List.mem_cons_self, (Band.inTgt_iff _ _).mpr ⟨hy1, hyl⟩⟩
        · obtain ⟨b, hb, hby⟩ := (htcov y).mpr ⟨by omega, by omega⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hby⟩

private theorem packTgtGaps_spec :
    ∀ (gaps : List (ℕ × ℕ)) (off : ℕ),
      (∀ g ∈ gaps, 0 < g.2) →
      gaps.Pairwise (fun a b => a.1 + a.2 ≤ b.1) →
      let bs := packTgtGaps off gaps
      let total := (gaps.map Prod.snd).sum
      bs.length = gaps.length ∧
      (∀ b ∈ bs, 0 < b.len ∧ off ≤ b.srcStart ∧ b.srcStart + b.len ≤ off + total) ∧
      (∀ b ∈ bs, (b.tgtStart, b.len) ∈ gaps) ∧
      (∀ (i j : Fin bs.length), i ≠ j →
        ∀ x, ¬ (bs[i].inSrc x ∧ bs[j].inSrc x)) ∧
      (∀ (i j : Fin bs.length), i ≠ j →
        ∀ y, ¬ (bs[i].inTgt y ∧ bs[j].inTgt y)) ∧
      (∀ x, (∃ b ∈ bs, b.inSrc x) ↔ (off ≤ x ∧ x < off + total)) ∧
      (∀ y, (∃ b ∈ bs, b.inTgt y) ↔ (∃ g ∈ gaps, g.1 ≤ y ∧ y < g.1 + g.2)) := by
  intro gaps
  induction gaps with
  | nil => intro off _ _; simp [packTgtGaps]
  | cons g gs ih =>
    rcases g with ⟨t, l⟩
    intro off hpos hpw
    rw [List.pairwise_cons] at hpw
    have hl_pos : 0 < l := hpos (t, l) List.mem_cons_self
    obtain ⟨hlen, hdom, hmem_g, hsdisj, htdisj, hscov, htcov⟩ :=
      ih (off + l) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hpw.2
    simp only [packTgtGaps, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact ⟨hl_pos, le_refl _, by dsimp only; omega⟩
      · have := hdom b hbs; exact ⟨this.1, by omega, by omega⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem_g b hbs)
    · intro i j hij x ⟨hi, hj⟩
      have hi' := (Band.inSrc_iff _ _).mp hi
      have hj' := (Band.inSrc_iff _ _).mp hj
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j' =>
          have hbd := hdom _ (List.getElem_mem j'.2)
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hbd
          omega
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hbd := hdom _ (List.getElem_mem i'.2)
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hbd
          omega
        | succ j' =>
          exact hsdisj i' j' (fun h => hij (congrArg Fin.succ h)) x ⟨hi, hj⟩
    · intro i j hij y ⟨hi, hj⟩
      have hi' := (Band.inTgt_iff _ _).mp hi
      have hj' := (Band.inTgt_iff _ _).mp hj
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j' =>
          have hmem := hmem_g _ (List.getElem_mem j'.2)
          have hle := hpw.1 _ hmem
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hle
          omega
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hmem := hmem_g _ (List.getElem_mem i'.2)
          have hle := hpw.1 _ hmem
          simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ] at hi' hj' hle
          omega
        | succ j' =>
          exact htdisj i' j' (fun h => hij (congrArg Fin.succ h)) y ⟨hi, hj⟩
    · intro x
      constructor
      · rintro ⟨b, hb, hbx⟩
        have hbx' := (Band.inSrc_iff _ _).mp hbx
        rcases List.mem_cons.mp hb with rfl | hbs
        · dsimp only at hbx' ⊢; omega
        · have := (hscov x).mp ⟨b, hbs, hbx⟩; omega
      · rintro ⟨hx1, hx2⟩
        by_cases hxl : x < off + l
        · exact ⟨Band.mk off t l, List.mem_cons_self, (Band.inSrc_iff _ _).mpr ⟨hx1, hxl⟩⟩
        · obtain ⟨b, hb, hbx⟩ := (hscov x).mpr ⟨by omega, by omega⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
    · intro y
      constructor
      · rintro ⟨b, hb, hby⟩
        rcases List.mem_cons.mp hb with rfl | hbs
        · exact ⟨(t, l), List.mem_cons_self, (Band.inTgt_iff _ _).mp hby⟩
        · obtain ⟨g', hg', h1, h2⟩ := (htcov y).mp ⟨b, hbs, hby⟩
          exact ⟨g', List.mem_cons_of_mem _ hg', h1, h2⟩
      · rintro ⟨g', hg', h1, h2⟩
        rcases List.mem_cons.mp hg' with rfl | hgs
        · exact ⟨Band.mk off t l, List.mem_cons_self, (Band.inTgt_iff _ _).mpr ⟨h1, h2⟩⟩
        · obtain ⟨b, hb, hby⟩ := (htcov y).mpr ⟨g', hgs, h1, h2⟩
          exact ⟨b, List.mem_cons_of_mem _ hb, hby⟩

private theorem append_disjoint {l₁ l₂ : List Band} (P : Band → Prop)
    (h1 : ∀ (i j : Fin l₁.length), i ≠ j → ¬ (P l₁[i] ∧ P l₁[j]))
    (h2 : ∀ (i j : Fin l₂.length), i ≠ j → ¬ (P l₂[i] ∧ P l₂[j]))
    (hcross : ∀ b₁ ∈ l₁, ∀ b₂ ∈ l₂, ¬ (P b₁ ∧ P b₂)) :
    ∀ (i j : Fin (l₁ ++ l₂).length), i ≠ j → ¬ (P (l₁ ++ l₂)[i] ∧ P (l₁ ++ l₂)[j]) := by
  intro i j hij ⟨hiP, hjP⟩
  have hilt : i.1 < l₁.length + l₂.length := by simpa [List.length_append] using i.isLt
  have hjlt : j.1 < l₁.length + l₂.length := by simpa [List.length_append] using j.isLt
  by_cases hi : i.1 < l₁.length <;> by_cases hj : j.1 < l₁.length
  · simp only [Fin.getElem_fin, List.getElem_append_left hi, List.getElem_append_left hj] at hiP hjP
    exact h1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
      (fun h => hij (Fin.ext (congrArg (fun k : Fin l₁.length => k.1) h))) ⟨hiP, hjP⟩
  · simp only [Fin.getElem_fin, List.getElem_append_left hi,
      List.getElem_append_right (not_lt.mp hj)] at hiP hjP
    have hj2 : j.1 - l₁.length < l₂.length := by omega
    exact hcross _ (List.getElem_mem hi) _ (List.getElem_mem hj2) ⟨hiP, hjP⟩
  · simp only [Fin.getElem_fin, List.getElem_append_right (not_lt.mp hi),
      List.getElem_append_left hj] at hiP hjP
    have hi2 : i.1 - l₁.length < l₂.length := by omega
    exact hcross _ (List.getElem_mem hj) _ (List.getElem_mem hi2) ⟨hjP, hiP⟩
  · simp only [Fin.getElem_fin, List.getElem_append_right (not_lt.mp hi),
      List.getElem_append_right (not_lt.mp hj)] at hiP hjP
    have hi2 : i.1 - l₁.length < l₂.length := by omega
    have hj2 : j.1 - l₁.length < l₂.length := by omega
    exact h2 ⟨i.1 - l₁.length, hi2⟩ ⟨j.1 - l₁.length, hj2⟩
      (fun h => hij (Fin.ext (by
        have := congrArg (fun k : Fin l₂.length => k.1) h; dsimp only at this; omega)))
      ⟨hiP, hjP⟩

/-! ### Eppstein's Completion `completePartialIET` and Partial IET Solver (Lemma 2) -/

/-- Construct Eppstein's complete integer interval exchange transformation `f̄` on
`[0, M * m + M + m)` (where `m = f.missingCount`) from any `PartialIET`. -/
def completePartialIET (f : PartialIET) : CompleteIET := by
  let M := f.rangeLen
  let m := f.missingCount
  let srcIvs := f.bands.map fun b => (b.srcStart, b.len)
  let tgtIvs := f.bands.map fun b => (b.tgtStart, b.len)
  let srcGaps := extractGaps M srcIvs
  let tgtGaps := extractGaps M tgtIvs
  let part2 := packSrcGaps M srcGaps
  let part3 : List Band := if 0 < M * m then [Band.mk M (M + m) (M * m)] else []
  let part4 := packTgtGaps (M * m + M) tgtGaps
  have hsum_le : (f.bands.map fun b => b.len).sum ≤ M := sum_band_len_le f
  have hsrc_v : ValidIntervals M srcIvs := by
    refine ⟨fun iv hiv => ?_, fun iv hiv => ?_, fun i j hij x ⟨hi, hj⟩ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.len_pos b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.src_le b hb
    · have hij' : (⟨i.1, by simpa [srcIvs] using i.2⟩ : Fin f.bands.length) ≠
          ⟨j.1, by simpa [srcIvs] using j.2⟩ :=
        fun h => hij (Fin.ext (congrArg (fun k : Fin f.bands.length => k.1) h))
      exact f.src_disjoint _ _ hij' x
        ⟨(Band.inSrc_iff _ _).mpr (by simpa [srcIvs] using hi),
         (Band.inSrc_iff _ _).mpr (by simpa [srcIvs] using hj)⟩
  have htgt_v : ValidIntervals M tgtIvs := by
    refine ⟨fun iv hiv => ?_, fun iv hiv => ?_, fun i j hij x ⟨hi, hj⟩ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.len_pos b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.tgt_le b hb
    · have hij' : (⟨i.1, by simpa [tgtIvs] using i.2⟩ : Fin f.bands.length) ≠
          ⟨j.1, by simpa [tgtIvs] using j.2⟩ :=
        fun h => hij (Fin.ext (congrArg (fun k : Fin f.bands.length => k.1) h))
      exact f.tgt_disjoint _ _ hij' x
        ⟨(Band.inTgt_iff _ _).mpr (by simpa [tgtIvs] using hi),
         (Band.inTgt_iff _ _).mpr (by simpa [tgtIvs] using hj)⟩
  have hps := sortIntervals_perm srcIvs
  have hpt := sortIntervals_perm tgtIvs
  have hvs := validIntervals_of_perm hps hsrc_v
  have hvt := validIntervals_of_perm hpt htgt_v
  have hsg := extractGapsAux_spec M (sortIntervals srcIvs) 0 (Nat.zero_le _)
    (fun iv hiv => ⟨hvs.len_pos iv hiv, Nat.zero_le _, hvs.le_M iv hiv⟩)
    (sorted_valid_end_le hvs (sortIntervals_sorted srcIvs))
  have htg := extractGapsAux_spec M (sortIntervals tgtIvs) 0 (Nat.zero_le _)
    (fun iv hiv => ⟨hvt.len_pos iv hiv, Nat.zero_le _, hvt.le_M iv hiv⟩)
    (sorted_valid_end_le hvt (sortIntervals_sorted tgtIvs))
  have hsg_sum : (srcGaps.map Prod.snd).sum = m := by
    have h1 := hsg.2.2.2.1
    have h2 : ((sortIntervals srcIvs).map Prod.snd).sum = (f.bands.map fun b => b.len).sum := by
      rw [(hps.map Prod.snd).sum_eq]; simp only [srcIvs, List.map_map]; rfl
    change (srcGaps.map Prod.snd).sum + _ = M - 0 at h1
    dsimp only [m, PartialIET.missingCount]; omega
  have htg_sum : (tgtGaps.map Prod.snd).sum = m := by
    have h1 := htg.2.2.2.1
    have h2 : ((sortIntervals tgtIvs).map Prod.snd).sum = (f.bands.map fun b => b.len).sum := by
      rw [(hpt.map Prod.snd).sum_eq]; simp only [tgtIvs, List.map_map]; rfl
    change (tgtGaps.map Prod.snd).sum + _ = M - 0 at h1
    dsimp only [m, PartialIET.missingCount]; omega
  obtain ⟨hp2_len, hp2_dom, hp2_mem, hp2_sdisj, hp2_tdisj, hp2_scov, hp2_tcov⟩ :=
    packSrcGaps_spec srcGaps M (fun g hg => (hsg.2.1 g hg).1) hsg.2.2.1
  obtain ⟨hp4_len, hp4_dom, hp4_mem, hp4_sdisj, hp4_tdisj, hp4_scov, hp4_tcov⟩ :=
    packTgtGaps_spec tgtGaps (M * m + M) (fun g hg => (htg.2.1 g hg).1) htg.2.2.1
  have hsrc_cov_iff : ∀ x < M, f.inDomain x ↔ ∃ iv ∈ sortIntervals srcIvs,
      iv.1 ≤ x ∧ x < iv.1 + iv.2 := by
    intro x _
    rw [f.inDomain_iff]
    constructor
    · rintro ⟨b, hb, hbx⟩
      exact ⟨(b.srcStart, b.len), hps.symm.subset (List.mem_map.mpr ⟨b, hb, rfl⟩),
        (Band.inSrc_iff _ _).mp hbx⟩
    · rintro ⟨iv, hiv, h1, h2⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hps.subset hiv)
      exact ⟨b, hb, (Band.inSrc_iff _ _).mpr ⟨h1, h2⟩⟩
  have htgt_cov_iff : ∀ y < M, f.inCodomain y ↔ ∃ iv ∈ sortIntervals tgtIvs,
      iv.1 ≤ y ∧ y < iv.1 + iv.2 := by
    intro y _
    rw [f.inCodomain_iff]
    constructor
    · rintro ⟨b, hb, hby⟩
      exact ⟨(b.tgtStart, b.len), hpt.symm.subset (List.mem_map.mpr ⟨b, hb, rfl⟩),
        (Band.inTgt_iff _ _).mp hby⟩
    · rintro ⟨iv, hiv, h1, h2⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hpt.subset hiv)
      exact ⟨b, hb, (Band.inTgt_iff _ _).mpr ⟨h1, h2⟩⟩
  refine
    { rangeLen := completePartialIETRange f
      bands := completePartialIETBands f
      len_pos := ?_
      src_le := ?_
      tgt_le := ?_
      src_disjoint := ?_
      tgt_disjoint := ?_
      src_cover := ?_
      tgt_cover := ?_ }
  · intro b hb
    change b ∈ f.bands ++ part2 ++ part3 ++ part4 at hb
    simp only [List.mem_append] at hb
    rcases hb with ((hb1 | hb2) | hb3) | hb4
    · exact f.len_pos b hb1
    · exact (hp2_dom b hb2).1
    · dsimp [part3] at hb3; split_ifs at hb3 with hMm
      · simp only [List.mem_singleton] at hb3; subst hb3; exact hMm
      · cases hb3
    · exact (hp4_dom b hb4).1
  · intro b hb
    change b ∈ f.bands ++ part2 ++ part3 ++ part4 at hb
    simp only [List.mem_append] at hb
    change b.srcStart + b.len ≤ M * m + M + m
    rcases hb with ((hb1 | hb2) | hb3) | hb4
    · have := f.src_le b hb1; omega
    · have := (hsg.2.1 _ (hp2_mem b hb2)).2.2; dsimp only at this; omega
    · dsimp [part3] at hb3; split_ifs at hb3 with hMm
      · simp only [List.mem_singleton] at hb3; subst hb3; dsimp only; omega
      · cases hb3
    · have := (hp4_dom b hb4).2.2; rw [htg_sum] at this; omega
  · intro b hb
    change b ∈ f.bands ++ part2 ++ part3 ++ part4 at hb
    simp only [List.mem_append] at hb
    change b.tgtStart + b.len ≤ M * m + M + m
    rcases hb with ((hb1 | hb2) | hb3) | hb4
    · have := f.tgt_le b hb1; omega
    · have := (hp2_dom b hb2).2.2; rw [hsg_sum] at this; omega
    · dsimp [part3] at hb3; split_ifs at hb3 with hMm
      · simp only [List.mem_singleton] at hb3; subst hb3; dsimp only; omega
      · cases hb3
    · have := (htg.2.1 _ (hp4_mem b hb4)).2.2; dsimp only at this; omega
  · intro i j hij x
    change ¬ ((f.bands ++ part2 ++ part3 ++ part4)[i].inSrc x ∧
              (f.bands ++ part2 ++ part3 ++ part4)[j].inSrc x)
    have h12 : ∀ (p q : Fin (f.bands ++ part2).length), p ≠ q →
        ¬ ((f.bands ++ part2)[p].inSrc x ∧ (f.bands ++ part2)[q].inSrc x) := by
      apply append_disjoint (fun b => b.inSrc x)
      · exact fun p q hpq => f.src_disjoint p q hpq x
      · exact fun p q hpq => hp2_sdisj p q hpq x
      · intro b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩
        have hx_lt : x < M := lt_of_lt_of_le ((Band.inSrc_iff _ _).mp h₁).2 (f.src_le b₁ hb₁)
        have hd : f.inDomain x := f.inDomain_iff x |>.mpr ⟨b₁, hb₁, h₁⟩
        have hg : ∃ g ∈ srcGaps, g.1 ≤ x ∧ x < g.1 + g.2 := (hp2_scov x).mp ⟨b₂, hb₂, h₂⟩
        exact ((hsg.2.2.2.2 x (Nat.zero_le _) hx_lt).mp ((hsrc_cov_iff x hx_lt).mp hd)) hg
    have h123 : ∀ (p q : Fin (f.bands ++ part2 ++ part3).length), p ≠ q →
        ¬ ((f.bands ++ part2 ++ part3)[p].inSrc x ∧ (f.bands ++ part2 ++ part3)[q].inSrc x) := by
      apply append_disjoint (fun b => b.inSrc x) h12
      · intro p q hpq
        have hp := p.isLt; have hq := q.isLt
        have hle1 : part3.length ≤ 1 := by dsimp [part3]; split_ifs <;> simp
        exact absurd (Fin.ext (by omega)) hpq
      · intro b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩
        have hx1 : x < M := by
          rcases List.mem_append.mp hb₁ with h | h
          · exact lt_of_lt_of_le ((Band.inSrc_iff _ _).mp h₁).2 (f.src_le b₁ h)
          · have := (hsg.2.1 _ (hp2_mem b₁ h)).2.2
            have := ((Band.inSrc_iff _ _).mp h₁).2; dsimp only at *; omega
        have hx2 : M ≤ x := by
          dsimp [part3] at hb₂; split_ifs at hb₂
          · simp only [List.mem_singleton] at hb₂; subst hb₂
            exact ((Band.inSrc_iff _ _).mp h₂).1
          · cases hb₂
        omega
    exact append_disjoint (fun b => b.inSrc x) h123 (fun p q hpq => hp4_sdisj p q hpq x)
      (fun b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩ => by
        have hx1 : x < M * m + M := by
          rcases List.mem_append.mp hb₁ with h12' | h3'
          · rcases List.mem_append.mp h12' with h | h
            · have := lt_of_lt_of_le ((Band.inSrc_iff _ _).mp h₁).2 (f.src_le b₁ h); omega
            · have := (hsg.2.1 _ (hp2_mem b₁ h)).2.2
              have := ((Band.inSrc_iff _ _).mp h₁).2; dsimp only at *; omega
          · dsimp [part3] at h3'; split_ifs at h3'
            · simp only [List.mem_singleton] at h3'; subst h3'
              have := ((Band.inSrc_iff _ _).mp h₁).2; dsimp only at this; omega
            · cases h3'
        have hx2 : M * m + M ≤ x := ((hp4_scov x).mp ⟨b₂, hb₂, h₂⟩).1
        omega) i j hij
  · intro i j hij y
    change ¬ ((f.bands ++ part2 ++ part3 ++ part4)[i].inTgt y ∧
              (f.bands ++ part2 ++ part3 ++ part4)[j].inTgt y)
    have h12 : ∀ (p q : Fin (f.bands ++ part2).length), p ≠ q →
        ¬ ((f.bands ++ part2)[p].inTgt y ∧ (f.bands ++ part2)[q].inTgt y) := by
      apply append_disjoint (fun b => b.inTgt y)
      · exact fun p q hpq => f.tgt_disjoint p q hpq y
      · exact fun p q hpq => hp2_tdisj p q hpq y
      · intro b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩
        have hy1 : y < M := lt_of_lt_of_le ((Band.inTgt_iff _ _).mp h₁).2 (f.tgt_le b₁ hb₁)
        have hy2 : M ≤ y := ((hp2_tcov y).mp ⟨b₂, hb₂, h₂⟩).1
        omega
    have h123 : ∀ (p q : Fin (f.bands ++ part2 ++ part3).length), p ≠ q →
        ¬ ((f.bands ++ part2 ++ part3)[p].inTgt y ∧ (f.bands ++ part2 ++ part3)[q].inTgt y) := by
      apply append_disjoint (fun b => b.inTgt y) h12
      · intro p q hpq
        have hp := p.isLt; have hq := q.isLt
        have hle1 : part3.length ≤ 1 := by dsimp [part3]; split_ifs <;> simp
        exact absurd (Fin.ext (by omega)) hpq
      · intro b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩
        have hy1 : y < M + m := by
          rcases List.mem_append.mp hb₁ with h | h
          · have := lt_of_lt_of_le ((Band.inTgt_iff _ _).mp h₁).2 (f.tgt_le b₁ h); omega
          · have := ((hp2_tcov y).mp ⟨b₁, h, h₁⟩).2; rw [hsg_sum] at this; exact this
        have hy2 : M + m ≤ y := by
          dsimp [part3] at hb₂; split_ifs at hb₂
          · simp only [List.mem_singleton] at hb₂; subst hb₂
            exact ((Band.inTgt_iff _ _).mp h₂).1
          · cases hb₂
        omega
    exact append_disjoint (fun b => b.inTgt y) h123 (fun p q hpq => hp4_tdisj p q hpq y)
      (fun b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩ => by
        have hy2 : y < M := by
          have := (htg.2.1 _ (hp4_mem b₂ hb₂)).2.2
          have := ((Band.inTgt_iff _ _).mp h₂).2; dsimp only at *; omega
        rcases List.mem_append.mp hb₁ with h12' | h3'
        · rcases List.mem_append.mp h12' with h | h
          · have hc : f.inCodomain y := f.inCodomain_iff y |>.mpr ⟨b₁, h, h₁⟩
            have hg : ∃ g ∈ tgtGaps, g.1 ≤ y ∧ y < g.1 + g.2 := (hp4_tcov y).mp ⟨b₂, hb₂, h₂⟩
            exact ((htg.2.2.2.2 y (Nat.zero_le _) hy2).mp ((htgt_cov_iff y hy2).mp hc)) hg
          · have := ((hp2_tcov y).mp ⟨b₁, h, h₁⟩).1; omega
        · dsimp [part3] at h3'; split_ifs at h3'
          · simp only [List.mem_singleton] at h3'; subst h3'
            have := ((Band.inTgt_iff _ _).mp h₁).1; dsimp only at this; omega
          · cases h3') i j hij
  · intro x hx
    change x < M * m + M + m at hx
    by_cases h1 : x < M
    · by_cases hd : f.inDomain x
      · obtain ⟨b, hb, hbx⟩ := (f.inDomain_iff x).mp hd
        exact ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)), hbx⟩
      · have hnot : ¬ ∃ iv ∈ sortIntervals srcIvs, iv.1 ≤ x ∧ x < iv.1 + iv.2 :=
          fun h => hd ((hsrc_cov_iff x h1).mpr h)
        have hgap : ∃ g ∈ srcGaps, g.1 ≤ x ∧ x < g.1 + g.2 :=
          by_contra fun hng => hnot ((hsg.2.2.2.2 x (Nat.zero_le _) h1).mpr hng)
        obtain ⟨b, hb, hbx⟩ := (hp2_scov x).mpr hgap
        exact ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), hbx⟩
    · by_cases h2 : x < M * m + M
      · have hMm : 0 < M * m := by omega
        have hp3_mem : Band.mk M (M + m) (M * m) ∈ part3 := by
          dsimp only [part3]; simp only [hMm, ↓reduceIte, List.mem_singleton]
        refine ⟨Band.mk M (M + m) (M * m),
          List.mem_append_left _ (List.mem_append_right _ hp3_mem), ?_⟩
        rw [Band.inSrc_iff]; dsimp only; omega
      · obtain ⟨b, hb, hbx⟩ := (hp4_scov x).mpr ⟨by omega, by rw [htg_sum]; omega⟩
        exact ⟨b, List.mem_append_right _ hb, hbx⟩
  · intro y hy
    change y < M * m + M + m at hy
    by_cases h1 : y < M
    · by_cases hc : f.inCodomain y
      · obtain ⟨b, hb, hby⟩ := (f.inCodomain_iff y).mp hc
        exact ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)), hby⟩
      · have hnot : ¬ ∃ iv ∈ sortIntervals tgtIvs, iv.1 ≤ y ∧ y < iv.1 + iv.2 :=
          fun h => hc ((htgt_cov_iff y h1).mpr h)
        have hgap : ∃ g ∈ tgtGaps, g.1 ≤ y ∧ y < g.1 + g.2 :=
          by_contra fun hng => hnot ((htg.2.2.2.2 y (Nat.zero_le _) h1).mpr hng)
        obtain ⟨b, hb, hby⟩ := (hp4_tcov y).mpr hgap
        exact ⟨b, List.mem_append_right _ hb, hby⟩
    · by_cases h2 : y < M + m
      · obtain ⟨b, hb, hby⟩ := (hp2_tcov y).mpr ⟨by omega, by rw [hsg_sum]; omega⟩
        exact ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)), hby⟩
      · have hMm : 0 < M * m := by
          rcases Nat.eq_zero_or_pos M with hM0 | hMpos
          · rw [hM0] at hy h2; simp at hy; omega
          · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
            · rw [hm0] at hy h2; simp at hy; omega
            · exact Nat.mul_pos hMpos hmpos
        have hp3_mem : Band.mk M (M + m) (M * m) ∈ part3 := by
          dsimp only [part3]; simp only [hMm, ↓reduceIte, List.mem_singleton]
        refine ⟨Band.mk M (M + m) (M * m),
          List.mem_append_left _ (List.mem_append_right _ hp3_mem), ?_⟩
        rw [Band.inTgt_iff]; dsimp only; omega

theorem completePartialIET_rangeLen (f : PartialIET) :
    (completePartialIET f).rangeLen = completePartialIETRange f := by
  unfold completePartialIET; rfl

theorem completePartialIET_bands (f : PartialIET) :
    (completePartialIET f).bands = completePartialIETBands f := by
  unfold completePartialIET; rfl

/-- The completion `completePartialIET f` has at most `3 * f.bands.length + 3` bands. -/
theorem completePartialIET_bands_length_le (f : PartialIET) :
    (completePartialIET f).bands.length ≤ 3 * f.bands.length + 3 := by
  rw [completePartialIET_bands]
  simp only [completePartialIETBands, List.length_append]
  have h1 : ∀ (l : List (ℕ × ℕ)) (cur M : ℕ), (extractGapsAux cur M l).length ≤ l.length + 1 := by
    intro l
    induction l with
    | nil => intro cur M; simp only [extractGapsAux]; split_ifs <;> simp
    | cons a as ih =>
      rcases a with ⟨s, len⟩
      intro cur M
      simp only [extractGapsAux, List.length_cons]
      have := ih (s + len) M
      split_ifs
      · simp only [List.length_cons]; omega
      · omega
  have h2 : ∀ (off : ℕ) (l : List (ℕ × ℕ)), (packSrcGaps off l).length = l.length := by
    intro off l
    induction l generalizing off with
    | nil => rfl
    | cons a as ih => rcases a with ⟨s, len⟩; simp [packSrcGaps, ih]
  have h3 : ∀ (off : ℕ) (l : List (ℕ × ℕ)), (packTgtGaps off l).length = l.length := by
    intro off l
    induction l generalizing off with
    | nil => rfl
    | cons a as ih => rcases a with ⟨t, len⟩; simp [packTgtGaps, ih]
  have hps := (sortIntervals_perm (f.bands.map fun b => (b.srcStart, b.len))).length_eq
  have hpt := (sortIntervals_perm (f.bands.map fun b => (b.tgtStart, b.len))).length_eq
  have hs := h1 (sortIntervals (f.bands.map fun b => (b.srcStart, b.len))) 0 f.rangeLen
  have ht := h1 (sortIntervals (f.bands.map fun b => (b.tgtStart, b.len))) 0 f.rangeLen
  have hp3 : (if 0 < f.rangeLen * f.missingCount then
      [Band.mk f.rangeLen (f.rangeLen + f.missingCount) (f.rangeLen * f.missingCount)]
    else []).length ≤ 1 := by split_ifs <;> simp
  rw [h2, h3]
  simp only [extractGaps, List.length_map] at hs ht hps hpt ⊢
  omega

/-- Fast solver for the iterated partial integer interval exchange transformation problem:
returns `(y, t)` where `y` is the unique exit outside `f.inDomain` and `t` is the exact
number of steps from `x` to `y`. -/
@[expose] def solvePartialIET (f : PartialIET) (x : ℕ) : ℕ × ℕ :=
  let M := f.rangeLen
  let m := f.missingCount
  let srcGaps := extractGaps M (f.bands.map fun b => (b.srcStart, b.len))
  let part2 := packSrcGaps M srcGaps
  let z := (ietFastAdvance ((completePartialIETBands f).map Band.toWeighted)
    (completePartialIETRange f) x M).1
  let y' := M + (z - M) % m
  let t := M - 1 - (z - M) / m
  (invEvalGapBands y' part2, t)

private theorem invEvalGapBands_apply_of_mem {bs : List Band}
    (hdisj : ∀ (i j : Fin bs.length), i ≠ j → ∀ y, ¬ (bs[i].inTgt y ∧ bs[j].inTgt y))
    {b : Band} (hb : b ∈ bs) {x : ℕ} (hx : b.inSrc x) :
    invEvalGapBands (b.apply x) bs = x := by
  have hy : b.inTgt (b.apply x) := b.inTgt_apply hx
  have hinv : b.invApply (b.apply x) = x := b.invApply_apply hx
  induction bs with
  | nil => cases hb
  | cons c cs ih =>
    simp only [invEvalGapBands]
    rcases List.mem_cons.mp hb with rfl | hcs
    · have hy' := (Band.inTgt_iff _ _).mp hy
      simp only [hy'.1, hy'.2, and_self, ↓reduceIte, hinv]
    · by_cases hc : c.tgtStart ≤ b.apply x ∧ b.apply x < c.tgtStart + c.len
      · set v := b.apply x
        obtain ⟨k, hk, hcs_k⟩ := List.getElem_of_mem hcs
        have hy_k : cs[k].inTgt v := by rw [hcs_k]; exact hy
        exact absurd ⟨(Band.inTgt_iff _ _).mpr hc, hy_k⟩
          (hdisj ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp) v)
      · simp only [hc, ↓reduceIte]
        exact ih (fun i j hij => hdisj i.succ j.succ (by simpa using hij)) hcs

/-- **Lemma 2 (`lem:partial-alg`) — Exact Correctness**:
for any partial integer interval exchange transformation `f` and `x < f.rangeLen` outside
`f.inCodomain`, `solvePartialIET f x = (y, t)` computes the unique value `y < f.rangeLen` outside
`f.inDomain` reachable from `x` and the exact number of iterations `t < f.rangeLen`. -/
theorem solvePartialIET_correct (f : PartialIET) {x : ℕ}
    (hx : x < f.rangeLen) (hnc : ¬ f.inCodomain x) :
    let res := solvePartialIET f x
    res.2 < f.rangeLen ∧ res.1 < f.rangeLen ∧
      f.ReachesIn res.2 x res.1 ∧ ¬ f.inDomain res.1 := by
  obtain ⟨t, y, ht_lt, hy_lt, hreach, hnd⟩ := partialIET_reaches_outside_domain f hx hnc
  set M := f.rangeLen
  set m := f.missingCount
  set fBar := completePartialIET f
  have hM_pos : 0 < M := by omega
  have hsrc_v : ValidIntervals M (f.bands.map fun b => (b.srcStart, b.len)) := by
    refine ⟨fun iv hiv => ?_, fun iv hiv => ?_, fun i j hij u ⟨hi, hj⟩ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.len_pos b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hiv; exact f.src_le b hb
    · have hij' : (⟨i.1, by simpa using i.2⟩ : Fin f.bands.length) ≠
          ⟨j.1, by simpa using j.2⟩ :=
        fun h => hij (Fin.ext (congrArg (fun k : Fin f.bands.length => k.1) h))
      exact f.src_disjoint _ _ hij' u
        ⟨(Band.inSrc_iff _ _).mpr (by simpa using hi),
         (Band.inSrc_iff _ _).mpr (by simpa using hj)⟩
  set srcIvs := f.bands.map fun b => (b.srcStart, b.len)
  set srcGaps := extractGaps M srcIvs
  set part2 := packSrcGaps M srcGaps
  have hps := sortIntervals_perm srcIvs
  have hvs := validIntervals_of_perm hps hsrc_v
  have hsg := extractGapsAux_spec M (sortIntervals srcIvs) 0 (Nat.zero_le _)
    (fun iv hiv => ⟨hvs.len_pos iv hiv, Nat.zero_le _, hvs.le_M iv hiv⟩)
    (sorted_valid_end_le hvs (sortIntervals_sorted srcIvs))
  have hsg_sum : (srcGaps.map Prod.snd).sum = m := by
    have h1 := hsg.2.2.2.1
    have h2 : ((sortIntervals srcIvs).map Prod.snd).sum = (f.bands.map fun b => b.len).sum := by
      rw [(hps.map Prod.snd).sum_eq]; simp only [srcIvs, List.map_map]; rfl
    change (srcGaps.map Prod.snd).sum + _ = M - 0 at h1
    dsimp only [m, PartialIET.missingCount]; omega
  obtain ⟨_, hp2_dom, _, _, hp2_tdisj, hp2_scov, _⟩ :=
    packSrcGaps_spec srcGaps M (fun g hg => (hsg.2.1 g hg).1) hsg.2.2.1
  have hy_gap : ∃ g ∈ srcGaps, g.1 ≤ y ∧ y < g.1 + g.2 := by
    apply by_contra
    intro hng
    obtain ⟨iv, hiv, h1, h2⟩ := (hsg.2.2.2.2 y (Nat.zero_le _) hy_lt).mpr hng
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hps.subset hiv)
    exact hnd ((f.inDomain_iff y).mpr ⟨b, hb, (Band.inSrc_iff _ _).mpr ⟨h1, h2⟩⟩)
  obtain ⟨b₂, hb₂_mem, hb₂_in⟩ := (hp2_scov y).mpr hy_gap
  have hm_pos : 0 < m := by
    have h1 := (hp2_dom b₂ hb₂_mem).1
    have h2 := (hp2_dom b₂ hb₂_mem).2.1
    have h3 := (hp2_dom b₂ hb₂_mem).2.2
    rw [hsg_sum] at h3; omega
  have hMm_pos : 0 < M * m := Nat.mul_pos hM_pos hm_pos
  have hagree : ∀ u v, f.eval u = some v → fBar.evalTotal u = v := by
    intro u v huv
    obtain ⟨b, hb, hbu, rfl⟩ := f.eval_eq_some_iff.mp huv
    have hb_mem : b ∈ fBar.bands := by
      rw [completePartialIET_bands]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
    exact fBar.evalTotal_eq_of_mem hb_mem hbu
  have hiter_t : ∀ k a c, f.ReachesIn k a c → fBar.evalTotal^[k] a = c := by
    intro k
    induction k with
    | zero => intro a c h; cases h; rfl
    | succ k' ih =>
      intro a c h
      cases h with
      | succ hstep hrest =>
        rename_i u
        rw [Function.iterate_succ_apply, hagree a u hstep]
        exact ih u c hrest
  have hyt : fBar.evalTotal^[t] x = y := hiter_t t x y hreach
  set y' := b₂.apply y
  have hy'_step : fBar.evalTotal y = y' := by
    have hb₂_fBar : b₂ ∈ fBar.bands := by
      rw [completePartialIET_bands]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb₂_mem))
    exact fBar.evalTotal_eq_of_mem hb₂_fBar hb₂_in
  have hy'_range : M ≤ y' ∧ y' < M + m := by
    have htgt := (Band.inTgt_iff _ _).mp (b₂.inTgt_apply hb₂_in)
    have hdom := hp2_dom b₂ hb₂_mem
    rw [hsg_sum] at hdom
    omega
  have hshift_step : ∀ u, M ≤ u → u < M + M * m → fBar.evalTotal u = u + m := by
    intro u hu1 hu2
    let b3 := Band.mk M (M + m) (M * m)
    have hb3_mem : b3 ∈ fBar.bands := by
      rw [completePartialIET_bands]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp [b3, M, m, hMm_pos]
    have hb3_in : b3.inSrc u := (Band.inSrc_iff _ _).mpr ⟨hu1, hu2⟩
    rw [fBar.evalTotal_eq_of_mem hb3_mem hb3_in, Band.apply_eq]
    dsimp only [b3]; omega
  have hshift_iter : ∀ r, r < M → fBar.evalTotal^[r] y' = y' + r * m := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt_shift : y' + k * m < M + M * m := by
        have hkm : (k + 1) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        linarith
      rw [hshift_step (y' + k * m) (by omega) hlt_shift]
      ring
  have hz_eq : completeIETIterate fBar x M = y' + (M - 1 - t) * m := by
    have hx_fBar : x < fBar.rangeLen := by
      rw [completePartialIET_rangeLen]; simp only [completePartialIETRange]; omega
    rw [completeIETIterate_eq_iterate fBar hx_fBar]
    have hM_split : M = (M - 1 - t) + (1 + t) := by omega
    conv_lhs => rw [hM_split]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hyt,
      Function.iterate_one, hy'_step]
    exact hshift_iter (M - 1 - t) (by omega)
  have hoff_lt : y' - M < m := by omega
  have hz_sub : completeIETIterate fBar x M - M = (y' - M) + (M - 1 - t) * m := by
    rw [hz_eq]; omega
  have hmod : (completeIETIterate fBar x M - M) % m = y' - M := by
    rw [hz_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
  have hdiv : (completeIETIterate fBar x M - M) / m = M - 1 - t := by
    rw [hz_sub, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hoff_lt, zero_add]
  have hy'_rec : M + (completeIETIterate fBar x M - M) % m = y' := by rw [hmod]; omega
  have ht_rec : M - 1 - (completeIETIterate fBar x M - M) / m = t := by rw [hdiv]; omega
  have hy_rec : invEvalGapBands y' part2 = y :=
    invEvalGapBands_apply_of_mem hp2_tdisj hb₂_mem hb₂_in
  have hz_def : (ietFastAdvance ((completePartialIETBands f).map Band.toWeighted)
      (completePartialIETRange f) x M).1 = completeIETIterate fBar x M := by
    simp only [completeIETIterate_eq, fBar, completePartialIET_bands, completePartialIET_rangeLen]
  have hres : solvePartialIET f x = (y, t) := by
    simp only [solvePartialIET]
    change (invEvalGapBands (M + ((ietFastAdvance ((completePartialIETBands f).map Band.toWeighted)
      (completePartialIETRange f) x M).1 - M) % m) part2,
      M - 1 - ((ietFastAdvance ((completePartialIETBands f).map Band.toWeighted)
        (completePartialIETRange f) x M).1 - M) / m) = (y, t)
    rw [hz_def, hy'_rec, ht_rec, hy_rec]
  rw [hres]
  exact ⟨ht_lt, hy_lt, hreach, hnd⟩

/-! ### `TimeM ℕ` Instrumentation (`O(m² log M + log² M)`) -/

/-- `TimeM ℕ`-instrumented solver for the iterated partial integer interval exchange problem
(Lemma 2, `lem:partial-alg`), charging `O(k²)` for sorting and gap extraction, the exact
`completeIETIterateTimeM` cost for iterating `f̄`, `O(log² M)` for modular division, and `O(k)`
for inverse lookup. -/
@[expose] def solvePartialIETTimeM (f : PartialIET) (x : ℕ) : TimeM ℕ (ℕ × ℕ) := do
  let M := f.rangeLen
  let m := f.missingCount
  let k := f.bands.length
  TimeM.tick (4 * (k + 1) * (k + 1))
  let srcGaps := extractGaps M (f.bands.map fun b => (b.srcStart, b.len))
  let part2 := packSrcGaps M srcGaps
  let z ← completeIETIterateTimeM (completePartialIET f) x M
  TimeM.tick ((Nat.log 2 M + 1) * (Nat.log 2 M + 1) + (k + 2))
  let y' := M + (z - M) % m
  let t := M - 1 - (z - M) / m
  pure (invEvalGapBands y' part2, t)

theorem solvePartialIETTimeM_ret (f : PartialIET) (x : ℕ) :
    (solvePartialIETTimeM f x).ret = solvePartialIET f x := by
  simp only [solvePartialIETTimeM, solvePartialIET, TimeM.ret_bind, TimeM.ret_pure,
    completeIETIterateTimeM_ret, completeIETIterate_eq, completePartialIET_bands,
    completePartialIET_rangeLen]

/-- **Lemma 2 (`lem:partial-alg`) — Explicit `O(k² log M + log² M)` Time Bound**:
on a partial IET `f` with `k = f.bands.length` intervals on `[0, M)`, `solvePartialIETTimeM f x`
runs in time at most `1000 * ((k + 1)² * (Nat.log 2 M + 1) + (Nat.log 2 M + 1)²)`. -/
theorem solvePartialIETTimeM_time_le (f : PartialIET) {x : ℕ} (hx : x < f.rangeLen) :
    (solvePartialIETTimeM f x).time ≤
      1000 * ((f.bands.length + 1) * (f.bands.length + 1) * (Nat.log 2 f.rangeLen + 1) +
        (Nat.log 2 f.rangeLen + 1) * (Nat.log 2 f.rangeLen + 1)) := by
  set M := f.rangeLen
  set k := f.bands.length
  set fBar := completePartialIET f
  have hx_fBar : x < fBar.rangeLen := by
    rw [completePartialIET_rangeLen]; simp only [completePartialIETRange]; omega
  simp only [solvePartialIETTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hcomp := completeIETIterateTimeM_time_le fBar (K := M) hx_fBar
  have hlen := completePartialIET_bands_length_le f
  have hM'_le : fBar.rangeLen ≤ 4 * M * M := by
    rw [completePartialIET_rangeLen]
    simp only [completePartialIETRange]
    have hm_le : f.missingCount ≤ M := Nat.sub_le _ _
    have hM_pos : 1 ≤ M := by omega
    nlinarith
  have hlog_M' : Nat.log 2 fBar.rangeLen ≤ 2 * (Nat.log 2 M + 1) + 2 := by
    have h1 : Nat.log 2 fBar.rangeLen ≤ Nat.log 2 (4 * M * M) := Nat.log_mono_right hM'_le
    have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega) M
    have hpow : 4 * M * M < 2 ^ (2 * (Nat.log 2 M + 1) + 2) := by
      have hsq : M * M < 2 ^ (Nat.log 2 M + 1) * 2 ^ (Nat.log 2 M + 1) :=
        Nat.mul_lt_mul'' hlt hlt
      have hpow_eq : 2 ^ (2 * (Nat.log 2 M + 1) + 2) =
          4 * (2 ^ (Nat.log 2 M + 1) * 2 ^ (Nat.log 2 M + 1)) := by
        rw [pow_add, two_mul, pow_add]; norm_num; ring
      rw [hpow_eq]; linarith
    have hne0 : 4 * M * M ≠ 0 := by
      have hM_pos : 0 < M := by omega
      positivity
    have hlt2 := Nat.log_lt_of_lt_pow hne0 hpow
    omega
  set L := Nat.log 2 M + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hbl_sq : fBar.bands.length * fBar.bands.length ≤ (3 * k + 3) * (3 * k + 3) :=
    Nat.mul_le_mul hlen hlen
  have hcomp_bound : (completeIETIterateTimeM fBar x M).time ≤
      20 * ((3 * k + 3) * (3 * k + 3) * (2 * L + 3) + (3 * k + 3) + 1) := by
    have hlog_bound : Nat.log 2 fBar.rangeLen + 1 ≤ 2 * L + 3 := by omega
    have hmul := Nat.mul_le_mul hbl_sq hlog_bound
    have hlen' : fBar.bands.length ≤ 3 * k + 3 := hlen
    omega
  have hpoly : 4 * (k + 1) * (k + 1) +
      20 * ((3 * k + 3) * (3 * k + 3) * (2 * L + 3) + (3 * k + 3) + 1) +
      (L * L + (k + 2)) ≤
      1000 * ((k + 1) * (k + 1) * L + L * L) := by
    have h1 : (k + 1) ≤ (k + 1) * (k + 1) := Nat.le_mul_self _
    have h2 : (k + 1) * (k + 1) ≤ (k + 1) * (k + 1) * L := Nat.le_mul_of_pos_right _ hL
    nlinarith
  have hcomp_bound' : (completeIETIterateTimeM (completePartialIET f) x f.rangeLen).time ≤
      20 * ((3 * k + 3) * (3 * k + 3) * (2 * L + 3) + (3 * k + 3) + 1) := hcomp_bound
  have hu : 4 * (f.bands.length + 1) * (f.bands.length + 1) = 4 * (k + 1) * (k + 1) := rfl
  have hk_eq : f.bands.length = k := rfl
  omega

/-! ### Eppstein's 15-Element Example (Section 3, `main.tex:68, 93`) -/

/-- The 15-element partial integer interval exchange transformation from Section 3 of the paper:
`[0,3] ↦ [11,14]`, `[4,5] ↦ [0,1]`, `[7,14] ↦ [2,9]` (domain missing `6`, codomain missing `10`). -/
@[expose] def eppsteinExamplePartial : PartialIET where
  rangeLen := 15
  bands := [⟨0, 11, 4⟩, ⟨4, 0, 2⟩, ⟨7, 2, 8⟩]
  len_pos := by decide
  src_le := by decide
  tgt_le := by decide
  src_disjoint := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij x ⟨h1, h2⟩
    simp only [Band.inSrc_iff] at h1 h2
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp at hi hj h1 h2 hne <;> omega
  tgt_disjoint := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij y ⟨h1, h2⟩
    simp only [Band.inTgt_iff] at h1 h2
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp at hi hj h1 h2 hne <;> omega

/-- Verification of Eppstein's 15-element example: starting from `10 ∉ codom(f)`,
`solvePartialIET` reaches `6 ∉ dom(f)` in exactly `14` steps. -/
theorem eppsteinExamplePartial_eval :
    solvePartialIET eppsteinExamplePartial 10 = (6, 14) ∧
      eppsteinExamplePartial.ReachesIn 14 10 6 ∧
      ¬ eppsteinExamplePartial.inDomain 6 ∧
      ¬ eppsteinExamplePartial.inCodomain 10 := by
  have h10 : (10 : ℕ) < eppsteinExamplePartial.rangeLen := by
    simp only [eppsteinExamplePartial]; omega
  have hnc : ¬ eppsteinExamplePartial.inCodomain 10 := by
    rw [PartialIET.inCodomain_iff]
    rintro ⟨b, hb, hbin⟩
    simp only [eppsteinExamplePartial, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> (rw [Band.inTgt_iff] at hbin; dsimp only at hbin; omega)
  have hnd : ¬ eppsteinExamplePartial.inDomain 6 := by
    rw [PartialIET.inDomain_iff]
    rintro ⟨b, hb, hbin⟩
    simp only [eppsteinExamplePartial, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> (rw [Band.inSrc_iff] at hbin; dsimp only at hbin; omega)
  have hstep : ∀ x y : ℕ,
      (x < 4 ∧ y = x + 11) ∨ (4 ≤ x ∧ x < 6 ∧ y = x - 4) ∨ (7 ≤ x ∧ x < 15 ∧ y = x - 5) →
      eppsteinExamplePartial.eval x = some y := by
    intro x y h
    rw [PartialIET.eval_eq_some_iff]
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · refine ⟨⟨0, 11, 4⟩, by simp [eppsteinExamplePartial],
        (Band.inSrc_iff _ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      simp [Band.apply_eq]
    · refine ⟨⟨4, 0, 2⟩, by simp [eppsteinExamplePartial],
        (Band.inSrc_iff _ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      simp [Band.apply_eq]
    · refine ⟨⟨7, 2, 8⟩, by simp [eppsteinExamplePartial],
        (Band.inSrc_iff _ _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      simp [Band.apply_eq]; omega
  have hreach : eppsteinExamplePartial.ReachesIn 14 10 6 := by
    exact .succ (hstep 10 5 (by omega))
      (.succ (hstep 5 1 (by omega))
      (.succ (hstep 1 12 (by omega))
      (.succ (hstep 12 7 (by omega))
      (.succ (hstep 7 2 (by omega))
      (.succ (hstep 2 13 (by omega))
      (.succ (hstep 13 8 (by omega))
      (.succ (hstep 8 3 (by omega))
      (.succ (hstep 3 14 (by omega))
      (.succ (hstep 14 9 (by omega))
      (.succ (hstep 9 4 (by omega))
      (.succ (hstep 4 0 (by omega))
      (.succ (hstep 0 11 (by omega))
      (.succ (hstep 11 6 (by omega)) (.zero 6))))))))))))))
  have hcor := solvePartialIET_correct eppsteinExamplePartial h10 hnc
  generalize hres : solvePartialIET eppsteinExamplePartial 10 = res at hcor
  obtain ⟨ht_eq, hy_eq⟩ := partialIET_exit_unique eppsteinExamplePartial
    hcor.2.2.1 hcor.2.2.2 hreach hnd
  have hval : res = (6, 14) := Prod.ext hy_eq ht_eq
  exact ⟨hval, hreach, hnd, hnc⟩

end Papers.arxiv_2206_11413

