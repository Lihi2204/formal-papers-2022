module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.HofstadterNarayana

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2206_00750.AbsoluteContinuity
import Papers.arxiv_2206_00750.HofstadterSignals

/-!
# Combinatorial Fiber Multiplicity and Hill--Valley Geometry of Hofstadter's $H$ Sequence

This module formalizes Section 7 (`\label{closerlook}`, lines 883--918) of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.card_fiber_hofstadterH_eq_one_or_two`,
  `Papers.arxiv_2206_00750.card_fiber_hofstadterH_eq_two_iff`,
  `Papers.arxiv_2206_00750.card_fiber_hofstadterH_eq_two_iff_greedyBase`: every
  $m \in \mathbb{N}$ has fiber cardinality $1$ or $2$ under $H$, with multiplicity $2$
  precisely when $m = H(n)$ for some $n$ with Narayana digit $1$ (`0 ∈ greedyBase narayana n`),
  equivalently when $m \ge 1$ and all greedy Narayana indices of $m - 1$ are $\ge 2$.
- `Papers.arxiv_2206_00750.hofstadterH_hill_valley_exceptional_digits`,
  `Papers.arxiv_2206_00750.hofstadterH_hill_valley_shift_of_digits`: digit characterization of
  exceptions to the $m \leftrightarrow m + 2$ hill--valley correspondence
  $|H^{-1}(m)| = 1 \iff |H^{-1}(m + 2)| = 2$.
- `Papers.arxiv_2206_00750.fract_narayanaRoot_mul_hofstadterH_notMem_valley_of_mem_zero`,
  `Papers.arxiv_2206_00750.card_fiber_hofstadterH_eq_one_of_fract_mem_valley`: quantitative
  valley avoidance (`Set.Ioo (8 / 100) (13 / 100)`) and $1$-preimage guarantee on the valley.
- `Papers.arxiv_2206_00750.fract_narayanaRoot_mul_notMem_exceptional_interval`,
  `Papers.arxiv_2206_00750.card_fiber_hofstadterH_eq_two_of_fract_mem_hill`: quantitative
  exceptional-interval avoidance (`Set.Ioo (62 / 100) (73 / 100)`) and $2$-preimage guarantee
  on the hill (`Set.Ioo (716 / 1000) (73 / 100)`).
- `Papers.arxiv_2206_00750.integral_eq_narayanaRoot_mul_haar_of_support_subset_valley`,
  `Papers.arxiv_2206_00750.integral_eq_two_mul_narayanaRoot_mul_haar_of_support_subset_hill`,
  `Papers.arxiv_2206_00750.measure_eq_narayanaRoot_mul_haar_of_subset_valley`,
  `Papers.arxiv_2206_00750.measure_eq_two_mul_narayanaRoot_mul_haar_of_subset_hill`: exact flat
  densities $\mu = \alpha \cdot \mathrm{haarAddCircle}$ on the valley and
  $\mu = 2\alpha \cdot \mathrm{haarAddCircle}$ on the hill for the limit measure at
  $\alpha = \mathrm{narayanaRoot}$.
- `Papers.arxiv_2206_00750.absolutelyContinuous_limitMeasure_hofstadterH`: absolute continuity
  and Radon--Nikodym density bound $\le 8$ for irrational $\beta$.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 7 (lines 883--918).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Section 7A: Combinatorial Fiber Multiplicity and Hill--Valley Shift -/

private lemma strictMono_narayana : StrictMono narayana := by
  have hfn : narayana = genNarayana 3 := funext narayana_def
  rw [hfn]; exact strictMono_genNarayana (by omega : 1 ≤ 3)

private lemma narayana_pos (k : ℕ) : 0 < narayana k := by
  rw [narayana_def]; exact genNarayana_pos 3 k

private lemma narayana_three_eq : narayana 3 = 4 := by
  have h := narayana_add_three 0; rw [narayana_two, narayana_zero] at h; exact h

private def sumNarayana (l : List ℕ) : ℕ := (l.map narayana).sum

private lemma sumNarayana_append_singleton (pre : List ℕ) (d : ℕ) :
    sumNarayana (pre ++ [d]) = sumNarayana pre + narayana d := by
  simp [sumNarayana]

private lemma narayanaSpaced_greedyBase_narayana (n : ℕ) :
    NarayanaSpaced 3 (greedyBase narayana n) := by
  have hfn : narayana = genNarayana 3 := funext narayana_def
  rw [hfn]; exact narayanaSpaced_greedyBase_genNarayana (by omega) n

private lemma greedyBase_sumNarayana {l : List ℕ} (hl : NarayanaSpaced 3 l) :
    greedyBase narayana (sumNarayana l) = l := by
  have hfn : narayana = genNarayana 3 := funext narayana_def
  dsimp [sumNarayana]; rw [hfn]; exact greedyBase_genNarayana_eq_of_narayanaSpaced (by omega) hl

private def shiftNarayanaList : List ℕ → List ℕ
  | [] => []
  | 0 :: tl => 0 :: shiftNarayanaList tl
  | (k + 1) :: tl => k :: shiftNarayanaList tl

private lemma replacementSeq_narayana_eq_sumNarayana (n : ℕ) :
    replacementSeqNat narayana (genNarayanaShift 3) n =
      sumNarayana (shiftNarayanaList (greedyBase narayana n)) := by
  rw [replacementSeqNat_def]; dsimp [sumNarayana]
  induction (greedyBase narayana n) with
  | nil => simp [shiftNarayanaList]
  | cons k tl ih => cases k <;> simp [shiftNarayanaList, narayana_def, ih]

private lemma replacementSeq_narayana_of_spaced {l : List ℕ} (hl : NarayanaSpaced 3 l) :
    replacementSeqNat narayana (genNarayanaShift 3) (sumNarayana l) =
      sumNarayana (shiftNarayanaList l) := by
  rw [replacementSeq_narayana_eq_sumNarayana, greedyBase_sumNarayana hl]

private lemma narayanaSpaced_map_sub_one {l : List ℕ} (hl : NarayanaSpaced 3 l)
    (hpos : ∀ k ∈ l, 1 ≤ k) : NarayanaSpaced 3 (l.map (· - 1)) := by
  induction l with
  | nil => exact narayanaSpaced_nil 3
  | cons k tl ih =>
    rw [narayanaSpaced_cons] at hl; rw [List.map_cons, narayanaSpaced_cons]
    refine ⟨fun y hy ↦ ?_, ih hl.2 fun j hj ↦ hpos j (List.mem_cons_of_mem _ hj)⟩
    rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
    have := hl.1 j hj; have := hpos j (List.mem_cons_of_mem _ hj); omega

private lemma narayanaSpaced_map_add_one {l : List ℕ} (hl : NarayanaSpaced 3 l) :
    NarayanaSpaced 3 (l.map (· + 1)) := by
  induction l with
  | nil => exact narayanaSpaced_nil 3
  | cons k tl ih =>
    rw [narayanaSpaced_cons] at hl; rw [List.map_cons, narayanaSpaced_cons]
    refine ⟨fun y hy ↦ ?_, ih hl.2⟩
    rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩; have := hl.1 j hj; omega

private lemma narayanaSpaced_append_iff3 {l₁ l₂ : List ℕ} :
    NarayanaSpaced 3 (l₁ ++ l₂) ↔
      NarayanaSpaced 3 l₁ ∧ NarayanaSpaced 3 l₂ ∧ ∀ i ∈ l₁, ∀ j ∈ l₂, j + 3 ≤ i :=
  List.pairwise_append

private lemma narayanaSpaced_append_singleton {pre : List ℕ} (hpre : NarayanaSpaced 3 pre)
    {d : ℕ} (hge : ∀ k ∈ pre, d + 3 ≤ k) : NarayanaSpaced 3 (pre ++ [d]) :=
  narayanaSpaced_append_iff3.mpr ⟨hpre, by simp, fun i hi j hj ↦ by
    rw [List.mem_singleton] at hj; subst hj; exact hge i hi⟩

private lemma narayanaSpaced_forall {l : List ℕ} (hl : NarayanaSpaced 3 l)
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : a + 3 ≤ b ∨ b + 3 ≤ a := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    rw [narayanaSpaced_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inr (hl.1 b hb')
    · exact Or.inl (hl.1 a ha')
    · exact ih hl.2 ha' hb'

private lemma shiftNarayanaList_eq_map_sub_one {l : List ℕ} (hpos : ∀ k ∈ l, 1 ≤ k) :
    shiftNarayanaList l = l.map (· - 1) := by
  induction l with
  | nil => rfl
  | cons k tl ih =>
    cases k with
    | zero => exact absurd (hpos 0 List.mem_cons_self) (by omega)
    | succ k => simp [shiftNarayanaList, ih fun j hj ↦ hpos j (List.mem_cons_of_mem _ hj)]

private lemma shiftNarayanaList_append_zero (pre : List ℕ) :
    shiftNarayanaList (pre ++ [0]) = shiftNarayanaList pre ++ [0] := by
  induction pre with | nil => rfl | cons k tl ih => cases k <;> simp [shiftNarayanaList, ih]

private lemma shiftNarayanaList_map_add_one (l : List ℕ) :
    shiftNarayanaList (l.map (· + 1)) = l := by
  induction l with | nil => rfl | cons k tl ih => simp [shiftNarayanaList, ih]

private lemma map_sub_one_map_add_one {l : List ℕ} (hpos : ∀ k ∈ l, 1 ≤ k) :
    (l.map (· - 1)).map (· + 1) = l := by
  induction l with
  | nil => rfl
  | cons k tl ih =>
    simp [Nat.sub_add_cancel (hpos k List.mem_cons_self),
      ih fun j hj ↦ hpos j (List.mem_cons_of_mem _ hj)]

private lemma sumNarayana_greedyBase (m : ℕ) : sumNarayana (greedyBase narayana m) = m :=
  sum_map_greedyBase strictMono_narayana narayana_zero m

private noncomputable def leftShiftNarayana (m : ℕ) : ℕ :=
  sumNarayana ((greedyBase narayana m).map (· + 1))

private lemma notMem_zero_greedyBase_leftShiftNarayana (m : ℕ) :
    0 ∉ greedyBase narayana (leftShiftNarayana m) := by
  dsimp [leftShiftNarayana]
  rw [greedyBase_sumNarayana (narayanaSpaced_map_add_one (narayanaSpaced_greedyBase_narayana m))]
  simp

private lemma hofstadterH_leftShiftNarayana (m : ℕ) : hofstadterH (leftShiftNarayana m) = m := by
  rw [hofstadterH_eq_replacementSeq, leftShiftNarayana,
    replacementSeq_narayana_of_spaced
      (narayanaSpaced_map_add_one (narayanaSpaced_greedyBase_narayana m)),
    shiftNarayanaList_map_add_one, sumNarayana_greedyBase]

private lemma eq_leftShiftNarayana_of_notMem_zero {n : ℕ} (h0 : 0 ∉ greedyBase narayana n) :
    n = leftShiftNarayana (hofstadterH n) := by
  have hpos : ∀ k ∈ greedyBase narayana n, 1 ≤ k := fun k hk ↦ by
    have : k ≠ 0 := fun h ↦ h0 (h ▸ hk); omega
  have hH : hofstadterH n = sumNarayana ((greedyBase narayana n).map (· - 1)) := by
    rw [hofstadterH_eq_replacementSeq, replacementSeq_narayana_eq_sumNarayana,
      shiftNarayanaList_eq_map_sub_one hpos]
  dsimp [leftShiftNarayana]
  rw [hH, greedyBase_sumNarayana
      (narayanaSpaced_map_sub_one (narayanaSpaced_greedyBase_narayana n) hpos),
    map_sub_one_map_add_one hpos, sumNarayana_greedyBase]

private lemma append_singleton_of_spaced_last {l : List ℕ} (hl : NarayanaSpaced 3 l)
    {d : ℕ} (hd : d ∈ l) (hlast : ∀ j ∈ l, j ≠ d → d + 3 ≤ j) :
    ∃ pre : List ℕ, NarayanaSpaced 3 pre ∧ (∀ j ∈ pre, d + 3 ≤ j) ∧ l = pre ++ [d] := by
  induction l with
  | nil => simp at hd
  | cons k tl ih =>
    rw [narayanaSpaced_cons] at hl
    rcases List.mem_cons.mp hd with rfl | hd_tl
    · cases tl with
      | nil => exact ⟨[], narayanaSpaced_nil 3, by simp, rfl⟩
      | cons j _ =>
        have := hl.1 j List.mem_cons_self
        have := hlast j (List.mem_cons_of_mem _ List.mem_cons_self) (by omega); omega
    · obtain ⟨pre, hpre_sp, hpre_ge, rfl⟩ := ih hl.2 hd_tl fun j hj hjne ↦
        hlast j (List.mem_cons_of_mem _ hj) hjne
      refine ⟨k :: pre, narayanaSpaced_cons.mpr ⟨fun j hj ↦ hl.1 j (List.mem_append_left _ hj),
        hpre_sp⟩, fun j hj ↦ ?_, rfl⟩
      rcases List.mem_cons.mp hj with hjk | hj
      · subst hjk; exact hlast j List.mem_cons_self
          (by have := hl.1 d (List.mem_append_right _ (by simp)); omega)
      · exact hpre_ge j hj

private lemma narayanaSpaced_zero_append_iff {l : List ℕ} (hl : NarayanaSpaced 3 l) (h0 : 0 ∈ l) :
    ∃ pre : List ℕ, NarayanaSpaced 3 pre ∧ (∀ k ∈ pre, 3 ≤ k) ∧ l = pre ++ [0] :=
  append_singleton_of_spaced_last hl h0 fun j hj hjne ↦ by
    rcases narayanaSpaced_forall hl hj h0 hjne with h | h <;> omega

private lemma hofstadterH_eq_succ_sumNarayana_sub_one {n : ℕ} (h0 : 0 ∈ greedyBase narayana n) :
    ∃ pre : List ℕ, NarayanaSpaced 3 pre ∧ (∀ k ∈ pre, 3 ≤ k) ∧
      greedyBase narayana n = pre ++ [0] ∧ hofstadterH n = sumNarayana (pre.map (· - 1)) + 1 := by
  obtain ⟨pre, hpre_sp, hpre_ge3, hgl⟩ :=
    narayanaSpaced_zero_append_iff (narayanaSpaced_greedyBase_narayana n) h0
  have hpos : ∀ k ∈ pre, 1 ≤ k := fun k hk ↦ by have := hpre_ge3 k hk; omega
  refine ⟨pre, hpre_sp, hpre_ge3, hgl, ?_⟩
  rw [hofstadterH_eq_replacementSeq, replacementSeq_narayana_eq_sumNarayana, hgl,
    shiftNarayanaList_append_zero, shiftNarayanaList_eq_map_sub_one hpos,
    sumNarayana_append_singleton, narayana_zero]

private def HasTwoHofstadterPreimages (m : ℕ) : Prop :=
  1 ≤ m ∧ (greedyBase narayana (m - 1)).Forall (fun j ↦ 2 ≤ j)

private noncomputable def rightShiftPreimageTwo (m : ℕ) : ℕ :=
  sumNarayana ((greedyBase narayana (m - 1)).map (· + 1) ++ [0])

private lemma narayanaSpaced_rightShiftPreimageTwo {m : ℕ} (hm : HasTwoHofstadterPreimages m) :
    NarayanaSpaced 3 ((greedyBase narayana (m - 1)).map (· + 1) ++ [0]) := by
  have hge2 : ∀ j ∈ greedyBase narayana (m - 1), 2 ≤ j := List.forall_iff_forall_mem.mp hm.2
  exact narayanaSpaced_append_singleton
    (narayanaSpaced_map_add_one (narayanaSpaced_greedyBase_narayana (m - 1))) (d := 0)
    fun k hk ↦ by rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩; have := hge2 j hj; omega

private lemma zero_mem_greedyBase_rightShiftPreimageTwo {m : ℕ} (hm : HasTwoHofstadterPreimages m) :
    0 ∈ greedyBase narayana (rightShiftPreimageTwo m) := by
  dsimp [rightShiftPreimageTwo]
  rw [greedyBase_sumNarayana (narayanaSpaced_rightShiftPreimageTwo hm)]; simp

private lemma fiber_hofstadterH_eq_pair {m : ℕ} (hm : HasTwoHofstadterPreimages m) :
    {n : ℕ | hofstadterH n = m} = {leftShiftNarayana m, rightShiftPreimageTwo m} ∧
      leftShiftNarayana m ≠ rightShiftPreimageTwo m := by
  have hne : leftShiftNarayana m ≠ rightShiftPreimageTwo m := fun h ↦
    notMem_zero_greedyBase_leftShiftNarayana m (h ▸ zero_mem_greedyBase_rightShiftPreimageTwo hm)
  have hH2 : hofstadterH (rightShiftPreimageTwo m) = m := by
    rw [hofstadterH_eq_replacementSeq, rightShiftPreimageTwo,
      replacementSeq_narayana_of_spaced (narayanaSpaced_rightShiftPreimageTwo hm),
      shiftNarayanaList_append_zero, shiftNarayanaList_map_add_one,
      sumNarayana_append_singleton, sumNarayana_greedyBase, narayana_zero]
    have := hm.1; omega
  refine ⟨?_, hne⟩; ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun (hHn : hofstadterH n = m) ↦ ?_,
    by rintro (rfl | rfl) <;> [exact hofstadterH_leftShiftNarayana m; exact hH2]⟩
  by_cases h0 : 0 ∈ greedyBase narayana n
  · right
    obtain ⟨pre, hpre_sp', hpre_ge3', hgl, hHn_eq⟩ := hofstadterH_eq_succ_sumNarayana_sub_one h0
    have hpos_pre : ∀ k ∈ pre, 1 ≤ k := fun k hk ↦ by have := hpre_ge3' k hk; omega
    have hpre_eq : greedyBase narayana (m - 1) = pre.map (· - 1) := by
      rw [show m - 1 = sumNarayana (pre.map (· - 1)) by omega,
        greedyBase_sumNarayana (narayanaSpaced_map_sub_one hpre_sp' hpos_pre)]
    dsimp [rightShiftPreimageTwo]
    rw [hpre_eq, map_sub_one_map_add_one hpos_pre, ← hgl, sumNarayana_greedyBase]
  · left; rw [eq_leftShiftNarayana_of_notMem_zero h0, hHn]

private lemma fiber_hofstadterH_eq_singleton {m : ℕ} (hm : ¬ HasTwoHofstadterPreimages m) :
    {n : ℕ | hofstadterH n = m} = {leftShiftNarayana m} := by
  ext n; simp only [Set.mem_singleton_iff]
  refine ⟨fun (hHn : hofstadterH n = m) ↦ ?_, fun h ↦ h ▸ hofstadterH_leftShiftNarayana m⟩
  by_cases h0 : 0 ∈ greedyBase narayana n
  · exfalso; apply hm
    obtain ⟨pre, hpre_sp', hpre_ge3', _, hHn_eq⟩ := hofstadterH_eq_succ_sumNarayana_sub_one h0
    have hpos_pre : ∀ k ∈ pre, 1 ≤ k := fun k hk ↦ by have := hpre_ge3' k hk; omega
    refine ⟨by omega, ?_⟩
    rw [show m - 1 = sumNarayana (pre.map (· - 1)) by omega,
      greedyBase_sumNarayana (narayanaSpaced_map_sub_one hpre_sp' hpos_pre),
      List.forall_iff_forall_mem]
    intro j hj; rcases List.mem_map.mp hj with ⟨k, hk, rfl⟩; have := hpre_ge3' k hk; omega
  · rw [eq_leftShiftNarayana_of_notMem_zero h0, hHn]

private lemma card_fiber_hofstadterH_eq_two_iff_hasTwo (m : ℕ) :
    {n : ℕ | hofstadterH n = m}.ncard = 2 ↔ HasTwoHofstadterPreimages m := by
  refine ⟨fun hcard ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hnot; rw [fiber_hofstadterH_eq_singleton hnot, Set.ncard_singleton] at hcard; omega
  · obtain ⟨hset, hne⟩ := fiber_hofstadterH_eq_pair hm; rw [hset, Set.ncard_pair hne]

/-- **Fiber multiplicity dichotomy (Section 7)**: Every $m \in \mathbb{N}$ has either $1$ or $2$
preimages under Hofstadter's $H$ sequence. -/
theorem card_fiber_hofstadterH_eq_one_or_two (m : ℕ) :
    {n : ℕ | hofstadterH n = m}.ncard = 1 ∨ {n : ℕ | hofstadterH n = m}.ncard = 2 := by
  classical
  by_cases hm : HasTwoHofstadterPreimages m
  · exact Or.inr ((card_fiber_hofstadterH_eq_two_iff_hasTwo m).mpr hm)
  · left; rw [fiber_hofstadterH_eq_singleton hm, Set.ncard_singleton]

/-- **Characterization of $2$-element fibers (Section 7)**: $m \in \mathbb{N}$ has $2$ preimages
under $H$ if and only if $m = H(n)$ for some $n$ whose greedy Narayana representation ends with
$h_0 = 1$ (`0 ∈ greedyBase narayana n`). -/
theorem card_fiber_hofstadterH_eq_two_iff (m : ℕ) :
    {n : ℕ | hofstadterH n = m}.ncard = 2 ↔
      ∃ n : ℕ, hofstadterH n = m ∧ 0 ∈ greedyBase narayana n := by
  rw [card_fiber_hofstadterH_eq_two_iff_hasTwo]
  refine ⟨fun hm ↦ ?_, fun ⟨n, hHn, h0⟩ ↦ ?_⟩
  · obtain ⟨hset, _⟩ := fiber_hofstadterH_eq_pair hm
    have hmem : rightShiftPreimageTwo m ∈ {n : ℕ | hofstadterH n = m} := by rw [hset]; simp
    exact ⟨rightShiftPreimageTwo m, hmem, zero_mem_greedyBase_rightShiftPreimageTwo hm⟩
  · by_contra hnot
    have hmem : n ∈ {k : ℕ | hofstadterH k = m} := hHn
    rw [fiber_hofstadterH_eq_singleton hnot, mem_singleton_iff] at hmem
    exact notMem_zero_greedyBase_leftShiftNarayana m (hmem ▸ h0)

/-- Equivalent greedy-Narayana characterization of $2$-element fibers of $H$:
$|H^{-1}(m)| = 2$ if and only if $m \ge 1$ and all greedy Narayana indices of $m - 1$ are
$\ge 2$. -/
theorem card_fiber_hofstadterH_eq_two_iff_greedyBase (m : ℕ) :
    {n : ℕ | hofstadterH n = m}.ncard = 2 ↔
      1 ≤ m ∧ (greedyBase narayana (m - 1)).Forall (fun j ↦ 2 ≤ j) :=
  card_fiber_hofstadterH_eq_two_iff_hasTwo m

private lemma forall_ge_two_greedyBase_add_narayana :
    ∀ (pre : List ℕ) (r : ℕ), NarayanaSpaced 3 pre → (∀ j ∈ pre, r + 2 ≤ j) → 2 ≤ r →
      (greedyBase narayana (sumNarayana pre + narayana r)).Forall (fun j ↦ 2 ≤ j) := by
  intro pre; induction pre using List.reverseRecOn with
  | nil =>
    intro r _ _ hr2
    simp only [sumNarayana, List.map_nil, List.sum_nil, zero_add]
    rw [← show sumNarayana [r] = narayana r by simp [sumNarayana],
      greedyBase_sumNarayana (by simp), List.forall_iff_forall_mem]
    intro j hj; simp only [List.mem_singleton] at hj; omega
  | append_singleton pre k ih =>
    intro r hpre hr_le hr2
    have hkr : r + 2 ≤ k := hr_le k (by simp)
    obtain ⟨hpre_only, _, hpre_ge_k'⟩ := narayanaSpaced_append_iff3.mp hpre
    have hpre_ge_k : ∀ j ∈ pre, k + 3 ≤ j := fun j hj ↦ hpre_ge_k' j hj k (by simp)
    rcases eq_or_ne k (r + 2) with rfl | hne
    · have hrec : narayana (r + 3) = narayana (r + 2) + narayana r := by
        simpa [show r + 3 - 1 = r + 2 by omega] using narayana_add_three r
      rw [sumNarayana_append_singleton, add_assoc, ← hrec]
      exact ih (r + 3) hpre_only (fun j hj ↦ by have := hpre_ge_k j hj; omega) (by omega)
    · have hsp_r := narayanaSpaced_append_singleton hpre (d := r) fun j hj ↦ by
        simp only [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl <;> [have := hpre_ge_k j hj; skip] <;> omega
      rw [← sumNarayana_append_singleton, greedyBase_sumNarayana hsp_r, List.forall_iff_forall_mem]
      intro j hj; simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl <;> [exact le_trans (by omega) (hr_le j (by simp [hj])); exact hr2]

private lemma split_last_lt {m d : ℕ} (hd : d ∈ greedyBase narayana m)
    (hlt : ∀ j < d, j ∉ greedyBase narayana m) :
    ∃ pre : List ℕ, NarayanaSpaced 3 pre ∧ (∀ j ∈ pre, d + 3 ≤ j) ∧
      greedyBase narayana m = pre ++ [d] ∧ m = sumNarayana pre + narayana d := by
  have hsp := narayanaSpaced_greedyBase_narayana m
  obtain ⟨pre, hpre_sp, hpre_ge, hgl⟩ :=
    append_singleton_of_spaced_last hsp hd fun j hj hjne ↦ by
      rcases narayanaSpaced_forall hsp hj hd hjne with h | h
      · exact absurd hj (hlt j (by omega))
      · exact h
  exact ⟨pre, hpre_sp, hpre_ge, hgl,
    by rw [← sumNarayana_greedyBase m, hgl, sumNarayana_append_singleton]⟩

private lemma not_hasTwo_of_append_lt2 {m d : ℕ} (hd : d < 2) {pre : List ℕ}
    (hsp : NarayanaSpaced 3 pre) (hge : ∀ j ∈ pre, d + 3 ≤ j)
    (hm1 : m - 1 = sumNarayana (pre ++ [d])) : ¬ HasTwoHofstadterPreimages m := by
  rintro ⟨_, hfor⟩
  rw [hm1, greedyBase_sumNarayana (narayanaSpaced_append_singleton hsp hge),
    List.forall_iff_forall_mem] at hfor
  have := hfor d (by simp); omega

private lemma hasTwo_of_add_narayana {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) {pre : List ℕ}
    (hsp : NarayanaSpaced 3 pre) (hge : ∀ j ∈ pre, r + 2 ≤ j)
    (hm1 : m - 1 = sumNarayana pre + narayana r) : HasTwoHofstadterPreimages m :=
  ⟨hm, hm1 ▸ forall_ge_two_greedyBase_add_narayana pre r hsp hge hr⟩

/-- **Hill--valley $m \leftrightarrow m + 2$ shift exceptions (Section 7)**: Any $m \in \mathbb{N}$
failing the correspondence $|H^{-1}(m)| = 1 \iff |H^{-1}(m + 2)| = 2$ must omit Narayana
digits $2$ and $3$ (`1 ∉ greedyBase narayana m` and `2 ∉ greedyBase narayana m`) and satisfy
digit $1$ present if and only if digit $4$ present
(`0 ∈ greedyBase narayana m ↔ 3 ∈ greedyBase narayana m`). -/
theorem hofstadterH_hill_valley_exceptional_digits (m : ℕ)
    (hex : ¬ ({n : ℕ | hofstadterH n = m}.ncard = 1 ↔
      {n : ℕ | hofstadterH n = m + 2}.ncard = 2)) :
    1 ∉ greedyBase narayana m ∧ 2 ∉ greedyBase narayana m ∧
      (0 ∈ greedyBase narayana m ↔ 3 ∈ greedyBase narayana m) := by
  have h1 : {n : ℕ | hofstadterH n = m}.ncard = 1 ↔ ¬ HasTwoHofstadterPreimages m := by
    rw [← card_fiber_hofstadterH_eq_two_iff_hasTwo]
    rcases card_fiber_hofstadterH_eq_one_or_two m with h | h <;> simp [h]
  rw [h1, card_fiber_hofstadterH_eq_two_iff_hasTwo (m + 2)] at hex
  have hsp_m := narayanaSpaced_greedyBase_narayana m
  have hnot1 : 1 ∉ greedyBase narayana m := fun h1m ↦ hex <| by
    obtain ⟨pre, hsp, hge, _, hm_eq⟩ := split_last_lt h1m fun j hj hjmem ↦ by
      have : j = 0 := by omega
      subst this; rcases narayanaSpaced_forall hsp_m hjmem h1m (by omega) with h | h <;> omega
    rw [narayana_one] at hm_eq
    exact ⟨fun _ ↦ hasTwo_of_add_narayana (by omega) le_rfl hsp
      (fun j hj ↦ by have := hge j hj; omega) (by rw [narayana_two]; omega),
      fun _ ↦ not_hasTwo_of_append_lt2 (d := 0) (by omega) hsp
        (fun j hj ↦ by have := hge j hj; omega)
        (by rw [sumNarayana_append_singleton, narayana_zero]; omega)⟩
  have hnot2 : 2 ∉ greedyBase narayana m := fun h2m ↦ hex <| by
    obtain ⟨pre, hsp, hge, _, hm_eq⟩ := split_last_lt h2m fun j hj hjmem ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rcases narayanaSpaced_forall hsp_m hjmem h2m (by omega) with h | h <;> omega
      · exact hnot1 hjmem
    rw [narayana_two] at hm_eq
    exact ⟨fun _ ↦ hasTwo_of_add_narayana (m := m + 2) (r := 3) (by omega) (by omega) hsp
      (fun j hj ↦ by have := hge j hj; omega) (by rw [narayana_three_eq]; omega),
      fun _ ↦ not_hasTwo_of_append_lt2 (d := 1) (by omega) hsp
        (fun j hj ↦ by have := hge j hj; omega)
        (by rw [sumNarayana_append_singleton, narayana_one]; omega)⟩
  refine ⟨hnot1, hnot2, ⟨fun h0 ↦ ?_, fun h3 ↦ ?_⟩⟩
  · by_contra hnot3; apply hex
    obtain ⟨pre, hsp, hge3, hgl, hm_eq⟩ := split_last_lt h0 (fun j hj ↦ by omega)
    have hge4 : ∀ j ∈ pre, 4 ≤ j := fun j hj ↦ by
      have := hge3 j hj
      have : j ≠ 3 := fun h3eq ↦ hnot3 (hgl ▸ List.mem_append_left _ (h3eq ▸ hj)); omega
    rw [narayana_zero] at hm_eq
    have hym : HasTwoHofstadterPreimages m := ⟨by omega, by
      rw [show m - 1 = sumNarayana pre by omega, greedyBase_sumNarayana hsp,
        List.forall_iff_forall_mem]
      intro j hj; have := hge4 j hj; omega⟩
    have hnm2 := not_hasTwo_of_append_lt2 (m := m + 2) (d := 1) (by omega) hsp
      (fun j hj ↦ by have := hge4 j hj; omega)
      (by rw [sumNarayana_append_singleton, narayana_one]; omega)
    exact ⟨fun hn ↦ absurd hym hn, fun hy ↦ absurd hy hnm2⟩
  · by_contra hnot0; apply hex
    obtain ⟨pre, hsp, hge6, hgl, hm_eq⟩ := split_last_lt h3 fun j hj hjmem ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        [exact hnot0 hjmem; exact hnot1 hjmem; exact hnot2 hjmem]
    rw [narayana_three_eq] at hm_eq
    have hym := hasTwo_of_add_narayana (m := m) (r := 2) (by omega) le_rfl hsp
      (fun j hj ↦ by have := hge6 j hj; omega) (by rw [narayana_two]; omega)
    have hnm2 := not_hasTwo_of_append_lt2 (m := m + 2) (d := 0) (by omega) (pre := pre ++ [3])
      (by rw [← hgl]; exact hsp_m)
      (fun j hj ↦ by
        rw [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl <;> [have := hge6 j hj; skip] <;> omega)
      (by rw [sumNarayana_append_singleton, sumNarayana_append_singleton,
        narayana_three_eq, narayana_zero]; omega)
    exact ⟨fun hn ↦ absurd hym hn, fun hy ↦ absurd hy hnm2⟩

/-- **Hill--valley $m \leftrightarrow m + 2$ correspondence on non-exceptional integers
(Section 7)**: Whenever $m$ has Narayana digit $2$ or $3$, or the presence of digit $1$ disagrees
with the presence of digit $4$, we have $|H^{-1}(m)| = 1 \iff |H^{-1}(m + 2)| = 2$. -/
theorem hofstadterH_hill_valley_shift_of_digits (m : ℕ)
    (hdig : 1 ∈ greedyBase narayana m ∨ 2 ∈ greedyBase narayana m ∨
      ¬ (0 ∈ greedyBase narayana m ↔ 3 ∈ greedyBase narayana m)) :
    {n : ℕ | hofstadterH n = m}.ncard = 1 ↔ {n : ℕ | hofstadterH n = m + 2}.ncard = 2 := by
  by_contra hex
  obtain ⟨h1, h2, h03⟩ := hofstadterH_hill_valley_exceptional_digits m hex
  rcases hdig with hm1 | hm2 | hm03 <;> [exact h1 hm1; exact h2 hm2; exact hm03 h03]

/-! ### Section 7B: Rational Bounds, Lyapunov Decay, and 3-Spaced Tail Estimates -/

private lemma narayanaRoot_gt_rat : (68232780 / 10 ^ 8 : ℝ) < narayanaRoot := by
  by_contra hle; push Not at hle; have h0 : 0 < narayanaRoot := narayanaRoot_pos
  have h1 : narayanaRoot ^ 3 + narayanaRoot ≤
      (68232780 / 10 ^ 8 : ℝ) ^ 3 + (68232780 / 10 ^ 8 : ℝ) := by gcongr
  linarith [narayanaRoot_spec,
    show (68232780 / 10 ^ 8 : ℝ) ^ 3 + (68232780 / 10 ^ 8 : ℝ) < 1 by norm_num]

private lemma narayanaRoot_lt_rat : narayanaRoot < (68232781 / 10 ^ 8 : ℝ) := by
  by_contra hle; push Not at hle
  have h1 : (68232781 / 10 ^ 8 : ℝ) ^ 3 + (68232781 / 10 ^ 8 : ℝ) ≤
      narayanaRoot ^ 3 + narayanaRoot := by gcongr
  linarith [narayanaRoot_spec,
    show (1 : ℝ) < (68232781 / 10 ^ 8 : ℝ) ^ 3 + (68232781 / 10 ^ 8 : ℝ) by norm_num]

private noncomputable def narayanaErr (k : ℕ) : ℝ :=
  narayanaRoot * (narayana (k + 1) : ℝ) - (narayana k : ℝ)

private lemma narayanaErr_rec (k : ℕ) :
    narayanaErr (k + 2) + narayanaRoot ^ 2 * narayanaErr (k + 1) +
      narayanaRoot * narayanaErr k = 0 := by
  have hrec : (narayana (k + 3) : ℝ) = (narayana (k + 2) : ℝ) + (narayana k : ℝ) := by
    exact_mod_cast narayana_add_three k
  dsimp [narayanaErr]; rw [hrec]; linear_combination (narayana (k + 2) : ℝ) * narayanaRoot_spec

private noncomputable def narayanaLyapunovQ (x y : ℝ) : ℝ :=
  x ^ 2 + narayanaRoot ^ 2 * x * y + narayanaRoot * y ^ 2

private lemma narayanaLyapunovQ_step (k : ℕ) :
    narayanaLyapunovQ (narayanaErr (k + 2)) (narayanaErr (k + 1)) =
      narayanaRoot * narayanaLyapunovQ (narayanaErr (k + 1)) (narayanaErr k) := by
  have h1 : narayanaErr (k + 2) =
      -narayanaRoot ^ 2 * narayanaErr (k + 1) - narayanaRoot * narayanaErr k := by
    linarith [narayanaErr_rec k]
  dsimp [narayanaLyapunovQ]; rw [h1]; ring

private lemma narayanaLyapunovQ_ge_half_mul_sq (x y : ℝ) :
    (narayanaRoot / 2) * y ^ 2 ≤ narayanaLyapunovQ x y := by
  have hα0 := narayanaRoot_pos; have hα1 := narayanaRoot_lt_one; have hspec := narayanaRoot_spec
  have hsq : 0 ≤ (x + (narayanaRoot ^ 2 / 2) * y) ^ 2 := sq_nonneg _
  have h4 : narayanaRoot ^ 4 = narayanaRoot - narayanaRoot ^ 2 := by
    linear_combination narayanaRoot * hspec
  have hcoeff : narayanaRoot / 2 ≤ narayanaRoot - narayanaRoot ^ 4 / 4 := by nlinarith
  have hid : narayanaLyapunovQ x y =
      (x + (narayanaRoot ^ 2 / 2) * y) ^ 2 + (narayanaRoot - narayanaRoot ^ 4 / 4) * y ^ 2 := by
    dsimp [narayanaLyapunovQ]; ring
  nlinarith [sq_nonneg y]

private lemma abs_narayanaErr_le_rat (k : ℕ) :
    |narayanaErr k| ≤ (55 / 100 : ℝ) * (83 / 100 : ℝ) ^ k := by
  have hα0 := narayanaRoot_pos; have hlo := narayanaRoot_gt_rat; have hhi := narayanaRoot_lt_rat
  set Q₀ := narayanaLyapunovQ (narayanaErr 1) (narayanaErr 0)
  have hQ_eq : ∀ j : ℕ,
      narayanaLyapunovQ (narayanaErr (j + 1)) (narayanaErr j) = narayanaRoot ^ j * Q₀ := by
    intro j; induction j with
    | zero => simp [Q₀]
    | succ j ih => rw [narayanaLyapunovQ_step j, ih, pow_succ']; ring
  have hsq_le : narayanaErr k ^ 2 ≤ ((2 / narayanaRoot) * Q₀) * narayanaRoot ^ k := by
    have h1 := narayanaLyapunovQ_ge_half_mul_sq (narayanaErr (k + 1)) (narayanaErr k)
    rw [hQ_eq k] at h1
    have hdiv : narayanaErr k ^ 2 ≤ (2 / narayanaRoot) * (narayanaRoot ^ k * Q₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα0]; linarith
    linarith
  have he0p : 0 < narayanaErr 0 := by
    dsimp [narayanaErr]; rw [narayana_one, narayana_zero]; push_cast; linarith
  have he0h : narayanaErr 0 ≤ 2 * (68232781 / 10 ^ 8 : ℝ) - 1 := by
    dsimp [narayanaErr]; rw [narayana_one, narayana_zero]; push_cast; linarith
  have he1p : 0 < narayanaErr 1 := by
    dsimp [narayanaErr]; rw [narayana_two, narayana_one]; push_cast; linarith
  have he1h : narayanaErr 1 ≤ 3 * (68232781 / 10 ^ 8 : ℝ) - 2 := by
    dsimp [narayanaErr]; rw [narayana_two, narayana_one]; push_cast; linarith
  set r₀ : ℝ := 68232780 / 10 ^ 8; set r₁ : ℝ := 68232781 / 10 ^ 8
  have hQ₀_le : Q₀ ≤ (3 * r₁ - 2) ^ 2 + r₁ ^ 2 * (3 * r₁ - 2) * (2 * r₁ - 1) +
      r₁ * (2 * r₁ - 1) ^ 2 := by dsimp [Q₀, narayanaLyapunovQ]; gcongr
  have hC2_le : (2 / narayanaRoot) * Q₀ ≤ (55 / 100 : ℝ) ^ 2 := le_trans (mul_le_mul
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num [r₀]) hlo.le) hQ₀_le
    (le_trans (mul_nonneg (by positivity) (sq_nonneg _)) (narayanaLyapunovQ_ge_half_mul_sq _ _))
    (by positivity)) (by dsimp [r₀, r₁]; norm_num)
  have hpow : narayanaRoot ^ k ≤ ((83 / 100 : ℝ) ^ 2) ^ k :=
    pow_le_pow_left₀ hα0.le (le_trans hhi.le (by norm_num)) k
  have hsq_final : |narayanaErr k| ^ 2 ≤ ((55 / 100 : ℝ) * (83 / 100 : ℝ) ^ k) ^ 2 := by
    rw [sq_abs]
    calc narayanaErr k ^ 2 ≤ ((2 / narayanaRoot) * Q₀) * narayanaRoot ^ k := hsq_le
      _ ≤ (55 / 100 : ℝ) ^ 2 * ((83 / 100 : ℝ) ^ 2) ^ k :=
          mul_le_mul hC2_le hpow (pow_nonneg hα0.le k) (by positivity)
      _ = ((55 / 100 : ℝ) * (83 / 100 : ℝ) ^ k) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_final

private lemma abs_sum_narayanaErr_le_tail :
    ∀ {R : List ℕ} {M : ℕ},
      List.Pairwise (fun a b ↦ a + 3 ≤ b) R → (∀ k ∈ R, M ≤ k) →
      |(R.map narayanaErr).sum| ≤
        (55 / 100 : ℝ) * (83 / 100 : ℝ) ^ M / (1 - (83 / 100 : ℝ) ^ 3) := by
  intro R; induction R with
  | nil => intro M _ _; simp only [List.map_nil, List.sum_nil, abs_zero]; positivity
  | cons x tl ih =>
    intro M hR hxM; rw [List.pairwise_cons] at hR
    have hih := ih (M := M + 3) hR.2 fun y hy ↦ by
      have := hR.1 y hy; have := hxM x List.mem_cons_self; omega
    have hx_err : |narayanaErr x| ≤ (55 / 100 : ℝ) * (83 / 100 : ℝ) ^ M := le_trans
      (abs_narayanaErr_le_rat x) (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hxM x List.mem_cons_self)) (by norm_num))
    simp only [List.map_cons, List.sum_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add hx_err hih) ?_)
    have hpos : (0 : ℝ) < 1 - (83 / 100 : ℝ) ^ 3 := by norm_num
    exact le_of_eq <| by field_simp [hpos.ne']; ring

/-! ### Section 7C: Computable DP Bounds and Valley / Exceptional / Hill Intervals -/

private def narTriple : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 2, 3)
  | k + 1 => let t := narTriple k; (t.2.1, t.2.2, t.2.2 + t.1)

private lemma narTriple_eq (k : ℕ) :
    narTriple k = (narayana k, narayana (k + 1), narayana (k + 2)) := by
  induction k with
  | zero => simp [narTriple]
  | succ k ih =>
    simp only [narTriple, ih]; refine Prod.ext rfl (Prod.ext rfl ?_)
    simpa [add_comm] using (narayana_add_three k).symm

private lemma narTriple_fst (k : ℕ) : (narTriple k).1 = narayana k := by rw [narTriple_eq]

private def errLoZ (k : ℕ) : ℤ :=
  68232780 * ((narTriple (k + 1)).1 : ℤ) - 100000000 * ((narTriple k).1 : ℤ)

private def errHiZ (k : ℕ) : ℤ :=
  68232781 * ((narTriple (k + 1)).1 : ℤ) - 100000000 * ((narTriple k).1 : ℤ)

private lemma errLoZ_lt_narayanaErr_lt_errHiZ (k : ℕ) :
    ((errLoZ k : ℝ) / 10 ^ 8) < narayanaErr k ∧
      narayanaErr k < ((errHiZ k : ℝ) / 10 ^ 8) := by
  have h1 := narayanaRoot_gt_rat; have h2 := narayanaRoot_lt_rat
  have hpos : (0 : ℝ) < (narayana (k + 1) : ℝ) := Nat.cast_pos.mpr (narayana_pos (k + 1))
  dsimp [errLoZ, errHiZ, narayanaErr]; rw [narTriple_fst, narTriple_fst]; push_cast
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (by nlinarith),
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)⟩

private def dpState : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((-900000, -700000, -600000), (900000, 700000, 600000))
  | n + 1 =>
    let k := 26 - n; let st := dpState n
    ((min st.1.1 (errLoZ k + st.1.2.2), st.1.1, st.1.2.1),
      (max st.2.1 (errHiZ k + st.2.2.2), st.2.1, st.2.2.1))

private def dpBounds (k : ℕ) : ℤ × ℤ :=
  if k ≤ 27 then ((dpState (27 - k)).1.1, (dpState (27 - k)).2.1)
  else if k = 28 then (-700000, 700000) else (-600000, 600000)

private lemma dpState_spec : ∀ n ≤ 27,
    (dpState n).1.1 = (dpBounds (27 - n)).1 ∧ (dpState n).1.2.1 = (dpBounds (28 - n)).1 ∧
      (dpState n).1.2.2 = (dpBounds (29 - n)).1 ∧ (dpState n).2.1 = (dpBounds (27 - n)).2 ∧
      (dpState n).2.2.1 = (dpBounds (28 - n)).2 ∧ (dpState n).2.2.2 = (dpBounds (29 - n)).2 := by
  intro n; induction n with
  | zero => intro _; simp [dpState, dpBounds]
  | succ n ih =>
    intro hn; have ih' := ih (by omega)
    have hbd_eq : dpBounds (27 - (n + 1)) = ((dpState (n + 1)).1.1, (dpState (n + 1)).2.1) := by
      rw [dpBounds]; split_ifs <;> try omega
      rw [show 27 - (27 - (n + 1)) = n + 1 by omega]
    have h1 := congrArg Prod.fst hbd_eq; have h2 := congrArg Prod.snd hbd_eq
    have hs1 : 28 - (n + 1) = 27 - n := by omega
    have hs2 : 29 - (n + 1) = 28 - n := by omega
    refine ⟨h1.symm, ?_, ?_, h2.symm, ?_, ?_⟩ <;>
      simp only [dpState] <;> [rw [hs1, ih'.1]; rw [hs2, ih'.2.1];
        rw [hs1, ih'.2.2.2.1]; rw [hs2, ih'.2.2.2.2.1]]

private lemma dpBounds_step {k : ℕ} (hk : k < 27) :
    (dpBounds k).1 = min (dpBounds (k + 1)).1 (errLoZ k + (dpBounds (k + 3)).1) ∧
      (dpBounds k).2 = max (dpBounds (k + 1)).2 (errHiZ k + (dpBounds (k + 3)).2) := by
  have hsp := dpState_spec (26 - k) (by omega)
  rw [dpBounds]; split_ifs <;> try omega
  rw [show 27 - k = (26 - k) + 1 by omega, dpState]; dsimp only
  rw [show 26 - (26 - k) = k by omega, hsp.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.2,
    show 27 - (26 - k) = k + 1 by omega, show 29 - (26 - k) = k + 3 by omega]
  exact ⟨rfl, rfl⟩

private lemma tail_bound_27_29 {k : ℕ} (hk27 : 27 ≤ k) (hk29 : k ≤ 29)
    {R : List ℕ} (hR : List.Pairwise (fun a b ↦ a + 3 ≤ b) R) (hRk : ∀ j ∈ R, k ≤ j) :
    (((dpBounds k).1 : ℝ) / 10 ^ 8) ≤ (R.map narayanaErr).sum ∧
      (R.map narayanaErr).sum ≤ (((dpBounds k).2 : ℝ) / 10 ^ 8) := by
  have htail := abs_sum_narayanaErr_le_tail hR hRk
  have hle_dp : (55 / 100 : ℝ) * (83 / 100 : ℝ) ^ k / (1 - (83 / 100 : ℝ) ^ 3) ≤
      (((dpBounds k).2 : ℝ) / 10 ^ 8) ∧ (dpBounds k).1 = -(dpBounds k).2 := by
    interval_cases k
    · rw [show dpBounds 27 = (-900000, 900000) by decide]; exact ⟨by norm_num, by norm_num⟩
    · rw [show dpBounds 28 = (-700000, 700000) by decide]; exact ⟨by norm_num, by norm_num⟩
    · rw [show dpBounds 29 = (-600000, 600000) by decide]; exact ⟨by norm_num, by norm_num⟩
  have hbd := abs_le.mp (le_trans htail hle_dp.1)
  rw [hle_dp.2]; push_cast; exact ⟨by linarith [hbd.1], hbd.2⟩

private lemma dp_bound_of_pairwise :
    ∀ n : ℕ, n ≤ 29 → ∀ {R : List ℕ},
      List.Pairwise (fun a b ↦ a + 3 ≤ b) R → (∀ j ∈ R, 29 - n ≤ j) →
      (((dpBounds (29 - n)).1 : ℝ) / 10 ^ 8) ≤ (R.map narayanaErr).sum ∧
        (R.map narayanaErr).sum ≤ (((dpBounds (29 - n)).2 : ℝ) / 10 ^ 8) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn R hR hRk
    by_cases hn2 : n ≤ 2
    · exact tail_bound_27_29 (by omega) (by omega) hR hRk
    · set k := 29 - n; have hstep := dpBounds_step (show k < 27 by omega)
      by_cases hk_mem : k ∈ R
      · rcases R with _ | ⟨x, tl⟩
        · cases hk_mem
        · rw [List.pairwise_cons] at hR
          have hx_ge : k ≤ x := hRk x List.mem_cons_self
          have hx_eq : x = k := by
            rcases List.mem_cons.mp hk_mem with rfl | hmem_tl
            · rfl
            · have := hR.1 k hmem_tl; omega
          subst hx_eq
          have hih := ih (n - 3) (by omega) (by omega) hR.2 fun j hj ↦ by
            have := hR.1 j hj; omega
          rw [show 29 - (n - 3) = k + 3 by omega] at hih
          have herr := errLoZ_lt_narayanaErr_lt_errHiZ k
          have ⟨hmin, hmax⟩ : ((dpBounds k).1 : ℝ) ≤ (errLoZ k : ℝ) + ((dpBounds (k + 3)).1 : ℝ) ∧
              (errHiZ k : ℝ) + ((dpBounds (k + 3)).2 : ℝ) ≤ ((dpBounds k).2 : ℝ) := by
            exact_mod_cast (⟨by rw [hstep.1]; exact min_le_right _ _,
              by rw [hstep.2]; exact le_max_right _ _⟩ :
              (dpBounds k).1 ≤ errLoZ k + (dpBounds (k + 3)).1 ∧
                errHiZ k + (dpBounds (k + 3)).2 ≤ (dpBounds k).2)
          simp only [List.map_cons, List.sum_cons]
          exact ⟨by linarith [herr.1, hih.1], by linarith [herr.2, hih.2]⟩
      · have hih := ih (n - 1) (by omega) (by omega) hR fun j hj ↦ by
          have := hRk j hj; have : j ≠ k := fun h ↦ hk_mem (h ▸ hj); omega
        rw [show 29 - (n - 1) = k + 1 by omega] at hih
        have ⟨hmin, hmax⟩ : ((dpBounds k).1 : ℝ) ≤ ((dpBounds (k + 1)).1 : ℝ) ∧
            ((dpBounds (k + 1)).2 : ℝ) ≤ ((dpBounds k).2 : ℝ) := by
          exact_mod_cast (⟨by rw [hstep.1]; exact min_le_left _ _,
            by rw [hstep.2]; exact le_max_left _ _⟩ :
            (dpBounds k).1 ≤ (dpBounds (k + 1)).1 ∧ (dpBounds (k + 1)).2 ≤ (dpBounds k).2)
        exact ⟨by linarith [hih.1], by linarith [hih.2]⟩

private lemma dp_bound_of_narayanaSpaced {k : ℕ} (hk : k ≤ 29) {L : List ℕ}
    (hL : NarayanaSpaced 3 L) (hLk : ∀ j ∈ L, k ≤ j) :
    (((dpBounds k).1 : ℝ) / 10 ^ 8) ≤ (L.map narayanaErr).sum ∧
      (L.map narayanaErr).sum ≤ (((dpBounds k).2 : ℝ) / 10 ^ 8) := by
  have hrev_pw : List.Pairwise (fun a b ↦ a + 3 ≤ b) L.reverse := by
    clear hLk; induction L with
    | nil => simp
    | cons x tl ih =>
      rw [narayanaSpaced_cons] at hL; rw [List.reverse_cons, List.pairwise_append]
      refine ⟨ih hL.2, by simp, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb; subst hb; exact hL.1 a (List.mem_reverse.mp ha)
  have hbd := dp_bound_of_pairwise (29 - k) (by omega) hrev_pw fun j hj ↦ by
    have := hLk j (List.mem_reverse.mp hj); omega
  rwa [show 29 - (29 - k) = k by omega, List.map_reverse, List.sum_reverse] at hbd

private lemma dp_bound_shift_sub_one {k : ℕ} (hk : k ≤ 29) {L : List ℕ}
    (hL : NarayanaSpaced 3 L) (hLk : ∀ j ∈ L, k + 1 ≤ j) :
    (((dpBounds k).1 : ℝ) / 10 ^ 8) ≤ (L.map (fun j ↦ narayanaErr (j - 1))).sum ∧
      (L.map (fun j ↦ narayanaErr (j - 1))).sum ≤ (((dpBounds k).2 : ℝ) / 10 ^ 8) := by
  have hpos : ∀ j ∈ L, 1 ≤ j := fun j hj ↦ by have := hLk j hj; omega
  simpa [List.map_map, Function.comp_def] using dp_bound_of_narayanaSpaced hk
    (narayanaSpaced_map_sub_one hL hpos)
    fun j hj ↦ by rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩; have := hLk i hi; omega

private lemma narayanaRoot_mul_sum_shift_eq {L : List ℕ} (hL : ∀ j ∈ L, 1 ≤ j) :
    narayanaRoot * ((L.map narayana).sum : ℝ) =
      ((L.map (fun j ↦ narayana (j - 1))).sum : ℝ) +
        (L.map (fun j ↦ narayanaErr (j - 1))).sum := by
  induction L with
  | nil => simp
  | cons x tl ih =>
    have hx := hL x List.mem_cons_self
    have htl := ih fun j hj ↦ hL j (List.mem_cons_of_mem _ hj)
    have herr : narayanaRoot * (narayana x : ℝ) =
        (narayana (x - 1) : ℝ) + narayanaErr (x - 1) := by
      dsimp [narayanaErr]; rw [show x - 1 + 1 = x by omega]; ring
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at htl ⊢; rw [mul_add, herr, htl]; ring

private lemma valley_sum_bounds :
    13000000 ≤ 68232780 + (dpBounds 1).1 ∧ 68232781 + (dpBounds 1).2 ≤ 108000000 := by decide

private lemma exceptional_caseA_bounds :
    0 ≤ 68232780 + errLoZ 2 + (dpBounds 5).1 ∧
      68232781 + errHiZ 2 + (dpBounds 5).2 ≤ 62000000 := by decide

private lemma exceptional_caseB_bounds :
    -27000000 ≤ (dpBounds 3).1 ∧ (dpBounds 3).2 ≤ 62000000 := by decide

private lemma fract_natCast_add_notMem_Ioo {z : ℕ} {s a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hbd : (b - 1 ≤ s ∧ s ≤ a) ∨ (b ≤ s ∧ s ≤ 1 + a)) :
    Int.fract ((z : ℝ) + s) ∉ Set.Ioo a b := by
  rw [show ((z : ℝ) + s) = ((z : ℤ) : ℝ) + s by norm_cast, Int.fract_intCast_add]
  intro hmem
  rcases hbd with ⟨hs_lo, hs_hi⟩ | ⟨hs_lo, hs_hi⟩
  · by_cases hs0 : 0 ≤ s
    · rw [Int.fract_eq_self.mpr ⟨hs0, by linarith⟩] at hmem; linarith [hmem.1]
    · push Not at hs0
      rw [show Int.fract s = s + 1 by
        rw [← Int.fract_add_one s, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]] at hmem
      linarith [hmem.2]
  · by_cases hs1 : s < 1
    · rw [Int.fract_eq_self.mpr ⟨by linarith, hs1⟩] at hmem; linarith [hmem.2]
    · push Not at hs1
      rw [show Int.fract s = s - 1 by
        rw [← Int.fract_sub_one s, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]] at hmem
      linarith [hmem.1]

/-- **Valley avoidance (Section 7)**: whenever $n \in \mathbb{N}$ has Narayana digit $1$
(`0 ∈ greedyBase narayana n`), the fractional part $\mathrm{fract}(\alpha H(n))$ avoids the
valley interval $(8/100, 13/100)$. -/
theorem fract_narayanaRoot_mul_hofstadterH_notMem_valley_of_mem_zero {n : ℕ}
    (h0 : 0 ∈ greedyBase narayana n) :
    Int.fract (narayanaRoot * (hofstadterH n : ℝ)) ∉ Set.Ioo (8 / 100 : ℝ) (13 / 100) := by
  obtain ⟨pre, hpre_sp, hpre_ge3, _, hH_eq⟩ := hofstadterH_eq_succ_sumNarayana_sub_one h0
  have hpos_pre : ∀ k ∈ pre, 1 ≤ k := fun k hk ↦ by have := hpre_ge3 k hk; omega
  have hpre1_sp := narayanaSpaced_map_sub_one hpre_sp hpos_pre
  have hpre1_ge2 : ∀ j ∈ pre.map (· - 1), 2 ≤ j := fun j hj ↦ by
    rcases List.mem_map.mp hj with ⟨k, hk, rfl⟩; have := hpre_ge3 k hk; omega
  have hnr := narayanaRoot_mul_sum_shift_eq (L := pre.map (· - 1))
    fun j hj ↦ by have := hpre1_ge2 j hj; omega
  have hmul : narayanaRoot * (hofstadterH n : ℝ) =
      (((pre.map (· - 1)).map (fun j ↦ narayana (j - 1))).sum : ℝ) +
        (narayanaRoot + ((pre.map (· - 1)).map (fun j ↦ narayanaErr (j - 1))).sum) := by
    rw [hH_eq]; dsimp [sumNarayana]; rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, hnr]; ring
  have hdp := dp_bound_shift_sub_one (k := 1) (by omega) hpre1_sp hpre1_ge2
  have hZ : (13000000 : ℝ) ≤ 68232780 + ((dpBounds 1).1 : ℝ) ∧
      68232781 + ((dpBounds 1).2 : ℝ) ≤ 108000000 := by exact_mod_cast valley_sum_bounds
  rw [hmul]
  exact fract_natCast_add_notMem_Ioo (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by linarith [narayanaRoot_gt_rat, hdp.1], by linarith [narayanaRoot_lt_rat, hdp.2]⟩)

/-- **Flatness of the valley (Section 7)**: every $m \in \mathbb{N}$ whose normalized value
$\mathrm{fract}(\alpha m)$ lies in the valley interval $(8/100, 13/100)$ has a unique preimage
under $H$ (`{n | hofstadterH n = m}.ncard = 1`). -/
theorem card_fiber_hofstadterH_eq_one_of_fract_mem_valley {m : ℕ}
    (hm : Int.fract (narayanaRoot * (m : ℝ)) ∈ Set.Ioo (8 / 100 : ℝ) (13 / 100)) :
    {n : ℕ | hofstadterH n = m}.ncard = 1 := by
  rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2
  · exact h1
  · exfalso; obtain ⟨n, rfl, h0⟩ := (card_fiber_hofstadterH_eq_two_iff m).mp h2
    exact fract_narayanaRoot_mul_hofstadterH_notMem_valley_of_mem_zero h0 hm

/-- **Exceptional-interval avoidance (Section 7)**: any $m \in \mathbb{N}$ failing the
$m \leftrightarrow m + 2$ hill--valley correspondence
$|H^{-1}(m)| = 1 \iff |H^{-1}(m + 2)| = 2$ satisfies
$\mathrm{fract}(\alpha m) \notin (62/100, 73/100)$. -/
theorem fract_narayanaRoot_mul_notMem_exceptional_interval {m : ℕ}
    (hex : ¬ ({n : ℕ | hofstadterH n = m}.ncard = 1 ↔
      {n : ℕ | hofstadterH n = m + 2}.ncard = 2)) :
    Int.fract (narayanaRoot * (m : ℝ)) ∉ Set.Ioo (62 / 100 : ℝ) (73 / 100) := by
  obtain ⟨hnot1, hnot2, h03⟩ := hofstadterH_hill_valley_exceptional_digits m hex
  have hsp := narayanaSpaced_greedyBase_narayana m
  have hm_sum : sumNarayana (greedyBase narayana m) = m := sumNarayana_greedyBase m
  by_cases h0 : 0 ∈ greedyBase narayana m
  · have h3 : 3 ∈ greedyBase narayana m := h03.mp h0
    obtain ⟨pre, hpre_sp, hpre_ge3, hgl⟩ := narayanaSpaced_zero_append_iff hsp h0
    have h3_pre : 3 ∈ pre := by have : 3 ∈ pre ++ [0] := hgl ▸ h3; simpa using this
    obtain ⟨Lhi, hLhi_sp, hLhi_ge6, hpre_eq⟩ :=
      append_singleton_of_spaced_last hpre_sp h3_pre fun j hj hjne ↦ by
        rcases narayanaSpaced_forall hpre_sp hj h3_pre hjne with h | h
        · have := hpre_ge3 j hj; omega
        · exact h
    have hLhi_pos : ∀ j ∈ Lhi, 1 ≤ j := fun j hj ↦ by have := hLhi_ge6 j hj; omega
    have hm_decomp : m = (Lhi.map narayana).sum + 5 := by
      have h1 : sumNarayana (greedyBase narayana m) =
          sumNarayana Lhi + narayana 3 + narayana 0 := by
        rw [hgl, hpre_eq, sumNarayana_append_singleton, sumNarayana_append_singleton]
      rw [hm_sum, narayana_three_eq, narayana_zero] at h1; exact h1
    have hmul : narayanaRoot * (m : ℝ) =
        (((Lhi.map (fun j ↦ narayana (j - 1))).sum + 3 : ℕ) : ℝ) +
          (narayanaRoot + narayanaErr 2 + (Lhi.map (fun j ↦ narayanaErr (j - 1))).sum) := by
      rw [hm_decomp, Nat.cast_add, mul_add, narayanaRoot_mul_sum_shift_eq hLhi_pos]
      have herr2 : narayanaRoot * ((5 : ℕ) : ℝ) = (3 : ℝ) + narayanaRoot + narayanaErr 2 := by
        dsimp [narayanaErr]; rw [narayana_three_eq, narayana_two]; push_cast; ring
      rw [herr2, Nat.cast_add]; push_cast; ring
    have hdp := dp_bound_shift_sub_one (k := 5) (by omega) hLhi_sp hLhi_ge6
    have herr2_bd := errLoZ_lt_narayanaErr_lt_errHiZ 2
    have hZ : (0 : ℝ) ≤ 68232780 + (errLoZ 2 : ℝ) + ((dpBounds 5).1 : ℝ) ∧
        68232781 + (errHiZ 2 : ℝ) + ((dpBounds 5).2 : ℝ) ≤ 62000000 := by
      exact_mod_cast exceptional_caseA_bounds
    rw [hmul]
    exact fract_natCast_add_notMem_Ioo (by norm_num) (by norm_num) (by norm_num) (Or.inl
      ⟨by linarith [narayanaRoot_gt_rat, herr2_bd.1, hdp.1],
       by linarith [narayanaRoot_lt_rat, herr2_bd.2, hdp.2]⟩)
  · have h3 : 3 ∉ greedyBase narayana m := fun h ↦ h0 (h03.mpr h)
    have hge4 : ∀ j ∈ greedyBase narayana m, 4 ≤ j := fun j hj ↦ by
      by_contra hlt; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl <;> contradiction
    have hpos : ∀ j ∈ greedyBase narayana m, 1 ≤ j := fun j hj ↦ by have := hge4 j hj; omega
    have hmul : narayanaRoot * (m : ℝ) =
        (((greedyBase narayana m).map (fun j ↦ narayana (j - 1))).sum : ℝ) +
          ((greedyBase narayana m).map (fun j ↦ narayanaErr (j - 1))).sum := by
      rw [show (m : ℝ) = (((greedyBase narayana m).map narayana).sum : ℝ) from
          congrArg Nat.cast hm_sum.symm, narayanaRoot_mul_sum_shift_eq hpos]
    have hdp := dp_bound_shift_sub_one (k := 3) (by omega) hsp hge4
    have hZ : (-27000000 : ℝ) ≤ ((dpBounds 3).1 : ℝ) ∧ ((dpBounds 3).2 : ℝ) ≤ 62000000 := by
      exact_mod_cast exceptional_caseB_bounds
    rw [hmul]
    exact fract_natCast_add_notMem_Ioo (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by linarith [hdp.1], by linarith [hdp.2]⟩)

/-- **Hill $2$-preimage characterization (Section 7)**: every $m \in \mathbb{N}$ whose normalized
value $\mathrm{fract}(\alpha m)$ lies in the hill interval $(716/1000, 73/100)$ has exactly $2$
preimages under $H$ (`{n | hofstadterH n = m}.ncard = 2`). -/
theorem card_fiber_hofstadterH_eq_two_of_fract_mem_hill {m : ℕ}
    (hm : Int.fract (narayanaRoot * (m : ℝ)) ∈ Set.Ioo (716 / 1000 : ℝ) (73 / 100)) :
    {n : ℕ | hofstadterH n = m}.ncard = 2 := by
  have hiff : {n : ℕ | hofstadterH n = m}.ncard = 1 ↔
      {n : ℕ | hofstadterH n = m + 2}.ncard = 2 := by
    by_contra hex
    exact fract_narayanaRoot_mul_notMem_exceptional_interval hex ⟨by linarith [hm.1], hm.2⟩
  have hm2_fr : Int.fract (narayanaRoot * ((m + 2 : ℕ) : ℝ)) ∈
      Set.Ioo (8 / 100 : ℝ) (13 / 100) := by
    have hsplit : narayanaRoot * ((m + 2 : ℕ) : ℝ) =
        ((⌊narayanaRoot * (m : ℝ)⌋ + 2 : ℤ) : ℝ) +
          (Int.fract (narayanaRoot * (m : ℝ)) + 2 * narayanaRoot - 2) := by
      have hfl := Int.floor_add_fract (narayanaRoot * (m : ℝ)); push_cast; linarith
    have hlo := narayanaRoot_gt_rat; have hhi := narayanaRoot_lt_rat
    set t : ℝ := Int.fract (narayanaRoot * (m : ℝ)) + 2 * narayanaRoot - 2
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [hsplit, Int.fract_intCast_add, hfr]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hm2_one := card_fiber_hofstadterH_eq_one_of_fract_mem_valley hm2_fr
  rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2
  · have := hiff.mp h1; omega
  · exact h2

/-! ### Section 7D: Flat Valley / Hill Limit Density and Absolute Continuity -/

private lemma irrational_intCast_mul {α : ℝ} (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) :
    Irrational ((d : ℝ) * α) := by
  rintro ⟨q, hq⟩; refine hα ⟨q / d, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, div_eq_iff (Int.cast_ne_zero.mpr hd), mul_comm]; exact hq

private lemma tendsto_empiricalCircleMeasure_irrational_nat {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff]
  intro d hd
  let z : ℂ := fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle)
  have hz_ne1 : z ≠ 1 := fun hz1 ↦ by
    rw [show z = fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle) from rfl,
      fourier_coe_apply] at hz1
    simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one] at hz1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
    have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact irrational_intCast_mul hα hd ⟨m, (Complex.ofReal_injective
      (mul_left_cancel₀ hmul (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm))).symm⟩
  have hnorm_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1.symm)
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖∫ x, fourier d x ∂(empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ)) N :
        Measure UnitAddCircle)‖ ≤ (1 / (N : ℝ)) * (2 / ‖1 - z‖) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [integral_fourier_empiricalCircleMeasure _ d hN, weylSum_of_ne_zero _ hN, norm_mul,
      one_div, norm_inv, Complex.norm_natCast, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow : ∑ m ∈ Finset.range N,
        fourier 1 (((d : ℝ) * (α * (m : ℝ)) : ℝ) : UnitAddCircle) =
        ∑ m ∈ Finset.range N, z ^ m := Finset.sum_congr rfl fun m _ ↦ by
      rw [show z = fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle) from rfl,
        fourier_coe_apply, fourier_coe_apply]
      simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, le_div_iff₀ hnorm_pos, mul_comm, norm_sub_rev 1 z, ← norm_mul,
      show (z - 1) * ∑ m ∈ Finset.range N, z ^ m = z ^ N - 1 by
        simpa [mul_comm] using geom_sum_mul z N]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, show ‖z‖ = 1 from Circle.norm_coe _, one_pow, norm_one]; norm_num
  refine squeeze_zero_norm' hbound ?_
  simpa [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖1 - z‖)

private lemma coe_unitAddCircle_mem_image_Ioo_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (t : ℝ) :
    ((t : ℝ) : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b ↔
      Int.fract t ∈ Set.Ioo a b := by
  have hfr : ((Int.fract t : ℝ) : UnitAddCircle) = ((t : ℝ) : UnitAddCircle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have := Int.floor_add_fract t
    exact ⟨-⌊t⌋, by simp only [zsmul_eq_mul, mul_one]; push_cast; linarith⟩
  refine ⟨?_, fun hmem ↦ ⟨Int.fract t, hmem, hfr⟩⟩
  rintro ⟨y, hy, hy_eq⟩
  have hEq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    ⟨Int.fract_nonneg t, by linarith [Int.fract_lt_one t]⟩).mp (hy_eq.trans hfr.symm)
  rwa [← hEq]

private lemma tendsto_natFloor_mul_div {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (Nat.floor (α * (N : ℝ)) : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
  have hdiff : Tendsto (fun N : ℕ ↦ (Nat.floor (α * (N : ℝ)) : ℝ) / (N : ℝ) - α)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hle := Nat.floor_le (by positivity : 0 ≤ α * (N : ℝ))
    have hgt := Nat.lt_floor_add_one (α * (N : ℝ))
    have hc := div_mul_cancel₀ (1 : ℝ) hNpos.ne'
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hNpos]; nlinarith,
      by rw [sub_le_iff_le_add, div_le_iff₀ hNpos]; nlinarith⟩
  simpa using hdiff.add (tendsto_const_nhds (x := α))

private lemma integral_eq_mul_narayanaRoot_mul_haar_of_card_fiber_eq
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {c : ℕ}
    (hfiber : ∀ m : ℕ, Int.fract (narayanaRoot * (m : ℝ)) ∈ Set.Ioo a b →
      {n : ℕ | hofstadterH n = m}.ncard = c)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ))
    {f : C(UnitAddCircle, ℝ)}
    (hf : Function.support f ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :
    ∫ x, f x ∂(μ : Measure UnitAddCircle) =
      ((c : ℝ) * narayanaRoot) * ∫ x, f x ∂AddCircle.haarAddCircle := by
  set α := narayanaRoot; have hα := narayanaRoot_pos
  obtain ⟨C, hC⟩ := hofstadterH_sub_narayanaRoot_mul_bounded
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hfin : ∀ m : ℕ, {n : ℕ | hofstadterH n = m}.Finite := fun m ↦ by
    by_contra hinf; have := Set.Infinite.ncard hinf
    rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2 <;> omega
  have hμ_int : Tendsto (fun N ↦ ∫ x, f x ∂(empiricalCircleMeasure
      (fun n ↦ α * (hofstadterH n : ℝ)) N : Measure UnitAddCircle))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure UnitAddCircle))) :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ)
      (BoundedContinuousFunction.mkOfCompact f)
  let M : ℕ → ℕ := fun N ↦ Nat.floor (α * (N : ℝ))
  have hM_top : Tendsto M atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_const_nhds.pos_mul_atTop hα tendsto_natCast_atTop_atTop)
  have hhaar_sub : Tendsto (fun N : ℕ ↦ ((c : ℝ) * ((M N : ℝ) / (N : ℝ))) *
      ∫ x, f x ∂(empiricalCircleMeasure (fun m : ℕ ↦ α * (m : ℝ)) (M N) :
        Measure UnitAddCircle))
      atTop (𝓝 (((c : ℝ) * α) * ∫ x, f x ∂AddCircle.haarAddCircle)) := by
    have hhi := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (tendsto_empiricalCircleMeasure_irrational_nat irrational_narayanaRoot))
        (BoundedContinuousFunction.mkOfCompact f)
    simpa [mul_assoc] using
      (tendsto_const_nhds.mul (tendsto_natFloor_mul_div hα)).mul (hhi.comp hM_top)
  let g : ℕ → ℝ := fun m ↦ f ((α * (m : ℝ) : ℝ) : UnitAddCircle)
  have hdiff_zero : Tendsto (fun N : ℕ ↦
      ∫ x, f x ∂(empiricalCircleMeasure (fun n ↦ α * (hofstadterH n : ℝ)) N :
        Measure UnitAddCircle) -
      ((c : ℝ) * ((M N : ℝ) / (N : ℝ))) * ∫ x, f x ∂(empiricalCircleMeasure
        (fun m : ℕ ↦ α * (m : ℝ)) (M N) : Measure UnitAddCircle)) atTop (𝓝 0) := by
    let B : ℝ := ((Nat.ceil (2 * C) + 3 : ℕ) : ℝ) * ((2 + (c : ℝ)) * ‖f‖)
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hM_top (eventually_ge_atTop 1))
    refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hMN1 : 1 ≤ M N := hN₀ N (le_trans (le_max_left _ _) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hMNpos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr hMN1
    rw [integral_empiricalCircleMeasure_continuous _ (by omega) f,
      integral_empiricalCircleMeasure_continuous _ (by omega) f]
    let cnt : ℕ → ℕ := fun m ↦ ((Finset.range N).filter (fun j ↦ hofstadterH j = m)).card
    let tgt : ℕ → ℝ := fun m ↦ if m < M N then (c : ℝ) else 0
    have hmul_cancel : ((c : ℝ) * ((M N : ℝ) / (N : ℝ))) *
        ((1 / (M N : ℝ)) * ∑ m ∈ Finset.range (M N), g m) =
        (1 / (N : ℝ)) * ∑ m ∈ Finset.range (M N), (c : ℝ) * g m := by
      rw [← Finset.mul_sum]; field_simp [hNpos.ne', hMNpos.ne']
    rw [hmul_cancel, ← mul_sub]
    let K : ℕ := max (M N) (Nat.ceil (α * (N : ℝ) + C) + 1)
    have hmaps : ∀ j ∈ Finset.range N, hofstadterH j ∈ Finset.range K := fun j hj ↦ by
      rw [Finset.mem_range] at hj ⊢
      have := (abs_le.mp (hC j)).2; have : (j : ℝ) < N := Nat.cast_lt.mpr hj
      exact Nat.cast_lt.mp <| lt_of_lt_of_le (by nlinarith)
        (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_max_right _ _))))
    have hfib_sum : ∑ j ∈ Finset.range N, g (hofstadterH j) =
        ∑ m ∈ Finset.range K, (cnt m : ℝ) * g m := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ g (hofstadterH j))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hM_sum : ∑ m ∈ Finset.range (M N), (c : ℝ) * g m = ∑ m ∈ Finset.range K, tgt m * g m := by
      simp_rw [tgt, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hm ↦ ⟨lt_of_lt_of_le hm (le_max_left _ _), hm⟩, fun h ↦ h.2⟩
    rw [hfib_sum, hM_sum, ← Finset.sum_sub_distrib]
    let lo : ℕ := Nat.floor (α * (N : ℝ) - C); let hi : ℕ := Nat.ceil (α * (N : ℝ) + C)
    have hlo_le_hi : lo ≤ hi := by
      by_cases hnon : 0 ≤ α * (N : ℝ) - C
      · exact Nat.cast_le (α := ℝ).mp <| by
          linarith [Nat.floor_le hnon, Nat.le_ceil (α * (N : ℝ) + C)]
      · dsimp [lo]; rw [Nat.floor_of_nonpos (le_of_not_ge hnon)]; exact Nat.zero_le _
    have hsub_ico : ∀ m ∉ Finset.Ico lo hi, (cnt m : ℝ) * g m - tgt m * g m = 0 := by
      intro m hm_not; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm_not
      rcases hm_not with hm_lt | hm_ge
      · have hm_lt_M : m < M N := Nat.lt_of_lt_of_le hm_lt (Nat.floor_mono (by linarith))
        have hm_lt_bd : (m : ℝ) < α * (N : ℝ) - C := by
          by_cases hnon : 0 ≤ α * (N : ℝ) - C
          · have : (m : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast hm_lt
            linarith [Nat.floor_le hnon]
          · dsimp [lo] at hm_lt; rw [Nat.floor_of_nonpos (le_of_not_ge hnon)] at hm_lt; omega
        by_cases hgm : g m = 0
        · simp [hgm]
        · have hfilt_eq : ((Finset.range N).filter (fun j ↦ hofstadterH j = m) : Set ℕ) =
              {j : ℕ | hofstadterH j = m} := by
            ext j
            refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun hHj ↦ Finset.mem_filter.mpr ⟨?_, hHj⟩⟩
            have := (abs_le.mp (hC j)).1; rw [hHj] at this
            exact Finset.mem_range.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_left (by linarith) hα.le))
          have hcard_eq : cnt m = c := by
            dsimp [cnt]; rw [← Set.ncard_coe_finset, hfilt_eq,
              hfiber m ((coe_unitAddCircle_mem_image_Ioo_iff ha hb _).mp (hf hgm))]
          simp [tgt, hm_lt_M, hcard_eq]
      · have hm_not_M : ¬ m < M N := Nat.not_lt.mpr <| Nat.cast_le (α := ℝ).mp <| by
          linarith [Nat.floor_le (by positivity : 0 ≤ α * (N : ℝ)), Nat.le_ceil (α * (N : ℝ) + C),
            show (hi : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hm_ge]
        have hfilt_empty : (Finset.range N).filter (fun j ↦ hofstadterH j = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j hj hHj; rw [Finset.mem_range] at hj
          have := (abs_le.mp (hC j)).2; have : (j : ℝ) < N := Nat.cast_lt.mpr hj
          have : α * N + C ≤ m := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm_ge)
          exact absurd (congrArg Nat.cast hHj) (by nlinarith : (hofstadterH j : ℝ) ≠ m)
        simp [cnt, tgt, hm_not_M, hfilt_empty]
    have hsum_ico : ∑ m ∈ Finset.range K, ((cnt m : ℝ) * g m - tgt m * g m) =
        ∑ m ∈ Finset.range K ∩ Finset.Ico lo hi, ((cnt m : ℝ) * g m - tgt m * g m) :=
      (Finset.sum_subset Finset.inter_subset_left fun m hm hnot ↦
        hsub_ico m fun hico ↦ hnot (Finset.mem_inter.mpr ⟨hm, hico⟩)).symm
    have hterm_le : ∀ m : ℕ, |(cnt m : ℝ) * g m - tgt m * g m| ≤ (2 + (c : ℝ)) * ‖f‖ := fun m ↦ by
      have hcard_le2 : (cnt m : ℝ) ≤ 2 := by
        have hsub_set : ((Finset.range N).filter (fun j ↦ hofstadterH j = m) : Set ℕ) ⊆
            {j | hofstadterH j = m} := fun _ hj ↦ (Finset.mem_filter.mp hj).2
        have hnc := Set.ncard_le_ncard hsub_set (hfin m)
        rw [Set.ncard_coe_finset] at hnc
        rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2 <;>
          exact_mod_cast le_trans hnc (by omega)
      have hite_le : |tgt m| ≤ (c : ℝ) := by dsimp [tgt]; split_ifs <;> simp [Nat.cast_nonneg]
      calc |(cnt m : ℝ) * g m - tgt m * g m|
          ≤ (cnt m : ℝ) * |g m| + |tgt m| * |g m| := by
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ 2 * ‖f‖ + (c : ℝ) * ‖f‖ := by gcongr <;> exact f.norm_coe_le_norm _
        _ = (2 + (c : ℝ)) * ‖f‖ := by ring
    have hcard_ico : ((Finset.range K ∩ Finset.Ico lo hi).card : ℝ) ≤
        ((Nat.ceil (2 * C) + 3 : ℕ) : ℝ) := by
      have hle1 : (Finset.range K ∩ Finset.Ico lo hi).card ≤ hi - lo :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp [Nat.card_Ico])
      have hdiff_le : ((hi - lo : ℕ) : ℝ) ≤ (Nat.ceil (2 * C) + 3 : ℕ) := by
        rw [Nat.cast_sub hlo_le_hi]; push_cast
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ α * (N : ℝ) + C),
          Nat.lt_floor_add_one (α * (N : ℝ) - C), Nat.le_ceil (2 * C)]
      exact le_trans (Nat.cast_le.mpr hle1) hdiff_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)),
      one_div, inv_mul_eq_div, hsum_ico]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc |∑ m ∈ Finset.range K ∩ Finset.Ico lo hi, ((cnt m : ℝ) * g m - tgt m * g m)|
        ≤ ∑ m ∈ Finset.range K ∩ Finset.Ico lo hi, |(cnt m : ℝ) * g m - tgt m * g m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range K ∩ Finset.Ico lo hi, (2 + (c : ℝ)) * ‖f‖ :=
          Finset.sum_le_sum fun m _ ↦ hterm_le m
      _ = ((Finset.range K ∩ Finset.Ico lo hi).card : ℝ) * ((2 + (c : ℝ)) * ‖f‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B := mul_le_mul_of_nonneg_right hcard_ico (by positivity)
  have hsum_lim := hhaar_sub.add hdiff_zero; simp only [add_zero] at hsum_lim
  exact tendsto_nhds_unique hμ_int (hsum_lim.congr fun _ ↦ by ring)

/-- **Flat valley density for continuous test functions (Section 7)**: for any weak limit measure
$\mu$ of $\alpha H(n) \bmod 1$ (with $\alpha = \mathrm{narayanaRoot}$) and any continuous
$f : C(\mathbb{T}, \mathbb{R})$ supported in the circle image of $(8/100, 13/100)$,
$$\int_{\mathbb{T}} f\, d\mu = \alpha \int_{\mathbb{T}} f\, d\,\mathrm{haarAddCircle}.$$ -/
theorem integral_eq_narayanaRoot_mul_haar_of_support_subset_valley
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ))
    {f : C(UnitAddCircle, ℝ)}
    (hf : Function.support f ⊆
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (8 / 100 : ℝ) (13 / 100)) :
    ∫ x, f x ∂(μ : Measure UnitAddCircle) =
      narayanaRoot * ∫ x, f x ∂AddCircle.haarAddCircle := by
  simpa using integral_eq_mul_narayanaRoot_mul_haar_of_card_fiber_eq (c := 1)
    (by norm_num) (by norm_num)
    (fun _ hm ↦ card_fiber_hofstadterH_eq_one_of_fract_mem_valley hm) hμ hf

/-- **Flat hill density for continuous test functions (Section 7)**: for any weak limit measure
$\mu$ of $\alpha H(n) \bmod 1$ (with $\alpha = \mathrm{narayanaRoot}$) and any continuous
$f : C(\mathbb{T}, \mathbb{R})$ supported in the circle image of $(716/1000, 73/100)$,
$$\int_{\mathbb{T}} f\, d\mu = 2\alpha \int_{\mathbb{T}} f\, d\,\mathrm{haarAddCircle}.$$ -/
theorem integral_eq_two_mul_narayanaRoot_mul_haar_of_support_subset_hill
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ))
    {f : C(UnitAddCircle, ℝ)}
    (hf : Function.support f ⊆
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (716 / 1000 : ℝ) (73 / 100)) :
    ∫ x, f x ∂(μ : Measure UnitAddCircle) =
      (2 * narayanaRoot) * ∫ x, f x ∂AddCircle.haarAddCircle := by
  simpa [Nat.cast_ofNat] using integral_eq_mul_narayanaRoot_mul_haar_of_card_fiber_eq (c := 2)
    (by norm_num) (by norm_num)
    (fun _ hm ↦ card_fiber_hofstadterH_eq_two_of_fract_mem_hill hm) hμ hf

private lemma measure_eq_smul_haar_of_forall_integral_eq
    {a b c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hint : ∀ f : C(UnitAddCircle, ℝ),
      Function.support f ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b →
      ∫ x, f x ∂(μ : Measure UnitAddCircle) = c * ∫ x, f x ∂AddCircle.haarAddCircle)
    {S : Set UnitAddCircle} (hS : S ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :
    (μ : Measure UnitAddCircle) S = ENNReal.ofReal c * AddCircle.haarAddCircle S := by
  classical
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b
  let ν : Measure UnitAddCircle := ENNReal.ofReal c • AddCircle.haarAddCircle
  have hν_fin : IsFiniteMeasure ν := Measure.smul_finite AddCircle.haarAddCircle (by finiteness)
  have hν_outer : Measure.OuterRegular ν :=
    Measure.OuterRegular.smul AddCircle.haarAddCircle ENNReal.ofReal_ne_top
  have hU_open : IsOpen U := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo
  have hopen : ∀ W : Set UnitAddCircle, IsOpen W → W ⊆ U → (μ : Measure UnitAddCircle) W = ν W := by
    intro W hW hWU
    let V : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' W ∩ Set.Ioo a b
    have hV_open : IsOpen V := (hW.preimage (by fun_prop)).inter isOpen_Ioo
    have hVc_ne : (Vᶜ : Set ℝ).Nonempty := ⟨0, fun h0 ↦ absurd h0.2.1 (by linarith)⟩
    let K : ℕ → Set UnitAddCircle := fun k ↦
      ((↑) : ℝ → UnitAddCircle) '' {t ∈ Set.Icc a b | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist t Vᶜ}
    have hK_closed : ∀ k : ℕ, IsClosed (K k) := fun k ↦ by
      have hsub : IsClosed {t ∈ Set.Icc a b | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist t Vᶜ} :=
        isClosed_Icc.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Vᶜ))
      exact ((isCompact_Icc.of_isClosed_subset hsub (fun t ht ↦ ht.1)).image (by fun_prop)).isClosed
    have hK_sub : ∀ k : ℕ, K k ⊆ W := fun k x ⟨t, ⟨_, hdist⟩, hx⟩ ↦ hx ▸ by
      have hpos : 0 < Metric.infDist t Vᶜ := lt_of_lt_of_le (by positivity) hdist
      have ht_not : t ∉ Vᶜ := fun ht ↦ by
        rw [Metric.infDist_zero_of_mem ht] at hpos; exact lt_irrefl 0 hpos
      exact (Set.notMem_compl_iff.mp ht_not).1
    let F : ℕ → C(UnitAddCircle, ℝ) := fun k ↦ (exists_continuous_zero_one_of_isClosed
      hW.isClosed_compl (hK_closed k) (Set.disjoint_compl_left_iff_subset.mpr (hK_sub k))).choose
    have hF_spec : ∀ k : ℕ, EqOn (F k) 0 Wᶜ ∧ EqOn (F k) 1 (K k) ∧
        ∀ x, (F k) x ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      (exists_continuous_zero_one_of_isClosed hW.isClosed_compl (hK_closed k)
        (Set.disjoint_compl_left_iff_subset.mpr (hK_sub k))).choose_spec
    have hF_lim : ∀ x : UnitAddCircle,
        Tendsto (fun k ↦ (F k) x) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hxW : x ∈ W
      · rw [Set.indicator_of_mem hxW]; obtain ⟨t, ht_Ioo, rfl⟩ := hWU hxW
        have hpos : 0 < Metric.infDist t Vᶜ := by
          by_contra hle
          have hmem : t ∈ closure Vᶜ := (Metric.mem_closure_iff_infDist_zero hVc_ne).mpr
            (le_antisymm (not_lt.mp hle) Metric.infDist_nonneg)
          rw [hV_open.isClosed_compl.closure_eq] at hmem; exact hmem ⟨hxW, ht_Ioo⟩
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
        have hk' : ((N : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
        exact (hF_spec k).2.1 ⟨t, ⟨⟨ht_Ioo.1.le, ht_Ioo.2.le⟩, le_trans
          ((inv_le_inv₀ (by positivity) (by positivity)).mpr hk')
          (by simpa [one_div] using hN.le)⟩, rfl⟩
      · rw [Set.indicator_of_notMem hxW]
        exact tendsto_const_nhds.congr fun k ↦ ((hF_spec k).1 hxW).symm
    have hlim : ∀ m : Measure UnitAddCircle, IsFiniteMeasure m → Tendsto (fun k ↦ ∫ x, (F k) x ∂m)
        atTop (𝓝 (∫ x, W.indicator (fun _ ↦ (1 : ℝ)) x ∂m)) := fun m _ ↦
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (F k).continuous.aestronglyMeasurable) (integrable_const _)
        (fun k ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ((hF_spec k).2.2 x).1]; exact ((hF_spec k).2.2 x).2)
        (ae_of_all _ hF_lim)
    have hF_eq : ∀ k : ℕ, ∫ x, (F k) x ∂(μ : Measure UnitAddCircle) = ∫ x, (F k) x ∂ν := fun k ↦ by
      rw [hint (F k) (fun x hx ↦ hWU <| by by_contra hnot; exact hx ((hF_spec k).1 hnot))]
      dsimp [ν]; rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    have hint_eq := tendsto_nhds_unique
      ((hlim (μ : Measure UnitAddCircle) inferInstance).congr fun k ↦ hF_eq k) (hlim ν hν_fin)
    simp only [integral_indicator hW.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real] at hint_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ W) (measure_ne_top _ W)).mp hint_eq
  have hmono : ∀ (m₁ m₂ : Measure UnitAddCircle)
      [Measure.OuterRegular m₁] [Measure.OuterRegular m₂],
      (∀ W, IsOpen W → W ⊆ U → m₁ W = m₂ W) → m₁ S ≤ m₂ S := by
    intro m₁ m₂ _ _ heq
    rw [Set.measure_eq_iInf_isOpen S m₁, Set.measure_eq_iInf_isOpen S m₂]
    refine le_iInf fun W ↦ le_iInf fun hSW ↦ le_iInf fun hW ↦ le_trans (le_trans
      (iInf₂_le (W ∩ U) (Set.subset_inter hSW hS)) (iInf_le _ (hW.inter hU_open))) ?_
    rw [heq (W ∩ U) (hW.inter hU_open) Set.inter_subset_right]
    exact measure_mono Set.inter_subset_left
  change (μ : Measure UnitAddCircle) S = ν S
  exact le_antisymm (hmono _ ν hopen) (hmono ν _ fun W hW hWU ↦ (hopen W hW hWU).symm)

/-- **Exact flat valley measure density (Section 7)**: for any weak limit measure $\mu$ of
$\alpha H(n) \bmod 1$ ($\alpha = \mathrm{narayanaRoot}$) and any set $S$ contained in the
circle image of $(8/100, 13/100)$, $\mu(S) = \alpha \cdot \mathrm{haarAddCircle}(S)$. -/
theorem measure_eq_narayanaRoot_mul_haar_of_subset_valley
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ))
    {S : Set UnitAddCircle}
    (hS : S ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (8 / 100 : ℝ) (13 / 100)) :
    (μ : Measure UnitAddCircle) S = ENNReal.ofReal narayanaRoot * AddCircle.haarAddCircle S :=
  measure_eq_smul_haar_of_forall_integral_eq (by norm_num) narayanaRoot_pos
    (fun _ hf ↦ integral_eq_narayanaRoot_mul_haar_of_support_subset_valley hμ hf) hS

/-- **Exact flat hill measure density (Section 7)**: for any weak limit measure $\mu$ of
$\alpha H(n) \bmod 1$ ($\alpha = \mathrm{narayanaRoot}$) and any set $S$ contained in the
circle image of $(716/1000, 73/100)$, $\mu(S) = 2\alpha \cdot \mathrm{haarAddCircle}(S)$. -/
theorem measure_eq_two_mul_narayanaRoot_mul_haar_of_subset_hill
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ narayanaRoot * (hofstadterH n : ℝ)))
      atTop (𝓝 μ))
    {S : Set UnitAddCircle}
    (hS : S ⊆ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (716 / 1000 : ℝ) (73 / 100)) :
    (μ : Measure UnitAddCircle) S =
      ENNReal.ofReal (2 * narayanaRoot) * AddCircle.haarAddCircle S :=
  measure_eq_smul_haar_of_forall_integral_eq (by norm_num) (mul_pos two_pos narayanaRoot_pos)
    (fun _ hf ↦ integral_eq_two_mul_narayanaRoot_mul_haar_of_support_subset_hill hμ hf) hS

/-- **Section 6 / Section 7 Corollary**: For any irrational $\beta \in \mathbb{R}$, any weak
limit measure $\mu$ of the empirical distributions of $\beta H(n) \bmod 1$ is absolutely
continuous with respect to Haar measure on `UnitAddCircle` with Radon--Nikodym derivative
bounded almost everywhere by $8$. -/
theorem absolutelyContinuous_limitMeasure_hofstadterH
    {β : ℝ} (hβ : Irrational β) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧
      ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ 8 := by
  have hgrowth : ∀ n ≥ 1, hofstadterH n ≤ 1 * n := fun n _ ↦ by
    simpa [hofstadterH_def] using hofstadterSeq_le 3 n
  have hfin : ∀ m : ℕ, {n : ℕ | hofstadterH n = m}.Finite := fun m ↦ by
    by_contra hinf; have := Set.Infinite.ncard hinf
    rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2 <;> omega
  have hfiber : ∀ m : ℕ, {n : ℕ | hofstadterH n = m}.ncard ≤ 2 := fun m ↦ by
    rcases card_fiber_hofstadterH_eq_one_or_two m with h1 | h2 <;> omega
  refine ⟨absolutelyContinuous_of_linear_growth_bounded_fibers hgrowth hfin hfiber hβ hμ, ?_⟩
  have hbd := rnDeriv_le_of_linear_growth_bounded_fibers hgrowth hfin hfiber hβ hμ
  filter_upwards [hbd] with x hx
  norm_cast at hx

end Papers.arxiv_2206_00750
