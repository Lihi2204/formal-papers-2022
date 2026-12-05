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

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.ReplacementWeyl

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Greedy Generalized Narayana Representations, Closed Formula for $H_d$, and Signal Characterization

This module formalizes Section 3 of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.NarayanaSpaced`,
  `Papers.arxiv_2206_00750.narayanaSpaced_greedyBase_genNarayana`,
  `Papers.arxiv_2206_00750.greedyBase_genNarayana_eq_of_narayanaSpaced`: Zeckendorf-type
  $d$-spacedness and uniqueness of greedy representations in the $d$-th generalized Narayana base.
- `Papers.arxiv_2206_00750.hofstadterSeq_eq_replacementSeq`,
  `Papers.arxiv_2206_00750.hofstadterH_eq_replacementSeq`: exact closed formula expressing
  $H_d(n)$ (and Hofstadter's $H(n)$ at $d = 3$) as the natural-valued right-shift base replacement
  `replacementSeqNat` of the greedy generalized Narayana representation of $n$.
- `Papers.arxiv_2206_00750.genNarayanaRoot`, `Papers.arxiv_2206_00750.narayanaRoot`,
  `Papers.arxiv_2206_00750.irrational_narayanaRoot`: unique real root $\alpha \in (0, 1)$
  of $x^d + x = 1$ and irrationality at $d = 3$.
- `Papers.arxiv_2206_00750.exp_decay_distInt_narayana_root`,
  `Papers.arxiv_2206_00750.exp_decay_distInt_narayana_of_mem_adjoin`,
  `Papers.arxiv_2206_00750.summable_distInt_narayana_root`,
  `Papers.arxiv_2206_00750.summable_distInt_narayana_of_mem_adjoin`,
  `Papers.arxiv_2206_00750.mem_adjoin_of_tendsto_distInt_narayana`,
  `Papers.arxiv_2206_00750.tendsto_distInt_narayana_iff`,
  `Papers.arxiv_2206_00750.summable_distInt_narayana_iff`: Lemmas 3.1 and 3.2 (including explicit
  exponential decay on $\mathbb{Z}[\alpha]$) characterizing reals $\beta$ with
  `Real.distInt (β * narayana k) → 0` as precisely $\beta \in \mathbb{Z}[\alpha]$.
- `Papers.arxiv_2206_00750.hofstadterH_sub_narayanaRoot_mul_bounded`: bounded deviation
  $|H(n) - \alpha n| \le C$.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 3 (lines 283–376),
together with the closed formula for $H_d$ used throughout Section 8.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Uniqueness of Greedy Generalized Narayana Representations -/

/-- A list of indices `L : List ℕ` is $d$-spaced (`NarayanaSpaced d L`) if every earlier index is
at least $d$ larger than every later index: `j + d ≤ i` whenever `i` precedes `j` in `L`. -/
def NarayanaSpaced (d : ℕ) (L : List ℕ) : Prop :=
  List.Pairwise (fun i j ↦ j + d ≤ i) L

@[simp]
lemma narayanaSpaced_nil (d : ℕ) : NarayanaSpaced d [] :=
  List.Pairwise.nil

@[simp]
lemma narayanaSpaced_cons {d a : ℕ} {L : List ℕ} :
    NarayanaSpaced d (a :: L) ↔ (∀ b ∈ L, b + d ≤ a) ∧ NarayanaSpaced d L :=
  List.pairwise_cons

private lemma narayanaSpaced_append_iff {d : ℕ} {L₁ L₂ : List ℕ} :
    NarayanaSpaced d (L₁ ++ L₂) ↔
      NarayanaSpaced d L₁ ∧ NarayanaSpaced d L₂ ∧ ∀ i ∈ L₁, ∀ j ∈ L₂, j + d ≤ i :=
  List.pairwise_append

private lemma narayanaSpaced_nodup {d : ℕ} (hd : 1 ≤ d) {L : List ℕ} (hL : NarayanaSpaced d L) :
    L.Nodup :=
  hL.imp fun h ↦ by omega

private lemma apply_le_sum_map_of_mem {a : ℕ → ℕ} {i : ℕ} {L : List ℕ} (hi : i ∈ L) :
    a i ≤ (L.map a).sum := by
  induction L with
  | nil => cases hi
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | htl
    · exact Nat.le_add_right _ _
    · exact le_trans (ih htl) (Nat.le_add_left _ _)

private lemma sum_map_genNarayana_lt_of_narayanaSpaced {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hL : NarayanaSpaced d L) {k : ℕ} (hk : ∀ i ∈ L, i ≤ k) :
    (L.map (genNarayana d)).sum < genNarayana d (k + 1) := by
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    cases L with
    | nil => simp [genNarayana_pos]
    | cons a tl =>
      rw [narayanaSpaced_cons] at hL
      have hak : a ≤ k := hk a List.mem_cons_self
      rcases lt_or_eq_of_le hak with hlt | rfl
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine lt_trans (ih k' (Nat.lt_succ_self k') (narayanaSpaced_cons.mpr hL) ?_)
          (strictMono_genNarayana hd (Nat.lt_succ_self (k' + 1)))
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hmem
        · omega
        · have := hL.1 i hmem; omega
      · by_cases had : a < d
        · cases tl with
          | nil => simp [strictMono_genNarayana hd (Nat.lt_succ_self a)]
          | cons b _ => have := hL.1 b List.mem_cons_self; omega
        · have hih := ih (a - d) (by omega) hL.2 fun b hb ↦ by have := hL.1 b hb; omega
          have hrec := genNarayana_add_self hd (a - d + 1)
          rw [show a - d + 1 + d = a + 1 by omega, Nat.add_sub_cancel] at hrec
          simp only [List.map_cons, List.sum_cons]
          omega

/-- For every $d \ge 1$ and $n \in \mathbb{N}$, the greedy base-`genNarayana d` representation of
$n$ has indices spaced at least $d$ apart (`NarayanaSpaced d`). -/
theorem narayanaSpaced_greedyBase_genNarayana {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    NarayanaSpaced d (greedyBase (genNarayana d) n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have ha := strictMono_genNarayana hd
      have ha0 := genNarayana_zero d
      rw [greedyBase_of_pos ha ha0 (Nat.succ_pos m)]
      set k := greatestBaseIdx (genNarayana d) (m + 1)
      have hle : genNarayana d k ≤ m + 1 := apply_greatestBaseIdx_le ha ha0 (Nat.succ_pos m)
      have hlt : m + 1 < genNarayana d (k + 1) := lt_apply_greatestBaseIdx_succ ha (m + 1)
      have hpos := genNarayana_pos d k
      rw [narayanaSpaced_cons]
      refine ⟨fun b hb ↦ ?_, ih (m + 1 - genNarayana d k) (by omega)⟩
      have hb_le : genNarayana d b ≤ m + 1 - genNarayana d k := by
        have h1 := apply_le_sum_map_of_mem (a := genNarayana d) hb
        rwa [sum_map_greedyBase ha ha0] at h1
      by_cases hkd : k + 1 < d
      · have hk_lt : k < d := by omega
        rw [genNarayana_of_lt hkd] at hlt
        rw [genNarayana_of_lt hk_lt] at hle hb_le
        have hbpos := genNarayana_pos d b
        omega
      · have hrec := genNarayana_add_self hd (k + 1 - d)
        have hk1 : k + 1 - d + d = k + 1 := by omega
        rw [hk1, show k + 1 - 1 = k by omega] at hrec
        have := ha.lt_iff_lt.mp (show genNarayana d b < genNarayana d (k + 1 - d) by omega)
        omega

/-- **Uniqueness of greedy generalized Narayana representations**: if $d \ge 1$ and `L : List ℕ` is
$d$-spaced (`NarayanaSpaced d L`), then `greedyBase (genNarayana d)` recovers `L` from the sum
`(L.map (genNarayana d)).sum`. -/
theorem greedyBase_genNarayana_eq_of_narayanaSpaced {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hL : NarayanaSpaced d L) :
    greedyBase (genNarayana d) ((L.map (genNarayana d)).sum) = L := by
  induction L with
  | nil => simp
  | cons k tl ih =>
    rw [narayanaSpaced_cons] at hL
    have ha := strictMono_genNarayana hd; have ha0 := genNarayana_zero d
    simp only [List.map_cons, List.sum_cons]
    have hpos : 1 ≤ genNarayana d k + (tl.map (genNarayana d)).sum := by
      have := genNarayana_pos d k; omega
    have hlt_succ : genNarayana d k + (tl.map (genNarayana d)).sum < genNarayana d (k + 1) := by
      by_cases hkd : k < d
      · cases tl with
        | nil => simp [ha (Nat.lt_succ_self k)]
        | cons b _ => have := hL.1 b List.mem_cons_self; omega
      · have hsum_lt := sum_map_genNarayana_lt_of_narayanaSpaced hd hL.2
          (k := k - d) (fun b hb ↦ by have := hL.1 b hb; omega)
        have hrec := genNarayana_add_self hd (k - d + 1)
        rw [show k - d + 1 + d = k + 1 by omega, Nat.add_sub_cancel] at hrec
        omega
    have hidx :
        greatestBaseIdx (genNarayana d) (genNarayana d k + (tl.map (genNarayana d)).sum) = k :=
      (greatestBaseIdx_eq_iff ha ha0 hpos).mpr ⟨Nat.le_add_right _ _, hlt_succ⟩
    rw [greedyBase_of_pos ha ha0 hpos, hidx, Nat.add_sub_cancel_left, ih hL.2]

/-! ### Exact Closed Formula for Generalized Hofstadter Sequences $H_d(n)$ -/

private lemma genNarayanaShift_add_self {d : ℕ} (hd : 1 ≤ d) {x : ℕ} (hx : 1 ≤ x) :
    genNarayanaShift d (x + d) = genNarayanaShift d (x + d - 1) + genNarayanaShift d x := by
  have hx1 : x + d = (x - 1 + d) + 1 := by omega
  have hx2 : x + d - 1 = (x - 1 + d - 1) + 1 := by omega
  have hx3 : x = (x - 1) + 1 := by omega
  conv_lhs => rw [hx1, genNarayanaShift_succ]
  conv_rhs => rw [hx2, hx3, genNarayanaShift_succ, genNarayanaShift_succ]
  exact genNarayana_add_self hd (x - 1)

private lemma replacementSeq_add_genNarayana {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hL : NarayanaSpaced d L) {x : ℕ} (hx : 1 ≤ x) (hLx : ∀ i ∈ L, x + d - 1 ≤ i) :
    replacementSeqNat (genNarayana d) (genNarayanaShift d)
        ((L.map (genNarayana d)).sum + genNarayana d x) =
      (L.map (genNarayanaShift d)).sum + genNarayanaShift d x := by
  induction L using List.reverseRecOn generalizing x with
  | nil =>
    have hg := greedyBase_genNarayana_eq_of_narayanaSpaced hd
      (narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩ : NarayanaSpaced d [x])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hg
    simp [replacementSeqNat_def, hg]
  | append_singleton L' last ih =>
    rw [narayanaSpaced_append_iff] at hL
    have hlast : x + d - 1 ≤ last := hLx last (by simp)
    by_cases hsp_step : x + d ≤ last
    · have hsp : NarayanaSpaced d ((L' ++ [last]) ++ [x]) := by
        rw [narayanaSpaced_append_iff]
        refine ⟨narayanaSpaced_append_iff.mpr hL,
          narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩, fun i hi j hj ↦ ?_⟩
        rw [List.mem_singleton] at hj; subst hj
        rcases List.mem_append.mp hi with hi' | hi'
        · have := hL.2.2 i hi' last (by simp); omega
        · rw [List.mem_singleton] at hi'; subst hi'; exact hsp_step
      have hg := greedyBase_genNarayana_eq_of_narayanaSpaced hd hsp
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero] at hg ⊢
      rw [replacementSeqNat_def, hg]
      simp [add_assoc]
    · have hlast_eq : last = x + d - 1 := by omega
      have ha_carry : genNarayana d last + genNarayana d x = genNarayana d (x + d) := by
        rw [hlast_eq, ← genNarayana_add_self hd x]
      have hb_carry : genNarayanaShift d last + genNarayanaShift d x =
          genNarayanaShift d (x + d) := by
        rw [hlast_eq, ← genNarayanaShift_add_self hd hx]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, add_assoc, ha_carry, hb_carry]
      exact ih hL.1 (by omega) fun i hi ↦ by have := hL.2.2 i hi last (by simp); omega

private lemma narayanaSpaced_map_sub {d r : ℕ} {L : List ℕ} (hL : NarayanaSpaced d L)
    (hLr : ∀ i ∈ L, r ≤ i) : NarayanaSpaced d (L.map (fun i ↦ i - r)) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [narayanaSpaced_cons] at hL
    simp only [List.map_cons, narayanaSpaced_cons, List.mem_map]
    refine ⟨?_, ih hL.2 fun i hi ↦ hLr i (List.mem_cons_of_mem _ hi)⟩
    rintro _ ⟨b, hb, rfl⟩
    have := hL.1 b hb
    have ha := hLr a List.mem_cons_self
    have hb_ge := hLr b (List.mem_cons_of_mem _ hb)
    omega

private lemma iterate_replacementSeq_shift_hi {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hL : NarayanaSpaced d L) {k r : ℕ} (hrk : r ≤ k) (hLk : ∀ i ∈ L, k + d ≤ i) :
    (replacementSeqNat (genNarayana d) (genNarayanaShift d))^[r]
        ((L.map (genNarayana d)).sum + genNarayana d k) =
      ((L.map (fun i ↦ i - r)).map (genNarayana d)).sum + genNarayana d (k - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsp : NarayanaSpaced d (L.map (fun i ↦ i - r) ++ [k - r]) := by
      rw [narayanaSpaced_append_iff]
      refine ⟨narayanaSpaced_map_sub hL fun i hi ↦ by have := hLk i hi; omega,
        narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩, fun i hi j hj ↦ ?_⟩
      rw [List.mem_singleton] at hj; subst hj
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
      have := hLk i₀ hi₀; omega
    have hg := greedyBase_genNarayana_eq_of_narayanaSpaced hd hsp
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hg ⊢
    rw [replacementSeqNat_def, hg]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    · congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have := hLk i hi
      simp [show i - r = (i - (r + 1)) + 1 by omega]
    · rw [show k - r = (k - (r + 1)) + 1 by omega, genNarayanaShift_succ]

private lemma replacementSeq_shift_add_one_step {d : ℕ} (hd : 1 ≤ d) :
    ∀ (L : List ℕ), NarayanaSpaced d L → (∀ i ∈ L, d ≤ i) →
      ∀ (u : ℕ), u < d →
        replacementSeqNat (genNarayana d) (genNarayanaShift d)
            (((L.map (fun i ↦ i - u)).map (genNarayana d)).sum + 1) =
          ((L.map (fun i ↦ i - (u + 1))).map (genNarayana d)).sum + 1 := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ u _
    have hg := greedyBase_genNarayana_eq_of_narayanaSpaced hd
      (narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩ : NarayanaSpaced d [0])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      genNarayana_zero] at hg
    simp [replacementSeqNat_def, hg]
  | append_singleton L₀ i _ =>
    intro hsp hLd u hu
    rw [narayanaSpaced_append_iff] at hsp
    have hi_ge : d ≤ i := hLd i (by simp)
    have hL₀_ge : ∀ x ∈ L₀, i + d ≤ x := fun x hx ↦ hsp.2.2 x hx i (by simp)
    set j := i - u
    have hj_pos : 1 ≤ j := by omega
    have hL₀_shift_sub :
        (L₀.map (fun x ↦ x - u)).map (genNarayanaShift d) =
          (L₀.map (fun x ↦ x - (u + 1))).map (genNarayana d) := by
      simp only [List.map_map]
      refine List.map_congr_left fun x hx ↦ ?_
      have hx_ge := hL₀_ge x hx
      dsimp only [Function.comp_def]
      rw [show x - u = (x - (u + 1)) + 1 by omega, genNarayanaShift_succ]
    by_cases hjd : d ≤ j
    · have hsp_tot : NarayanaSpaced d ((L₀.map (fun x ↦ x - u) ++ [j]) ++ [0]) := by
        rw [narayanaSpaced_append_iff]
        refine ⟨narayanaSpaced_append_iff.mpr
            ⟨narayanaSpaced_map_sub hsp.1 (fun x hx ↦ by have := hL₀_ge x hx; omega),
              narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩, fun y hy z hz ↦ ?_⟩,
          narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩, fun y hy z hz ↦ ?_⟩
        · rw [List.mem_singleton] at hz; subst hz
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := hL₀_ge x hx; omega
        · rw [List.mem_singleton] at hz; subst hz
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
          rcases hy with ⟨x, hx, rfl⟩ | rfl
          · have := hL₀_ge x hx; omega
          · omega
      have hg := greedyBase_genNarayana_eq_of_narayanaSpaced hd hsp_tot
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, genNarayana_zero] at hg ⊢
      rw [replacementSeqNat_def, hg]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, genNarayanaShift_zero]
      have hL₀_sum : ((L₀.map (fun x ↦ x - u)).map (genNarayanaShift d)).sum =
          ((L₀.map (fun x ↦ x - (u + 1))).map (genNarayana d)).sum :=
        congrArg List.sum hL₀_shift_sub
      simp only [List.map_map] at hL₀_sum
      rw [hL₀_sum, show j = (i - (u + 1)) + 1 by omega, genNarayanaShift_succ]
    · have hj_lt : j < d := by omega
      have haj1 : genNarayana d j + 1 = genNarayana d (j + 1) := by
        rw [genNarayana_of_lt hj_lt]
        by_cases hj1_lt : j + 1 < d
        · rw [genNarayana_of_lt hj1_lt]
        · have hj1_eq : j + 1 = 0 + d := by omega
          rw [hj1_eq, genNarayana_add_self hd 0, show 0 + d - 1 = d - 1 by omega,
            genNarayana_of_lt (by omega), genNarayana_zero]
          omega
      have haj_sub : genNarayana d (i - (u + 1)) + 1 = genNarayana d j := by
        have hi1_lt : i - (u + 1) < d := by omega
        rw [genNarayana_of_lt hi1_lt, genNarayana_of_lt hj_lt]
        omega
      have hsp_L₀u : NarayanaSpaced d (L₀.map (fun x ↦ x - u)) :=
        narayanaSpaced_map_sub hsp.1 (fun x hx ↦ by have := hL₀_ge x hx; omega)
      have hadd := replacementSeq_add_genNarayana hd hsp_L₀u (x := j + 1) (by omega)
        (fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := hL₀_ge x hx; omega)
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero]
      rw [add_assoc, haj1, hadd]
      have hL₀_sum : ((L₀.map (fun x ↦ x - u)).map (genNarayanaShift d)).sum =
          ((L₀.map (fun x ↦ x - (u + 1))).map (genNarayana d)).sum :=
        congrArg List.sum hL₀_shift_sub
      rw [hL₀_sum, show j + 1 = j + 1 by rfl, genNarayanaShift_succ, ← haj_sub]
      ring

private lemma iterate_replacementSeq_shift_zero {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hL : NarayanaSpaced d L) {s t : ℕ} (hst : s + t ≤ d) (hLs : ∀ i ∈ L, s + d ≤ i) :
    (replacementSeqNat (genNarayana d) (genNarayanaShift d))^[t]
        (((L.map (fun i ↦ i - s)).map (genNarayana d)).sum + 1) =
      ((L.map (fun i ↦ i - (s + t))).map (genNarayana d)).sum + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hstep := replacementSeq_shift_add_one_step hd (L.map (fun i ↦ i - s))
      (narayanaSpaced_map_sub hL (fun i hi ↦ by have := hLs i hi; omega))
      (fun y hy ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        have := hLs i hi; omega)
      t (by omega)
    have hL1 : (L.map (fun i ↦ i - (s + t))).map (genNarayana d) =
        ((L.map (fun i ↦ i - s)).map (fun i ↦ i - t)).map (genNarayana d) := by
      simp only [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_def]; congr 1; omega
    have hL2 : ((L.map (fun i ↦ i - s)).map (fun i ↦ i - (t + 1))).map (genNarayana d) =
        (L.map (fun i ↦ i - (s + (t + 1)))).map (genNarayana d) := by
      simp only [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_def]; congr 1; omega
    rw [hL1, hstep, hL2]

private lemma sum_shift_add_sub_eq {d : ℕ} (hd : 1 ≤ d) {L : List ℕ}
    (hLd : ∀ i ∈ L, d ≤ i) :
    (L.map (genNarayanaShift d)).sum + ((L.map (fun i ↦ i - d)).map (genNarayana d)).sum =
      (L.map (genNarayana d)).sum := by
  induction L with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hid : d ≤ i := hLd i List.mem_cons_self
    have hi1 : i = (i - 1) + 1 := by omega
    have hrec := genNarayana_add_self hd (i - d)
    have h1 : i - d + d = i := by omega
    rw [h1] at hrec
    have hih := ih fun j hj ↦ hLd j (List.mem_cons_of_mem _ hj)
    have hsh : genNarayanaShift d i = genNarayana d (i - 1) := by
      conv_lhs => rw [hi1, genNarayanaShift_succ]
    rw [hsh]
    omega

private lemma replacementSeq_genNarayana_rec {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    replacementSeqNat (genNarayana d) (genNarayanaShift d) (m + 2) +
      (replacementSeqNat (genNarayana d) (genNarayanaShift d))^[d] (m + 1) = m + 2 := by
  have ha := strictMono_genNarayana hd; have ha0 := genNarayana_zero d
  set L := greedyBase (genNarayana d) (m + 1)
  have hsumL : (L.map (genNarayana d)).sum = m + 1 := sum_map_greedyBase ha ha0 (m + 1)
  have hspL : NarayanaSpaced d L := narayanaSpaced_greedyBase_genNarayana hd (m + 1)
  rcases List.eq_nil_or_concat L with hnil | ⟨L_hi, k_m, hL_eq⟩
  · simp [hnil] at hsumL
  rw [hL_eq, List.concat_eq_append] at hsumL hspL; clear hL_eq L
  rw [narayanaSpaced_append_iff] at hspL
  have hLk : ∀ i ∈ L_hi, k_m + d ≤ i := fun i hi ↦ hspL.2.2 i hi k_m (by simp)
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero] at hsumL
  have hcancel := sum_shift_add_sub_eq hd fun i hi ↦ by have := hLk i hi; omega
  by_cases hkd : d ≤ k_m
  · have hiter := iterate_replacementSeq_shift_hi hd hspL.1 hkd hLk
    rw [hsumL] at hiter
    have hsp2 : NarayanaSpaced d ((L_hi ++ [k_m]) ++ [0]) := by
      rw [narayanaSpaced_append_iff]
      refine ⟨narayanaSpaced_append_iff.mpr hspL,
        narayanaSpaced_cons.mpr ⟨by simp, narayanaSpaced_nil d⟩, fun i hi j hj ↦ ?_⟩
      rw [List.mem_singleton] at hj; subst hj
      rcases List.mem_append.mp hi with hi' | hi'
      · have := hLk i hi'; omega
      · rw [List.mem_singleton] at hi'; subst hi'; omega
    have hg2 := greedyBase_genNarayana_eq_of_narayanaSpaced hd hsp2
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, genNarayana_zero, hsumL] at hg2
    have hR2 : replacementSeqNat (genNarayana d) (genNarayanaShift d) (m + 2) =
        (L_hi.map (genNarayanaShift d)).sum + genNarayana d (k_m - 1) + 1 := by
      rw [replacementSeqNat_def, hg2]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, genNarayanaShift_zero]
      have hk1 : k_m = (k_m - 1) + 1 := by omega
      conv_lhs => rw [hk1, genNarayanaShift_succ]
    have hrec_k := genNarayana_add_self hd (k_m - d)
    have h1 : k_m - d + d = k_m := by omega
    rw [h1] at hrec_k
    omega
  · push Not at hkd
    have hiter1 := iterate_replacementSeq_shift_hi hd hspL.1 (le_refl k_m) hLk
    rw [hsumL, Nat.sub_self, genNarayana_zero] at hiter1
    have hiter2 := iterate_replacementSeq_shift_zero hd hspL.1 (s := k_m) (t := d - k_m)
      (by omega) hLk
    rw [show k_m + (d - k_m) = d by omega, ← hiter1, ← Function.iterate_add_apply,
      show d - k_m + k_m = d by omega] at hiter2
    have hak1 : genNarayana d k_m + 1 = genNarayana d (k_m + 1) := by
      by_cases hlt' : k_m + 1 < d
      · rw [genNarayana_of_lt hlt', genNarayana_of_lt hkd]
      · rw [show k_m + 1 = 0 + d by omega, genNarayana_add_self hd 0, genNarayana_zero,
          show 0 + d - 1 = k_m by omega]
    have hm2 : m + 2 = (L_hi.map (genNarayana d)).sum + genNarayana d (k_m + 1) := by omega
    have hR2 := replacementSeq_add_genNarayana hd hspL.1 (x := k_m + 1) (by omega)
      fun i hi ↦ by have := hLk i hi; omega
    rw [← hm2, genNarayanaShift_succ] at hR2
    omega

/-- **Closed formula for generalized Hofstadter sequences (Section 3 & Section 8)**: for every
$d \ge 1$ and $n \in \mathbb{N}$, $H_d(n)$ equals the base-replacement sequence obtained by writing
$n$ greedily in the $d$-th generalized Narayana base `genNarayana d` and replacing each term by
its right-shifted counterpart `genNarayanaShift d`. -/
theorem hofstadterSeq_eq_replacementSeq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    hofstadterSeq d n = replacementSeqNat (genNarayana d) (genNarayanaShift d) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · have ha := strictMono_genNarayana hd; have ha0 := genNarayana_zero d
      have hidx : greatestBaseIdx (genNarayana d) 1 = 0 :=
        (greatestBaseIdx_eq_iff ha ha0 le_rfl).mpr
          ⟨by rw [ha0], calc 1 = genNarayana d 0 := ha0.symm
            _ < genNarayana d (0 + 1) := ha (Nat.lt_succ_self 0)⟩
      rw [hofstadterSeq_one, replacementSeqNat_of_pos ha ha0 _ le_rfl, hidx, ha0,
        Nat.sub_self, replacementSeqNat_zero, genNarayanaShift_zero]
    · rw [hofstadterSeq_succ_succ]
      have hstep : ∀ r ≤ d, (hofstadterSeq d)^[r] (m + 1) =
          (replacementSeqNat (genNarayana d) (genNarayanaShift d))^[r] (m + 1) := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr (by omega)]
          have hle : (replacementSeqNat (genNarayana d) (genNarayanaShift d))^[r] (m + 1) ≤
              m + 1 := by
            rw [← ihr (by omega)]; exact hofstadterSeq_iterate_le d r (m + 1)
          exact ih _ (by omega)
      rw [hstep d le_rfl]
      have hrec := replacementSeq_genNarayana_rec hd m
      rw [show m + 1 + 1 = m + 2 by omega]
      omega

/-- **Closed formula for Hofstadter's $H$ sequence (Section 3)**: for every $n \in \mathbb{N}$,
$H(n)$ equals the base-replacement sequence obtained by writing $n$ greedily in Narayana's
sequence `narayana` and replacing each term by `genNarayanaShift 3`. -/
theorem hofstadterH_eq_replacementSeq (n : ℕ) :
    hofstadterH n = replacementSeqNat narayana (genNarayanaShift 3) n :=
  hofstadterSeq_eq_replacementSeq (d := 3) (by omega) n

/-! ### Real Roots `genNarayanaRoot` and `narayanaRoot` -/

/-- Existence and uniqueness of the real root $\alpha \in (0, 1)$ of $x^d + x = 1$ for $d \ge 1$. -/
lemma existsUnique_genNarayanaRoot {d : ℕ} (hd : 1 ≤ d) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ^ d + x = 1 := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ d + x) := by continuity
  have h0 : (0 : ℝ) ^ d + 0 < 1 := by rw [zero_pow (by omega)]; norm_num
  have h1 : (1 : ℝ) < (1 : ℝ) ^ d + 1 := by norm_num
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨h0, h1⟩
  refine ⟨x, ⟨hx, hxeq⟩, fun y ⟨hy, hyeq⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have := pow_lt_pow_left₀ hlt hy.1.le (by omega : d ≠ 0); linarith
  · rfl
  · have := pow_lt_pow_left₀ hgt hx.1.le (by omega : d ≠ 0); linarith

/-- For $d \ge 1$, `genNarayanaRoot d` is the unique real number $\alpha \in (0, 1)$ satisfying
$\alpha^d + \alpha = 1$ (defaulting to `0` at $d = 0$). -/
noncomputable def genNarayanaRoot (d : ℕ) : ℝ := by
  classical
  exact if hd : 1 ≤ d then (existsUnique_genNarayanaRoot hd).choose else 0

lemma genNarayanaRoot_pos {d : ℕ} (hd : 1 ≤ d) : 0 < genNarayanaRoot d := by
  classical
  dsimp [genNarayanaRoot]; split_ifs
  exact (existsUnique_genNarayanaRoot hd).choose_spec.1.1.1

lemma genNarayanaRoot_lt_one {d : ℕ} (hd : 1 ≤ d) : genNarayanaRoot d < 1 := by
  classical
  dsimp [genNarayanaRoot]; split_ifs
  exact (existsUnique_genNarayanaRoot hd).choose_spec.1.1.2

lemma genNarayanaRoot_spec {d : ℕ} (hd : 1 ≤ d) :
    (genNarayanaRoot d) ^ d + genNarayanaRoot d = 1 := by
  classical
  dsimp [genNarayanaRoot]; split_ifs
  exact (existsUnique_genNarayanaRoot hd).choose_spec.1.2

lemma genNarayanaRoot_eq_of_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hxeq : x ^ d + x = 1) : genNarayanaRoot d = x := by
  classical
  dsimp [genNarayanaRoot]; split_ifs
  exact ((existsUnique_genNarayanaRoot hd).choose_spec.2 x ⟨⟨hx0, hx1⟩, hxeq⟩).symm

/-- The unique real root $\alpha \in (0, 1)$ of $x^3 + x = 1$ governing Hofstadter's $H$
sequence. -/
noncomputable def narayanaRoot : ℝ :=
  genNarayanaRoot 3

lemma narayanaRoot_def : narayanaRoot = genNarayanaRoot 3 := rfl

lemma narayanaRoot_pos : 0 < narayanaRoot :=
  genNarayanaRoot_pos (by omega)

lemma narayanaRoot_lt_one : narayanaRoot < 1 :=
  genNarayanaRoot_lt_one (by omega)

lemma narayanaRoot_spec : narayanaRoot ^ 3 + narayanaRoot = 1 :=
  genNarayanaRoot_spec (by omega)

/-- The real root `narayanaRoot` of $x^3 + x = 1$ is irrational. -/
theorem irrational_narayanaRoot : Irrational narayanaRoot := by
  rintro ⟨q, hq⟩
  have hq_eq : q ^ 3 + q = 1 := by
    apply Rat.cast_injective (α := ℝ); push_cast; rw [hq]; exact narayanaRoot_spec
  have hnum_eq : q.num ^ 3 + q.num * (q.den : ℤ) ^ 2 = (q.den : ℤ) ^ 3 := by
    have h1 := congrArg (fun r : ℚ ↦ r * (q.den : ℚ) ^ 3) hq_eq
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hq_lhs : (q ^ 3 + q) * (q.den : ℚ) ^ 3 =
        (q * (q.den : ℚ)) ^ 3 + (q * (q.den : ℚ)) * (q.den : ℚ) ^ 2 := by ring
    rw [hq_lhs, hq_mul, one_mul] at h1
    exact_mod_cast h1
  have hdvd_cube : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨(q.den : ℤ) ^ 2 - q.num * (q.den : ℤ), by linear_combination hnum_eq⟩
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    rw [← Int.natAbs_pow]; exact Int.natCast_dvd.mp hdvd_cube
  have hden_one : q.den = 1 :=
    Nat.eq_one_of_dvd_one
      ((q.reduced.symm.pow_right 3).dvd_of_dvd_mul_right (by simpa using hdvd_nat))
  have hz_eq : q.num ^ 3 + q.num = 1 := by simpa [hden_one] using hnum_eq
  rcases le_or_gt q.num 0 with hle | hgt
  · nlinarith [sq_nonneg q.num]
  · have : 1 ≤ q.num := by omega
    nlinarith [sq_nonneg q.num]

/-! ### Lemma 3.1: Exponential Decay of $\|\beta h_k\|$ on $\mathbb{Z}[\alpha]$ -/

private noncomputable def narayanaShiftErr (k : ℕ) : ℝ :=
  narayanaRoot * (narayana (k + 1) : ℝ) - (narayana k : ℝ)

private lemma narayanaShiftErr_rec (k : ℕ) :
    narayanaShiftErr (k + 2) + narayanaRoot ^ 2 * narayanaShiftErr (k + 1) +
      narayanaRoot * narayanaShiftErr k = 0 := by
  have hrec : (narayana (k + 3) : ℝ) = (narayana (k + 2) : ℝ) + (narayana k : ℝ) := by
    exact_mod_cast narayana_add_three k
  dsimp [narayanaShiftErr]; rw [hrec]
  linear_combination (narayana (k + 2) : ℝ) * narayanaRoot_spec

private noncomputable def narayanaLyapunov (x y : ℝ) : ℝ :=
  x ^ 2 + narayanaRoot ^ 2 * x * y + narayanaRoot * y ^ 2

private lemma narayanaLyapunov_step (k : ℕ) :
    narayanaLyapunov (narayanaShiftErr (k + 2)) (narayanaShiftErr (k + 1)) =
      narayanaRoot * narayanaLyapunov (narayanaShiftErr (k + 1)) (narayanaShiftErr k) := by
  have h1 : narayanaShiftErr (k + 2) =
      -narayanaRoot ^ 2 * narayanaShiftErr (k + 1) - narayanaRoot * narayanaShiftErr k := by
    linarith [narayanaShiftErr_rec k]
  dsimp [narayanaLyapunov]; rw [h1]; ring

private lemma narayanaLyapunov_ge_half_mul_sq (x y : ℝ) :
    (narayanaRoot / 2) * y ^ 2 ≤ narayanaLyapunov x y := by
  have hα0 := narayanaRoot_pos; have hα1 := narayanaRoot_lt_one; have hspec := narayanaRoot_spec
  have hsq : 0 ≤ (x + (narayanaRoot ^ 2 / 2) * y) ^ 2 := sq_nonneg _
  have h4 : narayanaRoot ^ 4 = narayanaRoot - narayanaRoot ^ 2 := by
    linear_combination narayanaRoot * hspec
  have hcoeff : narayanaRoot / 2 ≤ narayanaRoot - narayanaRoot ^ 4 / 4 := by nlinarith
  have hid : narayanaLyapunov x y =
      (x + (narayanaRoot ^ 2 / 2) * y) ^ 2 + (narayanaRoot - narayanaRoot ^ 4 / 4) * y ^ 2 := by
    dsimp [narayanaLyapunov]; ring
  nlinarith [sq_nonneg y]

private lemma abs_narayanaShiftErr_le_geom :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |narayanaShiftErr k| ≤ C * (Real.sqrt narayanaRoot) ^ k := by
  have hα0 := narayanaRoot_pos
  set Q₀ := narayanaLyapunov (narayanaShiftErr 1) (narayanaShiftErr 0)
  have hQ₀_nn : 0 ≤ Q₀ :=
    le_trans (mul_nonneg (by positivity) (sq_nonneg _)) (narayanaLyapunov_ge_half_mul_sq _ _)
  have hQ_eq : ∀ k : ℕ,
      narayanaLyapunov (narayanaShiftErr (k + 1)) (narayanaShiftErr k) = narayanaRoot ^ k * Q₀ := by
    intro k; induction k with
    | zero => simp [Q₀]
    | succ k ih => rw [narayanaLyapunov_step k, ih, pow_succ']; ring
  set C : ℝ := Real.sqrt ((2 / narayanaRoot) * Q₀)
  refine ⟨C, Real.sqrt_nonneg _, fun k ↦ ?_⟩
  have hsq_le : narayanaShiftErr k ^ 2 ≤ ((2 / narayanaRoot) * Q₀) * narayanaRoot ^ k := by
    have h1 := narayanaLyapunov_ge_half_mul_sq (narayanaShiftErr (k + 1)) (narayanaShiftErr k)
    rw [hQ_eq k] at h1
    have hdiv : narayanaShiftErr k ^ 2 ≤ (2 / narayanaRoot) * (narayanaRoot ^ k * Q₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα0]; linarith
    linarith
  have hsq_rhs : ((2 / narayanaRoot) * Q₀) * narayanaRoot ^ k =
      (C * (Real.sqrt narayanaRoot) ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hα0.le]
  rw [← sq_abs, hsq_rhs] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_le

private lemma distInt_zsmul_le (c : ℤ) (x : ℝ) :
    Real.distInt ((c : ℝ) * x) ≤ |(c : ℝ)| * Real.distInt x := by
  calc Real.distInt ((c : ℝ) * x)
      ≤ |(c : ℝ) * x - ((c * round x : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(c : ℝ)| * |x - (round x : ℝ)| := by push_cast; rw [← mul_sub, abs_mul]
    _ = |(c : ℝ)| * Real.distInt x := by rw [← Real.distInt_def]

private lemma exp_decay_distInt_narayana_pow (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Real.distInt (narayanaRoot ^ m * (narayana k : ℝ)) ≤ C * (Real.sqrt narayanaRoot) ^ k := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun k ↦ by simp⟩
  | succ m ih =>
    obtain ⟨C_m, hC_m_nn, hC_m⟩ := ih
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := abs_narayanaShiftErr_le_geom
    set r : ℝ := Real.sqrt narayanaRoot
    have hr_pos : 0 < r := Real.sqrt_pos.mpr narayanaRoot_pos
    refine ⟨max (1 / 2) ((C_m + narayanaRoot ^ m * C₀) / r),
      le_trans (by norm_num) (le_max_left _ _), fun k ↦ ?_⟩
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact (Real.distInt_le_half _).trans (le_max_left _ _)
    | succ k =>
      have hsplit : narayanaRoot ^ (m + 1) * (narayana (k + 1) : ℝ) =
          narayanaRoot ^ m * (narayana k : ℝ) + narayanaRoot ^ m * narayanaShiftErr k := by
        dsimp [narayanaShiftErr]; ring
      have herr_le : Real.distInt (narayanaRoot ^ m * narayanaShiftErr k) ≤
          narayanaRoot ^ m * (C₀ * r ^ k) := by
        calc Real.distInt (narayanaRoot ^ m * narayanaShiftErr k)
          _ ≤ |narayanaRoot ^ m * narayanaShiftErr k - ((0 : ℤ) : ℝ)| :=
              Real.distInt_le_abs_sub_int _ 0
          _ = narayanaRoot ^ m * |narayanaShiftErr k| := by
              rw [Int.cast_zero, sub_zero, abs_mul,
                abs_of_nonneg (pow_nonneg narayanaRoot_pos.le m)]
          _ ≤ narayanaRoot ^ m * (C₀ * r ^ k) :=
              mul_le_mul_of_nonneg_left (hC₀ k) (pow_nonneg narayanaRoot_pos.le m)
      have hsum_le : Real.distInt (narayanaRoot ^ (m + 1) * (narayana (k + 1) : ℝ)) ≤
          ((C_m + narayanaRoot ^ m * C₀) / r) * r ^ (k + 1) := by
        rw [hsplit]
        calc Real.distInt (narayanaRoot ^ m * (narayana k : ℝ) +
              narayanaRoot ^ m * narayanaShiftErr k)
          _ ≤ Real.distInt (narayanaRoot ^ m * (narayana k : ℝ)) +
              Real.distInt (narayanaRoot ^ m * narayanaShiftErr k) := Real.distInt_add_le _ _
          _ ≤ C_m * r ^ k + narayanaRoot ^ m * (C₀ * r ^ k) := add_le_add (hC_m k) herr_le
          _ = ((C_m + narayanaRoot ^ m * C₀) / r) * r ^ (k + 1) := by
              rw [pow_succ]; field_simp [hr_pos.ne']
      exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _))

/-- **Lemma 3.1 (base case, exponential decay)**: there exist
$C \ge 0$ and $r \in [0, 1)$ such that $\|\alpha h_k\| \le C r^k$ for all $k \in \mathbb{N}$. -/
theorem exp_decay_distInt_narayana_root :
    ∃ C ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ k : ℕ, Real.distInt (narayanaRoot * (narayana k : ℝ)) ≤ C * r ^ k := by
  obtain ⟨C, hC_nn, hC⟩ := exp_decay_distInt_narayana_pow 1
  have hsqrt_lt : Real.sqrt narayanaRoot < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using narayanaRoot_lt_one)
  refine ⟨C, hC_nn, Real.sqrt narayanaRoot, ⟨Real.sqrt_nonneg _, hsqrt_lt⟩, fun k ↦ ?_⟩
  simpa using hC k

/-- **Lemma 3.1 (exponential decay on $\mathbb{Z}[\alpha]$)**: for every
$\beta \in \mathbb{Z}[\alpha]$, there exist $C \ge 0$ and $r \in [0, 1)$ such that
$\|\beta h_k\| \le C r^k$ for all $k \in \mathbb{N}$. -/
theorem exp_decay_distInt_narayana_of_mem_adjoin {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)) :
    ∃ C ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ k : ℕ, Real.distInt (β * (narayana k : ℝ)) ≤ C * r ^ k := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ
  obtain ⟨p, rfl⟩ := hβ
  have hsqrt_lt : Real.sqrt narayanaRoot < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using narayanaRoot_lt_one)
  have hp : ∀ q : ℤ[X], ∃ C ≥ 0,
      ∀ k : ℕ, Real.distInt (aeval narayanaRoot q * (narayana k : ℝ)) ≤
        C * (Real.sqrt narayanaRoot) ^ k := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih₁
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := ih₂
      refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun k ↦ ?_⟩
      rw [map_add, add_mul]
      exact (Real.distInt_add_le _ _).trans (by
        have hsum := add_le_add (hC₁ k) (hC₂ k)
        rwa [← add_mul] at hsum)
    | monomial m c =>
      obtain ⟨C, hC_nn, hC⟩ := exp_decay_distInt_narayana_pow m
      refine ⟨|(c : ℝ)| * C, mul_nonneg (abs_nonneg _) hC_nn, fun k ↦ ?_⟩
      rw [aeval_monomial, mul_assoc]
      calc Real.distInt ((c : ℝ) * (narayanaRoot ^ m * (narayana k : ℝ)))
        _ ≤ |(c : ℝ)| * Real.distInt (narayanaRoot ^ m * (narayana k : ℝ)) :=
            distInt_zsmul_le c _
        _ ≤ |(c : ℝ)| * (C * (Real.sqrt narayanaRoot) ^ k) :=
            mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _)
        _ = (|(c : ℝ)| * C) * (Real.sqrt narayanaRoot) ^ k := by ring
  obtain ⟨C, hC_nn, hC⟩ := hp p
  exact ⟨C, hC_nn, Real.sqrt narayanaRoot, ⟨Real.sqrt_nonneg _, hsqrt_lt⟩, hC⟩

/-- **Lemma 3.1 (base case)**: the series
$\sum_{k=0}^\infty \|\alpha h_k\|$ converges. -/
theorem summable_distInt_narayana_root :
    Summable (fun k ↦ Real.distInt (narayanaRoot * (narayana k : ℝ))) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hC⟩ := exp_decay_distInt_narayana_root
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _) hC
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

/-- **Lemma 3.1 (base case limit)**: $\|\alpha h_k\| \to 0$ as
$k \to \infty$. -/
theorem tendsto_distInt_narayana_root :
    Tendsto (fun k ↦ Real.distInt (narayanaRoot * (narayana k : ℝ))) atTop (𝓝 0) :=
  summable_distInt_narayana_root.tendsto_atTop_zero

/-- **Lemma 3.1**: for every $\beta \in \mathbb{Z}[\alpha]$, the series
$\sum_{k=0}^\infty \|\beta h_k\|$ converges. -/
theorem summable_distInt_narayana_of_mem_adjoin {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)) :
    Summable (fun k ↦ Real.distInt (β * (narayana k : ℝ))) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hC⟩ := exp_decay_distInt_narayana_of_mem_adjoin hβ
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _) hC
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

/-- **Lemma 3.1 limit**: for every $\beta \in \mathbb{Z}[\alpha]$,
$\|\beta h_k\| \to 0$ as $k \to \infty$. -/
theorem tendsto_distInt_narayana_of_mem_adjoin {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)) :
    Tendsto (fun k ↦ Real.distInt (β * (narayana k : ℝ))) atTop (𝓝 0) :=
  (summable_distInt_narayana_of_mem_adjoin hβ).tendsto_atTop_zero

/-- Bounded linear deviation $|H(n) - \alpha n| \le C$ for Hofstadter's $H$ sequence (used in
Section 6). -/
theorem hofstadterH_sub_narayanaRoot_mul_bounded :
    ∃ C : ℝ, ∀ n : ℕ, |(hofstadterH n : ℝ) - narayanaRoot * (n : ℝ)| ≤ C := by
  obtain ⟨C₀, _, hC⟩ := abs_narayanaShiftErr_le_geom
  have hsqrt_lt : Real.sqrt narayanaRoot < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using narayanaRoot_lt_one)
  have hsum_err : Summable (fun k ↦ |narayanaShiftErr k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hC
      ((summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsqrt_lt).mul_left C₀)
  refine ⟨|1 - narayanaRoot| + ∑' k : ℕ, |narayanaShiftErr k|, fun n ↦ ?_⟩
  set L := greedyBase narayana n
  have hHn : (hofstadterH n : ℝ) = (L.map (fun i ↦ (genNarayanaShift 3 i : ℝ))).sum := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (hofstadterH_eq_replacementSeq n)
    rw [replacementSeqNat_def] at h1; simpa [L, Function.comp_def] using h1
  have hn_eq : (n : ℝ) = (L.map (fun i ↦ (narayana i : ℝ))).sum := by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (sum_map_greedyBase (strictMono_genNarayana (by omega))
      (genNarayana_zero 3) n)
    have hnar_fn : narayana = genNarayana 3 := funext narayana_def
    rw [← hnar_fn] at h1
    push_cast at h1
    simpa [L, Function.comp_def] using h1.symm
  have hnodup : L.Nodup :=
    narayanaSpaced_nodup (by omega) (narayanaSpaced_greedyBase_genNarayana (by omega) n)
  let term : ℕ → ℝ := fun i ↦ (genNarayanaShift 3 i : ℝ) - narayanaRoot * (narayana i : ℝ)
  have hdiff_list : ∀ M : List ℕ,
      (M.map (fun i ↦ (genNarayanaShift 3 i : ℝ))).sum -
        narayanaRoot * (M.map (fun i ↦ (narayana i : ℝ))).sum = (M.map term).sum := by
    intro M; induction M with
    | nil => simp
    | cons x tl ih => simp only [List.map_cons, List.sum_cons, term]; linarith
  have hfin : |(L.map term).sum| ≤ ∑ i ∈ L.toFinset, |term i| := by
    rw [← List.sum_toFinset _ hnodup]; exact Finset.abs_sum_le_sum_abs _ _
  have hterm_bound : ∀ i : ℕ, |term i| ≤
      (if i = 0 then |1 - narayanaRoot| else 0) +
        (if 1 ≤ i then |narayanaShiftErr (i - 1)| else 0) := by
    intro i; cases i with
    | zero => simp [term]
    | succ k =>
      have : term (k + 1) = -narayanaShiftErr k := by
        dsimp [term, narayanaShiftErr]
        simp only [narayana_def]
        ring
      simp [this]
  rw [hHn, hn_eq, hdiff_list L]
  refine le_trans hfin (le_trans (Finset.sum_le_sum fun i _ ↦ hterm_bound i) ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · by_cases h0 : 0 ∈ L.toFinset
    · rw [← Finset.add_sum_erase _ _ h0]; simp
    · rw [Finset.sum_eq_zero]; · exact abs_nonneg _
      · intro i hi; simp [show i ≠ 0 from fun h ↦ h0 (h ▸ hi)]
  · set S := (L.toFinset.filter (fun i ↦ 1 ≤ i)).image (fun i ↦ i - 1)
    have hle_S : (∑ i ∈ L.toFinset, if 1 ≤ i then |narayanaShiftErr (i - 1)| else 0) ≤
        ∑ k ∈ S, |narayanaShiftErr k| := by
      rw [← Finset.sum_filter, Finset.sum_image]
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      omega
    exact le_trans hle_S (hsum_err.sum_le_tsum S fun _ _ ↦ abs_nonneg _)

/-! ### Lemma 3.2: Converse Characterization $\beta \in \mathbb{Z}[\alpha]$ -/

private lemma int_eq_zero_of_abs_lt_half {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z ∧ z < 1 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z), by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
  omega

private lemma mem_adjoin_rat_of_tendsto_distInt_narayana {β : ℝ}
    (hβ : Tendsto (fun k ↦ Real.distInt (β * (narayana k : ℝ))) atTop (𝓝 0)) :
    β ∈ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ) := by
  set α := narayanaRoot
  set b : ℕ → ℤ := fun k ↦ round (β * (narayana k : ℝ))
  set ε : ℕ → ℝ := fun k ↦ β * (narayana k : ℝ) - (b k : ℝ)
  have hε_lim : Tendsto (fun k ↦ |ε k|) atTop (𝓝 0) := by
    simpa [ε, Real.distInt_def] using hβ
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hε_lim) (1 / 8) (by norm_num)
  have hε_small : ∀ k, N₀ ≤ k → |ε k| < 1 / 8 := fun k hk ↦ by
    have h1 := hN₀ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h1
  have hb_rec : ∀ k, N₀ ≤ k → b (k + 3) = b (k + 2) + b k := fun k hk ↦ by
    refine sub_eq_zero.mp (int_eq_zero_of_abs_lt_half ?_)
    have hrec_h : (narayana (k + 3) : ℝ) = (narayana (k + 2) : ℝ) + (narayana k : ℝ) := by
      exact_mod_cast narayana_add_three k
    have hcast : ((b (k + 3) - (b (k + 2) + b k) : ℤ) : ℝ) =
        ε (k + 2) + ε k - ε (k + 3) := by
      dsimp [ε]; push_cast; rw [hrec_h]; ring
    rw [hcast]
    have h1 := hε_small (k + 3) (by omega); have h2 := hε_small (k + 2) (by omega)
    have h3 := hε_small k hk
    calc |ε (k + 2) + ε k - ε (k + 3)|
      _ ≤ |ε (k + 2) + ε k| + |ε (k + 3)| := abs_sub _ _
      _ ≤ |ε (k + 2)| + |ε k| + |ε (k + 3)| := by linarith [abs_add_le (ε (k + 2)) (ε k)]
      _ < 1 / 2 := by linarith
  let z : ℕ → ℝ := fun k ↦ (b (k + 2) : ℝ) + α ^ 2 * (b (k + 1) : ℝ) + α * (b k : ℝ)
  let zh : ℕ → ℝ := fun k ↦
    (narayana (k + 2) : ℝ) + α ^ 2 * (narayana (k + 1) : ℝ) + α * (narayana k : ℝ)
  have hz_step : ∀ k, N₀ ≤ k → α * z (k + 1) = z k := fun k hk ↦ by
    have hb3 : (b (k + 3) : ℝ) = (b (k + 2) : ℝ) + (b k : ℝ) := by exact_mod_cast hb_rec k hk
    dsimp [z]; rw [hb3]; linear_combination (b (k + 2) : ℝ) * narayanaRoot_spec
  have hzh_step : ∀ k : ℕ, α * zh (k + 1) = zh k := fun k ↦ by
    have hh3 : (narayana (k + 3) : ℝ) = (narayana (k + 2) : ℝ) + (narayana k : ℝ) := by
      exact_mod_cast narayana_add_three k
    dsimp [zh]; rw [hh3]; linear_combination (narayana (k + 2) : ℝ) * narayanaRoot_spec
  have hzh_pos : ∀ k : ℕ, 0 < zh k := fun k ↦ by
    dsimp [zh]
    have := narayanaRoot_pos
    have : (0 : ℝ) < (narayana (k + 2) : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 (k + 2))
    positivity
  have hratio_const : ∀ m : ℕ, z (N₀ + m) / zh (N₀ + m) = z N₀ / zh N₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hidx : N₀ + (m + 1) = (N₀ + m) + 1 := by omega
      rw [hidx, ← mul_div_mul_left (z (N₀ + m + 1)) (zh (N₀ + m + 1)) narayanaRoot_pos.ne',
        hz_step (N₀ + m) (by omega), hzh_step (N₀ + m), ih]
  have hh_atTop : Tendsto (fun k : ℕ ↦ (narayana k : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; obtain ⟨K, hK⟩ := exists_nat_ge B
    refine ⟨K, fun k hk ↦ le_trans hK (Nat.cast_le.mpr (le_trans hk ?_))⟩
    have hle := (strictMono_genNarayana (by omega : 1 ≤ 3)).id_le k
    rwa [narayana_def]
  have hb_div_h : Tendsto (fun k : ℕ ↦ (b k : ℝ) / (narayana k : ℝ)) atTop (𝓝 β) := by
    have hdiff : Tendsto (fun k ↦ (b k : ℝ) / (narayana k : ℝ) - β) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hh_atTop)
      have hhpos : (0 : ℝ) < (narayana k : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 k)
      rw [Real.norm_eq_abs, show (b k : ℝ) / (narayana k : ℝ) - β =
        -(ε k) / (narayana k : ℝ) by dsimp [ε]; field_simp [hhpos.ne']; ring,
        abs_div, abs_neg, abs_of_pos hhpos]
      exact div_le_div_of_nonneg_right
        (by simpa [ε, Real.distInt_def] using Real.distInt_le_half (β * (narayana k : ℝ))) hhpos.le
    simpa using hdiff.add (tendsto_const_nhds (x := β))
  obtain ⟨C₀, _, hC⟩ := abs_narayanaShiftErr_le_geom
  have herr_lim : Tendsto narayanaShiftErr atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hC k)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
        ((Real.sqrt_lt' zero_lt_one).mpr (by simpa [α] using narayanaRoot_lt_one))).const_mul C₀)
  have hh_step_div : Tendsto (fun k : ℕ ↦ (narayana (k + 1) : ℝ) / (narayana k : ℝ))
      atTop (𝓝 α⁻¹) := by
    have hdiff : Tendsto (fun k : ℕ ↦ (narayana (k + 1) : ℝ) / (narayana k : ℝ) - α⁻¹)
        atTop (𝓝 0) := by
      have h1 := (herr_lim.div_atTop hh_atTop).const_mul α⁻¹; rw [mul_zero] at h1
      refine Tendsto.congr (fun k ↦ ?_) h1
      have hhpos : (0 : ℝ) < (narayana k : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 k)
      dsimp [narayanaShiftErr, α]; field_simp [narayanaRoot_pos.ne', hhpos.ne']
    simpa using hdiff.add (tendsto_const_nhds (x := α⁻¹))
  have hh_step2_div : Tendsto (fun k : ℕ ↦ (narayana (k + 2) : ℝ) / (narayana k : ℝ))
      atTop (𝓝 (α⁻¹ * α⁻¹)) := by
    refine Tendsto.congr (fun k ↦ ?_)
      (((tendsto_add_atTop_iff_nat 1).mpr hh_step_div).mul hh_step_div)
    have hh1pos : (0 : ℝ) < (narayana (k + 1) : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 (k + 1))
    field_simp [hh1pos.ne']
  have hzh_div_h : Tendsto (fun k : ℕ ↦ zh k / (narayana k : ℝ)) atTop
      (𝓝 (α⁻¹ * α⁻¹ + α ^ 2 * α⁻¹ + α)) := by
    have heq : (fun k : ℕ ↦ zh k / (narayana k : ℝ)) =
        fun k ↦ (narayana (k + 2) : ℝ) / (narayana k : ℝ) +
          α ^ 2 * ((narayana (k + 1) : ℝ) / (narayana k : ℝ)) + α := by
      ext k; have hhpos : (0 : ℝ) < (narayana k : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 k)
      dsimp [zh]; field_simp [hhpos.ne']
    rw [heq]; exact (hh_step2_div.add (hh_step_div.const_mul (α ^ 2))).add tendsto_const_nhds
  have hz_div_h : Tendsto (fun k : ℕ ↦ z k / (narayana k : ℝ)) atTop
      (𝓝 (β * (α⁻¹ * α⁻¹ + α ^ 2 * α⁻¹ + α))) := by
    have heq : (fun k : ℕ ↦ z k / (narayana k : ℝ)) =
        fun k ↦ ((b (k + 2) : ℝ) / (narayana (k + 2) : ℝ)) *
            ((narayana (k + 2) : ℝ) / (narayana k : ℝ)) +
          α ^ 2 * (((b (k + 1) : ℝ) / (narayana (k + 1) : ℝ)) *
            ((narayana (k + 1) : ℝ) / (narayana k : ℝ))) +
          α * ((b k : ℝ) / (narayana k : ℝ)) := by
      ext k
      have hh0 : (0 : ℝ) < (narayana k : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 k)
      have hh1 : (0 : ℝ) < (narayana (k + 1) : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 (k + 1))
      have hh2 : (0 : ℝ) < (narayana (k + 2) : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 (k + 2))
      dsimp [z]; field_simp [hh0.ne', hh1.ne', hh2.ne']
    rw [heq]
    have hlim := (((tendsto_add_atTop_iff_nat 2).mpr hb_div_h).mul hh_step2_div).add
      ((((tendsto_add_atTop_iff_nat 1).mpr hb_div_h).mul hh_step_div).const_mul (α ^ 2)) |>.add
      (hb_div_h.const_mul α)
    have hlim_eq : β * (α⁻¹ * α⁻¹) + α ^ 2 * (β * α⁻¹) + α * β =
        β * (α⁻¹ * α⁻¹ + α ^ 2 * α⁻¹ + α) := by ring
    rwa [hlim_eq] at hlim
  have hdenom_pos : 0 < α⁻¹ * α⁻¹ + α ^ 2 * α⁻¹ + α := by have := narayanaRoot_pos; positivity
  have hz_div_zh : Tendsto (fun k : ℕ ↦ z k / zh k) atTop (𝓝 β) := by
    have heq : (fun k : ℕ ↦ z k / zh k) =
        fun k ↦ (z k / (narayana k : ℝ)) / (zh k / (narayana k : ℝ)) := by
      ext k; have hhpos : (0 : ℝ) < (narayana k : ℝ) := Nat.cast_pos.mpr (genNarayana_pos 3 k)
      field_simp [hhpos.ne']
    rw [heq]
    have hdiv := hz_div_h.div hzh_div_h hdenom_pos.ne'
    rwa [mul_div_cancel_right₀ _ hdenom_pos.ne'] at hdiv
  have hβ_eq : β = z N₀ / zh N₀ := by
    have hshift := (tendsto_add_atTop_iff_nat N₀).mpr hz_div_zh
    have hshift' : Tendsto (fun _ : ℕ ↦ z N₀ / zh N₀) atTop (𝓝 β) := by
      refine hshift.congr fun m ↦ ?_
      rw [add_comm]
      exact hratio_const m
    exact (tendsto_nhds_unique tendsto_const_nhds hshift').symm
  let KQ := Algebra.adjoin ℚ ({α} : Set ℝ)
  have hα_mem : α ∈ KQ := Algebra.subset_adjoin (Set.mem_singleton α)
  have hzN₀_mem : z N₀ ∈ KQ := by
    dsimp [z]
    exact add_mem (add_mem (algebraMap_mem KQ (b (N₀ + 2) : ℚ))
      (mul_mem (pow_mem hα_mem 2) (algebraMap_mem KQ (b (N₀ + 1) : ℚ))))
      (mul_mem hα_mem (algebraMap_mem KQ (b N₀ : ℚ)))
  let A₀ : ℚ := (narayana (N₀ + 2) : ℚ); let A₁ : ℚ := (narayana N₀ : ℚ)
  let A₂ : ℚ := (narayana (N₀ + 1) : ℚ)
  let B₀ : ℚ := A₁ * A₂ - A₀ ^ 2 + 2 * A₀ * A₂ - A₂ ^ 2 - A₁ ^ 2
  let B₁ : ℚ := A₀ * A₁ - A₂ ^ 2
  let B₂ : ℚ := A₀ * A₂ - A₂ ^ 2 - A₁ ^ 2
  let N_norm : ℚ := A₀ * B₀ + A₁ * B₂ + A₂ * B₁
  have hnorm : (zh N₀) * ((B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2) = (N_norm : ℝ) := by
    have hzh_eq : zh N₀ = (A₀ : ℝ) + (A₁ : ℝ) * α + (A₂ : ℝ) * α ^ 2 := by
      dsimp [zh, A₀, A₁, A₂]; push_cast; ring
    have hspec : α ^ 3 + α - 1 = 0 := sub_eq_zero.mpr narayanaRoot_spec
    rw [hzh_eq]
    dsimp [N_norm, B₀, B₁, B₂]; push_cast
    linear_combination ((A₀ * A₂ ^ 2 - A₂ ^ 3 - A₁ ^ 2 * A₂) * α +
      (2 * A₀ * A₁ * A₂ - A₁ * A₂ ^ 2 - A₁ ^ 3 - A₂ ^ 3)) * hspec
  have hB_nz : (B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2 ≠ 0 := by
    intro hzero
    have hB12 : B₁ = 0 ∧ B₂ = 0 := by
      by_cases hB2 : B₂ = 0
      · refine ⟨?_, hB2⟩
        by_contra hB1
        have hB1R : (B₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hB1
        have hα_eq : α = ((-B₀ / B₁ : ℚ) : ℝ) := by
          rw [Rat.cast_div, Rat.cast_neg]
          apply eq_div_of_mul_eq hB1R
          have hzero' : (B₀ : ℝ) + (B₁ : ℝ) * α = 0 := by
            simpa [hB2] using hzero
          linarith
        exact irrational_narayanaRoot ⟨-B₀ / B₁, hα_eq.symm⟩
      · exfalso
        have hB2R : (B₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hB2
        set r₁ : ℚ := -B₁ / B₂
        set r₀ : ℚ := -B₀ / B₂
        have hα2 : α ^ 2 = (r₁ : ℝ) * α + (r₀ : ℝ) := by
          have hr₁ : (r₁ : ℝ) = -(B₁ : ℝ) / (B₂ : ℝ) := by simp [r₁]
          have hr₀ : (r₀ : ℝ) = -(B₀ : ℝ) / (B₂ : ℝ) := by simp [r₀]
          rw [hr₁, hr₀]
          have hmul : (B₂ : ℝ) * α ^ 2 = -(B₁ : ℝ) * α - (B₀ : ℝ) := by linarith
          calc α ^ 2 = ((B₂ : ℝ) * α ^ 2) / (B₂ : ℝ) := by field_simp [hB2R]
            _ = (-(B₁ : ℝ) * α - (B₀ : ℝ)) / (B₂ : ℝ) := by rw [hmul]
            _ = -(B₁ : ℝ) / (B₂ : ℝ) * α + -(B₀ : ℝ) / (B₂ : ℝ) := by ring
        have hspec : α ^ 3 + α = 1 := narayanaRoot_spec
        have hlin : ((r₁ ^ 2 + r₀ + 1 : ℚ) : ℝ) * α = ((1 - r₁ * r₀ : ℚ) : ℝ) := by
          push_cast
          have hα3 : α ^ 3 = (r₁ : ℝ) * α ^ 2 + (r₀ : ℝ) * α := by
            calc α ^ 3 = α * α ^ 2 := by ring
              _ = α * ((r₁ : ℝ) * α + (r₀ : ℝ)) := by rw [hα2]
              _ = (r₁ : ℝ) * α ^ 2 + (r₀ : ℝ) * α := by ring
          rw [hα2] at hα3
          linarith
        by_cases hden : r₁ ^ 2 + r₀ + 1 = 0
        · have hnumR : ((1 - r₁ * r₀ : ℚ) : ℝ) = 0 := by
            rw [← hlin, hden, Rat.cast_zero, zero_mul]
          have hnum : 1 - r₁ * r₀ = 0 := Rat.cast_eq_zero.mp hnumR
          have hr₀_eq : r₀ = -r₁ ^ 2 - 1 := by linear_combination hden
          have hrootQ : (-r₁) ^ 3 + (-r₁) = 1 := by
            rw [← sub_eq_zero]
            calc (-r₁) ^ 3 + (-r₁) - 1 = -(1 - r₁ * (-r₁ ^ 2 - 1)) := by ring
              _ = -(1 - r₁ * r₀) := by rw [← hr₀_eq]
              _ = 0 := by rw [hnum, neg_zero]
          have hrootR : ((-r₁ : ℚ) : ℝ) ^ 3 + ((-r₁ : ℚ) : ℝ) = 1 := by exact_mod_cast hrootQ
          have hpos : 0 < ((-r₁ : ℚ) : ℝ) := by
            by_contra hle; push Not at hle; nlinarith [sq_nonneg ((-r₁ : ℚ) : ℝ)]
          have hlt1 : ((-r₁ : ℚ) : ℝ) < 1 := by
            by_contra hge; push Not at hge; nlinarith [sq_nonneg ((-r₁ : ℚ) : ℝ)]
          exact irrational_narayanaRoot
            ⟨-r₁, (genNarayanaRoot_eq_of_mem_Ioo (by omega) hpos hlt1 hrootR).symm⟩
        · have hdenR : ((r₁ ^ 2 + r₀ + 1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hden
          have hα_eq : α = (((1 - r₁ * r₀) / (r₁ ^ 2 + r₀ + 1) : ℚ) : ℝ) := by
            rw [Rat.cast_div]
            refine (eq_div_iff hdenR).mpr ?_
            rw [mul_comm]
            exact hlin
          exact irrational_narayanaRoot ⟨(1 - r₁ * r₀) / (r₁ ^ 2 + r₀ + 1), hα_eq.symm⟩
    have hA₀_pos : (0 : ℚ) < A₀ := Nat.cast_pos.mpr (genNarayana_pos 3 (N₀ + 2))
    have hA₂_pos : (0 : ℚ) < A₂ := Nat.cast_pos.mpr (genNarayana_pos 3 (N₀ + 1))
    have hA₂_lt : A₂ < A₀ := by
      dsimp [A₂, A₀]
      exact_mod_cast strictMono_genNarayana (by omega : 1 ≤ 3) (by omega : N₀ + 1 < N₀ + 2)
    have h1 : A₀ * A₁ = A₂ ^ 2 := sub_eq_zero.mp hB12.1
    have h2 : A₀ * A₂ = A₂ ^ 2 + A₁ ^ 2 := by linear_combination hB12.2
    have h3 : A₂ * (A₀ ^ 3 - A₀ ^ 2 * A₂ - A₂ ^ 3) = 0 := by
      linear_combination A₀ ^ 2 * h2 + (A₀ * A₁ + A₂ ^ 2) * h1
    have h4 : A₀ ^ 3 = A₀ ^ 2 * A₂ + A₂ ^ 3 := by
      linarith [(mul_eq_zero.mp h3).resolve_left hA₂_pos.ne']
    have hrat_spec : ((A₂ / A₀ : ℚ) : ℝ) ^ 3 + ((A₂ / A₀ : ℚ) : ℝ) = 1 := by
      have hq : (A₂ / A₀) ^ 3 + (A₂ / A₀) = 1 := by
        field_simp [hA₀_pos.ne']; linarith
      exact_mod_cast hq
    have hα_eq : narayanaRoot = ((A₂ / A₀ : ℚ) : ℝ) :=
      genNarayanaRoot_eq_of_mem_Ioo (by omega)
        (by exact_mod_cast div_pos hA₂_pos hA₀_pos)
        (by exact_mod_cast (div_lt_one hA₀_pos).mpr hA₂_lt) hrat_spec
    exact irrational_narayanaRoot ⟨A₂ / A₀, hα_eq.symm⟩
  have hN_nz : N_norm ≠ 0 := by
    intro h0
    have hprod_nz : (zh N₀) * ((B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2) ≠ 0 :=
      mul_ne_zero (hzh_pos N₀).ne' hB_nz
    rw [hnorm, h0, Rat.cast_zero] at hprod_nz
    exact hprod_nz rfl
  have hzh_inv : (zh N₀)⁻¹ =
      ((N_norm⁻¹ : ℚ) : ℝ) * ((B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    calc (zh N₀) * (((N_norm⁻¹ : ℚ) : ℝ) * ((B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2))
        = ((N_norm⁻¹ : ℚ) : ℝ) * ((zh N₀) * ((B₀ : ℝ) + (B₁ : ℝ) * α + (B₂ : ℝ) * α ^ 2)) := by
            ring
      _ = ((N_norm⁻¹ : ℚ) : ℝ) * (N_norm : ℝ) := by rw [hnorm]
      _ = 1 := by exact_mod_cast inv_mul_cancel₀ hN_nz
  have hzh_inv_mem : (zh N₀)⁻¹ ∈ KQ := by
    rw [hzh_inv]
    exact mul_mem (algebraMap_mem KQ N_norm⁻¹)
      (add_mem (add_mem (algebraMap_mem KQ B₀) (mul_mem (algebraMap_mem KQ B₁) hα_mem))
        (mul_mem (algebraMap_mem KQ B₂) (pow_mem hα_mem 2)))
  rw [hβ_eq, div_eq_mul_inv]; exact mul_mem hzN₀_mem hzh_inv_mem

/-- **Lemma 3.2**: if $\beta \in \mathbb{R}$ satisfies $\|\beta h_k\| \to 0$ as $k \to \infty$,
then $\beta \in \mathbb{Z}[\alpha]$ where $\alpha = \mathrm{narayanaRoot}$. -/
theorem mem_adjoin_of_tendsto_distInt_narayana {β : ℝ}
    (hβ : Tendsto (fun k ↦ Real.distInt (β * (narayana k : ℝ))) atTop (𝓝 0)) :
    β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := by
  set α := narayanaRoot
  have hβQ := mem_adjoin_rat_of_tendsto_distInt_narayana hβ
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβQ
  obtain ⟨P, hP⟩ := hβQ
  change aeval narayanaRoot P = β at hP
  have hreduce : ∀ Q : ℚ[X], ∃ a₀ a₁ a₂ : ℚ,
      aeval α Q = (a₀ : ℝ) + (a₁ : ℝ) * α + (a₂ : ℝ) * α ^ 2 := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨a₀, a₁, a₂, hp⟩ := ihp; obtain ⟨b₀, b₁, b₂, hq⟩ := ihq
      refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, ?_⟩; rw [map_add, hp, hq]; push_cast; ring
    | monomial n c =>
      have hpow : ∀ m : ℕ, ∃ u₀ u₁ u₂ : ℚ,
          α ^ m = (u₀ : ℝ) + (u₁ : ℝ) * α + (u₂ : ℝ) * α ^ 2 := fun m ↦ by
        induction m with
        | zero => exact ⟨1, 0, 0, by simp⟩
        | succ m ihm =>
          obtain ⟨u₀, u₁, u₂, hu⟩ := ihm
          refine ⟨u₂, u₀ - u₂, u₁, ?_⟩
          rw [pow_succ, hu]; push_cast; linear_combination (u₂ : ℝ) * narayanaRoot_spec
      obtain ⟨u₀, u₁, u₂, hu⟩ := hpow n
      refine ⟨c * u₀, c * u₁, c * u₂, ?_⟩
      rw [aeval_monomial, hu]; change (c : ℝ) * _ = _; push_cast; ring
  obtain ⟨a₀, a₁, a₂, hβ_lin⟩ := hreduce P; rw [hP] at hβ_lin
  set D : ℕ := a₀.den * a₁.den * a₂.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a₀.pos a₁.pos) a₂.pos
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  set c₀ : ℤ := a₀.num * ((a₁.den * a₂.den : ℕ) : ℤ)
  set c₁ : ℤ := a₁.num * ((a₀.den * a₂.den : ℕ) : ℤ)
  set c₂ : ℤ := a₂.num * ((a₀.den * a₁.den : ℕ) : ℤ)
  have hDβ : (D : ℝ) * β = (c₀ : ℝ) + (c₁ : ℝ) * α + (c₂ : ℝ) * α ^ 2 := by
    have ha₀ : (a₀ : ℝ) * (a₀.den : ℝ) = (a₀.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num a₀
    have ha₁ : (a₁ : ℝ) * (a₁.den : ℝ) = (a₁.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num a₁
    have ha₂ : (a₂ : ℝ) * (a₂.den : ℝ) = (a₂.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num a₂
    have hq0 : (D : ℝ) * (a₀ : ℝ) = (c₀ : ℝ) := by
      dsimp [D, c₀]; push_cast
      calc (a₀.den : ℝ) * (a₁.den : ℝ) * (a₂.den : ℝ) * (a₀ : ℝ)
          = ((a₀ : ℝ) * (a₀.den : ℝ)) * ((a₁.den : ℝ) * (a₂.den : ℝ)) := by ring
        _ = (a₀.num : ℝ) * ((a₁.den : ℝ) * (a₂.den : ℝ)) := by rw [ha₀]
    have hq1 : (D : ℝ) * (a₁ : ℝ) = (c₁ : ℝ) := by
      dsimp [D, c₁]; push_cast
      calc (a₀.den : ℝ) * (a₁.den : ℝ) * (a₂.den : ℝ) * (a₁ : ℝ)
          = ((a₁ : ℝ) * (a₁.den : ℝ)) * ((a₀.den : ℝ) * (a₂.den : ℝ)) := by ring
        _ = (a₁.num : ℝ) * ((a₀.den : ℝ) * (a₂.den : ℝ)) := by rw [ha₁]
    have hq2 : (D : ℝ) * (a₂ : ℝ) = (c₂ : ℝ) := by
      dsimp [D, c₂]; push_cast
      calc (a₀.den : ℝ) * (a₁.den : ℝ) * (a₂.den : ℝ) * (a₂ : ℝ)
          = ((a₂ : ℝ) * (a₂.den : ℝ)) * ((a₀.den : ℝ) * (a₁.den : ℝ)) := by ring
        _ = (a₂.num : ℝ) * ((a₀.den : ℝ) * (a₁.den : ℝ)) := by rw [ha₂]
    rw [hβ_lin]; linear_combination hq0 + α * hq1 + α ^ 2 * hq2
  let y : ℕ → ℤ := fun k ↦
    c₀ * (narayana (k + 2) : ℤ) + c₁ * (narayana (k + 1) : ℤ) + c₂ * (narayana k : ℤ)
  obtain ⟨C₀, _, hC⟩ := abs_narayanaShiftErr_le_geom
  have herr_lim : Tendsto narayanaShiftErr atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hC k)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
        ((Real.sqrt_lt' zero_lt_one).mpr (by simpa [α] using narayanaRoot_lt_one))).const_mul C₀)
  have hy_approx : Tendsto (fun k : ℕ ↦ (y k : ℝ) - (D : ℝ) * β * (narayana (k + 2) : ℝ))
      atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ (y k : ℝ) - (D : ℝ) * β * (narayana (k + 2) : ℝ)) =
        fun k ↦ -(c₁ : ℝ) * narayanaShiftErr (k + 1) -
          (c₂ : ℝ) * (narayanaShiftErr k + α * narayanaShiftErr (k + 1)) := by
      ext k; dsimp [y, narayanaShiftErr]; push_cast; rw [hDβ]; ring
    rw [heq]
    simpa using (((tendsto_add_atTop_iff_nat 1).mpr herr_lim).const_mul (-(c₁ : ℝ))).sub
      ((herr_lim.add (((tendsto_add_atTop_iff_nat 1).mpr herr_lim).const_mul α)).const_mul
        (c₂ : ℝ))
  have hdist_div : Tendsto (fun k : ℕ ↦ Real.distInt ((y k : ℝ) / (D : ℝ))) atTop (𝓝 0) := by
    have hsum_lim :
        Tendsto (fun k : ℕ ↦ Real.distInt (β * (narayana (k + 2) : ℝ)) +
          ‖(y k : ℝ) - (D : ℝ) * β * (narayana (k + 2) : ℝ)‖ * (1 / (D : ℝ)))
          atTop (𝓝 0) := by
      simpa [norm_zero] using ((tendsto_add_atTop_iff_nat 2).mpr hβ).add
        (hy_approx.norm.mul_const (1 / (D : ℝ)))
    refine squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun k ↦ ?_) hsum_lim
    have heq : (y k : ℝ) / (D : ℝ) = β * (narayana (k + 2) : ℝ) +
        (1 / (D : ℝ)) * ((y k : ℝ) - (D : ℝ) * β * (narayana (k + 2) : ℝ)) := by
      field_simp [hD_posR.ne']; ring
    rw [heq]; refine le_trans (Real.distInt_add_le _ _) (add_le_add le_rfl ?_)
    have hle := Real.distInt_le_abs_sub_int
      ((1 / (D : ℝ)) * ((y k : ℝ) - (D : ℝ) * β * (narayana (k + 2) : ℝ))) 0
    rw [Int.cast_zero, sub_zero, abs_mul, one_div, abs_inv, abs_of_pos hD_posR,
      ← Real.norm_eq_abs, ← one_div] at hle
    exact hle.trans_eq (mul_comm _ _)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hdist_div) (1 / (2 * (D : ℝ))) (by positivity)
  have hdvd_ev : ∀ k, N₁ ≤ k → (D : ℤ) ∣ y k := fun k hk ↦ by
    have h1 := hN₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
    refine ⟨round ((y k : ℝ) / (D : ℝ)), sub_eq_zero.mp (int_eq_zero_of_abs_lt_half ?_)⟩
    have hcast_eq : ((y k - (D : ℤ) * round ((y k : ℝ) / (D : ℝ)) : ℤ) : ℝ) =
        (D : ℝ) * ((y k : ℝ) / (D : ℝ) - (round ((y k : ℝ) / (D : ℝ)) : ℝ)) := by
      push_cast; field_simp [hD_posR.ne']
    rw [hcast_eq, abs_mul, abs_of_pos hD_posR, ← lt_div_iff₀' hD_posR]
    convert h1 using 1; ring
  have hdvd_all : ∀ k : ℕ, (D : ℤ) ∣ y k := fun k ↦ by
    induction hd_k : N₁ - k using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      by_cases hk : N₁ ≤ k
      · exact hdvd_ev k hk
      · have hy_back : y k = y (k + 3) - y (k + 2) := by
          dsimp [y]
          have h0 : (narayana (k + 3) : ℤ) = (narayana (k + 2) : ℤ) + (narayana k : ℤ) := by
            exact_mod_cast narayana_add_three k
          have h1 : (narayana (k + 4) : ℤ) =
              (narayana (k + 3) : ℤ) + (narayana (k + 1) : ℤ) := by
            have := narayana_add_three (k + 1)
            rw [show k + 1 + 3 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega] at this
            exact_mod_cast this
          have h2 : (narayana (k + 5) : ℤ) =
              (narayana (k + 4) : ℤ) + (narayana (k + 2) : ℤ) := by
            have := narayana_add_three (k + 2)
            rw [show k + 2 + 3 = k + 5 by omega, show k + 2 + 2 = k + 4 by omega] at this
            exact_mod_cast this
          rw [show k + 3 + 2 = k + 5 by omega, show k + 3 + 1 = k + 4 by omega,
            show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega]
          linear_combination -c₀ * h2 - c₁ * h1 - c₂ * h0
        rw [hy_back]
        exact dvd_sub (ih (N₁ - (k + 3)) (by omega) (k + 3) rfl)
          (ih (N₁ - (k + 2)) (by omega) (k + 2) rfl)
  have h3 : narayana 3 = 4 := by have := narayana_add_three 0; simp at this; omega
  have h4 : narayana 4 = 6 := by have := narayana_add_three 1; simp [h3] at this; omega
  have hy0_val : y 0 = 3 * c₀ + 2 * c₁ + c₂ := by
    dsimp [y]; rw [narayana_two, narayana_one, narayana_zero]; ring
  have hy1_val : y 1 = 4 * c₀ + 3 * c₁ + 2 * c₂ := by
    dsimp [y]; rw [h3, narayana_two, narayana_one]; ring
  have hy2_val : y 2 = 6 * c₀ + 4 * c₁ + 3 * c₂ := by
    dsimp [y]; rw [h4, h3, narayana_two]; ring
  have hdvd_c₂ : (D : ℤ) ∣ c₂ := by
    have h := dvd_sub (hdvd_all 2) (dvd_mul_of_dvd_right (hdvd_all 0) 2)
    rwa [show y 2 - 2 * y 0 = c₂ by linarith [hy0_val, hy2_val]] at h
  have hdvd_c₀ : (D : ℤ) ∣ c₀ := by
    have h := dvd_sub (dvd_add (hdvd_all 2) (hdvd_all 0)) (dvd_mul_of_dvd_right (hdvd_all 1) 2)
    rwa [show y 2 + y 0 - 2 * y 1 = c₀ by linarith [hy0_val, hy1_val, hy2_val]] at h
  have hdvd_c₁ : (D : ℤ) ∣ c₁ := by
    have h := dvd_sub (dvd_sub (dvd_add (hdvd_all 0) (hdvd_all 1)) (hdvd_all 2)) hdvd_c₀
    rwa [show y 0 + y 1 - y 2 - c₀ = c₁ by linarith [hy0_val, hy1_val, hy2_val]] at h
  obtain ⟨z₀, hz₀⟩ := hdvd_c₀; obtain ⟨z₁, hz₁⟩ := hdvd_c₁; obtain ⟨z₂, hz₂⟩ := hdvd_c₂
  have hβ_int : β = (z₀ : ℝ) + (z₁ : ℝ) * α + (z₂ : ℝ) * α ^ 2 := by
    apply mul_left_cancel₀ hD_posR.ne'
    have hz₀R : (c₀ : ℝ) = (D : ℝ) * (z₀ : ℝ) := by exact_mod_cast hz₀
    have hz₁R : (c₁ : ℝ) = (D : ℝ) * (z₁ : ℝ) := by exact_mod_cast hz₁
    have hz₂R : (c₂ : ℝ) = (D : ℝ) * (z₂ : ℝ) := by exact_mod_cast hz₂
    rw [hDβ, hz₀R, hz₁R, hz₂R]; ring
  rw [hβ_int]
  have hαZ : α ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) :=
    Algebra.subset_adjoin (Set.mem_singleton narayanaRoot)
  exact add_mem (add_mem (algebraMap_mem _ z₀) (mul_mem (algebraMap_mem _ z₁) hαZ))
    (mul_mem (algebraMap_mem _ z₂) (pow_mem hαZ 2))

/-- **Characterization of Narayana signal parameters (Lemmas 3.1 & 3.2)**:
$\|\beta h_k\| \to 0$ if and only if $\beta \in \mathbb{Z}[\alpha]$. -/
theorem tendsto_distInt_narayana_iff (β : ℝ) :
    Tendsto (fun k ↦ Real.distInt (β * (narayana k : ℝ))) atTop (𝓝 0) ↔
      β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) :=
  ⟨mem_adjoin_of_tendsto_distInt_narayana, tendsto_distInt_narayana_of_mem_adjoin⟩

/-- **Summability characterization of Narayana signal parameters (Lemmas 3.1 & 3.2)**:
$\sum_{k=0}^\infty \|\beta h_k\| < \infty$ if and only if $\beta \in \mathbb{Z}[\alpha]$. -/
theorem summable_distInt_narayana_iff (β : ℝ) :
    Summable (fun k ↦ Real.distInt (β * (narayana k : ℝ))) ↔
      β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) :=
  ⟨fun hs ↦ mem_adjoin_of_tendsto_distInt_narayana hs.tendsto_atTop_zero,
    summable_distInt_narayana_of_mem_adjoin⟩

end Papers.arxiv_2206_00750
