module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2211_00536.ParkingMeasures

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward-Probability Invariance and Circulant Vacancy Symmetry

This module formalizes Pollak's circular-symmetry proof of forward-probability invariance for `n`
cars on `n` spots:
* Pollak's classical parking function count (`sum_oneWayParkProb_one`);
* the circular vacancy events (`S_i`), leading-preference fibers (`L_a`), expected vacancy sums
  (`F_a^{(i)}`), circulant shift matrix (`M`), and equal row/column sum identities;
* forward-probability invariance (`(n + 1) ^ (n - 1) / n ^ n`) in polynomial-sum, uniform one-way
  measure, and circular conditional probability forms.

## Main declarations

* `Papers.arxiv_2211_00536.sum_oneWayParkProb_one`:
  at `p = 1`, `∑ α : Fin n → Fin n, oneWayParkProb 1 α = (n + 1) ^ (n - 1)`.
* `Papers.arxiv_2211_00536.circleVacantEvent`,
  `Papers.arxiv_2211_00536.pairwiseDisjoint_circleVacantEvent`,
  `Papers.arxiv_2211_00536.iUnion_circleVacantEvent`,
  `Papers.arxiv_2211_00536.circleVacantPMF_mem_Icc`,
  `Papers.arxiv_2211_00536.sum_circleVacantPMF_fin_succ`,
  `Papers.arxiv_2211_00536.circleVacantPMF_eq_of_circleShift`:
  circular vacancy bucket partition, PMF bounds, normalization, and modular congruence invariance.
* `Papers.arxiv_2211_00536.leadingPrefFinset`,
  `Papers.arxiv_2211_00536.card_leadingPrefFinset`,
  `Papers.arxiv_2211_00536.leadingVacantSum`,
  `Papers.arxiv_2211_00536.leadingVacantMatrix`,
  `Papers.arxiv_2211_00536.sum_leadingVacantMatrix_row`,
  `Papers.arxiv_2211_00536.sum_leadingVacantMatrix_col`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_circleVacantEvent`:
  leading-preference partition, circulant shift matrix `M`, row/column sum identities, and uniform
  `1 / (n + 1)` circular vacancy law.
* `Papers.arxiv_2211_00536.sum_oneWayParkProb`,
  `Papers.arxiv_2211_00536.oneWayParkingMeasure_allPark_eq`,
  `Papers.arxiv_2211_00536.circleParkingMeasure_cond_vacantLast_eq`:
  forward-probability invariance for `n` cars on `n` spots.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{theorem:pollak1}`, `\eqref{eqn:pollakcoin}`,
  `\eqref{eqn:matrix-visual}`, `\eqref{eqn:equal-column-row}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal ProbabilityTheory
open Combinatorics MeasureTheory

namespace Papers.arxiv_2211_00536

/-! ### Classical Pollak sum at `p = 1` -/

/-- At forward probability `p = 1`, summing `oneWayParkProb 1 α` over all `α : Fin n → Fin n`
recovers the classical Pollak count `(n + 1) ^ (n - 1)`. -/
theorem sum_oneWayParkProb_one {n : ℕ} :
    ∑ α : Fin n → Fin n, oneWayParkProb 1 α = ((n + 1 : ℝ) ^ (n - 1)) := by
  simp_rw [oneWayParkProb_one, ← Finset.sum_filter, ← parkingFunctions_def, Finset.sum_const,
    card_parkingFunctions, nsmul_eq_mul, mul_one]
  norm_cast

/-! ### Circular bucket partition, modular shift symmetry, and circulant matrix -/

/-- Event `circleVacantEvent n i` (`S_i` on the product sample space) that spot `i : Fin (n + 1)`
remains vacant after `n` cars park on the circular street `Fin (n + 1)`. -/
def circleVacantEvent (n : ℕ) (i : Fin (n + 1)) :
    Set ((Fin n → Fin (n + 1)) × (Fin n → Bool)) :=
  {x | i ∉ circleOccupiedFinal x.1 x.2}

theorem circleVacantEvent_def (n : ℕ) (i : Fin (n + 1)) :
    circleVacantEvent n i = {x | i ∉ circleOccupiedFinal x.1 x.2} := by rfl

@[simp, grind =]
theorem mem_circleVacantEvent {n : ℕ} {i : Fin (n + 1)}
    {x : (Fin n → Fin (n + 1)) × (Fin n → Bool)} :
    x ∈ circleVacantEvent n i ↔ i ∉ circleOccupiedFinal x.1 x.2 := by rfl

/-- When `n` cars park on `Fin (n + 1)`, there is a unique unoccupied spot. -/
theorem existsUnique_notMem_circleOccupiedFinal {n : ℕ} (α : Fin n → Fin (n + 1))
    (ω : Fin n → Bool) : ∃! i : Fin (n + 1), i ∉ circleOccupiedFinal α ω := by
  have hcard : (Finset.univ \ circleOccupiedFinal α ω).card = 1 := by
    simpa using card_sdiff_circleOccupiedFinal (Nat.le_succ n) α ω
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · have hmem : i ∈ Finset.univ \ circleOccupiedFinal α ω := hi ▸ Finset.mem_singleton_self i
    exact (Finset.mem_sdiff.mp hmem).2
  · have hmem : j ∈ Finset.univ \ circleOccupiedFinal α ω :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.mem_singleton.mp (hi ▸ hmem)

/-- For `n` cars on `Fin (n + 1)`, the vacancy events `circleVacantEvent n i` are pairwise
disjoint across `i : Fin (n + 1)`. -/
theorem pairwiseDisjoint_circleVacantEvent (n : ℕ) :
    Pairwise fun i j : Fin (n + 1) ↦ Disjoint (circleVacantEvent n i) (circleVacantEvent n j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_notMem_circleOccupiedFinal x.1 x.2
  exact hij ((hu_uniq i hxi).trans (hu_uniq j hxj).symm)

/-- Every outcome of `n` cars parking on `Fin (n + 1)` leaves some spot `i : Fin (n + 1)` vacant. -/
theorem iUnion_circleVacantEvent (n : ℕ) :
    (⋃ i : Fin (n + 1), circleVacantEvent n i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_circleVacantEvent, Set.mem_univ, iff_true]
  obtain ⟨i, hi, _⟩ := existsUnique_notMem_circleOccupiedFinal x.1 x.2
  exact ⟨i, hi⟩

/-- For `p ∈ Set.Icc 0 1`, the circular vacancy probability `circleVacantPMF p α i` lies in
`Set.Icc 0 1`. -/
theorem circleVacantPMF_mem_Icc {N m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (α : Fin m → Fin N) (i : Fin N) : circleVacantPMF p α i ∈ Set.Icc 0 1 := by
  rw [circleVacantPMF_def]
  refine ⟨Finset.sum_nonneg fun ω _ ↦ coinWeight_nonneg hp.1 hp.2 ω, ?_⟩
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ i ∉ circleOccupiedFinal α ω), coinWeight p ω
      ≤ ∑ ω : Fin m → Bool, coinWeight p ω :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦ coinWeight_nonneg hp.1 hp.2 ω
    _ = 1 := sum_coinWeight m p

/-- For `n` cars on `Fin (n + 1)`, the conditional vacancy PMF `circleVacantPMF p α` sums to `1`
across all `n + 1` spots for every `p : ℝ`. -/
@[simp, grind =]
theorem sum_circleVacantPMF_fin_succ {n : ℕ} (p : ℝ) (α : Fin n → Fin (n + 1)) :
    ∑ i : Fin (n + 1), circleVacantPMF p α i = 1 := by
  simpa using sum_circleVacantPMF (Nat.le_succ n) p α

/-- Modular congruence invariance of `circleVacantPMF`: if `α'` is obtained from `α` by shifting
every preference clockwise by `k` modulo `n + 1` and `j = circleShift k i`, then
`circleVacantPMF p α i = circleVacantPMF p α' j`. -/
theorem circleVacantPMF_eq_of_circleShift {n : ℕ} (p : ℝ) (k : ℕ)
    {α α' : Fin n → Fin (n + 1)} (hα : ∀ r : Fin n, α' r = circleShift k (α r))
    {i j : Fin (n + 1)} (hj : j = circleShift k i) :
    circleVacantPMF p α i = circleVacantPMF p α' j := by
  have hcomp : α' = circleShift k ∘ α := funext hα
  rw [hcomp, hj, circleVacantPMF_circleShift]

/-- Finset `leadingPrefFinset n a` (`L_a`) of preference vectors `α : Fin n → Fin (n + 1)` whose
leading preference is `a` when `1 ≤ n` (and `∅` when `n = 0`). -/
def leadingPrefFinset (n : ℕ) (a : Fin (n + 1)) : Finset (Fin n → Fin (n + 1)) :=
  if hn : 1 ≤ n then Finset.univ.filter (fun α ↦ α ⟨0, hn⟩ = a) else ∅

theorem leadingPrefFinset_def (n : ℕ) (a : Fin (n + 1)) :
    leadingPrefFinset n a =
      if hn : 1 ≤ n then Finset.univ.filter (fun α ↦ α ⟨0, hn⟩ = a) else ∅ := by rfl

@[simp, grind =]
theorem mem_leadingPrefFinset {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1)}
    {α : Fin n → Fin (n + 1)} :
    α ∈ leadingPrefFinset n a ↔ α ⟨0, hn⟩ = a := by
  simp [leadingPrefFinset_def, hn]

/-- When `1 ≤ n`, exactly `(n + 1) ^ (n - 1)` preference vectors in `Fin n → Fin (n + 1)` have
leading preference `a`. -/
theorem card_leadingPrefFinset {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1)) :
    (leadingPrefFinset n a).card = (n + 1) ^ (n - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨k, rfl⟩
  rw [Nat.succ_sub_one]
  refine (Finset.card_bij (fun (β : Fin k → Fin (k + 2)) _ ↦ Fin.cons a β)
    (fun β _ ↦ (mem_leadingPrefFinset (Nat.succ_pos k)).mpr rfl)
    (fun β₁ _ β₂ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ)
    fun α hα ↦ ⟨Fin.tail α, Finset.mem_univ _, ?_⟩).symm.trans ?_
  · have h0 : α 0 = a := (mem_leadingPrefFinset (Nat.succ_pos k)).mp hα
    funext i
    refine Fin.cases ?_ (fun j ↦ rfl) i
    simpa using h0.symm
  · simp

/-- The leading-preference finsets `leadingPrefFinset n a` are pairwise disjoint across
`a : Fin (n + 1)`. -/
theorem pairwiseDisjoint_leadingPrefFinset (n : ℕ) :
    (Set.univ : Set (Fin (n + 1))).PairwiseDisjoint (leadingPrefFinset n) := by
  intro a _ b _ hab
  change Disjoint (leadingPrefFinset n a) (leadingPrefFinset n b)
  rw [Finset.disjoint_left]
  intro α ha hb
  by_cases hn : 1 ≤ n
  · exact hab (((mem_leadingPrefFinset hn).mp ha).symm.trans ((mem_leadingPrefFinset hn).mp hb))
  · simp [leadingPrefFinset_def, hn] at ha

/-- When `1 ≤ n`, the leading-preference finsets `leadingPrefFinset n a` partition
`Fin n → Fin (n + 1)`. -/
theorem biUnion_leadingPrefFinset {n : ℕ} (hn : 1 ≤ n) :
    Finset.univ.biUnion (leadingPrefFinset n) = Finset.univ := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_leadingPrefFinset hn, true_and, iff_true]
  exact ⟨α ⟨0, hn⟩, rfl⟩

/-- Expected vacancy sum `leadingVacantSum n p a i` (`F_a^{(i)} = ∑_{α ∈ L_a} f_α(i)`) over all
preference vectors with leading preference `a`. -/
def leadingVacantSum (n : ℕ) (p : ℝ) (a i : Fin (n + 1)) : ℝ :=
  ∑ α ∈ leadingPrefFinset n a, circleVacantPMF p α i

theorem leadingVacantSum_def (n : ℕ) (p : ℝ) (a i : Fin (n + 1)) :
    leadingVacantSum n p a i = ∑ α ∈ leadingPrefFinset n a, circleVacantPMF p α i := by rfl

/-- When `1 ≤ n`, spot `a` is always occupied by car `0` for every `α ∈ leadingPrefFinset n a`, so
`leadingVacantSum n p a a = 0`. -/
@[simp, grind =]
theorem leadingVacantSum_self {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (a : Fin (n + 1)) :
    leadingVacantSum n p a a = 0 := by
  rw [leadingVacantSum_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have h0 : α ⟨0, hn⟩ = a := (mem_leadingPrefFinset hn).mp hα
  rw [circleVacantPMF_def]
  refine Finset.sum_eq_zero fun ω hω ↦ absurd ?_ (Finset.mem_filter.mp hω).2
  have hpark : circleParkAt α ω ⟨0, hn⟩ = some a := by
    rw [← h0]; exact (isCircleLucky_iff_parkAt_eq_some α ω ⟨0, hn⟩).mp (isCircleLucky_zero hn α ω)
  have hmem1 : a ∈ circleOccupiedBefore α ω 1 := by
    have hs := circleOccupiedBefore_succ_fin α ω ⟨0, hn⟩
    dsimp only at hs
    rw [hs, hpark]
    exact Finset.mem_insert_self a _
  rw [circleOccupiedFinal_def]
  exact circleOccupiedBefore_mono α ω hn hmem1

/-- Shifting both `a` and `i` clockwise by `k` preserves `leadingVacantSum n p a i`. -/
@[simp, grind =]
theorem leadingVacantSum_circleShift (n : ℕ) (p : ℝ) (k : ℕ) (a i : Fin (n + 1)) :
    leadingVacantSum n p (circleShift k a) (circleShift k i) = leadingVacantSum n p a i := by
  by_cases hn : 1 ≤ n
  · rw [leadingVacantSum_def, leadingVacantSum_def]
    refine Finset.sum_bij (fun α _ ↦ (circleShiftEquiv k).symm ∘ α)
      (fun α hα ↦ ?_) (fun α₁ _ α₂ _ h ↦ ?_)
      (fun β hβ ↦ ⟨circleShift k ∘ β, ?_, ?_⟩) fun α _ ↦ ?_
    · rw [mem_leadingPrefFinset hn] at hα ⊢
      exact (circleShiftEquiv k).injective (by simp [hα])
    · funext r; exact (circleShiftEquiv k).symm.injective (congrFun h r)
    · rw [mem_leadingPrefFinset hn] at hβ ⊢
      simp [hβ]
    · funext r; simp [Function.comp_apply, ← circleShiftEquiv_apply]
    · have hcomp : circleShift k ∘ ((circleShiftEquiv k).symm ∘ α) = α := by
        funext r; simp [Function.comp_apply, ← circleShiftEquiv_apply]
      have hpmf := circleVacantPMF_circleShift p k ((circleShiftEquiv k).symm ∘ α) i
      rwa [hcomp] at hpmf
  · simp [leadingVacantSum_def, leadingPrefFinset_def, hn]

/-- Equal modular differences on `Fin N` are realized by a common clockwise shift
`circleShift k`. -/
theorem exists_circleShift_of_zmod_sub_eq {N : ℕ} [NeZero N] {a b i j : Fin N}
    (h : (b.1 : ZMod N) - (a.1 : ZMod N) = (j.1 : ZMod N) - (i.1 : ZMod N)) :
    ∃ k : ℕ, b = circleShift k a ∧ j = circleShift k i := by
  let d : ZMod N := (b.1 : ZMod N) - (a.1 : ZMod N)
  refine ⟨d.val, ?_, ?_⟩
  · have hb : ((a.1 + d.val : ℕ) : ZMod N) = (b.1 : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp [d]
    have hv := congrArg ZMod.val hb
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt b.2] at hv
    exact Fin.ext (hv.symm.trans (val_circleShift d.val a).symm)
  · have hj : ((i.1 + d.val : ℕ) : ZMod N) = (j.1 : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; dsimp only [d]; rw [h]; ring
    have hv := congrArg ZMod.val hj
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt j.2] at hv
    exact Fin.ext (hv.symm.trans (val_circleShift d.val i).symm)

/-- Modular difference invariance of `leadingVacantSum`: whenever `b - a ≡ j - i (mod n + 1)`,
`leadingVacantSum n p a i = leadingVacantSum n p b j`. -/
theorem leadingVacantSum_eq_of_sub_eq {n : ℕ} (p : ℝ) {a b i j : Fin (n + 1)}
    (h : (b.1 : ZMod (n + 1)) - (a.1 : ZMod (n + 1)) =
      (j.1 : ZMod (n + 1)) - (i.1 : ZMod (n + 1))) :
    leadingVacantSum n p a i = leadingVacantSum n p b j := by
  obtain ⟨k, rfl, rfl⟩ := exists_circleShift_of_zmod_sub_eq h
  exact (leadingVacantSum_circleShift n p k a i).symm

/-- Visual `(n + 1) × (n + 1)` circulant matrix `leadingVacantMatrix n p` (`M`) with `(a, i)`-entry
`leadingVacantSum n p a i` (`F_a^{(i)}`). -/
def leadingVacantMatrix (n : ℕ) (p : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a i ↦ leadingVacantSum n p a i

theorem leadingVacantMatrix_def (n : ℕ) (p : ℝ) :
    leadingVacantMatrix n p = Matrix.of fun a i ↦ leadingVacantSum n p a i := by rfl

@[simp, grind =]
theorem leadingVacantMatrix_apply (n : ℕ) (p : ℝ) (a i : Fin (n + 1)) :
    leadingVacantMatrix n p a i = leadingVacantSum n p a i := by rfl

/-- Circulant row-shift identity for `leadingVacantMatrix`: shifting both row and column indices
clockwise by `k` leaves the entry unchanged. -/
theorem leadingVacantMatrix_row_shift (n : ℕ) (p : ℝ) (k : ℕ) (a i : Fin (n + 1)) :
    leadingVacantMatrix n p (circleShift k a) (circleShift k i) =
      leadingVacantMatrix n p a i :=
  leadingVacantSum_circleShift n p k a i

/-- Reduction of arbitrary rows of `leadingVacantMatrix` to the first row `0` via modular
subtraction. -/
theorem leadingVacantMatrix_eq_zero_row (n : ℕ) (p : ℝ) (a i : Fin (n + 1)) :
    leadingVacantMatrix n p a i =
      leadingVacantMatrix n p 0 (circleShift (n + 1 - a.1) i) := by
  refine leadingVacantSum_eq_of_sub_eq p ?_
  simp only [Fin.val_zero, Nat.cast_zero, zero_sub, val_circleShift, ZMod.natCast_mod,
    Nat.cast_add]
  have hcast : ((n + 1 - a.1 : ℕ) : ZMod (n + 1)) = -(a.1 : ZMod (n + 1)) := by
    rw [Nat.cast_sub (le_of_lt a.2), ZMod.natCast_self, zero_sub]
  rw [hcast]; ring

/-- Every row of `leadingVacantMatrix n p` sums to `(n + 1) ^ (n - 1)` when `1 ≤ n`. -/
theorem sum_leadingVacantMatrix_row {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (a : Fin (n + 1)) :
    ∑ i : Fin (n + 1), leadingVacantMatrix n p a i = ((n + 1 : ℝ) ^ (n - 1)) := by
  simp only [leadingVacantMatrix_apply, leadingVacantSum_def]
  rw [Finset.sum_comm]
  simp_rw [sum_circleVacantPMF_fin_succ, Finset.sum_const, card_leadingPrefFinset hn a,
    nsmul_eq_mul, mul_one]
  norm_cast

/-- Every column of `leadingVacantMatrix n p` sums to `(n + 1) ^ (n - 1)` when `1 ≤ n`. -/
theorem sum_leadingVacantMatrix_col {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (i : Fin (n + 1)) :
    ∑ a : Fin (n + 1), leadingVacantMatrix n p a i = ((n + 1 : ℝ) ^ (n - 1)) := by
  let f : ZMod (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      invFun := fun a ↦ (a.1 : ZMod (n + 1))
      left_inv := fun z ↦ ZMod.natCast_zmod_val z
      right_inv := fun a ↦ Fin.ext (ZMod.val_natCast_of_lt a.2) }
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    f.symm.trans (((Equiv.addRight (i.1 : ZMod (n + 1))).symm.trans (Equiv.neg _)).trans f)
  have hbij : ∑ a : Fin (n + 1), leadingVacantMatrix n p a i =
      ∑ j : Fin (n + 1), leadingVacantMatrix n p 0 j := by
    refine Fintype.sum_equiv e
      (fun a ↦ leadingVacantMatrix n p a i) (fun j ↦ leadingVacantMatrix n p 0 j) fun a ↦ ?_
    simp only [leadingVacantMatrix_apply]
    refine leadingVacantSum_eq_of_sub_eq p ?_
    have hj_cast : ((e a).1 : ZMod (n + 1)) = -((a.1 : ZMod (n + 1)) - (i.1 : ZMod (n + 1))) := by
      change f.symm (e a) = _
      simp only [e, f, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.neg_apply,
        Equiv.addRight_symm_apply, Equiv.coe_fn_symm_mk]
      ring
    rw [hj_cast, Fin.val_zero, Nat.cast_zero]
    ring
  rw [hbij, sum_leadingVacantMatrix_row hn p 0]

/-- Equality of all column sums and row sums of `leadingVacantMatrix n p` (`1 ≤ n`). -/
theorem sum_leadingVacantMatrix_col_eq_row {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (i a : Fin (n + 1)) :
    ∑ b : Fin (n + 1), leadingVacantMatrix n p b i =
      ∑ j : Fin (n + 1), leadingVacantMatrix n p a j := by
  rw [sum_leadingVacantMatrix_col hn p i, sum_leadingVacantMatrix_row hn p a]

/-- Summing `circleVacantPMF p α i` over all `α : Fin n → Fin (n + 1)` gives `(n + 1) ^ (n - 1)`. -/
theorem sum_circleVacantPMF_univ_fin_succ {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (i : Fin (n + 1)) :
    ∑ α : Fin n → Fin (n + 1), circleVacantPMF p α i = ((n + 1 : ℝ) ^ (n - 1)) := by
  calc ∑ α : Fin n → Fin (n + 1), circleVacantPMF p α i
      = ∑ α ∈ Finset.univ.biUnion (leadingPrefFinset n), circleVacantPMF p α i := by
          rw [biUnion_leadingPrefFinset hn]
    _ = ∑ a : Fin (n + 1), leadingVacantMatrix n p a i := by
          rw [Finset.sum_biUnion (fun a _ b _ hab ↦
            pairwiseDisjoint_leadingPrefFinset n (Set.mem_univ a) (Set.mem_univ b) hab)]
          simp [leadingVacantSum_def]
    _ = ((n + 1 : ℝ) ^ (n - 1)) := sum_leadingVacantMatrix_col hn p i

/-- Real probability under `circleParkingMeasure N m p` that spot `i` remains vacant. -/
theorem circleParkingMeasure_real_vacant {N m : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (i : Fin N) :
    (circleParkingMeasure N m p).real {x | i ∉ circleOccupiedFinal x.1 x.2} =
      (∑ α : Fin m → Fin N, circleVacantPMF p α i) / ((N : ℝ) ^ m) := by
  have : Nonempty (Fin m → Fin N) := ⟨fun _ ↦ i⟩
  have : IsProbabilityMeasure (unifFinMeasure (Fin m → Fin N)) :=
    isProbabilityMeasure_unifFinMeasure (Fin m → Fin N)
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  have : IsProbabilityMeasure (circleParkingMeasure N m p) :=
    isProbabilityMeasure_circleParkingMeasure hN m hp
  let E : Set ((Fin m → Fin N) × (Fin m → Bool)) := {x | i ∉ circleOccupiedFinal x.1 x.2}
  have hpart : (⋃ α : Fin m → Fin N, ({α} ×ˢ Set.univ) ∩ E) = E := by
    ext ⟨a, ω⟩; simp [E]
  have hdisj : Pairwise fun α₁ α₂ : Fin m → Fin N ↦
      Disjoint (({α₁} ×ˢ Set.univ) ∩ E) (({α₂} ×ˢ Set.univ) ∩ E) := by
    intro α₁ α₂ hne
    rw [Set.disjoint_left]
    rintro ⟨a, ω⟩ ⟨⟨h₁, _⟩, _⟩ ⟨⟨h₂, _⟩, _⟩
    exact hne (h₁.symm.trans h₂)
  have hmeas : ∀ α : Fin m → Fin N, MeasurableSet (({α} ×ˢ Set.univ) ∩ E) := fun _ ↦
    MeasurableSet.of_discrete
  change (circleParkingMeasure N m p).real E = _
  rw [← hpart, measureReal_iUnion_fintype hdisj hmeas]
  have hterm : ∀ α : Fin m → Fin N,
      (circleParkingMeasure N m p).real (({α} ×ˢ Set.univ) ∩ E) =
        ((N : ℝ) ^ m)⁻¹ * circleVacantPMF p α i := fun α ↦ by
    have hrect : (({α} ×ˢ Set.univ) ∩ E) = ({α} : Set _) ×ˢ {ω | i ∉ circleOccupiedFinal α ω} := by
      ext ⟨a, ω⟩
      simp only [E, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
    rw [hrect, circleParkingMeasure_def, measureReal_prod_prod,
      ← circleVacantPMF_eq_measureReal hp α i]
    congr 1
    rw [measureReal_def, unifFinMeasure_def]
    simp [smul_apply, sum_apply, Set.indicator, Fintype.card_fin]
  simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]

/-- Under `circleParkingMeasure (n + 1) n p` (`p ∈ Set.Icc 0 1`), every spot `i : Fin (n + 1)` has
probability `1 / (n + 1)` of being the unique vacant spot after all `n` cars park. -/
theorem circleParkingMeasure_circleVacantEvent {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (i : Fin (n + 1)) :
    (circleParkingMeasure (n + 1) n p).real (circleVacantEvent n i) = 1 / ((n : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [circleVacantEvent_def, circleParkingMeasure_real_vacant (Nat.succ_pos 0) hp i]
    have h0 : ∀ α : Fin 0 → Fin 1, circleVacantPMF p α i = 1 := fun α ↦ by
      have h := sum_circleVacantPMF_fin_succ p α
      simpa [Fin.fin_one_eq_zero i] using h
    simp [h0]
  · rw [circleVacantEvent_def, circleParkingMeasure_real_vacant (Nat.succ_pos n) hp i,
      sum_circleVacantPMF_univ_fin_succ hn p i]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ n = ((n + 1 : ℝ) ^ (n - 1)) * ((n : ℝ) + 1) := by
      push_cast; rw [← pow_succ, Nat.sub_add_cancel hn]
    have hne : ((n + 1 : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by positivity)
    rw [hpow, div_mul_eq_div_div, div_self hne]

/-! ### Forward-probability invariance for `n` cars on `n` spots -/

/-- Summing `oneWayParkProb p α₀` over `Fin m → Fin n` equals summing `circleVacantPMF p α (last)`
over `Fin m → Fin (n + 1)`. -/
theorem sum_oneWayParkProb_eq_sum_circleVacantPMF_last {n m : ℕ} (p : ℝ) :
    ∑ α₀ : Fin m → Fin n, oneWayParkProb p α₀ =
      ∑ α : Fin m → Fin (n + 1), circleVacantPMF p α (Fin.last n) := by
  classical
  have hinj : Function.Injective (fun α₀ : Fin m → Fin n ↦ Fin.castSucc ∘ α₀) :=
    fun α₁ α₂ h ↦ funext fun r ↦ Fin.castSucc_inj.mp (congrFun h r)
  simp_rw [← circleVacantPMF_castSucc_last]
  rw [← Finset.sum_image (f := fun α ↦ circleVacantPMF p α (Fin.last n))
    (g := fun α₀ : Fin m → Fin n ↦ Fin.castSucc ∘ α₀) (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
  rw [Finset.mem_image] at hnot
  push Not at hnot
  rw [circleVacantPMF_def]
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  obtain ⟨α₀, hα₀, _⟩ := (last_notMem_circleOccupiedFinal_iff α ω).mp (Finset.mem_filter.mp hω).2
  exact absurd hα₀.symm (hnot α₀ (Finset.mem_univ _))

/-- **Forward-probability invariance (polynomial sum form)**: for every `n : ℕ` and every `p : ℝ`,
summing `oneWayParkProb p α` over all `α : Fin n → Fin n` equals `(n + 1) ^ (n - 1)`, completely
independent of `p`. -/
theorem sum_oneWayParkProb {n : ℕ} (p : ℝ) :
    ∑ α : Fin n → Fin n, oneWayParkProb p α = ((n + 1 : ℝ) ^ (n - 1)) := by
  rw [sum_oneWayParkProb_eq_sum_circleVacantPMF_last]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : (Finset.univ : Finset (Fin 0 → Fin 1)) = {Fin.elim0} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim α Fin.elim0
    have hu1 : (Finset.univ : Finset (Fin 1)) = {Fin.last 0} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim i (Fin.last 0)
    have h0 := sum_circleVacantPMF_fin_succ p (Fin.elim0 : Fin 0 → Fin 1)
    change ∑ i ∈ Finset.univ, circleVacantPMF p Fin.elim0 i = 1 at h0
    rw [hu1, Finset.sum_singleton] at h0
    rw [huniv, Finset.sum_singleton, h0]
    norm_num
  · exact sum_circleVacantPMF_univ_fin_succ hn p (Fin.last n)

/-- **Forward-probability invariance (one-way uniform measure form)**: for `1 ≤ n` and
`p ∈ Set.Icc 0 1`, the probability that a uniformly random `α : Fin n → Fin n` parks all `n` cars
under `oneWayParkingMeasure n n p` equals `(n + 1) ^ (n - 1) / n ^ n`. -/
theorem oneWayParkingMeasure_allPark_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (oneWayParkingMeasure n n p).real {x | OneWayAllPark x.1 x.2} =
      ((n + 1 : ℝ) ^ (n - 1)) / ((n : ℝ) ^ n) := by
  rw [oneWayParkingMeasure_real_allPark hn n hp, sum_oneWayParkProb p]

/-- Measure under `circleParkingMeasure (n + 1) m p` of preferences lying in the substreet
`Fin n`. -/
theorem circleParkingMeasure_substreet_eq {n m : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    circleParkingMeasure (n + 1) m p {x | ∀ r : Fin m, (x.1 r).1 < n} =
      ENNReal.ofReal (((n : ℝ) ^ m) / (((n : ℝ) + 1) ^ m)) := by
  classical
  have : IsProbabilityMeasure (coinVecMeasure m p) := isProbabilityMeasure_coinVecMeasure m hp
  let A : Set (Fin m → Fin (n + 1)) := {α | ∀ r : Fin m, (α r).1 < n}
  have hrect : {x : (Fin m → Fin (n + 1)) × (Fin m → Bool) | ∀ r : Fin m, (x.1 r).1 < n} =
      A ×ˢ Set.univ := by ext ⟨α, ω⟩; simp [A]
  rw [hrect, circleParkingMeasure_def, Measure.prod_prod, measure_univ, mul_one, unifFinMeasure_def]
  simp only [smul_apply, sum_apply, MeasurableSet.of_discrete, Measure.dirac_apply', smul_eq_mul]
  have hcardA : (Finset.univ.filter (· ∈ A)).card = n ^ m := by
    have hbij : (Finset.univ.filter (· ∈ A)).card = (Finset.univ : Finset (Fin m → Fin n)).card :=
      (Finset.card_bij (fun (α₀ : Fin m → Fin n) _ ↦ Fin.castSucc ∘ α₀)
        (fun α₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ (α₀ r).2⟩)
        (fun α₁ _ α₂ _ h ↦ funext fun r ↦ Fin.castSucc_inj.mp (congrFun h r))
        fun α hα ↦ by
          have hlt : ∀ r : Fin m, α r ≠ Fin.last n := fun r hr ↦
            ne_of_lt ((Finset.mem_filter.mp hα).2 r) (congrArg Fin.val hr)
          exact ⟨fun r ↦ (α r).castPred (hlt r), Finset.mem_univ _,
            funext fun r ↦ Fin.castSucc_castPred (α r) (hlt r)⟩).symm
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsum' : (∑ x : Fin m → Fin (n + 1), A.indicator (1 : (Fin m → Fin (n + 1)) → ℝ≥0∞) x) =
      ((n : ℝ≥0∞) ^ m) := by
    have hs : (∑ x : Fin m → Fin (n + 1), A.indicator (1 : (Fin m → Fin (n + 1)) → ℝ≥0∞) x) =
        ∑ x : Fin m → Fin (n + 1), if x ∈ A then (1 : ℝ≥0∞) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
    rw [hs, ← Finset.sum_filter, Finset.sum_const, hcardA, nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [hsum', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hn_pos.le,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    div_eq_mul_inv, mul_comm]

/-- **Forward-probability invariance (circular conditional probability form)**: under
`circleParkingMeasure (n + 1) n p` conditioned on `α` taking values in `Fin n` (`α ∈ [n]^n`), the
probability of leaving `Fin.last n` vacant equals `(n + 1) ^ (n - 1) / n ^ n`. -/
theorem circleParkingMeasure_cond_vacantLast_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    ((circleParkingMeasure (n + 1) n p)[|{x | ∀ r : Fin n, (x.1 r).1 < n}]).real
        (circleVacantEvent n (Fin.last n)) =
      ((n + 1 : ℝ) ^ (n - 1)) / ((n : ℝ) ^ n) := by
  let μ := circleParkingMeasure (n + 1) n p
  let S : Set ((Fin n → Fin (n + 1)) × (Fin n → Bool)) := {x | ∀ r : Fin n, (x.1 r).1 < n}
  have : IsProbabilityMeasure μ := isProbabilityMeasure_circleParkingMeasure (Nat.succ_pos n) n hp
  have hsub : circleVacantEvent n (Fin.last n) ⊆ S := by
    intro x hx r
    obtain ⟨α₀, hα₀, _⟩ := (last_notMem_circleOccupiedFinal_iff x.1 x.2).mp hx
    have hr := congrArg Fin.val (congrFun hα₀ r)
    simpa using hr.trans_lt (α₀ r).2
  have hinter : S ∩ circleVacantEvent n (Fin.last n) = circleVacantEvent n (Fin.last n) :=
    Set.inter_eq_self_of_subset_right hsub
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hS_eq : μ S = ENNReal.ofReal (((n : ℝ) ^ n) / (((n : ℝ) + 1) ^ n)) :=
    circleParkingMeasure_substreet_eq hn hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio_pos : 0 < ((n : ℝ) ^ n) / (((n : ℝ) + 1) ^ n) := by positivity
  rw [measureReal_def, ProbabilityTheory.cond_apply hS_meas, hinter, ENNReal.toReal_mul,
    ← measureReal_def, circleParkingMeasure_circleVacantEvent hp (Fin.last n), hS_eq,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hratio_pos.le, inv_div]
  have hpow : ((n : ℝ) + 1) ^ n = ((n + 1 : ℝ) ^ (n - 1)) * ((n : ℝ) + 1) := by
    rw [show (n : ℝ) + 1 = (n + 1 : ℝ) by ring, ← pow_succ, Nat.sub_add_cancel hn]
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hn1_ne, pow_ne_zero n hn_pos.ne']

end Papers.arxiv_2211_00536
