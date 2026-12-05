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

public import Papers.arxiv_2206_11413.IntervalExchangeMove3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential Function and Weight Conservation for Accelerated IET Induction

This module defines the integer potential `Θ = (∏ ℓᵢ)² / max(a, b)`, strict termination measure
`ietMeasure`, and conserved total weight `totalWeight = ∑ ℓᵢ wᵢ` for accelerated first-return
induction, and proves strict measure decrease and weight conservation across Moves 0, 1, 2, 3a,
and 3b.

## Main definitions

* `Papers.arxiv_2206_11413.bandProd`, `rightMaxLen`, `ietPotential`, `ietMeasure`,
  `totalWeight`.

## Main results

* `Papers.arxiv_2206_11413.ietMeasure_init_le_fuel`: initial measure is `≤ ietFuel m M`.
* `Papers.arxiv_2206_11413.move0_measure_lt`, `move1_measure_lt`, `move2_measure_lt`,
  `move3a_measure_lt`, `move3b_measure_lt`: strict measure drop per reduction move.
* `Papers.arxiv_2206_11413.totalWeight_move0_le`, `totalWeight_move1_eq`,
  `totalWeight_move2_eq`, `totalWeight_move3a_eq`, `totalWeight_move3b_eq`: total weight
  conservation (bounding every intermediate band weight by `M₀`).
-/

public section

namespace Papers.arxiv_2206_11413

/-! ### Potential Function, Measure, and Total Weight -/

/-- Product of all band lengths in a weighted band list. -/
@[expose] def bandProd (bands : List WeightedBand) : ℕ :=
  (bands.map fun b => b.len).prod

/-- Maximum length of the rightmost source and rightmost target bands. -/
@[expose] def rightMaxLen (M : ℕ) (bands : List WeightedBand) : ℕ :=
  match findRightSrc M bands, findRightTgt M bands with
  | some bA, some bB => max bA.len bB.len
  | _, _ => 1

/-- Integer potential `Θ = (∏ ℓᵢ)² / max(a, b)` for accelerated first-return induction. -/
@[expose] def ietPotential (M : ℕ) (bands : List WeightedBand) : ℕ :=
  (bandProd bands * bandProd bands) / rightMaxLen M bands

/-- Strict termination measure `k + ⌊log₂ Θ⌋ + 1` (or `0` when done). -/
@[expose] def ietMeasure (st : AdvanceState) : ℕ :=
  if st.done then 0
  else st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) + 1

theorem ietMeasure_eq (st : AdvanceState) :
    ietMeasure st =
      if st.done then 0
      else st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) + 1 := rfl

theorem ietMeasure_of_done {st : AdvanceState} (hd : st.done = true) :
    ietMeasure st = 0 := by
  simp [ietMeasure, hd]

theorem ietMeasure_of_not_done {st : AdvanceState} (hd : st.done = false) :
    ietMeasure st = st.bands.length + Nat.log 2 (ietPotential st.rangeLen st.bands) + 1 := by
  simp [ietMeasure, hd]

/-- Total weighted band length `∑ ℓᵢ wᵢ`, conserved across reduction moves. -/
@[expose] def totalWeight (bands : List WeightedBand) : ℕ :=
  (bands.map fun b => b.len * b.weight).sum

/-! ### Generic `flatMap` and Permutation Helpers -/

private theorem bandProd_append (l₁ l₂ : List WeightedBand) :
    bandProd (l₁ ++ l₂) = bandProd l₁ * bandProd l₂ := by
  simp [bandProd]

private theorem bandProd_flatMap (l : List WeightedBand) (f : WeightedBand → List WeightedBand) :
    bandProd (l.flatMap f) = (l.map fun b => bandProd (f b)).prod := by
  induction l with
  | nil => simp [bandProd]
  | cons c cs ih => simp [List.flatMap_cons, bandProd_append, ih]

private theorem totalWeight_append (l₁ l₂ : List WeightedBand) :
    totalWeight (l₁ ++ l₂) = totalWeight l₁ + totalWeight l₂ := by
  simp [totalWeight]

private theorem totalWeight_flatMap (l : List WeightedBand)
    (f : WeightedBand → List WeightedBand) :
    totalWeight (l.flatMap f) = (l.map fun b => totalWeight (f b)).sum := by
  induction l with
  | nil => simp [totalWeight]
  | cons c cs ih => simp [List.flatMap_cons, totalWeight_append, ih]

private theorem bandProd_pos {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) : 0 < bandProd bands := by
  have h : ∀ l : List WeightedBand, (∀ b ∈ l, 0 < b.len) → 0 < bandProd l := by
    intro l
    induction l with
    | nil => intro _; simp [bandProd]
    | cons c cs ih =>
      intro hpos
      simp only [bandProd, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (hpos c List.mem_cons_self)
        (ih fun b hb => hpos b (List.mem_cons_of_mem _ hb))
  exact h bands hv.len_pos

private theorem bandProd_le_pow {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) : bandProd bands ≤ M ^ bands.length := by
  have h : ∀ l : List WeightedBand, (∀ b ∈ l, b.len ≤ M) → bandProd l ≤ M ^ l.length := by
    intro l
    induction l with
    | nil => intro _; simp [bandProd]
    | cons c cs ih =>
      intro hle
      simp only [bandProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hle c List.mem_cons_self)
        (ih fun b hb => hle b (List.mem_cons_of_mem _ hb))
  exact h bands fun b hb => by have := hv.src_le b hb; omega

private theorem len_dvd_bandProd {b : WeightedBand} {bands : List WeightedBand}
    (hb : b ∈ bands) : b.len ∣ bandProd bands := by
  induction bands with
  | nil => cases hb
  | cons c cs ih =>
    simp only [bandProd, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hb with rfl | hcs
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hcs) _

private theorem bandProd_flip (bands : List WeightedBand) :
    bandProd (bands.map WeightedBand.flip) = bandProd bands := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [bandProd, List.map_cons, List.prod_cons, WeightedBand.flip_len] at ih ⊢
    rw [ih]

private theorem findRightSrc_flip (M : ℕ) (bands : List WeightedBand) :
    findRightSrc M (bands.map WeightedBand.flip) =
      (findRightTgt M bands).map WeightedBand.flip := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [findRightSrc_cons, findRightTgt_cons, List.map_cons, WeightedBand.flip_srcStart,
      WeightedBand.flip_len]
    split_ifs <;> simp [ih]

private theorem findRightTgt_flip (M : ℕ) (bands : List WeightedBand) :
    findRightTgt M (bands.map WeightedBand.flip) =
      (findRightSrc M bands).map WeightedBand.flip := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [findRightSrc_cons, findRightTgt_cons, List.map_cons, WeightedBand.flip_tgtStart,
      WeightedBand.flip_len]
    split_ifs <;> simp [ih]

private theorem rightMaxLen_flip (M : ℕ) (bands : List WeightedBand) :
    rightMaxLen M (bands.map WeightedBand.flip) = rightMaxLen M bands := by
  simp only [rightMaxLen, findRightSrc_flip, findRightTgt_flip]
  cases findRightSrc M bands <;> cases findRightTgt M bands <;>
    simp [WeightedBand.flip_len, max_comm]

private theorem ietPotential_flip (M : ℕ) (bands : List WeightedBand) :
    ietPotential M (bands.map WeightedBand.flip) = ietPotential M bands := by
  simp only [ietPotential, bandProd_flip, rightMaxLen_flip]

private theorem rightMaxLen_spec {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M) :
    ∃ bA ∈ bands, ∃ bB ∈ bands,
      bA.srcStart + bA.len = M ∧ bB.tgtStart + bB.len = M ∧
      rightMaxLen M bands = max bA.len bB.len ∧
      0 < rightMaxLen M bands ∧
      rightMaxLen M bands ∣ bandProd bands ∧
      0 < ietPotential M bands := by
  obtain ⟨bA, hbA, hfA, hsA, _⟩ := findRightSrc_spec hv hM
  obtain ⟨bB, hbB, hfB, htB, _⟩ := findRightTgt_spec hv hM
  have hrm : rightMaxLen M bands = max bA.len bB.len := by simp [rightMaxLen, hfA, hfB]
  have ha := hv.len_pos bA hbA
  have hb := hv.len_pos bB hbB
  have hpos : 0 < rightMaxLen M bands := by rw [hrm]; omega
  have hdvd : rightMaxLen M bands ∣ bandProd bands := by
    rw [hrm]
    rcases le_total bA.len bB.len with hle | hle
    · rw [max_eq_right hle]; exact len_dvd_bandProd hbB
    · rw [max_eq_left hle]; exact len_dvd_bandProd hbA
  have hbp := bandProd_pos hv
  have hle_bp : rightMaxLen M bands ≤ bandProd bands := Nat.le_of_dvd hbp hdvd
  have hpot : 0 < ietPotential M bands := by
    simp only [ietPotential]
    exact Nat.div_pos (le_trans hle_bp (Nat.le_mul_of_pos_right _ hbp)) hpos
  exact ⟨bA, hbA, bB, hbB, hsA, htB, hrm, hpos, hdvd, hpot⟩

private theorem ietPotential_le_of_mul_le {M M' : ℕ} {bands bands' : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M)
    (hmul : rightMaxLen M bands * (bandProd bands' * bandProd bands') ≤
      rightMaxLen M' bands' * (bandProd bands * bandProd bands)) :
    ietPotential M' bands' ≤ ietPotential M bands := by
  obtain ⟨_, _, _, _, _, _, _, hL_pos, hL_dvd, _⟩ := rightMaxLen_spec hv hM
  have hL_dvd2 : rightMaxLen M bands ∣ bandProd bands * bandProd bands :=
    dvd_mul_of_dvd_left hL_dvd _
  simp only [ietPotential]
  have h1 : rightMaxLen M bands * (bandProd bands' * bandProd bands') ≤
      rightMaxLen M bands * (rightMaxLen M' bands' *
        (bandProd bands * bandProd bands / rightMaxLen M bands)) := by
    calc rightMaxLen M bands * (bandProd bands' * bandProd bands')
        ≤ rightMaxLen M' bands' * (bandProd bands * bandProd bands) := hmul
      _ = rightMaxLen M' bands' *
            (rightMaxLen M bands * (bandProd bands * bandProd bands / rightMaxLen M bands)) := by
          rw [Nat.mul_div_cancel' hL_dvd2]
      _ = rightMaxLen M bands * (rightMaxLen M' bands' *
            (bandProd bands * bandProd bands / rightMaxLen M bands)) := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 hL_pos
  exact Nat.div_le_of_le_mul h2

private theorem two_mul_ietPotential_le {M M' : ℕ} {bands bands' : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M)
    (hL'_pos : 0 < rightMaxLen M' bands')
    (hmul : 2 * rightMaxLen M bands * (bandProd bands' * bandProd bands') ≤
      rightMaxLen M' bands' * (bandProd bands * bandProd bands)) :
    2 * ietPotential M' bands' ≤ ietPotential M bands := by
  obtain ⟨_, _, _, _, _, _, _, hL_pos, hL_dvd, _⟩ := rightMaxLen_spec hv hM
  have hL_dvd2 : rightMaxLen M bands ∣ bandProd bands * bandProd bands :=
    dvd_mul_of_dvd_left hL_dvd _
  simp only [ietPotential]
  have h1 : rightMaxLen M bands * (2 * (bandProd bands' * bandProd bands')) ≤
      rightMaxLen M bands * (rightMaxLen M' bands' *
        (bandProd bands * bandProd bands / rightMaxLen M bands)) := by
    calc rightMaxLen M bands * (2 * (bandProd bands' * bandProd bands'))
        = 2 * rightMaxLen M bands * (bandProd bands' * bandProd bands') := by ring
      _ ≤ rightMaxLen M' bands' * (bandProd bands * bandProd bands) := hmul
      _ = rightMaxLen M' bands' *
            (rightMaxLen M bands * (bandProd bands * bandProd bands / rightMaxLen M bands)) := by
          rw [Nat.mul_div_cancel' hL_dvd2]
      _ = rightMaxLen M bands * (rightMaxLen M' bands' *
            (bandProd bands * bandProd bands / rightMaxLen M bands)) := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 hL_pos
  have h3 : 2 * (bandProd bands' * bandProd bands' / rightMaxLen M' bands') *
      rightMaxLen M' bands' ≤
      (bandProd bands * bandProd bands / rightMaxLen M bands) * rightMaxLen M' bands' := by
    calc 2 * (bandProd bands' * bandProd bands' / rightMaxLen M' bands') * rightMaxLen M' bands'
        = 2 * ((bandProd bands' * bandProd bands' / rightMaxLen M' bands') *
            rightMaxLen M' bands') := by ring
      _ ≤ 2 * (bandProd bands' * bandProd bands') :=
          Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ rightMaxLen M' bands' * (bandProd bands * bandProd bands / rightMaxLen M bands) := h2
      _ = (bandProd bands * bandProd bands / rightMaxLen M bands) * rightMaxLen M' bands' :=
          mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h3 hL'_pos

private theorem log_lt_of_two_mul_le {a b : ℕ} (ha : 0 < a) (h : 2 * a ≤ b) :
    Nat.log 2 a < Nat.log 2 b := by
  have h1 : Nat.log 2 (2 * a) = Nat.log 2 a + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have h2 : Nat.log 2 (2 * a) ≤ Nat.log 2 b := Nat.log_mono_right h
  omega

private theorem four_mul_le_add_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

/-- Initial measure is bounded above by `ietFuel bands.length M`. -/
theorem ietMeasure_init_le_fuel {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (x K : ℕ) :
    ietMeasure { bands := bands, rangeLen := M, pos := x, budget := K,
                 done := false, stack := [] } ≤ ietFuel bands.length M := by
  simp only [ietMeasure, ietFuel_eq, Bool.false_eq_true, ↓reduceIte]
  have hbp := bandProd_le_pow hv
  have hpot : ietPotential M bands ≤ M ^ (2 * bands.length) := by
    simp only [ietPotential]
    calc (bandProd bands * bandProd bands) / rightMaxLen M bands
        ≤ bandProd bands * bandProd bands := Nat.div_le_self _ _
      _ ≤ M ^ bands.length * M ^ bands.length := Nat.mul_le_mul hbp hbp
      _ = M ^ (2 * bands.length) := by rw [← pow_add, two_mul]
  have hlog : Nat.log 2 (M ^ (2 * bands.length)) ≤ 2 * bands.length * (Nat.log 2 M + 1) := by
    rcases Nat.eq_zero_or_pos bands.length with hk0 | hkpos
    · simp [hk0]
    · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · rw [hM0, zero_pow (by omega)]; simp
      · have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega) M
        have hpow : M ^ (2 * bands.length) < 2 ^ (2 * bands.length * (Nat.log 2 M + 1)) := by
          calc M ^ (2 * bands.length)
              < (2 ^ (Nat.log 2 M + 1)) ^ (2 * bands.length) :=
                pow_lt_pow_left₀ hlt (Nat.zero_le M)
                  (Nat.mul_ne_zero (show (2 : ℕ) ≠ 0 by decide) (Nat.ne_of_gt hkpos))
            _ = 2 ^ ((Nat.log 2 M + 1) * (2 * bands.length)) := (pow_mul _ _ _).symm
            _ = 2 ^ (2 * bands.length * (Nat.log 2 M + 1)) := by rw [mul_comm]
        have hne0 : M ^ (2 * bands.length) ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hMpos)
        have hlt_log := Nat.log_lt_of_lt_pow hne0 hpow
        omega
  have hmono : Nat.log 2 (ietPotential M bands) ≤ Nat.log 2 (M ^ (2 * bands.length)) :=
    Nat.log_mono_right hpot
  omega

/-! ### Concise Permutation-Based Product and Length Lemmas -/

private theorem bandProd_filter_ne {bands : List WeightedBand} (hnd : bands.Nodup)
    {bA : WeightedBand} (hbA : bA ∈ bands) {M : ℕ}
    (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA) :
    bandProd (bands.filter fun bd => decide (bd.srcStart + bd.len ≠ M)) * bA.len =
      bandProd bands := by
  have hperm := List.perm_cons_erase hbA
  have hnd' : (bA :: bands.erase bA).Nodup := hperm.nodup_iff.mp hnd
  rw [List.nodup_cons] at hnd'
  have hfilt_eq : List.Perm (bands.filter fun bd => decide (bd.srcStart + bd.len ≠ M))
      (bands.erase bA) := by
    have h1 := hperm.filter (fun bd => decide (bd.srcStart + bd.len ≠ M))
    simp only [List.filter_cons, hsA, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte] at h1
    have h2 : (bands.erase bA).filter (fun bd => decide (bd.srcStart + bd.len ≠ M)) =
        bands.erase bA :=
      List.filter_eq_self.mpr fun d hd => by
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not]
        intro hdeq
        exact hnd'.1 (huniqA d (List.mem_of_mem_erase hd) hdeq ▸ hd)
    rw [h2] at h1
    exact h1
  have hp1 : bandProd (bands.filter fun bd => decide (bd.srcStart + bd.len ≠ M)) =
      bandProd (bands.erase bA) := (hfilt_eq.map _).prod_eq
  have hp2 : bandProd bands = bA.len * bandProd (bands.erase bA) :=
    (hperm.map _).prod_eq
  rw [hp1, hp2, mul_comm]

private theorem bandProd_move1 {bands : List WeightedBand} (hnd : bands.Nodup)
    {bA : WeightedBand} (hbA : bA ∈ bands) {M R q rem wA : ℕ}
    (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA) :
    (rem = 0 → bandProd (move1Bands bands M R q rem wA) * bA.len = bandProd bands) ∧
    (0 < rem → bandProd (move1Bands bands M R q rem wA) * bA.len = bandProd bands * rem) := by
  have hperm := List.perm_cons_erase hbA
  have hnd' : (bA :: bands.erase bA).Nodup := hperm.nodup_iff.mp hnd
  rw [List.nodup_cons] at hnd'
  let f : WeightedBand → List WeightedBand := fun b =>
    if b.srcStart + b.len = M then
      if 0 < rem then [{ b with len := rem }] else []
    else if M - R ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - q * R, weight := b.weight + q * wA }]
    else [b]
  have htail : (bands.erase bA).map (fun b => bandProd (f b)) =
      (bands.erase bA).map (fun b => b.len) := by
    apply List.map_congr_left
    intro b hb
    have hne : b.srcStart + b.len ≠ M := fun heq =>
      hnd'.1 (huniqA b (List.mem_of_mem_erase hb) heq ▸ hb)
    simp only [f, hne, ↓reduceIte]
    split_ifs <;> simp [bandProd]
  have hmain : bandProd (move1Bands bands M R q rem wA) =
      bandProd (f bA) * bandProd (bands.erase bA) := by
    change bandProd (bands.flatMap f) = _
    rw [bandProd_flatMap, (hperm.map (fun b => bandProd (f b))).prod_eq, List.map_cons,
      List.prod_cons, htail]
    rfl
  have hfull : bandProd bands = bA.len * bandProd (bands.erase bA) := (hperm.map _).prod_eq
  rw [hmain, hfull]
  constructor <;> intro hrm
  · simp [f, hsA, hrm, bandProd]; ring
  · simp [f, hsA, hrm, bandProd]; ring

private theorem move3a_len_and_prod {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (ha_lt_R : bA.len < M - (bA.tgtStart + bA.len)) :
    let cut := M - bA.len
    let newBands := move3aBands bands M cut bA.tgtStart bA.weight
    ((∀ c ∈ bands, c.tgtStart + c.len ≤ cut ∨ cut ≤ c.tgtStart) →
      newBands.length + 1 = bands.length ∧
      bandProd newBands * bA.len = bandProd bands) ∧
    (∀ c₀ ∈ bands, c₀.tgtStart < cut → cut < c₀.tgtStart + c₀.len →
      newBands.length = bands.length ∧
      bandProd newBands * bA.len * c₀.len =
        bandProd bands * (cut - c₀.tgtStart) * (c₀.tgtStart + c₀.len - cut)) := by
  intro cut newBands
  let f : WeightedBand → List WeightedBand := fun b =>
    if b.srcStart + b.len = M then []
    else if b.tgtStart + b.len ≤ cut then [b]
    else if cut ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - cut + bA.tgtStart, weight := b.weight + bA.weight }]
    else
      let leftLen := cut - b.tgtStart
      let rightLen := b.tgtStart + b.len - cut
      [ { b with len := leftLen },
        { srcStart := b.srcStart + leftLen, tgtStart := bA.tgtStart,
          len := rightLen, weight := b.weight + bA.weight } ]
  have hpermA := List.perm_cons_erase hbA
  have hndA : (bA :: bands.erase bA).Nodup := hpermA.nodup_iff.mp hv.nodup
  rw [List.nodup_cons] at hndA
  have hflen1 : ∀ b ∈ bands.erase bA, (b.tgtStart + b.len ≤ cut ∨ cut ≤ b.tgtStart) →
      (f b).length = 1 ∧ bandProd (f b) = b.len := by
    intro b hb hns
    have hne : b.srcStart + b.len ≠ M := fun heq =>
      hndA.1 (huniqA b (List.mem_of_mem_erase hb) heq ▸ hb)
    simp only [f, hne, ↓reduceIte]
    rcases hns with hle | hge
    · simp [hle, bandProd]
    · by_cases hle : b.tgtStart + b.len ≤ cut <;> simp [hle, hge, bandProd]
  have hlen_fm : newBands.length = (bands.map fun b => (f b).length).sum := List.length_flatMap
  have hprod_fm : bandProd newBands = (bands.map fun b => bandProd (f b)).prod :=
    bandProd_flatMap bands f
  constructor
  · intro hno
    have hl : (bands.erase bA).map (fun b => (f b).length) =
        (bands.erase bA).map (fun _ => 1) :=
      List.map_congr_left fun b hb => (hflen1 b hb (hno b (List.mem_of_mem_erase hb))).1
    have hp : (bands.erase bA).map (fun b => bandProd (f b)) =
        (bands.erase bA).map (fun b => b.len) :=
      List.map_congr_left fun b hb => (hflen1 b hb (hno b (List.mem_of_mem_erase hb))).2
    have hlen : newBands.length = (bands.erase bA).length := by
      rw [hlen_fm, (hpermA.map _).sum_eq, List.map_cons, List.sum_cons, hl]
      simp [f, hsA]
    have hblen : bands.length = (bands.erase bA).length + 1 := by
      simpa using hpermA.length_eq
    have hprod : bandProd newBands = bandProd (bands.erase bA) := by
      rw [hprod_fm, (hpermA.map _).prod_eq, List.map_cons, List.prod_cons, hp]
      simp [f, hsA, bandProd]
    have hfull : bandProd bands = bA.len * bandProd (bands.erase bA) := (hpermA.map _).prod_eq
    exact ⟨by omega, by rw [hprod, hfull, mul_comm]⟩
  · intro c₀ hc₀ hc₀l hc₀r
    have hc₀_ne_A : c₀ ≠ bA := fun h => by rw [h] at hc₀r; omega
    have hc₀_er : c₀ ∈ bands.erase bA := (List.mem_erase_of_ne hc₀_ne_A).mpr hc₀
    have hpermC := List.perm_cons_erase hc₀_er
    have hndC : (c₀ :: (bands.erase bA).erase c₀).Nodup := hpermC.nodup_iff.mp hndA.2
    rw [List.nodup_cons] at hndC
    have hpermAC : List.Perm bands (bA :: c₀ :: (bands.erase bA).erase c₀) :=
      hpermA.trans (List.Perm.cons bA hpermC)
    set rest := (bands.erase bA).erase c₀
    have hrest_ns : ∀ b ∈ rest, b.tgtStart + b.len ≤ cut ∨ cut ≤ b.tgtStart := by
      intro b hb
      by_contra hnot; push Not at hnot
      have hb_in : b ∈ bands := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
      have hne : b ≠ c₀ := fun h => hndC.1 (h ▸ hb)
      exact hv.tgt_disjoint_mem hb_in hc₀ hne (y := cut)
        ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, hnot.1⟩,
         (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, hc₀r⟩⟩
    have hl : rest.map (fun b => (f b).length) = rest.map (fun _ => 1) :=
      List.map_congr_left fun b hb =>
        (hflen1 b (List.mem_of_mem_erase hb) (hrest_ns b hb)).1
    have hp : rest.map (fun b => bandProd (f b)) = rest.map (fun b => b.len) :=
      List.map_congr_left fun b hb =>
        (hflen1 b (List.mem_of_mem_erase hb) (hrest_ns b hb)).2
    have hc₀_src_ne : c₀.srcStart + c₀.len ≠ M := fun heq => hc₀_ne_A (huniqA c₀ hc₀ heq)
    have hc1 : ¬ (c₀.tgtStart + c₀.len ≤ cut) := by omega
    have hc2 : ¬ (cut ≤ c₀.tgtStart) := by omega
    have hfc₀_len : (f c₀).length = 2 := by simp [f, hc₀_src_ne, hc1, hc2]
    have hfc₀_prod : bandProd (f c₀) = (cut - c₀.tgtStart) * (c₀.tgtStart + c₀.len - cut) := by
      simp [f, hc₀_src_ne, hc1, hc2, bandProd]
    have hlen : newBands.length = rest.length + 2 := by
      rw [hlen_fm, (hpermAC.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, hl, hfc₀_len]
      simp [f, hsA]; omega
    have hblen : bands.length = rest.length + 2 := by simpa using hpermAC.length_eq
    have hprod : bandProd newBands =
        (cut - c₀.tgtStart) * (c₀.tgtStart + c₀.len - cut) * bandProd rest := by
      rw [hprod_fm, (hpermAC.map _).prod_eq, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, hp, hfc₀_prod]
      simp [f, hsA, bandProd]
    have hfull : bandProd bands = bA.len * (c₀.len * bandProd rest) := by
      simpa [bandProd] using (hpermAC.map fun b => b.len).prod_eq
    refine ⟨by omega, ?_⟩
    rw [hprod, hfull]; ring

/-! ### Measure Drop Lemmas for Moves 0–3 -/

private theorem eq_of_src_end_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M) {b₁ b₂ : WeightedBand}
    (h₁ : b₁ ∈ bands) (h₂ : b₂ ∈ bands)
    (he₁ : b₁.srcStart + b₁.len = M) (he₂ : b₂.srcStart + b₂.len = M) : b₁ = b₂ := by
  by_contra hne
  have hp₁ := hv.len_pos b₁ h₁
  have hp₂ := hv.len_pos b₂ h₂
  exact hv.src_disjoint_mem h₁ h₂ hne (x := M - 1)
    ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
     (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩

private theorem eq_of_tgt_end_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hM : 0 < M) {b₁ b₂ : WeightedBand}
    (h₁ : b₁ ∈ bands) (h₂ : b₂ ∈ bands)
    (he₁ : b₁.tgtStart + b₁.len = M) (he₂ : b₂.tgtStart + b₂.len = M) : b₁ = b₂ := by
  by_contra hne
  have hp₁ := hv.len_pos b₁ h₁
  have hp₂ := hv.len_pos b₂ h₂
  exact hv.tgt_disjoint_mem h₁ h₂ hne (y := M - 1)
    ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
     (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩

private theorem mul_sq_le_one_mul_sq {a p : ℕ} (ha : 0 < a) :
    a * (p * p) ≤ 1 * (p * a * (p * a)) := by
  have hsq : a ≤ a * a := Nat.le_mul_of_pos_right _ ha
  calc a * (p * p)
      ≤ (a * a) * (p * p) := Nat.mul_le_mul_right _ hsq
    _ = 1 * (p * a * (p * a)) := by ring

/-- Strict measure decrease for Move 0 (`bA = bB`). -/
theorem move0_measure_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M) (htA : bA.tgtStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hcut_pos : 0 < M - bA.len) :
    let cut := M - bA.len
    let newBands := bands.filter fun bd => decide (bd.srcStart + bd.len ≠ M)
    newBands.length + Nat.log 2 (ietPotential cut newBands) <
      bands.length + Nat.log 2 (ietPotential M bands) := by
  intro cut newBands
  obtain ⟨hv', _, hlen⟩ := move0_valid hv hbA hsA htA huniqA
  have hM : 0 < M := by have := hv.len_pos bA hbA; omega
  obtain ⟨bA0, hbA0, bB0, hbB0, hsA0, htB0, hrm, _, _, _⟩ := rightMaxLen_spec hv hM
  obtain ⟨_, _, _, _, _, _, _, hL'_pos, _, _⟩ := rightMaxLen_spec hv' hcut_pos
  have hbA0_eq : bA0 = bA := huniqA bA0 hbA0 hsA0
  have hbB0_eq : bB0 = bA := eq_of_tgt_end_eq hv hM hbB0 hbA htB0 htA
  have hL_eq : rightMaxLen M bands = bA.len := by rw [hrm, hbA0_eq, hbB0_eq, max_self]
  have hbp := bandProd_filter_ne hv.nodup hbA hsA huniqA
  have hpot_le : ietPotential cut newBands ≤ ietPotential M bands := by
    apply ietPotential_le_of_mul_le hv hM
    rw [hL_eq]
    have h1 := mul_sq_le_one_mul_sq (p := bandProd newBands) (hv.len_pos bA hbA)
    rw [hbp] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hL'_pos)
  have hlog_le : Nat.log 2 (ietPotential cut newBands) ≤ Nat.log 2 (ietPotential M bands) :=
    Nat.log_mono_right hpot_le
  dsimp only [cut, newBands] at hlen hlog_le ⊢
  omega

/-- Strict measure decrease for Move 1 (`R ≤ a`). -/
theorem move1_measure_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA bB : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (htA_lt : bA.tgtStart + bA.len < M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hRa : M - (bA.tgtStart + bA.len) ≤ bA.len) :
    let R := M - (bA.tgtStart + bA.len)
    let q := bA.len / R
    let rem := bA.len % R
    let cut := M - q * R
    let newBands := move1Bands bands M R q rem bA.weight
    newBands.length + Nat.log 2 (ietPotential cut newBands) <
      bands.length + Nat.log 2 (ietPotential M bands) := by
  intro R q rem cut newBands
  have hR_pos : 0 < R := by omega
  have ha_pos := hv.len_pos bA hbA
  have hb_pos := hv.len_pos bB hbB
  have hdiv : q * R + rem = bA.len := by
    dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hrem_lt : rem < R := Nat.mod_lt _ hR_pos
  have hq_pos : 0 < q := Nat.div_pos hRa hR_pos
  have hM : 0 < M := by omega
  have hcut_pos : 0 < cut := by omega
  have hmv := move1_valid hv hbA hsA htA_lt huniqA hRa
  have hv' : IsValidWeightedIET cut newBands := hmv.1
  have hlen0 : rem = 0 → newBands.length + 1 = bands.length := hmv.2.2.1
  have hlen1 : 0 < rem → newBands.length = bands.length := hmv.2.2.2
  clear hmv
  obtain ⟨bA0, hbA0, bB0, hbB0, hsA0, htB0, hrm, _, _, _⟩ := rightMaxLen_spec hv hM
  have hbA0_eq : bA0 = bA := huniqA bA0 hbA0 hsA0
  have hbB0_eq : bB0 = bB := huniqB bB0 hbB0 htB0
  have hL_eq : rightMaxLen M bands = max bA.len bB.len := by rw [hrm, hbA0_eq, hbB0_eq]
  obtain ⟨bA', hbA', bB', hbB', hsA', htB', hrm', hL'_pos, _, hpot'_pos⟩ :=
    rightMaxLen_spec hv' hcut_pos
  have hbB_ne_A : bB ≠ bA := fun h => by rw [h] at htB; omega
  have hbB_src_ne : bB.srcStart + bB.len ≠ M := fun h => hbB_ne_A (huniqA bB hbB h)
  have hbB_tgt_ge : M - R ≤ bB.tgtStart := by
    by_contra hlt; push Not at hlt
    exact hv.tgt_disjoint_mem hbB hbA hbB_ne_A (y := bA.tgtStart + bA.len - 1)
      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
  let bB_new : WeightedBand :=
    { bB with tgtStart := bB.tgtStart - q * R, weight := bB.weight + q * bA.weight }
  have hbB_new_mem : bB_new ∈ newBands :=
    List.mem_flatMap.mpr ⟨bB, hbB, by simp [hbB_src_ne, hbB_tgt_ge, bB_new]⟩
  have hqR_le : q * R ≤ M - R := by omega
  have hbB_new_end : bB_new.tgtStart + bB_new.len = cut := by dsimp [bB_new, cut]; omega
  have hbB'_eq : bB' = bB_new :=
    eq_of_tgt_end_eq (M := cut) hv' hcut_pos hbB' hbB_new_mem htB' hbB_new_end
  have hb_le_L' : bB.len ≤ rightMaxLen cut newBands := by
    rw [hrm', hbB'_eq]; exact le_max_right _ _
  obtain ⟨hbp0, hbp1⟩ := bandProd_move1 hv.nodup hbA hsA huniqA (R := R) (q := q)
    (rem := rem) (wA := bA.weight)
  rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
  · have hlen : newBands.length + 1 = bands.length := hlen0 hrem0
    have hbp := hbp0 hrem0
    have hpot_le : ietPotential cut newBands ≤ ietPotential M bands := by
      apply ietPotential_le_of_mul_le hv hM
      rw [hL_eq]
      rcases le_total bA.len bB.len with hab | hba
      · rw [max_eq_right hab]
        have h1 : bandProd newBands ≤ bandProd bands := by
          rw [← hbp]; exact Nat.le_mul_of_pos_right _ ha_pos
        exact Nat.mul_le_mul hb_le_L' (Nat.mul_le_mul h1 h1)
      · rw [max_eq_left hba]
        have h1 := mul_sq_le_one_mul_sq (p := bandProd newBands) ha_pos
        rw [hbp] at h1
        exact le_trans h1 (Nat.mul_le_mul_right _ hL'_pos)
    have hlog : Nat.log 2 (ietPotential cut newBands) ≤ Nat.log 2 (ietPotential M bands) :=
      Nat.log_mono_right hpot_le
    omega
  · have hlen : newBands.length = bands.length := hlen1 hrem_pos
    have hbp := hbp1 hrem_pos
    have h2rem : 2 * rem ≤ bA.len := by
      have : R ≤ q * R := Nat.le_mul_of_pos_left R hq_pos
      omega
    let bA_new : WeightedBand := { bA with len := rem }
    have hbA_new_mem : bA_new ∈ newBands :=
      List.mem_flatMap.mpr ⟨bA, hbA, by simp [hsA, hrem_pos, bA_new]⟩
    have hbA_new_end : bA_new.srcStart + bA_new.len = cut := by
      change bA.srcStart + rem = M - q * R
      exact Nat.eq_sub_of_add_eq (by rw [add_assoc, add_comm rem, hdiv, hsA])
    have hbA'_eq : bA' = bA_new :=
      eq_of_src_end_eq (M := cut) hv' hcut_pos hbA' hbA_new_mem hsA' hbA_new_end
    have hrem_le_L' : rem ≤ rightMaxLen cut newBands := by
      rw [hrm', hbA'_eq]; exact le_max_left _ _
    have htwo : 2 * ietPotential cut newBands ≤ ietPotential M bands := by
      apply two_mul_ietPotential_le hv hM hL'_pos
      rw [hL_eq]
      have ha2_pos : 0 < bA.len * bA.len := Nat.mul_pos ha_pos ha_pos
      apply Nat.le_of_mul_le_mul_right _ ha2_pos
      have hlhs : 2 * max bA.len bB.len * (bandProd newBands * bandProd newBands) *
          (bA.len * bA.len) =
          2 * max bA.len bB.len * (rem * rem) * (bandProd bands * bandProd bands) := by
        calc 2 * max bA.len bB.len * (bandProd newBands * bandProd newBands) * (bA.len * bA.len)
            = 2 * max bA.len bB.len * ((bandProd newBands * bA.len) *
                (bandProd newBands * bA.len)) := by ring
          _ = 2 * max bA.len bB.len * ((bandProd bands * rem) * (bandProd bands * rem)) := by
              rw [hbp]
          _ = 2 * max bA.len bB.len * (rem * rem) * (bandProd bands * bandProd bands) := by ring
      rw [hlhs]
      have hrhs : rightMaxLen cut newBands * (bandProd bands * bandProd bands) *
          (bA.len * bA.len) =
          rightMaxLen cut newBands * (bA.len * bA.len) * (bandProd bands * bandProd bands) := by
        ring
      rw [hrhs]
      apply Nat.mul_le_mul_right
      rcases le_total bA.len bB.len with hab | hba
      · rw [max_eq_right hab]
        have hsq : 2 * (rem * rem) ≤ bA.len * bA.len := by
          have : (2 * rem) * (2 * rem) ≤ bA.len * bA.len := Nat.mul_le_mul h2rem h2rem
          linarith
        calc 2 * bB.len * (rem * rem)
            = bB.len * (2 * (rem * rem)) := by ring
          _ ≤ rightMaxLen cut newBands * (bA.len * bA.len) := Nat.mul_le_mul hb_le_L' hsq
      · rw [max_eq_left hba]
        calc 2 * bA.len * (rem * rem)
            = rem * (bA.len * (2 * rem)) := by ring
          _ ≤ rightMaxLen cut newBands * (bA.len * bA.len) :=
              Nat.mul_le_mul hrem_le_L' (Nat.mul_le_mul_left _ h2rem)
    have hlog : Nat.log 2 (ietPotential cut newBands) < Nat.log 2 (ietPotential M bands) :=
      log_lt_of_two_mul_le hpot'_pos htwo
    omega

/-- Strict measure decrease for Move 2 (`S ≤ b`), proved by duality with Move 1. -/
theorem move2_measure_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA bB : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (hsB_lt : bB.srcStart + bB.len < M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hSb : M - (bB.srcStart + bB.len) ≤ bB.len) :
    let S := M - (bB.srcStart + bB.len)
    let q := bB.len / S
    let rem := bB.len % S
    let cut := M - q * S
    let newBands := move2Bands bands M S q rem bB.weight
    newBands.length + Nat.log 2 (ietPotential cut newBands) <
      bands.length + Nat.log 2 (ietPotential M bands) := by
  intro S q rem cut newBands
  have h1 := move1_measure_lt hv.flip (bA := bB.flip) (bB := bA.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩) (by simp [htB]) (by simp [hsB_lt])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (List.mem_map.mpr ⟨bA, hbA, rfl⟩) (by simp [hsA])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_tgtStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqA c hc hbe))
    (by simp [hSb])
  have hlen : newBands.length =
      (move1Bands (bands.map WeightedBand.flip) M S q rem bB.weight).length := by
    dsimp only [newBands]; rw [move2Bands_eq_flip_move1, List.length_map]
  have hpot : ietPotential cut newBands =
      ietPotential cut (move1Bands (bands.map WeightedBand.flip) M S q rem bB.weight) := by
    dsimp only [newBands]
    rw [move2Bands_eq_flip_move1, ietPotential_flip]
  rw [hlen, hpot]
  simpa [List.length_map, ietPotential_flip, WeightedBand.flip_srcStart,
    WeightedBand.flip_tgtStart, WeightedBand.flip_len, WeightedBand.flip_weight] using h1

/-- Strict measure decrease and band-count bound for Move 3a (`a < R`, `b ≤ a`). -/
theorem move3a_measure_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA bB : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (ha_lt_R : bA.len < M - (bA.tgtStart + bA.len))
    (hba : bB.len ≤ bA.len) :
    let cut := M - bA.len
    let newBands := move3aBands bands M cut bA.tgtStart bA.weight
    newBands.length + Nat.log 2 (ietPotential cut newBands) <
      bands.length + Nat.log 2 (ietPotential M bands) ∧
    newBands.length ≤ bands.length := by
  intro cut newBands
  have ha_pos := hv.len_pos bA hbA
  have hM : 0 < M := by omega
  have hcut_pos : 0 < cut := by omega
  obtain ⟨hv', _⟩ := move3a_valid hv hbA hsA huniqA ha_lt_R
  obtain ⟨bA0, hbA0, bB0, hbB0, hsA0, htB0, hrm, _, _, _⟩ := rightMaxLen_spec hv hM
  have hbA0_eq : bA0 = bA := huniqA bA0 hbA0 hsA0
  have hbB0_eq : bB0 = bB := huniqB bB0 hbB0 htB0
  have hL_eq : rightMaxLen M bands = bA.len := by
    rw [hrm, hbA0_eq, hbB0_eq, max_eq_left hba]
  obtain ⟨_, _, bB', hbB', _, htB', hrm', hL'_pos, _, hpot'_pos⟩ :=
    rightMaxLen_spec hv' hcut_pos
  obtain ⟨hno, hstrad⟩ := move3a_len_and_prod hv hbA hsA huniqA ha_lt_R
  by_cases hex : ∃ c₀ ∈ bands, c₀.tgtStart < cut ∧ cut < c₀.tgtStart + c₀.len
  · obtain ⟨c₀, hc₀, hc₀l, hc₀r⟩ := hex
    obtain ⟨hlen, hbp⟩ := hstrad c₀ hc₀ hc₀l hc₀r
    have hc₀_ne : c₀.srcStart + c₀.len ≠ M := fun h => by
      have := huniqA c₀ hc₀ h; rw [this] at hc₀r; omega
    have htle := hv.tgt_le c₀ hc₀
    let c₁ := cut - c₀.tgtStart
    let c₂ := c₀.tgtStart + c₀.len - cut
    have hc₁_pos : 0 < c₁ := by omega
    have hc₂_le : c₂ ≤ bA.len := by omega
    have hsum : c₁ + c₂ = c₀.len := by omega
    let bL : WeightedBand := { c₀ with len := c₁ }
    have hbL_mem : bL ∈ newBands :=
      List.mem_flatMap.mpr ⟨c₀, hc₀, by
        have h1 : ¬ (c₀.tgtStart + c₀.len ≤ cut) := by omega
        have h2 : ¬ (cut ≤ c₀.tgtStart) := by omega
        simp [hc₀_ne, h1, h2, bL, c₁]⟩
    have hbB'_eq : bB' = bL :=
      eq_of_tgt_end_eq hv' hcut_pos hbB' hbL_mem htB' (by dsimp [bL, c₁]; omega)
    have hc₁_le_L' : c₁ ≤ rightMaxLen cut newBands := by
      rw [hrm', hbB'_eq]; exact le_max_right _ _
    have htwo : 2 * ietPotential cut newBands ≤ ietPotential M bands := by
      apply two_mul_ietPotential_le hv hM hL'_pos
      rw [hL_eq]
      have hc₀_pos := hv.len_pos c₀ hc₀
      have hfac_pos : 0 < (bA.len * c₀.len) * (bA.len * c₀.len) := by positivity
      apply Nat.le_of_mul_le_mul_right _ hfac_pos
      have hlhs : 2 * bA.len * (bandProd newBands * bandProd newBands) *
          ((bA.len * c₀.len) * (bA.len * c₀.len)) =
          2 * bA.len * (c₁ * c₂) * (c₁ * c₂) * (bandProd bands * bandProd bands) := by
        calc 2 * bA.len * (bandProd newBands * bandProd newBands) *
              ((bA.len * c₀.len) * (bA.len * c₀.len))
            = 2 * bA.len * ((bandProd newBands * bA.len * c₀.len) *
                (bandProd newBands * bA.len * c₀.len)) := by ring
          _ = 2 * bA.len * ((bandProd bands * c₁ * c₂) * (bandProd bands * c₁ * c₂)) := by
              rw [hbp]
          _ = 2 * bA.len * (c₁ * c₂) * (c₁ * c₂) * (bandProd bands * bandProd bands) := by ring
      rw [hlhs]
      have hrhs : rightMaxLen cut newBands * (bandProd bands * bandProd bands) *
          ((bA.len * c₀.len) * (bA.len * c₀.len)) =
          rightMaxLen cut newBands * (bA.len * bA.len) * (c₀.len * c₀.len) *
            (bandProd bands * bandProd bands) := by ring
      rw [hrhs]
      apply Nat.mul_le_mul_right
      have hamgm : 4 * (c₁ * c₂) ≤ c₀.len * c₀.len := by
        rw [← hsum]; exact four_mul_le_add_sq c₁ c₂
      have h2le4 : 2 * bA.len * (c₁ * c₂) * (c₁ * c₂) ≤ 4 * bA.len * (c₁ * c₂) * (c₁ * c₂) := by
        have : 2 * (bA.len * (c₁ * c₂) * (c₁ * c₂)) ≤ 4 * (bA.len * (c₁ * c₂) * (c₁ * c₂)) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith
      calc 2 * bA.len * (c₁ * c₂) * (c₁ * c₂)
          ≤ 4 * bA.len * (c₁ * c₂) * (c₁ * c₂) := h2le4
        _ = c₁ * (bA.len * c₂) * (4 * (c₁ * c₂)) := by ring
        _ ≤ rightMaxLen cut newBands * (bA.len * bA.len) * (c₀.len * c₀.len) :=
            Nat.mul_le_mul (Nat.mul_le_mul hc₁_le_L' (Nat.mul_le_mul_left _ hc₂_le)) hamgm
    have hlog : Nat.log 2 (ietPotential cut newBands) < Nat.log 2 (ietPotential M bands) :=
      log_lt_of_two_mul_le hpot'_pos htwo
    dsimp only [cut, newBands] at hlen hlog ⊢
    exact ⟨by omega, by omega⟩
  · push Not at hex
    have hall : ∀ c ∈ bands, c.tgtStart + c.len ≤ cut ∨ cut ≤ c.tgtStart := fun c hc => by
      by_cases h : c.tgtStart < cut
      · exact Or.inl (hex c hc h)
      · exact Or.inr (by omega)
    obtain ⟨hlen, hbp⟩ := hno hall
    have hpot_le : ietPotential cut newBands ≤ ietPotential M bands := by
      apply ietPotential_le_of_mul_le hv hM
      rw [hL_eq]
      have h1 := mul_sq_le_one_mul_sq (p := bandProd newBands) ha_pos
      rw [hbp] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ hL'_pos)
    have hlog := Nat.log_mono_right (b := 2) hpot_le
    dsimp only [cut, newBands] at hlen hlog ⊢
    exact ⟨by omega, by omega⟩

/-- Strict measure decrease and band-count bound for Move 3b (`b < S`, `a ≤ b`), by duality. -/
theorem move3b_measure_lt {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA bB : WeightedBand}
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hb_lt_S : bB.len < M - (bB.srcStart + bB.len))
    (hab : bA.len ≤ bB.len) :
    let cut := M - bB.len
    let newBands := move3bBands bands M cut bB.srcStart bB.weight
    newBands.length + Nat.log 2 (ietPotential cut newBands) <
      bands.length + Nat.log 2 (ietPotential M bands) ∧
    newBands.length ≤ bands.length := by
  intro cut newBands
  have h1 := move3a_measure_lt hv.flip (bA := bB.flip) (bB := bA.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩) (by simp [htB])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_tgtStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqA c hc hbe))
    (by simp [hb_lt_S]) (by simp [hab])
  have hlen : newBands.length =
      (move3aBands (bands.map WeightedBand.flip) M cut bB.srcStart bB.weight).length := by
    dsimp only [newBands]; rw [move3bBands_eq_flip_move3a, List.length_map]
  have hpot : ietPotential cut newBands =
      ietPotential cut (move3aBands (bands.map WeightedBand.flip) M cut bB.srcStart bB.weight) := by
    dsimp only [newBands]; rw [move3bBands_eq_flip_move3a, ietPotential_flip]
  rw [hlen, hpot]
  simpa [List.length_map, ietPotential_flip, WeightedBand.flip_srcStart,
    WeightedBand.flip_tgtStart, WeightedBand.flip_len, WeightedBand.flip_weight] using h1

/-! ### Total Weight Conservation Across Moves 0–3 -/

private theorem totalWeight_flip (bands : List WeightedBand) :
    totalWeight (bands.map WeightedBand.flip) = totalWeight bands := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [totalWeight, List.map_cons, List.sum_cons, WeightedBand.flip_len,
      WeightedBand.flip_weight] at ih ⊢
    rw [ih]

private theorem sum_map_eq_sum_fin {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [ih]
    rfl

private theorem sum_tgt_overlap {M L : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) (hLM : L ≤ M) :
    (bands.map fun b =>
      if b.tgtStart + b.len ≤ L then 0
      else if L ≤ b.tgtStart then b.len
      else b.tgtStart + b.len - L).sum = M - L := by
  let f : Fin bands.length → Finset ℕ := fun i =>
    Finset.Ico (max L bands[i].tgtStart) (max L (bands[i].tgtStart + bands[i].len))
  have hcard_f : ∀ i : Fin bands.length, (f i).card =
      if bands[i].tgtStart + bands[i].len ≤ L then 0
      else if L ≤ bands[i].tgtStart then bands[i].len
      else bands[i].tgtStart + bands[i].len - L := by
    intro i
    simp only [f, Nat.card_Ico]
    split_ifs <;> omega
  have hdisj : ((Finset.univ : Finset (Fin bands.length)) : Set (Fin bands.length)).PairwiseDisjoint
      f := by
    intro i _ j _ hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [f, Finset.mem_Ico] at hyi hyj
    exact hv.tgt_disjoint hij (y := y)
      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hunion : Finset.univ.biUnion f = Finset.Ico L M := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hlo, hhi⟩
      have hle := hv.tgt_le _ (List.getElem_mem i.2)
      simp only [Fin.getElem_fin] at hlo hhi
      omega
    · rintro ⟨hlo, hhi⟩
      obtain ⟨i, hi, _⟩ := hv.tgt_part y hhi
      have hi' := (WeightedBand.inTgt_iff _ _).mp hi
      exact ⟨i, by omega, by omega⟩
  have hcard : (Finset.Ico L M).card = ∑ i : Fin bands.length, (f i).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  rw [Nat.card_Ico] at hcard
  rw [hcard]
  rw [sum_map_eq_sum_fin]
  exact Finset.sum_congr rfl fun i _ => (hcard_f i).symm

/-- Move 0 does not increase `totalWeight`. -/
theorem totalWeight_move0_le {M : ℕ} {bands : List WeightedBand} :
    totalWeight (bands.filter fun bd => decide (bd.srcStart + bd.len ≠ M)) ≤ totalWeight bands := by
  induction bands with
  | nil => simp [totalWeight]
  | cons c cs ih =>
    simp only [List.filter_cons, totalWeight, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : c.srcStart + c.len = M
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [ne_eq] at ih; omega
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      simp only [ne_eq] at ih; omega

/-- Move 1 conserves `totalWeight`. -/
theorem totalWeight_move1_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (htA_lt : bA.tgtStart + bA.len < M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (hRa : M - (bA.tgtStart + bA.len) ≤ bA.len) :
    let R := M - (bA.tgtStart + bA.len)
    let q := bA.len / R
    let rem := bA.len % R
    totalWeight (move1Bands bands M R q rem bA.weight) = totalWeight bands := by
  intro R q rem
  have hdiv : q * R + rem = bA.len := by
    dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod _ _
  have hover := sum_tgt_overlap hv (L := M - R) (by omega)
  have hperm := List.perm_cons_erase hbA
  have hnd' : (bA :: bands.erase bA).Nodup := hperm.nodup_iff.mp hv.nodup
  rw [List.nodup_cons] at hnd'
  set er := bands.erase bA
  have hsum_er : (er.map fun b => if M - R ≤ b.tgtStart then b.len else 0).sum = R := by
    have h1 : (bands.map fun b =>
        if b.tgtStart + b.len ≤ M - R then 0
        else if M - R ≤ b.tgtStart then b.len
        else b.tgtStart + b.len - (M - R)).sum =
      (er.map fun b => if M - R ≤ b.tgtStart then b.len else 0).sum := by
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons]
      have hbA_le : bA.tgtStart + bA.len ≤ M - R := by omega
      simp only [hbA_le, ↓reduceIte, zero_add]
      congr 1
      apply List.map_congr_left
      intro b hb
      have hb_in : b ∈ bands := List.mem_of_mem_erase hb
      have hbne : b ≠ bA := fun h => hnd'.1 (h ▸ hb)
      have hpos := hv.len_pos b hb_in
      have hdisj : b.tgtStart + b.len ≤ bA.tgtStart ∨ M - R ≤ b.tgtStart := by
        by_contra hnot; push Not at hnot
        exact hv.tgt_disjoint_mem hb_in hbA hbne (y := max b.tgtStart bA.tgtStart)
          ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
           (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
      rcases hdisj with hle | hge
      · have h1' : b.tgtStart + b.len ≤ M - R := by omega
        have h2' : ¬ (M - R ≤ b.tgtStart) := by omega
        simp [h1', h2']
      · have h1' : ¬ (b.tgtStart + b.len ≤ M - R) := by omega
        simp [h1', hge]
    rw [← h1, hover]; omega
  let f : WeightedBand → List WeightedBand := fun b =>
    if b.srcStart + b.len = M then
      if 0 < rem then [{ b with len := rem }] else []
    else if M - R ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - q * R, weight := b.weight + q * bA.weight }]
    else [b]
  have htw_er : (er.map fun b => totalWeight (f b)).sum =
      totalWeight er +
        (er.map fun b => if M - R ≤ b.tgtStart then b.len else 0).sum * (q * bA.weight) := by
    have haux : ∀ (l : List WeightedBand), (∀ b ∈ l, b.srcStart + b.len ≠ M) →
        (l.map fun b => totalWeight (f b)).sum =
          totalWeight l +
            (l.map fun b => if M - R ≤ b.tgtStart then b.len else 0).sum * (q * bA.weight) := by
      intro l
      induction l with
      | nil => intro _; simp [totalWeight]
      | cons c cs ih =>
        intro hne
        have hc := hne c List.mem_cons_self
        have hrest := ih fun x hx => hne x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, totalWeight] at hrest ⊢
        by_cases hct : M - R ≤ c.tgtStart
        · have hfc : totalWeight (f c) = c.len * (c.weight + q * bA.weight) := by
            simp only [f, hc, hct, ↓reduceIte, totalWeight, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
          simp only [totalWeight] at hfc
          rw [hfc, hrest]
          simp only [hct, ↓reduceIte]; ring
        · have hfc : totalWeight (f c) = c.len * c.weight := by
            simp only [f, hc, hct, ↓reduceIte, totalWeight, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
          simp only [totalWeight] at hfc
          rw [hfc, hrest]
          simp only [hct, ↓reduceIte, zero_add]; ring
    exact haux er fun b hb heq => hnd'.1 (huniqA b (List.mem_of_mem_erase hb) heq ▸ hb)
  have htw_A : totalWeight (f bA) = rem * bA.weight := by
    simp only [f, hsA, ↓reduceIte]
    split_ifs with hrm
    · simp [totalWeight]
    · have : rem = 0 := by omega
      simp [totalWeight, this]
  change totalWeight (bands.flatMap f) = totalWeight bands
  rw [totalWeight_flatMap, (hperm.map _).sum_eq, List.map_cons, List.sum_cons, htw_A, htw_er,
    hsum_er]
  have hfull : totalWeight bands = bA.len * bA.weight + totalWeight er := (hperm.map _).sum_eq
  rw [hfull, ← hdiv]; ring

/-- Move 2 conserves `totalWeight`, proved by duality with Move 1. -/
theorem totalWeight_move2_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (hsB_lt : bB.srcStart + bB.len < M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hSb : M - (bB.srcStart + bB.len) ≤ bB.len) :
    let S := M - (bB.srcStart + bB.len)
    let q := bB.len / S
    let rem := bB.len % S
    totalWeight (move2Bands bands M S q rem bB.weight) = totalWeight bands := by
  intro S q rem
  rw [move2Bands_eq_flip_move1, totalWeight_flip]
  have h := totalWeight_move1_eq hv.flip (bA := bB.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩) (by simp [htB]) (by simp [hsB_lt])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (by simp [hSb])
  simpa [totalWeight_flip, WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart,
    WeightedBand.flip_len, WeightedBand.flip_weight] using h

/-- Move 3a conserves `totalWeight`. -/
theorem totalWeight_move3a_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (ha_lt_R : bA.len < M - (bA.tgtStart + bA.len)) :
    let cut := M - bA.len
    totalWeight (move3aBands bands M cut bA.tgtStart bA.weight) = totalWeight bands := by
  intro cut
  have hover := sum_tgt_overlap hv (L := cut) (by omega)
  have hperm := List.perm_cons_erase hbA
  have hnd' : (bA :: bands.erase bA).Nodup := hperm.nodup_iff.mp hv.nodup
  rw [List.nodup_cons] at hnd'
  set er := bands.erase bA
  have hsum_er : (er.map fun b =>
      if b.tgtStart + b.len ≤ cut then 0
      else if cut ≤ b.tgtStart then b.len
      else b.tgtStart + b.len - cut).sum = bA.len := by
    have h1 := (hperm.map fun b =>
      if b.tgtStart + b.len ≤ cut then 0
      else if cut ≤ b.tgtStart then b.len
      else b.tgtStart + b.len - cut).sum_eq
    rw [hover, List.map_cons, List.sum_cons] at h1
    have hbA_le : bA.tgtStart + bA.len ≤ cut := by omega
    simp only [hbA_le, ↓reduceIte, zero_add] at h1
    omega
  let f : WeightedBand → List WeightedBand := fun b =>
    if b.srcStart + b.len = M then []
    else if b.tgtStart + b.len ≤ cut then [b]
    else if cut ≤ b.tgtStart then
      [{ b with tgtStart := b.tgtStart - cut + bA.tgtStart, weight := b.weight + bA.weight }]
    else
      let leftLen := cut - b.tgtStart
      let rightLen := b.tgtStart + b.len - cut
      [ { b with len := leftLen },
        { srcStart := b.srcStart + leftLen, tgtStart := bA.tgtStart,
          len := rightLen, weight := b.weight + bA.weight } ]
  have htw_er : (er.map fun b => totalWeight (f b)).sum =
      totalWeight er +
        (er.map fun b =>
          if b.tgtStart + b.len ≤ cut then 0
          else if cut ≤ b.tgtStart then b.len
          else b.tgtStart + b.len - cut).sum * bA.weight := by
    have haux : ∀ (l : List WeightedBand), (∀ b ∈ l, b.srcStart + b.len ≠ M) →
        (l.map fun b => totalWeight (f b)).sum =
          totalWeight l +
            (l.map fun b =>
              if b.tgtStart + b.len ≤ cut then 0
              else if cut ≤ b.tgtStart then b.len
              else b.tgtStart + b.len - cut).sum * bA.weight := by
      intro l
      induction l with
      | nil => intro _; simp [totalWeight]
      | cons c cs ih =>
        intro hne
        have hc := hne c List.mem_cons_self
        have hrest := ih fun x hx => hne x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, totalWeight] at hrest ⊢
        by_cases h1 : c.tgtStart + c.len ≤ cut
        · have hfc : totalWeight (f c) = c.len * c.weight := by simp [f, hc, h1, totalWeight]
          simp only [totalWeight] at hfc
          rw [hfc, hrest]
          simp only [h1, ↓reduceIte, zero_add]; ring
        · by_cases h2 : cut ≤ c.tgtStart
          · have hfc : totalWeight (f c) = c.len * (c.weight + bA.weight) := by
              simp [f, hc, h1, h2, totalWeight]
            simp only [totalWeight] at hfc
            rw [hfc, hrest]
            simp only [h1, h2, ↓reduceIte]; ring
          · have hfc : totalWeight (f c) =
                (cut - c.tgtStart) * c.weight +
                  (c.tgtStart + c.len - cut) * (c.weight + bA.weight) := by
              simp [f, hc, h1, h2, totalWeight]
            simp only [totalWeight] at hfc
            have hsum_c : (cut - c.tgtStart) + (c.tgtStart + c.len - cut) = c.len := by omega
            have hmul_c : (cut - c.tgtStart) * c.weight +
                (c.tgtStart + c.len - cut) * (c.weight + bA.weight) =
                c.len * c.weight + (c.tgtStart + c.len - cut) * bA.weight := by
              calc (cut - c.tgtStart) * c.weight +
                    (c.tgtStart + c.len - cut) * (c.weight + bA.weight)
                  = ((cut - c.tgtStart) + (c.tgtStart + c.len - cut)) * c.weight +
                      (c.tgtStart + c.len - cut) * bA.weight := by ring
                _ = c.len * c.weight + (c.tgtStart + c.len - cut) * bA.weight := by rw [hsum_c]
            rw [hfc, hmul_c, hrest]
            simp only [h1, h2, ↓reduceIte]; ring
    exact haux er fun b hb heq => hnd'.1 (huniqA b (List.mem_of_mem_erase hb) heq ▸ hb)
  change totalWeight (bands.flatMap f) = totalWeight bands
  rw [totalWeight_flatMap, (hperm.map _).sum_eq, List.map_cons, List.sum_cons, htw_er, hsum_er]
  have hfull : totalWeight bands = bA.len * bA.weight + totalWeight er := (hperm.map _).sum_eq
  have hfA : totalWeight (f bA) = 0 := by simp [f, hsA, totalWeight]
  rw [hfA, hfull]; ring

/-- Move 3b conserves `totalWeight`, proved by duality with Move 3a. -/
theorem totalWeight_move3b_eq {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hb_lt_S : bB.len < M - (bB.srcStart + bB.len)) :
    let cut := M - bB.len
    totalWeight (move3bBands bands M cut bB.srcStart bB.weight) = totalWeight bands := by
  intro cut
  rw [move3bBands_eq_flip_move3a, totalWeight_flip]
  have h := totalWeight_move3a_eq hv.flip (bA := bB.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩) (by simp [htB])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (by simp [hb_lt_S])
  simpa [totalWeight_flip, WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart,
    WeightedBand.flip_len, WeightedBand.flip_weight] using h

end Papers.arxiv_2206_11413
