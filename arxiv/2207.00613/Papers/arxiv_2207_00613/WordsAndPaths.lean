module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v2,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_00613.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Words, Normalized Lattice Paths, Word Metrics, and Reflection Tail Bounds

Formalization of Section 2 ("Words and paths") of Michael Anshelevich and Austin Pritchett,
*Product of exponentials concentrates around the exponential of the sum* (`arXiv:2207.00613v2`,
`Revision3-arXiv.tex`, lines 125–332).

## Main declarations

* `Papers.«arxiv-2207.00613».wordAABB` .. `Papers.«arxiv-2207.00613».wordBBAA`,
  `Papers.«arxiv-2207.00613».swapDist2_wordAABB_wordBBAA`: four-letter words and minimal swap chain.
* `Papers.«arxiv-2207.00613».rho1_eq_integral_abs_stepFun`,
  `Papers.«arxiv-2207.00613».rho1_eq_inv_sq_sum_abs_heightB`,
  `Papers.«arxiv-2207.00613».lt_heightB_iff_prefixCountA_le`,
  `Papers.«arxiv-2207.00613».sum_abs_heightB_eq_sum_abs_prefixCountA`,
  `Papers.«arxiv-2207.00613».rho1_eq_sum_excess`,
  `Papers.«arxiv-2207.00613».rho1_eq_sum_abs_prefixCountA`,
  `Papers.«arxiv-2207.00613».rho1_eq_sum_abs_prefixCountA_add_B`: word formulas for `rho1`.
* `Papers.«arxiv-2207.00613».rhoInfty_eq_two_div_sup_abs_prefixCountA`,
  `Papers.«arxiv-2207.00613».rhoInfty_eq_div_sup_abs_prefixCountA_add_B`,
  `Papers.«arxiv-2207.00613».erratum_defn_rhoInfty_half_range_counterexample`: `rhoInfty` formulas
  over `1 ≤ j ≤ 2 * n` and counterexample to the `1 ≤ j ≤ n` misprint.
* `Papers.«arxiv-2207.00613».swapDist2_eq_sum_abs_prefixCountA`,
  `Papers.«arxiv-2207.00613».rho1_eq_inv_sq_mul_swapDist2`,
  `Papers.«arxiv-2207.00613».rho1_le_rhoInfty`: metric axioms, area-swap identity, and
  `rho1 ≤ rhoInfty`.
* `Papers.«arxiv-2207.00613».card_rhoInfty_stdWord2_ge_le`: Reflection Principle tail bound.
* `Papers.«arxiv-2207.00613».choose_two_mul_sub_div_centralBinom_le_exp`,
  `Papers.«arxiv-2207.00613».isEquivalent_choose_two_mul_sub_div_centralBinom`,
  `Papers.«arxiv-2207.00613».stirlingTailBound`,
  `Papers.«arxiv-2207.00613».stirlingTailBound_isEquivalent`,
  `Papers.«arxiv-2207.00613».eventually_card_rhoInfty_stdWord2_div_le`: Gaussian concentration.

## Source correspondence

* `Revision3-arXiv.tex:138-147` (Example: `AABB -> ... -> BBAA`) ->
  `wordAABB` .. `wordBBAA`, `adjSwap2_wordAABB_wordABAB` .. `adjSwap2_wordBABA_wordBBAA`,
  `swapDist2_wordAABB_wordBBAA`
* `Revision3-arXiv.tex:189-217` (Lemma: three word formulas for `\rho_1`) ->
  `rho1_eq_integral_abs_stepFun`, `sum_abs_heightB_eq_sum_abs_prefixCountA`,
  `rho1_eq_sum_excess`, `rho1_eq_sum_abs_prefixCountA`, `rho1_eq_sum_abs_prefixCountA_add_B`
* `Revision3-arXiv.tex:220-231` (Definition of `\rho_\infty`) ->
  `rhoInfty_eq_two_div_sup_abs_prefixCountA`, `rhoInfty_eq_div_sup_abs_prefixCountA_add_B`,
  `erratum_defn_rhoInfty_half_range_counterexample`
* `Revision3-arXiv.tex:236-238` (`\label{Eq:Compare-1-infty}`) -> `rho1_le_rhoInfty`
* `Revision3-arXiv.tex:243-251` (`\label{Thm:metrics-equal}`) ->
  `swapDist2_eq_sum_abs_prefixCountA`, `rho1_eq_inv_sq_mul_swapDist2`, `mul_sq_rho1_eq_swapDist2`
* `Revision3-arXiv.tex:254-294` (`\label{Prop:Refletion}`) -> `card_rhoInfty_stdWord2_ge_le`
* `Revision3-arXiv.tex:297-307` (Remark on asymptotic notation) ->
  `isLittleO_iff_tendsto_div_zero`, `isBigO_iff_eventually_div_le`,
  `isEquivalent_iff_tendsto_div_one`
* `Revision3-arXiv.tex:310-326` (`\label{Cor:Stirling}`) ->
  `stirlingTailBound`, `stirlingTailBound_isEquivalent`,
  `eventually_card_rhoInfty_stdWord2_div_le_stirlingTailBound`,
  `eventually_card_rhoInfty_stdWord2_div_le`

## Formalization notes

In `Revision3-arXiv.tex:226`, the middle formula for `\rho_\infty(w, v)` writes the maximum over
`1 ≤ j ≤ n` rather than `1 ≤ j ≤ 2n` (compare lines 225, 227, and 580). The theorem
`rhoInfty_eq_two_div_sup_abs_prefixCountA` proves the `1 ≤ j ≤ 2 * n` identity, and
`erratum_defn_rhoInfty_half_range_counterexample` exhibits `w = ABBA`, `v = ABAB` at `n = 2` where
the `1 ≤ j ≤ n` maximum evaluates to `0` while `rhoInfty w v = 1`.
-/

public section

namespace Papers.arxiv_2207_00613

open Asymptotics Filter Finset MeasureTheory Topology

/-! ### Prefix-sum distance helper and lower bound under adjacent swaps -/

private lemma toNat_abs_sub_eq_zero {a b : ℕ} :
    (|(a : ℤ) - (b : ℤ)|).toNat = 0 ↔ a = b := by
  have h : 0 ≤ |(a : ℤ) - (b : ℤ)| := abs_nonneg _
  constructor
  · intro h0
    have hz : |(a : ℤ) - (b : ℤ)| = 0 := le_antisymm (by omega) h
    have := abs_eq_zero.mp hz
    omega
  · rintro rfl; simp

private lemma natCast_toNat_abs_sub (a b : ℕ) :
    ((|(a : ℤ) - (b : ℤ)|).toNat : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  have h := Int.toNat_of_nonneg (abs_nonneg ((a : ℤ) - (b : ℤ)))
  simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using congrArg (Int.cast (R := ℝ)) h

private def prefixDistA {n : ℕ} (w v : BalancedWord2 n) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (2 * n), (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat

private lemma prefixDistA_comm {n : ℕ} (w v : BalancedWord2 n) :
    prefixDistA w v = prefixDistA v w :=
  Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]

private lemma prefixDistA_le_succ_of_adjSwap2 {n : ℕ} {w u v : BalancedWord2 n}
    (hwu : AdjSwap2 w u) : prefixDistA w v ≤ prefixDistA u v + 1 := by
  rw [adjSwap2_iff] at hwu; rcases hwu with ⟨i, hi, rfl⟩
  have hmem : i + 1 ∈ Finset.Icc 1 (2 * n) := mem_Icc.mpr ⟨by omega, by omega⟩
  unfold prefixDistA
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest :
      ∑ j ∈ (Finset.Icc 1 (2 * n)).erase (i + 1),
        (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat =
      ∑ j ∈ (Finset.Icc 1 (2 * n)).erase (i + 1),
        (|(prefixCountA (swapAt2 w i hi) j : ℤ) - (prefixCountA v j : ℤ)|).toNat :=
    Finset.sum_congr rfl fun j hj ↦ by rw [prefixCountA_swapAt2_of_ne w i hi (mem_erase.mp hj).1]
  have hw1 := prefixCountA_succ w (by omega : i < 2 * n)
  have hu1 := prefixCountA_swapAt2_succ w i hi
  have hdiff :
      |(prefixCountA w (i + 1) : ℤ) - (prefixCountA (swapAt2 w i hi) (i + 1) : ℤ)| ≤ 1 := by
    rw [hw1, hu1]; cases w.letter ⟨i, by omega⟩ <;> cases w.letter ⟨i + 1, hi⟩ <;> simp
  have htri : |(prefixCountA w (i + 1) : ℤ) - (prefixCountA v (i + 1) : ℤ)| ≤
      |(prefixCountA (swapAt2 w i hi) (i + 1) : ℤ) - (prefixCountA v (i + 1) : ℤ)| + 1 := by
    have hadd := abs_add_le
      ((prefixCountA w (i + 1) : ℤ) - (prefixCountA (swapAt2 w i hi) (i + 1) : ℤ))
      ((prefixCountA (swapAt2 w i hi) (i + 1) : ℤ) - (prefixCountA v (i + 1) : ℤ))
    rw [sub_add_sub_cancel] at hadd; linarith
  have ha : 0 ≤ |(prefixCountA w (i + 1) : ℤ) - (prefixCountA v (i + 1) : ℤ)| := abs_nonneg _
  have hb : 0 ≤ |(prefixCountA (swapAt2 w i hi) (i + 1) : ℤ) -
      (prefixCountA v (i + 1) : ℤ)| := abs_nonneg _
  omega

private lemma prefixDistA_le_of_swapSteps2 {n k : ℕ} {w v : BalancedWord2 n}
    (h : SwapSteps2 k w v) : prefixDistA w v ≤ k := by
  induction h with
  | zero x => simp [prefixDistA]
  | @succ m a b c hab _ ih => exact le_trans (prefixDistA_le_succ_of_adjSwap2 hab) (by omega)

/-! ### Concrete example words and four-swap chain (`Revision3-arXiv.tex:138-147`) -/

/-- The balanced word `AABB` in `BalancedWord2 2`. -/
def wordAABB : BalancedWord2 2 where
  letter i := if i.val < 2 then .A else .B
  card_A := by decide

/-- The alternating balanced word `ABAB` in `BalancedWord2 2`. -/
def wordABAB : BalancedWord2 2 where
  letter i := if i.val = 0 ∨ i.val = 2 then .A else .B
  card_A := by decide

/-- The balanced word `ABBA` in `BalancedWord2 2`. -/
def wordABBA : BalancedWord2 2 where
  letter i := if i.val = 0 ∨ i.val = 3 then .A else .B
  card_A := by decide

/-- The balanced word `BABA` in `BalancedWord2 2`. -/
def wordBABA : BalancedWord2 2 where
  letter i := if i.val = 1 ∨ i.val = 3 then .A else .B
  card_A := by decide

/-- The balanced word `BBAA` in `BalancedWord2 2`. -/
def wordBBAA : BalancedWord2 2 where
  letter i := if 2 ≤ i.val then .A else .B
  card_A := by decide

@[simp]
theorem wordABAB_eq_stdWord2 : wordABAB = stdWord2 2 := by
  ext i; fin_cases i <;> (rw [stdWord2_letter]; decide)

/-- Swapping positions `1` and `2` (`0`-indexed) transforms `AABB` into `ABAB`. -/
theorem adjSwap2_wordAABB_wordABAB : AdjSwap2 wordAABB wordABAB :=
  adjSwap2_iff.mpr ⟨1, by omega, by ext k; rw [swapAt2_letter]; fin_cases k <;> decide⟩

/-- Swapping positions `2` and `3` (`0`-indexed) transforms `ABAB` into `ABBA`. -/
theorem adjSwap2_wordABAB_wordABBA : AdjSwap2 wordABAB wordABBA :=
  adjSwap2_iff.mpr ⟨2, by omega, by ext k; rw [swapAt2_letter]; fin_cases k <;> decide⟩

/-- Swapping positions `0` and `1` (`0`-indexed) transforms `ABBA` into `BABA`. -/
theorem adjSwap2_wordABBA_wordBABA : AdjSwap2 wordABBA wordBABA :=
  adjSwap2_iff.mpr ⟨0, by omega, by ext k; rw [swapAt2_letter]; fin_cases k <;> decide⟩

/-- Swapping positions `1` and `2` (`0`-indexed) transforms `BABA` into `BBAA`. -/
theorem adjSwap2_wordBABA_wordBBAA : AdjSwap2 wordBABA wordBBAA :=
  adjSwap2_iff.mpr ⟨1, by omega, by ext k; rw [swapAt2_letter]; fin_cases k <;> decide⟩

/-- Explicit four-step adjacent swap sequence transforming `AABB` into `BBAA`. -/
theorem swapSteps2_four_wordAABB_wordBBAA : SwapSteps2 4 wordAABB wordBBAA :=
  .succ adjSwap2_wordAABB_wordABAB
    (.succ adjSwap2_wordABAB_wordABBA
      (.succ adjSwap2_wordABBA_wordBABA
        (.succ adjSwap2_wordBABA_wordBBAA (.zero wordBBAA))))

/-- The minimal number of neighboring swaps transforming `AABB` into `BBAA` is `4`. -/
theorem swapDist2_wordAABB_wordBBAA : swapDist2 wordAABB wordBBAA = 4 := by
  apply le_antisymm (swapDist2_le_of_swapSteps2 swapSteps2_four_wordAABB_wordBBAA)
  have hlb := prefixDistA_le_of_swapSteps2
    (swapSteps2_swapDist2_of_exists ⟨4, swapSteps2_four_wordAABB_wordBBAA⟩)
  have hval : prefixDistA wordAABB wordBBAA = 4 := by
    unfold prefixDistA; simp only [prefixCountA_def]; decide
  omega

/-! ### Unsigned Lebesgue area `rho1` and the three word-sum formulas -/

private lemma integrableOn_abs_stepFun_sub {n : ℕ} (w v : BalancedWord2 n) :
    IntegrableOn (fun x ↦ |stepFun w x - stepFun v x|) (Set.Icc (0 : ℝ) 1) volume := by
  have hmeas : Measurable (fun x ↦ |stepFun w x - stepFun v x|) :=
    ((stepFun_monotone w).measurable.sub (stepFun_monotone v).measurable).norm
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
    hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
  have hw0 := stepFun_nonneg w x; have hw1 := stepFun_le_one w x
  have hv0 := stepFun_nonneg v x; have hv1 := stepFun_le_one v x
  constructor <;> linarith

/-- The 2D Lebesgue area `rho1 w v` of `regionBetweenPaths w v` equals the interval integral
`∫ x in 0..1, |stepFun w x - stepFun v x|`. -/
theorem rho1_eq_integral_abs_stepFun {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = ∫ x in (0 : ℝ)..1, |stepFun w x - stepFun v x| := by
  rw [rho1_def]
  let f : ℝ → ℝ := fun x ↦ min (stepFun w x) (stepFun v x)
  let g : ℝ → ℝ := fun x ↦ max (stepFun w x) (stepFun v x)
  have hms : MeasurableSet (regionBetweenPaths w v) := by
    rw [show regionBetweenPaths w v =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (f p.1) (g p.1)} by
      ext p; simp [mem_regionBetweenPaths_iff, f, g]]
    exact measurableSet_region_between_cc
      ((stepFun_monotone w).measurable.min (stepFun_monotone v).measurable)
      ((stepFun_monotone w).measurable.max (stepFun_monotone v).measurable) measurableSet_Icc
  have hvol : volume (regionBetweenPaths w v) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal |stepFun w x - stepFun v x| := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hms]
    have hslice : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' regionBetweenPaths w v)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal |stepFun w x - stepFun v x|) := by
      ext x; rw [Set.indicator_apply]; split_ifs with hx
      · have hset : Prod.mk x ⁻¹' regionBetweenPaths w v = Set.Icc (f x) (g x) := by
          ext y; simp [mem_regionBetweenPaths_iff, hx, f, g]
        have hfg : g x - f x = |stepFun w x - stepFun v x| := by
          rcases le_total (stepFun w x) (stepFun v x) with hle | hle
          · simp [f, g, min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
          · simp [f, g, min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        rw [hset, Real.volume_Icc, hfg]
      · simp [show Prod.mk x ⁻¹' regionBetweenPaths w v = ∅ by
          ext y; simp [mem_regionBetweenPaths_iff, hx]]
    rw [hslice, lintegral_indicator measurableSet_Icc]
  rw [hvol, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_abs_stepFun_sub w v)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- Expresses `rho1 w v` as `(1 / n ^ 2) * ∑ i : Fin n, |heightB w i - heightB v i|`. -/
theorem rho1_eq_inv_sq_sum_abs_heightB {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, |(heightB w i : ℝ) - (heightB v i : ℝ)| := by
  rw [rho1_eq_integral_abs_stepFun]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hle_a (k : ℕ) : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact_mod_cast Nat.le_succ k
  have hint_all : ∀ k < n,
      IntervalIntegrable (fun x ↦ |stepFun w x - stepFun v x|) volume (a k) (a (k + 1)) := by
    intro k hk
    have hsub : Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (hle_a k)]
      intro x hx
      refine ⟨le_trans (by dsimp [a]; positivity) hx.1, le_trans hx.2 ?_⟩
      dsimp [a]; rw [div_le_one hnpos]; exact_mod_cast hk
    exact ((integrableOn_abs_stepFun_sub w v).mono_set hsub).intervalIntegrable
  have hsum_int := intervalIntegral.sum_integral_adjacent_intervals hint_all
  rw [show a 0 = 0 by simp [a], show a n = 1 by simp [a, div_self hnpos.ne']] at hsum_int
  rw [← hsum_int, ← Fin.sum_univ_eq_sum_range]
  have hpiece (i : Fin n) :
      (∫ x in a i.val..a (i.val + 1), |stepFun w x - stepFun v x|) =
        (1 / (n : ℝ) ^ 2) * |(heightB w i : ℝ) - (heightB v i : ℝ)| := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (a i.val) (a (i.val + 1)) →
        |stepFun w x - stepFun v x| = |(heightB w i : ℝ) - (heightB v i : ℝ)| / (n : ℝ) := by
      have hne : ∀ᵐ x ∂volume, x ≠ a (i.val + 1) := by
        rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
      filter_upwards [hne] with x hxne hxmem
      rw [Set.uIoc_of_le (hle_a i.val)] at hxmem
      have hxlt : x < ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) := lt_of_le_of_ne hxmem.2 hxne
      rw [stepFun_apply_subinterval w i hxmem.1.le hxlt,
        stepFun_apply_subinterval v i hxmem.1.le hxlt, ← sub_div, abs_div, abs_of_pos hnpos]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      show a (i.val + 1) - a i.val = 1 / (n : ℝ) by dsimp [a]; push_cast; ring]
    ring
  simp_rw [hpiece, ← Finset.mul_sum]

/-- Grid-square diagonal characterization: the lattice square `(i, q)` lies below the normalized
path of `w` (`q < heightB w i`) if and only if `prefixCountA w (i + q + 1) ≤ i`. -/
theorem lt_heightB_iff_prefixCountA_le {n : ℕ} (w : BalancedWord2 n) (i q : Fin n) :
    q.val < heightB w i ↔ prefixCountA w (i.val + q.val + 1) ≤ i.val := by
  have hpos := posA_val_eq_add_heightB w i
  constructor
  · intro hlt
    exact le_trans (prefixCountA_mono w (by omega : i.val + q.val + 1 ≤ (posA w i).val))
      (prefixCountA_posA_val w i).le
  · intro hle; by_contra hnot
    have hsucc : prefixCountA w ((posA w i).val + 1) = i.val + 1 := by
      rw [prefixCountA_succ w (posA w i).isLt, prefixCountA_posA_val, letter_posA]; simp
    have hbad := le_trans (prefixCountA_mono w (by omega : (posA w i).val + 1 ≤ i.val + q.val + 1))
      hle
    omega

private lemma sum_Ico_indicator_lt_sub {L R a b : ℕ}
    (hLa : L ≤ a) (haR : a ≤ R) (hLb : L ≤ b) (hbR : b ≤ R) :
    (∑ m ∈ Finset.Ico L R,
      |(if m < a then (1 : ℤ) else 0) - (if m < b then (1 : ℤ) else 0)|) =
      |(a : ℤ) - (b : ℤ)| := by
  have haux (x y : ℕ) (hLx : L ≤ x) (hyR : y ≤ R) (hxy : x ≤ y) :
      (∑ m ∈ Finset.Ico L R,
        |(if m < x then (1 : ℤ) else 0) - (if m < y then (1 : ℤ) else 0)|) =
        (y - x : ℕ) := by
    have hterm (m : ℕ) :
        |(if m < x then (1 : ℤ) else 0) - (if m < y then (1 : ℤ) else 0)| =
          if x ≤ m ∧ m < y then 1 else 0 := by
      by_cases h1 : m < x <;> by_cases h2 : m < y <;> simp [h1, h2]; omega
    simp_rw [hterm, Finset.sum_boole]
    have hfilt : ((Finset.Ico L R).filter fun m ↦ x ≤ m ∧ m < y) = Finset.Ico x y := by
      ext m; simp only [mem_filter, mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]
  rcases le_total a b with hab | hba
  · rw [haux a b hLa hbR hab, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr hab))]; omega
  · simp_rw [abs_sub_comm (if _ < a then (1 : ℤ) else 0)]
    rw [haux b a hLb haR hba, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hba))]; omega

private lemma sum_Ico_indicator_ge_sub {L R a b : ℕ}
    (hLa : L ≤ a) (haR : a ≤ R) (hLb : L ≤ b) (hbR : b ≤ R) :
    (∑ m ∈ Finset.Ico L R,
      |(if a ≤ m then (1 : ℤ) else 0) - (if b ≤ m then (1 : ℤ) else 0)|) =
      |(a : ℤ) - (b : ℤ)| := by
  rw [← sum_Ico_indicator_lt_sub hLa haR hLb hbR]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← abs_neg]
  congr 1
  split_ifs <;> omega

private def gridDiff {n : ℕ} (w v : BalancedWord2 n) (p : Fin n × Fin n) : ℤ :=
  |(if p.2.val < heightB w p.1 then (1 : ℤ) else 0) -
    (if p.2.val < heightB v p.1 then (1 : ℤ) else 0)|

private lemma sum_abs_diag_fiber {n j : ℕ} (w v : BalancedWord2 n) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val + p.2.val + 1 = j),
      gridDiff w v p) = |(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| := by
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val + p.2.val + 1 = j),
        gridDiff w v p =
        ∑ m ∈ Finset.Ico (j - n) (min j n),
          |(if prefixCountA w j ≤ m then (1 : ℤ) else 0) -
            (if prefixCountA v j ≤ m then (1 : ℤ) else 0)| := by
    refine Finset.sum_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_ ?_
    · intro p hp; rw [mem_filter] at hp; have := p.1.isLt; have := p.2.isLt; rw [mem_Ico]; omega
    · intro p₁ hp₁ p₂ hp₂ hm; rw [mem_filter] at hp₁ hp₂; ext <;> [exact hm; omega]
    · intro m hm; rw [mem_Ico] at hm
      refine ⟨(⟨m, by omega⟩, ⟨j - 1 - m, by omega⟩), ?_, rfl⟩
      rw [mem_filter]; exact ⟨mem_univ _, by dsimp; omega⟩
    · intro p hp
      rw [mem_filter] at hp
      dsimp only [gridDiff]
      have hw : p.2.val < heightB w p.1 ↔ prefixCountA w j ≤ p.1.val := by
        rw [← hp.2]; exact lt_heightB_iff_prefixCountA_le w p.1 p.2
      have hv : p.2.val < heightB v p.1 ↔ prefixCountA v j ≤ p.1.val := by
        rw [← hp.2]; exact lt_heightB_iff_prefixCountA_le v p.1 p.2
      by_cases h1 : prefixCountA w j ≤ p.1.val <;> by_cases h2 : prefixCountA v j ≤ p.1.val
      · simp [hw.mpr h1, hv.mpr h2, h1, h2]
      · simp [hw.mpr h1, mt hv.mp h2, h1, h2]
      · simp [mt hw.mp h1, hv.mpr h2, h1, h2]
      · simp [mt hw.mp h1, mt hv.mp h2, h1, h2]
  rw [hbij]
  have := prefixCountA_add_prefixCountB w hj2
  have := prefixCountA_add_prefixCountB v hj2
  have := prefixCountA_le w j; have := prefixCountB_le w j
  have := prefixCountA_le v j; have := prefixCountB_le v j
  exact sum_Ico_indicator_ge_sub (by omega) (by omega) (by omega) (by omega)

/-- Slicing the symmetric difference of grid squares by columns versus NW-SE diagonals equates
`∑ i, |heightB w i - heightB v i|` with
`∑ j ∈ Icc 1 (2 * n), |prefixCountA w j - prefixCountA v j|`. -/
theorem sum_abs_heightB_eq_sum_abs_prefixCountA {n : ℕ} (w v : BalancedWord2 n) :
    (∑ i : Fin n, |(heightB w i : ℤ) - (heightB v i : ℤ)|) =
      ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hcol : (∑ p : Fin n × Fin n, gridDiff w v p) =
      ∑ i : Fin n, |(heightB w i : ℤ) - (heightB v i : ℤ)| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [gridDiff]
    rw [Fin.sum_univ_eq_sum_range (fun q ↦
        |(if q < heightB w i then (1 : ℤ) else 0) - (if q < heightB v i then (1 : ℤ) else 0)|),
      ← Nat.Ico_zero_eq_range]
    exact sum_Ico_indicator_lt_sub (Nat.zero_le _) (heightB_le w i)
      (Nat.zero_le _) (heightB_le v i)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      p.1.val + p.2.val + 1 ∈ Finset.Icc 1 (2 * n) := fun p _ ↦ mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiag : (∑ p : Fin n × Fin n, gridDiff w v p) =
      ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact sum_abs_diag_fiber w v (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  rw [← hcol, hdiag]

private lemma abs_excess_eq_two_mul_abs_prefixCountA_real {n : ℕ} (w v : BalancedWord2 n)
    {j : ℕ} (hj : j ≤ 2 * n) :
    |((prefixCountA w j : ℝ) - (prefixCountB w j : ℝ)) -
      ((prefixCountA v j : ℝ) - (prefixCountB v j : ℝ))| =
      2 * |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by
  have hw : (prefixCountA w j : ℝ) + (prefixCountB w j : ℝ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB w hj
  have hv : (prefixCountA v j : ℝ) + (prefixCountB v j : ℝ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB v hj
  rw [show ((prefixCountA w j : ℝ) - (prefixCountB w j : ℝ)) -
      ((prefixCountA v j : ℝ) - (prefixCountB v j : ℝ)) =
      2 * ((prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)) by linarith,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma abs_prefixCountB_eq_abs_prefixCountA_real {n : ℕ} (w v : BalancedWord2 n)
    {j : ℕ} (hj : j ≤ 2 * n) :
    |(prefixCountB w j : ℝ) - (prefixCountB v j : ℝ)| =
      |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by
  have hw : (prefixCountA w j : ℝ) + (prefixCountB w j : ℝ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB w hj
  have hv : (prefixCountA v j : ℝ) + (prefixCountB v j : ℝ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB v hj
  rw [show (prefixCountB w j : ℝ) - (prefixCountB v j : ℝ) =
      -((prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)) by linarith, abs_neg]

/-- Second representation of `rho1`:
`rho1 w v = (1 / n ^ 2) * ∑_{j=1}^{2n} |w_A[j] - v_A[j]|`. -/
theorem rho1_eq_sum_abs_prefixCountA {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (1 / (n : ℝ) ^ 2) *
      ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by
  rw [rho1_eq_inv_sq_sum_abs_heightB]
  congr 1
  simpa only [Int.cast_sum, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
    congrArg (Int.cast (R := ℝ)) (sum_abs_heightB_eq_sum_abs_prefixCountA w v)

/-- First representation of `rho1` comparing prefix excesses `w_A[j] - w_B[j]` and
`v_A[j] - v_B[j]`. -/
theorem rho1_eq_sum_excess {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (1 / (2 * (n : ℝ) ^ 2)) *
      ∑ j ∈ Finset.Icc 1 (2 * n),
        |((prefixCountA w j : ℝ) - (prefixCountB w j : ℝ)) -
          ((prefixCountA v j : ℝ) - (prefixCountB v j : ℝ))| := by
  rw [rho1_eq_sum_abs_prefixCountA]
  have hsum :
      (∑ j ∈ Finset.Icc 1 (2 * n),
        |((prefixCountA w j : ℝ) - (prefixCountB w j : ℝ)) -
          ((prefixCountA v j : ℝ) - (prefixCountB v j : ℝ))|) =
        2 * ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      abs_excess_eq_two_mul_abs_prefixCountA_real w v (mem_Icc.mp hj).2
  rw [hsum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

/-- Third symmetric representation of `rho1` summing `|w_A[j] - v_A[j]| + |w_B[j] - v_B[j]|`. -/
theorem rho1_eq_sum_abs_prefixCountA_add_B {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (1 / (2 * (n : ℝ) ^ 2)) *
      ∑ j ∈ Finset.Icc 1 (2 * n),
        (|(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| +
          |(prefixCountB w j : ℝ) - (prefixCountB v j : ℝ)|) := by
  rw [rho1_eq_sum_excess]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 := (mem_Icc.mp hj).2
  rw [abs_excess_eq_two_mul_abs_prefixCountA_real w v hj2,
    abs_prefixCountB_eq_abs_prefixCountA_real w v hj2]
  ring

/-! ### Equivalent representations of `rhoInfty` and half-range counterexample -/

private lemma sup_two_mul_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.sup fun x ↦ 2 * f x) = 2 * s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => simp only [Finset.sup_insert, ih, Nat.mul_max_mul_left]

/-- Expresses `rhoInfty w v` as `(2 / n) * max_{1 ≤ j ≤ 2n} |w_A[j] - v_A[j]|`. -/
theorem rhoInfty_eq_two_div_sup_abs_prefixCountA {n : ℕ} (w v : BalancedWord2 n) :
    rhoInfty w v = (2 / (n : ℝ)) *
      (((Finset.Icc 1 (2 * n)).sup fun j ↦
        (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat) : ℕ) := by
  rw [rhoInfty_def]
  have hsup :
      ((Finset.Icc 1 (2 * n)).sup fun j ↦
        (|((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
          ((prefixCountA v j : ℤ) - (prefixCountB v j : ℤ))|).toNat) =
        2 * (Finset.Icc 1 (2 * n)).sup fun j ↦
          (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat := by
    rw [← sup_two_mul_nat]
    refine Finset.sup_congr rfl fun j hj ↦ ?_
    have hj2 := (mem_Icc.mp hj).2
    have : (prefixCountA w j : ℤ) + (prefixCountB w j : ℤ) = j := by
      exact_mod_cast prefixCountA_add_prefixCountB w hj2
    have : (prefixCountA v j : ℤ) + (prefixCountB v j : ℤ) = j := by
      exact_mod_cast prefixCountA_add_prefixCountB v hj2
    rw [show ((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
        ((prefixCountA v j : ℤ) - (prefixCountB v j : ℤ)) =
        2 * ((prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)) by omega,
      abs_mul, show |(2 : ℤ)| = 2 by decide]
    omega
  rw [hsup]; push_cast; ring

/-- Expresses `rhoInfty w v` symmetrically via `|w_A[j] - v_A[j]| + |w_B[j] - v_B[j]|` over
`1 ≤ j ≤ 2 * n`. -/
theorem rhoInfty_eq_div_sup_abs_prefixCountA_add_B {n : ℕ} (w v : BalancedWord2 n) :
    rhoInfty w v = (1 / (n : ℝ)) *
      (((Finset.Icc 1 (2 * n)).sup fun j ↦
        (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| +
          |(prefixCountB w j : ℤ) - (prefixCountB v j : ℤ)|).toNat) : ℕ) := by
  rw [rhoInfty_def]
  congr 2
  refine Finset.sup_congr (s₁ := Finset.Icc 1 (2 * n)) (s₂ := Finset.Icc 1 (2 * n))
    (α := ℕ) rfl fun j hj ↦ ?_
  have hj2 := (mem_Icc.mp hj).2
  have : (prefixCountA w j : ℤ) + (prefixCountB w j : ℤ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB w hj2
  have : (prefixCountA v j : ℤ) + (prefixCountB v j : ℤ) = j := by
    exact_mod_cast prefixCountA_add_prefixCountB v hj2
  rw [show ((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
      ((prefixCountA v j : ℤ) - (prefixCountB v j : ℤ)) =
      2 * ((prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)) by omega,
    show (prefixCountB w j : ℤ) - (prefixCountB v j : ℤ) =
      -((prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)) by omega,
    abs_neg, abs_mul, show |(2 : ℤ)| = 2 by decide, two_mul]

/-- Pointwise bound `(2 / n) * |w_A[j] - v_A[j]| ≤ rhoInfty w v` for `j ∈ Finset.Icc 1 (2 * n)`. -/
theorem le_rhoInfty_of_mem_Icc {n : ℕ} (w v : BalancedWord2 n) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (2 * n)) :
    (2 / (n : ℝ)) * |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| ≤ rhoInfty w v := by
  rw [rhoInfty_eq_two_div_sup_abs_prefixCountA, ← natCast_toNat_abs_sub]
  gcongr
  exact Finset.le_sup (f := fun k ↦ (|(prefixCountA w k : ℤ) - (prefixCountA v k : ℤ)|).toNat) hj

/-- Bounds `|w_A[j] - v_A[j]| ≤ (n / 2) * rhoInfty w v` for all `1 ≤ j ≤ 2 * n`. -/
theorem abs_prefixCountA_sub_le_half_mul_rhoInfty {n : ℕ} (w v : BalancedWord2 n) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| ≤ ((n : ℝ) / 2) * rhoInfty w v := by
  rcases eq_or_ne n 0 with rfl | hn
  · omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmul := mul_le_mul_of_nonneg_left (le_rhoInfty_of_mem_Icc w v (mem_Icc.mpr ⟨hj1, hj2⟩))
    (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hcancel : ((n : ℝ) / 2) * ((2 / (n : ℝ)) *
      |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)|) =
      |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by field_simp
  linarith

/-- For `0 < n`, `c ≤ rhoInfty w v` holds if and only if some `j ∈ Finset.Icc 1 (2 * n)` satisfies
`c ≤ (2 / n) * |w_A[j] - v_A[j]|`. -/
theorem rhoInfty_ge_iff {n : ℕ} (hn : 0 < n) (w v : BalancedWord2 n) (c : ℝ) :
    c ≤ rhoInfty w v ↔
      ∃ j ∈ Finset.Icc 1 (2 * n),
        c ≤ (2 / (n : ℝ)) * |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| := by
  constructor
  · intro hc
    obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (2 * n))
      ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k ↦ (|(prefixCountA w k : ℤ) - (prefixCountA v k : ℤ)|).toNat)
    refine ⟨j, hj, ?_⟩
    rw [rhoInfty_eq_two_div_sup_abs_prefixCountA, hsup, natCast_toNat_abs_sub] at hc
    exact hc
  · rintro ⟨j, hj, hcj⟩
    exact le_trans hcj (le_rhoInfty_of_mem_Icc w v hj)

/-- Counterexample to the literal `1 ≤ j ≤ n` range in `Revision3-arXiv.tex:226`: at `n = 2`,
`wordABBA ≠ wordABAB` and `rhoInfty wordABBA wordABAB = 1`, whereas restricting the maximum of
`|w_A[j] - v_A[j]|` to `1 ≤ j ≤ 2` gives `0`. -/
theorem erratum_defn_rhoInfty_half_range_counterexample :
    wordABBA ≠ wordABAB ∧ rhoInfty wordABBA wordABAB = 1 ∧
      (2 / (2 : ℝ)) * (((Finset.Icc 1 2).sup fun j ↦
        (|(prefixCountA wordABBA j : ℤ) - (prefixCountA wordABAB j : ℤ)|).toNat) : ℕ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun w ↦ w.letter ⟨2, by omega⟩) heq
    simp [wordABBA, wordABAB] at h
  · rw [rhoInfty_eq_two_div_sup_abs_prefixCountA,
      show ((Finset.Icc 1 (2 * 2)).sup fun j ↦
        (|(prefixCountA wordABBA j : ℤ) - (prefixCountA wordABAB j : ℤ)|).toNat) = 1 by
        simp only [prefixCountA_def]; decide]
    norm_num
  · rw [show ((Finset.Icc 1 2).sup fun j ↦
        (|(prefixCountA wordABBA j : ℤ) - (prefixCountA wordABAB j : ℤ)|).toNat) = 0 by
        simp only [prefixCountA_def]; decide]
    norm_num

/-! ### Exact swap distance formula, Theorem (`Thm:metrics-equal`), and metric axioms -/

private lemma exists_adjSwap2_prefixDistA_pred {n : ℕ} {w v : BalancedWord2 n}
    (hex : ∃ j ∈ Finset.Icc 1 (2 * n), prefixCountA v j < prefixCountA w j) :
    ∃ u : BalancedWord2 n, AdjSwap2 w u ∧ prefixDistA u v + 1 = prefixDistA w v := by
  let P : ℕ → Prop := fun j ↦ j ≤ 2 * n ∧ prefixCountA v j < prefixCountA w j
  have hP : ∃ j, P j := by rcases hex with ⟨j, hj, hlt⟩; exact ⟨j, (mem_Icc.mp hj).2, hlt⟩
  classical
  let j₁ := Nat.find hP
  have hj₁ : P j₁ := Nat.find_spec hP
  have hj₁_pos : 0 < j₁ := by
    by_contra h0; have h0' : j₁ = 0 := by omega
    have hlt := hj₁.2; rw [h0', prefixCountA_zero, prefixCountA_zero] at hlt; exact lt_irrefl 0 hlt
  let i₁ : ℕ := j₁ - 1
  have hi₁_lt : i₁ < 2 * n := by omega
  have hi₁_le : prefixCountA w i₁ ≤ prefixCountA v i₁ := by
    have hnot : ¬ P i₁ := Nat.find_min hP (by omega); dsimp [P] at hnot; omega
  have hi₁_A : w.letter ⟨i₁, hi₁_lt⟩ = .A := by
    have hlt : prefixCountA v (i₁ + 1) < prefixCountA w (i₁ + 1) := by
      simpa [show i₁ + 1 = j₁ by omega] using hj₁.2
    rw [prefixCountA_succ w hi₁_lt, prefixCountA_succ v hi₁_lt] at hlt
    cases hw : w.letter ⟨i₁, hi₁_lt⟩
    · rfl
    · cases hv : v.letter ⟨i₁, hi₁_lt⟩ <;> simp [hw, hv] at hlt <;> omega
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun i : Fin (2 * n) ↦
    prefixCountA v (i.val + 1) < prefixCountA w (i.val + 1) ∧ w.letter i = .A
  have hS_ne : S.Nonempty := ⟨⟨i₁, hi₁_lt⟩, mem_filter.mpr
    ⟨mem_univ _, by simpa [show i₁ + 1 = j₁ by omega] using hj₁.2, hi₁_A⟩⟩
  let k : Fin (2 * n) := S.max' hS_ne
  obtain ⟨_, hk_gt, hk_A⟩ := mem_filter.mp (Finset.max'_mem S hS_ne)
  have hk_succ_lt : k.val + 1 < 2 * n := by
    by_contra hge
    have heq : k.val + 1 = 2 * n := by omega
    rw [heq, prefixCountA_two_mul, prefixCountA_two_mul] at hk_gt; exact lt_irrefl n hk_gt
  have hk_next_B : w.letter ⟨k.val + 1, hk_succ_lt⟩ = .B := by
    rw [Letter2.eq_B_iff_ne_A]; intro hnextA
    have hnext_gt : prefixCountA v (k.val + 2) < prefixCountA w (k.val + 2) := by
      have hw_eq : prefixCountA w (k.val + 2) = prefixCountA w (k.val + 1) + 1 := by
        rw [show k.val + 2 = k.val + 1 + 1 by omega, prefixCountA_succ w hk_succ_lt, hnextA]; simp
      have hv_le : prefixCountA v (k.val + 2) ≤ prefixCountA v (k.val + 1) + 1 := by
        rw [show k.val + 2 = k.val + 1 + 1 by omega, prefixCountA_succ v hk_succ_lt]
        split_ifs <;> omega
      have hgt : prefixCountA v (k.val + 1) < prefixCountA w (k.val + 1) := hk_gt
      omega
    have hle_max : (⟨k.val + 1, hk_succ_lt⟩ : Fin (2 * n)) ≤ k :=
      S.le_max' _ (mem_filter.mpr ⟨mem_univ _, hnext_gt, hnextA⟩)
    have : k.val + 1 ≤ k.val := hle_max
    omega
  refine ⟨swapAt2 w k.val hk_succ_lt, adjSwap2_iff.mpr ⟨k.val, hk_succ_lt, rfl⟩, ?_⟩
  have hmem : k.val + 1 ∈ Finset.Icc 1 (2 * n) := mem_Icc.mpr ⟨by omega, by omega⟩
  unfold prefixDistA
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest :
      ∑ j ∈ (Finset.Icc 1 (2 * n)).erase (k.val + 1),
        (|(prefixCountA (swapAt2 w k.val hk_succ_lt) j : ℤ) - (prefixCountA v j : ℤ)|).toNat =
      ∑ j ∈ (Finset.Icc 1 (2 * n)).erase (k.val + 1),
        (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [prefixCountA_swapAt2_of_ne w k.val hk_succ_lt (mem_erase.mp hj).1]
  have hu_at :
      prefixCountA (swapAt2 w k.val hk_succ_lt) (k.val + 1) + 1 = prefixCountA w (k.val + 1) := by
    have hwk := prefixCountA_succ w k.isLt
    have huk := prefixCountA_swapAt2_succ w k.val hk_succ_lt
    rw [hk_A] at hwk
    rw [hk_next_B] at huk
    simp only [↓reduceIte, reduceCtorEq] at hwk huk
    omega
  have hge1 : 0 ≤ (prefixCountA (swapAt2 w k.val hk_succ_lt) (k.val + 1) : ℤ) -
      (prefixCountA v (k.val + 1) : ℤ) := by
    have : prefixCountA v (k.val + 1) < prefixCountA w (k.val + 1) := hk_gt
    omega
  have hge2 : 0 ≤ (prefixCountA w (k.val + 1) : ℤ) - (prefixCountA v (k.val + 1) : ℤ) := by
    have : prefixCountA v (k.val + 1) < prefixCountA w (k.val + 1) := hk_gt
    omega
  have hterm :
      (|(prefixCountA (swapAt2 w k.val hk_succ_lt) (k.val + 1) : ℤ) -
        (prefixCountA v (k.val + 1) : ℤ)|).toNat + 1 =
      (|(prefixCountA w (k.val + 1) : ℤ) - (prefixCountA v (k.val + 1) : ℤ)|).toNat := by
    rw [abs_of_nonneg hge1, abs_of_nonneg hge2]
    omega
  rw [hrest]
  omega

private lemma swapSteps2_of_prefixDistA_eq :
    ∀ (d : ℕ) {n : ℕ} (w v : BalancedWord2 n), prefixDistA w v = d → SwapSteps2 d w v
  | 0, n, w, v, h0 => by
    have heq : w = v := by
      rw [BalancedWord2.eq_iff_forall_prefixCountA]
      intro j hj
      have hall : ∀ m ∈ Finset.Icc 1 (2 * n),
          (|(prefixCountA w m : ℤ) - (prefixCountA v m : ℤ)|).toNat = 0 := by
        simpa [prefixDistA] using h0
      exact toNat_abs_sub_eq_zero.mp (hall j hj)
    subst heq; exact .zero w
  | d + 1, n, w, v, hd => by
    have hne : w ≠ v := by rintro rfl; simp [prefixDistA] at hd
    have hex : ∃ j ∈ Finset.Icc 1 (2 * n), prefixCountA w j ≠ prefixCountA v j := by
      by_contra hall; push Not at hall
      exact hne (BalancedWord2.eq_iff_forall_prefixCountA.mpr hall)
    rcases hex with ⟨j, hj, hjne⟩
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · obtain ⟨u, hvu, hud⟩ := exists_adjSwap2_prefixDistA_pred ⟨j, hj, hlt⟩
      have hwu_eq : prefixDistA w u = d := by
        rw [prefixDistA_comm w u]; rw [prefixDistA_comm w v] at hd; omega
      exact (swapSteps2_of_prefixDistA_eq d w u hwu_eq).trans (.succ hvu.symm (.zero v))
    · obtain ⟨u, hwu, hud⟩ := exists_adjSwap2_prefixDistA_pred ⟨j, hj, hgt⟩
      exact .succ hwu (swapSteps2_of_prefixDistA_eq d u v (by omega))

/-- Every pair of words `w, v : BalancedWord2 n` is connected by a finite sequence of neighboring
letter swaps. -/
theorem exists_swapSteps2 {n : ℕ} (w v : BalancedWord2 n) : ∃ k, SwapSteps2 k w v :=
  ⟨prefixDistA w v, swapSteps2_of_prefixDistA_eq (prefixDistA w v) w v rfl⟩

/-- Exact combinatorial formula for swap distance:
`swapDist2 w v = ∑_{j=1}^{2n} |w_A[j] - v_A[j]|`. -/
theorem swapDist2_eq_sum_abs_prefixCountA {n : ℕ} (w v : BalancedWord2 n) :
    swapDist2 w v = ∑ j ∈ Finset.Icc 1 (2 * n),
      (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat :=
  le_antisymm
    (swapDist2_le_of_swapSteps2 (swapSteps2_of_prefixDistA_eq (prefixDistA w v) w v rfl))
    (prefixDistA_le_of_swapSteps2 (swapSteps2_swapDist2_of_exists (exists_swapSteps2 w v)))

/-- The unsigned lattice-path area `rho1` and swap distance `swapDist2` satisfy
`rho1 w v = (1 / n ^ 2) * swapDist2 w v`. -/
theorem rho1_eq_inv_sq_mul_swapDist2 {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v = (1 / (n : ℝ) ^ 2) * (swapDist2 w v : ℝ) := by
  rw [rho1_eq_sum_abs_prefixCountA, swapDist2_eq_sum_abs_prefixCountA, Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (natCast_toNat_abs_sub _ _).symm

/-- Rescaled form `n ^ 2 * rho1 w v = swapDist2 w v` when `0 < n`. -/
theorem mul_sq_rho1_eq_swapDist2 {n : ℕ} (hn : 0 < n) (w v : BalancedWord2 n) :
    (n : ℝ) ^ 2 * rho1 w v = (swapDist2 w v : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rho1_eq_inv_sq_mul_swapDist2]; field_simp

/-- `swapDist2 w v = 0` holds if and only if `w = v`. -/
theorem swapDist2_eq_zero_iff {n : ℕ} {w v : BalancedWord2 n} :
    swapDist2 w v = 0 ↔ w = v := by
  constructor
  · intro h0
    have hsteps := swapSteps2_swapDist2_of_exists (exists_swapSteps2 w v)
    rwa [h0, swapSteps2_zero_iff] at hsteps
  · rintro rfl; exact swapDist2_self w

/-- Triangle inequality for `swapDist2`. -/
theorem swapDist2_triangle {n : ℕ} (w u v : BalancedWord2 n) :
    swapDist2 w v ≤ swapDist2 w u + swapDist2 u v :=
  swapDist2_le_of_swapSteps2 <| (swapSteps2_swapDist2_of_exists (exists_swapSteps2 w u)).trans
    (swapSteps2_swapDist2_of_exists (exists_swapSteps2 u v))

@[simp]
theorem rho1_self {n : ℕ} (w : BalancedWord2 n) : rho1 w w = 0 := by
  rw [rho1_eq_inv_sq_mul_swapDist2, swapDist2_self]; simp

/-- For `0 < n`, `rho1 w v = 0` holds if and only if `w = v`. -/
theorem rho1_eq_zero_iff {n : ℕ} (hn : 0 < n) {w v : BalancedWord2 n} :
    rho1 w v = 0 ↔ w = v := by
  have hpos : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  rw [rho1_eq_inv_sq_mul_swapDist2, mul_eq_zero, or_iff_right hpos.ne', Nat.cast_eq_zero,
    swapDist2_eq_zero_iff]

/-- Triangle inequality for `rho1`. -/
theorem rho1_triangle {n : ℕ} (w u v : BalancedWord2 n) :
    rho1 w v ≤ rho1 w u + rho1 u v := by
  simp only [rho1_eq_inv_sq_mul_swapDist2, ← mul_add]; gcongr
  exact_mod_cast swapDist2_triangle w u v

/-- For `0 < n`, `rhoInfty w v = 0` holds if and only if `w = v`. -/
theorem rhoInfty_eq_zero_iff {n : ℕ} (hn : 0 < n) {w v : BalancedWord2 n} :
    rhoInfty w v = 0 ↔ w = v := by
  have hpos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  rw [rhoInfty_eq_two_div_sup_abs_prefixCountA, mul_eq_zero, or_iff_right hpos.ne',
    Nat.cast_eq_zero]
  constructor
  · intro hsup
    rw [BalancedWord2.eq_iff_forall_prefixCountA]; intro j hj
    have hle : (|(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)|).toNat ≤ 0 := by
      rw [← hsup]
      exact Finset.le_sup (f := fun k ↦ (|(prefixCountA w k : ℤ) - (prefixCountA v k : ℤ)|).toNat)
        hj
    exact toNat_abs_sub_eq_zero.mp (Nat.le_zero.mp hle)
  · rintro rfl; simp

/-- Triangle inequality for `rhoInfty`. -/
theorem rhoInfty_triangle {n : ℕ} (w u v : BalancedWord2 n) :
    rhoInfty w v ≤ rhoInfty w u + rhoInfty u v := by
  simp only [rhoInfty_eq_two_div_sup_abs_prefixCountA, ← mul_add]; gcongr
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (Finset.sup_le fun j hj ↦ ?_)
  have h1 := Finset.le_sup (f := fun k ↦ (|(prefixCountA w k : ℤ) - (prefixCountA u k : ℤ)|).toNat)
    hj
  have h2 := Finset.le_sup (f := fun k ↦ (|(prefixCountA u k : ℤ) - (prefixCountA v k : ℤ)|).toNat)
    hj
  have htri : |(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| ≤
      |(prefixCountA w j : ℤ) - (prefixCountA u j : ℤ)| +
        |(prefixCountA u j : ℤ) - (prefixCountA v j : ℤ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((prefixCountA w j : ℤ) - (prefixCountA u j : ℤ))
      ((prefixCountA u j : ℤ) - (prefixCountA v j : ℤ))
  have ha : 0 ≤ |(prefixCountA w j : ℤ) - (prefixCountA v j : ℤ)| := abs_nonneg _
  have hb : 0 ≤ |(prefixCountA w j : ℤ) - (prefixCountA u j : ℤ)| := abs_nonneg _
  have hc : 0 ≤ |(prefixCountA u j : ℤ) - (prefixCountA v j : ℤ)| := abs_nonneg _
  omega

/-- Comparison `rho1 w v ≤ rhoInfty w v` between the area metric and the supremum metric. -/
theorem rho1_le_rhoInfty {n : ℕ} (w v : BalancedWord2 n) :
    rho1 w v ≤ rhoInfty w v := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rho1_eq_sum_abs_prefixCountA, rhoInfty_eq_two_div_sup_abs_prefixCountA]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [rho1_eq_sum_abs_prefixCountA]
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)| ≤
        (2 * n : ℝ) * (((n : ℝ) / 2) * rhoInfty w v) :=
    calc ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)|
        ≤ ∑ _j ∈ Finset.Icc 1 (2 * n), (((n : ℝ) / 2) * rhoInfty w v) :=
          Finset.sum_le_sum fun j hj ↦
            abs_prefixCountA_sub_le_half_mul_rhoInfty w v (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      _ = (2 * n : ℝ) * (((n : ℝ) / 2) * rhoInfty w v) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
            show 2 * n + 1 - 1 = 2 * n by omega]; push_cast; ring
  calc (1 / (n : ℝ) ^ 2) *
        ∑ j ∈ Finset.Icc 1 (2 * n), |(prefixCountA w j : ℝ) - (prefixCountA v j : ℝ)|
      ≤ (1 / (n : ℝ) ^ 2) * ((2 * n : ℝ) * (((n : ℝ) / 2) * rhoInfty w v)) := by gcongr
    _ = rhoInfty w v := by have hne : (n : ℝ) ≠ 0 := hnpos.ne'; field_simp

/-! ### Reflection Principle tail bound (`\label{Prop:Refletion}`, `Revision3-arXiv.tex:254-294`) -/

private def wordExcess {n : ℕ} (w : BalancedWord2 n) (j : ℕ) : ℤ :=
  (prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)

private lemma natAbs_wordExcess_succ_le {n : ℕ} (w : BalancedWord2 n) {j : ℕ} (hj : j < 2 * n) :
    (wordExcess w (j + 1)).natAbs ≤ (wordExcess w j).natAbs + 1 := by
  unfold wordExcess; rw [prefixCountA_succ w hj, prefixCountB_succ w hj]
  cases w.letter ⟨j, hj⟩ <;> simp <;> omega

private def reflectAfter {n : ℕ} (w : BalancedWord2 n) (j₀ : ℕ) (i : Fin (2 * n)) : Letter2 :=
  if i.val < j₀ then w.letter i else (w.letter i).flip

private def rawPrefixExcess {m : ℕ} (f : Fin m → Letter2) (k : ℕ) : ℤ :=
  ((Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ f i = .A).card : ℤ) -
    ((Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ f i = .B).card : ℤ)

private lemma rawPrefixExcess_reflectAfter {n : ℕ} (w : BalancedWord2 n) {j₀ k : ℕ}
    (hk : k ≤ j₀) : rawPrefixExcess (reflectAfter w j₀) k = wordExcess w k := by
  have hfilt (c : Letter2) :
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < k ∧ reflectAfter w j₀ i = c) =
        Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < k ∧ w.letter i = c) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; dsimp only [reflectAfter]
    by_cases hlt : i.val < k
    · have hij : i.val < j₀ := lt_of_lt_of_le hlt hk; simp [hlt, hij]
    · simp [hlt]
  simp [rawPrefixExcess, wordExcess, prefixCountA_def, prefixCountB_def, hfilt]

private lemma card_A_reflectAfter {n : ℕ} (w : BalancedWord2 n) (j₀ : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ reflectAfter w j₀ i = .A).card =
      prefixCountA w j₀ + (n - prefixCountB w j₀) := by
  have hpart : (Finset.univ.filter fun i : Fin (2 * n) ↦ reflectAfter w j₀ i = .A) =
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j₀ ∧ w.letter i = .A) ∪
        (Finset.univ.filter fun i : Fin (2 * n) ↦ ¬ i.val < j₀ ∧ w.letter i = .B) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; dsimp only [reflectAfter]
    by_cases hlt : i.val < j₀
    · simp [hlt]
    · cases w.letter i <;> simp [hlt]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j₀ ∧ w.letter i = .A)
      (Finset.univ.filter fun i : Fin (2 * n) ↦ ¬ i.val < j₀ ∧ w.letter i = .B) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hB_split : (Finset.univ.filter fun i : Fin (2 * n) ↦ w.letter i = .B) =
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j₀ ∧ w.letter i = .B) ∪
        (Finset.univ.filter fun i : Fin (2 * n) ↦ ¬ i.val < j₀ ∧ w.letter i = .B) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hlt : i.val < j₀ <;> simp [hlt]
  have hB_disj : Disjoint
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < j₀ ∧ w.letter i = .B)
      (Finset.univ.filter fun i : Fin (2 * n) ↦ ¬ i.val < j₀ ∧ w.letter i = .B) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hB_card := congrArg Finset.card hB_split
  rw [w.card_B, Finset.card_union_of_disjoint hB_disj, ← prefixCountB_def] at hB_card
  rw [hpart, Finset.card_union_of_disjoint hdisj, ← prefixCountA_def]
  omega

private lemma card_words_with_card_A {m k : ℕ} :
    (Finset.univ.filter fun f : Fin m → Letter2 ↦
      (Finset.univ.filter fun i : Fin m ↦ f i = .A).card = k).card = m.choose k := by
  have hbij :
      (Finset.univ.filter fun f : Fin m → Letter2 ↦
        (Finset.univ.filter fun i : Fin m ↦ f i = .A).card = k).card =
      ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun i : Fin m ↦ f i = .A) ?_ ?_ ?_
    · intro f hf; rw [mem_filter] at hf; exact mem_powersetCard.mpr ⟨subset_univ _, hf.2⟩
    · intro f₁ _ f₂ _ heq; funext i
      have hiff : f₁ i = .A ↔ f₂ i = .A := by simpa using Finset.ext_iff.mp heq i
      cases h1 : f₁ i <;> cases h2 : f₂ i <;> try rfl
      · exact absurd (hiff.mp h1) (by simp [h2])
      · exact absurd (hiff.mpr h2) (by simp [h1])
    · intro S hS; refine ⟨fun i ↦ if i ∈ S then .A else .B, ?_, ?_⟩
      · rw [mem_filter]
        have hflt :
            (Finset.univ.filter fun i : Fin m ↦ (if i ∈ S then Letter2.A else .B) = .A) = S := by
          ext i; simp
        exact ⟨mem_univ _, by rw [hflt]; exact (mem_powersetCard.mp hS).2⟩
      · ext i; simp
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]

private lemma exists_hit_wordExcess_of_rhoInfty {n M : ℕ} (hn : 0 < n)
    (w : BalancedWord2 n) (hw : (M : ℝ) / (n : ℝ) ≤ rhoInfty w (stdWord2 n)) :
    ∃ j ≤ 2 * n, M - 1 ≤ (wordExcess w j).natAbs := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsup_ge : M ≤ (Finset.Icc 1 (2 * n)).sup fun j ↦
      (|wordExcess w j - wordExcess (stdWord2 n) j|).toNat := by
    rw [rhoInfty_def] at hw
    have hmul := mul_le_mul_of_nonneg_left hw hnpos.le
    have h1 : (n : ℝ) * ((M : ℝ) / (n : ℝ)) = (M : ℝ) := mul_div_cancel₀ _ hnpos.ne'
    have h2 : (n : ℝ) * ((1 / (n : ℝ)) *
        (((Finset.Icc 1 (2 * n)).sup fun j ↦
          (|((prefixCountA w j : ℤ) - (prefixCountB w j : ℤ)) -
            ((prefixCountA (stdWord2 n) j : ℤ) -
              (prefixCountB (stdWord2 n) j : ℤ))|).toNat : ℕ) : ℝ)) =
        (((Finset.Icc 1 (2 * n)).sup fun j ↦
          (|wordExcess w j - wordExcess (stdWord2 n) j|).toNat : ℕ) : ℝ) := by
      dsimp [wordExcess]; field_simp
    rw [h1, h2] at hmul
    exact_mod_cast hmul
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (2 * n))
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun k ↦ (|wordExcess w k - wordExcess (stdWord2 n) k|).toNat)
  rw [hjeq] at hsup_ge; have hj2 := (mem_Icc.mp hj).2
  have hstd : 0 ≤ wordExcess (stdWord2 n) j ∧ wordExcess (stdWord2 n) j ≤ 1 := by
    unfold wordExcess; rw [prefixCountA_stdWord2 hj2, prefixCountB_stdWord2 hj2]; omega
  have habs_ge : (M : ℤ) ≤ |wordExcess w j - wordExcess (stdWord2 n) j| := by
    have hnn : 0 ≤ |wordExcess w j - wordExcess (stdWord2 n) j| := abs_nonneg _; omega
  have htri : |wordExcess w j - wordExcess (stdWord2 n) j| ≤ |wordExcess w j| + 1 := by
    have h := abs_sub (wordExcess w j) (wordExcess (stdWord2 n) j)
    have hstd_abs : |wordExcess (stdWord2 n) j| ≤ 1 := by rw [abs_of_nonneg hstd.1]; exact hstd.2
    linarith
  have hnat_eq : (|wordExcess w j| : ℤ) = ((wordExcess w j).natAbs : ℤ) :=
    Int.abs_eq_natAbs (wordExcess w j)
  exact ⟨j, hj2, by omega⟩

/-- Reflection Principle bound: for `1 ≤ M ≤ n`, at most `2 * (2 * n).choose (n - M + 1)` balanced
words `w ∈ BalancedWord2 n` have `rhoInfty w (stdWord2 n) ≥ M / n`. -/
theorem card_rhoInfty_stdWord2_ge_le {n M : ℕ} (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    #{w : BalancedWord2 n | (M : ℝ) / (n : ℝ) ≤ rhoInfty w (stdWord2 n)} ≤
      2 * (2 * n).choose (n - M + 1) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hM1 hMn)
  rcases eq_or_lt_of_le hM1 with rfl | hM2
  · rw [show n - 1 + 1 = n by omega]
    calc #{w : BalancedWord2 n | ((1 : ℕ) : ℝ) / (n : ℝ) ≤ rhoInfty w (stdWord2 n)}
        ≤ (Finset.univ : Finset (BalancedWord2 n)).card := Finset.card_le_univ _
      _ = (2 * n).choose n := by rw [card_univ, card_balancedWord2]
      _ ≤ 2 * (2 * n).choose n := Nat.le_mul_of_pos_left _ (by omega)
  · classical
    let d : ℕ := M - 1
    let S_w : Finset (BalancedWord2 n) :=
      {w : BalancedWord2 n | (M : ℝ) / (n : ℝ) ≤ rhoInfty w (stdWord2 n)}
    let hitIdx (w : BalancedWord2 n) : ℕ :=
      if h : ∃ j, j ≤ 2 * n ∧ d ≤ (wordExcess w j).natAbs then Nat.find h else 0
    let φ (w : BalancedWord2 n) : Fin (2 * n) → Letter2 := reflectAfter w (hitIdx w)
    let T : Finset (Fin (2 * n) → Letter2) := Finset.univ.filter fun f : Fin (2 * n) → Letter2 ↦
      (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = .A).card = n + d ∨
        (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = .A).card = n - d
    have hhit_props : ∀ w ∈ S_w, hitIdx w ≤ 2 * n ∧ (wordExcess w (hitIdx w)).natAbs = d ∧
        ∀ k < hitIdx w, (wordExcess w k).natAbs < d := by
      intro w hw
      have hex := exists_hit_wordExcess_of_rhoInfty hn_pos w (mem_filter.mp hw).2
      have hdef : hitIdx w = Nat.find hex := dite_eq_left hex
      have hspec := Nat.find_spec hex; rw [← hdef] at hspec
      have hmin : ∀ k < hitIdx w, (wordExcess w k).natAbs < d := by
        intro k hk; rw [hdef] at hk; have hnot := Nat.find_min hex hk; omega
      have hpos_j : 0 < hitIdx w := by
        by_contra h0; have hz : hitIdx w = 0 := by omega
        have := hspec.2; rw [hz, show wordExcess w 0 = 0 by simp [wordExcess]] at this; omega
      have hprev := hmin (hitIdx w - 1) (by omega)
      have hstep := natAbs_wordExcess_succ_le w (j := hitIdx w - 1) (by omega)
      rw [show hitIdx w - 1 + 1 = hitIdx w by omega] at hstep
      exact ⟨hspec.1, by omega, hmin⟩
    have hmaps : Set.MapsTo φ S_w T := by
      intro w hw; obtain ⟨_, hnat, _⟩ := hhit_props w hw; rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩; dsimp [φ]; rw [card_A_reflectAfter]
      have := prefixCountB_le w (hitIdx w); have := prefixCountA_le w (hitIdx w)
      unfold wordExcess at hnat; omega
    have hinj : Set.InjOn φ S_w := by
      intro w₁ hw₁ w₂ hw₂ hφ
      obtain ⟨_, hnat₁, hmin₁⟩ := hhit_props w₁ hw₁
      obtain ⟨_, hnat₂, hmin₂⟩ := hhit_props w₂ hw₂
      have hj_eq : hitIdx w₁ = hitIdx w₂ := by
        rcases lt_trichotomy (hitIdx w₁) (hitIdx w₂) with hlt | heq | hgt
        · exfalso
          have hexc : wordExcess w₁ (hitIdx w₁) = wordExcess w₂ (hitIdx w₁) := by
            rw [← rawPrefixExcess_reflectAfter w₁ le_rfl, ← rawPrefixExcess_reflectAfter w₂ hlt.le]
            exact congrArg (fun f ↦ rawPrefixExcess f (hitIdx w₁)) hφ
          exact absurd (hexc ▸ hnat₁) (hmin₂ _ hlt).ne
        · exact heq
        · exfalso
          have hexc : wordExcess w₂ (hitIdx w₂) = wordExcess w₁ (hitIdx w₂) := by
            rw [← rawPrefixExcess_reflectAfter w₂ le_rfl, ← rawPrefixExcess_reflectAfter w₁ hgt.le]
            exact (congrArg (fun f ↦ rawPrefixExcess f (hitIdx w₂)) hφ).symm
          exact absurd (hexc ▸ hnat₂) (hmin₁ _ hgt).ne
      ext i; have hi := congrFun hφ i; dsimp [φ, reflectAfter] at hi; rw [hj_eq] at hi
      by_cases hlt : i.val < hitIdx w₂
      · simpa [hlt] using hi
      · simp only [hlt, ↓reduceIte] at hi; simpa using congrArg Letter2.flip hi
    have hT_le : T.card ≤ 2 * (2 * n).choose (n - M + 1) := by
      rw [show T = (Finset.univ.filter fun f : Fin (2 * n) → Letter2 ↦
          (Finset.univ.filter fun i ↦ f i = .A).card = n + d) ∪
          (Finset.univ.filter fun f : Fin (2 * n) → Letter2 ↦
            (Finset.univ.filter fun i ↦ f i = .A).card = n - d) by ext f; simp [T]]
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [card_words_with_card_A, card_words_with_card_A,
        ← Nat.choose_symm (by omega : n + d ≤ 2 * n),
        show 2 * n - (n + d) = n - M + 1 by omega, show n - d = n - M + 1 by omega]
      omega
    exact le_trans (Finset.card_le_card_of_injOn φ hmaps hinj) hT_le

/-! ### Asymptotic ratio characterizations and central binomial Gaussian tail (`Cor:Stirling`) -/

/-- For a sequence `b` with `∀ n, 0 < b n`, `a =o[atTop] b` holds if and only if
`a n / b n → 0` as `n → ∞`. -/
theorem isLittleO_iff_tendsto_div_zero {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    a =o[Filter.atTop] b ↔ Filter.Tendsto (fun n ↦ a n / b n) Filter.atTop (𝓝 0) :=
  Asymptotics.isLittleO_iff_tendsto fun n h0 ↦ absurd h0 (hb n).ne'

/-- For nonnegative `a` and strictly positive `b`, `a =O[atTop] b` holds if and only if `a n / b n`
is eventually bounded above. -/
theorem isBigO_iff_eventually_div_le {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 < b n) :
    a =O[Filter.atTop] b ↔ ∃ C : ℝ, ∀ᶠ n in Filter.atTop, a n / b n ≤ C := by
  rw [Asymptotics.isBigO_iff]
  constructor <;> rintro ⟨C, hC⟩ <;> refine ⟨C, hC.mono fun n hn ↦ ?_⟩ <;>
    rw [Real.norm_of_nonneg (ha n), Real.norm_of_nonneg (hb n).le] at *
  · exact (div_le_iff₀ (hb n)).mpr hn
  · exact (div_le_iff₀ (hb n)).mp hn

/-- For a sequence `b` with `∀ n, 0 < b n`, `a ~[atTop] b` holds if and only if
`a n / b n → 1` as `n → ∞`. -/
theorem isEquivalent_iff_tendsto_div_one {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    a ~[Filter.atTop] b ↔ Filter.Tendsto (fun n ↦ a n / b n) Filter.atTop (𝓝 1) :=
  Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun n ↦ (hb n).ne')

private lemma choose_two_mul_sub_div_centralBinom_eq_prod {n k : ℕ} (hk : k ≤ n) :
    ((2 * n).choose (n - k) : ℝ) / ((2 * n).choose n : ℝ) =
      ∏ i ∈ Finset.range k, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1 + (i : ℝ))) := by
  induction k with
  | zero =>
    have hpos : (0 : ℝ) < (2 * n).choose n :=
      Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_pos n)
    simp [div_self hpos.ne']
  | succ m ihm =>
    have hm : m ≤ n := Nat.le_of_succ_le hk
    rw [Finset.prod_range_succ, ← ihm hm]
    have hchoose := Nat.choose_succ_right_eq (2 * n) (n - (m + 1))
    rw [show n - (m + 1) + 1 = n - m by omega,
      show 2 * n - (n - (m + 1)) = n + 1 + m by omega] at hchoose
    have hstep_real : ((2 * n).choose (n - (m + 1)) : ℝ) * ((n : ℝ) + 1 + (m : ℝ)) =
        ((2 * n).choose (n - m) : ℝ) * ((n : ℝ) - (m : ℝ)) := by
      have hr := congrArg (Nat.cast (R := ℝ)) hchoose
      push_cast at hr; rw [Nat.cast_sub hm] at hr; linarith
    have hden1 : ((2 * n).choose n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose n ▸ Nat.centralBinom_ne_zero n)
    have hden2 : (n : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hden1 (mul_ne_zero hden1 hden2)]
    linear_combination ((2 * n).choose n : ℝ) * hstep_real

private lemma one_sub_div_one_add_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x) / (1 + x) ≤ Real.exp (-2 * x) := by
  have hexp := Real.exp_le_two_add_div_two_sub (x := 2 * x) (by linarith) (by linarith)
  have hpos1 : 0 < 1 - x := by linarith
  have hpos2 : 0 < 1 + x := by linarith
  rw [show (2 + 2 * x) / (2 - 2 * x) = (1 + x) / (1 - x) by field_simp [hpos1.ne']] at hexp
  have hexp' : (1 - x) * Real.exp (2 * x) ≤ 1 + x := by rwa [le_div_iff₀ hpos1, mul_comm] at hexp
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, ← one_div,
    div_le_div_iff₀ hpos2 (Real.exp_pos _)]
  linarith

private lemma exp_le_one_sub_div_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-2 * x - 2 * x ^ 3 / (1 - x)) ≤ (1 - x) / (1 + x) := by
  let u : ℝ := 2 * x + 2 * x ^ 3 / (1 - x)
  have hpos1 : 0 < 1 - x := by linarith
  have hpos2 : 0 < 1 + x := by linarith
  have hu_ge : 2 * x ≤ u := by
    have hterm : 0 ≤ 2 * x ^ 3 / (1 - x) := by positivity
    dsimp [u]; linarith
  have hquad := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ u)
  have hrat : (1 + x) / (1 - x) = 1 + u + (2 * x) ^ 2 / 2 := by
    dsimp [u]; field_simp [hpos1.ne']; ring
  have hle_exp : (1 + x) / (1 - x) ≤ Real.exp u := by
    have hsq : (2 * x) ^ 2 ≤ u ^ 2 := by nlinarith
    linarith
  rw [show -2 * x - 2 * x ^ 3 / (1 - x) = -u by dsimp [u]; ring, Real.exp_neg, ← one_div,
    div_le_div_iff₀ (Real.exp_pos u) hpos2]
  have hmul : 1 + x ≤ Real.exp u * (1 - x) := (div_le_iff₀ hpos1).mp hle_exp
  linarith

private lemma sum_range_two_mul_add_one (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Finite-`n` central binomial Gaussian upper bound: for all `k ≤ n`,
`(2 * n).choose (n - k) / (2 * n).choose n ≤ exp (-k ^ 2 / (n + 1 / 2))`. -/
theorem choose_two_mul_sub_div_centralBinom_le_exp {n k : ℕ} (hk : k ≤ n) :
    ((2 * n).choose (n - k) : ℝ) / ((2 * n).choose n : ℝ) ≤
      Real.exp (-((k : ℝ) ^ 2) / ((n : ℝ) + 1 / 2)) := by
  rw [choose_two_mul_sub_div_centralBinom_eq_prod hk]
  let x : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)
  have hden : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hprod_le : ∏ i ∈ Finset.range k, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1 + (i : ℝ))) ≤
      ∏ i ∈ Finset.range k, Real.exp (-2 * x i) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      have hle : (i : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hk
      exact div_nonneg (by linarith) (by positivity)
    · intro i hi
      have hi_lt : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_trans (Finset.mem_range.mp hi) hk
      have hx1 : x i < 1 := by dsimp [x]; rw [div_lt_one hden]; linarith
      have hfac : ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1 + (i : ℝ)) = (1 - x i) / (1 + x i) := by
        dsimp [x]; field_simp [hden.ne', show (n : ℝ) + 1 + (i : ℝ) ≠ 0 by positivity]; ring
      rw [hfac]; exact one_sub_div_one_add_le_exp (by dsimp [x]; positivity) hx1
  refine le_trans hprod_le ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hterm (i : ℕ) : -2 * x i = -((2 * (i : ℝ) + 1) / ((n : ℝ) + 1 / 2)) := by dsimp [x]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_two_mul_add_one, neg_div]
  exact le_rfl

private lemma exp_lower_choose_two_mul_sub_div_centralBinom {n k : ℕ} (hn : 0 < n)
    (hk2 : 2 * k ≤ n) :
    Real.exp (-((k : ℝ) ^ 2) / ((n : ℝ) + 1 / 2) - 4 * (k : ℝ) ^ 4 / (n : ℝ) ^ 3) ≤
      ((2 * n).choose (n - k) : ℝ) / ((2 * n).choose n : ℝ) := by
  rw [choose_two_mul_sub_div_centralBinom_eq_prod (by omega : k ≤ n)]
  let x : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hx_le_half {i : ℕ} (hi : i ∈ Finset.range k) : x i ≤ 1 / 2 := by
    have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hk2' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
    dsimp [x]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
  have hprod_ge :
      ∏ i ∈ Finset.range k, Real.exp (-2 * x i - 2 * (x i) ^ 3 / (1 - x i)) ≤
        ∏ i ∈ Finset.range k, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1 + (i : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
    have hfac : ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1 + (i : ℝ)) = (1 - x i) / (1 + x i) := by
      dsimp [x]; field_simp [hden.ne', show (n : ℝ) + 1 + (i : ℝ) ≠ 0 by positivity]; ring
    rw [hfac]
    exact exp_le_one_sub_div_one_add (by dsimp [x]; positivity) (by linarith [hx_le_half hi])
  refine le_trans ?_ hprod_ge
  rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
  have hlin_sum : ∑ i ∈ Finset.range k, (-2 * x i - 2 * (x i) ^ 3 / (1 - x i)) =
      -((k : ℝ) ^ 2) / ((n : ℝ) + 1 / 2) - ∑ i ∈ Finset.range k, (2 * (x i) ^ 3 / (1 - x i)) := by
    rw [Finset.sum_sub_distrib]; congr 1
    have hterm (i : ℕ) : -2 * x i = -((2 * (i : ℝ) + 1) / ((n : ℝ) + 1 / 2)) := by dsimp [x]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_two_mul_add_one, neg_div]
  have hcubic_sum :
      ∑ i ∈ Finset.range k, (2 * (x i) ^ 3 / (1 - x i)) ≤ 4 * (k : ℝ) ^ 4 / (n : ℝ) ^ 3 :=
    calc ∑ i ∈ Finset.range k, (2 * (x i) ^ 3 / (1 - x i))
        ≤ ∑ _i ∈ Finset.range k, (4 * ((k : ℝ) / (n : ℝ)) ^ 3) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
          have hx0 : 0 ≤ x i := by dsimp [x]; positivity
          have hx_kn : x i ≤ (k : ℝ) / (n : ℝ) := by
            dsimp [x]; rw [div_le_div_iff₀ hden hnpos]; nlinarith
          have h1 : 2 * (x i) ^ 3 / (1 - x i) ≤ 4 * (x i) ^ 3 := by
            rw [div_le_iff₀ (by linarith [hx_le_half hi])]
            have hx3 : 0 ≤ (x i) ^ 3 := pow_nonneg hx0 3
            nlinarith [hx_le_half hi]
          exact le_trans h1 (by gcongr)
      _ = 4 * (k : ℝ) ^ 4 / (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hlin_sum]; linarith

/-- Central binomial Gaussian asymptotic equivalence: if `k n = o(n ^ (2 / 3))`, then
`(2 * n).choose (n - k n) / (2 * n).choose n ~[atTop] exp (-(k n) ^ 2 / n)`. -/
theorem isEquivalent_choose_two_mul_sub_div_centralBinom {k : ℕ → ℕ}
    (hk : (fun n ↦ (k n : ℝ)) =o[Filter.atTop] fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) :
    (fun n ↦ ((2 * n).choose (n - k n) : ℝ) / ((2 * n).choose n : ℝ)) ~[Filter.atTop]
      (fun n ↦ Real.exp (-((k n : ℝ) ^ 2) / (n : ℝ))) := by
  rw [isEquivalent_iff_tendsto_div_one (fun n ↦ Real.exp_pos _)]
  have hq : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (𝓝 0) := hk.tendsto_div_nhds_zero
  have hrpow_div (e : ℝ) (he : (2 : ℝ) / 3 ≤ e) :
      Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ e) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hq
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hnpos _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he)
  have hkn : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using hrpow_div 1 (by norm_num)
  have hk34 := hrpow_div ((3 : ℝ) / 4) (by norm_num)
  have hlow_exp : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-4 * ((k n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4))
      Filter.atTop (𝓝 1) := by
    have hcomp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp
      (by simpa using (hk34.pow 4).const_mul (-4))
    simpa [Function.comp_def] using hcomp
  have hhigh_exp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (((k n : ℝ) / (n : ℝ)) ^ 2))
      Filter.atTop (𝓝 1) := by
    have hcomp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp
      (by simpa using hkn.pow 2)
    simpa [Function.comp_def] using hcomp
  have hev_half : ∀ᶠ n in Filter.atTop, (k n : ℝ) / (n : ℝ) < 1 / 2 :=
    hkn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_exp hhigh_exp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hev_half] with n hn hlt
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk2 : 2 * k n ≤ n := by exact_mod_cast (by rw [div_lt_iff₀ hnpos] at hlt; linarith :
      2 * (k n : ℝ) ≤ (n : ℝ))
    rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine le_trans ?_ (exp_lower_choose_two_mul_sub_div_centralBinom hn hk2)
    apply Real.exp_le_exp.mpr
    have hrpow4 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hnpos.le]; norm_num
    rw [show -4 * ((k n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 + -((k n : ℝ) ^ 2) / (n : ℝ) =
        -((k n : ℝ) ^ 2 / (n : ℝ)) - 4 * (k n : ℝ) ^ 4 / (n : ℝ) ^ 3 by
        rw [div_pow, hrpow4]; ring,
      show -((k n : ℝ) ^ 2) / ((n : ℝ) + 1 / 2) - 4 * (k n : ℝ) ^ 4 / (n : ℝ) ^ 3 =
        -((k n : ℝ) ^ 2 / ((n : ℝ) + 1 / 2)) - 4 * (k n : ℝ) ^ 4 / (n : ℝ) ^ 3 by ring]
    have hsub_le : (k n : ℝ) ^ 2 / ((n : ℝ) + 1 / 2) ≤ (k n : ℝ) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hnpos (by linarith)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1, hev_half] with n hn hlt
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_le : k n ≤ n := by
      have : 2 * k n ≤ n := by exact_mod_cast (by rw [div_lt_iff₀ hnpos] at hlt; linarith :
        2 * (k n : ℝ) ≤ (n : ℝ))
      omega
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine le_trans (choose_two_mul_sub_div_centralBinom_le_exp hk_le) ?_
    apply Real.exp_le_exp.mpr
    have hden : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hdiff : -((k n : ℝ) ^ 2) / ((n : ℝ) + 1 / 2) - (-((k n : ℝ) ^ 2) / (n : ℝ)) =
        (k n : ℝ) ^ 2 / (2 * (n : ℝ) * ((n : ℝ) + 1 / 2)) := by
      field_simp [hnpos.ne', hden.ne']; ring
    have hle_sq :
        (k n : ℝ) ^ 2 / (2 * (n : ℝ) * ((n : ℝ) + 1 / 2)) ≤ ((k n : ℝ) / (n : ℝ)) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hnpos 2) (by nlinarith)
    linarith

/-- Explicit binomial tail bound `2 * (2 * n).choose (n - ⌊√n * p n⌋₊ + 1) / (2 * n).choose n`
bounding the proportion of balanced words with `rhoInfty w (stdWord2 n) ≥ p n / √n`. -/
noncomputable def stirlingTailBound (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * ((2 * n).choose (n - ⌊Real.sqrt n * p n⌋₊ + 1) : ℝ) / ((2 * n).choose n : ℝ)

theorem stirlingTailBound_def (p : ℕ → ℝ) (n : ℕ) :
    stirlingTailBound p n =
      2 * ((2 * n).choose (n - ⌊Real.sqrt n * p n⌋₊ + 1) : ℝ) / ((2 * n).choose n : ℝ) := by rfl

private lemma floor_sqrt_mul_le_self {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (_hx0 : 0 ≤ x)
    (hx : x < (n : ℝ) ^ ((1 : ℝ) / 6)) : ⌊Real.sqrt n * x⌋₊ ≤ n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) := by
    rw [← Real.rpow_add hnpos]
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) / 2 + 1 / 6 ≤ 1)
  have hpos12 : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
  exact Nat.floor_le_of_le (by rw [Real.sqrt_eq_rpow]; nlinarith)

/-- If `p n → ∞` and `p n = o(n ^ (1 / 6))`, then `stirlingTailBound p` is asymptotically
equivalent to `2 * exp (- (p n) ^ 2)`. -/
theorem stirlingTailBound_isEquivalent {p : ℕ → ℝ}
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hp_littleO : p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) :
    stirlingTailBound p ~[Filter.atTop] fun n ↦ 2 * Real.exp (-(p n) ^ 2) := by
  let k : ℕ → ℕ := fun n ↦ ⌊Real.sqrt n * p n⌋₊ - 1
  have hp_div : Filter.Tendsto (fun n : ℕ ↦ p n / (n : ℝ) ^ ((1 : ℝ) / 6)) Filter.atTop (𝓝 0) :=
    hp_littleO.tendsto_div_nhds_zero
  have hp_ge2 : ∀ᶠ n in Filter.atTop, 2 ≤ p n := hp_top.eventually_ge_atTop 2
  have hk_littleO : (fun n ↦ (k n : ℝ)) =o[Filter.atTop] fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ hp_div
      filter_upwards [Filter.eventually_ge_atTop 1, hp_ge2] with n hn hp2
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hk_le : (k n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * p n := by
        have h1 : (k n : ℝ) ≤ (⌊Real.sqrt n * p n⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ 1
        have h2 : (⌊Real.sqrt n * p n⌋₊ : ℝ) ≤ Real.sqrt n * p n := Nat.floor_le (by positivity)
        rw [← Real.sqrt_eq_rpow]; linarith
      rw [show (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) by
          rw [← Real.rpow_add hnpos]; norm_num]
      calc (k n : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6))
          ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) * p n) /
              ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
        _ = p n / (n : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_div_mul_left _ _ (Real.rpow_pos_of_pos hnpos _).ne'
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have hexp_eqv : (fun n ↦ Real.exp (-((k n : ℝ) ^ 2) / (n : ℝ))) ~[Filter.atTop]
      (fun n ↦ Real.exp (-(p n) ^ 2)) := by
    rw [isEquivalent_iff_tendsto_div_one (fun n ↦ Real.exp_pos _)]
    have hdiff_zero : Filter.Tendsto (fun n : ℕ ↦ -((k n : ℝ) ^ 2) / (n : ℝ) - (-(p n) ^ 2))
        Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hbound_zero : Filter.Tendsto
          (fun n : ℕ ↦ 4 * (p n / (n : ℝ) ^ ((1 : ℝ) / 6)) + 4 * (n : ℝ)⁻¹)
          Filter.atTop (𝓝 0) := by
        simpa using (hp_div.const_mul 4).add (hinv.const_mul 4)
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [Filter.eventually_ge_atTop 1, hp_ge2] with n hn hp2
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_ge1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
      have hfl_ge1 : 1 ≤ ⌊Real.sqrt n * p n⌋₊ := (Nat.one_le_floor_iff _).mpr (by nlinarith)
      let θ : ℝ := Real.sqrt n * p n - (k n : ℝ)
      have hk_cast : (k n : ℝ) = (⌊Real.sqrt n * p n⌋₊ : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub hfl_ge1, Nat.cast_one]
      have hθ1 : 1 ≤ θ := by
        dsimp [θ]; have := Nat.floor_le (by positivity : 0 ≤ Real.sqrt n * p n); linarith
      have hθ2 : θ < 2 := by dsimp [θ]; have := Nat.lt_floor_add_one (Real.sqrt n * p n); linarith
      have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
      have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hident : -((k n : ℝ) ^ 2) / (n : ℝ) - (-(p n) ^ 2) =
          (2 * θ * p n) / Real.sqrt n - θ ^ 2 / (n : ℝ) := by
        have hk_eq : (k n : ℝ) = Real.sqrt n * p n - θ := by dsimp [θ]; ring
        have hnum : -((Real.sqrt n * p n - θ) ^ 2) + p n ^ 2 * (n : ℝ) =
            2 * θ * p n * Real.sqrt n - θ ^ 2 := by nlinarith [hsq_n]
        calc -((k n : ℝ) ^ 2) / (n : ℝ) - (-(p n) ^ 2)
            = (-((Real.sqrt n * p n - θ) ^ 2) + p n ^ 2 * (n : ℝ)) / (n : ℝ) := by
                rw [hk_eq]; field_simp [hnpos.ne']; ring
          _ = (2 * θ * p n * Real.sqrt n - θ ^ 2) / (n : ℝ) := by rw [hnum]
          _ = (2 * θ * p n) / Real.sqrt n - θ ^ 2 / (n : ℝ) := by
                field_simp [hnpos.ne', hsqrt_ne]; nlinarith [hsq_n]
      rw [hident, Real.norm_eq_abs]
      have h1 : |(2 * θ * p n) / Real.sqrt n - θ ^ 2 / (n : ℝ)| ≤
          (2 * θ * p n) / Real.sqrt n + θ ^ 2 / (n : ℝ) := by
        have : 0 ≤ (2 * θ * p n) / Real.sqrt n := by positivity
        have : 0 ≤ θ ^ 2 / (n : ℝ) := by positivity
        rw [abs_le]; constructor <;> linarith
      have hsqrt_ge_rpow : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h2 : (2 * θ * p n) / Real.sqrt n ≤ 4 * (p n / (n : ℝ) ^ ((1 : ℝ) / 6)) :=
        calc (2 * θ * p n) / Real.sqrt n ≤ (4 * p n) / Real.sqrt n := by gcongr; nlinarith
          _ = 4 * (p n / Real.sqrt n) := by ring
          _ ≤ 4 * (p n / (n : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
      have h3 : θ ^ 2 / (n : ℝ) ≤ 4 * (n : ℝ)⁻¹ := by
        have : θ ^ 2 ≤ 4 := by nlinarith
        calc θ ^ 2 / (n : ℝ) ≤ 4 / (n : ℝ) := by gcongr
          _ = 4 * (n : ℝ)⁻¹ := by ring
      change |(2 * θ * p n) / Real.sqrt n - θ ^ 2 / (n : ℝ)| ≤
          4 * (p n / (n : ℝ) ^ ((1 : ℝ) / 6)) + 4 * (n : ℝ)⁻¹
      linarith
    have hexp_t :
        Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((k n : ℝ) ^ 2) / (n : ℝ) - (-(p n) ^ 2)))
          Filter.atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hdiff_zero
      simpa [Function.comp_def] using hcomp
    refine hexp_t.congr fun n ↦ ?_
    rw [Real.exp_sub]
  have hmul2 :
      (fun n ↦ 2 * (((2 * n).choose (n - k n) : ℝ) / ((2 * n).choose n : ℝ))) ~[Filter.atTop]
        (fun n ↦ 2 * Real.exp (-(p n) ^ 2)) :=
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul
      ((isEquivalent_choose_two_mul_sub_div_centralBinom hk_littleO).trans hexp_eqv)
  refine hmul2.congr_left ?_
  have hp_lt1 : ∀ᶠ n in Filter.atTop, p n / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 :=
    hp_div.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop 1, hp_ge2, hp_lt1] with n hn hp2 hlt1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hfl_ge1 : 1 ≤ ⌊Real.sqrt n * p n⌋₊ := (Nat.one_le_floor_iff _).mpr (by nlinarith)
  have hfl_le_n : ⌊Real.sqrt n * p n⌋₊ ≤ n := floor_sqrt_mul_le_self hn (by linarith)
    ((div_lt_one (Real.rpow_pos_of_pos hnpos _)).mp hlt1)
  have hidx : n - k n = n - ⌊Real.sqrt n * p n⌋₊ + 1 := by dsimp [k]; omega
  change 2 * (((2 * n).choose (n - k n) : ℝ) / ((2 * n).choose n : ℝ)) = stirlingTailBound p n
  rw [stirlingTailBound_def, hidx, mul_div_assoc]

/-- For a positive sequence `p` with `p n → ∞` and `p n = o(n ^ (1 / 6))`, the proportion of
balanced words `w ∈ BalancedWord2 n` satisfying `rhoInfty w (stdWord2 n) ≥ p n / √n` is eventually
bounded above by `stirlingTailBound p n`. -/
theorem eventually_card_rhoInfty_stdWord2_div_le_stirlingTailBound {p : ℕ → ℝ}
    (hp_pos : ∀ n, 0 < p n)
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hp_littleO : p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) :
    ∀ᶠ n in Filter.atTop,
      (#{w : BalancedWord2 n | p n / Real.sqrt n ≤ rhoInfty w (stdWord2 n)} : ℝ) /
        ((2 * n).choose n : ℝ) ≤ stirlingTailBound p n := by
  have hp_lt1 : ∀ᶠ n in Filter.atTop, p n / (n : ℝ) ^ ((1 : ℝ) / 6) < 1 :=
    hp_littleO.tendsto_div_nhds_zero.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop 1, hp_top.eventually_ge_atTop 1, hp_lt1] with
      n hn hp1 hlt1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := ⌊Real.sqrt n * p n⌋₊
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff _).mpr (by nlinarith)
  have hMn : M ≤ n := floor_sqrt_mul_le_self hn (hp_pos n).le
    ((div_lt_one (Real.rpow_pos_of_pos hnpos _)).mp hlt1)
  have hM_div_le : (M : ℝ) / (n : ℝ) ≤ p n / Real.sqrt n := by
    have hfl_le : (M : ℝ) ≤ Real.sqrt n * p n :=
      Nat.floor_le (mul_nonneg (Real.sqrt_nonneg n) (hp_pos n).le)
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnpos.le
    rw [div_le_div_iff₀ hnpos (Real.sqrt_pos.mpr hnpos)]; nlinarith
  have hsub_card : #{w : BalancedWord2 n | p n / Real.sqrt n ≤ rhoInfty w (stdWord2 n)} ≤
      #{w : BalancedWord2 n | (M : ℝ) / (n : ℝ) ≤ rhoInfty w (stdWord2 n)} :=
    Finset.card_le_card fun w hw ↦ by
      rw [mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hM_div_le hw.2⟩
  rw [stirlingTailBound_def]
  gcongr
  exact_mod_cast le_trans hsub_card (card_rhoInfty_stdWord2_ge_le hM1 hMn)

/-- Asymptotic Gaussian concentration for `rhoInfty` around `stdWord2 n`: if `p` is positive,
`p n → ∞`, and `p n = o(n ^ (1 / 6))`, then for every `ε > 0`, eventually the proportion of words
with `rhoInfty w (stdWord2 n) ≥ p n / √n` is at most `(1 + ε) * (2 * exp (- (p n) ^ 2))`. -/
theorem eventually_card_rhoInfty_stdWord2_div_le {p : ℕ → ℝ}
    (hp_pos : ∀ n, 0 < p n)
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hp_littleO : p =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      (#{w : BalancedWord2 n | p n / Real.sqrt n ≤ rhoInfty w (stdWord2 n)} : ℝ) /
        ((2 * n).choose n : ℝ) ≤ (1 + ε) * (2 * Real.exp (-(p n) ^ 2)) := by
  have heqv := stirlingTailBound_isEquivalent hp_top hp_littleO
  rw [isEquivalent_iff_tendsto_div_one (fun n ↦ by positivity)] at heqv
  have hev_ratio :
      ∀ᶠ n in Filter.atTop, stirlingTailBound p n / (2 * Real.exp (-(p n) ^ 2)) < 1 + ε :=
    heqv.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_card_rhoInfty_stdWord2_div_le_stirlingTailBound
    hp_pos hp_top hp_littleO, hev_ratio] with n hprop hrat
  exact le_trans hprop ((div_lt_iff₀ (by positivity : 0 < 2 * Real.exp (-(p n) ^ 2))).mp hrat).le

end Papers.arxiv_2207_00613
