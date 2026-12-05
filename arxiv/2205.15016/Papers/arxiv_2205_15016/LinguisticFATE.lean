module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15016.Foundations
public import Papers.arxiv_2205_15016.DiscretePFL
public import Papers.arxiv_2205_15016.CausalFATE
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Linguistic Attributes and FATE Joint Realization (Section 9)

Continuation of `Papers.«arxiv-2205.15016».CausalFATE` formalizing the linguistic partition from
Figure `\label{lmh}` and Example 9.1 (`arXiv:2205.15016v1`, lines 1117–1151) of Amir Saki and
Usef Faghihi, *"A Fundamental Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning"*
(`arXiv:2205.15016v1`).

## Main declarations

* `Papers.«arxiv-2205.15016».fateLow9`, `Papers.«arxiv-2205.15016».fateMedium9`,
  `Papers.«arxiv-2205.15016».fateHigh9`, `Papers.«arxiv-2205.15016».fatePartition9`,
  `Papers.«arxiv-2205.15016».fate9_sum_eq_one`,
  `Papers.«arxiv-2205.15016».isRuspiniPartition_fatePartition9`,
  `Papers.«arxiv-2205.15016».fateSupport9`: Piecewise-linear linguistic attributes and Ruspini
  partition on `{0, ..., 9}` and `[0, 9]`.
* `Papers.«arxiv-2205.15016».exists_fate_joint_witness`: Simultaneous joint realization on
  `(Fin 10 × Fin 9) × Fin 9` of all hypotheses of Section 9's FATE identification and partition
  theorems with exact non-zero rational effects $\mathrm{FATE}_l^m = 11/30$,
  $\mathrm{FATE}_m^h = 11/30$, and $\mathrm{FATE}_l^h = 11/15$.

## Source correspondence

* Section 9, Example (`\label{lmh}`, lines 1117–1150): `fateLow9`, `fateMedium9`, `fateHigh9`,
  `fatePartition9`, `fate9_sum_eq_one`, `isRuspiniPartition_fatePartition9`, `fateSupport9`,
  `exists_fate_joint_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_15016

section LinguisticAttributesAndWitness

/-- Piecewise-linear "low" fuzzy attribute on `[0, 9]`, equal to `(9 / 2 - t) / (9 / 2)` on
`[0, 9 / 2]` and `0` for `9 / 2 ≤ t`. -/
def fateLow9 (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((9 / 2 - t) / (9 / 2))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Definitional unfolding of `fateLow9`. -/
theorem fateLow9_def (t : ℝ) :
    fateLow9 t = ⟨max 0 (min 1 ((9 / 2 - t) / (9 / 2))),
      le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ := rfl

/-- Real-valued formula for `fateLow9`. -/
@[simp, grind =]
lemma coe_fateLow9 (t : ℝ) : (fateLow9 t : ℝ) = max 0 (min 1 ((9 / 2 - t) / (9 / 2))) := rfl

/-- Upper bound `≤ 1` for the piecewise-linear "medium" fuzzy attribute on `ℝ`. -/
lemma fateMedium9_le_one (t : ℝ) :
    max 0 (min (t / (9 / 2)) ((9 - t) / (9 / 2))) ≤ 1 :=
  max_le zero_le_one (by
    linarith [min_le_left (t / (9 / 2)) ((9 - t) / (9 / 2)),
      min_le_right (t / (9 / 2)) ((9 - t) / (9 / 2))])

/-- Piecewise-linear "medium" fuzzy attribute on `[0, 9]`, equal to `t / (9 / 2)` on
`[0, 9 / 2]` and `(9 - t) / (9 / 2)` on `[9 / 2, 9]`. -/
def fateMedium9 (t : ℝ) : unitInterval :=
  ⟨max 0 (min (t / (9 / 2)) ((9 - t) / (9 / 2))), le_max_left 0 _, fateMedium9_le_one t⟩

/-- Definitional unfolding of `fateMedium9`. -/
theorem fateMedium9_def (t : ℝ) :
    fateMedium9 t = ⟨max 0 (min (t / (9 / 2)) ((9 - t) / (9 / 2))),
      le_max_left 0 _, fateMedium9_le_one t⟩ := rfl

/-- Real-valued formula for `fateMedium9`. -/
@[simp, grind =]
lemma coe_fateMedium9 (t : ℝ) :
    (fateMedium9 t : ℝ) = max 0 (min (t / (9 / 2)) ((9 - t) / (9 / 2))) := rfl

/-- Piecewise-linear "high" fuzzy attribute on `[0, 9]`, equal to `0` for `t ≤ 9 / 2` and
`(t - 9 / 2) / (9 / 2)` on `[9 / 2, 9]`. -/
def fateHigh9 (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((t - 9 / 2) / (9 / 2))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Definitional unfolding of `fateHigh9`. -/
theorem fateHigh9_def (t : ℝ) :
    fateHigh9 t = ⟨max 0 (min 1 ((t - 9 / 2) / (9 / 2))),
      le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ := rfl

/-- Real-valued formula for `fateHigh9`. -/
@[simp, grind =]
lemma coe_fateHigh9 (t : ℝ) : (fateHigh9 t : ℝ) = max 0 (min 1 ((t - 9 / 2) / (9 / 2))) := rfl

/-- For `t ≤ 0`, `fateLow9 t` equals `1`. -/
lemma coe_fateLow9_of_le_zero {t : ℝ} (ht : t ≤ 0) : (fateLow9 t : ℝ) = 1 := by
  rw [coe_fateLow9, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- On `[0, 9 / 2]`, `fateLow9 t` equals `(9 / 2 - t) / (9 / 2)`. -/
lemma coe_fateLow9_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 (9 / 2)) :
    (fateLow9 t : ℝ) = (9 / 2 - t) / (9 / 2) := by
  rw [coe_fateLow9, min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]

/-- For `9 / 2 ≤ t`, `fateLow9 t` vanishes. -/
lemma coe_fateLow9_of_ge_half {t : ℝ} (ht : 9 / 2 ≤ t) : (fateLow9 t : ℝ) = 0 := by
  rw [coe_fateLow9, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- For `t ≤ 0`, `fateMedium9 t` vanishes. -/
lemma coe_fateMedium9_of_le_zero {t : ℝ} (ht : t ≤ 0) : (fateMedium9 t : ℝ) = 0 := by
  rw [coe_fateMedium9, min_eq_left (by linarith), max_eq_left (by linarith)]

/-- On `[0, 9 / 2]`, `fateMedium9 t` equals `t / (9 / 2)`. -/
lemma coe_fateMedium9_of_mem_Icc_left {t : ℝ} (ht : t ∈ Set.Icc 0 (9 / 2)) :
    (fateMedium9 t : ℝ) = t / (9 / 2) := by
  rw [coe_fateMedium9, min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

/-- On `[9 / 2, 9]`, `fateMedium9 t` equals `(9 - t) / (9 / 2)`. -/
lemma coe_fateMedium9_of_mem_Icc_right {t : ℝ} (ht : t ∈ Set.Icc (9 / 2) 9) :
    (fateMedium9 t : ℝ) = (9 - t) / (9 / 2) := by
  rw [coe_fateMedium9, min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]

/-- For `9 ≤ t`, `fateMedium9 t` vanishes. -/
lemma coe_fateMedium9_of_ge_nine {t : ℝ} (ht : 9 ≤ t) : (fateMedium9 t : ℝ) = 0 := by
  rw [coe_fateMedium9, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- For `t ≤ 9 / 2`, `fateHigh9 t` vanishes. -/
lemma coe_fateHigh9_of_le_half {t : ℝ} (ht : t ≤ 9 / 2) : (fateHigh9 t : ℝ) = 0 := by
  rw [coe_fateHigh9, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- On `[9 / 2, 9]`, `fateHigh9 t` equals `(t - 9 / 2) / (9 / 2)`. -/
lemma coe_fateHigh9_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (9 / 2) 9) :
    (fateHigh9 t : ℝ) = (t - 9 / 2) / (9 / 2) := by
  rw [coe_fateHigh9, min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

/-- For `9 ≤ t`, `fateHigh9 t` equals `1`. -/
lemma coe_fateHigh9_of_ge_nine {t : ℝ} (ht : 9 ≤ t) : (fateHigh9 t : ℝ) = 1 := by
  rw [coe_fateHigh9, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Base-point zero of `fateLow9` at `t = 9` in `ℝ`. -/
theorem coe_fateLow9_nine : (fateLow9 9 : ℝ) = 0 := coe_fateLow9_of_ge_half (by norm_num)
/-- Base-point zero of `fateLow9` at `t = 9` in `unitInterval`. -/
@[simp] theorem fateLow9_nine : fateLow9 9 = 0 := Subtype.ext coe_fateLow9_nine
/-- Base-point zero of `fateMedium9` at `t = 0` in `ℝ`. -/
theorem coe_fateMedium9_zero : (fateMedium9 0 : ℝ) = 0 := coe_fateMedium9_of_le_zero le_rfl
/-- Base-point zero of `fateMedium9` at `t = 0` in `unitInterval`. -/
@[simp] theorem fateMedium9_zero : fateMedium9 0 = 0 := Subtype.ext coe_fateMedium9_zero
/-- Base-point zero of `fateMedium9` at `t = 9` in `ℝ`. -/
theorem coe_fateMedium9_nine : (fateMedium9 9 : ℝ) = 0 := coe_fateMedium9_of_ge_nine le_rfl
/-- Base-point zero of `fateMedium9` at `t = 9` in `unitInterval`. -/
@[simp] theorem fateMedium9_nine : fateMedium9 9 = 0 := Subtype.ext coe_fateMedium9_nine
/-- Base-point zero of `fateHigh9` at `t = 0` in `ℝ`. -/
theorem coe_fateHigh9_zero : (fateHigh9 0 : ℝ) = 0 := coe_fateHigh9_of_le_half (by norm_num)
/-- Base-point zero of `fateHigh9` at `t = 0` in `unitInterval`. -/
@[simp] theorem fateHigh9_zero : fateHigh9 0 = 0 := Subtype.ext coe_fateHigh9_zero

/-- Continuity of `fateLow9` on `ℝ`. -/
theorem continuous_fateLow9 : Continuous fateLow9 :=
  Continuous.subtype_mk (continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const (9 / 2)))) _

/-- Continuity of `fateMedium9` on `ℝ`. -/
theorem continuous_fateMedium9 : Continuous fateMedium9 :=
  Continuous.subtype_mk (continuous_const.max
    (((continuous_id : Continuous (fun t : ℝ ↦ t)).div_const (9 / 2)).min
      ((continuous_const.sub continuous_id).div_const (9 / 2)))) _

/-- Continuity of `fateHigh9` on `ℝ`. -/
theorem continuous_fateHigh9 : Continuous fateHigh9 :=
  Continuous.subtype_mk (continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const (9 / 2)))) _

/-- `fateLow9` is a normal fuzzy attribute (attaining `1` at `0`). -/
theorem isNormalFuzzySet_fateLow9 : IsNormalFuzzySet fateLow9 := by
  rw [isNormalFuzzySet_iff]; refine ⟨0, Subtype.ext ?_⟩
  rw [coe_fateLow9_of_mem_Icc ⟨le_rfl, by norm_num⟩]; norm_num

/-- `fateMedium9` is a normal fuzzy attribute (attaining `1` at `9 / 2`). -/
theorem isNormalFuzzySet_fateMedium9 : IsNormalFuzzySet fateMedium9 := by
  rw [isNormalFuzzySet_iff]; refine ⟨9 / 2, Subtype.ext ?_⟩
  rw [coe_fateMedium9_of_mem_Icc_left ⟨by norm_num, le_rfl⟩]; norm_num

/-- `fateHigh9` is a normal fuzzy attribute (attaining `1` at `9`). -/
theorem isNormalFuzzySet_fateHigh9 : IsNormalFuzzySet fateHigh9 := by
  rw [isNormalFuzzySet_iff]; refine ⟨9, Subtype.ext ?_⟩
  rw [coe_fateHigh9_of_mem_Icc ⟨by norm_num, le_rfl⟩]; norm_num

/-- Ruspini partition sum of `fateLow9`, `fateMedium9`, and `fateHigh9` on `[0, 9]`. -/
theorem fate9_sum_eq_one_on_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 9) :
    (fateLow9 t : ℝ) + (fateMedium9 t : ℝ) + (fateHigh9 t : ℝ) = 1 := by
  by_cases hhalf : t ≤ 9 / 2
  · rw [coe_fateLow9_of_mem_Icc ⟨ht.1, hhalf⟩, coe_fateMedium9_of_mem_Icc_left ⟨ht.1, hhalf⟩,
      coe_fateHigh9_of_le_half hhalf]; ring
  · have hhalf' : 9 / 2 ≤ t := le_of_not_ge hhalf
    rw [coe_fateLow9_of_ge_half hhalf', coe_fateMedium9_of_mem_Icc_right ⟨hhalf', ht.2⟩,
      coe_fateHigh9_of_mem_Icc ⟨hhalf', ht.2⟩]; ring

/-- Global Ruspini partition sum of `fateLow9`, `fateMedium9`, and `fateHigh9` on `ℝ`. -/
theorem fate9_sum_eq_one (t : ℝ) :
    (fateLow9 t : ℝ) + (fateMedium9 t : ℝ) + (fateHigh9 t : ℝ) = 1 := by
  simp only [coe_fateLow9, coe_fateMedium9, coe_fateHigh9, max_def, min_def]; split_ifs <;> linarith

/-- The three-element linguistic fuzzy partition `(fateLow9, fateMedium9, fateHigh9)` on `ℝ`. -/
def fatePartition9 : Fin 3 → FuzzyAttribute ℝ := ![fateLow9, fateMedium9, fateHigh9]
/-- Definitional unfolding of `fatePartition9`. -/
theorem fatePartition9_def : fatePartition9 = ![fateLow9, fateMedium9, fateHigh9] := rfl
/-- Pointwise evaluation of `fatePartition9`. -/
@[simp, grind =] theorem fatePartition9_apply (i : Fin 3) :
    fatePartition9 i = ![fateLow9, fateMedium9, fateHigh9] i := rfl

/-- `fatePartition9` forms a Ruspini partition of `ℝ`. -/
theorem isRuspiniPartition_fatePartition9 : IsRuspiniPartition fatePartition9 := by
  rw [isRuspiniPartition_iff]; intro t; rw [Fin.sum_univ_three]; exact fate9_sum_eq_one t

/-- Restriction of `fatePartition9` to `[0, 9]` forms a Ruspini partition of `Set.Icc 0 9`. -/
theorem isRuspiniPartition_fatePartition9_Icc :
    IsRuspiniPartition (fun i (t : Set.Icc (0 : ℝ) 9) ↦ fatePartition9 i t.1) := by
  rw [isRuspiniPartition_iff]; intro t; rw [Fin.sum_univ_three]; exact fate9_sum_eq_one_on_Icc t.2

/-- Discrete treatment support `{0, 1, ..., 9}` for the ten-level treatment model. -/
def fateSupport9 : Finset ℝ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
/-- Definitional unfolding of `fateSupport9`. -/
theorem fateSupport9_def : fateSupport9 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := rfl

private instance instMeasurableSingletonClassFin10Fin9 :
    MeasurableSingletonClass (Fin 10 × Fin 9) where
  measurableSet_singleton p := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton p.1).prod (measurableSet_singleton p.2)

private instance instMeasurableSingletonClassFateSample :
    MeasurableSingletonClass ((Fin 10 × Fin 9) × Fin 9) where
  measurableSet_singleton ω := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton ω.1).prod (measurableSet_singleton ω.2)

private lemma fin_inv_sum (n : ℕ) [NeZero n] : ∑ _ : Fin n, (n : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private def unifFin (n : ℕ) [NeZero n] : Measure (Fin n) :=
  (PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (fin_inv_sum n)).toMeasure

private def witMeasure : Measure ((Fin 10 × Fin 9) × Fin 9) :=
  (unifFin 10 |>.prod (unifFin 9)).prod (unifFin 9)

private instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (unifFin n) := by
  unfold unifFin; exact PMF.toMeasure.isProbabilityMeasure _

private instance : IsProbabilityMeasure witMeasure := by unfold witMeasure; infer_instance

private lemma unifFin_real_eq_sum (n : ℕ) [NeZero n] (A : Set (Fin n)) :
    (unifFin n).real A = ∑ a : Fin n, A.indicator (fun _ ↦ (1 / (n : ℝ))) a := by
  let p := PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (fin_inv_sum n)
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hne : ∀ a ∈ Finset.univ, A.indicator (⇑p) a ≠ ⊤ := fun a _ ↦ by
    by_cases ha : a ∈ A <;> simp [ha, PMF.apply_ne_top]
  rw [unifFin, measureReal_def, PMF.toMeasure_apply (p := p) hmeas, tsum_fintype,
    ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ A <;> simp [p, ha, PMF.ofFintype_apply, ENNReal.toReal_inv]

private lemma unifFin10_real_singleton_val (k : Fin 10) :
    (unifFin 10).real {u : Fin 10 | (u.val : ℝ) = (k.val : ℝ)} = 1 / 10 := by
  have heq : {u : Fin 10 | (u.val : ℝ) = (k.val : ℝ)} = {k} := by
    ext u; simp only [Set.mem_ofPred_eq, Nat.cast_inj, Fin.val_eq_val, Set.mem_singleton_iff]
  rw [heq, unifFin_real_eq_sum 10, Finset.sum_eq_single k]
  · simp
  · intro u _ hne; have hnot : u ∉ ({k} : Set (Fin 10)) := fun h ↦ hne h; simp [hnot]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma unifFin9_real_Iio {m : ℕ} (hm : m ≤ 9) :
    (unifFin 9).real {v : Fin 9 | v.val < m} = (m : ℝ) / 9 := by
  let sm : Set (Fin 9) := {v | v.val < m}
  change (unifFin 9).real sm = (m : ℝ) / 9
  rw [unifFin_real_eq_sum 9]
  have hcard : (Finset.univ.filter (fun v : Fin 9 ↦ v.val < m)).card = m := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    have himg :
        (Finset.univ.filter (fun v : Fin 9 ↦ v.val < m)).image Fin.val = Finset.range m := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨v, hv, hvk⟩ ↦ hvk ▸ hv, fun hk ↦ ⟨⟨k, hk.trans_le hm⟩, hk, rfl⟩⟩
    rw [himg, Finset.card_range]
  have hsum : (∑ v : Fin 9, sm.indicator (fun _ ↦ (1 / (9 : ℕ) : ℝ)) v) =
      ∑ v : Fin 9, if v.val < m then (1 / (9 : ℕ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v.val < m
    · rw [Set.indicator_of_mem (h := hv), ite_eq_left hv]
    · have hnot : v ∉ sm := hv; rw [Set.indicator_of_notMem hnot, ite_eq_right hv]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num; ring

private lemma unifFin9_real_Ico {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 9) :
    (unifFin 9).real {v : Fin 9 | a ≤ v.val ∧ v.val < b} = ((b : ℝ) - (a : ℝ)) / 9 := by
  let sb : Set (Fin 9) := {v | v.val < b}; let sa : Set (Fin 9) := {v | v.val < a}
  have hdiff : {v : Fin 9 | a ≤ v.val ∧ v.val < b} = sb \ sa := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, sb, sa, not_lt]; exact and_comm
  rw [hdiff, measureReal_sdiff (fun _ hv ↦ lt_of_lt_of_le hv hab) (Set.toFinite sa).measurableSet,
    unifFin9_real_Iio hb, unifFin9_real_Iio (hab.trans hb)]; ring

private lemma unifFin9_real_Ici {c : ℕ} (hc : c ≤ 9) :
    (unifFin 9).real {v : Fin 9 | c ≤ v.val} = (9 - (c : ℝ)) / 9 := by
  let sc : Set (Fin 9) := {v | v.val < c}
  have hcompl : {v : Fin 9 | c ≤ v.val} = scᶜ := by ext v; simp [sc]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite sc).measurableSet, unifFin9_real_Iio hc]; ring

private lemma witMeasure_real_prod (A : Set (Fin 10)) (B : Set (Fin 9)) (C : Set (Fin 9)) :
    witMeasure.real ((A ×ˢ B) ×ˢ C) =
      (unifFin 10).real A * (unifFin 9).real B * (unifFin 9).real C := by
  rw [witMeasure, measureReal_def, Measure.prod_prod (A ×ˢ B) C, Measure.prod_prod A B,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]

private abbrev witT (ω : (Fin 10 × Fin 9) × Fin 9) : ℝ := (ω.1.1.val : ℝ)
private def witBaseLow (t : ℝ) : Set (Fin 9) := {v | (v.val : ℝ) < 9 * (fateLow9 t : ℝ)}
private def witBaseMed (t : ℝ) : Set (Fin 9) :=
  {v | 9 * (fateLow9 t : ℝ) ≤ (v.val : ℝ) ∧
    (v.val : ℝ) < 9 * ((fateLow9 t : ℝ) + (fateMedium9 t : ℝ))}
private def witBaseHigh (t : ℝ) : Set (Fin 9) :=
  {v | 9 * ((fateLow9 t : ℝ) + (fateMedium9 t : ℝ)) ≤ (v.val : ℝ)}
private abbrev witELow (t : ℝ) : Set ((Fin 10 × Fin 9) × Fin 9) := {ω | ω.1.2 ∈ witBaseLow t}
private abbrev witEMed (t : ℝ) : Set ((Fin 10 × Fin 9) × Fin 9) := {ω | ω.1.2 ∈ witBaseMed t}
private abbrev witEHigh (t : ℝ) : Set ((Fin 10 × Fin 9) × Fin 9) := {ω | ω.1.2 ∈ witBaseHigh t}
private def witYPotBase (t : ℝ) (w : Fin 9) : ℝ := if (w.val : ℝ) < t then 1 else 0
private abbrev witYPot (t : ℝ) (ω : (Fin 10 × Fin 9) × Fin 9) : ℝ := witYPotBase t ω.2
private abbrev witY (ω : (Fin 10 × Fin 9) × Fin 9) : ℝ := witYPot (witT ω) ω

private lemma mem_fateSupport9_nat {t : ℝ} (ht : t ∈ fateSupport9) :
    ∃ k : ℕ, k ≤ 9 ∧ t = (k : ℝ) := by
  simp only [fateSupport9, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨4, by decide, by norm_num⟩
  · exact ⟨5, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨7, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨9, by decide, by norm_num⟩

private lemma nat_cast_mem_fateSupport9 {n : ℕ} (hn : n < 10) : (n : ℝ) ∈ fateSupport9 := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [fateSupport9, Finset.mem_insert, Finset.mem_singleton]; norm_num)

private lemma sum_fateSupport9 (f : ℝ → ℝ) :
    ∑ t ∈ fateSupport9, f t = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [fateSupport9]; repeat (rw [Finset.sum_insert (by norm_num)])
  rw [Finset.sum_singleton]; ring

private lemma witT_fiber_prob_of_mem {t : ℝ} (ht : t ∈ fateSupport9) :
    witMeasure.real (witT ⁻¹' {t}) = 1 / 10 := by
  rcases mem_fateSupport9_nat ht with ⟨k, hk, rfl⟩
  let k' : Fin 10 := ⟨k, Nat.lt_succ_of_le hk⟩
  have heq : witT ⁻¹' {(k'.val : ℝ)} =
      ({u : Fin 10 | (u.val : ℝ) = (k'.val : ℝ)} ×ˢ Set.univ) ×ˢ Set.univ := by ext ω; simp
  change witMeasure.real (witT ⁻¹' {(k'.val : ℝ)}) = 1 / 10
  rw [heq, witMeasure_real_prod, unifFin10_real_singleton_val k',
    probReal_univ (μ := unifFin 9)]; ring

private lemma witE_prob_eq (B : ℝ → Set (Fin 9)) (t : ℝ) :
    witMeasure.real {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B t} = (unifFin 9).real (B t) := by
  have heq : {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B t} =
      (Set.univ ×ˢ B t) ×ˢ Set.univ := by ext ω; simp
  rw [heq, witMeasure_real_prod, probReal_univ (μ := unifFin 10),
    probReal_univ (μ := unifFin 9)]; ring

private lemma witE_indep_witT (B : ℝ → Set (Fin 9)) (t : ℝ) :
    witMeasure.real ({ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B t} ∩ witT ⁻¹' {t}) =
      witMeasure.real {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B t} *
        witMeasure.real (witT ⁻¹' {t}) := by
  have h1 : {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B t} ∩ witT ⁻¹' {t} =
      ({u : Fin 10 | (u.val : ℝ) = t} ×ˢ B t) ×ˢ Set.univ := by ext ω; simp [and_comm]
  have h2 : witT ⁻¹' {t} = ({u : Fin 10 | (u.val : ℝ) = t} ×ˢ Set.univ) ×ˢ Set.univ := by
    ext ω; simp
  rw [h1, witE_prob_eq, h2, witMeasure_real_prod, witMeasure_real_prod,
    probReal_univ (μ := unifFin 9)]; ring

private def witCountLow (k : ℕ) : ℕ := if k < 5 then 9 - 2 * k else 0
private def witCountLowMed (k : ℕ) : ℕ := if k < 5 then 9 else 18 - 2 * k

private lemma wit_fate9_vals {t : ℝ} (ht : t ∈ fateSupport9) :
    (unifFin 9).real (witBaseLow t) = (fateLow9 t : ℝ) ∧
    (unifFin 9).real (witBaseMed t) = (fateMedium9 t : ℝ) ∧
    (unifFin 9).real (witBaseHigh t) = (fateHigh9 t : ℝ) := by
  rcases mem_fateSupport9_nat ht with ⟨k, hk, rfl⟩
  have hbounds : witCountLow k ≤ witCountLowMed k ∧ witCountLowMed k ≤ 9 := by
    simp only [witCountLow, witCountLowMed]; split_ifs <;> omega
  have hformulas :
      (fateLow9 (k : ℝ) : ℝ) = (witCountLow k : ℝ) / 9 ∧
      (fateMedium9 (k : ℝ) : ℝ) = ((witCountLowMed k : ℝ) - (witCountLow k : ℝ)) / 9 ∧
      (fateHigh9 (k : ℝ) : ℝ) = (9 - (witCountLowMed k : ℝ)) / 9 := by
    by_cases hk5 : k < 5
    · have hhalf : (k : ℝ) ≤ 9 / 2 := by
        have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
        linarith
      have hcl : (witCountLow k : ℝ) = 9 - 2 * (k : ℝ) := by
        simp only [witCountLow, hk5, ↓reduceIte]
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      rw [coe_fateLow9_of_mem_Icc ⟨Nat.cast_nonneg k, hhalf⟩,
        coe_fateMedium9_of_mem_Icc_left ⟨Nat.cast_nonneg k, hhalf⟩,
        coe_fateHigh9_of_le_half hhalf, hcl, show (witCountLowMed k : ℝ) = 9 by
          simp [witCountLowMed, hk5]]
      exact ⟨by ring, by ring, by ring⟩
    · have hhalf : 9 / 2 ≤ (k : ℝ) := by
        have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
        linarith
      have hcm : (witCountLowMed k : ℝ) = 18 - 2 * (k : ℝ) := by
        simp only [witCountLowMed, hk5, ↓reduceIte]
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      rw [coe_fateLow9_of_ge_half hhalf, coe_fateMedium9_of_mem_Icc_right ⟨hhalf,
          Nat.cast_le.mpr hk⟩, coe_fateHigh9_of_mem_Icc ⟨hhalf, Nat.cast_le.mpr hk⟩,
        show (witCountLow k : ℝ) = 0 by simp [witCountLow, hk5], hcm]
      exact ⟨by ring, by ring, by ring⟩
  rcases hformulas with ⟨hl, hm, hh⟩
  have h9l : 9 * (fateLow9 (k : ℝ) : ℝ) = (witCountLow k : ℝ) := by rw [hl]; ring
  have h9lm : 9 * ((fateLow9 (k : ℝ) : ℝ) + (fateMedium9 (k : ℝ) : ℝ)) =
      (witCountLowMed k : ℝ) := by rw [hl, hm]; ring
  have hlow_eq : witBaseLow (k : ℝ) = {v : Fin 9 | v.val < witCountLow k} := by
    ext v; simp only [witBaseLow, Set.mem_ofPred_eq, h9l, Nat.cast_lt]
  have hmed_eq : witBaseMed (k : ℝ) =
      {v : Fin 9 | witCountLow k ≤ v.val ∧ v.val < witCountLowMed k} := by
    ext v; simp only [witBaseMed, Set.mem_ofPred_eq, h9l, h9lm, Nat.cast_le, Nat.cast_lt]
  have hhigh_eq : witBaseHigh (k : ℝ) = {v : Fin 9 | witCountLowMed k ≤ v.val} := by
    ext v; simp only [witBaseHigh, Set.mem_ofPred_eq, h9lm, Nat.cast_le]
  exact ⟨by rw [hlow_eq, unifFin9_real_Iio (hbounds.1.trans hbounds.2), hl],
    by rw [hmed_eq, unifFin9_real_Ico hbounds.1 hbounds.2, hm],
    by rw [hhigh_eq, unifFin9_real_Ici hbounds.2, hh]⟩

private lemma integrable_of_mem_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} {S : Finset ℝ} (hZ : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ S) : Integrable Z μ := by
  refine Integrable.of_bound hZ.aestronglyMeasurable (∑ z ∈ S, ‖z‖) ?_
  filter_upwards with ω
  exact Finset.single_le_sum (f := fun z : ℝ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) (hZ_mem ω)

private lemma integral_bernoulli_eq_probReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) (hZ_bern : ∀ ω, Z ω ∈ ({0, 1} : Finset ℝ)) :
    ∫ ω, Z ω ∂μ = μ.real (Z ⁻¹' {1}) := by
  have hfun : Z = (Z ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; rcases Finset.mem_insert.mp (hZ_bern ω) with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0]
    · have h1' : Z ω = 1 := Finset.mem_singleton.mp h1
      rw [Set.indicator_of_mem (h := h1'), h1']
  conv_lhs => rw [hfun]
  rw [integral_indicator (hZ (measurableSet_singleton 1)), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def]

private lemma integral_witYPot_eq {t : ℝ} (ht : t ∈ fateSupport9) :
    ∫ ω, witYPot t ω ∂witMeasure = t / 9 := by
  rcases mem_fateSupport9_nat ht with ⟨m, hm, rfl⟩
  have hmap : witMeasure.map Prod.snd = unifFin 9 := by
    rw [witMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have hm_base : Measurable (witYPotBase (m : ℝ)) := measurable_of_finite _
  have hbern : ∀ w : Fin 9, witYPotBase (m : ℝ) w ∈ ({0, 1} : Finset ℝ) := fun w ↦ by
    simp only [witYPotBase, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp
  have hpre : witYPotBase (m : ℝ) ⁻¹' {1} = {w : Fin 9 | w.val < m} := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, witYPotBase, Set.mem_ofPred_eq,
      Nat.cast_lt]; split_ifs with h <;> simp [h]
  change ∫ ω, witYPotBase (m : ℝ) ω.2 ∂witMeasure = (m : ℝ) / 9
  rw [← integral_map measurable_snd.aemeasurable hm_base.aestronglyMeasurable, hmap,
    integral_bernoulli_eq_probReal hm_base hbern, hpre, unifFin9_real_Iio hm]

private lemma wit_indep_xiRV (tA : ℝ) (B : ℝ → Set (Fin 9)) (t : ℝ) :
    IndepFun (witYPot t) (xiRV witT tA (fun x ↦ {ω | ω.1.2 ∈ B x})) witMeasure := by
  let g : Fin 10 × Fin 9 → ℝ := fun p ↦
    @ite ℝ (p.2 ∈ B (p.1.val : ℝ)) (Classical.propDecidable _) (p.1.val : ℝ) tA
  have hxi_eq : xiRV witT tA (fun x ↦ {ω | ω.1.2 ∈ B x}) = fun ω ↦ g ω.1 := by ext ω; rfl
  rw [hxi_eq]; exact (indepFun_prod (measurable_of_finite g) (measurable_of_finite _)).symm

private lemma wit_omegaIsA_prob (B : ℝ → Set (Fin 9)) (f : ℝ → ℝ)
    (hB : ∀ t ∈ fateSupport9, (unifFin 9).real (B t) = f t) :
    witMeasure.real (omegaIsA witT (fun x ↦ {ω | ω.1.2 ∈ B x})) =
      (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9) / 10 := by
  rw [prob_omegaIsA_eq_sum (measurable_of_finite witT) (fun ω ↦ nat_cast_mem_fateSupport9 ω.1.1.2)
    (fun _ ↦ (Set.toFinite _).measurableSet) (fun t _ ↦ witE_indep_witT B t),
    Finset.sum_congr rfl fun t ht ↦ by rw [witE_prob_eq B t, hB t ht, witT_fiber_prob_of_mem ht],
    sum_fateSupport9]; ring

private lemma wit_fpo_integral (tA : ℝ) (htA : tA ∈ fateSupport9) (B : ℝ → Set (Fin 9))
    (f : ℝ → ℝ) (hbase : witMeasure {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B tA} = 0)
    (hB : ∀ t ∈ fateSupport9, (unifFin 9).real (B t) = f t)
    {p : ℝ} (homega : witMeasure.real (omegaIsA witT (fun x ↦ {ω | ω.1.2 ∈ B x})) = p) :
    ∫ ω, fuzzyPotentialOutcome witMeasure fateSupport9 witT tA (fun x ↦ {ω | ω.1.2 ∈ B x})
      witYPot ω ∂witMeasure =
      p⁻¹ *
        ((f 1 + 2 * f 2 + 3 * f 3 + 4 * f 4 + 5 * f 5 + 6 * f 6 + 7 * f 7 + 8 * f 8 + 9 * f 9) /
          90) := by
  have hInt : ∀ t ∈ fateSupport9, Integrable (witYPot t) witMeasure := fun t _ ↦
    integrable_of_mem_finset (S := ({0, 1} : Finset ℝ)) (measurable_of_finite _) fun ω ↦ by
      simp only [witYPotBase, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp
  rw [integral_fuzzyPotentialOutcome_of_indep_sum witMeasure fateSupport9 witT htA _ hbase witYPot
    (fun t ht ↦ hInt t (Finset.mem_of_mem_erase ht)) (fun t _ ↦ witE_indep_witT B t), homega,
    Finset.sum_congr rfl fun t ht ↦ by
      rw [integral_witYPot_eq ht, witE_prob_eq B t, hB t ht, witT_fiber_prob_of_mem ht],
    sum_fateSupport9]; ring

private lemma witELow_nine_eq_zero : witMeasure (witELow 9) = 0 := by
  have he : witELow 9 = ∅ := by ext ω; simp [witBaseLow, Nat.cast_nonneg]
  rw [he, measure_empty]

private lemma witEMed_zero_eq_zero : witMeasure (witEMed 0) = 0 := by
  have he : witEMed 0 = ∅ := by ext ω; simp [witBaseMed]
  rw [he, measure_empty]

private lemma witEHigh_zero_eq_zero : witMeasure (witEHigh 0) = 0 := by
  have he : witEHigh 0 = ∅ := by
    ext ω; simp only [witEHigh, witBaseHigh, Set.mem_ofPred_eq,
      coe_fateLow9_of_mem_Icc ⟨le_rfl, by norm_num⟩, coe_fateMedium9_zero, add_zero,
      Set.mem_empty_iff_false, iff_false, not_le]
    have hlt : (ω.1.2.val : ℝ) < (9 : ℕ) := Nat.cast_lt.mpr ω.1.2.2
    push_cast at hlt; linarith
  rw [he, measure_empty]

/-- **Joint Non-Vacuity Witness**: constructs an explicit non-degenerate finite probability space
realizing the ten-level uniform treatment $T \in \{0, 1, \ldots, 9\}$, the piecewise-linear fuzzy
attributes `fateLow9`, `fateMedium9`, and `fateHigh9`, and genuinely random Bernoulli potential
outcomes $Y(t)$ with $\mathbb{P}(Y(t) = 1) = t / 9$, proving that all hypotheses of
`fateLowHigh_eq_sub_condExp`, `fateLowMed_eq_sub_condExp`, `fateMedHigh_eq_sub_condExp`,
`integral_fuzzyPotentialOutcome_eq_condProb_and_condExp_bernoulli`, and
`prob_omegaIsA_three_sum_eq_one` hold simultaneously with exact non-zero rational FATE values
$\mathrm{FATE}_l^m = 11/30$, $\mathrm{FATE}_m^h = 11/30$, and $\mathrm{FATE}_l^h = 11/15$. -/
theorem exists_fate_joint_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : Ω → ℝ) (ELow EMed EHigh : ℝ → Set Ω) (Y_pot : ℝ → Ω → ℝ) (Y : Ω → ℝ),
      Measurable T ∧ (∀ ω, T ω ∈ fateSupport9) ∧
      (∀ t ∈ fateSupport9, P.real (T ⁻¹' {t}) = 1 / 10) ∧
      (∀ x, MeasurableSet (ELow x)) ∧ P (ELow 9) = 0 ∧
      (∀ x, MeasurableSet (EMed x)) ∧ P (EMed 0) = 0 ∧
      (∀ x, MeasurableSet (EHigh x)) ∧ P (EHigh 0) = 0 ∧
      (∀ t ∈ fateSupport9, P.real (ELow t) = (fateLow9 t : ℝ) ∧
        P.real (EMed t) = (fateMedium9 t : ℝ) ∧ P.real (EHigh t) = (fateHigh9 t : ℝ)) ∧
      (∀ t ∈ fateSupport9,
        P.real (ELow t ∩ T ⁻¹' {t}) = P.real (ELow t) * P.real (T ⁻¹' {t}) ∧
        P.real (EMed t ∩ T ⁻¹' {t}) = P.real (EMed t) * P.real (T ⁻¹' {t}) ∧
        P.real (EHigh t ∩ T ⁻¹' {t}) = P.real (EHigh t) * P.real (T ⁻¹' {t})) ∧
      P.real (omegaIsA T ELow) = 5 / 18 ∧ P.real (omegaIsA T EMed) = 4 / 9 ∧
      P.real (omegaIsA T EHigh) = 5 / 18 ∧
      P.real (omegaIsA T ELow) + P.real (omegaIsA T EMed) + P.real (omegaIsA T EHigh) = 1 ∧
      (∀ t ∈ fateSupport9, Measurable (Y_pot t) ∧ ∀ ω, Y_pot t ω ∈ ({0, 1} : Finset ℝ)) ∧
      (∀ t ∈ fateSupport9, ∫ ω, Y_pot t ω ∂P = t / 9) ∧
      Measurable Y ∧ (∀ ω, Y ω ∈ ({0, 1} : Finset ℝ)) ∧ (∀ ω, Y ω = Y_pot (T ω) ω) ∧
      IsFuzzyIgnorable P fateSupport9 T 9 ELow Y_pot ∧
      IsFuzzyIgnorable P fateSupport9 T 0 EMed Y_pot ∧
      IsFuzzyIgnorable P fateSupport9 T 0 EHigh Y_pot ∧
      fateLowMed P fateSupport9 T 9 ELow 0 EMed Y_pot = 11 / 30 ∧
      fateMedHigh P fateSupport9 T 0 EMed 0 EHigh Y_pot = 11 / 30 ∧
      fateLowHigh P fateSupport9 T 9 ELow 0 EHigh Y_pot = 11 / 15 ∧
      fateLowHigh P fateSupport9 T 9 ELow 0 EHigh Y_pot =
        (∫ ω, Y ω ∂(P[|xiRV T 0 EHigh ⁻¹' {0}ᶜ])) -
          (∫ ω, Y ω ∂(P[|xiRV T 9 ELow ⁻¹' {9}ᶜ])) := by
  have hT_meas : Measurable witT := measurable_of_finite witT
  have hT_mem : ∀ ω, witT ω ∈ fateSupport9 := fun ω ↦ nat_cast_mem_fateSupport9 ω.1.1.2
  have hE_meas : ∀ (B : ℝ → Set (Fin 9)) (x : ℝ),
      MeasurableSet {ω : (Fin 10 × Fin 9) × Fin 9 | ω.1.2 ∈ B x} := fun _ _ ↦
    (Set.toFinite _).measurableSet
  have h_omega_low : witMeasure.real (omegaIsA witT witELow) = 5 / 18 := by
    rw [wit_omegaIsA_prob witBaseLow _ (fun _ ht ↦ (wit_fate9_vals ht).1)]
    simp only [coe_fateLow9, max_def, min_def]; norm_num
  have h_omega_med : witMeasure.real (omegaIsA witT witEMed) = 4 / 9 := by
    rw [wit_omegaIsA_prob witBaseMed _ (fun _ ht ↦ (wit_fate9_vals ht).2.1)]
    simp only [coe_fateMedium9, max_def, min_def]; norm_num
  have h_omega_high : witMeasure.real (omegaIsA witT witEHigh) = 5 / 18 := by
    rw [wit_omegaIsA_prob witBaseHigh _ (fun _ ht ↦ (wit_fate9_vals ht).2.2)]
    simp only [coe_fateHigh9, max_def, min_def]; norm_num
  have hYPot_props : ∀ t ∈ fateSupport9,
      Measurable (witYPot t) ∧ ∀ ω, witYPot t ω ∈ ({0, 1} : Finset ℝ) := fun t _ ↦
    ⟨measurable_of_finite _, fun ω ↦ by
      simp only [witYPotBase, Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp⟩
  have hY_meas : Measurable witY := measurable_of_finite witY
  have hY_bern : ∀ ω, witY ω ∈ ({0, 1} : Finset ℝ) := fun ω ↦ (hYPot_props _ (hT_mem ω)).2 ω
  have h_int_low : ∫ ω, fuzzyPotentialOutcome witMeasure fateSupport9 witT 9 witELow witYPot ω
      ∂witMeasure = 2 / 15 := by
    rw [wit_fpo_integral 9 (by simp [fateSupport9]) witBaseLow _ witELow_nine_eq_zero
      (fun _ ht ↦ (wit_fate9_vals ht).1) h_omega_low]
    simp only [coe_fateLow9, max_def, min_def]; norm_num
  have h_int_med : ∫ ω, fuzzyPotentialOutcome witMeasure fateSupport9 witT 0 witEMed witYPot ω
      ∂witMeasure = 1 / 2 := by
    rw [wit_fpo_integral 0 (by simp [fateSupport9]) witBaseMed _ witEMed_zero_eq_zero
      (fun _ ht ↦ (wit_fate9_vals ht).2.1) h_omega_med]
    simp only [coe_fateMedium9, max_def, min_def]; norm_num
  have h_int_high : ∫ ω, fuzzyPotentialOutcome witMeasure fateSupport9 witT 0 witEHigh witYPot ω
      ∂witMeasure = 13 / 15 := by
    rw [wit_fpo_integral 0 (by simp [fateSupport9]) witBaseHigh _ witEHigh_zero_eq_zero
      (fun _ ht ↦ (wit_fate9_vals ht).2.2) h_omega_high]
    simp only [coe_fateHigh9, max_def, min_def]; norm_num
  have hYPot_int : ∀ {s : ℝ} (t : ℝ), t ∈ fateSupport9.erase s →
      Integrable (witYPot t) witMeasure := fun t ht ↦
    Integrable.of_bound (hYPot_props t (Finset.mem_of_mem_erase ht)).1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases Finset.mem_insert.mp ((hYPot_props t (Finset.mem_of_mem_erase ht)).2 ω) with h | h
        · rw [h]; norm_num
        · rw [Finset.mem_singleton.mp h]; norm_num)
  have hY_int : Integrable witY witMeasure :=
    Integrable.of_bound hY_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rcases Finset.mem_insert.mp (hY_bern ω) with h | h
      · rw [h]; norm_num
      · rw [Finset.mem_singleton.mp h]; norm_num)
  exact ⟨(Fin 10 × Fin 9) × Fin 9, inferInstance, witMeasure, inferInstance,
    witT, witELow, witEMed, witEHigh, witYPot, witY, hT_meas, hT_mem,
    fun _ ht ↦ witT_fiber_prob_of_mem ht, hE_meas witBaseLow, witELow_nine_eq_zero,
    hE_meas witBaseMed, witEMed_zero_eq_zero, hE_meas witBaseHigh, witEHigh_zero_eq_zero,
    fun t ht ↦ let ⟨hl, hm, hh⟩ := wit_fate9_vals ht
      ⟨(witE_prob_eq witBaseLow t).trans hl, (witE_prob_eq witBaseMed t).trans hm,
        (witE_prob_eq witBaseHigh t).trans hh⟩,
    fun t _ ↦ ⟨witE_indep_witT witBaseLow t, witE_indep_witT witBaseMed t,
      witE_indep_witT witBaseHigh t⟩,
    h_omega_low, h_omega_med, h_omega_high,
    by linarith [h_omega_low, h_omega_med, h_omega_high],
    hYPot_props, fun _ ht ↦ integral_witYPot_eq ht, hY_meas, hY_bern, fun _ ↦ rfl,
    fun t _ ↦ wit_indep_xiRV 9 witBaseLow t, fun t _ ↦ wit_indep_xiRV 0 witBaseMed t,
    fun t _ ↦ wit_indep_xiRV 0 witBaseHigh t,
    by rw [fateLowMed_def, fateEffect_def, h_int_med, h_int_low]; norm_num,
    by rw [fateMedHigh_def, fateEffect_def, h_int_high, h_int_med]; norm_num,
    by rw [fateLowHigh_def, fateEffect_def, h_int_high, h_int_low]; norm_num,
    fateLowHigh_eq_sub_condExp hT_meas hT_mem hY_int (fun _ ↦ rfl) 9 (hE_meas witBaseLow)
      witELow_nine_eq_zero 0 (hE_meas witBaseHigh) witEHigh_zero_eq_zero
      (fun t ht ↦ hYPot_int t ht) (fun t ht ↦ hYPot_int t ht) (by linarith [h_omega_low])
      (by linarith [h_omega_high]) (fun t _ ↦ wit_indep_xiRV 9 witBaseLow t)
      (fun t _ ↦ wit_indep_xiRV 0 witBaseHigh t)⟩

end LinguisticAttributesAndWitness

end Papers.arxiv_2205_15016
