module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Uniform

import TauCeti.Probability.Distributions.Uniform.IntegerInterval

/-!
# Symmetric Step-2 Arithmetic-Progression Laws

This module formalizes the discrete uniform distributions `ν^k` (`arithProgIntMeasure` and
`arithProgMeasure`) on centered step-`2` integer arithmetic progressions
`{-k + 1, -k + 3, ..., k - 1}` (`arithProgSupport`).

## Main declarations

* `Papers.arxiv_2201_09861.arithProgSupport`: the `k`-element centered step-`2` integer
  arithmetic progression `{-k + 1, -k + 3, ..., k - 1}`.
* `Papers.arxiv_2201_09861.arithProgIntMeasure`, `Papers.arxiv_2201_09861.arithProgMeasure`:
  the discrete uniform measure `ν^k` on `arithProgSupport k` in `ℤ` and its pushforward to `ℝ`,
  together with negation symmetry, length-`2` interval concentration `≤ 1 / k` attained on
  `(-1, 1]`, affine bridges, zero mean, variance `(k^2 - 1) / 3`, trigonometric characteristic
  function formula, and strict frequency bounds away from `0`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 134–137, 190–192: definition of `ν^k` and length-`2` concentration `Q_2(ν^k) = 1 / k`.
* Lines 321: rescaled lattice step for `1 / α ∈ ℕ` and strict characteristic-function bounds.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset Topology ComplexConjugate

namespace Papers.arxiv_2201_09861

/-! ### Centered step-2 arithmetic-progression support -/

/-- The `k`-element centered step-`2` integer arithmetic progression
`{-k + 1, -k + 3, ..., k - 1}`, defined as the image of `{0, ..., k - 1}` under
`j ↦ 2 * j - k + 1`. -/
def arithProgSupport (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun j : ℕ ↦ 2 * (j : ℤ) - (k : ℤ) + 1)

/-- Definitional expansion of `arithProgSupport`. -/
theorem arithProgSupport_def (k : ℕ) :
    arithProgSupport k = (Finset.range k).image (fun j : ℕ ↦ 2 * (j : ℤ) - (k : ℤ) + 1) :=
  rfl

@[simp, grind =] theorem mem_arithProgSupport_iff {k : ℕ} {z : ℤ} :
    z ∈ arithProgSupport k ↔ ∃ j < k, 2 * (j : ℤ) - (k : ℤ) + 1 = z := by
  simp [arithProgSupport]

/-- Parity-and-interval characterization of membership in `arithProgSupport k`: an integer `z`
belongs to `arithProgSupport k` if and only if `-k + 1 ≤ z ≤ k - 1` and `z + k - 1` is even. -/
theorem mem_arithProgSupport_iff_bounds_and_dvd {k : ℕ} {z : ℤ} :
    z ∈ arithProgSupport k ↔ -(k : ℤ) + 1 ≤ z ∧ z ≤ (k : ℤ) - 1 ∧ 2 ∣ (z + (k : ℤ) - 1) := by
  rw [mem_arithProgSupport_iff]
  exact ⟨fun ⟨j, _, _⟩ ↦ ⟨by omega, by omega, ⟨(j : ℤ), by omega⟩⟩,
    fun ⟨_, _, ⟨m, _⟩⟩ ↦ ⟨m.toNat, by omega, by omega⟩⟩

@[simp, grind =] theorem arithProgSupport_zero : arithProgSupport 0 = ∅ := by
  simp [arithProgSupport]

@[simp, grind =] theorem card_arithProgSupport (k : ℕ) : #(arithProgSupport k) = k := by
  rw [arithProgSupport, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ by omega), Finset.card_range]

@[simp] theorem arithProgSupport_nonempty_iff {k : ℕ} : (arithProgSupport k).Nonempty ↔ 1 ≤ k := by
  rw [← Finset.card_pos, card_arithProgSupport]; omega

theorem arithProgSupport_nonempty {k : ℕ} (hk : 1 ≤ k) : (arithProgSupport k).Nonempty :=
  arithProgSupport_nonempty_iff.mpr hk

@[grind =] theorem neg_mem_arithProgSupport_iff {k : ℕ} {z : ℤ} :
    -z ∈ arithProgSupport k ↔ z ∈ arithProgSupport k := by
  suffices ∀ w : ℤ, w ∈ arithProgSupport k → -w ∈ arithProgSupport k from
    ⟨fun h ↦ neg_neg z ▸ this (-z) h, this z⟩
  intro w hw
  obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp hw
  exact mem_arithProgSupport_iff.mpr ⟨k - 1 - j, by omega, by omega⟩

/-- Reflection leaves `arithProgSupport k` invariant as a finite set. -/
theorem image_neg_arithProgSupport (k : ℕ) :
    (arithProgSupport k).image Neg.neg = arithProgSupport k := by
  ext z; simp only [Finset.mem_image]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ neg_mem_arithProgSupport_iff.mpr hw,
    fun hz ↦ ⟨-z, neg_mem_arithProgSupport_iff.mpr hz, neg_neg z⟩⟩

/-- Distinct elements of `arithProgSupport k` are separated by at least `2`. -/
theorem two_le_abs_sub_of_mem_arithProgSupport {k : ℕ} {x y : ℤ}
    (hx : x ∈ arithProgSupport k) (hy : y ∈ arithProgSupport k) (hxy : x ≠ y) :
    2 ≤ |x - y| := by
  obtain ⟨i, _, rfl⟩ := mem_arithProgSupport_iff.mp hx
  obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp hy
  rcases le_total i j with hij | hij
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Every element of `arithProgSupport k` has absolute value at most `k - 1`. -/
theorem abs_le_pred_of_mem_arithProgSupport {k : ℕ} {z : ℤ} (hz : z ∈ arithProgSupport k) :
    |z| ≤ (k : ℤ) - 1 := by
  obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp hz
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- `arithProgSupport k` is contained in the integer interval `[-k + 1, k - 1]`. -/
theorem arithProgSupport_subset_Icc (k : ℕ) :
    arithProgSupport k ⊆ Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1) := fun _ hz ↦
  let ⟨hlo, hhi, _⟩ := mem_arithProgSupport_iff_bounds_and_dvd.mp hz
  Finset.mem_Icc.mpr ⟨hlo, hhi⟩

@[simp] theorem arithProgSupport_one : arithProgSupport 1 = {0} := by decide

theorem arithProgSupport_two : arithProgSupport 2 = {-1, 1} := by decide

theorem arithProgSupport_three : arithProgSupport 3 = {-2, 0, 2} := by decide

/-! ### Step-2 arithmetic-progression uniform measures `ν^k` -/

noncomputable section

/-- The discrete uniform measure `ν^k` on `arithProgSupport k = {-k + 1, -k + 3, ..., k - 1}`
viewed as a measure on `ℤ`. -/
def arithProgIntMeasure (k : ℕ) : Measure ℤ := Measure.uniformOfFinset (arithProgSupport k)

/-- Definitional expansion of `arithProgIntMeasure`. -/
theorem arithProgIntMeasure_def (k : ℕ) :
    arithProgIntMeasure k = Measure.uniformOfFinset (arithProgSupport k) := rfl

/-- The discrete uniform measure `ν^k` on `{-k + 1, -k + 3, ..., k - 1}` viewed as a Borel
measure on `ℝ`. -/
def arithProgMeasure (k : ℕ) : Measure ℝ := (arithProgIntMeasure k).map (Int.cast : ℤ → ℝ)

/-- Definitional expansion of `arithProgMeasure`. -/
theorem arithProgMeasure_def (k : ℕ) :
    arithProgMeasure k = (arithProgIntMeasure k).map (Int.cast : ℤ → ℝ) := rfl

/-- `arithProgIntMeasure k` agrees with conditional counting measure `uniformOn` on
`arithProgSupport k`. -/
theorem arithProgIntMeasure_eq_uniformOn (k : ℕ) :
    arithProgIntMeasure k = uniformOn (arithProgSupport k : Set ℤ) :=
  (Finset.uniformOn_coe_finset_eq_uniformOfFinset (arithProgSupport k)).symm

@[simp] theorem arithProgIntMeasure_zero : arithProgIntMeasure 0 = 0 := by
  rw [arithProgIntMeasure_eq_uniformOn, arithProgSupport_zero, Finset.coe_empty,
    uniformOn_empty_meas]

@[simp] theorem arithProgMeasure_zero : arithProgMeasure 0 = 0 := by simp [arithProgMeasure]

/-- For `1 ≤ k`, `arithProgIntMeasure k` is a probability measure on `ℤ`. -/
theorem isProbabilityMeasure_arithProgIntMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (arithProgIntMeasure k) := by
  rw [arithProgIntMeasure_eq_uniformOn]
  exact isProbabilityMeasure_uniformOn (arithProgSupport k).finite_toSet
    (Finset.coe_nonempty.mpr (arithProgSupport_nonempty hk))

/-- Nonzero index instance making `arithProgIntMeasure k` a probability measure. -/
instance instIsProbabilityMeasureArithProgIntMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (arithProgIntMeasure k) :=
  isProbabilityMeasure_arithProgIntMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- `arithProgIntMeasure k` is finite for every `k : ℕ` (including `k = 0`). -/
instance instIsFiniteMeasureArithProgIntMeasure (k : ℕ) :
    IsFiniteMeasure (arithProgIntMeasure k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [arithProgIntMeasure_zero]; infer_instance
  · have := isProbabilityMeasure_arithProgIntMeasure (Nat.one_le_iff_ne_zero.mpr hk)
    infer_instance

/-- For `1 ≤ k`, `arithProgMeasure k` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_arithProgMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (arithProgMeasure k) := by
  have := isProbabilityMeasure_arithProgIntMeasure hk
  exact ⟨by rw [arithProgMeasure, Measure.map_apply (measurable_of_countable _) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Nonzero index instance making `arithProgMeasure k` a probability measure. -/
instance instIsProbabilityMeasureArithProgMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (arithProgMeasure k) :=
  isProbabilityMeasure_arithProgMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- `arithProgMeasure k` is finite for every `k : ℕ` (including `k = 0`). -/
instance instIsFiniteMeasureArithProgMeasure (k : ℕ) :
    IsFiniteMeasure (arithProgMeasure k) := by
  rw [arithProgMeasure]; infer_instance

private lemma arithProgIntMeasure_apply_filter (k : ℕ) (s : Set ℤ) [DecidablePred (· ∈ s)] :
    arithProgIntMeasure k s = ((arithProgSupport k).filter (· ∈ s)).card / (k : ℝ≥0∞) := by
  rw [arithProgIntMeasure, Measure.uniformOfFinset_apply, card_arithProgSupport]
  congr 3; ext z; simp

private lemma arithProgIntMeasure_real_apply_filter (k : ℕ) (s : Set ℤ) [DecidablePred (· ∈ s)] :
    (arithProgIntMeasure k).real s =
      (((arithProgSupport k).filter (· ∈ s)).card : ℝ) / (k : ℝ) := by
  rw [measureReal_def, arithProgIntMeasure_apply_filter k s, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

@[simp, grind =]
theorem arithProgIntMeasure_singleton (k : ℕ) (z : ℤ) :
    arithProgIntMeasure k {z} = if z ∈ arithProgSupport k then (k : ℝ≥0∞)⁻¹ else 0 := by
  rw [arithProgIntMeasure, Measure.uniformOfFinset_apply_singleton, card_arithProgSupport]
  split_ifs <;> rfl

private lemma arithProgIntMeasure_singleton_ne_zero {k : ℕ} {z : ℤ} (hz : z ∈ arithProgSupport k) :
    arithProgIntMeasure k {z} ≠ 0 := by
  rw [arithProgIntMeasure_singleton, ite_eq_left hz]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)

@[simp, grind =]
theorem arithProgIntMeasure_real_singleton (k : ℕ) (z : ℤ) :
    (arithProgIntMeasure k).real {z} = if z ∈ arithProgSupport k then 1 / (k : ℝ) else 0 := by
  rw [measureReal_def, arithProgIntMeasure_singleton]
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · simp

/-- Real-valued singleton mass of `arithProgMeasure k` at an arbitrary `x : ℝ`, expressed via the
indicator of the cast support `(Int.cast : ℤ → ℝ) '' arithProgSupport k`. -/
theorem arithProgMeasure_real_singleton (k : ℕ) (x : ℝ) :
    (arithProgMeasure k).real {x} =
      ((Int.cast : ℤ → ℝ) '' (arithProgSupport k : Set ℤ)).indicator (fun _ ↦ 1 / (k : ℝ)) x := by
  classical
  rw [arithProgMeasure, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton x)]
  by_cases h : x ∈ (Int.cast : ℤ → ℝ) '' (arithProgSupport k : Set ℤ)
  · rw [Set.indicator_of_mem h]
    obtain ⟨z, hz, rfl⟩ := h
    rw [show (Int.cast : ℤ → ℝ) ⁻¹' {(z : ℝ)} = {z} by ext w; simp,
      arithProgIntMeasure_real_singleton, ite_eq_left (Finset.mem_coe.mp hz)]
  · rw [Set.indicator_of_notMem h, arithProgIntMeasure_real_apply_filter]
    have hempty : (arithProgSupport k).filter (· ∈ (Int.cast : ℤ → ℝ) ⁻¹' {x}) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun z hz hzx ↦ h ⟨z, hz, by simpa using hzx⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

@[simp, grind =]
theorem arithProgMeasure_real_singleton_intCast (k : ℕ) (z : ℤ) :
    (arithProgMeasure k).real {(z : ℝ)} = if z ∈ arithProgSupport k then 1 / (k : ℝ) else 0 := by
  rw [arithProgMeasure_real_singleton]
  by_cases hz : z ∈ arithProgSupport k
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hz)), ite_eq_left hz]
  · have hnot : (z : ℝ) ∉ (Int.cast : ℤ → ℝ) '' (arithProgSupport k : Set ℤ) :=
      fun ⟨w, hw, hwz⟩ ↦ hz (Int.cast_injective hwz ▸ Finset.mem_coe.mp hw)
    rw [Set.indicator_of_notMem hnot, ite_eq_right hz]

/-- Negation symmetry of `arithProgIntMeasure k`. -/
@[simp]
theorem map_neg_arithProgIntMeasure (k : ℕ) :
    (arithProgIntMeasure k).map Neg.neg = arithProgIntMeasure k := by
  rw [arithProgIntMeasure_eq_uniformOn]
  exact Set.BijOn.map_uniformOn
    ⟨fun _ hz ↦ Finset.mem_coe.mpr (neg_mem_arithProgSupport_iff.mpr (Finset.mem_coe.mp hz)),
      neg_injective.injOn, fun z hz ↦
        ⟨-z, Finset.mem_coe.mpr (neg_mem_arithProgSupport_iff.mpr (Finset.mem_coe.mp hz)),
          neg_neg z⟩⟩

/-- Negation symmetry of `arithProgMeasure k`. -/
@[simp]
theorem map_neg_arithProgMeasure (k : ℕ) :
    (arithProgMeasure k).map Neg.neg = arithProgMeasure k := by
  rw [arithProgMeasure, Measure.map_map measurable_neg (measurable_of_countable _),
    show (Neg.neg : ℝ → ℝ) ∘ (Int.cast : ℤ → ℝ) = (Int.cast : ℤ → ℝ) ∘ (Neg.neg : ℤ → ℤ) by
      ext z; simp,
    ← Measure.map_map (measurable_of_countable _) measurable_neg, map_neg_arithProgIntMeasure]

/-! ### Length-2 half-open interval concentration of `ν^k` -/

/-- Every half-open interval `(x, x + 2]` has `arithProgMeasure k`-mass at most `1 / k` when
`1 ≤ k`. -/
theorem arithProgMeasure_real_Ioc_add_two_le {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (arithProgMeasure k).real (Set.Ioc x (x + 2)) ≤ 1 / (k : ℝ) := by
  classical
  rw [arithProgMeasure, map_measureReal_apply (measurable_of_countable _) measurableSet_Ioc,
    arithProgIntMeasure_real_apply_filter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr (by omega : 0 < k)).le
  have hcard : ((arithProgSupport k).filter (· ∈ (Int.cast : ℤ → ℝ) ⁻¹' Set.Ioc x (x + 2))).card ≤
      1 := by
    refine Finset.card_le_one.mpr fun y hy z hz ↦ ?_
    rw [Finset.mem_filter] at hy hz
    by_contra hyz
    have hsep : (2 : ℝ) ≤ |(y : ℝ) - (z : ℝ)| := by
      simpa [← Int.cast_sub, ← Int.cast_abs] using
        (Int.cast_le (R := ℝ)).mpr (two_le_abs_sub_of_mem_arithProgSupport hy.1 hz.1 hyz)
    have hlt : |(y : ℝ) - (z : ℝ)| < 2 :=
      abs_lt.mpr ⟨by linarith [hy.2.1, hz.2.2], by linarith [hy.2.2, hz.2.1]⟩
    linarith
  exact_mod_cast hcard

/-- For `1 ≤ k`, the pair `{0, 1}` has exact `arithProgIntMeasure k`-mass `1 / k`. -/
theorem arithProgIntMeasure_real_pair_zero_one {k : ℕ} (hk : 1 ≤ k) :
    (arithProgIntMeasure k).real ({0, 1} : Set ℤ) = 1 / (k : ℝ) := by
  classical
  rw [arithProgIntMeasure_real_apply_filter]
  have hcard : ((arithProgSupport k).filter (· ∈ ({0, 1} : Set ℤ))).card = 1 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hfilt : (arithProgSupport (m + m)).filter (· ∈ ({0, 1} : Set ℤ)) = {1} := by
        ext z
        simp only [Finset.mem_filter, mem_arithProgSupport_iff_bounds_and_dvd,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨by rintro ⟨⟨_, _, ⟨q, hq⟩⟩, rfl | rfl⟩ <;> omega,
          by rintro rfl; exact ⟨⟨by omega, by omega, ⟨m, by omega⟩⟩, Or.inr rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (arithProgSupport (2 * m + 1)).filter (· ∈ ({0, 1} : Set ℤ)) = {0} := by
        ext z
        simp only [Finset.mem_filter, mem_arithProgSupport_iff_bounds_and_dvd,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨by rintro ⟨⟨_, _, ⟨q, hq⟩⟩, rfl | rfl⟩ <;> omega,
          by rintro rfl; exact ⟨⟨by omega, by omega, ⟨m, by omega⟩⟩, Or.inl rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
  rw [hcard, Nat.cast_one]

/-- For `1 ≤ k`, the symmetric half-open interval `(-1, 1]` attains the maximum `arithProgMeasure k`
mass `1 / k`. -/
theorem arithProgMeasure_real_Ioc_neg_one_one {k : ℕ} (hk : 1 ≤ k) :
    (arithProgMeasure k).real (Set.Ioc (-1) 1) = 1 / (k : ℝ) := by
  rw [arithProgMeasure, map_measureReal_apply (measurable_of_countable _) measurableSet_Ioc]
  have hpre : (Int.cast : ℤ → ℝ) ⁻¹' Set.Ioc (-1 : ℝ) 1 = ({0, 1} : Set ℤ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ by
      have : (-1 : ℤ) < z := by exact_mod_cast hlo
      have : z ≤ (1 : ℤ) := by exact_mod_cast hhi
      omega, by rintro (rfl | rfl) <;> norm_num⟩
  rw [hpre, arithProgIntMeasure_real_pair_zero_one hk]

/-! ### Affine bridges to integer-interval uniform laws, moments, and characteristic functions -/

/-- Pushing the integer-interval uniform law on `{0, ..., k - 1}` forward under `j ↦ 2 * j - k + 1`
gives `arithProgIntMeasure k`. -/
theorem map_two_mul_sub_uniformOn_Icc_eq_arithProgIntMeasure (k : ℕ) :
    (uniformOn (Set.Icc (0 : ℤ) ((k : ℤ) - 1))).map (fun j : ℤ ↦ 2 * j - (k : ℤ) + 1) =
      arithProgIntMeasure k := by
  rw [arithProgIntMeasure_eq_uniformOn]
  refine Set.BijOn.map_uniformOn ⟨fun j hj ↦ ?_, fun i _ j _ hij ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Set.mem_Icc] at hj
    exact Finset.mem_coe.mpr (mem_arithProgSupport_iff.mpr ⟨j.toNat, by omega, by dsimp; omega⟩)
  · dsimp only at hij; omega
  · obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hz)
    exact ⟨(j : ℤ), Set.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- Shifting `arithProgIntMeasure k` by `k - 1` and dividing by `2` yields the discrete uniform
law on `{0, 1, ..., k - 1}`. -/
theorem map_add_div_two_arithProgIntMeasure (k : ℕ) :
    (arithProgIntMeasure k).map (fun z : ℤ ↦ (z + ((k : ℤ) - 1)) / 2) =
      Measure.uniformOfFinset (Finset.Icc (0 : ℤ) ((k : ℤ) - 1)) := by
  rw [arithProgIntMeasure_eq_uniformOn, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_Icc]
  refine Set.BijOn.map_uniformOn ⟨fun z hz ↦ ?_, fun x hx y hy hxy ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hz)
    rw [Set.mem_Icc]; dsimp only; omega
  · obtain ⟨i, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hy)
    dsimp only at hxy; omega
  · rw [Set.mem_Icc] at hj
    exact ⟨2 * j - (k : ℤ) + 1,
      Finset.mem_coe.mpr (mem_arithProgSupport_iff.mpr ⟨j.toNat, by omega, by omega⟩),
      by dsimp only; omega⟩

/-- Subtracting `k - 1` from `arithProgIntMeasure k` and dividing by `2` yields the discrete
uniform law on `{-(k - 1), ..., 0}`. -/
theorem map_sub_div_two_arithProgIntMeasure (k : ℕ) :
    (arithProgIntMeasure k).map (fun z : ℤ ↦ (z - ((k : ℤ) - 1)) / 2) =
      Measure.uniformOfFinset (Finset.Icc (-((k : ℤ) - 1)) 0) := by
  rw [arithProgIntMeasure_eq_uniformOn, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_Icc]
  refine Set.BijOn.map_uniformOn ⟨fun z hz ↦ ?_, fun x hx y hy hxy ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hz)
    rw [Set.mem_Icc]; dsimp only; omega
  · obtain ⟨i, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, _, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hy)
    dsimp only at hxy; omega
  · rw [Set.mem_Icc] at hj
    exact ⟨2 * j + (k : ℤ) - 1,
      Finset.mem_coe.mpr (mem_arithProgSupport_iff.mpr
        ⟨(j + (k : ℤ) - 1).toNat, by omega, by omega⟩),
      by dsimp only; omega⟩

/-- `arithProgIntMeasure k` assigns mass `0` to the complement of `arithProgSupport k`. -/
theorem arithProgIntMeasure_compl_support (k : ℕ) :
    arithProgIntMeasure k (arithProgSupport k : Set ℤ)ᶜ = 0 := by
  classical
  rw [arithProgIntMeasure_apply_filter]
  have h0 : (arithProgSupport k).filter (· ∈ (arithProgSupport k : Set ℤ)ᶜ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun z hz hzc ↦ hzc hz
  rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- `(Int.cast : ℤ → ℝ)` belongs to `L^p(arithProgIntMeasure k)` for every `k : ℕ` and
`p : ℝ≥0∞`. -/
theorem memLp_intCast_arithProgIntMeasure (k : ℕ) (p : ℝ≥0∞) :
    MemLp (Int.cast : ℤ → ℝ) p (arithProgIntMeasure k) := by
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (k : ℝ) ?_
  rw [ae_iff]
  refine measure_mono_null ?_ (arithProgIntMeasure_compl_support k)
  intro z hz hmem
  apply hz
  rw [Real.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast (abs_le_pred_of_mem_arithProgSupport (Finset.mem_coe.mp hmem)).trans (by omega)

/-- The identity belongs to `L^p(arithProgMeasure k)` for every `k : ℕ` and `p : ℝ≥0∞`. -/
theorem memLp_id_arithProgMeasure (k : ℕ) (p : ℝ≥0∞) :
    MemLp id p (arithProgMeasure k) := by
  rw [arithProgMeasure, memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  exact memLp_intCast_arithProgIntMeasure k p

private lemma integral_intCast_eq_zero_of_map_neg {μ : Measure ℤ} (h : μ.map Neg.neg = μ) :
    ∫ z : ℤ, (z : ℝ) ∂μ = 0 := by
  have hsymm : ∫ z : ℤ, (z : ℝ) ∂μ = -∫ z : ℤ, (z : ℝ) ∂μ := by
    conv_lhs => rw [← h]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp [integral_neg]
  linarith

/-- `arithProgIntMeasure k` has mean `0` for every `k : ℕ`. -/
@[simp]
theorem integral_intCast_arithProgIntMeasure (k : ℕ) :
    ∫ z : ℤ, (z : ℝ) ∂(arithProgIntMeasure k) = 0 :=
  integral_intCast_eq_zero_of_map_neg (map_neg_arithProgIntMeasure k)

/-- `arithProgMeasure k` has mean `0` for every `k : ℕ`. -/
@[simp]
theorem integral_id_arithProgMeasure (k : ℕ) :
    ∫ x : ℝ, x ∂(arithProgMeasure k) = 0 := by
  rw [arithProgMeasure,
    integral_map (f := fun x : ℝ ↦ x) (measurable_of_countable _).aemeasurable
      measurable_id.aestronglyMeasurable,
    integral_intCast_arithProgIntMeasure]

/-- For `1 ≤ k`, the variance of `arithProgIntMeasure k` is `(k^2 - 1) / 3`. -/
theorem variance_intCast_arithProgIntMeasure {k : ℕ} (hk : 1 ≤ k) :
    variance (Int.cast : ℤ → ℝ) (arithProgIntMeasure k) = ((k : ℝ) ^ 2 - 1) / 3 := by
  have hle : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have := TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int hle
  rw [← map_two_mul_sub_uniformOn_Icc_eq_arithProgIntMeasure k,
    variance_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable]
  have hcomp : ((Int.cast : ℤ → ℝ) ∘ fun j : ℤ ↦ 2 * j - (k : ℤ) + 1) =
      fun j : ℤ ↦ 2 * (j : ℝ) + (-(k : ℝ) + 1) := by
    ext j; simp only [Function.comp_apply]; push_cast; ring
  rw [hcomp, variance_add_const (measurable_of_countable _).aestronglyMeasurable,
    variance_const_mul, TauCeti.Probability.variance_intCast_uniformOn_Icc hle]
  push_cast; ring

/-- For `1 ≤ k`, the variance of `arithProgMeasure k` is `(k^2 - 1) / 3`. -/
theorem variance_id_arithProgMeasure {k : ℕ} (hk : 1 ≤ k) :
    variance id (arithProgMeasure k) = ((k : ℝ) ^ 2 - 1) / 3 := by
  rw [arithProgMeasure, variance_id_map (measurable_of_countable _).aemeasurable,
    variance_intCast_arithProgIntMeasure hk]

/-- Finite-sum representation of the characteristic function of `arithProgMeasure k` (`1 ≤ k`). -/
theorem charFun_arithProgMeasure {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    charFun (arithProgMeasure k) t =
      (∑ j ∈ Finset.range k,
        Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) + 1 : ℤ) : ℂ))) / (k : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply eq_div_of_mul_eq hk0
  rw [arithProgMeasure, charFun_apply_real,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    arithProgIntMeasure_eq_uniformOn, Finset.integral_uniformOn_finset, card_arithProgSupport,
    Complex.real_smul, arithProgSupport, Finset.sum_image]
  · have hsum : (∑ x ∈ Finset.range k,
        Complex.exp ((t : ℂ) * (((2 * (x : ℤ) - (k : ℤ) + 1 : ℤ) : ℝ) : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range k,
        Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) + 1 : ℤ) : ℂ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring_nf
    rw [hsum, Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hk0, one_mul]
  · intro _ _ _ _ hij; dsimp only at hij; omega

/-- Because `arithProgMeasure k` is symmetric, its characteristic function has zero imaginary
part everywhere. -/
@[simp]
theorem im_charFun_arithProgMeasure (k : ℕ) (t : ℝ) :
    (charFun (arithProgMeasure k) t).im = 0 := by
  have hconj : conj (charFun (arithProgMeasure k) t) = charFun (arithProgMeasure k) t := by
    rw [← charFun_neg]
    conv_rhs => rw [← map_neg_arithProgMeasure k]
    rw [show (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ (-1 : ℝ) • x by ext x; simp, charFun_map_smul]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- `charFun (arithProgMeasure k) t` equals its real part cast to `ℂ`. -/
theorem ofReal_re_charFun_arithProgMeasure (k : ℕ) (t : ℝ) :
    ((charFun (arithProgMeasure k) t).re : ℂ) = charFun (arithProgMeasure k) t := by
  apply Complex.ext <;> simp

/-- Trigonometric closed form of `charFun (arithProgMeasure k) t` away from multiples of `π`:
when `1 ≤ k` and `Real.sin t ≠ 0`, `charFun (arithProgMeasure k) t = sin (k t) / (k sin t)`. -/
theorem charFun_arithProgMeasure_of_sin_ne_zero {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : Real.sin t ≠ 0) :
    charFun (arithProgMeasure k) t =
      ((Real.sin ((k : ℝ) * t) / ((k : ℝ) * Real.sin t) : ℝ) : ℂ) := by
  rw [charFun_arithProgMeasure hk t]
  have hdiff_sin : ∀ x : ℝ,
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
        2 * (Real.sin x : ℂ) * Complex.I := fun x ↦ by
    have hneg : (-(x : ℂ)) * Complex.I = -(x : ℂ) * Complex.I := by ring
    rw [Complex.exp_mul_I, ← hneg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]; ring
  let g : ℕ → ℂ := fun j ↦ Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) : ℤ) : ℂ))
  have hstep : ∀ j : ℕ,
      (Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-(t : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) + 1 : ℤ) : ℂ)) =
        g (j + 1) - g j := fun j ↦ by
    dsimp only [g]; rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> · congr 1; push_cast; ring
  have htele :
      (2 * (Real.sin t : ℂ) * Complex.I) *
        (∑ j ∈ Finset.range k,
          Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) + 1 : ℤ) : ℂ))) =
        2 * (Real.sin ((k : ℝ) * t) : ℂ) * Complex.I := by
    rw [← hdiff_sin t, Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ hstep j),
      Finset.sum_range_sub]
    dsimp only [g]
    rw [show Complex.I * (t : ℂ) * ((2 * (k : ℤ) - (k : ℤ) : ℤ) : ℂ) =
          (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (t : ℂ) * ((2 * ((0 : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℂ) =
          -(((k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        hdiff_sin ((k : ℝ) * t)]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin0 : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hmul0 : 2 * (Real.sin t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsin0) Complex.I_ne_zero
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  apply mul_left_cancel₀ hmul0
  set S : ℂ := ∑ j ∈ Finset.range k,
    Complex.exp (Complex.I * (t : ℂ) * ((2 * (j : ℤ) - (k : ℤ) + 1 : ℤ) : ℂ))
  calc
    2 * (Real.sin t : ℂ) * Complex.I * (S / (k : ℂ))
      = ((2 * (Real.sin t : ℂ) * Complex.I) * S) / (k : ℂ) := by ring
    _ = (2 * (Real.sin ((k : ℝ) * t) : ℂ) * Complex.I) / (k : ℂ) := by rw [htele]
    _ = 2 * (Real.sin t : ℂ) * Complex.I *
        ((Real.sin ((k : ℝ) * t) : ℂ) / ((k : ℂ) * (Real.sin t : ℂ))) := by field_simp

/-! ### Strict triangle-inequality criterion for characteristic functions on `ℤ` -/

private lemma norm_smul_add_smul_lt_of_unit {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ‖p • u + q • v‖ < p + q := by
  have hdiff_pos : 0 < Complex.normSq (u - v) := Complex.normSq_pos.mpr (sub_ne_zero.mpr huv)
  have hu_sq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hv_sq : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  have hid :
      (p + q) ^ 2 - Complex.normSq (p • u + q • v) = p * q * Complex.normSq (u - v) := by
    simp only [Complex.real_smul, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, hu_sq, hv_sq, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hrhs_pos : 0 < p * q * Complex.normSq (u - v) := mul_pos (mul_pos hp hq) hdiff_pos
  have hsq_lt : ‖p • u + q • v‖ ^ 2 < (p + q) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg (p • u + q • v), add_pos hp hq]

/-- General strict-norm criterion for integer-supported probability laws: if `μ : Measure ℤ`
assigns positive mass to two integers `a` and `b` whose characters at `t` disagree, then
`‖charFun (μ.map Int.cast) t‖ < 1`. -/
theorem norm_charFun_map_intCast_lt_one_of_atoms {μ : Measure ℤ} [IsProbabilityMeasure μ]
    {a b : ℤ} {t : ℝ} (ha : μ {a} ≠ 0) (hb : μ {b} ≠ 0)
    (hab_exp : Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) ≠
      Complex.exp ((t : ℂ) * (b : ℂ) * Complex.I)) :
    ‖charFun (μ.map (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  have hab : a ≠ b := fun h ↦ hab_exp (by rw [h])
  let f : ℤ → ℂ := fun z ↦ Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)
  have hf_norm : ∀ z : ℤ, ‖f z‖ = 1 := fun z ↦ by
    dsimp only [f]
    rw [show (t : ℂ) * (z : ℂ) * Complex.I = (((t * (z : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hf_int : Integrable f μ :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ (hf_norm z).le)
  have hp : 0 < μ.real {a} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos ha (measure_ne_top μ {a})
  have hq : 0 < μ.real {b} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hb (measure_ne_top μ {b})
  have hchar : charFun (μ.map (Int.cast : ℤ → ℝ)) t =
      (∫ z in ({a, b} : Set ℤ), f z ∂μ) + ∫ z in ({a, b} : Set ℤ)ᶜ, f z ∂μ := by
    rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
    exact (integral_add_compl (MeasurableSet.insert (measurableSet_singleton b) a) hf_int).symm
  have hlt_pair : ‖∫ z in ({a, b} : Set ℤ), f z ∂μ‖ < μ.real ({a, b} : Set ℤ) := by
    have hdisj : Disjoint ({a} : Set ℤ) {b} := Set.disjoint_singleton.mpr hab
    rw [show ({a, b} : Set ℤ) = {a} ∪ {b} from rfl,
      measureReal_union hdisj (measurableSet_singleton b),
      setIntegral_union hdisj (measurableSet_singleton b) hf_int.integrableOn hf_int.integrableOn,
      integral_singleton, integral_singleton]
    exact norm_smul_add_smul_lt_of_unit hp hq (hf_norm a) (hf_norm b) hab_exp
  have hcompl_le : ‖∫ z in ({a, b} : Set ℤ)ᶜ, f z ∂μ‖ ≤ μ.real ({a, b} : Set ℤ)ᶜ :=
    (norm_integral_le_integral_norm _).trans_eq (by simp_rw [hf_norm]; simp)
  have htotal : μ.real ({a, b} : Set ℤ) + μ.real ({a, b} : Set ℤ)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl
      (MeasurableSet.insert (measurableSet_singleton b) a), probReal_univ]
  rw [hchar]
  linarith [norm_add_le (∫ z in ({a, b} : Set ℤ), f z ∂μ) (∫ z in ({a, b} : Set ℤ)ᶜ, f z ∂μ)]

private lemma cexp_mul_I_ne_one_of_abs_lt_two_pi {s : ℝ} (hs : |s| < 2 * Real.pi) (hs0 : s ≠ 0) :
    Complex.exp ((s : ℂ) * Complex.I) ≠ 1 := by
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hn
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
  have hbs := abs_lt.mp hs
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
    nlinarith [hbs.1, Real.pi_pos]
  · simp only [Int.cast_zero, zero_mul] at him; exact hs0 (by linarith)
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    nlinarith [hbs.2, Real.pi_pos]

private lemma cexp_mul_I_ne_one_of_mem_Icc_pi {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    (ht0 : t ≠ 0) :
    Complex.exp ((t : ℂ) * Complex.I) ≠ 1 :=
  cexp_mul_I_ne_one_of_abs_lt_two_pi
    (abs_lt.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩) ht0

/-- For `2 ≤ k` and `t ∈ (-π, π)` with `t ≠ 0`, `‖charFun (arithProgMeasure k) t‖ < 1`. -/
theorem norm_charFun_arithProgMeasure_lt_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖charFun (arithProgMeasure k) t‖ < 1 := by
  have := isProbabilityMeasure_arithProgIntMeasure (k := k) (by omega)
  have ha := arithProgIntMeasure_singleton_ne_zero (k := k) (z := -(k : ℤ) + 1)
    (mem_arithProgSupport_iff.mpr ⟨0, by omega, by omega⟩)
  have hb := arithProgIntMeasure_singleton_ne_zero (k := k) (z := -(k : ℤ) + 3)
    (mem_arithProgSupport_iff.mpr ⟨1, by omega, by omega⟩)
  refine norm_charFun_map_intCast_lt_one_of_atoms ha hb fun hexp ↦ ?_
  have hsub : (t : ℂ) * ((-(k : ℤ) + 3 : ℤ) : ℂ) * Complex.I -
      (t : ℂ) * ((-(k : ℤ) + 1 : ℤ) : ℂ) * Complex.I = ((2 * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  refine cexp_mul_I_ne_one_of_abs_lt_two_pi
    (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (mul_ne_zero two_ne_zero ht0) ?_
  rw [← hsub]
  exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hexp.symm

private lemma uniformOfFinset_Icc_singleton_ne_zero {a b z : ℤ} (hz : z ∈ Set.Icc a b) :
    Measure.uniformOfFinset (Finset.Icc a b) {z} ≠ 0 := by
  rw [Measure.uniformOfFinset_apply_singleton, ite_eq_left (Finset.mem_Icc.mpr hz)]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- For `2 ≤ k` and every nonzero `t ∈ [-π, π]`, the integer-interval uniform law on
`{0, 1, ..., k - 1}` satisfies `‖charFun ... t‖ < 1`. -/
theorem norm_charFun_uniformOfFinset_Icc_zero_pred_lt_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖charFun ((Measure.uniformOfFinset (Finset.Icc (0 : ℤ) ((k : ℤ) - 1))).map
      (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  have hle : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc (0 : ℤ) ((k : ℤ) - 1))) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_Icc]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int hle
  refine norm_charFun_map_intCast_lt_one_of_atoms
    (uniformOfFinset_Icc_singleton_ne_zero ⟨le_rfl, hle⟩)
    (uniformOfFinset_Icc_singleton_ne_zero (z := 1) ⟨by omega, by omega⟩) ?_
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_one, mul_one]
  exact (cexp_mul_I_ne_one_of_mem_Icc_pi ht ht0).symm

/-- For `2 ≤ k` and every nonzero `t ∈ [-π, π]`, the half-step rescaled measure
`(arithProgIntMeasure k).map (z ↦ (z + (k - 1)) / 2)` satisfies `‖charFun ... t‖ < 1`. -/
theorem norm_charFun_map_add_div_two_arithProgIntMeasure_lt_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖charFun (((arithProgIntMeasure k).map (fun z : ℤ ↦ (z + ((k : ℤ) - 1)) / 2)).map
      (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  rw [map_add_div_two_arithProgIntMeasure]
  exact norm_charFun_uniformOfFinset_Icc_zero_pred_lt_one hk ht ht0

/-- For `2 ≤ k` and every nonzero `t ∈ [-π, π]`, the half-step rescaled measure
`(arithProgIntMeasure k).map (z ↦ (z - (k - 1)) / 2)` satisfies `‖charFun ... t‖ < 1`. -/
theorem norm_charFun_map_sub_div_two_arithProgIntMeasure_lt_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖charFun (((arithProgIntMeasure k).map (fun z : ℤ ↦ (z - ((k : ℤ) - 1)) / 2)).map
      (Int.cast : ℤ → ℝ)) t‖ < 1 := by
  have hle : -((k : ℤ) - 1) ≤ (0 : ℤ) := by omega
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc (-((k : ℤ) - 1)) 0)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_Icc]
    exact TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int hle
  rw [map_sub_div_two_arithProgIntMeasure]
  refine norm_charFun_map_intCast_lt_one_of_atoms
    (uniformOfFinset_Icc_singleton_ne_zero ⟨hle, le_rfl⟩)
    (uniformOfFinset_Icc_singleton_ne_zero (z := -1) ⟨by omega, by omega⟩) ?_
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_neg, Int.cast_one,
    mul_neg, mul_one]
  intro hexp
  apply cexp_mul_I_ne_one_of_mem_Icc_pi ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (neg_ne_zero.mpr ht0)
  simpa [Complex.ofReal_neg, neg_mul] using hexp.symm


end

end Papers.arxiv_2201_09861
