module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v2),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.TriangularDiscrimination
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Moments.Variance

import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Symmetric $f$-Divergences and Binary Divergences

Formalizes the foundational definitions from Section 2 (`Preliminaries`) and Section 3 (`Main
results`) of Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences
and Binary Divergences* (`arXiv:2210.09571v2`):

* `symmFDiv`: the symmetric Csiszár $f$-divergence `(D_f(P ‖ Q) + D_f(Q ‖ P)) / 2` in `ℝ≥0∞`,
  built on `InformationTheory.perspectiveFDiv`.
* `logBase`, `klDivBase`, `jensenShannonDivBase`: arbitrary common logarithm base `b > 1`
  (Section 2, p. 2) and base-`b` Kullback–Leibler and Jensen–Shannon divergences.
* `momentConstraintSet`: the moment-constrained set `𝒫[m_P, σ_P; m_Q, σ_Q]` of square-integrable
  Borel probability measure pairs on `ℝ` with prescribed means and variances (Definition 2,
  eq. 127).
* `binaryMeasureLeft`, `binaryMeasureRight`, `binaryFDiv`, `binaryFDivReal`: the symmetric
  two-point Bernoulli distributions `R_t = ((1 - t) / 2, (1 + t) / 2)` and
  `R_t† = ((1 + t) / 2, (1 - t) / 2)` and the binary $f$-divergence `g(t) := D_f(R_t ‖ R_t†)`
  (Definition 3, eq. 141).
* `meanDiff`, `momentParamS`, `momentParamR`, `lemma3MeasureLeft`, `lemma3MeasureRight`: the
  moment parameters `a`, `s`, `r` (eqs. 171–172, 182) and the two-point real distributions
  supporting Lemma 3 and Theorem 2.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### Symmetric $f$-divergence and arbitrary logarithm base -/

section Divergences

variable {α : Type*} [MeasurableSpace α]

/-- The **symmetric Csiszár $f$-divergence**
`D_f^{sym}(P, Q) := (D_f(P ‖ Q) + D_f(Q ‖ P)) / 2` in `ℝ≥0∞` (Theorems 1 and 2). -/
noncomputable def symmFDiv (f : ℝ → ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  (perspectiveFDiv f P Q + perspectiveFDiv f Q P) / 2

/-- Definitional unfolding of `symmFDiv`. -/
theorem symmFDiv_def (f : ℝ → ℝ) (P Q : Measure α) :
    symmFDiv f P Q = (perspectiveFDiv f P Q + perspectiveFDiv f Q P) / 2 := by rfl

/-- Symmetry of `symmFDiv` in its two measure arguments. -/
theorem symmFDiv_comm (f : ℝ → ℝ) (P Q : Measure α) :
    symmFDiv f P Q = symmFDiv f Q P := by
  rw [symmFDiv_def, symmFDiv_def, add_comm]

/-- Self-divergence of `symmFDiv` vanishes for any `σ`-finite measure when `f 1 = 0`. -/
@[simp]
theorem symmFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (P : Measure α) [SigmaFinite P] :
    symmFDiv f P P = 0 := by
  simp [symmFDiv_def, perspectiveFDiv_self hf1]

/-- Logarithm in an arbitrary base `b > 1`, defined as `Real.log x / Real.log b` (Section 2). -/
noncomputable def logBase (b x : ℝ) : ℝ :=
  Real.log x / Real.log b

/-- Definitional unfolding of `logBase`. -/
theorem logBase_def (b x : ℝ) : logBase b x = Real.log x / Real.log b := by rfl

/-- `logBase b 1 = 0` for any base `b`. -/
@[simp]
theorem logBase_one (b : ℝ) : logBase b 1 = 0 := by
  simp [logBase_def]

/-- `logBase b e = (Real.log b)⁻¹` for any base `b`. -/
theorem logBase_exp_one (b : ℝ) : logBase b (Real.exp 1) = (Real.log b)⁻¹ := by
  rw [logBase_def, Real.log_exp, one_div]

/-- Positivity of `logBase b (Real.exp 1)` when `1 < b`. -/
theorem logBase_exp_one_pos {b : ℝ} (hb : 1 < b) : 0 < logBase b (Real.exp 1) := by
  rw [logBase_exp_one]
  exact inv_pos.mpr (Real.log_pos hb)

/-- Base-`b` Kullback–Leibler divergence `klDiv P Q / ln b` in `ℝ≥0∞`. -/
noncomputable def klDivBase (b : ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log b)⁻¹ * klDiv P Q

/-- Definitional unfolding of `klDivBase`. -/
theorem klDivBase_def (b : ℝ) (P Q : Measure α) :
    klDivBase b P Q = ENNReal.ofReal (Real.log b)⁻¹ * klDiv P Q := by rfl

/-- Base-`b` Jensen–Shannon divergence `jensenShannonDiv P Q / ln b` in `ℝ≥0∞` (eqs. 118, 320). -/
noncomputable def jensenShannonDivBase (b : ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log b)⁻¹ * jensenShannonDiv P Q

/-- Definitional unfolding of `jensenShannonDivBase`. -/
theorem jensenShannonDivBase_def (b : ℝ) (P Q : Measure α) :
    jensenShannonDivBase b P Q = ENNReal.ofReal (Real.log b)⁻¹ * jensenShannonDiv P Q := by rfl

/-- In base `e = Real.exp 1`, `jensenShannonDivBase (Real.exp 1)` coincides with
`jensenShannonDiv`. -/
@[simp]
theorem jensenShannonDivBase_exp_one (P Q : Measure α) :
    jensenShannonDivBase (Real.exp 1) P Q = jensenShannonDiv P Q := by
  simp [jensenShannonDivBase_def]

end Divergences

/-! ### Moment-constrained set `𝒫[m_P, σ_P; m_Q, σ_Q]` (Definition 2) -/

section MomentConstraints

/-- The set `𝒫[m_P, σ_P; m_Q, σ_Q]` of pairs `(P, Q)` of square-integrable Borel probability
measures on `ℝ` with expectations `mP, mQ` and variances `σP ^ 2, σQ ^ 2` (Definition 2,
eq. 127). Requiring `MemLp id 2` ensures both expectations and variances are genuinely
defined without Mathlib's totalized zero fallback. -/
def momentConstraintSet (mP σP mQ σQ : ℝ) : Set (Measure ℝ × Measure ℝ) :=
  {pq | IsProbabilityMeasure pq.1 ∧ IsProbabilityMeasure pq.2 ∧
    MemLp id 2 pq.1 ∧ MemLp id 2 pq.2 ∧
    ∫ x, x ∂pq.1 = mP ∧ ∫ x, x ∂pq.2 = mQ ∧
    variance id pq.1 = σP ^ 2 ∧ variance id pq.2 = σQ ^ 2}

/-- Definitional unfolding of `momentConstraintSet`. -/
theorem momentConstraintSet_def (mP σP mQ σQ : ℝ) :
    momentConstraintSet mP σP mQ σQ =
      {pq | IsProbabilityMeasure pq.1 ∧ IsProbabilityMeasure pq.2 ∧
        MemLp id 2 pq.1 ∧ MemLp id 2 pq.2 ∧
        ∫ x, x ∂pq.1 = mP ∧ ∫ x, x ∂pq.2 = mQ ∧
        variance id pq.1 = σP ^ 2 ∧ variance id pq.2 = σQ ^ 2} := by rfl

/-- Membership characterization for `momentConstraintSet`. -/
@[simp]
theorem mem_momentConstraintSet {mP σP mQ σQ : ℝ} {P Q : Measure ℝ} :
    (P, Q) ∈ momentConstraintSet mP σP mQ σQ ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MemLp id 2 P ∧ MemLp id 2 Q ∧
      ∫ x, x ∂P = mP ∧ ∫ x, x ∂Q = mQ ∧
      variance id P = σP ^ 2 ∧ variance id Q = σQ ^ 2 := by rfl

end MomentConstraints

/-! ### Binary distributions `R_t`, `R_t†` and binary $f$-divergence `g(t)` (Definition 3) -/

section BinaryDivergence

/-- Clamped Bernoulli parameter `(1 - t) / 2` in `unitInterval` for `R_t`. -/
noncomputable def binaryWeightLeft (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((1 - t) / 2)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Clamped Bernoulli parameter `(1 + t) / 2` in `unitInterval` for `R_t†`. -/
noncomputable def binaryWeightRight (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((1 + t) / 2)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Coercion of `binaryWeightLeft t` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryWeightLeft_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryWeightLeft t : ℝ) = (1 - t) / 2 := by
  have h0 : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have h1 : (1 - t) / 2 ≤ 1 := by linarith [ht.1]
  simp [binaryWeightLeft, min_eq_right h1, max_eq_right h0]

/-- Coercion of `binaryWeightRight t` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryWeightRight_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryWeightRight t : ℝ) = (1 + t) / 2 := by
  have h0 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have h1 : (1 + t) / 2 ≤ 1 := by linarith [ht.2]
  simp [binaryWeightRight, min_eq_right h1, max_eq_right h0]

/-- Symmetry `1 - binaryWeightRight t = binaryWeightLeft t` for all `t : ℝ`. -/
theorem one_sub_binaryWeightRight (t : ℝ) :
    1 - (binaryWeightRight t : ℝ) = (binaryWeightLeft t : ℝ) := by
  simp only [binaryWeightLeft, binaryWeightRight]
  rcases le_total t (-1) with htm1 | htm1
  · rw [min_eq_right (by linarith), max_eq_left (by linarith),
      min_eq_left (by linarith), max_eq_right zero_le_one]
    ring
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right zero_le_one,
        min_eq_right (by linarith), max_eq_left (by linarith)]
      ring

/-- Two-element Bernoulli measure `R_t := ((1 - t) / 2, (1 + t) / 2)` on `Bool` (Definition 3). -/
noncomputable def binaryMeasureLeft (t : ℝ) : Measure Bool :=
  bernoulliMeasure true false (binaryWeightLeft t)

/-- Definitional unfolding of `binaryMeasureLeft`. -/
theorem binaryMeasureLeft_def (t : ℝ) :
    binaryMeasureLeft t = bernoulliMeasure true false (binaryWeightLeft t) := by rfl

/-- Two-element Bernoulli measure `R_t† := ((1 + t) / 2, (1 - t) / 2)` on `Bool` (Definition 3). -/
noncomputable def binaryMeasureRight (t : ℝ) : Measure Bool :=
  bernoulliMeasure true false (binaryWeightRight t)

/-- Definitional unfolding of `binaryMeasureRight`. -/
theorem binaryMeasureRight_def (t : ℝ) :
    binaryMeasureRight t = bernoulliMeasure true false (binaryWeightRight t) := by rfl

/-- `binaryMeasureLeft t` is a probability measure for every `t : ℝ`. -/
instance isProbabilityMeasure_binaryMeasureLeft (t : ℝ) :
    IsProbabilityMeasure (binaryMeasureLeft t) := by
  rw [binaryMeasureLeft_def]; infer_instance

/-- `binaryMeasureRight t` is a probability measure for every `t : ℝ`. -/
instance isProbabilityMeasure_binaryMeasureRight (t : ℝ) :
    IsProbabilityMeasure (binaryMeasureRight t) := by
  rw [binaryMeasureRight_def]; infer_instance

/-- Singleton probability `(binaryMeasureLeft t).real {true} = (1 - t) / 2` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryMeasureLeft_real_true {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryMeasureLeft t).real ({true} : Set Bool) = (1 - t) / 2 := by
  rw [binaryMeasureLeft_def, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (MeasurableSet.singleton true) rfl (by decide), binaryWeightLeft_coe_of_mem_Icc ht]

/-- Singleton probability `(binaryMeasureLeft t).real {false} = (1 + t) / 2` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryMeasureLeft_real_false {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryMeasureLeft t).real ({false} : Set Bool) = (1 + t) / 2 := by
  rw [binaryMeasureLeft_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
    (MeasurableSet.singleton false) (by decide) rfl, binaryWeightLeft_coe_of_mem_Icc ht]
  ring

/-- Singleton probability `(binaryMeasureRight t).real {true} = (1 + t) / 2` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryMeasureRight_real_true {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryMeasureRight t).real ({true} : Set Bool) = (1 + t) / 2 := by
  rw [binaryMeasureRight_def, bernoulliMeasure_real_apply_of_mem_of_notMem _
    (MeasurableSet.singleton true) rfl (by decide), binaryWeightRight_coe_of_mem_Icc ht]

/-- Singleton probability `(binaryMeasureRight t).real {false} = (1 - t) / 2` for `t ∈ [0, 1]`. -/
@[simp]
theorem binaryMeasureRight_real_false {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (binaryMeasureRight t).real ({false} : Set Bool) = (1 - t) / 2 := by
  rw [binaryMeasureRight_def, bernoulliMeasure_real_apply_of_notMem_of_mem _
    (MeasurableSet.singleton false) (by decide) rfl, binaryWeightRight_coe_of_mem_Icc ht]
  ring

/-- The **binary $f$-divergence** `g(t) := D_f(R_t ‖ R_t†)` in `ℝ≥0∞` (Definition 3, eq. 141). -/
noncomputable def binaryFDiv (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  perspectiveFDiv f (binaryMeasureLeft t) (binaryMeasureRight t)

/-- Definitional unfolding of `binaryFDiv`. -/
theorem binaryFDiv_def (f : ℝ → ℝ) (t : ℝ) :
    binaryFDiv f t = perspectiveFDiv f (binaryMeasureLeft t) (binaryMeasureRight t) := by rfl

/-- Closed-form real expression for the binary $f$-divergence on `[0, 1)` (eq. 141):
`((1 - t) / 2) * f((1 + t) / (1 - t)) + ((1 + t) / 2) * f((1 - t) / (1 + t))`. -/
noncomputable def binaryFDivReal (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((1 - t) / 2) * f ((1 + t) / (1 - t)) + ((1 + t) / 2) * f ((1 - t) / (1 + t))

/-- Definitional unfolding of `binaryFDivReal`. -/
theorem binaryFDivReal_def (f : ℝ → ℝ) (t : ℝ) :
    binaryFDivReal f t =
      ((1 - t) / 2) * f ((1 + t) / (1 - t)) + ((1 + t) / 2) * f ((1 - t) / (1 + t)) := by rfl

/-- At `t = 0`, `binaryFDivReal f 0 = 0` whenever `f 1 = 0`. -/
@[simp]
theorem binaryFDivReal_zero {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    binaryFDivReal f 0 = 0 := by
  simp [binaryFDivReal_def, hf1]

/-- At `t = 0`, `binaryFDiv f 0 = 0` whenever `f 1 = 0`. -/
@[simp]
theorem binaryFDiv_zero {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    binaryFDiv f 0 = 0 := by
  have heq : binaryMeasureLeft 0 = binaryMeasureRight 0 := by
    simp [binaryMeasureLeft_def, binaryMeasureRight_def, binaryWeightLeft, binaryWeightRight]
  rw [binaryFDiv_def, heq, perspectiveFDiv_self hf1]

/-- For `t ∈ [0, 1)` and `f` convex on `(0, ∞)` with `f 1 = 0`, `binaryFDiv f t` equals
`ENNReal.ofReal (binaryFDivReal f t)` (eq. 141). -/
theorem binaryFDiv_eq_ofReal_binaryFDivReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDiv f t = ENNReal.ofReal (binaryFDivReal f t) := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
  rw [binaryFDiv_def, binaryMeasureLeft_def, binaryMeasureRight_def,
    perspectiveFDiv_bernoulliMeasure hf hf1
      (by rw [binaryWeightLeft_coe_of_mem_Icc ht]; linarith)
      (by rw [binaryWeightLeft_coe_of_mem_Icc ht]; linarith)
      (by rw [binaryWeightRight_coe_of_mem_Icc ht]; linarith)
      (by rw [binaryWeightRight_coe_of_mem_Icc ht]; linarith)]
  congr 1
  rw [binaryWeightLeft_coe_of_mem_Icc ht, binaryWeightRight_coe_of_mem_Icc ht, binaryFDivReal_def]
  have h1m : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  have h1p : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  rw [h1m, h1p]
  have hd1 : ((1 - t) / 2) / ((1 + t) / 2) = (1 - t) / (1 + t) := by field_simp
  have hd2 : ((1 + t) / 2) / ((1 - t) / 2) = (1 + t) / (1 - t) := by field_simp
  rw [hd1, hd2]
  ring

/-- Symmetry of `binaryFDiv`: `D_f(R_t† ‖ R_t) = D_f(R_t ‖ R_t†) = binaryFDiv f t` (eq. 283). -/
theorem perspectiveFDiv_binaryMeasureRight_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (t : ℝ) :
    perspectiveFDiv f (binaryMeasureRight t) (binaryMeasureLeft t) = binaryFDiv f t := by
  rw [binaryFDiv_def,
    perspectiveFDiv_fintype hf hf1 _ _ (by rw [measure_univ, measure_univ]),
    perspectiveFDiv_fintype hf hf1 _ _ (by rw [measure_univ, measure_univ]),
    Fintype.sum_bool, Fintype.sum_bool, add_comm]
  have hlt : (binaryMeasureLeft t).real ({true} : Set Bool) = (binaryWeightLeft t : ℝ) := by
    rw [binaryMeasureLeft_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)
  have hlf : (binaryMeasureLeft t).real ({false} : Set Bool) =
      1 - (binaryWeightLeft t : ℝ) := by
    rw [binaryMeasureLeft_def]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl
  have hrt : (binaryMeasureRight t).real ({true} : Set Bool) = (binaryWeightRight t : ℝ) := by
    rw [binaryMeasureRight_def]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl
      (by decide)
  have hrf : (binaryMeasureRight t).real ({false} : Set Bool) =
      1 - (binaryWeightRight t : ℝ) := by
    rw [binaryMeasureRight_def]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by decide) rfl
  have hsym := one_sub_binaryWeightRight t
  rw [hlt, hlf, hrt, hrf, ← hsym]
  simp only [sub_sub_cancel]

/-- Symmetric $f$-divergence of `(R_t, R_t†)` equals `binaryFDiv f t` (eq. 283). -/
theorem symmFDiv_binaryMeasure {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (t : ℝ) :
    symmFDiv f (binaryMeasureLeft t) (binaryMeasureRight t) = binaryFDiv f t := by
  rw [symmFDiv_def, perspectiveFDiv_binaryMeasureRight_left hf hf1 t, ← binaryFDiv_def,
    ← two_mul, div_eq_mul_inv, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Triangular discrimination between `R_t` and `R_t†` equals `ENNReal.ofReal (t ^ 2)` for
`t ∈ [0, 1]` (eq. 283 and eq. 325). -/
theorem triangularDisc_binaryMeasure {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    triangularDisc (binaryMeasureLeft t) (binaryMeasureRight t) = ENNReal.ofReal (t ^ 2) := by
  rw [binaryMeasureLeft_def, binaryMeasureRight_def, triangularDisc_bernoulliMeasure,
    binaryWeightLeft_coe_of_mem_Icc ht, binaryWeightRight_coe_of_mem_Icc ht]
  congr 1
  ring

end BinaryDivergence

/-! ### Moment parameters `a`, `s`, `r` and two-point Lemma 3 distributions -/

section MomentParameters

/-- Mean difference `a := m_P - m_Q` (eq. 172). -/
def meanDiff (mP mQ : ℝ) : ℝ := mP - mQ

/-- Definitional unfolding of `meanDiff`. -/
theorem meanDiff_def (mP mQ : ℝ) : meanDiff mP mQ = mP - mQ := by rfl

/-- Moment parameter `s := |a| / √(2(σ_P² + σ_Q²) + a²)` with `a = m_P - m_Q` (eq. 171). -/
noncomputable def momentParamS (mP σP mQ σQ : ℝ) : ℝ :=
  |mP - mQ| / Real.sqrt (2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 2)

/-- Definitional unfolding of `momentParamS`. -/
theorem momentParamS_def (mP σP mQ σQ : ℝ) :
    momentParamS mP σP mQ σQ =
      |mP - mQ| / Real.sqrt (2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 2) := by rfl

/-- Equal-variance moment parameter `r := |a| / √(4σ² + a²)` with `a = m_P - m_Q` (eq. 182). -/
noncomputable def momentParamR (mP σ mQ : ℝ) : ℝ :=
  |mP - mQ| / Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2)

/-- Definitional unfolding of `momentParamR`. -/
theorem momentParamR_def (mP σ mQ : ℝ) :
    momentParamR mP σ mQ = |mP - mQ| / Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) := by rfl

/-- When `σ_P = σ_Q = σ`, `momentParamS mP σ mQ σ = momentParamR mP σ mQ` (eq. 182). -/
@[simp]
theorem momentParamS_eq_momentParamR (mP σ mQ : ℝ) :
    momentParamS mP σ mQ σ = momentParamR mP σ mQ := by
  rw [momentParamS_def, momentParamR_def]
  congr 2; ring

/-- Nonnegativity `0 ≤ momentParamS mP σP mQ σQ`. -/
theorem momentParamS_nonneg (mP σP mQ σQ : ℝ) :
    0 ≤ momentParamS mP σP mQ σQ :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Upper bound `momentParamS mP σP mQ σQ ≤ 1`. -/
theorem momentParamS_le_one (mP σP mQ σQ : ℝ) :
    momentParamS mP σP mQ σQ ≤ 1 := by
  rw [momentParamS_def]
  have hden_nn : 0 ≤ 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 2 := by positivity
  rcases hden_nn.eq_or_lt with h0 | hpos
  · have ha0 : mP - mQ = 0 := by nlinarith [sq_nonneg σP, sq_nonneg σQ, sq_nonneg (mP - mQ)]
    simp [ha0]
  · rw [div_le_one (Real.sqrt_pos.mpr hpos)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    nlinarith [sq_nonneg σP, sq_nonneg σQ]

/-- Strict upper bound `momentParamS mP σP mQ σQ < 1` whenever `σP ≠ 0 ∨ σQ ≠ 0`. -/
theorem momentParamS_lt_one {mP σP mQ σQ : ℝ} (hσ : σP ≠ 0 ∨ σQ ≠ 0) :
    momentParamS mP σP mQ σQ < 1 := by
  rw [momentParamS_def]
  have hsum_pos : 0 < σP ^ 2 + σQ ^ 2 := by
    rcases hσ with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hpos : 0 < 2 * (σP ^ 2 + σQ ^ 2) + (mP - mQ) ^ 2 := by positivity
  rw [div_lt_one (Real.sqrt_pos.mpr hpos), Real.lt_sqrt (abs_nonneg _), sq_abs]
  linarith

/-- Sign factor `a / |a|` with convention `1` when `a = 0` (Lemma 3, eq. 252). -/
noncomputable def signWithOne (a : ℝ) : ℝ :=
  if a = 0 then 1 else a / |a|

/-- `signWithOne a ^ 2 = 1` for all `a : ℝ`. -/
@[simp]
theorem signWithOne_sq (a : ℝ) : signWithOne a ^ 2 = 1 := by
  unfold signWithOne
  split_ifs with ha
  · norm_num
  · rw [div_pow, sq_abs, div_self (pow_ne_zero 2 ha)]

/-- `signWithOne a * |a| = a` for all `a : ℝ`. -/
@[simp]
theorem signWithOne_mul_abs (a : ℝ) : signWithOne a * |a| = a := by
  unfold signWithOne
  split_ifs with ha
  · simp [ha]
  · exact div_mul_cancel₀ a (abs_ne_zero.mpr ha)

/-- Left support point `-x * (a / |a|) + (m_P + m_Q) / 2` in Lemma 3 (eq. 252). -/
noncomputable def lemma3SupportLeft (mP σ mQ : ℝ) : ℝ :=
  -(Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) / 2) * signWithOne (mP - mQ) + (mP + mQ) / 2

/-- Definitional unfolding of `lemma3SupportLeft`. -/
theorem lemma3SupportLeft_def (mP σ mQ : ℝ) :
    lemma3SupportLeft mP σ mQ =
      -(Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) / 2) * signWithOne (mP - mQ) + (mP + mQ) / 2 := by
  rfl

/-- Right support point `x * (a / |a|) + (m_P + m_Q) / 2` in Lemma 3 (eq. 252). -/
noncomputable def lemma3SupportRight (mP σ mQ : ℝ) : ℝ :=
  (Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) / 2) * signWithOne (mP - mQ) + (mP + mQ) / 2

/-- Definitional unfolding of `lemma3SupportRight`. -/
theorem lemma3SupportRight_def (mP σ mQ : ℝ) :
    lemma3SupportRight mP σ mQ =
      (Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) / 2) * signWithOne (mP - mQ) + (mP + mQ) / 2 := by
  rfl

/-- Left two-point Borel probability measure `R_r` on `ℝ` in Lemma 3 (eq. 252). -/
noncomputable def lemma3MeasureLeft (mP σ mQ : ℝ) : Measure ℝ :=
  bernoulliMeasure (lemma3SupportLeft mP σ mQ) (lemma3SupportRight mP σ mQ)
    (binaryWeightLeft (momentParamR mP σ mQ))

/-- Definitional unfolding of `lemma3MeasureLeft`. -/
theorem lemma3MeasureLeft_def (mP σ mQ : ℝ) :
    lemma3MeasureLeft mP σ mQ =
      bernoulliMeasure (lemma3SupportLeft mP σ mQ) (lemma3SupportRight mP σ mQ)
        (binaryWeightLeft (momentParamR mP σ mQ)) := by rfl

/-- Right two-point Borel probability measure `R_r†` on `ℝ` in Lemma 3 (eq. 252). -/
noncomputable def lemma3MeasureRight (mP σ mQ : ℝ) : Measure ℝ :=
  bernoulliMeasure (lemma3SupportLeft mP σ mQ) (lemma3SupportRight mP σ mQ)
    (binaryWeightRight (momentParamR mP σ mQ))

/-- Definitional unfolding of `lemma3MeasureRight`. -/
theorem lemma3MeasureRight_def (mP σ mQ : ℝ) :
    lemma3MeasureRight mP σ mQ =
      bernoulliMeasure (lemma3SupportLeft mP σ mQ) (lemma3SupportRight mP σ mQ)
        (binaryWeightRight (momentParamR mP σ mQ)) := by rfl

/-- `lemma3MeasureLeft mP σ mQ` is a probability measure. -/
instance isProbabilityMeasure_lemma3MeasureLeft (mP σ mQ : ℝ) :
    IsProbabilityMeasure (lemma3MeasureLeft mP σ mQ) := by
  rw [lemma3MeasureLeft_def]; infer_instance

/-- `lemma3MeasureRight mP σ mQ` is a probability measure. -/
instance isProbabilityMeasure_lemma3MeasureRight (mP σ mQ : ℝ) :
    IsProbabilityMeasure (lemma3MeasureRight mP σ mQ) := by
  rw [lemma3MeasureRight_def]; infer_instance

end MomentParameters

end Papers.arxiv_2210_09571
