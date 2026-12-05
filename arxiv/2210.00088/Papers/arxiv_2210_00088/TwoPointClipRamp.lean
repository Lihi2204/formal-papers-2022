module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.BernoulliWindowProcess

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clipped-Ramp Two-Point Hypothesis Spaces, Risks, and Variance Bounds

Defines `unitIntervalEuc`, the clipped-ramp and constant bounded continuous hypothesis spaces on
`[0, 1]` and `unitIntervalEuc`, establishes `(A1)`, `(A2)`, exact `lossSupBound = 1` and
`lossSupLip = 1`, covering numbers (`≤ 2` and `= 1`), `(A4)` Hölder regularity for $s = 1/2$,
exact population risks, partial-sum variance bounds (both upper and lower), and ERM target
characterizations on the dyadically weighted and uniform Bernoulli window processes.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `unitIntervalEuc`, `clipRamp`, `clipRampBCF`, `constBCF`, `clipRampEuc`, `constEuc`,
  `clipRampEucBCF`, `constEucBCF`: two-point clipped-ramp and constant hypothesis classes.
- `assumptionA1_twoPoint`, `assumptionA2_abs_twoPoint`, `lossSupBound_twoPoint`,
  `lossSupLip_twoPoint`, `coveringNumber_twoPoint_le_two`, `coveringNumber_twoPoint_eq_one`,
  `assumptionA1_twoPointEuc`, `assumptionA4_twoPointEuc`: standing assumptions `(A1)`--`(A2)`
  and `(A4)`.
- `populationRisk_windowProcess_clipRamp`, `variance_windowProcess_clipRamp_le`,
  `populationRisk_dyadicWindowProcess_clipRamp`,
  `populationRisk_dyadicWindowProcessEuc_clipRamp`, `variance_dyadicWindowProcess_clipRamp_le`,
  `variance_dyadicWindowProcess_clipRamp_ge`: exact risk and variance bounds for counterexamples.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section HypothesisSpaceRiskAndVariance

/-- Closed unit interval `[0, 1]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuc : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

lemma unitIntervalEuc_def :
    unitIntervalEuc = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

@[simp]
lemma mem_unitIntervalEuc_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalEuc ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

lemma isClosed_unitIntervalEuc : IsClosed unitIntervalEuc := by
  rw [unitIntervalEuc_def]
  exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

lemma isBounded_unitIntervalEuc : Bornology.IsBounded unitIntervalEuc := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

lemma isCompact_unitIntervalEuc : IsCompact unitIntervalEuc :=
  Metric.isCompact_of_isClosed_isBounded isClosed_unitIntervalEuc isBounded_unitIntervalEuc

lemma nontrivial_unitIntervalEuc : unitIntervalEuc.Nontrivial := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), ?_, fun h ↦ ?_⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp only [PiLp.zero_apply] at h0
    exact zero_ne_one h0

/-- Clipped ramp function `x ↦ min 1 (max 0 (x / δ))` on `ℝ`. -/
def clipRamp (δ : ℝ) (x : ℝ) : ℝ :=
  min 1 (max 0 (x / δ))

lemma clipRamp_def (δ : ℝ) : clipRamp δ = fun x ↦ min 1 (max 0 (x / δ)) := by rfl

@[simp]
lemma clipRamp_apply (δ x : ℝ) : clipRamp δ x = min 1 (max 0 (x / δ)) := by rfl

lemma clipRamp_mem_Icc (δ x : ℝ) : clipRamp δ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clipRamp_apply]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma clipRamp_zero (δ : ℝ) : clipRamp δ 0 = 0 := by
  simp [clipRamp_apply]

lemma clipRamp_eq_one_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : clipRamp δ x = 1 := by
  rw [clipRamp_apply]
  have h1 : 1 ≤ x / δ := (one_le_div hδ).mpr hx
  simp [le_trans zero_le_one h1, h1]

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [le_abs_self (a - b)]
  · rw [min_eq_right ha, min_eq_left hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith [neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_right hb]

lemma lipschitzWith_clipRamp {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (1 / δ).toNNReal (clipRamp δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), clipRamp_apply,
    clipRamp_apply]
  calc |min 1 (max 0 (x / δ)) - min 1 (max 0 (y / δ))|
      ≤ |max 0 (x / δ) - max 0 (y / δ)| := abs_min_sub_min_le 1 _ _
    _ ≤ |x / δ - y / δ| := abs_max_sub_max_le 0 _ _
    _ = 1 / δ * |x - y| := by
        rw [← sub_div, abs_div, abs_of_pos hδ]; ring

lemma continuous_clipRamp (δ : ℝ) : Continuous (clipRamp δ) := by
  simp_rw [clipRamp_def]
  exact continuous_const.min (continuous_const.max (continuous_id.div_const δ))

/-- Clipped ramp as a bounded continuous function on `↥(Set.Icc (0 : ℝ) 1)`. -/
def clipRampBCF (δ : ℝ) : ↥(Set.Icc (0 : ℝ) 1) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ clipRamp δ x.1)
    ((continuous_clipRamp δ).comp continuous_subtype_val) 1
    (fun x ↦ by
      have hm := clipRamp_mem_Icc δ x.1
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2)

lemma clipRampBCF_def (δ : ℝ) :
    clipRampBCF δ =
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ↥(Set.Icc (0 : ℝ) 1) ↦
        clipRamp δ x.1) ((continuous_clipRamp δ).comp continuous_subtype_val) 1
        (fun x ↦ by
          have hm := clipRamp_mem_Icc δ x.1
          rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
          exact hm.2) := by
  rfl

@[simp]
lemma clipRampBCF_apply (δ : ℝ) (x : ↥(Set.Icc (0 : ℝ) 1)) :
    clipRampBCF δ x = clipRamp δ x.1 := by
  rfl

lemma norm_clipRampBCF_le (δ : ℝ) : ‖clipRampBCF δ‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  have hm := clipRamp_mem_Icc δ x.1
  rw [clipRampBCF_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

lemma lipschitzWith_clipRampBCF {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (1 / δ).toNNReal (clipRampBCF δ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  exact (lipschitzWith_clipRamp hδ).dist_le_mul x.1 y.1

/-- Constant function as a bounded continuous function on `↥(Set.Icc (0 : ℝ) 1)`. -/
def constBCF (c : ℝ) : ↥(Set.Icc (0 : ℝ) 1) →ᵇ ℝ :=
  BoundedContinuousFunction.const _ c

lemma constBCF_def (c : ℝ) :
    constBCF c = BoundedContinuousFunction.const ↥(Set.Icc (0 : ℝ) 1) c := by rfl

@[simp]
lemma constBCF_apply (c : ℝ) (x : ↥(Set.Icc (0 : ℝ) 1)) : constBCF c x = c := by rfl

lemma norm_constBCF_le {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : ‖constBCF c‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  rw [constBCF_apply, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact hc.2

lemma lipschitzWith_constBCF (c : ℝ) (K : ℝ≥0) : LipschitzWith K (constBCF c) :=
  (LipschitzWith.const c).weaken bot_le

/-- Ambient clipped ramp function on `EuclideanSpace ℝ (Fin 1)`. -/
def clipRampEuc (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  clipRamp δ (x 0)

lemma clipRampEuc_def (δ : ℝ) :
    clipRampEuc δ = fun x : EuclideanSpace ℝ (Fin 1) ↦ clipRamp δ (x 0) := by rfl

@[simp]
lemma clipRampEuc_apply (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    clipRampEuc δ x = clipRamp δ (x 0) := by rfl

lemma continuous_clipRampEuc (δ : ℝ) : Continuous (clipRampEuc δ) := by
  rw [clipRampEuc_def]
  exact (continuous_clipRamp δ).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

/-- Ambient constant function on `EuclideanSpace ℝ (Fin 1)`. -/
def constEuc (c : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := c

lemma constEuc_def (c : ℝ) :
    constEuc c = fun _ : EuclideanSpace ℝ (Fin 1) ↦ c := by rfl

@[simp]
lemma constEuc_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : constEuc c x = c := by rfl

/-- Clipped ramp as a bounded continuous function on `↥unitIntervalEuc`. -/
def clipRampEucBCF (δ : ℝ) : ↥unitIntervalEuc →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ clipRampEuc δ x.1)
    ((continuous_clipRampEuc δ).comp continuous_subtype_val)
    1 (fun x ↦ by
      have hm := clipRamp_mem_Icc δ (x.1 0)
      rw [clipRampEuc_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2)

lemma clipRampEucBCF_def (δ : ℝ) :
    clipRampEucBCF δ =
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ↥unitIntervalEuc ↦
        clipRampEuc δ x.1)
        ((continuous_clipRampEuc δ).comp continuous_subtype_val)
        1 (fun x ↦ by
          have hm := clipRamp_mem_Icc δ (x.1 0)
          rw [clipRampEuc_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
          exact hm.2) := by rfl

@[simp]
lemma clipRampEucBCF_apply (δ : ℝ) (x : ↥unitIntervalEuc) :
    clipRampEucBCF δ x = clipRamp δ (x.1 0) := by rfl

/-- Constant function as a bounded continuous function on `↥unitIntervalEuc`. -/
def constEucBCF (c : ℝ) : ↥unitIntervalEuc →ᵇ ℝ :=
  BoundedContinuousFunction.const _ c

lemma constEucBCF_def (c : ℝ) :
    constEucBCF c = BoundedContinuousFunction.const ↥unitIntervalEuc c := by rfl

@[simp]
lemma constEucBCF_apply (c : ℝ) (x : ↥unitIntervalEuc) : constEucBCF c x = c := by rfl

private lemma norm_sub_euc_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs (x 0 - y 0)

theorem assumptionA1_twoPoint {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    AssumptionA1 (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) {clipRampBCF δ, constBCF c}
      (1 / δ) := by
  rw [assumptionA1_iff]
  refine ⟨by positivity, ?_, ?_, ⟨1, ?_⟩⟩
  · intro h hh x
    rcases hh with rfl | hh
    · exact clipRamp_mem_Icc δ x.1
    · rw [Set.mem_singleton_iff] at hh; subst hh; exact hc
  · intro h hh
    rcases hh with rfl | hh
    · exact lipschitzWith_clipRampBCF hδ
    · rw [Set.mem_singleton_iff] at hh; subst hh; exact lipschitzWith_constBCF c _
  · intro h hh
    rcases hh with rfl | hh
    · exact norm_clipRampBCF_le δ
    · rw [Set.mem_singleton_iff] at hh; subst hh; exact norm_constBCF_le hc

theorem assumptionA2_abs_twoPoint {EX : Type*} [PseudoMetricSpace EX] {𝒳 : Set EX}
    (H : Set (↥𝒳 →ᵇ ℝ)) (hH : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ Set.Icc (0 : ℝ) 1) :
    AssumptionA2 𝒳 (Set.Icc (0 : ℝ) 1) H (fun y₁ y₂ ↦ |y₁ - y₂|) 1 1 := by
  rw [assumptionA2_iff]
  refine ⟨zero_lt_one, fun _ _ _ _ ↦ abs_nonneg _, ⟨1, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩, ?_, ?_⟩
  · rw [abs_abs]
    exact (abs_sub_le_of_le_of_le hy₁.1 hy₁.2 hy₂.1 hy₂.2).trans_eq (by ring)
  · intro y₁ _ y₂ _ y₁' _ y₂' _
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |(|y₁ - y₂| - |y₁' - y₂'|)|
        ≤ |(y₁ - y₂) - (y₁' - y₂')| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(y₁ - y₁') - (y₂ - y₂')| := by ring_nf
      _ ≤ |y₁ - y₁'| + |y₂ - y₂'| := abs_sub _ _
  · intro h hh x y hy
    rw [abs_abs]
    exact (abs_sub_le_of_le_of_le (hH h hh x).1 (hH h hh x).2 hy.1 hy.2).trans_eq (by ring)

theorem lossSupBound_twoPoint {EX : Type*} [PseudoMetricSpace EX] {𝒳 : Set EX}
    (h₀ h₁ : ↥𝒳 →ᵇ ℝ)
    (hRange : ∀ h ∈ ({h₀, h₁} : Set _), ∀ x : ↥𝒳, h x ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : ∃ x : ↥𝒳, h₀ x = 0) :
    lossSupBound 𝒳 (Set.Icc (0 : ℝ) 1) {h₀, h₁} (fun y₁ y₂ ↦ |y₁ - y₂|) = 1 := by
  obtain ⟨x₀, hx0⟩ := hx₀
  rw [lossSupBound_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · refine ⟨1, h₀, Or.inl rfl, x₀, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [hx0]
    · rintro r ⟨h, hh, x, y, hy, rfl⟩
      rw [abs_abs]
      exact (abs_sub_le_of_le_of_le (hRange h hh x).1 (hRange h hh x).2
        hy.1 hy.2).trans_eq (by ring)
  · refine le_csSup ?_ ?_
    · refine ⟨1, ?_⟩
      rintro r ⟨h, hh, x, y, hy, rfl⟩
      rw [abs_abs]
      exact (abs_sub_le_of_le_of_le (hRange h hh x).1 (hRange h hh x).2
        hy.1 hy.2).trans_eq (by ring)
    · exact ⟨h₀, Or.inl rfl, x₀, 1, ⟨zero_le_one, le_rfl⟩, by simp [hx0]⟩

theorem lossSupBound_twoPoint_Icc {δ : ℝ} (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    lossSupBound (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) {clipRampBCF δ, constBCF c}
      (fun y₁ y₂ ↦ |y₁ - y₂|) = 1 :=
  lossSupBound_twoPoint (clipRampBCF δ) (constBCF c) (by
    rintro h (rfl | hh) x
    · exact clipRamp_mem_Icc δ x.1
    · rw [Set.mem_singleton_iff] at hh; subst hh; exact hc)
    ⟨⟨0, le_rfl, zero_le_one⟩, by rw [clipRampBCF_apply]; exact clipRamp_zero δ⟩

theorem lossSupLip_twoPoint_generic {EX : Type*} [PseudoMetricSpace EX] {𝒳 : Set EX}
    (h₀ : ↥𝒳 →ᵇ ℝ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (h0_range : ∀ x : ↥𝒳, h₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hx₀ : ∃ x : ↥𝒳, h₀ x = 0) (hx₁ : ∃ x : ↥𝒳, h₀ x = 1) :
    lossSupLip 𝒳 (Set.Icc (0 : ℝ) 1) {h₀, BoundedContinuousFunction.const ↥𝒳 c}
      (fun y₁ y₂ ↦ |y₁ - y₂|) = 1 := by
  obtain ⟨x₀, hx0⟩ := hx₀
  obtain ⟨x₁, hx1⟩ := hx₁
  let hcFun : ↥𝒳 →ᵇ ℝ := BoundedContinuousFunction.const ↥𝒳 c
  rw [lossSupLip_def]
  have hnorm : ‖h₀ - hcFun‖ = max c (1 - c) := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (le_max_of_le_left hc.1)]
      intro x
      rcases h0_range x with ⟨hm0, hm1⟩
      rw [sub_apply, BoundedContinuousFunction.const_apply,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [le_max_left c (1 - c), le_max_right c (1 - c)]
    · refine max_le ?_ ?_
      · have h0 := (h₀ - hcFun).norm_coe_le_norm x₀
        simpa [hcFun, hx0, abs_of_nonneg hc.1] using h0
      · have h1 := (h₀ - hcFun).norm_coe_le_norm x₁
        simpa [hcFun, hx1, abs_of_nonneg (sub_nonneg.mpr hc.2)] using h1
  have hpos : 0 < ‖h₀ - hcFun‖ := by
    rw [hnorm]; linarith [le_max_left c (1 - c), le_max_right c (1 - c)]
  have hne : h₀ ≠ hcFun := fun h ↦ by
    rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hbdd : BddAbove {r : ℝ | ∃ h₁ ∈ ({h₀, hcFun} : Set _),
      ∃ h₂ ∈ ({h₀, hcFun} : Set _), h₁ ≠ h₂ ∧ ∃ x : ↥𝒳,
      ∃ y ∈ Set.Icc (0 : ℝ) 1, r = |(|h₁ x - y| - |h₂ x - y|)| / ‖h₁ - h₂‖} := by
    refine ⟨1, ?_⟩
    rintro r ⟨h₁, _, h₂, _, h12, x, y, _, rfl⟩
    have hn : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
    rw [div_le_one hn]
    calc |(|h₁ x - y| - |h₂ x - y|)|
        ≤ |(h₁ x - y) - (h₂ x - y)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = ‖(h₁ - h₂) x‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖h₁ - h₂‖ := (h₁ - h₂).norm_coe_le_norm x
  have hwit : ∃ x : ↥𝒳, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      1 = |(|h₀ x - y| - |hcFun x - y|)| / ‖h₀ - hcFun‖ := by
    by_cases hmax : c ≤ 1 - c
    · refine ⟨x₁, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hn : ‖h₀ - hcFun‖ = 1 - c := by rw [hnorm, max_eq_right hmax]
      have hpos' : 0 < 1 - c := by linarith
      rw [hn, hx1, BoundedContinuousFunction.const_apply, sub_self, abs_zero, zero_sub, abs_neg,
        abs_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc.2), div_self hpos'.ne']
    · refine ⟨x₀, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hn : ‖h₀ - hcFun‖ = c := by rw [hnorm, max_eq_left (le_of_not_ge hmax)]
      have hpos' : 0 < c := by linarith
      have hc1 : |c - 1| = 1 - c := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc.2)]
      rw [hn, hx0, BoundedContinuousFunction.const_apply, zero_sub, abs_neg, abs_one, hc1,
        show (1 : ℝ) - (1 - c) = c by ring, abs_of_nonneg hc.1, div_self hpos'.ne']
  obtain ⟨xw, yw, hyw, hweq⟩ := hwit
  refine le_antisymm (csSup_le ?_ fun _ hr ↦ ?_) (le_csSup hbdd ?_)
  · exact ⟨1, h₀, Or.inl rfl, hcFun, Or.inr rfl, hne, xw, yw, hyw, hweq⟩
  · obtain ⟨h₁, _, h₂, _, h12, x, y, _, rfl⟩ := hr
    have hn : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
    rw [div_le_one hn]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa [Real.norm_eq_abs] using (h₁ - h₂).norm_coe_le_norm x)
  · exact ⟨h₀, Or.inl rfl, hcFun, Or.inr rfl, hne, xw, yw, hyw, hweq⟩

theorem lossSupLip_twoPoint {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    lossSupLip (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) {clipRampBCF δ, constBCF c}
      (fun y₁ y₂ ↦ |y₁ - y₂|) = 1 :=
  lossSupLip_twoPoint_generic (clipRampBCF δ) hc (fun x ↦ clipRamp_mem_Icc δ x.1)
    ⟨⟨0, le_rfl, zero_le_one⟩, by rw [clipRampBCF_apply]; exact clipRamp_zero δ⟩
    ⟨⟨1, zero_le_one, le_rfl⟩, by rw [clipRampBCF_apply]; exact clipRamp_eq_one_of_le hδ hδ1⟩

theorem coveringNumber_twoPoint_le_two {E : Type*} [PseudoEMetricSpace E] (ε : ℝ≥0)
    (h₁ h₂ : E) : Metric.coveringNumber ε ({h₁, h₂} : Set E) ≤ 2 :=
  (Metric.coveringNumber_le_encard_self _).trans (by
    calc ({h₁, h₂} : Set E).encard
        ≤ ({h₂} : Set E).encard + 1 := Set.encard_insert_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num)

theorem coveringNumber_twoPoint_eq_one {EX : Type*} [PseudoMetricSpace EX] {𝒳 : Set EX}
    (h₀ h₁ : ↥𝒳 →ᵇ ℝ)
    (hpt : ∀ h ∈ ({h₀, h₁} : Set (↥𝒳 →ᵇ ℝ)), ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ≥0} (hε : 1 ≤ ε) :
    Metric.coveringNumber ε ({h₀, h₁} : Set (↥𝒳 →ᵇ ℝ)) = 1 := by
  refine Metric.coveringNumber_eq_one_of_ediam_le ⟨h₀, Or.inl rfl⟩ ?_
  refine Metric.ediam_le fun f hf g hg ↦ ?_
  calc edist f g = ENNReal.ofReal (dist f g) := edist_dist f g
    _ ≤ ENNReal.ofReal 1 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_eq_norm, BoundedContinuousFunction.norm_le (zero_le_one : (0 : ℝ) ≤ 1)]
        intro x
        rw [sub_apply, Real.norm_eq_abs]
        exact (abs_sub_le_of_le_of_le (hpt f hf x).1 (hpt f hf x).2
          (hpt g hg x).1 (hpt g hg x).2).trans_eq (by ring)
    _ ≤ (ε : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_one, ENNReal.coe_one] using ENNReal.coe_le_coe.mpr hε

theorem assumptionA1_twoPointEuc {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    AssumptionA1 unitIntervalEuc (Set.Icc (0 : ℝ) 1) {clipRampEucBCF δ, constEucBCF c}
      (1 / δ) := by
  rw [assumptionA1_iff]
  refine ⟨by positivity, ?_, ?_, ⟨1, ?_⟩⟩
  · rintro h (rfl | hh) x
    · exact clipRamp_mem_Icc δ (x.1 0)
    · rw [Set.mem_singleton_iff] at hh; subst hh; exact hc
  · rintro h (rfl | hh)
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hlip := (lipschitzWith_clipRamp hδ).dist_le_mul (x.1 0) (y.1 0)
      simpa [clipRampEucBCF_apply, Subtype.dist_eq, dist_eq_norm, norm_sub_euc_eq_abs] using hlip
    · rw [Set.mem_singleton_iff] at hh; subst hh
      exact (LipschitzWith.const c).weaken bot_le
  · rintro h (rfl | hh)
    · rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      have hm := clipRamp_mem_Icc δ (x.1 0)
      rw [clipRampEucBCF_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2
    · rw [Set.mem_singleton_iff] at hh; subst hh
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      rw [constEucBCF_apply, Real.norm_eq_abs, abs_of_nonneg hc.1]
      exact hc.2

theorem isHolderCsOn_clipRampEuc {δ : ℝ} (hδ : 0 < δ) :
    IsHolderCsOn 1 (1 / 2) (closure unitIntervalEuc) (clipRampEuc δ) := by
  rw [isHolderCsOn_iff]
  have hfloor : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
  rw [hfloor]
  simp only [Nat.cast_zero, sub_zero]
  have hcl : closure unitIntervalEuc = unitIntervalEuc := isClosed_unitIntervalEuc.closure_eq
  refine ⟨by norm_num, ?_, ?_, ⟨(1 / δ).toNNReal, fun x hx y hy ↦ ?_⟩⟩
  · rw [contDiffOn_zero]
    exact (continuous_clipRampEuc δ).continuousOn
  · intro i hi
    obtain rfl := Nat.le_zero.mp hi
    refine ⟨1, fun x _ ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_zero, clipRampEuc_apply, Real.norm_eq_abs,
      abs_of_nonneg (clipRamp_mem_Icc δ (x 0)).1]
    exact (clipRamp_mem_Icc δ (x 0)).2
  · rw [hcl] at hx hy
    rw [edist_dist, dist_iteratedFDerivWithin_zero, clipRampEuc_apply, clipRampEuc_apply]
    have hlip : dist (clipRamp δ (x 0)) (clipRamp δ (y 0)) ≤
        ((1 / δ).toNNReal : ℝ) * dist x y := by
      have h := (lipschitzWith_clipRamp hδ).dist_le_mul (x 0) (y 0)
      simpa [dist_eq_norm, norm_sub_euc_eq_abs] using h
    have hdist_le_one : dist x y ≤ 1 := by
      rw [dist_eq_norm, norm_sub_euc_eq_abs]
      exact (abs_sub_le_of_le_of_le hx.1 hx.2 hy.1 hy.2).trans_eq (by ring)
    have hrpow : dist x y ≤ (dist x y) ^ (1 / 2 : ℝ) := by
      by_cases h0 : dist x y = 0
      · simp [h0]
      · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dist_nonneg (Ne.symm h0))
          hdist_le_one (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hle : dist (clipRamp δ (x 0)) (clipRamp δ (y 0)) ≤
        ((1 / δ).toNNReal : ℝ) * (dist x y) ^ (1 / 2 : ℝ) :=
      hlip.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
    calc ENNReal.ofReal (dist (clipRamp δ (x 0)) (clipRamp δ (y 0)))
        ≤ ENNReal.ofReal (((1 / δ).toNNReal : ℝ) * (dist x y) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ↑(1 / δ).toNNReal *
            (ENNReal.ofReal (dist x y)) ^ ((1 / 2 : ℝ).toNNReal : ℝ) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
            Real.coe_toNNReal _ (by norm_num)]
      _ = ↑(1 / δ).toNNReal * edist x y ^ ((1 / 2 : ℝ).toNNReal : ℝ) := by rw [edist_dist]

theorem isHolderCsOn_constEuc (c : ℝ) :
    IsHolderCsOn 1 (1 / 2) (closure unitIntervalEuc) (constEuc c) := by
  rw [isHolderCsOn_iff]
  have hfloor : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
  rw [hfloor]
  simp only [Nat.cast_zero, sub_zero]
  refine ⟨by norm_num, ?_, ?_, ⟨0, fun x _ y _ ↦ ?_⟩⟩
  · rw [contDiffOn_zero]; exact continuousOn_const
  · intro i hi
    obtain rfl := Nat.le_zero.mp hi
    exact ⟨|c|, fun x _ ↦ by rw [norm_iteratedFDerivWithin_zero, constEuc_apply, Real.norm_eq_abs]⟩
  · rw [edist_dist, dist_iteratedFDerivWithin_zero, constEuc_apply, constEuc_apply, dist_self]
    simp

theorem assumptionA4_twoPointEuc {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    AssumptionA4 1 unitIntervalEuc {clipRampEucBCF δ, constEucBCF c} (1 / 2) := by
  rw [assumptionA4_iff]
  refine ⟨isBounded_unitIntervalEuc, by norm_num, ?_⟩
  rintro h (rfl | hh)
  · exact ⟨clipRampEuc δ, isHolderCsOn_clipRampEuc hδ, fun _ ↦ rfl⟩
  · rw [Set.mem_singleton_iff] at hh; subst hh
    exact ⟨constEuc c, isHolderCsOn_constEuc c, fun _ ↦ rfl⟩

lemma one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    1 - (1 - p) ^ K ≤ (K : ℝ) * p := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpow : (1 - p) ^ K ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ hp0)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

lemma one_sub_mul_le_one_sub_pow {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    1 - (K : ℝ) * p ≤ (1 - p) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpow : 0 ≤ (1 - p) ^ K := pow_nonneg (sub_nonneg.mpr hp1) K
    have hkp : 0 ≤ (K : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg K) (sq_nonneg p)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private lemma populationRisk_clipRamp_of_indicator {EX : Type*} [PseudoMetricSpace EX]
    {𝒳 : Set EX} (p : ℝ≥0) (hp : p ≤ 1) (m : ℕ) (Z : ℤ → (ℤ → Bool) → EX × ℝ)
    (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (h : ↥𝒳 →ᵇ ℝ)
    (hZ_y : ∀ ω, (Z 0 ω).2 = 1)
    (h_ind : ∀ ω, |h ⟨(Z 0 ω).1, hX 0 ω⟩ - 1| =
      if ∀ j ∈ Finset.range m, ω (0 - (j : ℤ)) = false then (1 : ℝ) else 0) :
    populationRisk Z (twoSidedBernoulliMeasure p hp) (fun y₁ y₂ ↦ |y₁ - y₂|) h hX =
      (1 - (p : ℝ)) ^ m := by
  rw [populationRisk_def]
  simp_rw [hZ_y, h_ind]
  let S : Finset ℤ := (Finset.range m).image (fun j : ℕ ↦ (0 : ℤ) - (j : ℤ))
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
  let E : Set (ℤ → Bool) := {ω | ∀ k ∈ S, ω k = false}
  have hE_eq : ∀ ω, (if ∀ j ∈ Finset.range m, ω (0 - (j : ℤ)) = false then (1 : ℝ) else 0) =
      E.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ∀ j ∈ Finset.range m, ω (0 - (j : ℤ)) = false
    · have hE : ω ∈ E := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact hω j hj
      rw [Set.indicator_of_mem hE]
      split_ifs; rfl
    · have hE : ω ∉ E := fun hmem ↦ hω fun j hj ↦ hmem _ (Finset.mem_image_of_mem _ hj)
      rw [Set.indicator_of_notMem hE]
      split_ifs; rfl
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ k ∈ S, (fun ω : ℤ → Bool ↦ ω k) ⁻¹' {false} by ext ω; simp [E]]
    exact Finset.measurableSet_biInter S fun k _ ↦
      (measurable_pi_apply k) (measurableSet_singleton false)
  simp_rw [hE_eq, integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
  rw [twoSidedBernoulliMeasure_real_forall_false, hcard]

private lemma variance_clipRamp_le_of_indicator (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ)
    (hnp : (n : ℝ) * (p : ℝ) ≤ 1) (f : ℕ → (ℤ → Bool) → ℝ)
    (hf_meas : ∀ i ∈ Finset.range n, Measurable (f i))
    (hf_ind : ∀ i ∈ Finset.range n, ∀ ω,
      f i ω = if ∀ j ∈ Finset.range n, ω ((i + 1 : ℤ) - (j : ℤ)) = false then (1 : ℝ) else 0) :
    ∫ ω, (∑ i ∈ Finset.range n, (f i ω - (1 - (p : ℝ)) ^ n)) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤
      3 * (n : ℝ) ^ 3 * (p : ℝ) := by
  let P := twoSidedBernoulliMeasure p hp
  let q : ℝ := (1 - (p : ℝ)) ^ n
  let S_all : Finset ℤ := Finset.Icc (2 - (n : ℤ)) (n : ℤ)
  let E_all : Set (ℤ → Bool) := {ω | ∀ k ∈ S_all, ω k = false}
  have hE_meas : MeasurableSet E_all := by
    rw [show E_all = ⋂ k ∈ S_all, (fun ω : ℤ → Bool ↦ ω k) ⁻¹' {false} by ext ω; simp [E_all]]
    exact Finset.measurableSet_biInter S_all fun k _ ↦
      (measurable_pi_apply k) (measurableSet_singleton false)
  have hcard : S_all.card ≤ 2 * n := by
    dsimp [S_all]; rw [Int.card_Icc]; omega
  have hp1 : (p : ℝ) ≤ 1 := NNReal.coe_le_one.mpr hp
  have hq0 : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hp1) n
  have hq1 : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self _ p.coe_nonneg)
  have h_ptwise : ∀ ω, (∑ i ∈ Finset.range n, (f i ω - q)) ^ 2 ≤
      (n : ℝ) ^ 3 * (p : ℝ) + E_allᶜ.indicator (fun _ ↦ (n : ℝ) ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ E_all
    · have hsum : ∑ i ∈ Finset.range n, (f i ω - q) = (n : ℝ) * (1 - q) := by
        calc ∑ i ∈ Finset.range n, (f i ω - q)
            = ∑ _i ∈ Finset.range n, (1 - q) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [hf_ind i hi ω]
              have hall : ∀ j ∈ Finset.range n, ω ((i + 1 : ℤ) - (j : ℤ)) = false := by
                intro j hj
                apply hω
                rw [Finset.mem_range] at hi hj
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              split_ifs; rfl
          _ = (n : ℝ) * (1 - q) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1q : 1 - q ≤ (n : ℝ) * (p : ℝ) := by
        have := one_sub_mul_le_one_sub_pow p.coe_nonneg hp1 n
        linarith
      have hsq : ((n : ℝ) * (1 - q)) ^ 2 ≤ (n : ℝ) ^ 3 * (p : ℝ) := by
        calc ((n : ℝ) * (1 - q)) ^ 2
            = (n : ℝ) ^ 2 * (1 - q) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * (p : ℝ)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact pow_le_pow_left₀ (sub_nonneg.mpr hq1) h1q 2
          _ = ((n : ℝ) * (p : ℝ)) * ((n : ℝ) ^ 3 * (p : ℝ)) := by ring
          _ ≤ 1 * ((n : ℝ) ^ 3 * (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hnp (by positivity)
          _ = (n : ℝ) ^ 3 * (p : ℝ) := one_mul _
      rw [hsum, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      exact hsq
    · have hsum_abs : |∑ i ∈ Finset.range n, (f i ω - q)| ≤ (n : ℝ) := by
        calc |∑ i ∈ Finset.range n, (f i ω - q)|
            ≤ ∑ i ∈ Finset.range n, |f i ω - q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [hf_ind i hi ω]
              split_ifs <;>
                exact (abs_sub_le_of_le_of_le (by norm_num) (by norm_num) hq0 hq1).trans_eq
                  (by ring)
          _ = (n : ℝ) := by simp
      have hsq : (∑ i ∈ Finset.range n, (f i ω - q)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
      rw [Set.indicator_of_mem hω]
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 * (p : ℝ) by positivity]
  have hLHS_int : Integrable
      (fun ω ↦ (∑ i ∈ Finset.range n, (f i ω - q)) ^ 2) P := by
    have hm : Measurable (fun ω ↦ (∑ i ∈ Finset.range n, (f i ω - q)) ^ 2) :=
      ((Finset.measurable_sum _ fun i hi ↦ (hf_meas i hi).sub measurable_const)).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |∑ i ∈ Finset.range n, (f i ω - q)|
        ≤ ∑ i ∈ Finset.range n, |f i ω - q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          rw [hf_ind i hi ω]
          split_ifs <;>
            exact (abs_sub_le_of_le_of_le (by norm_num) (by norm_num) hq0 hq1).trans_eq (by ring)
      _ = (n : ℝ) := by simp
  have hRHS_int : Integrable
      (fun ω ↦ (n : ℝ) ^ 3 * (p : ℝ) + E_allᶜ.indicator (fun _ ↦ (n : ℝ) ^ 2) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hE_meas.compl)
  calc ∫ ω, (∑ i ∈ Finset.range n, (f i ω - q)) ^ 2 ∂P
      ≤ ∫ ω, ((n : ℝ) ^ 3 * (p : ℝ) + E_allᶜ.indicator (fun _ ↦ (n : ℝ) ^ 2) ω) ∂P :=
        integral_mono hLHS_int hRHS_int h_ptwise
    _ = (n : ℝ) ^ 3 * (p : ℝ) + P.real E_allᶜ * (n : ℝ) ^ 2 := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas.compl),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas.compl,
          smul_eq_mul]
    _ ≤ (n : ℝ) ^ 3 * (p : ℝ) + (2 * (n : ℝ) * (p : ℝ)) * (n : ℝ) ^ 2 := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have hc : E_allᶜ = {ω : ℤ → Bool | ∃ k ∈ S_all, ω k = true} := by
          ext ω
          change ¬ (∀ k ∈ S_all, ω k = false) ↔ ∃ k ∈ S_all, ω k = true
          push Not
          exact exists_congr fun k ↦ and_congr_right fun _ ↦ by cases ω k <;> simp
        rw [hc, twoSidedBernoulliMeasure_real_exists_true]
        calc 1 - (1 - (p : ℝ)) ^ S_all.card
            ≤ (S_all.card : ℝ) * (p : ℝ) := one_sub_pow_le_mul p.coe_nonneg hp1 S_all.card
          _ ≤ (2 * (n : ℝ)) * (p : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ p.coe_nonneg
              exact_mod_cast hcard
    _ = 3 * (n : ℝ) ^ 3 * (p : ℝ) := by ring

lemma clipRamp_windowSum_indicator {m : ℕ} (_hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (ω : ℤ → Bool) (t : ℤ) :
    |clipRamp δ (windowSum m δ ω t) - 1| =
      if ∀ j ∈ Finset.range m, ω (t - (j : ℤ)) = false then (1 : ℝ) else 0 := by
  by_cases h : ∀ j ∈ Finset.range m, ω (t - (j : ℤ)) = false
  · have hsum : windowSum m δ ω t = 0 := by
      rw [windowSum_def, Finset.sum_eq_zero (fun j hj ↦ by simp [h j hj]), mul_zero]
    rw [hsum, clipRamp_zero, zero_sub, abs_neg, abs_one]
    split_ifs; rfl
  · have hge : δ ≤ windowSum m δ ω t := by
      push Not at h
      obtain ⟨j₀, hj₀, htrue⟩ := h
      have hj₀_t : ω (t - (j₀ : ℤ)) = true := Bool.eq_true_of_not_eq_false htrue
      rw [windowSum_def]
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * ∑ j ∈ Finset.range m, if ω (t - (j : ℤ)) then (1 : ℝ) else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            exact (Finset.single_le_sum (fun j _ ↦ by split_ifs <;> norm_num) hj₀).trans_eq'
              (by simp [hj₀_t])
    rw [clipRamp_eq_one_of_le hδ hge, sub_self, abs_zero]
    split_ifs; rfl

lemma clipRamp_dyadicWindowSum_indicator {m : ℕ} (_hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (ω : ℤ → Bool) (t : ℤ) :
    |clipRamp (δ * (2 : ℝ)⁻¹ ^ m) (dyadicWindowSum m δ ω t) - 1| =
      if ∀ j ∈ Finset.range m, ω (t - (j : ℤ)) = false then (1 : ℝ) else 0 := by
  have hτ : 0 < δ * (2 : ℝ)⁻¹ ^ m := by positivity
  by_cases h : ∀ j ∈ Finset.range m, ω (t - (j : ℤ)) = false
  · have hsum : dyadicWindowSum m δ ω t = 0 := by
      rw [dyadicWindowSum_def, Finset.sum_eq_zero (fun j hj ↦ by simp [h j hj]), mul_zero]
    rw [hsum, clipRamp_zero, zero_sub, abs_neg, abs_one]
    split_ifs; rfl
  · have hge : δ * (2 : ℝ)⁻¹ ^ m ≤ dyadicWindowSum m δ ω t := by
      push Not at h
      obtain ⟨j₀, hj₀, htrue⟩ := h
      have hj₀_t : ω (t - (j₀ : ℤ)) = true := Bool.eq_true_of_not_eq_false htrue
      have hj₀_le : j₀ + 1 ≤ m := Finset.mem_range.mp hj₀
      rw [dyadicWindowSum_def]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      calc (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (j₀ + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hj₀_le
        _ ≤ ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1) *
              if ω (t - (j : ℤ)) then (1 : ℝ) else 0 := by
            exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (by positivity)
              (by split_ifs <;> norm_num)) hj₀).trans_eq' (by simp [hj₀_t])
    rw [clipRamp_eq_one_of_le hτ hge, sub_self, abs_zero]
    split_ifs; rfl

theorem populationRisk_windowProcess_clipRamp (p : ℝ≥0) (hp : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ t ω, (windowProcess m δ 1 t ω).1 ∈ Set.Icc (0 : ℝ) 1) :
    populationRisk (windowProcess m δ 1) (twoSidedBernoulliMeasure p hp)
        (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampBCF δ) hX = (1 - (p : ℝ)) ^ m :=
  populationRisk_clipRamp_of_indicator p hp m (windowProcess m δ 1) hX (clipRampBCF δ)
    (fun _ ↦ by simp only [windowProcess_apply])
    (fun ω ↦ by
      simp only [clipRampBCF_apply, windowProcess_apply]
      exact clipRamp_windowSum_indicator hm hδ ω 0)

theorem variance_windowProcess_clipRamp_le (p : ℝ≥0) (hp : p ≤ 1) {n : ℕ}
    (hnp : (n : ℝ) * (p : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ ω, (∑ i ∈ Finset.range n,
          (|clipRamp δ (windowSum n δ ω (i + 1 : ℤ)) - 1| - (1 - (p : ℝ)) ^ n)) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤
      3 * (n : ℝ) ^ 3 * (p : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  refine variance_clipRamp_le_of_indicator p hp n hnp
    (fun i ω ↦ |clipRamp δ (windowSum n δ ω (i + 1 : ℤ)) - 1|)
    (fun i _ ↦ continuous_abs.measurable.comp
      (((continuous_clipRamp δ).measurable.comp
        (measurable_windowSum n δ (i + 1 : ℤ))).sub measurable_const))
    (fun i _ ω ↦ clipRamp_windowSum_indicator hn1 hδ ω (i + 1 : ℤ))

theorem populationRisk_dyadicWindowProcess_clipRamp (p : ℝ≥0) (hp : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ t ω, (dyadicWindowProcess m δ 1 t ω).1 ∈ Set.Icc (0 : ℝ) 1) :
    populationRisk (dyadicWindowProcess m δ 1) (twoSidedBernoulliMeasure p hp)
        (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampBCF (δ * (2 : ℝ)⁻¹ ^ m)) hX = (1 - (p : ℝ)) ^ m :=
  populationRisk_clipRamp_of_indicator p hp m (dyadicWindowProcess m δ 1) hX
    (clipRampBCF (δ * (2 : ℝ)⁻¹ ^ m)) (fun _ ↦ by simp only [dyadicWindowProcess_apply])
    (fun ω ↦ by
      simp only [clipRampBCF_apply, dyadicWindowProcess_apply]
      exact clipRamp_dyadicWindowSum_indicator hm hδ ω 0)

theorem populationRisk_dyadicWindowProcessEuc_clipRamp (p : ℝ≥0) (hp : p ≤ 1) {m : ℕ}
    (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ t ω, (dyadicWindowProcessEuc m δ 1 t ω).1 ∈ unitIntervalEuc) :
    populationRisk (dyadicWindowProcessEuc m δ 1) (twoSidedBernoulliMeasure p hp)
        (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m)) hX =
      (1 - (p : ℝ)) ^ m :=
  populationRisk_clipRamp_of_indicator p hp m (dyadicWindowProcessEuc m δ 1) hX
    (clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m)) (fun _ ↦ by simp only [dyadicWindowProcessEuc_apply_snd])
    (fun ω ↦ by
      simp only [clipRampEucBCF_apply, dyadicWindowProcessEuc_apply_fst_zero]
      exact clipRamp_dyadicWindowSum_indicator hm hδ ω 0)

theorem variance_dyadicWindowProcess_clipRamp_le (p : ℝ≥0) (hp : p ≤ 1) {n : ℕ}
    (hnp : (n : ℝ) * (p : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ ω, (∑ i ∈ Finset.range n,
          (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| -
            (1 - (p : ℝ)) ^ n)) ^ 2 ∂(twoSidedBernoulliMeasure p hp) ≤
      3 * (n : ℝ) ^ 3 * (p : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  refine variance_clipRamp_le_of_indicator p hp n hnp
    (fun i ω ↦ |clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1|)
    (fun i _ ↦ continuous_abs.measurable.comp
      (((continuous_clipRamp _).measurable.comp
        (measurable_dyadicWindowSum n δ (i + 1 : ℤ))).sub measurable_const))
    (fun i _ ω ↦ clipRamp_dyadicWindowSum_indicator hn1 hδ ω (i + 1 : ℤ))

theorem clipRamp_dyadicWindowSum_eq_one_of_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ω : ℤ → Bool} (hω : ω 1 = true) {i : ℕ} (hi : i < n) :
    clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) = 1 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hi
  have hind := clipRamp_dyadicWindowSum_indicator hn1 hδ ω (i + 1 : ℤ)
  have hnot : ¬ ∀ j ∈ Finset.range n, ω ((i + 1 : ℤ) - (j : ℤ)) = false := fun h ↦ by
    have := h i (Finset.mem_range.mpr hi)
    rw [show (i + 1 : ℤ) - (i : ℤ) = 1 by ring, hω] at this
    cases this
  simp only [hnot, ↓reduceIte] at hind
  rw [abs_eq_zero] at hind
  linarith

theorem clipRamp_windowSum_eq_one_of_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ω : ℤ → Bool} (hω : ω 1 = true) {i : ℕ} (hi : i < n) :
    clipRamp δ (windowSum n δ ω (i + 1 : ℤ)) = 1 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hi
  have hind := clipRamp_windowSum_indicator hn1 hδ ω (i + 1 : ℤ)
  have hnot : ¬ ∀ j ∈ Finset.range n, ω ((i + 1 : ℤ) - (j : ℤ)) = false := fun h ↦ by
    have := h i (Finset.mem_range.mpr hi)
    rw [show (i + 1 : ℤ) - (i : ℤ) = 1 by ring, hω] at this
    cases this
  simp only [hnot, ↓reduceIte] at hind
  rw [abs_eq_zero] at hind
  linarith

theorem variance_dyadicWindowProcess_clipRamp_ge (p : ℝ≥0) (hp : p ≤ 1) {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) :
    (p : ℝ) * (n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * n) ≤
      ∫ ω, (∑ i ∈ Finset.range n,
        (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| -
          (1 - (p : ℝ)) ^ n)) ^ 2 ∂(twoSidedBernoulliMeasure p hp) := by
  let P := twoSidedBernoulliMeasure p hp
  let q : ℝ := (1 - (p : ℝ)) ^ n
  let E : Set (ℤ → Bool) := (fun ω : ℤ → Bool ↦ ω 1) ⁻¹' {true}
  have hE_meas : MeasurableSet E := (measurable_pi_apply 1) (measurableSet_singleton true)
  have hf_meas : ∀ i : ℕ,
      Measurable (fun ω ↦ |clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1|) :=
    fun i ↦ continuous_abs.measurable.comp
      (((continuous_clipRamp _).measurable.comp
        (measurable_dyadicWindowSum n δ (i + 1 : ℤ))).sub measurable_const)
  have hLHS_int : Integrable
      (fun ω ↦ (∑ i ∈ Finset.range n,
        (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)) ^ 2) P := by
    have hm : Measurable (fun ω ↦ (∑ i ∈ Finset.range n,
        (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)) ^ 2) :=
      (Finset.measurable_sum _ fun i _ ↦ (hf_meas i).sub measurable_const).pow_const 2
    have hq0 : 0 ≤ q := pow_nonneg (sub_nonneg.mpr (NNReal.coe_le_one.mpr hp)) n
    have hq1 : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (NNReal.coe_le_one.mpr hp))
      (sub_le_self _ p.coe_nonneg)
    refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |∑ i ∈ Finset.range n,
            (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)|
        ≤ ∑ i ∈ Finset.range n,
            |(|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hc := clipRamp_mem_Icc (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ))
          have ha0 : 0 ≤ |clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| :=
            abs_nonneg _
          have ha1 : |clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
          exact (abs_sub_le_of_le_of_le ha0 ha1 hq0 hq1).trans_eq (by ring)
      _ = (n : ℝ) := by simp
  have h_ptwise : ∀ ω, E.indicator (fun _ ↦ (n : ℝ) ^ 2 * q ^ 2) ω ≤
      (∑ i ∈ Finset.range n,
        (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · have hω1 : ω 1 = true := hω
      have hsum : ∑ i ∈ Finset.range n,
          (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q) =
          -(n : ℝ) * q := by
        calc ∑ i ∈ Finset.range n,
              (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)
            = ∑ i ∈ Finset.range n, (-q) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [clipRamp_dyadicWindowSum_eq_one_of_one hδ hω1 (Finset.mem_range.mp hi)]
              simp
          _ = -(n : ℝ) * q := by simp
      rw [Set.indicator_of_mem hω, hsum]
      nlinarith
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hP_E : P.real E = (p : ℝ) := by
    have hE_eq : E = {ω : ℤ → Bool | ∀ j ∈ ({1} : Finset ℤ), ω j = true} := by
      ext ω; simp [E]
    rw [hE_eq, twoSidedBernoulliMeasure_real_forall_true, Finset.card_singleton, pow_one]
  calc (p : ℝ) * (n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * n)
      = P.real E * ((n : ℝ) ^ 2 * q ^ 2) := by
        rw [hP_E, show q ^ 2 = (1 - (p : ℝ)) ^ (2 * n) by dsimp only [q]; rw [← pow_mul]; ring_nf]
        ring
    _ = ∫ ω, E.indicator (fun _ ↦ (n : ℝ) ^ 2 * q ^ 2) ω ∂P := by
        rw [integral_indicator_const _ hE_meas, smul_eq_mul]
    _ ≤ ∫ ω, (∑ i ∈ Finset.range n,
          (|clipRamp (δ * (2 : ℝ)⁻¹ ^ n) (dyadicWindowSum n δ ω (i + 1 : ℤ)) - 1| - q)) ^ 2 ∂P :=
        integral_mono ((integrable_const _).indicator hE_meas) hLHS_int h_ptwise

end HypothesisSpaceRiskAndVariance

end Papers.arxiv_2210_00088
