module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v1), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Papers.arxiv_2202_12394.BasicConcepts
import Papers.arxiv_2202_12394.OctagonProcedure
import Papers.arxiv_2202_12394.IterativeConstructionBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 6: Ternary 12-Gon Procedure (`gauss.tex` lines 334–351, Fig. 2)

Formalizes Section 6 (*A similar ternary procedure*, `gauss.tex` lines 334–351, Fig. 2) of
Dmitri Martila and Stefan Groote, *Evaluation of the Gauss integral* (`arXiv:2202.12394v1`,
*Stats* 2022, 5(2), 538–545), under standard Lean axioms:

- Exact ternary partition boundaries (`partitionKMax_three_two`, `partitionKMax_three_three`,
  `ternaryUpperK_last`), verification that $(1.02335, 1.05674, 1.28633)$ belong to the ternary
  intervals (`ternary_params_mem_intervals`), and ternary rotation angle recurrence
  (`ternaryRotationAngle_one`, `ternaryRotationAngle_two`, `ternaryRotationAngle_succ`).
- Ternary inclusion-exclusion identity $A_3(t) + A_2(t) + A_1(t) = 3 P^2(t)$
  (`ternaryOuter12GonProb_add_ternaryMid12GonProb_add_ternaryInner12GonProb`), disk inclusions, and
  strict integral inequalities.
- Unconditional canonical ternary 12-gon effective width representation
  `gaussProb_eq_gaussApprox3_ternary` and strict interval bounds `ternaryWidths_bounds`.
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set
open scoped Real NNReal

/-! ### Section 6: Ternary partition boundaries and rotation angles -/

/-- Exact value $k_2^{\max}(3) = \frac{1}{\cos(\pi / 6)} = \frac{2}{\sqrt{3}}$ (`gauss.tex`
Eq. (28)). -/
theorem partitionKMax_three_two : partitionKMax 3 2 = 2 / Real.sqrt 3 := by
  rw [partitionKMax_def]
  have hangle : Real.pi * (2 : ℕ) / (4 * (3 : ℕ)) = Real.pi / 6 := by push_cast; ring
  rw [hangle, Real.cos_pi_div_six, inv_div]

/-- Exact value $k_3^{\max}(3) = \frac{1}{\cos(\pi / 4)} = \sqrt{2}$ (`gauss.tex` Eq. (28)). -/
theorem partitionKMax_three_three : partitionKMax 3 3 = Real.sqrt 2 :=
  partitionKMax_self (by decide)

private theorem cos_pi_div_twelve_sq :
    Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  have hangle : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  rw [Real.cos_sq, hangle, Real.cos_pi_div_six]; ring

private theorem sqrt_three_bounds : (1.73 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.74 := by
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Verification that $(1.02335, 1.05674, 1.28633)$ lie in the ternary 12-angle intervals
(`gauss.tex` Eq. (28), lines 342–346). -/
theorem ternary_params_mem_intervals :
    (1 : ℝ) ≤ 1.02335 ∧ 1.02335 ≤ partitionKMax 3 1 ∧
      partitionKMax 3 1 ≤ 1.05674 ∧ 1.05674 ≤ partitionKMax 3 2 ∧
      partitionKMax 3 2 ≤ 1.28633 ∧ 1.28633 ≤ partitionKMax 3 3 := by
  obtain ⟨hsqrt3_lo, hsqrt3_hi⟩ := sqrt_three_bounds
  have hangle1 : Real.pi * (1 : ℕ) / (4 * (3 : ℕ)) = Real.pi / 12 := by push_cast; ring
  have hcos12_pos : 0 < Real.cos (Real.pi / 12) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  have hk1_pos : 0 < partitionKMax 3 1 := by
    rw [partitionKMax_def, hangle1]; exact inv_pos.mpr hcos12_pos
  have hk1_sq : (partitionKMax 3 1) ^ 2 = 4 / (2 + Real.sqrt 3) := by
    rw [partitionKMax_def, hangle1, inv_pow, cos_pi_div_twelve_sq, inv_div]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.02335),
      ← abs_of_nonneg hk1_pos.le, ← sq_le_sq, hk1_sq, le_div_iff₀ (by linarith)]; nlinarith
  · rw [← abs_of_nonneg hk1_pos.le,
      ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.05674), ← sq_le_sq, hk1_sq,
      div_le_iff₀ (by linarith)]; nlinarith
  · rw [partitionKMax_three_two, le_div_iff₀ (by linarith)]; nlinarith
  · rw [partitionKMax_three_two, div_le_iff₀ (by linarith)]; nlinarith
  · rw [partitionKMax_three_three, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- At step $p = 1$, the ternary rotation angle is $\alpha_1 = \pi / 6$ (`gauss.tex` line 339). -/
@[simp]
theorem ternaryRotationAngle_one : ternaryRotationAngle 1 = Real.pi / 6 := by
  rw [ternaryRotationAngle_def]; ring

/-- At step $p = 2$, the ternary rotation angle is $\alpha_2 = \pi / 18$ (`gauss.tex` line 348). -/
@[simp]
theorem ternaryRotationAngle_two : ternaryRotationAngle 2 = Real.pi / 18 := by
  rw [ternaryRotationAngle_def]; ring

/-- Each ternary iteration step divides the rotation angle by $3$ (`gauss.tex` line 348). -/
theorem ternaryRotationAngle_succ (p : ℕ) :
    ternaryRotationAngle (p + 1) = ternaryRotationAngle p / 3 := by
  rw [ternaryRotationAngle_def, ternaryRotationAngle_def, pow_succ]; ring

/-- For the ternary partition $N = 3^p$, the last upper boundary parameter is $\sqrt{2}$. -/
@[simp]
theorem ternaryUpperK_last (p : ℕ) : ternaryUpperK p (3 ^ p) = Real.sqrt 2 := by
  rw [ternaryUpperK_def]; exact partitionKMax_self (by positivity)

/-! ### Ternary 12-gon inclusion-exclusion and symmetries (Fig. 2) -/

private theorem measurableSet_ternaryInner12Gon (t : ℝ) :
    MeasurableSet (ternaryInner12Gon t) := by
  rw [ternaryInner12Gon_def]
  exact ((measurableSet_integrationSquare t).inter
    (measurableSet_rotatedSquare (Real.pi / 6) t)).inter
      (measurableSet_rotatedSquare (Real.pi / 3) t)

private theorem measurableSet_ternaryMid12Gon (t : ℝ) :
    MeasurableSet (ternaryMid12Gon t) := by
  rw [ternaryMid12Gon_def]
  exact (((measurableSet_integrationSquare t).inter
      (measurableSet_rotatedSquare (Real.pi / 6) t)).union
    ((measurableSet_rotatedSquare (Real.pi / 6) t).inter
      (measurableSet_rotatedSquare (Real.pi / 3) t))).union
    ((measurableSet_rotatedSquare (Real.pi / 3) t).inter (measurableSet_integrationSquare t))

private theorem measurableSet_ternaryOuter12Gon (t : ℝ) :
    MeasurableSet (ternaryOuter12Gon t) := by
  rw [ternaryOuter12Gon_def]
  exact ((measurableSet_integrationSquare t).union
    (measurableSet_rotatedSquare (Real.pi / 6) t)).union
      (measurableSet_rotatedSquare (Real.pi / 3) t)

/-- Ternary inclusion-exclusion identity $A_3(t) + A_2(t) + A_1(t) = 3 P^2(t)$ (`gauss.tex`
Section 6, Fig. 2). -/
theorem ternaryOuter12GonProb_add_ternaryMid12GonProb_add_ternaryInner12GonProb {t : ℝ}
    (ht : 0 ≤ t) :
    ternaryOuter12GonProb t + ternaryMid12GonProb t + ternaryInner12GonProb t =
      3 * gaussProb t ^ 2 := by
  set S₀ := integrationSquare t
  set S₁ := rotatedSquare (Real.pi / 6) t
  set S₂ := rotatedSquare (Real.pi / 3) t
  have hind :
      (fun p ↦ (ternaryOuter12Gon t).indicator gaussDensity2D p +
          (ternaryMid12Gon t).indicator gaussDensity2D p +
          (ternaryInner12Gon t).indicator gaussDensity2D p) =
        (fun p ↦ S₀.indicator gaussDensity2D p + S₁.indicator gaussDensity2D p +
          S₂.indicator gaussDensity2D p) := by
    ext p
    rw [ternaryOuter12Gon_def, ternaryMid12Gon_def, ternaryInner12Gon_def]
    change (S₀ ∪ S₁ ∪ S₂).indicator gaussDensity2D p +
        ((S₀ ∩ S₁) ∪ (S₁ ∩ S₂) ∪ (S₂ ∩ S₀)).indicator gaussDensity2D p +
        (S₀ ∩ S₁ ∩ S₂).indicator gaussDensity2D p =
      S₀.indicator gaussDensity2D p + S₁.indicator gaussDensity2D p + S₂.indicator gaussDensity2D p
    by_cases h0 : p ∈ S₀ <;> by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;>
      simp [h0, h1, h2]
  have hI₀ : Integrable (S₀.indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_integrationSquare t)
  have hI₁ : Integrable (S₁.indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_rotatedSquare (Real.pi / 6) t)
  have hI₂ : Integrable (S₂.indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_rotatedSquare (Real.pi / 3) t)
  have hIT₃ : Integrable ((ternaryOuter12Gon t).indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_ternaryOuter12Gon t)
  have hIT₂ : Integrable ((ternaryMid12Gon t).indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_ternaryMid12Gon t)
  have hIT₁ : Integrable ((ternaryInner12Gon t).indicator gaussDensity2D) :=
    integrable_gaussDensity2D.indicator (measurableSet_ternaryInner12Gon t)
  have hIT₃₂ : Integrable (fun p ↦
      (ternaryOuter12Gon t).indicator gaussDensity2D p +
        (ternaryMid12Gon t).indicator gaussDensity2D p) := hIT₃.add hIT₂
  have hI₀₁ : Integrable (fun p ↦
      S₀.indicator gaussDensity2D p + S₁.indicator gaussDensity2D p) := hI₀.add hI₁
  have hint_eq := congr_arg (fun f : (ℝ × ℝ) → ℝ ↦ ∫ p, f p) hind
  rw [integral_add hIT₃₂ hIT₁, integral_add hIT₃ hIT₂,
    integral_add hI₀₁ hI₂, integral_add hI₀ hI₁,
    integral_indicator (measurableSet_ternaryOuter12Gon t),
    integral_indicator (measurableSet_ternaryMid12Gon t),
    integral_indicator (measurableSet_ternaryInner12Gon t),
    integral_indicator (measurableSet_integrationSquare t),
    integral_indicator (measurableSet_rotatedSquare (Real.pi / 6) t),
    integral_indicator (measurableSet_rotatedSquare (Real.pi / 3) t)] at hint_eq
  rw [ternaryOuter12GonProb_def, ternaryMid12GonProb_def, ternaryInner12GonProb_def, hint_eq,
    setIntegral_integrationSquare_gaussDensity2D ht,
    setIntegral_rotatedSquare_gaussDensity2D (Real.pi / 6) ht,
    setIntegral_rotatedSquare_gaussDensity2D (Real.pi / 3) ht]
  ring

private theorem gaussProb_sq_eq_gaussApprox3_sq_of_ternary12Gon {k₁ k₂ k₃ t : ℝ} (ht : 0 ≤ t)
    (hA₁ : ternaryInner12GonProb t = 1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2))
    (hA₂ : ternaryMid12GonProb t = 1 - Real.exp (-k₂ ^ 2 * t ^ 2 / 2))
    (hA₃ : ternaryOuter12GonProb t = 1 - Real.exp (-k₃ ^ 2 * t ^ 2 / 2)) :
    gaussProb t ^ 2 = gaussApprox3 k₁ k₂ k₃ t ^ 2 := by
  have hsum := ternaryOuter12GonProb_add_ternaryMid12GonProb_add_ternaryInner12GonProb ht
  have hnonneg :
      0 ≤ 1 - (1 / 3 : ℝ) * (Real.exp (-k₁ ^ 2 * t ^ 2 / 2) +
        Real.exp (-k₂ ^ 2 * t ^ 2 / 2) + Real.exp (-k₃ ^ 2 * t ^ 2 / 2)) := by
    linarith [sq_nonneg (gaussProb t)]
  rw [gaussApprox3_def, Real.sq_sqrt hnonneg]
  linarith

private theorem mem_integrationSquare_planarRotate_neg_pi_div_two {t : ℝ} {p : ℝ × ℝ} :
    planarRotate (-(Real.pi / 2)) p ∈ integrationSquare t ↔ p ∈ integrationSquare t := by
  have hrot : planarRotate (-(Real.pi / 2)) p = (p.2, -p.1) := by
    ext <;> simp [planarRotate_def]
  rw [hrot, mem_integrationSquare_iff, mem_integrationSquare_iff]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private theorem rotatedSquare_add_pi_div_two (θ t : ℝ) :
    rotatedSquare (θ + Real.pi / 2) t = rotatedSquare θ t := by
  ext p
  rw [rotatedSquare_def, rotatedSquare_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    show -(θ + Real.pi / 2) = -(Real.pi / 2) + -θ by ring, planarRotate_add]
  exact mem_integrationSquare_planarRotate_neg_pi_div_two

private theorem rotatedSquare_sub_pi_div_two (θ t : ℝ) :
    rotatedSquare (θ - Real.pi / 2) t = rotatedSquare θ t := by
  have h := rotatedSquare_add_pi_div_two (θ - Real.pi / 2) t
  rw [sub_add_cancel] at h
  exact h.symm

private def reflectY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private theorem planarRotate_reflectY (θ : ℝ) (p : ℝ × ℝ) :
    planarRotate (-θ) (reflectY p) = reflectY (planarRotate θ p) := by
  ext <;> simp [planarRotate_def, reflectY, Real.cos_neg, Real.sin_neg]; ring

private theorem mem_integrationSquare_reflectY {t : ℝ} {p : ℝ × ℝ} :
    reflectY p ∈ integrationSquare t ↔ p ∈ integrationSquare t := by
  simp only [reflectY, mem_integrationSquare_iff]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

private theorem mem_rotatedSquare_reflectY {θ t : ℝ} {p : ℝ × ℝ} :
    reflectY p ∈ rotatedSquare θ t ↔ p ∈ rotatedSquare (-θ) t := by
  simp only [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_reflectY,
    mem_integrationSquare_reflectY, neg_neg]

private theorem ternary12Gon_reflectY_iff (t : ℝ) (p : ℝ × ℝ) :
    (reflectY p ∈ ternaryInner12Gon t ↔ p ∈ ternaryInner12Gon t) ∧
      (reflectY p ∈ ternaryMid12Gon t ↔ p ∈ ternaryMid12Gon t) ∧
      (reflectY p ∈ ternaryOuter12Gon t ↔ p ∈ ternaryOuter12Gon t) := by
  have h1 : reflectY p ∈ rotatedSquare (Real.pi / 6) t ↔ p ∈ rotatedSquare (Real.pi / 3) t := by
    rw [mem_rotatedSquare_reflectY,
      show -(Real.pi / 6) = Real.pi / 3 - Real.pi / 2 by ring, rotatedSquare_sub_pi_div_two]
  have h2 : reflectY p ∈ rotatedSquare (Real.pi / 3) t ↔ p ∈ rotatedSquare (Real.pi / 6) t := by
    rw [mem_rotatedSquare_reflectY,
      show -(Real.pi / 3) = Real.pi / 6 - Real.pi / 2 by ring, rotatedSquare_sub_pi_div_two]
  have h0 : reflectY p ∈ integrationSquare t ↔ p ∈ integrationSquare t :=
    mem_integrationSquare_reflectY
  refine ⟨?_, ?_, ?_⟩
  · simp only [ternaryInner12Gon_def, Set.mem_inter_iff, h0, h1, h2]; tauto
  · simp only [ternaryMid12Gon_def, Set.mem_union, Set.mem_inter_iff, h0, h1, h2]; tauto
  · simp only [ternaryOuter12Gon_def, Set.mem_union, h0, h1, h2]; tauto

private theorem planarRotate_neg_pi_div_six_step (t : ℝ) (p : ℝ × ℝ) :
    (planarRotate (-(Real.pi / 6)) p ∈ ternaryInner12Gon t ↔ p ∈ ternaryInner12Gon t) ∧
      (planarRotate (-(Real.pi / 6)) p ∈ ternaryMid12Gon t ↔ p ∈ ternaryMid12Gon t) ∧
      (planarRotate (-(Real.pi / 6)) p ∈ ternaryOuter12Gon t ↔ p ∈ ternaryOuter12Gon t) := by
  have h0 : planarRotate (-(Real.pi / 6)) p ∈ integrationSquare t ↔
      p ∈ rotatedSquare (Real.pi / 6) t := by rw [rotatedSquare_def]; rfl
  have h1 : planarRotate (-(Real.pi / 6)) p ∈ rotatedSquare (Real.pi / 6) t ↔
      p ∈ rotatedSquare (Real.pi / 3) t := by
    simp only [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add,
      show -(Real.pi / 6) + -(Real.pi / 6) = -(Real.pi / 3) by ring]
  have h2 : planarRotate (-(Real.pi / 6)) p ∈ rotatedSquare (Real.pi / 3) t ↔
      p ∈ integrationSquare t := by
    simp only [rotatedSquare_def, Set.mem_ofPred_eq, ← planarRotate_add,
      show -(Real.pi / 3) + -(Real.pi / 6) = -(Real.pi / 2) by ring,
      mem_integrationSquare_planarRotate_neg_pi_div_two]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ternaryInner12Gon_def, Set.mem_inter_iff, h0, h1, h2]; tauto
  · simp only [ternaryMid12Gon_def, Set.mem_union, Set.mem_inter_iff, h0, h1, h2]; tauto
  · simp only [ternaryOuter12Gon_def, Set.mem_union, h0, h1, h2]; tauto

private theorem ternary12Gon_rotate_int_iff (t : ℝ) (m : ℤ) (p : ℝ × ℝ) :
    (planarRotate ((m : ℝ) * (Real.pi / 6)) p ∈ ternaryInner12Gon t ↔
        p ∈ ternaryInner12Gon t) ∧
      (planarRotate ((m : ℝ) * (Real.pi / 6)) p ∈ ternaryMid12Gon t ↔
        p ∈ ternaryMid12Gon t) ∧
      (planarRotate ((m : ℝ) * (Real.pi / 6)) p ∈ ternaryOuter12Gon t ↔
        p ∈ ternaryOuter12Gon t) := by
  have hpos : ∀ q : ℝ × ℝ,
      (planarRotate (Real.pi / 6) q ∈ ternaryInner12Gon t ↔ q ∈ ternaryInner12Gon t) ∧
        (planarRotate (Real.pi / 6) q ∈ ternaryMid12Gon t ↔ q ∈ ternaryMid12Gon t) ∧
        (planarRotate (Real.pi / 6) q ∈ ternaryOuter12Gon t ↔ q ∈ ternaryOuter12Gon t) := by
    intro q
    have hs := planarRotate_neg_pi_div_six_step t (planarRotate (Real.pi / 6) q)
    rw [planarRotate_neg_planarRotate] at hs
    exact ⟨hs.1.symm, hs.2.1.symm, hs.2.2.symm⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : ((k + 1 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 6 + (k : ℝ) * (Real.pi / 6) := by
      push_cast; ring
    rw [hadd, planarRotate_add]
    have hs := hpos (planarRotate ((k : ℝ) * (Real.pi / 6)) p)
    exact ⟨hs.1.trans ih.1, hs.2.1.trans ih.2.1, hs.2.2.trans ih.2.2⟩
  | pred k ih =>
    have hsub : ((-k - 1 : ℤ) : ℝ) * (Real.pi / 6) =
        -(Real.pi / 6) + ((-k : ℤ) : ℝ) * (Real.pi / 6) := by
      push_cast; ring
    rw [hsub, planarRotate_add]
    have hs := planarRotate_neg_pi_div_six_step t (planarRotate ((-k : ℤ) * (Real.pi / 6)) p)
    exact ⟨hs.1.trans ih.1, hs.2.1.trans ih.2.1, hs.2.2.trans ih.2.2⟩

private theorem exists_sector_rep (p : ℝ × ℝ) (t : ℝ) :
    ∃ r δ : ℝ, 0 ≤ r ∧ r ^ 2 = p.1 ^ 2 + p.2 ^ 2 ∧ 0 ≤ δ ∧ δ ≤ Real.pi / 12 ∧
      (p ∈ ternaryInner12Gon t ↔ (r * Real.cos δ, r * Real.sin δ) ∈ ternaryInner12Gon t) ∧
      (p ∈ ternaryMid12Gon t ↔ (r * Real.cos δ, r * Real.sin δ) ∈ ternaryMid12Gon t) ∧
      (p ∈ ternaryOuter12Gon t ↔ (r * Real.cos δ, r * Real.sin δ) ∈ ternaryOuter12Gon t) := by
  obtain ⟨r, φ, hr_nn, hr_sq, rfl⟩ := exists_polar_rep p
  set s := Real.pi / 6
  have hs_pos : 0 < s := by positivity
  set m : ℤ := ⌊φ / s + 1 / 2⌋
  have hm_lo : (m : ℝ) ≤ φ / s + 1 / 2 := Int.floor_le _
  have hm_hi : φ / s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  set δ₀ := φ - (m : ℝ) * s
  have hδ_lo : -(Real.pi / 12) ≤ δ₀ := by
    have h1 : -(1 / 2 : ℝ) ≤ φ / s - (m : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne'] at h2
    linarith [show -(1 / 2 : ℝ) * s = -(Real.pi / 12) by dsimp [s]; ring]
  have hδ_hi : δ₀ ≤ Real.pi / 12 := by
    have h1 : φ / s - (m : ℝ) ≤ 1 / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne'] at h2
    linarith [show (1 / 2 : ℝ) * s = Real.pi / 12 by dsimp [s]; ring]
  have hrot_eq : planarRotate ((-m : ℤ) * (Real.pi / 6)) (r * Real.cos φ, r * Real.sin φ) =
      (r * Real.cos δ₀, r * Real.sin δ₀) := by
    rw [planarRotate_polar]
    have harg : φ + ((-m : ℤ) : ℝ) * (Real.pi / 6) = δ₀ := by
      dsimp only [δ₀, s]; push_cast; ring
    rw [harg]
  have hrot_iff := ternary12Gon_rotate_int_iff t (-m) (r * Real.cos φ, r * Real.sin φ)
  rw [hrot_eq] at hrot_iff
  by_cases hsign : 0 ≤ δ₀
  · exact ⟨r, δ₀, hr_nn, hr_sq, hsign, hδ_hi,
      hrot_iff.1.symm, hrot_iff.2.1.symm, hrot_iff.2.2.symm⟩
  · push Not at hsign
    have href := ternary12Gon_reflectY_iff t (r * Real.cos δ₀, r * Real.sin δ₀)
    have href_eq : reflectY (r * Real.cos δ₀, r * Real.sin δ₀) =
        (r * Real.cos (-δ₀), r * Real.sin (-δ₀)) := by
      simp [reflectY, Real.cos_neg, Real.sin_neg]
    rw [href_eq] at href
    exact ⟨r, -δ₀, hr_nn, hr_sq, by linarith, by linarith,
      hrot_iff.1.symm.trans href.1.symm, hrot_iff.2.1.symm.trans href.2.1.symm,
      hrot_iff.2.2.symm.trans href.2.2.symm⟩

private theorem mem_integrationSquare_of_polar_Icc {r α t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 4) :
    (r * Real.cos α, r * Real.sin α) ∈ integrationSquare t ↔ r * Real.cos α ≤ t := by
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hsin_le_cos : Real.sin α ≤ Real.cos α := by
    have h1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
      Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα1
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hα1
    linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcos_nn : 0 ≤ Real.cos α := hsin_nn.trans hsin_le_cos
  rw [mem_integrationSquare_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨by nlinarith, h⟩, ⟨by nlinarith, by nlinarith⟩⟩⟩

private theorem sector_squares_iff {r δ t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 12) :
    ((r * Real.cos δ, r * Real.sin δ) ∈ integrationSquare t ↔ r * Real.cos δ ≤ t) ∧
      ((r * Real.cos δ, r * Real.sin δ) ∈ rotatedSquare (Real.pi / 6) t ↔
        r * Real.cos (Real.pi / 6 - δ) ≤ t) ∧
      ((r * Real.cos δ, r * Real.sin δ) ∈ rotatedSquare (Real.pi / 3) t ↔
        r * Real.cos (Real.pi / 6 + δ) ≤ t) := by
  refine ⟨mem_integrationSquare_of_polar_Icc hr ht hδ0 (by linarith [Real.pi_pos]), ?_, ?_⟩
  · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_polar]
    have hrot : (r * Real.cos (δ + -(Real.pi / 6)), r * Real.sin (δ + -(Real.pi / 6))) =
        reflectY (r * Real.cos (Real.pi / 6 - δ), r * Real.sin (Real.pi / 6 - δ)) := by
      rw [show δ + -(Real.pi / 6) = -(Real.pi / 6 - δ) by ring, Real.cos_neg, Real.sin_neg]
      simp [reflectY]
    rw [hrot, mem_integrationSquare_reflectY]
    exact mem_integrationSquare_of_polar_Icc hr ht (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_polar]
    have hcos : Real.cos (δ + -(Real.pi / 3)) = Real.sin (Real.pi / 6 + δ) := by
      rw [show δ + -(Real.pi / 3) = -(Real.pi / 2 - (Real.pi / 6 + δ)) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsin : Real.sin (δ + -(Real.pi / 3)) = -Real.cos (Real.pi / 6 + δ) := by
      rw [show δ + -(Real.pi / 3) = -(Real.pi / 2 - (Real.pi / 6 + δ)) by ring,
        Real.sin_neg, Real.sin_pi_div_two_sub]
    have hmem_swap :
        (r * Real.sin (Real.pi / 6 + δ), r * -Real.cos (Real.pi / 6 + δ)) ∈ integrationSquare t ↔
          (r * Real.cos (Real.pi / 6 + δ), r * Real.sin (Real.pi / 6 + δ)) ∈
            integrationSquare t := by
      simp only [mem_integrationSquare_iff]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hcos, hsin, hmem_swap]
    exact mem_integrationSquare_of_polar_Icc hr ht (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])

private theorem cos_sector_chain {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 12) :
    Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / 6 + δ) ∧
      Real.cos (Real.pi / 6 + δ) ≤ Real.cos (Real.pi / 6) ∧
      Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 6 - δ) ∧
      Real.cos (Real.pi / 6 - δ) ≤ Real.cos (Real.pi / 12) ∧
      Real.cos (Real.pi / 12) ≤ Real.cos δ ∧ Real.cos δ ≤ 1 := by
  have hc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi / 4 → Real.cos b ≤ Real.cos a :=
    fun a b ha hab hb ↦ Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hab
  exact ⟨hc _ _ (by linarith [Real.pi_pos]) (by linarith) le_rfl,
    hc _ _ (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos]),
    hc _ _ (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos]),
    hc _ _ (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos]),
    hc _ _ hδ0 hδ1 (by linarith [Real.pi_pos]), Real.cos_le_one δ⟩

private theorem cos_pi_div_twelve_pos : 0 < Real.cos (Real.pi / 12) := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]

private theorem cos_pi_div_six_pos : 0 < Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]; positivity

private theorem r_sq_le_iff_r_le {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) : r ^ 2 ≤ R ^ 2 ↔ r ≤ R := by
  rw [sq_le_sq, abs_of_nonneg hr, abs_of_nonneg hR]

/-! ### Disk inclusions for the ternary 12-gon regions -/

/-- Inscribed disk $D(t) \subseteq \mathrm{ternaryInner12Gon}(t)$ (`gauss.tex` Eq. (28)). -/
theorem integrationDisk_subset_ternaryInner12Gon {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk t ⊆ ternaryInner12Gon t := by
  intro p hp
  obtain ⟨r, δ, hr, hr_sq, hδ0, hδ1, hI, _, _⟩ := exists_sector_rep p t
  rw [mem_integrationDisk_iff, ← hr_sq, r_sq_le_iff_r_le hr ht] at hp
  rw [hI, ternaryInner12Gon_def, Set.mem_inter_iff, Set.mem_inter_iff]
  obtain ⟨hs0, hs1, hs2⟩ := sector_squares_iff hr ht hδ0 hδ1
  obtain ⟨_, _, hc2, hc3, hc4, hcδ⟩ := cos_sector_chain hδ0 hδ1
  rw [hs0, hs1, hs2]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- Vertex disk $\mathrm{ternaryInner12Gon}(t) \subseteq D(t / \cos(\pi / 12))$ (`gauss.tex`
Eq. (28)). -/
theorem ternaryInner12Gon_subset_integrationDisk {t : ℝ} (ht : 0 ≤ t) :
    ternaryInner12Gon t ⊆ integrationDisk (t / Real.cos (Real.pi / 12)) := by
  intro p hp
  obtain ⟨r, δ, hr, hr_sq, hδ0, hδ1, hI, _, _⟩ := exists_sector_rep p t
  rw [hI, ternaryInner12Gon_def, Set.mem_inter_iff, Set.mem_inter_iff] at hp
  obtain ⟨hs0, _, _⟩ := sector_squares_iff hr ht hδ0 hδ1
  obtain ⟨_, _, _, _, hc12, _⟩ := cos_sector_chain hδ0 hδ1
  have hrcos : r * Real.cos δ ≤ t := hs0.mp hp.1.1
  have hr_le : r ≤ t / Real.cos (Real.pi / 12) :=
    (le_div_iff₀ cos_pi_div_twelve_pos).mpr (by nlinarith)
  rw [mem_integrationDisk_iff, ← hr_sq,
    r_sq_le_iff_r_le hr (div_nonneg ht cos_pi_div_twelve_pos.le)]
  exact hr_le

/-- Disk inclusion $D(t / \cos(\pi / 12)) \subseteq \mathrm{ternaryMid12Gon}(t)$ (`gauss.tex`
Eq. (28)). -/
theorem integrationDisk_subset_ternaryMid12Gon {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk (t / Real.cos (Real.pi / 12)) ⊆ ternaryMid12Gon t := by
  intro p hp
  obtain ⟨r, δ, hr, hr_sq, hδ0, hδ1, _, hM, _⟩ := exists_sector_rep p t
  rw [mem_integrationDisk_iff, ← hr_sq,
    r_sq_le_iff_r_le hr (div_nonneg ht cos_pi_div_twelve_pos.le),
    le_div_iff₀ cos_pi_div_twelve_pos] at hp
  rw [hM, ternaryMid12Gon_def, Set.mem_union, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
    Set.mem_inter_iff]
  obtain ⟨_, hs1, hs2⟩ := sector_squares_iff hr ht hδ0 hδ1
  obtain ⟨_, hc6, hc6d, hc12, _, _⟩ := cos_sector_chain hδ0 hδ1
  rw [hs1, hs2]
  left; right; exact ⟨by nlinarith, by nlinarith⟩

/-- Disk inclusion $\mathrm{ternaryMid12Gon}(t) \subseteq D(t / \cos(\pi / 6))$ (`gauss.tex`
Eq. (28)). -/
theorem ternaryMid12Gon_subset_integrationDisk {t : ℝ} (ht : 0 ≤ t) :
    ternaryMid12Gon t ⊆ integrationDisk (t / Real.cos (Real.pi / 6)) := by
  intro p hp
  obtain ⟨r, δ, hr, hr_sq, hδ0, hδ1, _, hM, _⟩ := exists_sector_rep p t
  rw [hM, ternaryMid12Gon_def, Set.mem_union, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
    Set.mem_inter_iff] at hp
  obtain ⟨hs0, hs1, hs2⟩ := sector_squares_iff hr ht hδ0 hδ1
  obtain ⟨_, hc6, hc6d, hc12, hcd, _⟩ := cos_sector_chain hδ0 hδ1
  rw [hs0, hs1, hs2] at hp
  have hr_cos6d : r * Real.cos (Real.pi / 6 - δ) ≤ t := by
    rcases hp with (⟨_, h1⟩ | ⟨h1, _⟩) | ⟨_, h0⟩
    · exact h1
    · exact h1
    · nlinarith
  have hr_le : r ≤ t / Real.cos (Real.pi / 6) :=
    (le_div_iff₀ cos_pi_div_six_pos).mpr (by nlinarith)
  rw [mem_integrationDisk_iff, ← hr_sq, r_sq_le_iff_r_le hr (div_nonneg ht cos_pi_div_six_pos.le)]
  exact hr_le

/-- Disk inclusion $D(t / \cos(\pi / 6)) \subseteq \mathrm{ternaryOuter12Gon}(t)$ (`gauss.tex`
Eq. (28)). -/
theorem integrationDisk_subset_ternaryOuter12Gon {t : ℝ} (ht : 0 ≤ t) :
    integrationDisk (t / Real.cos (Real.pi / 6)) ⊆ ternaryOuter12Gon t := by
  intro p hp
  obtain ⟨r, δ, hr, hr_sq, hδ0, hδ1, _, _, hO⟩ := exists_sector_rep p t
  rw [mem_integrationDisk_iff, ← hr_sq,
    r_sq_le_iff_r_le hr (div_nonneg ht cos_pi_div_six_pos.le), le_div_iff₀ cos_pi_div_six_pos] at hp
  rw [hO, ternaryOuter12Gon_def, Set.mem_union, Set.mem_union]
  obtain ⟨_, _, hs2⟩ := sector_squares_iff hr ht hδ0 hδ1
  obtain ⟨_, hc6, _, _, _, _⟩ := cos_sector_chain hδ0 hδ1
  rw [hs2]; right; nlinarith

/-- Circumscribed disk inclusion $\mathrm{ternaryOuter12Gon}(t) \subseteq D(\sqrt{2}\,t)$
(`gauss.tex` Eq. (28)). -/
theorem ternaryOuter12Gon_subset_integrationDisk_sqrt_two (t : ℝ) :
    ternaryOuter12Gon t ⊆ integrationDisk (Real.sqrt 2 * t) := by
  intro p hp
  rw [ternaryOuter12Gon_def, Set.mem_union, Set.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · exact integrationSquare_subset_integrationDisk_sqrt_two t hp
  · rw [rotatedSquare_def, Set.mem_ofPred_eq] at hp
    have hq := integrationSquare_subset_integrationDisk_sqrt_two t hp
    rw [mem_integrationDisk_iff, planarRotate_sq_add_sq] at hq
    exact mem_integrationDisk_iff.mpr hq
  · rw [rotatedSquare_def, Set.mem_ofPred_eq] at hp
    have hq := integrationSquare_subset_integrationDisk_sqrt_two t hp
    rw [mem_integrationDisk_iff, planarRotate_sq_add_sq] at hq
    exact mem_integrationDisk_iff.mpr hq

/-! ### Strict ternary integral bounds and unconditional canonical widths -/

private theorem planarRotate_neg_pi_div_six_apply (p : ℝ × ℝ) :
    planarRotate (-(Real.pi / 6)) p =
      ((Real.sqrt 3 / 2) * p.1 + (1 / 2 : ℝ) * p.2,
        -(1 / 2 : ℝ) * p.1 + (Real.sqrt 3 / 2) * p.2) := by
  ext <;> simp only [planarRotate_def, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

private theorem planarRotate_neg_pi_div_three_apply (p : ℝ × ℝ) :
    planarRotate (-(Real.pi / 3)) p =
      ((1 / 2 : ℝ) * p.1 + (Real.sqrt 3 / 2) * p.2,
        -(Real.sqrt 3 / 2) * p.1 + (1 / 2 : ℝ) * p.2) := by
  ext <;> simp only [planarRotate_def, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private theorem inv_cos_pi_div_twelve_sq :
    (Real.cos (Real.pi / 12) ^ 2)⁻¹ = 8 - 4 * Real.sqrt 3 := by
  rw [cos_pi_div_twelve_sq]
  apply inv_eq_of_mul_eq_one_right
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

private theorem inv_cos_pi_div_six_sq : (Real.cos (Real.pi / 6) ^ 2)⁻¹ = 4 / 3 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Strict inequality $I^2(t) < A_1(t)$ for $t > 0$. -/
theorem diskIntegralSq_lt_ternaryInner12GonProb {t : ℝ} (ht : 0 < t) :
    diskIntegralSq t < ternaryInner12GonProb t := by
  rw [← setIntegral_integrationDisk_gaussDensity2D ht.le, ternaryInner12GonProb_def]
  refine setIntegral_lt_of_openBox_subset_sdiff (integrationDisk_subset_ternaryInner12Gon ht.le)
    (measurableSet_integrationDisk t) (measurableSet_ternaryInner12Gon t)
    (by linarith : 0.99 * t < 1.00 * t) (by linarith : 0.24 * t < 0.25 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  have hsq : p ∈ integrationSquare t := by
    rw [mem_integrationSquare_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hrot1 : p ∈ rotatedSquare (Real.pi / 6) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_six_apply,
      mem_integrationSquare_iff]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hrot2 : p ∈ rotatedSquare (Real.pi / 3) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_three_apply,
      mem_integrationSquare_iff]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨?_, ?_⟩
  · rw [ternaryInner12Gon_def, Set.mem_inter_iff, Set.mem_inter_iff]; exact ⟨⟨hsq, hrot1⟩, hrot2⟩
  · rw [mem_integrationDisk_iff, not_le]
    have hx_sq : (0.99 * t) ^ 2 < p.1 ^ 2 := by nlinarith
    have hy_sq : (0.24 * t) ^ 2 < p.2 ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]

/-- Strict inequality $A_1(t) < I^2(t / \cos(\pi / 12))$ for $t > 0$. -/
theorem ternaryInner12GonProb_lt_diskIntegralSq_div_cos_pi_div_twelve {t : ℝ} (ht : 0 < t) :
    ternaryInner12GonProb t < diskIntegralSq (t / Real.cos (Real.pi / 12)) := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 12) := div_nonneg ht.le cos_pi_div_twelve_pos.le
  rw [ternaryInner12GonProb_def, ← setIntegral_integrationDisk_gaussDensity2D hR0]
  refine setIntegral_lt_of_openBox_subset_sdiff (ternaryInner12Gon_subset_integrationDisk ht.le)
    (measurableSet_ternaryInner12Gon t) (measurableSet_integrationDisk _)
    (by linarith : 1.01 * t < 1.02 * t) (by linarith : -0.01 * t < 0.01 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h3_lo : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_twelve_sq]
    have hx_sq : p.1 ^ 2 < (1.02 * t) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 < (0.01 * t) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]
  · rw [ternaryInner12Gon_def, Set.mem_inter_iff, Set.mem_inter_iff, mem_integrationSquare_iff]
    intro h; linarith [h.1.1.1.2]

/-- Strict inequality $I^2(t / \cos(\pi / 12)) < A_2(t)$ for $t > 0$. -/
theorem diskIntegralSq_div_cos_pi_div_twelve_lt_ternaryMid12GonProb {t : ℝ} (ht : 0 < t) :
    diskIntegralSq (t / Real.cos (Real.pi / 12)) < ternaryMid12GonProb t := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 12) := div_nonneg ht.le cos_pi_div_twelve_pos.le
  rw [← setIntegral_integrationDisk_gaussDensity2D hR0, ternaryMid12GonProb_def]
  refine setIntegral_lt_of_openBox_subset_sdiff (integrationDisk_subset_ternaryMid12Gon ht.le)
    (measurableSet_integrationDisk _) (measurableSet_ternaryMid12Gon t)
    (by linarith : 1.08 * t < 1.10 * t) (by linarith : -0.01 * t < 0.01 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  refine ⟨?_, ?_⟩
  · rw [ternaryMid12Gon_def, Set.mem_union, Set.mem_union]
    left; right; rw [Set.mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_six_apply,
        mem_integrationSquare_iff]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_three_apply,
        mem_integrationSquare_iff]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_twelve_sq, not_le]
    have hx_sq : (1.08 * t) ^ 2 < p.1 ^ 2 := by nlinarith
    nlinarith [sq_nonneg p.2, sq_pos_of_pos ht]

/-- Strict inequality $A_2(t) < I^2(t / \cos(\pi / 6))$ for $t > 0$. -/
theorem ternaryMid12GonProb_lt_diskIntegralSq_div_cos_pi_div_six {t : ℝ} (ht : 0 < t) :
    ternaryMid12GonProb t < diskIntegralSq (t / Real.cos (Real.pi / 6)) := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 6) := div_nonneg ht.le cos_pi_div_six_pos.le
  rw [ternaryMid12GonProb_def, ← setIntegral_integrationDisk_gaussDensity2D hR0]
  refine setIntegral_lt_of_openBox_subset_sdiff (ternaryMid12Gon_subset_integrationDisk ht.le)
    (measurableSet_ternaryMid12Gon t) (measurableSet_integrationDisk _)
    (by linarith : 1.04 * t < 1.05 * t) (by linarith : 0.27 * t < 0.28 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h3_lo := sqrt_three_bounds.1
  have hnot0 : p ∉ integrationSquare t := by
    rw [mem_integrationSquare_iff]; intro h; linarith [h.1.2]
  have hnot1 : p ∉ rotatedSquare (Real.pi / 6) t := by
    rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_six_apply,
      mem_integrationSquare_iff]
    intro h; nlinarith [h.1.2]
  refine ⟨?_, ?_⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_six_sq]
    have hx_sq : p.1 ^ 2 < (1.05 * t) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 < (0.28 * t) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]
  · rw [ternaryMid12Gon_def, Set.mem_union, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
      Set.mem_inter_iff]
    rintro ((⟨h0, _⟩ | ⟨h1, _⟩) | ⟨_, h0⟩) <;> [exact hnot0 h0; exact hnot1 h1; exact hnot0 h0]

/-- Strict inequality $I^2(t / \cos(\pi / 6)) < A_3(t)$ for $t > 0$. -/
theorem diskIntegralSq_div_cos_pi_div_six_lt_ternaryOuter12GonProb {t : ℝ} (ht : 0 < t) :
    diskIntegralSq (t / Real.cos (Real.pi / 6)) < ternaryOuter12GonProb t := by
  have hR0 : 0 ≤ t / Real.cos (Real.pi / 6) := div_nonneg ht.le cos_pi_div_six_pos.le
  rw [← setIntegral_integrationDisk_gaussDensity2D hR0, ternaryOuter12GonProb_def]
  refine setIntegral_lt_of_openBox_subset_sdiff (integrationDisk_subset_ternaryOuter12Gon ht.le)
    (measurableSet_integrationDisk _) (measurableSet_ternaryOuter12Gon t)
    (by linarith : 0.98 * t < 0.99 * t) (by linarith : 0.98 * t < 0.99 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨?_, ?_⟩
  · rw [ternaryOuter12Gon_def, Set.mem_union, Set.mem_union]; left; left
    rw [mem_integrationSquare_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [mem_integrationDisk_iff, div_pow, div_eq_mul_inv, inv_cos_pi_div_six_sq, not_le]
    have hx_sq : (0.98 * t) ^ 2 < p.1 ^ 2 := by nlinarith
    have hy_sq : (0.98 * t) ^ 2 < p.2 ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]

/-- Strict inequality $A_3(t) < I^2(\sqrt{2}\,t)$ for $t > 0$. -/
theorem ternaryOuter12GonProb_lt_diskIntegralSq_sqrt_two {t : ℝ} (ht : 0 < t) :
    ternaryOuter12GonProb t < diskIntegralSq (Real.sqrt 2 * t) := by
  have hR0 : 0 ≤ Real.sqrt 2 * t := by positivity
  rw [ternaryOuter12GonProb_def, ← setIntegral_integrationDisk_gaussDensity2D hR0]
  refine setIntegral_lt_of_openBox_subset_sdiff
    (ternaryOuter12Gon_subset_integrationDisk_sqrt_two t)
    (measurableSet_ternaryOuter12Gon t) (measurableSet_integrationDisk _)
    (by linarith : 1.10 * t < 1.12 * t) (by linarith : 0.55 * t < 0.57 * t) ?_
  intro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h3_lo := sqrt_three_bounds.1
  refine ⟨?_, ?_⟩
  · rw [mem_integrationDisk_iff, mul_pow, Real.sq_sqrt zero_le_two]
    have hx_sq : p.1 ^ 2 < (1.12 * t) ^ 2 := by nlinarith
    have hy_sq : p.2 ^ 2 < (0.57 * t) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos ht]
  · rw [ternaryOuter12Gon_def, Set.mem_union, Set.mem_union, not_or, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_integrationSquare_iff]; intro h; linarith [h.1.2]
    · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_six_apply,
        mem_integrationSquare_iff]
      intro h; nlinarith [h.1.2]
    · rw [rotatedSquare_def, Set.mem_ofPred_eq, planarRotate_neg_pi_div_three_apply,
        mem_integrationSquare_iff]
      intro h; nlinarith [h.1.2]

private theorem effective_widths_of_ternary12Gon {k₁ k₂ k₃ t : ℝ} (ht : 0 < t)
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃)
    (hA₁ : ternaryInner12GonProb t = 1 - Real.exp (-k₁ ^ 2 * t ^ 2 / 2))
    (hA₂ : ternaryMid12GonProb t = 1 - Real.exp (-k₂ ^ 2 * t ^ 2 / 2))
    (hA₃ : ternaryOuter12GonProb t = 1 - Real.exp (-k₃ ^ 2 * t ^ 2 / 2)) :
    (1 < k₁ ∧ k₁ < (Real.cos (Real.pi / 12))⁻¹) ∧
      ((Real.cos (Real.pi / 12))⁻¹ < k₂ ∧ k₂ < (Real.cos (Real.pi / 6))⁻¹) ∧
      ((Real.cos (Real.pi / 6))⁻¹ < k₃ ∧ k₃ < Real.sqrt 2) := by
  have h1_eq : ternaryInner12GonProb t = diskIntegralSq (k₁ * t) := by
    rw [hA₁, diskIntegralSq_def]; congr 2; ring
  have h2_eq : ternaryMid12GonProb t = diskIntegralSq (k₂ * t) := by
    rw [hA₂, diskIntegralSq_def]; congr 2; ring
  have h3_eq : ternaryOuter12GonProb t = diskIntegralSq (k₃ * t) := by
    rw [hA₃, diskIntegralSq_def]; congr 2; ring
  have hcos12 : (Real.cos (Real.pi / 12))⁻¹ * t = t / Real.cos (Real.pi / 12) := by ring
  have hcos6 : (Real.cos (Real.pi / 6))⁻¹ * t = t / Real.cos (Real.pi / 6) := by ring
  have h1 := diskIntegralSq_lt_ternaryInner12GonProb ht
  have h2 := ternaryInner12GonProb_lt_diskIntegralSq_div_cos_pi_div_twelve ht
  have h3 := diskIntegralSq_div_cos_pi_div_twelve_lt_ternaryMid12GonProb ht
  have h4 := ternaryMid12GonProb_lt_diskIntegralSq_div_cos_pi_div_six ht
  have h5 := diskIntegralSq_div_cos_pi_div_six_lt_ternaryOuter12GonProb ht
  have h6 := ternaryOuter12GonProb_lt_diskIntegralSq_sqrt_two ht
  rw [h1_eq] at h1 h2; rw [h2_eq] at h3 h4; rw [h3_eq] at h5 h6
  rw [← hcos12] at h2 h3; rw [← hcos6] at h4 h5
  have hc12_nn : 0 ≤ (Real.cos (Real.pi / 12))⁻¹ := inv_nonneg.mpr cos_pi_div_twelve_pos.le
  have hc6_nn : 0 ≤ (Real.cos (Real.pi / 6))⁻¹ := inv_nonneg.mpr cos_pi_div_six_pos.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlt := lt_of_diskIntegralSq_lt ht.le (mul_nonneg hk₁ ht.le) h1
    exact lt_of_mul_lt_mul_right (by linarith : 1 * t < k₁ * t) ht.le
  · exact lt_of_mul_lt_mul_right
      (lt_of_diskIntegralSq_lt (mul_nonneg hk₁ ht.le) (mul_nonneg hc12_nn ht.le) h2) ht.le
  · exact lt_of_mul_lt_mul_right
      (lt_of_diskIntegralSq_lt (mul_nonneg hc12_nn ht.le) (mul_nonneg hk₂ ht.le) h3) ht.le
  · exact lt_of_mul_lt_mul_right
      (lt_of_diskIntegralSq_lt (mul_nonneg hk₂ ht.le) (mul_nonneg hc6_nn ht.le) h4) ht.le
  · exact lt_of_mul_lt_mul_right
      (lt_of_diskIntegralSq_lt (mul_nonneg hc6_nn ht.le) (mul_nonneg hk₃ ht.le) h5) ht.le
  · exact lt_of_mul_lt_mul_right
      (lt_of_diskIntegralSq_lt (mul_nonneg hk₃ ht.le) (mul_nonneg (Real.sqrt_nonneg 2) ht.le) h6)
      ht.le

private theorem ternaryOuter12GonProb_lt_one (t : ℝ) : ternaryOuter12GonProb t < 1 := by
  rcases lt_or_ge t 0 with ht | ht
  · have hemp : ternaryOuter12Gon t = ∅ := by
      rw [ternaryOuter12Gon_def, rotatedSquare_eq_empty_of_neg ht,
        rotatedSquare_eq_empty_of_neg ht, Set.union_empty, Set.union_empty]
      ext p; simp only [mem_integrationSquare_iff, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.1.2]
    rw [ternaryOuter12GonProb_def, hemp, setIntegral_empty]; exact zero_lt_one
  · have hle := setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg)
      (ternaryOuter12Gon_subset_integrationDisk_sqrt_two t).eventuallySubset
    rw [← ternaryOuter12GonProb_def,
      setIntegral_integrationDisk_gaussDensity2D (by positivity : 0 ≤ Real.sqrt 2 * t),
      diskIntegralSq_def] at hle
    linarith [Real.exp_pos (-(Real.sqrt 2 * t) ^ 2 / 2)]

private theorem ternary12GonProb_bounds (t : ℝ) :
    (0 ≤ ternaryInner12GonProb t ∧ ternaryInner12GonProb t < 1) ∧
      (0 ≤ ternaryMid12GonProb t ∧ ternaryMid12GonProb t < 1) ∧
      (0 ≤ ternaryOuter12GonProb t ∧ ternaryOuter12GonProb t < 1) := by
  have h1_nn : 0 ≤ ternaryInner12GonProb t := by
    rw [ternaryInner12GonProb_def]
    exact setIntegral_nonneg (measurableSet_ternaryInner12Gon t) fun p _ ↦ gaussDensity2D_nonneg p
  have h2_nn : 0 ≤ ternaryMid12GonProb t := by
    rw [ternaryMid12GonProb_def]
    exact setIntegral_nonneg (measurableSet_ternaryMid12Gon t) fun p _ ↦ gaussDensity2D_nonneg p
  have h3_nn : 0 ≤ ternaryOuter12GonProb t := by
    rw [ternaryOuter12GonProb_def]
    exact setIntegral_nonneg (measurableSet_ternaryOuter12Gon t) fun p _ ↦ gaussDensity2D_nonneg p
  have h12 : ternaryInner12Gon t ⊆ ternaryMid12Gon t := by
    rw [ternaryInner12Gon_def, ternaryMid12Gon_def]
    exact Set.inter_subset_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have h23 : ternaryMid12Gon t ⊆ ternaryOuter12Gon t := by
    rw [ternaryMid12Gon_def, ternaryOuter12Gon_def]
    intro p hp
    rcases hp with ((⟨h0, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hle12 : ternaryInner12GonProb t ≤ ternaryMid12GonProb t := by
    rw [ternaryInner12GonProb_def, ternaryMid12GonProb_def]
    exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) h12.eventuallySubset
  have hle23 : ternaryMid12GonProb t ≤ ternaryOuter12GonProb t := by
    rw [ternaryMid12GonProb_def, ternaryOuter12GonProb_def]
    exact setIntegral_mono_set integrable_gaussDensity2D.integrableOn
      (Filter.Eventually.of_forall gaussDensity2D_nonneg) h23.eventuallySubset
  have h3_lt := ternaryOuter12GonProb_lt_one t
  exact ⟨⟨h1_nn, (hle12.trans hle23).trans_lt h3_lt⟩, ⟨h2_nn, hle23.trans_lt h3_lt⟩, ⟨h3_nn, h3_lt⟩⟩

/-- Unconditional 3-exponential representation $P(t) = P(k_1(t), k_2(t), k_3(t), t)$ for all
$t > 0$ using the canonical ternary 12-gon effective widths (`gauss.tex` Section 6, Fig. 2). -/
theorem gaussProb_eq_gaussApprox3_ternary {t : ℝ} (ht : 0 < t) :
    gaussProb t =
      gaussApprox3 (ternaryInner12GonWidth t) (ternaryMid12GonWidth t)
        (ternaryOuter12GonWidth t) t := by
  obtain ⟨⟨h1_nn, h1_lt⟩, ⟨h2_nn, h2_lt⟩, ⟨h3_nn, h3_lt⟩⟩ := ternary12GonProb_bounds t
  have hsq := gaussProb_sq_eq_gaussApprox3_sq_of_ternary12Gon ht.le
    (prob_eq_one_sub_exp_of_width ht h1_nn h1_lt (ternaryInner12GonWidth_def t))
    (prob_eq_one_sub_exp_of_width ht h2_nn h2_lt (ternaryMid12GonWidth_def t))
    (prob_eq_one_sub_exp_of_width ht h3_nn h3_lt (ternaryOuter12GonWidth_def t))
  have hP0 : 0 ≤ gaussProb t := gaussProb_nonneg ht.le
  have hA0 : 0 ≤ gaussApprox3 (ternaryInner12GonWidth t) (ternaryMid12GonWidth t)
      (ternaryOuter12GonWidth t) t := by rw [gaussApprox3_def]; exact Real.sqrt_nonneg _
  nlinarith

/-- Unconditional strict bounds on the canonical ternary 12-gon effective widths for $t > 0$:
$1 < k_1(t) < 1/\cos(\pi/12) < k_2(t) < 1/\cos(\pi/6) < k_3(t) < \sqrt{2}$ (`gauss.tex`
Eq. (28)). -/
theorem ternaryWidths_bounds {t : ℝ} (ht : 0 < t) :
    (1 < ternaryInner12GonWidth t ∧ ternaryInner12GonWidth t < (Real.cos (Real.pi / 12))⁻¹) ∧
      ((Real.cos (Real.pi / 12))⁻¹ < ternaryMid12GonWidth t ∧
        ternaryMid12GonWidth t < (Real.cos (Real.pi / 6))⁻¹) ∧
      ((Real.cos (Real.pi / 6))⁻¹ < ternaryOuter12GonWidth t ∧
        ternaryOuter12GonWidth t < Real.sqrt 2) := by
  obtain ⟨⟨h1_nn, h1_lt⟩, ⟨h2_nn, h2_lt⟩, ⟨h3_nn, h3_lt⟩⟩ := ternary12GonProb_bounds t
  exact effective_widths_of_ternary12Gon ht
    (by rw [ternaryInner12GonWidth_def]; positivity)
    (by rw [ternaryMid12GonWidth_def]; positivity)
    (by rw [ternaryOuter12GonWidth_def]; positivity)
    (prob_eq_one_sub_exp_of_width ht h1_nn h1_lt (ternaryInner12GonWidth_def t))
    (prob_eq_one_sub_exp_of_width ht h2_nn h2_lt (ternaryMid12GonWidth_def t))
    (prob_eq_one_sub_exp_of_width ht h3_nn h3_lt (ternaryOuter12GonWidth_def t))

end Papers.arxiv_2202_12394
