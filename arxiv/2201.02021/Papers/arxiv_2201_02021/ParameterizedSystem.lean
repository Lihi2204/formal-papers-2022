module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Kinematics

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameterized Pontryagin System and Pendulum Dynamics

This module formalizes the $(\alpha, \beta)$-parameterized ODE system in
Eq., the look-angle and control transformation in Eq.,
the rotated pendulum coordinates `(\xi, \eta, \psi)`, degenerate endpoints `β ∈ {0, π}`,
pendulum energy conservation, and uniqueness of the 2D pendulum subsystem of Kun Wang,
Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`).

## Main declarations

* `Papers.arxiv_2201_02021.paramTriple`, `Papers.arxiv_2201_02021.paramX`,
  `Papers.arxiv_2201_02021.paramY`, `Papers.arxiv_2201_02021.paramTheta`: global forward
  Carathéodory solution to Eq. from `(0, 0, 0)`.
* `Papers.arxiv_2201_02021.paramTriple_unique`,
  `Papers.arxiv_2201_02021.norm_paramTriple_sub_le`: uniqueness and quantitative Grönwall
  perturbation with respect to `β`.
* `Papers.arxiv_2201_02021.paramXi`, `Papers.arxiv_2201_02021.paramEta`,
  `Papers.arxiv_2201_02021.paramPsi`: rotated pendulum coordinates.
* `Papers.arxiv_2201_02021.paramR`, `Papers.arxiv_2201_02021.paramCosSigma`,
  `Papers.arxiv_2201_02021.paramSinSigma`, `Papers.arxiv_2201_02021.paramSigma`,
  `Papers.arxiv_2201_02021.paramU`, `Papers.arxiv_2201_02021.paramN`,
  `Papers.arxiv_2201_02021.paramD`: Eq. observables and look-angle numerators.
* `Papers.arxiv_2201_02021.pendulum_energy`, `Papers.arxiv_2201_02021.pendulum_eqOn_of_eq`:
  energy conservation and 2D pendulum uniqueness.

## Source correspondence

* `main.tex`:
  `paramX`, `paramY`, `paramTheta`, `paramR`, `paramCosSigma`, `paramSinSigma`,
  `paramSigma`, `paramU`, `paramXi`, `paramEta`, `paramPsi`, `paramN`, `paramD`.

## Formalization notes

Eq. and Eq. have no discrepancy in this module;
`paramCosSigma` and `paramSinSigma` are used on `t > 0` where `0 < paramR α β t`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Parameterized ODE System Eq. -/

private noncomputable def paramVecField (α β : ℝ) : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun _ z ↦ (-Real.cos z.2.2, -Real.sin z.2.2, -α * (z.2.1 * Real.cos β - z.1 * Real.sin β))

private lemma paramVecField_lipschitz (α β : ℝ) (z₁ z₂ : ℝ × ℝ × ℝ) :
    ‖paramVecField α β 0 z₁ - paramVecField α β 0 z₂‖ ≤ max 1 (2 * |α|) * ‖z₁ - z₂‖ := by
  have hn1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
    simp [Real.norm_eq_abs, Prod.norm_def]
  have hn2 : |z₁.2.1 - z₂.2.1| ≤ ‖z₁ - z₂‖ := by
    simp [Real.norm_eq_abs, Prod.norm_def]
  have hn3 : |z₁.2.2 - z₂.2.2| ≤ ‖z₁ - z₂‖ := by
    simp [Real.norm_eq_abs, Prod.norm_def]
  have hcos : |-Real.cos z₁.2.2 - (-Real.cos z₂.2.2)| ≤ max 1 (2 * |α|) * ‖z₁ - z₂‖ := by
    have hlip := Real.lipschitzWith_cos.dist_le_mul z₁.2.2 z₂.2.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip.trans (hn3.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  have hsin : |-Real.sin z₁.2.2 - (-Real.sin z₂.2.2)| ≤ max 1 (2 * |α|) * ‖z₁ - z₂‖ := by
    have hlip := Real.lipschitzWith_sin.dist_le_mul z₁.2.2 z₂.2.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip.trans (hn3.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  have hth :
      |(-α * (z₁.2.1 * Real.cos β - z₁.1 * Real.sin β)) -
          (-α * (z₂.2.1 * Real.cos β - z₂.1 * Real.sin β))| ≤
        max 1 (2 * |α|) * ‖z₁ - z₂‖ := by
    rw [show (-α * (z₁.2.1 * Real.cos β - z₁.1 * Real.sin β)) -
          (-α * (z₂.2.1 * Real.cos β - z₂.1 * Real.sin β)) =
        -α * ((z₁.2.1 - z₂.2.1) * Real.cos β - (z₁.1 - z₂.1) * Real.sin β) by ring,
      abs_mul, abs_neg]
    have htri := abs_sub ((z₁.2.1 - z₂.2.1) * Real.cos β) ((z₁.1 - z₂.1) * Real.sin β)
    simp only [abs_mul] at htri
    have hc1 := mul_le_mul hn2 (Real.abs_cos_le_one β) (abs_nonneg _) (norm_nonneg _)
    have hs1 := mul_le_mul hn1 (Real.abs_sin_le_one β) (abs_nonneg _) (norm_nonneg _)
    have hsum : |z₁.2.1 - z₂.2.1| * |Real.cos β| + |z₁.1 - z₂.1| * |Real.sin β| ≤
        2 * ‖z₁ - z₂‖ := by linarith
    have hmul : |α| * |(z₁.2.1 - z₂.2.1) * Real.cos β - (z₁.1 - z₂.1) * Real.sin β| ≤
        (2 * |α|) * ‖z₁ - z₂‖ := by
      calc |α| * |(z₁.2.1 - z₂.2.1) * Real.cos β - (z₁.1 - z₂.1) * Real.sin β|
        _ ≤ |α| * (2 * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (htri.trans hsum) (abs_nonneg _)
        _ = (2 * |α|) * ‖z₁ - z₂‖ := by ring
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  change max ‖-Real.cos z₁.2.2 - (-Real.cos z₂.2.2)‖
      (max ‖-Real.sin z₁.2.2 - (-Real.sin z₂.2.2)‖
        ‖(-α * (z₁.2.1 * Real.cos β - z₁.1 * Real.sin β)) -
          (-α * (z₂.2.1 * Real.cos β - z₂.1 * Real.sin β))‖) ≤
    max 1 (2 * |α|) * ‖z₁ - z₂‖
  simp only [Real.norm_eq_abs]
  exact max_le hcos (max_le hsin hth)

private lemma paramVecField_isCaratheodoryLipschitzOn (α β : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (paramVecField α β) 0 T (fun _ ↦ max 1 (2 * |α|)) :=
  ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ le_trans zero_le_one (le_max_left _ _),
    fun _ ↦ aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ z₁ z₂ ↦ paramVecField_lipschitz α β z₁ z₂⟩

private noncomputable def paramTripleOn (α β T : ℝ) (hT : 0 ≤ T) : ℝ → ℝ × ℝ × ℝ :=
  (paramVecField_isCaratheodoryLipschitzOn α β hT).forwardSol (0, 0, 0)

private lemma paramTripleOn_eqOn {α β T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (h12 : T₁ ≤ T₂) :
    EqOn (paramTripleOn α β T₂ hT₂) (paramTripleOn α β T₁ hT₁) (Icc 0 T₁) := by
  have hf₁ := paramVecField_isCaratheodoryLipschitzOn α β hT₁
  have hf₂ := paramVecField_isCaratheodoryLipschitzOn α β hT₂
  refine hf₁.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf₂.continuousOn_forwardSol (0, 0, 0)).mono (Icc_subset_Icc_right h12))
    fun t ht ↦ hf₂.forwardSol_eq_add_intervalIntegral (0, 0, 0) t (Icc_subset_Icc_right h12 ht)

/-- Global forward Carathéodory solution `(X, Y, Θ)(t, α, β)` to Eq.
from `(0, 0, 0)`. -/
noncomputable def paramTriple (α β t : ℝ) : ℝ × ℝ × ℝ :=
  paramTripleOn α β (max t 0 + 1) (by linarith [le_max_right t 0]) t

private lemma paramTriple_eq_paramTripleOn {α β T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramTriple α β t = paramTripleOn α β T hT t := by
  let M : ℝ := max (max t 0 + 1) T
  have hM : 0 ≤ M := le_trans hT (le_max_right _ _)
  have ht1 : t ∈ Icc 0 (max t 0 + 1) := ⟨ht.1, by linarith [le_max_left t 0]⟩
  exact (paramTripleOn_eqOn (by linarith [le_max_right t 0]) hM (le_max_left _ _) ht1).symm.trans
    (paramTripleOn_eqOn hT hM (le_max_right _ _) ht)

/-- Horizontal position `X(t, α, β)` solving Eq. from `(0, 0, 0)`. -/
noncomputable def paramX (α β t : ℝ) : ℝ := (paramTriple α β t).1

/-- Vertical position `Y(t, α, β)` solving Eq. from `(0, 0, 0)`. -/
noncomputable def paramY (α β t : ℝ) : ℝ := (paramTriple α β t).2.1

/-- Heading angle `Θ(t, α, β)` solving Eq. from `(0, 0, 0)`. -/
noncomputable def paramTheta (α β t : ℝ) : ℝ := (paramTriple α β t).2.2

lemma paramX_def (α β t : ℝ) : paramX α β t = (paramTriple α β t).1 := by rfl
lemma paramY_def (α β t : ℝ) : paramY α β t = (paramTriple α β t).2.1 := by rfl
lemma paramTheta_def (α β t : ℝ) : paramTheta α β t = (paramTriple α β t).2.2 := by rfl

@[simp, grind =]
lemma paramTriple_zero (α β : ℝ) : paramTriple α β 0 = (0, 0, 0) := by
  rw [paramTriple_eq_paramTripleOn zero_le_one ⟨le_rfl, zero_le_one⟩]
  exact (paramVecField_isCaratheodoryLipschitzOn α β zero_le_one).forwardSol_initial (0, 0, 0)

@[simp, grind =] lemma paramX_zero (α β : ℝ) : paramX α β 0 = 0 := by simp [paramX_def]
@[simp, grind =] lemma paramY_zero (α β : ℝ) : paramY α β 0 = 0 := by simp [paramY_def]
@[simp, grind =] lemma paramTheta_zero (α β : ℝ) : paramTheta α β 0 = 0 := by simp [paramTheta_def]

theorem continuousOn_paramTriple (α β : ℝ) : ContinuousOn (paramTriple α β) (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hc := (paramVecField_isCaratheodoryLipschitzOn α β hT).continuousOn_forwardSol (0, 0, 0)
    t ⟨mem_Ici.mp ht, by linarith⟩
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, by simp, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  exact (hc.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
    (eventually_of_mem hnhds fun s hs ↦ paramTriple_eq_paramTripleOn hT hs)
    (paramTriple_eq_paramTripleOn hT ⟨mem_Ici.mp ht, by linarith⟩)

theorem continuousOn_paramX (α β : ℝ) : ContinuousOn (paramX α β) (Ici 0) :=
  continuous_fst.comp_continuousOn (continuousOn_paramTriple α β)

theorem continuousOn_paramY (α β : ℝ) : ContinuousOn (paramY α β) (Ici 0) :=
  (continuous_fst.comp continuous_snd).comp_continuousOn (continuousOn_paramTriple α β)

theorem continuousOn_paramTheta (α β : ℝ) : ContinuousOn (paramTheta α β) (Ici 0) :=
  (continuous_snd.comp continuous_snd).comp_continuousOn (continuousOn_paramTriple α β)

private lemma paramTriple_eq_integral (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramTriple α β t = (0, 0, 0) +
      ∫ s in (0 : ℝ)..t, paramVecField α β s (paramTriple α β s) := by
  have hf := paramVecField_isCaratheodoryLipschitzOn α β ht
  have hsol := hf.forwardSol_eq_add_intervalIntegral (0, 0, 0) t (right_mem_Icc.mpr ht)
  rw [paramTriple_eq_paramTripleOn ht (right_mem_Icc.mpr ht)]
  change paramTripleOn α β t ht t = (0, 0, 0) + _
  rw [paramTripleOn, hsol]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [paramTriple_eq_paramTripleOn ht hs]
  rfl

private lemma continuousOn_paramVecField (α β : ℝ) :
    ContinuousOn (fun s ↦ paramVecField α β s (paramTriple α β s)) (Ici 0) :=
  ((Real.continuous_cos.comp_continuousOn (continuousOn_paramTheta α β)).neg).prodMk
    (((Real.continuous_sin.comp_continuousOn (continuousOn_paramTheta α β)).neg).prodMk
      (continuousOn_const.mul (((continuousOn_paramY α β).mul continuousOn_const).sub
        ((continuousOn_paramX α β).mul continuousOn_const))))

private lemma paramTriple_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramTriple α β) (paramVecField α β t (paramTriple α β t)) (Ici 0) t := by
  have hc : ContinuousOn (fun s ↦ paramVecField α β s (paramTriple α β s)) (Icc 0 (t + 1)) :=
    (continuousOn_paramVecField α β).mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun s ↦ paramVecField α β s (paramTriple α β s)) volume 0 t :=
    (hc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht
  have hsm : StronglyMeasurableAtFilter (fun s ↦ paramVecField α β s (paramTriple α β s))
      (𝓝[Icc 0 (t + 1)] t) volume :=
    hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hftc :
      HasDerivWithinAt
        (fun τ ↦ (0, 0, 0) + ∫ s in (0 : ℝ)..τ, paramVecField α β s (paramTriple α β s))
        (paramVecField α β t (paramTriple α β t)) (Icc 0 (t + 1)) t := by
    have : Fact (t ∈ Icc 0 (t + 1)) := ⟨⟨ht, by linarith⟩⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint hsm
      (hc t ⟨ht, by linarith⟩)).const_add (0, 0, 0)
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin]
    exact ⟨Iio (t + 1), isOpen_Iio, by simp, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  refine (hftc.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦
      paramTriple_eq_integral α β (mem_Ici.mp hs))
    (paramTriple_eq_integral α β ht)

theorem paramX_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramX α β) (-Real.cos (paramTheta α β t)) (Ici 0) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    (paramTriple_hasDerivWithinAt α β ht)

theorem paramY_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramY α β) (-Real.sin (paramTheta α β t)) (Ici 0) t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
    (paramTriple_hasDerivWithinAt α β ht)

theorem paramTheta_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramTheta α β)
      (-α * (paramY α β t * Real.cos β - paramX α β t * Real.sin β)) (Ici 0) t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
    (paramTriple_hasDerivWithinAt α β ht)

theorem paramX_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramX α β) (-Real.cos (paramTheta α β t)) t :=
  (paramX_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramY_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramY α β) (-Real.sin (paramTheta α β t)) t :=
  (paramY_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramTheta_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramTheta α β)
      (-α * (paramY α β t * Real.cos β - paramX α β t * Real.sin β)) t :=
  (paramTheta_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma abs_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : f 0 = 0)
    (hdf : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hf'_int : IntervalIntegrable f' volume 0 t) (hb : ∀ s, |f' s| ≤ 1) : |f t| ≤ t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf hdf hf'_int
  rw [hf0, sub_zero] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..t, f' s‖
    _ ≤ ∫ s in (0 : ℝ)..t, ‖f' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht hf'_int.norm intervalIntegrable_const fun s _ ↦ hb s
    _ = t := by simp

theorem abs_paramX_le (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) : |paramX α β t| ≤ t :=
  abs_le_of_hasDerivAt_bound ht ((continuousOn_paramX α β).mono Icc_subset_Ici_self)
    (paramX_zero α β) (fun s hs ↦ paramX_hasDerivAt α β hs.1)
    ((Real.continuous_cos.comp_continuousOn
      ((continuousOn_paramTheta α β).mono Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc ht)
    fun s ↦ by rw [abs_neg]; exact Real.abs_cos_le_one _

theorem abs_paramY_le (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) : |paramY α β t| ≤ t :=
  abs_le_of_hasDerivAt_bound ht ((continuousOn_paramY α β).mono Icc_subset_Ici_self)
    (paramY_zero α β) (fun s hs ↦ paramY_hasDerivAt α β hs.1)
    ((Real.continuous_sin.comp_continuousOn
      ((continuousOn_paramTheta α β).mono Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc ht)
    fun s ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  have hlin :
      ContinuousLinearMap.toSpanSingleton ℝ (f', g') =
        (ContinuousLinearMap.toSpanSingleton ℝ f').prod
          (ContinuousLinearMap.toSpanSingleton ℝ g') := by ext <;> simp
  rw [HasDerivAt, HasDerivAtFilter, hlin]
  exact hf.prodMk hg

/-- Uniqueness of `C¹` solutions to Eq. from `(0, 0, 0)` on `[0, T]`. -/
theorem paramTriple_unique {α β T : ℝ} (hT : 0 ≤ T) {x y θ : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hθ : ContinuousOn θ (Icc 0 T)) (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hθ0 : θ 0 = 0)
    (hdx : ∀ t ∈ Ioo 0 T, HasDerivAt x (-Real.cos (θ t)) t)
    (hdy : ∀ t ∈ Ioo 0 T, HasDerivAt y (-Real.sin (θ t)) t)
    (hdθ : ∀ t ∈ Ioo 0 T, HasDerivAt θ (-α * (y t * Real.cos β - x t * Real.sin β)) t) :
    ∀ t ∈ Icc 0 T, x t = paramX α β t ∧ y t = paramY α β t ∧ θ t = paramTheta α β t := by
  let z : ℝ → ℝ × ℝ × ℝ := fun t ↦ (x t, y t, θ t)
  have hz_cont : ContinuousOn z (Icc 0 T) := hx.prodMk (hy.prodMk hθ)
  have hf_cont : ContinuousOn (fun s ↦ paramVecField α β s (z s)) (Icc 0 T) :=
    ((Real.continuous_cos.comp_continuousOn hθ).neg).prodMk
      (((Real.continuous_sin.comp_continuousOn hθ).neg).prodMk
        (continuousOn_const.mul ((hy.mul continuousOn_const).sub (hx.mul continuousOn_const))))
  have hz_sol : ∀ t ∈ Icc 0 T, z t = (0, 0, 0) + ∫ s in (0 : ℝ)..t, paramVecField α β s (z s) := by
    intro t ht
    have hint : IntervalIntegrable (fun s ↦ paramVecField α β s (z s)) volume 0 t :=
      (hf_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hz_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hasDerivAt_prodMk (hdx s ⟨hs.1, hs.2.trans_le ht.2⟩)
        (hasDerivAt_prodMk (hdy s ⟨hs.1, hs.2.trans_le ht.2⟩)
          (hdθ s ⟨hs.1, hs.2.trans_le ht.2⟩))) hint
    have hz0 : z 0 = (0, 0, 0) := by simp [z, hx0, hy0, hθ0]
    calc z t = z 0 + (z t - z 0) := by abel
      _ = (0, 0, 0) + ∫ s in (0 : ℝ)..t, paramVecField α β s (z s) := by
          rw [← hftc, hz0]; rfl
  have heq :=
    (paramVecField_isCaratheodoryLipschitzOn α β hT).eqOn_forwardSol_of_eq_add_intervalIntegral
      hz_cont hz_sol
  intro t ht
  have ht_eq := (heq ht).trans (paramTriple_eq_paramTripleOn hT ht).symm
  exact ⟨by simpa [paramX_def, z] using congrArg Prod.fst ht_eq,
    by simpa [paramY_def, z] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) ht_eq,
    by simpa [paramTheta_def, z] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) ht_eq⟩

/-- Quantitative Grönwall stability of `paramTriple` with respect to `β` on `[0, T]`. -/
theorem norm_paramTriple_sub_le {α β₁ β₂ T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, ‖paramTriple α β₁ t - paramTriple α β₂ t‖ ≤
      (2 * |α| * T ^ 2 * |β₁ - β₂|) * Real.exp (max 1 (2 * |α|) * T) := by
  have hf₁ := paramVecField_isCaratheodoryLipschitzOn α β₁ hT
  have hx₁ : ContinuousOn (paramTriple α β₁) (Icc 0 T) :=
    (continuousOn_paramTriple α β₁).mono Icc_subset_Ici_self
  have hx₂ : ContinuousOn (paramTriple α β₂) (Icc 0 T) :=
    (continuousOn_paramTriple α β₂).mono Icc_subset_Ici_self
  have hf₂_int : IntegrableOn (fun s ↦ paramVecField α β₂ s (paramTriple α β₂ s)) (Icc 0 T) :=
    ((continuousOn_paramVecField α β₂).mono Icc_subset_Ici_self).integrableOn_Icc
  have h₁ : ∀ t ∈ Icc 0 T, paramTriple α β₁ t =
      paramTriple α β₁ 0 + ∫ s in (0 : ℝ)..t, paramVecField α β₁ s (paramTriple α β₁ s) :=
    fun t ht ↦ by rw [paramTriple_zero]; exact paramTriple_eq_integral α β₁ ht.1
  have h₂ : ∀ t ∈ Icc 0 T, paramTriple α β₂ t =
      paramTriple α β₂ 0 + ∫ s in (0 : ℝ)..t, paramVecField α β₂ s (paramTriple α β₂ s) :=
    fun t ht ↦ by rw [paramTriple_zero]; exact paramTriple_eq_integral α β₂ ht.1
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁ hx₁ hx₂ hf₂_int h₁ h₂
  have hdiff_int : IntegrableOn
      (fun s ↦ ‖paramVecField α β₁ s (paramTriple α β₂ s) -
        paramVecField α β₂ s (paramTriple α β₂ s)‖) (Icc 0 T) :=
    ((hf₁.integrableOn_comp hx₂).sub hf₂_int).norm
  intro t ht
  have hgrt := hgr t ht
  simp only [paramTriple_zero, sub_self, norm_zero, zero_add] at hgrt
  have hdiff_i : IntervalIntegrable
      (fun s ↦ ‖paramVecField α β₁ s (paramTriple α β₂ s) -
        paramVecField α β₂ s (paramTriple α β₂ s)‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hdiff_int.mono_set (Icc_subset_Icc_right ht.2))
  have hint_diff :
      (∫ s in (0 : ℝ)..t, ‖paramVecField α β₁ s (paramTriple α β₂ s) -
        paramVecField α β₂ s (paramTriple α β₂ s)‖) ≤ 2 * |α| * T ^ 2 * |β₁ - β₂| := by
    have hpt : ∀ s ∈ Icc 0 t,
        ‖paramVecField α β₁ s (paramTriple α β₂ s) -
          paramVecField α β₂ s (paramTriple α β₂ s)‖ ≤ 2 * |α| * T * |β₁ - β₂| := by
      intro s hs
      have hcos : |Real.cos β₁ - Real.cos β₂| ≤ |β₁ - β₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul β₁ β₂
      have hsin : |Real.sin β₁ - Real.sin β₂| ≤ |β₁ - β₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul β₁ β₂
      have hx_le := (abs_paramX_le α β₂ hs.1).trans (hs.2.trans ht.2)
      have hy_le := (abs_paramY_le α β₂ hs.1).trans (hs.2.trans ht.2)
      have hsub_eq :
          paramVecField α β₁ s (paramTriple α β₂ s) -
            paramVecField α β₂ s (paramTriple α β₂ s) =
            (0, 0, -α * (paramY α β₂ s * (Real.cos β₁ - Real.cos β₂) -
              paramX α β₂ s * (Real.sin β₁ - Real.sin β₂))) := by
        ext <;> simp [paramVecField, paramX_def, paramY_def]; ring
      rw [hsub_eq]
      change max ‖(0 : ℝ)‖ (max ‖(0 : ℝ)‖
          ‖-α * (paramY α β₂ s * (Real.cos β₁ - Real.cos β₂) -
            paramX α β₂ s * (Real.sin β₁ - Real.sin β₂))‖) ≤ _
      refine max_le (by simp only [norm_zero]; positivity)
        (max_le (by simp only [norm_zero]; positivity) ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have htri := abs_sub (paramY α β₂ s * (Real.cos β₁ - Real.cos β₂))
        (paramX α β₂ s * (Real.sin β₁ - Real.sin β₂))
      simp only [abs_mul] at htri
      have h1 := mul_le_mul hy_le hcos (abs_nonneg _) hT
      have h2 := mul_le_mul hx_le hsin (abs_nonneg _) hT
      exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1 h2)) (abs_nonneg _)).trans_eq
        (by ring)
    calc (∫ s in (0 : ℝ)..t, ‖paramVecField α β₁ s (paramTriple α β₂ s) -
          paramVecField α β₂ s (paramTriple α β₂ s)‖)
      _ ≤ ∫ _ in (0 : ℝ)..t, (2 * |α| * T * |β₁ - β₂|) :=
          intervalIntegral.integral_mono_on ht.1 hdiff_i intervalIntegrable_const hpt
      _ ≤ T * (2 * |α| * T * |β₁ - β₂|) := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = 2 * |α| * T ^ 2 * |β₁ - β₂| := by ring
  have hexp : Real.exp (∫ s in (0 : ℝ)..t, max 1 (2 * |α|)) ≤
      Real.exp (max 1 (2 * |α|) * T) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (le_trans zero_le_one (le_max_left _ _)))
  exact hgrt.trans (mul_le_mul hint_diff hexp (Real.exp_nonneg _) (by positivity))

/-! ### Rotated Pendulum Frame and Eq. Observables -/

/-- Rotated longitudinal coordinate `ξ(t, α, β) = X cos β + Y sin β`. -/
noncomputable def paramXi (α β t : ℝ) : ℝ :=
  paramX α β t * Real.cos β + paramY α β t * Real.sin β

/-- Rotated transverse coordinate `η(t, α, β) = Y cos β - X sin β`. -/
noncomputable def paramEta (α β t : ℝ) : ℝ :=
  paramY α β t * Real.cos β - paramX α β t * Real.sin β

/-- Shifted heading angle `ψ(t, α, β) = Θ(t, α, β) - β`. -/
noncomputable def paramPsi (α β t : ℝ) : ℝ :=
  paramTheta α β t - β

lemma paramXi_def (α β t : ℝ) :
    paramXi α β t = paramX α β t * Real.cos β + paramY α β t * Real.sin β := by rfl

lemma paramEta_def (α β t : ℝ) :
    paramEta α β t = paramY α β t * Real.cos β - paramX α β t * Real.sin β := by rfl

lemma paramPsi_def (α β t : ℝ) : paramPsi α β t = paramTheta α β t - β := by rfl

@[simp, grind =] lemma paramXi_zero (α β : ℝ) : paramXi α β 0 = 0 := by simp [paramXi_def]
@[simp, grind =] lemma paramEta_zero (α β : ℝ) : paramEta α β 0 = 0 := by simp [paramEta_def]
@[simp, grind =] lemma paramPsi_zero (α β : ℝ) : paramPsi α β 0 = -β := by simp [paramPsi_def]

theorem continuousOn_paramXi (α β : ℝ) : ContinuousOn (paramXi α β) (Ici 0) :=
  ((continuousOn_paramX α β).mul continuousOn_const).add
    ((continuousOn_paramY α β).mul continuousOn_const)

theorem continuousOn_paramEta (α β : ℝ) : ContinuousOn (paramEta α β) (Ici 0) :=
  ((continuousOn_paramY α β).mul continuousOn_const).sub
    ((continuousOn_paramX α β).mul continuousOn_const)

theorem continuousOn_paramPsi (α β : ℝ) : ContinuousOn (paramPsi α β) (Ici 0) :=
  (continuousOn_paramTheta α β).sub continuousOn_const

theorem paramXi_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramXi α β) (-Real.cos (paramPsi α β t)) (Ici 0) t := by
  have h1 := ((paramX_hasDerivWithinAt α β ht).mul_const (Real.cos β)).add
    ((paramY_hasDerivWithinAt α β ht).mul_const (Real.sin β))
  refine h1.congr_deriv ?_; rw [paramPsi_def, Real.cos_sub]; ring

theorem paramEta_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramEta α β) (-Real.sin (paramPsi α β t)) (Ici 0) t := by
  have h1 := ((paramY_hasDerivWithinAt α β ht).mul_const (Real.cos β)).sub
    ((paramX_hasDerivWithinAt α β ht).mul_const (Real.sin β))
  refine h1.congr_deriv ?_; rw [paramPsi_def, Real.sin_sub]; ring

theorem paramPsi_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramPsi α β) (-α * paramEta α β t) (Ici 0) t :=
  ((paramTheta_hasDerivWithinAt α β ht).sub_const β).congr_deriv (by rw [paramEta_def])

theorem paramXi_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramXi α β) (-Real.cos (paramPsi α β t)) t :=
  (paramXi_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramEta_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramEta α β) (-Real.sin (paramPsi α β t)) t :=
  (paramEta_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramPsi_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramPsi α β) (-α * paramEta α β t) t :=
  (paramPsi_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramPsi_second_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ -α * paramEta α β s) (α * Real.sin (paramPsi α β t)) t :=
  ((paramEta_hasDerivAt α β ht).const_mul (-α)).congr_deriv (by ring)

/-- Radial distance `R(t, α, β) = √(X² + Y²)` in Eq.. -/
noncomputable def paramR (α β t : ℝ) : ℝ :=
  polarRadius (paramX α β t) (paramY α β t)

/-- Cosine of the look angle `cos Σ(t, α, β)` along the parameterized system. -/
noncomputable def paramCosSigma (α β t : ℝ) : ℝ :=
  cosLookAngle (paramX α β t) (paramY α β t) (paramTheta α β t)

/-- Signed sine of the look angle `sin Σ(t, α, β)` along the parameterized system. -/
noncomputable def paramSinSigma (α β t : ℝ) : ℝ :=
  sinLookAngle (paramX α β t) (paramY α β t) (paramTheta α β t)

/-- Look angle `Σ(t, α, β) ∈ [0, π]` in Eq.. -/
noncomputable def paramSigma (α β t : ℝ) : ℝ :=
  lookAngle (paramX α β t) (paramY α β t) (paramTheta α β t)

/-- Control `U(t, α, β) = α (Y cos β - X sin β)` in Eq.. -/
noncomputable def paramU (α β t : ℝ) : ℝ :=
  α * (paramY α β t * Real.cos β - paramX α β t * Real.sin β)

/-- Longitudinal look-angle numerator `N(t, α, β) = -(ξ cos ψ + η sin ψ)`. -/
noncomputable def paramN (α β t : ℝ) : ℝ :=
  -(paramXi α β t * Real.cos (paramPsi α β t) + paramEta α β t * Real.sin (paramPsi α β t))

/-- Transverse look-angle numerator `D(t, α, β) = ξ sin ψ - η cos ψ`. -/
noncomputable def paramD (α β t : ℝ) : ℝ :=
  paramXi α β t * Real.sin (paramPsi α β t) - paramEta α β t * Real.cos (paramPsi α β t)

lemma paramR_def (α β t : ℝ) :
    paramR α β t = polarRadius (paramX α β t) (paramY α β t) := by rfl

lemma paramCosSigma_def (α β t : ℝ) :
    paramCosSigma α β t =
      cosLookAngle (paramX α β t) (paramY α β t) (paramTheta α β t) := by rfl

lemma paramSinSigma_def (α β t : ℝ) :
    paramSinSigma α β t =
      sinLookAngle (paramX α β t) (paramY α β t) (paramTheta α β t) := by rfl

lemma paramSigma_def (α β t : ℝ) :
    paramSigma α β t = lookAngle (paramX α β t) (paramY α β t) (paramTheta α β t) := by rfl

lemma paramU_def (α β t : ℝ) :
    paramU α β t = α * (paramY α β t * Real.cos β - paramX α β t * Real.sin β) := by rfl

lemma paramN_def (α β t : ℝ) :
    paramN α β t =
      -(paramXi α β t * Real.cos (paramPsi α β t) + paramEta α β t * Real.sin (paramPsi α β t)) :=
  by rfl

lemma paramD_def (α β t : ℝ) :
    paramD α β t =
      paramXi α β t * Real.sin (paramPsi α β t) - paramEta α β t * Real.cos (paramPsi α β t) :=
  by rfl

@[simp, grind =] lemma paramR_zero (α β : ℝ) : paramR α β 0 = 0 := by
  simp [paramR_def, polarRadius_def]

@[simp, grind =] lemma paramU_zero (α β : ℝ) : paramU α β 0 = 0 := by simp [paramU_def]
@[simp, grind =] lemma paramN_zero (α β : ℝ) : paramN α β 0 = 0 := by simp [paramN_def]
@[simp, grind =] lemma paramD_zero (α β : ℝ) : paramD α β 0 = 0 := by simp [paramD_def]

lemma paramSigma_eq_arccos (α β t : ℝ) :
    paramSigma α β t = Real.arccos (paramCosSigma α β t) := by
  rw [paramSigma_def, lookAngle_def, paramCosSigma_def]

lemma paramU_eq_mul_paramEta (α β t : ℝ) : paramU α β t = α * paramEta α β t := by rfl

lemma paramX_sq_add_paramY_sq (α β t : ℝ) :
    paramX α β t ^ 2 + paramY α β t ^ 2 = paramXi α β t ^ 2 + paramEta α β t ^ 2 := by
  rw [paramXi_def, paramEta_def]
  have hcs := Real.cos_sq_add_sin_sq β
  linear_combination -(paramX α β t ^ 2 + paramY α β t ^ 2) * hcs

lemma paramR_nonneg (α β t : ℝ) : 0 ≤ paramR α β t := polarRadius_nonneg _ _

lemma paramR_sq (α β t : ℝ) : paramR α β t ^ 2 = paramX α β t ^ 2 + paramY α β t ^ 2 :=
  polarRadius_sq _ _

lemma paramR_eq_sqrt_xi_eta (α β t : ℝ) :
    paramR α β t = Real.sqrt (paramXi α β t ^ 2 + paramEta α β t ^ 2) := by
  rw [paramR_def, polarRadius_def, paramX_sq_add_paramY_sq]

lemma paramN_eq_cartesian (α β t : ℝ) :
    paramN α β t =
      -(paramX α β t * Real.cos (paramTheta α β t) +
        paramY α β t * Real.sin (paramTheta α β t)) := by
  rw [paramN_def, paramXi_def, paramEta_def, paramPsi_def, Real.cos_sub, Real.sin_sub]
  have hcs := Real.cos_sq_add_sin_sq β
  linear_combination -(paramX α β t * Real.cos (paramTheta α β t) +
    paramY α β t * Real.sin (paramTheta α β t)) * hcs

lemma paramD_eq_cartesian (α β t : ℝ) :
    paramD α β t =
      paramX α β t * Real.sin (paramTheta α β t) -
        paramY α β t * Real.cos (paramTheta α β t) := by
  rw [paramD_def, paramXi_def, paramEta_def, paramPsi_def, Real.cos_sub, Real.sin_sub]
  have hcs := Real.cos_sq_add_sin_sq β
  linear_combination (paramX α β t * Real.sin (paramTheta α β t) -
    paramY α β t * Real.cos (paramTheta α β t)) * hcs

lemma paramCosSigma_eq_paramN_div (α β t : ℝ) :
    paramCosSigma α β t = paramN α β t / paramR α β t := by
  rw [paramCosSigma_def, cosLookAngle_def, paramN_eq_cartesian, paramR_def]

lemma paramSinSigma_eq_paramD_div (α β t : ℝ) :
    paramSinSigma α β t = paramD α β t / paramR α β t := by
  rw [paramSinSigma_def, sinLookAngle_def, paramD_eq_cartesian, paramR_def]

lemma paramN_sq_add_paramD_sq (α β t : ℝ) :
    paramN α β t ^ 2 + paramD α β t ^ 2 = paramR α β t ^ 2 := by
  rw [paramN_def, paramD_def, paramR_sq, paramX_sq_add_paramY_sq]
  have hcs := Real.cos_sq_add_sin_sq (paramPsi α β t)
  linear_combination (paramXi α β t ^ 2 + paramEta α β t ^ 2) * hcs

lemma paramEta_eq_neg_paramN_sin_sub_paramD_cos (α β t : ℝ) :
    paramEta α β t =
      -paramN α β t * Real.sin (paramPsi α β t) - paramD α β t * Real.cos (paramPsi α β t) := by
  rw [paramN_def, paramD_def]
  have hcs := Real.cos_sq_add_sin_sq (paramPsi α β t)
  calc paramEta α β t
    _ = paramEta α β t * (Real.cos (paramPsi α β t) ^ 2 + Real.sin (paramPsi α β t) ^ 2) := by
        rw [hcs, mul_one]
    _ = -(-(paramXi α β t * Real.cos (paramPsi α β t) +
          paramEta α β t * Real.sin (paramPsi α β t))) * Real.sin (paramPsi α β t) -
        (paramXi α β t * Real.sin (paramPsi α β t) -
          paramEta α β t * Real.cos (paramPsi α β t)) * Real.cos (paramPsi α β t) := by ring

lemma paramCosSigma_eq_one_iff {α β t : ℝ} (hR : 0 < paramR α β t) :
    paramCosSigma α β t = 1 ↔ paramD α β t = 0 ∧ 0 < paramN α β t := by
  rw [paramCosSigma_eq_paramN_div, div_eq_one_iff_eq hR.ne']
  have hsq := paramN_sq_add_paramD_sq α β t
  exact ⟨fun hNR ↦ ⟨by nlinarith, hNR ▸ hR⟩, fun ⟨hD, hN⟩ ↦ by nlinarith⟩

lemma paramCosSigma_eq_neg_one_iff {α β t : ℝ} (hR : 0 < paramR α β t) :
    paramCosSigma α β t = -1 ↔ paramD α β t = 0 ∧ paramN α β t < 0 := by
  rw [paramCosSigma_eq_paramN_div, div_eq_iff hR.ne']
  have hsq := paramN_sq_add_paramD_sq α β t
  exact ⟨fun hNR ↦ ⟨by nlinarith, by linarith⟩, fun ⟨hD, hN⟩ ↦ by nlinarith⟩

lemma abs_paramCosSigma_lt_one_iff {α β t : ℝ} (hR : 0 < paramR α β t) :
    |paramCosSigma α β t| < 1 ↔ paramD α β t ≠ 0 := by
  rw [paramCosSigma_eq_paramN_div, abs_div, abs_of_pos hR, div_lt_one hR, abs_lt]
  have hsq := paramN_sq_add_paramD_sq α β t
  constructor
  · intro ⟨h1, h2⟩ hD; rw [hD] at hsq; nlinarith
  · intro hD
    have hD2 : 0 < paramD α β t ^ 2 := sq_pos_of_ne_zero hD
    exact ⟨by nlinarith, by nlinarith⟩

theorem continuousOn_paramR (α β : ℝ) : ContinuousOn (paramR α β) (Ici 0) := by
  have hfun : paramR α β = fun s ↦ Real.sqrt (paramX α β s ^ 2 + paramY α β s ^ 2) := by
    ext s; simp [paramR_def, polarRadius_def]
  rw [hfun]
  exact ((continuousOn_paramX α β).pow 2 |>.add ((continuousOn_paramY α β).pow 2)).sqrt

theorem continuousOn_paramU (α β : ℝ) : ContinuousOn (paramU α β) (Ici 0) :=
  continuousOn_const.mul (continuousOn_paramEta α β)

theorem continuousOn_paramN (α β : ℝ) : ContinuousOn (paramN α β) (Ici 0) :=
  (((continuousOn_paramXi α β).mul
    (Real.continuous_cos.comp_continuousOn (continuousOn_paramPsi α β))).add
    ((continuousOn_paramEta α β).mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_paramPsi α β)))).neg

theorem continuousOn_paramD (α β : ℝ) : ContinuousOn (paramD α β) (Ici 0) :=
  ((continuousOn_paramXi α β).mul
    (Real.continuous_sin.comp_continuousOn (continuousOn_paramPsi α β))).sub
    ((continuousOn_paramEta α β).mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_paramPsi α β)))

theorem paramU_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramU α β) (-α * Real.sin (paramPsi α β t)) (Ici 0) t :=
  ((paramEta_hasDerivWithinAt α β ht).const_mul α).congr_deriv (by ring)

theorem paramU_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramU α β) (-α * Real.sin (paramPsi α β t)) t :=
  (paramU_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramN_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramN α β) (1 - paramD α β t * paramU α β t) (Ici 0) t := by
  have h1 := (((paramXi_hasDerivWithinAt α β ht).mul
    (paramPsi_hasDerivWithinAt α β ht).cos).add
    ((paramEta_hasDerivWithinAt α β ht).mul (paramPsi_hasDerivWithinAt α β ht).sin)).neg
  refine h1.congr_deriv ?_
  rw [paramD_def, paramU_eq_mul_paramEta]
  have hcs := Real.cos_sq_add_sin_sq (paramPsi α β t)
  linear_combination hcs

theorem paramN_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramN α β) (1 - paramD α β t * paramU α β t) t :=
  (paramN_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramD_hasDerivWithinAt (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (paramD α β) (paramN α β t * paramU α β t) (Ici 0) t := by
  have h1 := ((paramXi_hasDerivWithinAt α β ht).mul
    (paramPsi_hasDerivWithinAt α β ht).sin).sub
    ((paramEta_hasDerivWithinAt α β ht).mul (paramPsi_hasDerivWithinAt α β ht).cos)
  refine h1.congr_deriv ?_
  rw [paramN_def, paramU_eq_mul_paramEta]; ring

theorem paramD_hasDerivAt (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (paramD α β) (paramN α β t * paramU α β t) t :=
  (paramD_hasDerivWithinAt α β ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem paramR_hasDerivAt {α β t : ℝ} (ht : 0 < t) (hR : 0 < paramR α β t) :
    HasDerivAt (paramR α β) (paramCosSigma α β t) t := by
  have hsum : HasDerivAt (fun s ↦ paramX α β s ^ 2 + paramY α β s ^ 2)
      (-2 * (paramX α β t * Real.cos (paramTheta α β t) +
        paramY α β t * Real.sin (paramTheta α β t))) t :=
    (((paramX_hasDerivAt α β ht).pow 2).add ((paramY_hasDerivAt α β ht).pow 2)).congr_deriv
      (by ring)
  have hpos : paramX α β t ^ 2 + paramY α β t ^ 2 ≠ 0 := by have := paramR_sq α β t; nlinarith
  refine ((hsum.sqrt hpos).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [paramR_def, polarRadius_def])).congr_deriv ?_
  rw [paramCosSigma_eq_paramN_div, paramN_eq_cartesian, paramR_def, polarRadius_def]
  field_simp [hR.ne']

theorem paramCosSigma_hasDerivAt {α β t : ℝ} (ht : 0 < t) (hR : 0 < paramR α β t) :
    HasDerivAt (paramCosSigma α β)
      (paramSinSigma α β t * (paramSinSigma α β t / paramR α β t - paramU α β t)) t := by
  refine (((paramN_hasDerivAt α β ht).div (paramR_hasDerivAt ht hR) hR.ne').congr_of_eventuallyEq
    (Eventually.of_forall (paramCosSigma_eq_paramN_div α β))).congr_deriv ?_
  rw [paramSinSigma_eq_paramD_div, paramCosSigma_eq_paramN_div]
  have hsq := paramN_sq_add_paramD_sq α β t
  field_simp [hR.ne']
  linear_combination -hsq

theorem paramSinSigma_hasDerivAt {α β t : ℝ} (ht : 0 < t) (hR : 0 < paramR α β t) :
    HasDerivAt (paramSinSigma α β)
      (paramCosSigma α β t * (paramU α β t - paramSinSigma α β t / paramR α β t)) t := by
  refine (((paramD_hasDerivAt α β ht).div (paramR_hasDerivAt ht hR) hR.ne').congr_of_eventuallyEq
    (Eventually.of_forall (paramSinSigma_eq_paramD_div α β))).congr_deriv ?_
  rw [paramSinSigma_eq_paramD_div, paramCosSigma_eq_paramN_div]
  field_simp [hR.ne']

theorem paramSigma_hasDerivAt {α β t : ℝ} (ht : 0 < t) (hR : 0 < paramR α β t)
    (hsin : 0 < paramSinSigma α β t) :
    HasDerivAt (paramSigma α β) (paramU α β t - paramSinSigma α β t / paramR α β t) t := by
  have hD_ne : paramD α β t ≠ 0 := by
    rw [paramSinSigma_eq_paramD_div] at hsin
    intro h0; rw [h0, zero_div] at hsin; exact lt_irrefl 0 hsin
  have hlt := abs_lt.mp ((abs_paramCosSigma_lt_one_iff hR).mpr hD_ne)
  have h1 := ((Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp t
    (paramCosSigma_hasDerivAt ht hR)).congr_of_eventuallyEq
      (Eventually.of_forall (paramSigma_eq_arccos α β))
  refine h1.congr_deriv ?_
  have h1m : 1 - paramCosSigma α β t ^ 2 = paramSinSigma α β t ^ 2 := by
    rw [paramCosSigma_eq_paramN_div, paramSinSigma_eq_paramD_div]
    have hsq := paramN_sq_add_paramD_sq α β t
    field_simp [hR.ne']; linarith
  rw [h1m, Real.sqrt_sq hsin.le]
  field_simp [hsin.ne']; ring

/-- Exact integral formula for `paramD`: `D(t) = ∫₀ᵗ sin(ψ(s) - ψ(t)) ds`. -/
theorem paramD_eq_integral (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramD α β t = ∫ s in (0 : ℝ)..t, Real.sin (paramPsi α β s - paramPsi α β t) := by
  have hpsi : ContinuousOn (paramPsi α β) (Icc 0 t) :=
    (continuousOn_paramPsi α β).mono Icc_subset_Ici_self
  have hc_int : IntervalIntegrable (fun s ↦ Real.cos (paramPsi α β s)) volume 0 t :=
    (Real.continuous_cos.comp_continuousOn hpsi).intervalIntegrable_of_Icc ht
  have hs_int : IntervalIntegrable (fun s ↦ Real.sin (paramPsi α β s)) volume 0 t :=
    (Real.continuous_sin.comp_continuousOn hpsi).intervalIntegrable_of_Icc ht
  have hc_neg : IntervalIntegrable (fun s ↦ -Real.cos (paramPsi α β s)) volume 0 t :=
    ((Real.continuous_cos.comp_continuousOn hpsi).neg).intervalIntegrable_of_Icc ht
  have hs_neg : IntervalIntegrable (fun s ↦ -Real.sin (paramPsi α β s)) volume 0 t :=
    ((Real.continuous_sin.comp_continuousOn hpsi).neg).intervalIntegrable_of_Icc ht
  have hxi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((continuousOn_paramXi α β).mono Icc_subset_Ici_self)
    (fun s hs ↦ paramXi_hasDerivAt α β hs.1) hc_neg
  have heta := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((continuousOn_paramEta α β).mono Icc_subset_Ici_self)
    (fun s hs ↦ paramEta_hasDerivAt α β hs.1) hs_neg
  rw [paramXi_zero, sub_zero] at hxi
  rw [paramEta_zero, sub_zero] at heta
  rw [paramD_def, ← hxi, ← heta]
  have hrew : (fun s ↦ Real.sin (paramPsi α β s - paramPsi α β t)) =
      fun s ↦ Real.sin (paramPsi α β s) * Real.cos (paramPsi α β t) -
        Real.cos (paramPsi α β s) * Real.sin (paramPsi α β t) := by
    ext s; exact Real.sin_sub _ _
  rw [hrew, intervalIntegral.integral_sub (hs_int.mul_const _) (hc_int.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp only [intervalIntegral.integral_neg]; ring

/-! ### Degenerate Endpoints (`β = 0` and `β = π`) -/

private lemma param_at_endpoint {α β : ℝ} (hsin : Real.sin β = 0) {t : ℝ} (ht : 0 ≤ t) :
    paramX α β t = -t ∧ paramY α β t = 0 ∧ paramTheta α β t = 0 := by
  have hu := paramTriple_unique (α := α) (β := β) ht
    continuous_neg.continuousOn continuousOn_const continuousOn_const (by simp) rfl rfl
    (fun s _ ↦ ((hasDerivAt_id s).neg).congr_deriv (by simp))
    (fun s _ ↦ (hasDerivAt_const s 0).congr_deriv (by simp))
    (fun s _ ↦ (hasDerivAt_const s 0).congr_deriv (by simp [hsin]))
    t ⟨ht, le_rfl⟩
  exact ⟨hu.1.symm, hu.2.1.symm, hu.2.2.symm⟩

private lemma param_at_endpoint_obs {α β : ℝ} (hsin : Real.sin β = 0) {t : ℝ} (ht : 0 < t) :
    paramR α β t = t ∧ paramCosSigma α β t = 1 ∧ paramSinSigma α β t = 0 ∧
      paramSigma α β t = 0 ∧ paramU α β t = 0 := by
  obtain ⟨hx, hy, hth⟩ := param_at_endpoint (α := α) hsin ht.le
  have hR : paramR α β t = t := by
    rw [paramR_def, polarRadius_def, hx, hy]; simp [Real.sqrt_sq ht.le]
  have hcos : paramCosSigma α β t = 1 := by
    rw [paramCosSigma_eq_paramN_div, paramN_eq_cartesian, hx, hy, hth, hR]; simp [ht.ne']
  have hsin_s : paramSinSigma α β t = 0 := by
    rw [paramSinSigma_eq_paramD_div, paramD_eq_cartesian, hx, hy, hth, hR]; simp
  refine ⟨hR, hcos, hsin_s, by rw [paramSigma_eq_arccos, hcos, Real.arccos_one], ?_⟩
  simp [paramU_def, hx, hy, hsin]

theorem param_at_zero (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramX α 0 t = -t ∧ paramY α 0 t = 0 ∧ paramTheta α 0 t = 0 :=
  param_at_endpoint Real.sin_zero ht

theorem param_at_zero_obs (α : ℝ) {t : ℝ} (ht : 0 < t) :
    paramR α 0 t = t ∧ paramCosSigma α 0 t = 1 ∧ paramSinSigma α 0 t = 0 ∧
      paramSigma α 0 t = 0 ∧ paramU α 0 t = 0 :=
  param_at_endpoint_obs Real.sin_zero ht

theorem param_at_pi (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    paramX α Real.pi t = -t ∧ paramY α Real.pi t = 0 ∧ paramTheta α Real.pi t = 0 :=
  param_at_endpoint Real.sin_pi ht

theorem param_at_pi_obs (α : ℝ) {t : ℝ} (ht : 0 < t) :
    paramR α Real.pi t = t ∧ paramCosSigma α Real.pi t = 1 ∧ paramSinSigma α Real.pi t = 0 ∧
      paramSigma α Real.pi t = 0 ∧ paramU α Real.pi t = 0 :=
  param_at_endpoint_obs Real.sin_pi ht

/-! ### Pendulum Energy Conservation and Uniqueness -/

/-- Energy conservation along the pendulum ODE `ψ' = -α η, η' = -sin ψ`:
`(α η(t))² / 2 + α cos(ψ(t)) = α cos β` for all `t ≥ 0`. -/
theorem pendulum_energy (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (α * paramEta α β t) ^ 2 / 2 + α * Real.cos (paramPsi α β t) = α * Real.cos β := by
  let E : ℝ → ℝ := fun s ↦ (α * paramEta α β s) ^ 2 / 2 + α * Real.cos (paramPsi α β s)
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (((continuousOn_const.mul (continuousOn_paramEta α β)).pow 2).div_const 2 |>.add
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        (continuousOn_paramPsi α β)))).mono Icc_subset_Ici_self
  have hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E 0 s := fun s hs ↦
    ((((paramEta_hasDerivAt α β hs.1).const_mul α).pow 2).div_const 2 |>.add
      ((paramPsi_hasDerivAt α β hs.1).cos.const_mul α)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hE_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hE0 : E 0 = α * Real.cos β := by simp [E, paramEta_zero, paramPsi_zero, Real.cos_neg]
  dsimp only [E] at hftc hE0
  linarith

theorem paramEta_sq_eq {α β t : ℝ} (hα : α ≠ 0) (ht : 0 ≤ t) :
    paramEta α β t ^ 2 = 2 * (Real.cos β - Real.cos (paramPsi α β t)) / α := by
  have he := pendulum_energy α β ht
  field_simp [hα]
  apply mul_left_cancel₀ hα
  linear_combination 2 * he

/-- Uniqueness of solutions to the 2D pendulum subsystem `(ψ', η') = (-α η, -sin ψ)` on
`[a, b]` from initial state at `a`. -/
theorem pendulum_eqOn_of_eq {α a b : ℝ} (hab : a ≤ b) {ψ₁ η₁ ψ₂ η₂ : ℝ → ℝ}
    (hψ₁ : ContinuousOn ψ₁ (Icc a b)) (hη₁ : ContinuousOn η₁ (Icc a b))
    (hψ₂ : ContinuousOn ψ₂ (Icc a b)) (hη₂ : ContinuousOn η₂ (Icc a b))
    (haψ : ψ₁ a = ψ₂ a) (haη : η₁ a = η₂ a)
    (hdψ₁ : ∀ s ∈ Ioo a b, HasDerivAt ψ₁ (-α * η₁ s) s)
    (hdη₁ : ∀ s ∈ Ioo a b, HasDerivAt η₁ (-Real.sin (ψ₁ s)) s)
    (hdψ₂ : ∀ s ∈ Ioo a b, HasDerivAt ψ₂ (-α * η₂ s) s)
    (hdη₂ : ∀ s ∈ Ioo a b, HasDerivAt η₂ (-Real.sin (ψ₂ s)) s) :
    ∀ s ∈ Icc a b, ψ₁ s = ψ₂ s ∧ η₁ s = η₂ s := by
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (-α * p.2, -Real.sin p.1)
  have hf : ODE.IsCaratheodoryLipschitzOn f a b (fun _ ↦ max |α| 1) := by
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ le_trans zero_le_one (le_max_right _ _),
      fun _ ↦ aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ p₁ p₂ ↦ ?_⟩
    have hn1 : |p₁.1 - p₂.1| ≤ ‖p₁ - p₂‖ := by simp [Real.norm_eq_abs, Prod.norm_def]
    have hn2 : |p₁.2 - p₂.2| ≤ ‖p₁ - p₂‖ := by simp [Real.norm_eq_abs, Prod.norm_def]
    have h1 : |-α * p₁.2 - (-α * p₂.2)| ≤ max |α| 1 * ‖p₁ - p₂‖ := by
      rw [show -α * p₁.2 - (-α * p₂.2) = -α * (p₁.2 - p₂.2) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h2 : |-Real.sin p₁.1 - (-Real.sin p₂.1)| ≤ max |α| 1 * ‖p₁ - p₂‖ := by
      have hlip := Real.lipschitzWith_sin.dist_le_mul p₁.1 p₂.1
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      rw [neg_sub_neg, abs_sub_comm]
      exact hlip.trans (hn1.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)))
    change max ‖-α * p₁.2 - (-α * p₂.2)‖ ‖-Real.sin p₁.1 - (-Real.sin p₂.1)‖ ≤ _
    simp only [Real.norm_eq_abs]; exact max_le h1 h2
  let z₁ : ℝ → ℝ × ℝ := fun s ↦ (ψ₁ s, η₁ s)
  let z₂ : ℝ → ℝ × ℝ := fun s ↦ (ψ₂ s, η₂ s)
  have hsol : ∀ {ψ η : ℝ → ℝ}, ContinuousOn ψ (Icc a b) → ContinuousOn η (Icc a b) →
      (∀ s ∈ Ioo a b, HasDerivAt ψ (-α * η s) s) →
      (∀ s ∈ Ioo a b, HasDerivAt η (-Real.sin (ψ s)) s) →
      ∀ t ∈ Icc a b, (ψ t, η t) = (ψ a, η a) + ∫ s in a..t, f s (ψ s, η s) := by
    intro ψ η hψ hη hdψ hdη t ht
    have hfc : ContinuousOn (fun s ↦ f s (ψ s, η s)) (Icc a b) :=
      (continuousOn_const.mul hη).prodMk (Real.continuous_sin.comp_continuousOn hψ).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hψ.prodMk hη).mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hasDerivAt_prodMk (hdψ s ⟨hs.1, hs.2.trans_le ht.2⟩)
        (hdη s ⟨hs.1, hs.2.trans_le ht.2⟩))
      ((hfc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    calc (ψ t, η t) = (ψ a, η a) + ((ψ t, η t) - (ψ a, η a)) := by abel
      _ = (ψ a, η a) + ∫ s in a..t, f s (ψ s, η s) := by rw [← hftc]
  have hz₂_int : IntegrableOn (fun s ↦ f s (z₂ s)) (Icc a b) :=
    ((continuousOn_const.mul hη₂).prodMk
      (Real.continuous_sin.comp_continuousOn hψ₂).neg).integrableOn_Icc
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hf (hψ₁.prodMk hη₁) (hψ₂.prodMk hη₂)
    hz₂_int (hsol hψ₁ hη₁ hdψ₁ hdη₁) (hsol hψ₂ hη₂ hdψ₂ hdη₂)
  intro s hs
  have hgrs := hgr s hs
  have ha_eq : z₁ a = z₂ a := by simp [z₁, z₂, haψ, haη]
  change ‖z₁ s - z₂ s‖ ≤ (‖z₁ a - z₂ a‖ + ∫ τ in a..s, ‖f τ (z₂ τ) - f τ (z₂ τ)‖) *
    Real.exp (∫ τ in a..s, max |α| 1) at hgrs
  rw [ha_eq, sub_self, norm_zero, zero_add] at hgrs
  have hzero_int : (∫ τ in a..s, ‖f τ (z₂ τ) - f τ (z₂ τ)‖) = 0 := by simp
  rw [hzero_int, zero_mul] at hgrs
  have h0 : z₁ s = z₂ s := sub_eq_zero.mp (norm_le_zero_iff.mp hgrs)
  exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩

end Papers.arxiv_2201_02021
