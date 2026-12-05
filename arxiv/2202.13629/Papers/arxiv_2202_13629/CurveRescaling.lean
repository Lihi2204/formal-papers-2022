module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cheng, Jiahui Hong, "Local strict
   singular characteristics II: existence for stationary equation on $\mathbb{R}^2$",
   arXiv:2202.13629, https://arxiv.org/abs/2202.13629. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.MetricSpace.Arclength.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Appendix A: Arc-Length Rescaling of Lipschitz Curves and Right-Derivative ODEs

This module formalizes Appendix A of Wei Cheng and Jiahui Hong, *Local strict singular
characteristics II: existence for stationary equation on $\mathbb{R}^2$*, establishing:

1. Maximal constant-value intervals `[flatLeftTime γ t, flatRightTime γ τ₀ t]` and the arc-length
   functional `curveLengthOn γ t₁ t₂` on `[0, τ₀]`, together with their partition, additivity,
   level-set characterization, and right-convergence properties.
2. The unit-speed arc-length reparameterization `arcLengthReparam γ τ₀` (via
   `naturalParameterization`), proving it is `1`-Lipschitz with
   `‖deriv (arcLengthReparam γ τ₀) s‖ = 1` almost everywhere on `[0, curveLengthOn γ 0 τ₀]`.
3. Transfer of right-continuity and right-secant direction limits from `γ` at
   `flatRightTime γ τ₀ t` to `HasDerivWithinAt (arcLengthReparam γ τ₀)
   (f (arcLengthReparam γ τ₀ s)) (Set.Ici s) s`.
4. Existence of a `b₂`-Lipschitz, `b₁`-steeply increasing solution `x : ℝ → ℝ` on `[0, a / b₂]`
   to the forward-time differential equation `x'₊(t) = f(x(t))` with `x(0) = 0` for right-continuous
   `f : [0, a] → [b₁, b₂]`, via Arzelà–Ascoli compactness of Euler polygons.

All theorems are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval BoundedContinuousFunction

namespace Papers.arxiv_2202_13629

/-! ### Section 1: Flat-Interval Endpoints and Curve Length -/

/-- Left endpoint $\tau_1(t)$ of the maximal interval containing $t$ on which $\gamma$ is constant
with value $\gamma(t)$. -/
noncomputable def flatLeftTime {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  sInf {τ ∈ Set.Icc (0 : ℝ) t | ∀ r ∈ Set.Icc τ t, γ r = γ t}

/-- Definitional unfolding of `flatLeftTime`. -/
theorem flatLeftTime_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    flatLeftTime γ t = sInf {τ ∈ Set.Icc (0 : ℝ) t | ∀ r ∈ Set.Icc τ t, γ r = γ t} := by
  unfold flatLeftTime; rfl

/-- Right endpoint $\tau_2(t)$ of the maximal interval containing $t$ on which $\gamma$ is constant
with value $\gamma(t)$. -/
noncomputable def flatRightTime {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ₀ t : ℝ) : ℝ :=
  sSup {τ ∈ Set.Icc t τ₀ | ∀ r ∈ Set.Icc t τ, γ r = γ t}

/-- Definitional unfolding of `flatRightTime`. -/
theorem flatRightTime_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ₀ t : ℝ) :
    flatRightTime γ τ₀ t = sSup {τ ∈ Set.Icc t τ₀ | ∀ r ∈ Set.Icc t τ, γ r = γ t} := by
  unfold flatRightTime; rfl

/-- Arc length $l(t_1, t_2)$ of the restriction of $\gamma$ to $[t_1, t_2]$. -/
noncomputable def curveLengthOn {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) : ℝ :=
  (eVariationOn γ (Set.Icc t₁ t₂)).toReal

/-- Definitional unfolding of `curveLengthOn`. -/
theorem curveLengthOn_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    curveLengthOn γ t₁ t₂ = (eVariationOn γ (Set.Icc t₁ t₂)).toReal := by
  unfold curveLengthOn; rfl

private def leftFlatSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set ℝ :=
  {τ ∈ Set.Icc (0 : ℝ) t | ∀ r ∈ Set.Icc τ t, γ r = γ t}

private def rightFlatSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ₀ t : ℝ) : Set ℝ :=
  {τ ∈ Set.Icc t τ₀ | ∀ r ∈ Set.Icc t τ, γ r = γ t}

private lemma self_mem_leftFlatSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : 0 ≤ t) : t ∈ leftFlatSet γ t := by
  refine ⟨⟨ht, le_rfl⟩, fun r hr ↦ ?_⟩
  rw [le_antisymm hr.2 hr.1]

private lemma self_mem_rightFlatSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {τ₀ t : ℝ}
    (ht : t ≤ τ₀) : t ∈ rightFlatSet γ τ₀ t := by
  refine ⟨⟨le_rfl, ht⟩, fun r hr ↦ ?_⟩
  rw [le_antisymm hr.2 hr.1]

/-- For `0 ≤ t`, `0 ≤ flatLeftTime γ t`. -/
theorem flatLeftTime_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} :
    0 ≤ flatLeftTime γ t :=
  Real.sInf_nonneg fun _ h ↦ h.1.1

/-- For `0 ≤ t`, `flatLeftTime γ t ≤ t`. -/
theorem flatLeftTime_le {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    flatLeftTime γ t ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1.1⟩ (self_mem_leftFlatSet γ ht)

/-- For `t ≤ τ₀`, `t ≤ flatRightTime γ τ₀ t`. -/
theorem le_flatRightTime {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {τ₀ t : ℝ} (ht : t ≤ τ₀) :
    t ≤ flatRightTime γ τ₀ t :=
  le_csSup ⟨τ₀, fun _ h ↦ h.1.2⟩ (self_mem_rightFlatSet γ ht)

/-- For `t ≤ τ₀`, `flatRightTime γ τ₀ t ≤ τ₀`. -/
theorem flatRightTime_le {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {τ₀ t : ℝ} (ht : t ≤ τ₀) :
    flatRightTime γ τ₀ t ≤ τ₀ :=
  csSup_le ⟨t, self_mem_rightFlatSet γ ht⟩ fun _ h ↦ h.1.2

private lemma flatLeftTime_mem_leftFlatSet {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ₀) :
    flatLeftTime γ t ∈ leftFlatSet γ t := by
  have h0 : 0 ≤ flatLeftTime γ t := flatLeftTime_nonneg γ
  have hle : flatLeftTime γ t ≤ t := flatLeftTime_le γ ht.1
  refine ⟨⟨h0, hle⟩, fun r hr ↦ ?_⟩
  rcases hr.1.eq_or_lt with rfl | hlt
  · rcases hle.eq_or_lt with heq | hlt'
    · rw [heq]
    · have hconst : ∀ u ∈ Set.Ioc (flatLeftTime γ t) t, γ u = γ t := by
        intro u hu
        obtain ⟨τ, hτ, hτu⟩ := exists_lt_of_csInf_lt ⟨t, self_mem_leftFlatSet γ ht.1⟩ hu.1
        exact hτ.2 u ⟨hτu.le, hu.2⟩
      have hmem : flatLeftTime γ t ∈ Set.Icc 0 τ₀ := ⟨h0, hle.trans ht.2⟩
      have hsub : Set.Ioc (flatLeftTime γ t) t ⊆ Set.Icc 0 τ₀ :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc h0 ht.2)
      have hlim : Tendsto γ (nhdsWithin (flatLeftTime γ t) (Set.Ioc (flatLeftTime γ t) t))
          (nhds (γ (flatLeftTime γ t))) :=
        (hγ.continuousOn.continuousWithinAt hmem).mono hsub
      have hlim' : Tendsto γ (nhdsWithin (flatLeftTime γ t) (Set.Ioc (flatLeftTime γ t) t))
          (nhds (γ t)) :=
        tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦
          (hconst u hu).symm)
      have hne : NeBot (nhdsWithin (flatLeftTime γ t) (Set.Ioc (flatLeftTime γ t) t)) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioc hlt'.ne]; exact Set.left_mem_Icc.mpr hlt'.le)
      exact tendsto_nhds_unique hlim hlim'
  · obtain ⟨τ, hτ, hτr⟩ := exists_lt_of_csInf_lt ⟨t, self_mem_leftFlatSet γ ht.1⟩ hlt
    exact hτ.2 r ⟨hτr.le, hr.2⟩

private lemma flatRightTime_mem_rightFlatSet {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ₀) :
    flatRightTime γ τ₀ t ∈ rightFlatSet γ τ₀ t := by
  have hge : t ≤ flatRightTime γ τ₀ t := le_flatRightTime γ ht.2
  have hle : flatRightTime γ τ₀ t ≤ τ₀ := flatRightTime_le γ ht.2
  have hne_set : (rightFlatSet γ τ₀ t).Nonempty := ⟨t, self_mem_rightFlatSet γ ht.2⟩
  refine ⟨⟨hge, hle⟩, fun r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with rfl | hlt
  · rcases hge.eq_or_lt with heq | hlt'
    · rw [← heq]
    · have hconst : ∀ u ∈ Set.Ico t (flatRightTime γ τ₀ t), γ u = γ t := by
        intro u hu
        obtain ⟨τ, hτ, huτ⟩ := exists_lt_of_lt_csSup hne_set hu.2
        exact hτ.2 u ⟨hu.1, huτ.le⟩
      have hmem : flatRightTime γ τ₀ t ∈ Set.Icc 0 τ₀ := ⟨ht.1.trans hge, hle⟩
      have hsub : Set.Ico t (flatRightTime γ τ₀ t) ⊆ Set.Icc 0 τ₀ :=
        Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ht.1 hle)
      have hlim : Tendsto γ (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ico t (flatRightTime γ τ₀ t)))
          (nhds (γ (flatRightTime γ τ₀ t))) :=
        (hγ.continuousOn.continuousWithinAt hmem).mono hsub
      have hlim' : Tendsto γ (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ico t (flatRightTime γ τ₀ t)))
          (nhds (γ t)) :=
        tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦
          (hconst u hu).symm)
      have hne : NeBot (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ico t (flatRightTime γ τ₀ t))) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hlt'.ne]; exact Set.right_mem_Icc.mpr hlt'.le)
      exact tendsto_nhds_unique hlim hlim'
  · obtain ⟨τ, hτ, hrτ⟩ := exists_lt_of_lt_csSup hne_set hlt
    exact hτ.2 r ⟨hr.1, hrτ.le⟩

/-- A Lipschitz curve `γ` on `[0, τ₀]` is constant on `[flatLeftTime γ t, flatRightTime γ τ₀ t]`. -/
theorem eq_of_mem_flatInterval {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t r : ℝ} (ht : t ∈ Set.Icc 0 τ₀)
    (hr : r ∈ Set.Icc (flatLeftTime γ t) (flatRightTime γ τ₀ t)) :
    γ r = γ t := by
  rcases le_total r t with hrt | htr
  · exact (flatLeftTime_mem_leftFlatSet hγ ht).2 r ⟨hr.1, hrt⟩
  · exact (flatRightTime_mem_rightFlatSet hγ ht).2 r ⟨htr, hr.2⟩

/-- Arc length `curveLengthOn γ t₁ t₂` is always non-negative. -/
theorem curveLengthOn_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    0 ≤ curveLengthOn γ t₁ t₂ :=
  ENNReal.toReal_nonneg

private lemma eVariationOn_Icc_le_of_lipschitzOnWith {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ τ₀) :
    eVariationOn γ (Set.Icc t₁ t₂) ≤ ENNReal.ofReal (κ * (t₂ - t₁)) := by
  have hlip : LipschitzOnWith κ γ (Set.Icc t₁ t₂) :=
    hγ.mono (Set.Icc_subset_Icc ht₁ ht₂)
  have hid : eVariationOn id (Set.Icc t₁ t₂) = ENNReal.ofReal (t₂ - t₁) := by
    simp
  calc eVariationOn γ (Set.Icc t₁ t₂)
      = eVariationOn (γ ∘ id) (Set.Icc t₁ t₂) := rfl
    _ ≤ (κ : ℝ≥0∞) * eVariationOn id (Set.Icc t₁ t₂) :=
        hlip.comp_eVariationOn_le (Set.mapsTo_id _)
    _ = (κ : ℝ≥0∞) * ENNReal.ofReal (t₂ - t₁) := by rw [hid]
    _ = ENNReal.ofReal (κ * (t₂ - t₁)) := by
        rw [ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma boundedVariationOn_Icc_of_lipschitzOnWith {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ τ₀) :
    BoundedVariationOn γ (Set.Icc t₁ t₂) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVariationOn_Icc_le_of_lipschitzOnWith hγ ht₁ ht₂)

/-- For a `κ`-Lipschitz curve on `[0, τ₀]`, `curveLengthOn γ t₁ t₂ ≤ κ * (t₂ - t₁)`. -/
theorem curveLengthOn_le {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ τ₀) :
    curveLengthOn γ t₁ t₂ ≤ κ * (t₂ - t₁) := by
  have _ := hτ₀
  calc curveLengthOn γ t₁ t₂
      ≤ (ENNReal.ofReal (κ * (t₂ - t₁))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eVariationOn_Icc_le_of_lipschitzOnWith hγ ht₁ ht₂)
    _ = κ * (t₂ - t₁) :=
        ENNReal.toReal_ofReal (mul_nonneg κ.coe_nonneg (sub_nonneg.mpr ht₁₂))

/-- Euclidean chord distance is bounded above by arc length on `[t₁, t₂]`. -/
theorem norm_sub_le_curveLengthOn {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ τ₀) :
    ‖γ t₂ - γ t₁‖ ≤ curveLengthOn γ t₁ t₂ := by
  have _ := hτ₀
  have hbv : BoundedVariationOn γ (Set.Icc t₁ t₂) :=
    boundedVariationOn_Icc_of_lipschitzOnWith hγ ht₁ ht₂
  rw [norm_sub_rev, ← dist_eq_norm, dist_edist]
  exact ENNReal.toReal_mono hbv
    (eVariationOn.edist_le γ (Set.left_mem_Icc.mpr ht₁₂) (Set.right_mem_Icc.mpr ht₁₂))

private lemma curveLengthOn_eq_variationOnFromTo {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) {τ₀ t : ℝ} (ht₀ : 0 ≤ t) (htτ : t ≤ τ₀) :
    curveLengthOn γ 0 t = variationOnFromTo γ (Set.Icc 0 τ₀) 0 t := by
  rw [variationOnFromTo.eq_of_le γ (Set.Icc 0 τ₀) ht₀,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc le_rfl htτ)]
  rfl

/-! ### Section 2: Lemma A.1 (`lem:tau and l`) -/

/-- Two maximal flat intervals `[flatLeftTime γ tᵢ, flatRightTime γ τ₀ tᵢ]` either are
disjoint or coincide. -/
theorem flatInterval_disjoint_or_eq {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 τ₀) (ht₂ : t₂ ∈ Set.Icc 0 τ₀) :
    (Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁) ∩
        Set.Icc (flatLeftTime γ t₂) (flatRightTime γ τ₀ t₂)).Nonempty ↔
      Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁) =
        Set.Icc (flatLeftTime γ t₂) (flatRightTime γ τ₀ t₂) := by
  have _ := hτ₀
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    have hγeq : γ t₁ = γ t₂ :=
      (eq_of_mem_flatInterval hγ ht₁ hx₁).symm.trans (eq_of_mem_flatInterval hγ ht₂ hx₂)
    have hleft_le : ∀ {a b : ℝ}, a ∈ Set.Icc 0 τ₀ → b ∈ Set.Icc 0 τ₀ →
        (Set.Icc (flatLeftTime γ a) (flatRightTime γ τ₀ a) ∩
          Set.Icc (flatLeftTime γ b) (flatRightTime γ τ₀ b)).Nonempty →
        γ a = γ b → flatLeftTime γ a ≤ flatLeftTime γ b := by
      intro a b ha hb ⟨y, hy₁, hy₂⟩ hab
      have hmin_mem : min (flatLeftTime γ a) (flatLeftTime γ b) ∈ leftFlatSet γ a := by
        refine ⟨⟨le_min (flatLeftTime_nonneg γ) (flatLeftTime_nonneg γ),
          (min_le_left _ _).trans (flatLeftTime_le γ ha.1)⟩, fun r hr ↦ ?_⟩
        rcases le_total (flatLeftTime γ a) r with har | hra
        · exact (flatLeftTime_mem_leftFlatSet hγ ha).2 r ⟨har, hr.2⟩
        · rcases min_le_iff.mp hr.1 with h1 | h2
          · rw [le_antisymm hra h1]
            exact (flatLeftTime_mem_leftFlatSet hγ ha).2 (flatLeftTime γ a)
              ⟨le_rfl, flatLeftTime_le γ ha.1⟩
          · exact (eq_of_mem_flatInterval hγ hb ⟨h2, hra.trans (hy₁.1.trans hy₂.2)⟩).trans hab.symm
      have hbdd_lo : BddBelow (leftFlatSet γ a) := ⟨0, fun _ h ↦ h.1.1⟩
      exact (csInf_le hbdd_lo hmin_mem).trans (min_le_right _ _)
    have hright_ge : ∀ {a b : ℝ}, a ∈ Set.Icc 0 τ₀ → b ∈ Set.Icc 0 τ₀ →
        (Set.Icc (flatLeftTime γ a) (flatRightTime γ τ₀ a) ∩
          Set.Icc (flatLeftTime γ b) (flatRightTime γ τ₀ b)).Nonempty →
        γ a = γ b → flatRightTime γ τ₀ b ≤ flatRightTime γ τ₀ a := by
      intro a b ha hb ⟨y, hy₁, hy₂⟩ hab
      have hbdd : BddAbove (rightFlatSet γ τ₀ a) := ⟨τ₀, fun _ h ↦ h.1.2⟩
      have hmax_mem : max (flatRightTime γ τ₀ a) (flatRightTime γ τ₀ b) ∈ rightFlatSet γ τ₀ a := by
        refine ⟨⟨(le_flatRightTime γ ha.2).trans (le_max_left _ _),
          max_le (flatRightTime_le γ ha.2) (flatRightTime_le γ hb.2)⟩, fun r hr ↦ ?_⟩
        rcases le_total r (flatRightTime γ τ₀ a) with hra | har
        · exact (flatRightTime_mem_rightFlatSet hγ ha).2 r ⟨hr.1, hra⟩
        · rcases le_max_iff.mp hr.2 with h1 | h2
          · rw [le_antisymm h1 har]
            exact (flatRightTime_mem_rightFlatSet hγ ha).2 (flatRightTime γ τ₀ a)
              ⟨le_flatRightTime γ ha.2, le_rfl⟩
          · exact (eq_of_mem_flatInterval hγ hb ⟨(hy₂.1.trans hy₁.2).trans har, h2⟩).trans hab.symm
      exact (le_max_right _ _).trans (le_csSup hbdd hmax_mem)
    have h12 : (Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁) ∩
        Set.Icc (flatLeftTime γ t₂) (flatRightTime γ τ₀ t₂)).Nonempty := ⟨x, hx₁, hx₂⟩
    have h21 : (Set.Icc (flatLeftTime γ t₂) (flatRightTime γ τ₀ t₂) ∩
        Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁)).Nonempty := ⟨x, hx₂, hx₁⟩
    congr 1
    · exact le_antisymm (hleft_le ht₁ ht₂ h12 hγeq) (hleft_le ht₂ ht₁ h21 hγeq.symm)
    · exact le_antisymm (hright_ge ht₂ ht₁ h21 hγeq.symm) (hright_ge ht₁ ht₂ h12 hγeq)
  · intro heq
    rw [← heq]
    exact ⟨t₁, ⟨flatLeftTime_le γ ht₁.1, le_flatRightTime γ ht₁.2⟩,
      ⟨flatLeftTime_le γ ht₁.1, le_flatRightTime γ ht₁.2⟩⟩

/-- Arc length is additive over adjacent subintervals of `[0, τ₀]`. -/
theorem curveLengthOn_add {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ t₃ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃) (ht₃ : t₃ ≤ τ₀) :
    curveLengthOn γ t₁ t₃ = curveLengthOn γ t₁ t₂ + curveLengthOn γ t₂ t₃ := by
  have _ := hτ₀
  have hbv₁ : BoundedVariationOn γ (Set.Icc t₁ t₂) :=
    boundedVariationOn_Icc_of_lipschitzOnWith hγ ht₁ (ht₂₃.trans ht₃)
  have hbv₂ : BoundedVariationOn γ (Set.Icc t₂ t₃) :=
    boundedVariationOn_Icc_of_lipschitzOnWith hγ (ht₁.trans ht₁₂) ht₃
  have hadd : eVariationOn γ (Set.Icc t₁ t₂) + eVariationOn γ (Set.Icc t₂ t₃) =
      eVariationOn γ (Set.Icc t₁ t₃) := by
    simpa using eVariationOn.Icc_add_Icc (s := Set.univ) γ ht₁₂ ht₂₃
  simp only [curveLengthOn]
  rw [← ENNReal.toReal_add hbv₁ hbv₂, hadd]

/-- Two times `t₁, t₂ ∈ [0, τ₀]` have equal cumulative arc length from `0` if and only if their
maximal flat intervals coincide. -/
theorem curveLengthOn_zero_eq_iff {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 τ₀) (ht₂ : t₂ ∈ Set.Icc 0 τ₀) :
    curveLengthOn γ 0 t₁ = curveLengthOn γ 0 t₂ ↔
      Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁) =
        Set.Icc (flatLeftTime γ t₂) (flatRightTime γ τ₀ t₂) := by
  wlog h₁₂ : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [eq_comm, this ht₂ ht₁ (le_of_not_ge h₁₂), eq_comm]
  rw [curveLengthOn_add hτ₀ hγ le_rfl ht₁.1 h₁₂ ht₂.2, left_eq_add]
  have hbv : BoundedVariationOn γ (Set.Icc t₁ t₂) :=
    boundedVariationOn_Icc_of_lipschitzOnWith hγ ht₁.1 ht₂.2
  have hbdd : BddAbove (rightFlatSet γ τ₀ t₁) := ⟨τ₀, fun _ h ↦ h.1.2⟩
  constructor
  · intro hlen
    simp only [curveLengthOn, ENNReal.toReal_eq_zero_iff] at hlen
    have hvar0 : eVariationOn γ (Set.Icc t₁ t₂) = 0 := by
      rcases hlen with h0 | htop
      · exact h0
      · exact absurd htop hbv
    have hconst : ∀ r ∈ Set.Icc t₁ t₂, γ r = γ t₁ := by
      intro r hr
      exact edist_eq_zero.mp ((eVariationOn.eq_zero_iff γ).mp hvar0 r hr t₁
        (Set.left_mem_Icc.mpr h₁₂))
    have ht₂_mem : t₂ ∈ rightFlatSet γ τ₀ t₁ := ⟨⟨h₁₂, ht₂.2⟩, hconst⟩
    have ht₂_le : t₂ ≤ flatRightTime γ τ₀ t₁ := le_csSup hbdd ht₂_mem
    exact (flatInterval_disjoint_or_eq hτ₀ hγ ht₁ ht₂).mp
      ⟨t₂, ⟨(flatLeftTime_le γ ht₁.1).trans h₁₂, ht₂_le⟩,
        ⟨flatLeftTime_le γ ht₂.1, le_flatRightTime γ ht₂.2⟩⟩
  · intro heq
    have ht₂_in : t₂ ∈ Set.Icc (flatLeftTime γ t₁) (flatRightTime γ τ₀ t₁) := by
      rw [heq]
      exact ⟨flatLeftTime_le γ ht₂.1, le_flatRightTime γ ht₂.2⟩
    have hconst : ∀ r ∈ Set.Icc t₁ t₂, γ r = γ t₁ := fun r hr ↦
      eq_of_mem_flatInterval hγ ht₁ ⟨(flatLeftTime_le γ ht₁.1).trans hr.1, hr.2.trans ht₂_in.2⟩
    have hvar0 : eVariationOn γ (Set.Icc t₁ t₂) = 0 :=
      (eVariationOn.eq_zero_iff γ).mpr fun x hx y hy ↦ by
        rw [hconst x hx, hconst y hy, edist_self]
    simp [curveLengthOn, hvar0]

/-- If `curveLengthOn γ 0 (ti i)` approaches `curveLengthOn γ 0 t` strictly from above, then
`ti i > flatRightTime γ τ₀ t` for all `i` and `ti i → flatRightTime γ τ₀ t`. -/
theorem tendsto_flatRightTime_of_tendsto_curveLengthOn {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ₀) {ti : ℕ → ℝ} (hti : ∀ i, ti i ∈ Set.Icc 0 τ₀)
    (hlt : ∀ i, curveLengthOn γ 0 t < curveLengthOn γ 0 (ti i))
    (hlim : Tendsto (fun i ↦ curveLengthOn γ 0 (ti i)) atTop (nhds (curveLengthOn γ 0 t))) :
    (∀ i, flatRightTime γ τ₀ t < ti i) ∧ Tendsto ti atTop (nhds (flatRightTime γ τ₀ t)) := by
  set τ₂ := flatRightTime γ τ₀ t
  have hτ₂_mem : τ₂ ∈ Set.Icc 0 τ₀ :=
    ⟨ht.1.trans (le_flatRightTime γ ht.2), flatRightTime_le γ ht.2⟩
  have hτ₂_len : curveLengthOn γ 0 τ₂ = curveLengthOn γ 0 t := by
    refine (curveLengthOn_zero_eq_iff hτ₀ hγ hτ₂_mem ht).mpr ?_
    refine (flatInterval_disjoint_or_eq hτ₀ hγ hτ₂_mem ht).mp ?_
    exact ⟨τ₂, ⟨flatLeftTime_le γ hτ₂_mem.1, le_flatRightTime γ hτ₂_mem.2⟩,
      ⟨(flatLeftTime_le γ ht.1).trans (le_flatRightTime γ ht.2), le_rfl⟩⟩
  have hgt : ∀ i, τ₂ < ti i := by
    intro i
    by_contra! hle
    have hmono : curveLengthOn γ 0 (ti i) ≤ curveLengthOn γ 0 τ₂ := by
      rw [curveLengthOn_add hτ₀ hγ le_rfl (hti i).1 hle hτ₂_mem.2]
      exact le_add_of_nonneg_right (curveLengthOn_nonneg γ (ti i) τ₂)
    linarith [hlt i]
  refine ⟨hgt, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let t' := min (τ₂ + ε) τ₀
  have hτ₂_lt_τ₀ : τ₂ < τ₀ := lt_of_lt_of_le (hgt 0) (hti 0).2
  have hτ₂_lt_t' : τ₂ < t' := lt_min (by linarith) hτ₂_lt_τ₀
  have ht'_mem : t' ∈ Set.Icc 0 τ₀ := ⟨hτ₂_mem.1.trans hτ₂_lt_t'.le, min_le_right _ _⟩
  have hlen_lt : curveLengthOn γ 0 t < curveLengthOn γ 0 t' := by
    rw [← hτ₂_len]
    have hle : curveLengthOn γ 0 τ₂ ≤ curveLengthOn γ 0 t' := by
      rw [curveLengthOn_add hτ₀ hγ le_rfl hτ₂_mem.1 hτ₂_lt_t'.le ht'_mem.2]
      exact le_add_of_nonneg_right (curveLengthOn_nonneg γ τ₂ t')
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hint_eq := (curveLengthOn_zero_eq_iff hτ₀ hγ hτ₂_mem ht'_mem).mp heq
    have ht'_in : t' ∈ Set.Icc (flatLeftTime γ t) (flatRightTime γ τ₀ t) := by
      have hsame := (curveLengthOn_zero_eq_iff hτ₀ hγ hτ₂_mem ht).mp hτ₂_len
      rw [← hsame, hint_eq]
      exact ⟨flatLeftTime_le γ ht'_mem.1, le_flatRightTime γ ht'_mem.2⟩
    linarith [ht'_in.2]
  have hN_ev := (tendsto_order.mp hlim).2 (curveLengthOn γ 0 t') hlen_lt
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N, hN⟩ := hN_ev
  refine ⟨N, fun i hi ↦ ?_⟩
  have hti_lt_t' : ti i < t' := by
    by_contra! hge
    have hmono : curveLengthOn γ 0 t' ≤ curveLengthOn γ 0 (ti i) := by
      rw [curveLengthOn_add hτ₀ hγ le_rfl ht'_mem.1 hge (hti i).2]
      exact le_add_of_nonneg_right (curveLengthOn_nonneg γ t' (ti i))
    linarith [hN i hi]
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hgt i))]
  linarith [lt_of_lt_of_le hti_lt_t' (min_le_left (τ₂ + ε) τ₀)]

/-! ### Section 3: Arc-Length Reparameterization and Lemma A.2 (`lem:v=1`) -/

/-- Unit-speed arc-length reparameterization $\gamma_l : [0, l(0, \tau_0)] \to \mathbb{R}^n$
defined via `naturalParameterization`. -/
noncomputable def arcLengthReparam {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  naturalParameterization γ (Set.Icc 0 τ₀) 0

/-- Definitional unfolding of `arcLengthReparam`. -/
theorem arcLengthReparam_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (τ₀ : ℝ) :
    arcLengthReparam γ τ₀ = naturalParameterization γ (Set.Icc 0 τ₀) 0 := by
  unfold arcLengthReparam; rfl

/-- For every `t ∈ [0, τ₀]`, `arcLengthReparam γ τ₀ (curveLengthOn γ 0 t) = γ t`. -/
theorem arcLengthReparam_curveLengthOn {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ₀) :
    arcLengthReparam γ τ₀ (curveLengthOn γ 0 t) = γ t := by
  have hbv := boundedVariationOn_Icc_of_lipschitzOnWith hγ le_rfl le_rfl
  rw [arcLengthReparam, curveLengthOn_eq_variationOnFromTo γ ht.1 ht.2]
  exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
    (Set.left_mem_Icc.mpr hτ₀.le) ht

/-- The cumulative arc-length map `t ↦ curveLengthOn γ 0 t` maps `[0, τ₀]` onto
`[0, curveLengthOn γ 0 τ₀]`. -/
theorem surjOn_curveLengthOn {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀)) :
    (fun t ↦ curveLengthOn γ 0 t) '' Set.Icc 0 τ₀ = Set.Icc 0 (curveLengthOn γ 0 τ₀) := by
  have hbv := boundedVariationOn_Icc_of_lipschitzOnWith hγ le_rfl le_rfl
  have heq : Set.EqOn (fun t ↦ curveLengthOn γ 0 t)
      (variationOnFromTo γ (Set.Icc 0 τ₀) 0) (Set.Icc 0 τ₀) :=
    fun t ht ↦ curveLengthOn_eq_variationOnFromTo γ ht.1 ht.2
  rw [Set.image_congr heq]
  exact hbv.image_variationOnFromTo_Icc hγ.continuousOn hτ₀.le

/-- `arcLengthReparam γ τ₀` is `1`-Lipschitz on `[0, curveLengthOn γ 0 τ₀]`. -/
theorem lipschitzWith_one_arcLengthReparam {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀)) :
    LipschitzOnWith 1 (arcLengthReparam γ τ₀) (Set.Icc 0 (curveLengthOn γ 0 τ₀)) := by
  have hbv := boundedVariationOn_Icc_of_lipschitzOnWith hγ le_rfl le_rfl
  exact (hbv.hasUnitSpeedOn_naturalParameterization hγ.continuousOn hτ₀.le).lipschitzOnWith

/-- `arcLengthReparam γ τ₀` is differentiable almost everywhere on
`[0, curveLengthOn γ 0 τ₀]` with derivative norm equal to `1`. -/
theorem ae_norm_deriv_arcLengthReparam_eq_one {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀)) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc 0 (curveLengthOn γ 0 τ₀)),
      DifferentiableAt ℝ (arcLengthReparam γ τ₀) s ∧ ‖deriv (arcLengthReparam γ τ₀) s‖ = 1 := by
  have hbv := boundedVariationOn_Icc_of_lipschitzOnWith hγ le_rfl le_rfl
  have hu := hbv.hasUnitSpeedOn_naturalParameterization hγ.continuousOn hτ₀.le
  have hL : 0 ≤ (eVariationOn γ (Set.Icc 0 τ₀)).toReal := ENNReal.toReal_nonneg
  rw [← Set.uIcc_of_le hL] at hu
  simpa [curveLengthOn, arcLengthReparam, Set.uIcc_of_le hL] using hu.ae_norm_deriv_eq

/-! ### Section 4: Lemma A.3 (`lem:length rescaling`) -/

private lemma exists_time_of_mem_Icc_length {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {s : ℝ} (hs : s ∈ Set.Icc 0 (curveLengthOn γ 0 τ₀)) :
    ∃ t ∈ Set.Icc 0 τ₀, curveLengthOn γ 0 t = s := by
  rw [← surjOn_curveLengthOn hτ₀ hγ] at hs
  exact hs

private lemma flatRightTime_lt_of_curveLengthOn_lt {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ₀) (hlt : curveLengthOn γ 0 t < curveLengthOn γ 0 τ₀) :
    flatRightTime γ τ₀ t < τ₀ := by
  by_contra! hge
  have hτ₂_eq : flatRightTime γ τ₀ t = τ₀ := le_antisymm (flatRightTime_le γ ht.2) hge
  have hτ₂_mem : flatRightTime γ τ₀ t ∈ Set.Icc 0 τ₀ :=
    ⟨ht.1.trans (le_flatRightTime γ ht.2), flatRightTime_le γ ht.2⟩
  have hlen_eq : curveLengthOn γ 0 τ₀ = curveLengthOn γ 0 t := by
    rw [← hτ₂_eq]
    refine (curveLengthOn_zero_eq_iff hτ₀ hγ hτ₂_mem ht).mpr ?_
    refine (flatInterval_disjoint_or_eq hτ₀ hγ hτ₂_mem ht).mp ?_
    exact ⟨flatRightTime γ τ₀ t,
      ⟨flatLeftTime_le γ hτ₂_mem.1, le_flatRightTime γ hτ₂_mem.2⟩,
      ⟨(flatLeftTime_le γ ht.1).trans (le_flatRightTime γ ht.2), le_rfl⟩⟩
  linarith

/-- If `f ∘ γ` has right-hand limit `f (γ t)` at `flatRightTime γ τ₀ t` whenever
`flatRightTime γ τ₀ t < τ₀`, then `f ∘ arcLengthReparam γ τ₀` is right-continuous on
`[0, curveLengthOn γ 0 τ₀)`. -/
theorem tendsto_comp_arcLengthReparam_nhdsGT {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ t ∈ Set.Icc 0 τ₀, flatRightTime γ τ₀ t < τ₀ →
      Tendsto (fun r ↦ f (γ r))
        (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) (nhds (f (γ t)))) :
    ∀ s ∈ Set.Ico 0 (curveLengthOn γ 0 τ₀),
      Tendsto (fun r ↦ f (arcLengthReparam γ τ₀ r))
        (nhdsWithin s (Set.Ioi s)) (nhds (f (arcLengthReparam γ τ₀ s))) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_time_of_mem_Icc_length hτ₀ hγ ⟨hs.1, hs.2.le⟩
  have hτ₂_lt : flatRightTime γ τ₀ t < τ₀ :=
    flatRightTime_lt_of_curveLengthOn_lt hτ₀ hγ ht (hts ▸ hs.2)
  refine Filter.tendsto_iff_seq_tendsto.mpr fun ri hri ↦ ?_
  obtain ⟨hri_lim, hri_ev⟩ := tendsto_nhdsWithin_iff.mp hri
  rw [Filter.eventually_atTop] at hri_ev
  obtain ⟨N₁, hN₁⟩ := hri_ev
  have hN₂_ev := (tendsto_order.mp hri_lim).2 (curveLengthOn γ 0 τ₀) hs.2
  rw [Filter.eventually_atTop] at hN₂_ev
  obtain ⟨N₂, hN₂⟩ := hN₂_ev
  let N := max N₁ N₂
  let ri' : ℕ → ℝ := fun i ↦ min (max (ri i) s) (curveLengthOn γ 0 τ₀)
  have hri'_mem : ∀ i, ri' i ∈ Set.Icc 0 (curveLengthOn γ 0 τ₀) := fun i ↦
    ⟨le_min (hs.1.trans (le_max_right _ _)) (curveLengthOn_nonneg γ 0 τ₀), min_le_right _ _⟩
  choose ti hti_mem hti_len using fun i ↦ exists_time_of_mem_Icc_length hτ₀ hγ (hri'_mem i)
  have hri_eq : ∀ i, ri (i + N) = ri' (i + N) := by
    intro i
    have hgt : s < ri (i + N) := hN₁ (i + N) ((le_max_left N₁ N₂).trans (Nat.le_add_left N i))
    have hlt : ri (i + N) < curveLengthOn γ 0 τ₀ :=
      hN₂ (i + N) ((le_max_right N₁ N₂).trans (Nat.le_add_left N i))
    simp [ri', max_eq_left hgt.le, min_eq_left hlt.le]
  have hshift_gt : ∀ i, curveLengthOn γ 0 t < curveLengthOn γ 0 (ti (i + N)) := by
    intro i
    rw [hti_len, ← hri_eq, hts]
    exact hN₁ (i + N) ((le_max_left N₁ N₂).trans (Nat.le_add_left N i))
  have hshift_lim : Tendsto (fun i ↦ curveLengthOn γ 0 (ti (i + N))) atTop
      (nhds (curveLengthOn γ 0 t)) := by
    rw [hts]
    exact (hri_lim.comp (tendsto_add_atTop_nat N)).congr fun i ↦ by
      dsimp only [Function.comp_apply]
      rw [hti_len, ← hri_eq]
  obtain ⟨hti_gt, hti_lim⟩ :=
    tendsto_flatRightTime_of_tendsto_curveLengthOn hτ₀ hγ ht (fun i ↦ hti_mem (i + N))
      hshift_gt hshift_lim
  have hti_nhds : Tendsto (fun i ↦ ti (i + N)) atTop
      (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hti_lim (Eventually.of_forall hti_gt)
  have hf_shift : Tendsto (fun i ↦ f (arcLengthReparam γ τ₀ (ri (i + N)))) atTop
      (nhds (f (arcLengthReparam γ τ₀ s))) := by
    rw [← hts, arcLengthReparam_curveLengthOn hτ₀ hγ ht]
    refine ((hf t ht hτ₂_lt).comp hti_nhds).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hri_eq, ← hti_len (i + N), arcLengthReparam_curveLengthOn hτ₀ hγ (hti_mem (i + N))]
  exact (tendsto_add_atTop_iff_nat N).mp hf_shift

private lemma ae_deriv_arcLengthReparam_eq {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hdir : ∀ t ∈ Set.Icc 0 τ₀, flatRightTime γ τ₀ t < τ₀ →
      Tendsto (fun r ↦ (‖γ r - γ t‖)⁻¹ • (γ r - γ t))
        (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) (nhds (f (γ t)))) :
    ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ico 0 (curveLengthOn γ 0 τ₀)),
      deriv (arcLengthReparam γ τ₀) u = f (arcLengthReparam γ τ₀ u) := by
  set L := curveLengthOn γ 0 τ₀
  have hae_norm : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ico 0 L),
      DifferentiableAt ℝ (arcLengthReparam γ τ₀) u ∧ ‖deriv (arcLengthReparam γ τ₀) u‖ = 1 :=
    ae_restrict_of_ae_restrict_of_subset Set.Ico_subset_Icc_self
      (ae_norm_deriv_arcLengthReparam_eq_one hτ₀ hγ)
  refine (ae_restrict_iff' measurableSet_Ico).mpr ?_
  have hae_norm' := (ae_restrict_iff' measurableSet_Ico).mp hae_norm
  filter_upwards [hae_norm'] with u hu_prop hu
  obtain ⟨hdiff, hnorm⟩ := hu_prop hu
  obtain ⟨t, ht, hts⟩ := exists_time_of_mem_Icc_length hτ₀ hγ ⟨hu.1, hu.2.le⟩
  have hτ₂_lt : flatRightTime γ τ₀ t < τ₀ :=
    flatRightTime_lt_of_curveLengthOn_lt hτ₀ hγ ht (hts ▸ hu.2)
  have hLu_pos : 0 < L - u := sub_pos.mpr hu.2
  let ri : ℕ → ℝ := fun i ↦ u + (L - u) / (i + 2 : ℝ)
  have hri_gt : ∀ i, u < ri i := fun i ↦ lt_add_of_pos_right u (div_pos hLu_pos (by positivity))
  have hri_lt : ∀ i, ri i < L := by
    intro i
    have hdiv : (L - u) / (i + 2 : ℝ) < L - u := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
    linarith
  have hri_mem : ∀ i, ri i ∈ Set.Icc 0 L := fun i ↦ ⟨hu.1.trans (hri_gt i).le, (hri_lt i).le⟩
  choose ti hti_mem hti_len using fun i ↦ exists_time_of_mem_Icc_length hτ₀ hγ (hri_mem i)
  have hti_len_gt : ∀ i, curveLengthOn γ 0 t < curveLengthOn γ 0 (ti i) := fun i ↦ by
    rw [hti_len, hts]; exact hri_gt i
  have hti_len_lim : Tendsto (fun i ↦ curveLengthOn γ 0 (ti i)) atTop
      (nhds (curveLengthOn γ 0 t)) := by
    rw [hts]
    have hdiv_lim : Tendsto (fun i : ℕ ↦ (L - u) / (i + 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ri] using (tendsto_const_nhds.add hdiv_lim).congr fun i ↦ (hti_len i).symm
  obtain ⟨hti_gt, hti_lim⟩ :=
    tendsto_flatRightTime_of_tendsto_curveLengthOn hτ₀ hγ ht hti_mem hti_len_gt hti_len_lim
  have hri_lim : Tendsto ri atTop (nhds u) := by
    have hdiv_lim : Tendsto (fun i : ℕ ↦ (L - u) / (i + 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ri] using tendsto_const_nhds.add hdiv_lim
  have hri_nhds_ne : Tendsto ri atTop (nhdsWithin u {u}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hri_lim
      (Eventually.of_forall fun i ↦ (hri_gt i).ne')
  have hslope_lim : Tendsto (fun i ↦ (ri i - u)⁻¹ • (arcLengthReparam γ τ₀ (ri i) -
      arcLengthReparam γ τ₀ u)) atTop (nhds (deriv (arcLengthReparam γ τ₀) u)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hri_nhds_ne
  have hnorm_lim : Tendsto (fun i ↦ (ri i - u)⁻¹ * ‖γ (ti i) - γ t‖) atTop (nhds 1) := by
    have h1 := hslope_lim.norm
    rw [hnorm] at h1
    refine h1.congr fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (hri_gt i)).le),
      ← hti_len i, ← hts, arcLengthReparam_curveLengthOn hτ₀ hγ (hti_mem i),
      arcLengthReparam_curveLengthOn hτ₀ hγ ht]
  have hev_pos : ∀ᶠ i in atTop, 0 < ‖γ (ti i) - γ t‖ := by
    filter_upwards [(tendsto_order.mp hnorm_lim).1 (1 / 2) (by norm_num)] with i hi
    have hinv_pos : 0 < (ri i - u)⁻¹ := inv_pos.mpr (sub_pos.mpr (hri_gt i))
    by_contra! hle
    have h0 : (ri i - u)⁻¹ * ‖γ (ti i) - γ t‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hinv_pos.le hle
    linarith
  have hti_nhds : Tendsto ti atTop
      (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hti_lim (Eventually.of_forall hti_gt)
  have hdir_lim : Tendsto (fun i ↦ (‖γ (ti i) - γ t‖)⁻¹ • (γ (ti i) - γ t)) atTop
      (nhds (f (γ t))) :=
    (hdir t ht hτ₂_lt).comp hti_nhds
  have hprod_lim : Tendsto (fun i ↦ ((ri i - u)⁻¹ * ‖γ (ti i) - γ t‖) •
      ((‖γ (ti i) - γ t‖)⁻¹ • (γ (ti i) - γ t))) atTop (nhds (f (γ t))) := by
    simpa using hnorm_lim.smul hdir_lim
  have hslope_lim' : Tendsto (fun i ↦ (ri i - u)⁻¹ • (arcLengthReparam γ τ₀ (ri i) -
      arcLengthReparam γ τ₀ u)) atTop (nhds (f (γ t))) := by
    refine hprod_lim.congr' ?_
    filter_upwards [hev_pos] with i hpos
    rw [← hti_len i, ← hts, arcLengthReparam_curveLengthOn hτ₀ hγ (hti_mem i),
      arcLengthReparam_curveLengthOn hτ₀ hγ ht, smul_smul, mul_assoc,
      mul_inv_cancel₀ hpos.ne', mul_one]
  exact (tendsto_nhds_unique hslope_lim hslope_lim').trans
    (by rw [← hts, arcLengthReparam_curveLengthOn hτ₀ hγ ht])

/-- Under the right-continuity and right-secant direction hypotheses, `arcLengthReparam γ τ₀`
has right derivative `f (arcLengthReparam γ τ₀ s)` at every
`s ∈ [0, curveLengthOn γ 0 τ₀)`. -/
theorem hasDerivWithinAt_arcLengthReparam_Ici {n : ℕ} {κ : ℝ≥0} {τ₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hτ₀ : 0 < τ₀)
    (hγ : LipschitzOnWith κ γ (Set.Icc 0 τ₀))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ t ∈ Set.Icc 0 τ₀, flatRightTime γ τ₀ t < τ₀ →
      Tendsto (fun r ↦ f (γ r))
        (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) (nhds (f (γ t))))
    (hdir : ∀ t ∈ Set.Icc 0 τ₀, flatRightTime γ τ₀ t < τ₀ →
      Tendsto (fun r ↦ (‖γ r - γ t‖)⁻¹ • (γ r - γ t))
        (nhdsWithin (flatRightTime γ τ₀ t) (Set.Ioi (flatRightTime γ τ₀ t))) (nhds (f (γ t)))) :
    ∀ s ∈ Set.Ico 0 (curveLengthOn γ 0 τ₀),
      HasDerivWithinAt (arcLengthReparam γ τ₀) (f (arcLengthReparam γ τ₀ s)) (Set.Ici s) s := by
  intro s hs
  set L := curveLengthOn γ 0 τ₀
  set γ_l := arcLengthReparam γ τ₀
  have hbv := boundedVariationOn_Icc_of_lipschitzOnWith hγ le_rfl le_rfl
  have hAC : AbsolutelyContinuousOnInterval γ_l 0 L :=
    hbv.absolutelyContinuousOnInterval_naturalParameterization hγ.continuousOn hτ₀.le
  have hae_deriv := ae_deriv_arcLengthReparam_eq hτ₀ hγ hdir
  have hdiff_set : Set.Ici s \ {s} = Set.Ioi s := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  have hrc := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_comp_arcLengthReparam_nhdsGT hτ₀ hγ hf s hs) (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hrc_bound⟩ := hrc
  refine ⟨min δ₁ (L - s), lt_min hδ₁ (sub_pos.mpr hs.2), fun r hr hdist ↦ ?_⟩
  have hr_gt : s < r := hr
  have hr_lt_L : r < L := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)] at hdist
    linarith [lt_of_lt_of_le hdist (min_le_right δ₁ (L - s))]
  have hr_lt_δ₁ : r - s < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)] at hdist
    exact lt_of_lt_of_le hdist (min_le_left δ₁ (L - s))
  have hsub : Set.uIcc s r ⊆ Set.uIcc 0 L := by
    rw [Set.uIcc_of_le hr_gt.le, Set.uIcc_of_le (curveLengthOn_nonneg γ 0 τ₀)]
    exact Set.Icc_subset_Icc hs.1 hr_lt_L.le
  have hAC_sr : AbsolutelyContinuousOnInterval γ_l s r := hAC.mono hsub
  have hint_deriv : IntervalIntegrable (deriv γ_l) volume s r :=
    hAC_sr.intervalIntegrable_deriv_of_finiteDimensional
  have hsub_ioc : Set.Ioc s r ⊆ Set.Ico 0 L :=
    fun _ hu ↦ ⟨hs.1.trans hu.1.le, hu.2.trans_lt hr_lt_L⟩
  have hae_sr : deriv γ_l =ᵐ[volume.restrict (Set.Ioc s r)] fun u ↦ f (γ_l u) :=
    ae_restrict_of_ae_restrict_of_subset hsub_ioc hae_deriv
  have hint_f : IntervalIntegrable (fun u ↦ f (γ_l u)) volume s r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr_gt.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_gt.le).mp hint_deriv).congr_fun_ae
        hae_sr)
  have hftc_f : ∫ u in s..r, f (γ_l u) = γ_l r - γ_l s := by
    rw [← hAC_sr.integral_deriv_eq_sub_of_finiteDimensional]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_sr
    filter_upwards [hae_sr] with u hu hmem
    rw [Set.uIoc_of_le hr_gt.le] at hmem
    exact (hu hmem).symm
  have hdiff_eq : (r - s)⁻¹ • (γ_l r - γ_l s) - f (γ_l s) =
      (r - s)⁻¹ • ∫ u in s..r, (f (γ_l u) - f (γ_l s)) := by
    rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const, hftc_f,
      intervalIntegral.integral_const]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hr_gt).ne', one_smul]
  have hint_bound : ‖∫ u in s..r, (f (γ_l u) - f (γ_l s))‖ ≤ (ε / 2) * (r - s) := by
    have hb : ‖∫ u in s..r, (f (γ_l u) - f (γ_l s))‖ ≤ (ε / 2) * |r - s| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le hr_gt.le] at hu
      have hu_dist : dist u s < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
        linarith [hu.2]
      exact (hrc_bound hu.1 hu_dist).le
    rwa [abs_of_pos (sub_pos.mpr hr_gt)] at hb
  rw [dist_eq_norm]
  rw [slope_def_module]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hr_gt).le)]
  calc (r - s)⁻¹ * ‖∫ u in s..r, (f (γ_l u) - f (γ_l s))‖
      ≤ (r - s)⁻¹ * ((ε / 2) * (r - s)) :=
        mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (sub_pos.mpr hr_gt).le)
    _ = ε / 2 := by field_simp [(sub_pos.mpr hr_gt).ne']
    _ < ε := half_lt_self hε

/-! ### Section 5: Steeply Increasing Functions and Lemma A.4 (`lem:ode for right d`) -/

/-- A function `g : ℝ → ℝ` is `b`-steeply increasing on `s` if
`g t₁ + b * (t₂ - t₁) ≤ g t₂` for all `t₁ ≤ t₂` in `s`. -/
def IsSteeplyIncreasingOn (b : ℝ) (s : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≤ t₂ → g t₁ + b * (t₂ - t₁) ≤ g t₂

/-- Definitional unfolding of `IsSteeplyIncreasingOn`. -/
theorem isSteeplyIncreasingOn_def (b : ℝ) (s : Set ℝ) (g : ℝ → ℝ) :
    IsSteeplyIncreasingOn b s g ↔
      ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≤ t₂ → g t₁ + b * (t₂ - t₁) ≤ g t₂ := Iff.rfl

private noncomputable def eulerStep (a b₂ : ℝ) (m : ℕ) : ℝ :=
  a / b₂ / (m + 1 : ℝ)

private noncomputable def eulerGrid (a b₂ : ℝ) (f : ℝ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => eulerGrid a b₂ f m k + f (eulerGrid a b₂ f m k) * eulerStep a b₂ m

private noncomputable def eulerPoly (a b₂ : ℝ) (f : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  let h := eulerStep a b₂ m
  let k := Nat.floor (t / h)
  eulerGrid a b₂ f m k + f (eulerGrid a b₂ f m k) * (t - (k : ℝ) * h)

private lemma eulerStep_pos {a b₂ : ℝ} (ha : 0 < a) (hb₂ : 0 < b₂) (m : ℕ) :
    0 < eulerStep a b₂ m :=
  div_pos (div_pos ha hb₂) (by positivity)

private lemma mul_eulerStep_mul_eq {a b₂ : ℝ} (hb₂ : 0 < b₂) (m : ℕ) :
    (m + 1 : ℝ) * eulerStep a b₂ m * b₂ = a := by
  simp only [eulerStep]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hb₂.ne', hm]

private lemma eulerGrid_bounds {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    {f : ℝ → ℝ} (hf_mem : ∀ y ∈ Set.Icc 0 a, f y ∈ Set.Icc b₁ b₂) (m : ℕ) :
    ∀ k ≤ m + 1,
      0 ≤ eulerGrid a b₂ f m k ∧ eulerGrid a b₂ f m k ≤ (k : ℝ) * eulerStep a b₂ m * b₂ := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb₁₂
  have hh : 0 < eulerStep a b₂ m := eulerStep_pos ha hb₂ m
  intro k
  induction k with
  | zero =>
    intro _
    simp [eulerGrid]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ m := Nat.le_of_succ_le_succ hk
    obtain ⟨h0, hup⟩ := ih (hk_le.trans (Nat.le_succ m))
    have hka : eulerGrid a b₂ f m k ≤ a := by
      calc eulerGrid a b₂ f m k
          ≤ (k : ℝ) * eulerStep a b₂ m * b₂ := hup
        _ ≤ (m + 1 : ℝ) * eulerStep a b₂ m * b₂ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le.trans (Nat.le_succ m)) hh.le)
              hb₂.le
        _ = a := mul_eulerStep_mul_eq hb₂ m
    have hfk := hf_mem (eulerGrid a b₂ f m k) ⟨h0, hka⟩
    simp only [eulerGrid, Nat.cast_add, Nat.cast_one]
    refine ⟨by nlinarith [hfk.1], ?_⟩
    nlinarith [hfk.2]

private lemma eulerPoly_eq_on_cell {a b₂ : ℝ} (ha : 0 < a) (hb₂ : 0 < b₂) (f : ℝ → ℝ)
    (m k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * eulerStep a b₂ m) (((k + 1 : ℕ) : ℝ) * eulerStep a b₂ m)) :
    eulerPoly a b₂ f m t =
      eulerGrid a b₂ f m k + f (eulerGrid a b₂ f m k) * (t - (k : ℝ) * eulerStep a b₂ m) := by
  have hh : 0 < eulerStep a b₂ m := eulerStep_pos ha hb₂ m
  rcases ht.2.eq_or_lt with rfl | hlt
  · have hdiv : (((k + 1 : ℕ) : ℝ) * eulerStep a b₂ m) / eulerStep a b₂ m = ((k + 1 : ℕ) : ℝ) :=
      mul_div_cancel_right₀ _ hh.ne'
    simp only [eulerPoly, hdiv, Nat.floor_natCast, sub_self, mul_zero, add_zero, eulerGrid]
    push_cast
    ring
  · have hdiv_ge : (k : ℝ) ≤ t / eulerStep a b₂ m := (le_div_iff₀ hh).mpr ht.1
    have hdiv_lt : t / eulerStep a b₂ m < (k : ℝ) + 1 := by
      have h1 : t / eulerStep a b₂ m < ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hh).mpr hlt
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hfl : Nat.floor (t / eulerStep a b₂ m) = k :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hdiv_ge)).mpr ⟨hdiv_ge, hdiv_lt⟩
    simp only [eulerPoly, hfl]

private lemma eulerPoly_sub_bounds_aux {a b₂ : ℝ} (ha : 0 < a) (hb₂ : 0 < b₂) (f : ℝ → ℝ)
    (m : ℕ) (c₁ c₂ : ℝ) :
    ∀ d : ℕ, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ - k₁ = d →
      ∀ u ∈ Set.Icc ((k₁ : ℝ) * eulerStep a b₂ m) (((k₁ + 1 : ℕ) : ℝ) * eulerStep a b₂ m),
      ∀ v ∈ Set.Icc ((k₂ : ℝ) * eulerStep a b₂ m) (((k₂ + 1 : ℕ) : ℝ) * eulerStep a b₂ m),
      u ≤ v →
      (∀ j : ℕ, k₁ ≤ j → j ≤ k₂ →
        u < ((j + 1 : ℕ) : ℝ) * eulerStep a b₂ m → (j : ℝ) * eulerStep a b₂ m < v →
        f (eulerGrid a b₂ f m j) ∈ Set.Icc c₁ c₂) →
      c₁ * (v - u) ≤ eulerPoly a b₂ f m v - eulerPoly a b₂ f m u ∧
        eulerPoly a b₂ f m v - eulerPoly a b₂ f m u ≤ c₂ * (v - u) := by
  have hh : 0 < eulerStep a b₂ m := eulerStep_pos ha hb₂ m
  intro d
  induction d with
  | zero =>
    intro k₁ k₂ hk₁₂ hdiff u hu v hv huv hslopes
    have hk_eq : k₂ = k₁ := by omega
    subst hk_eq
    rw [eulerPoly_eq_on_cell ha hb₂ f m k₂ hu, eulerPoly_eq_on_cell ha hb₂ f m k₂ hv]
    have hsub : eulerGrid a b₂ f m k₂ +
        f (eulerGrid a b₂ f m k₂) * (v - (k₂ : ℝ) * eulerStep a b₂ m) -
        (eulerGrid a b₂ f m k₂ +
          f (eulerGrid a b₂ f m k₂) * (u - (k₂ : ℝ) * eulerStep a b₂ m)) =
        f (eulerGrid a b₂ f m k₂) * (v - u) := by ring
    rw [hsub]
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hmem := hslopes k₂ le_rfl le_rfl (hlt.trans_le hv.2) (hu.1.trans_lt hlt)
      exact ⟨mul_le_mul_of_nonneg_right hmem.1 (sub_nonneg.mpr huv),
        mul_le_mul_of_nonneg_right hmem.2 (sub_nonneg.mpr huv)⟩
  | succ d ih =>
    intro k₁ k₂ hk₁₂ hdiff u hu v hv huv hslopes
    have hk₁_lt : k₁ < k₂ := by omega
    let w := ((k₁ + 1 : ℕ) : ℝ) * eulerStep a b₂ m
    have hw_le_v : w ≤ v := by
      have hw_le : w ≤ (k₂ : ℝ) * eulerStep a b₂ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk₁_lt) hh.le
      exact hw_le.trans hv.1
    have hw_cell₁ : w ∈ Set.Icc ((k₁ : ℝ) * eulerStep a b₂ m)
        (((k₁ + 1 : ℕ) : ℝ) * eulerStep a b₂ m) :=
      ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k₁) hh.le, le_rfl⟩
    have hw_cell₂ : w ∈ Set.Icc (((k₁ + 1 : ℕ) : ℝ) * eulerStep a b₂ m)
        ((((k₁ + 1) + 1 : ℕ) : ℝ) * eulerStep a b₂ m) :=
      ⟨le_rfl, mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k₁ + 1)) hh.le⟩
    have hpart₁ : c₁ * (w - u) ≤ eulerPoly a b₂ f m w - eulerPoly a b₂ f m u ∧
        eulerPoly a b₂ f m w - eulerPoly a b₂ f m u ≤ c₂ * (w - u) := by
      rw [eulerPoly_eq_on_cell ha hb₂ f m k₁ hu, eulerPoly_eq_on_cell ha hb₂ f m k₁ hw_cell₁]
      have hsub : eulerGrid a b₂ f m k₁ +
          f (eulerGrid a b₂ f m k₁) * (w - (k₁ : ℝ) * eulerStep a b₂ m) -
          (eulerGrid a b₂ f m k₁ +
            f (eulerGrid a b₂ f m k₁) * (u - (k₁ : ℝ) * eulerStep a b₂ m)) =
          f (eulerGrid a b₂ f m k₁) * (w - u) := by ring
      rw [hsub]
      rcases hu.2.eq_or_lt with hwu | hlt
      · rw [hwu, sub_self, mul_zero, mul_zero, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
      · have hmem := hslopes k₁ le_rfl hk₁_lt.le hlt (hu.1.trans_lt (hlt.trans_le hw_le_v))
        exact ⟨mul_le_mul_of_nonneg_right hmem.1 (sub_nonneg.mpr hu.2),
          mul_le_mul_of_nonneg_right hmem.2 (sub_nonneg.mpr hu.2)⟩
    have hpart₂ := ih (k₁ + 1) k₂ (by omega) (by omega) w hw_cell₂ v hv hw_le_v
      fun j hj₁ hj₂ hju hjv ↦ hslopes j (Nat.le_of_succ_le hj₁) hj₂ (hu.2.trans_lt hju) hjv
    refine ⟨?_, ?_⟩ <;> linarith

private lemma eulerPoly_sub_bounds {a b₂ : ℝ} (ha : 0 < a) (hb₂ : 0 < b₂) (f : ℝ → ℝ)
    (m : ℕ) (c₁ c₂ : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ a / b₂)
    (hslopes : ∀ j ≤ m,
      u < ((j + 1 : ℕ) : ℝ) * eulerStep a b₂ m → (j : ℝ) * eulerStep a b₂ m < v →
      f (eulerGrid a b₂ f m j) ∈ Set.Icc c₁ c₂) :
    c₁ * (v - u) ≤ eulerPoly a b₂ f m v - eulerPoly a b₂ f m u ∧
      eulerPoly a b₂ f m v - eulerPoly a b₂ f m u ≤ c₂ * (v - u) := by
  rcases huv.eq_or_lt with rfl | hlt_uv
  · simp
  have hh : 0 < eulerStep a b₂ m := eulerStep_pos ha hb₂ m
  have hT_eq : ((m + 1 : ℕ) : ℝ) * eulerStep a b₂ m = a / b₂ := by
    simp only [eulerStep, Nat.cast_add, Nat.cast_one]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hb₂.ne', hm]
  have cell_of_mem : ∀ t ∈ Set.Icc 0 (a / b₂),
      ∃ k ≤ m, t ∈ Set.Icc ((k : ℝ) * eulerStep a b₂ m) (((k + 1 : ℕ) : ℝ) * eulerStep a b₂ m) := by
    intro t ht
    let k := min (Nat.floor (t / eulerStep a b₂ m)) m
    refine ⟨k, min_le_right _ _, ?_, ?_⟩
    · calc (k : ℝ) * eulerStep a b₂ m
          ≤ (Nat.floor (t / eulerStep a b₂ m) : ℝ) * eulerStep a b₂ m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hh.le
        _ ≤ (t / eulerStep a b₂ m) * eulerStep a b₂ m :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht.1 hh.le)) hh.le
        _ = t := div_mul_cancel₀ t hh.ne'
    · by_cases hfl : Nat.floor (t / eulerStep a b₂ m) < m
      · have hk_eq : k = Nat.floor (t / eulerStep a b₂ m) := min_eq_left hfl.le
        rw [hk_eq]
        have hlt := Nat.lt_floor_add_one (t / eulerStep a b₂ m)
        have hlt' : t < (((Nat.floor (t / eulerStep a b₂ m) + 1 : ℕ) : ℝ)) * eulerStep a b₂ m := by
          push_cast
          exact (div_lt_iff₀ hh).mp hlt
        exact hlt'.le
      · have hk_eq : k = m := min_eq_right (not_lt.mp hfl)
        rw [hk_eq, hT_eq]
        exact ht.2
  obtain ⟨k₁, hk₁, hu_cell⟩ := cell_of_mem u ⟨hu, huv.trans hv⟩
  obtain ⟨k₂, hk₂, hv_cell⟩ := cell_of_mem v ⟨hu.trans huv, hv⟩
  have hk₁₂ : k₁ ≤ k₂ := by
    by_contra! hgt
    have hle1 : ((k₂ + 1 : ℕ) : ℝ) * eulerStep a b₂ m ≤ (k₁ : ℝ) * eulerStep a b₂ m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
    linarith [hu_cell.1, hv_cell.2]
  exact eulerPoly_sub_bounds_aux ha hb₂ f m c₁ c₂ (k₂ - k₁) k₁ k₂ hk₁₂ rfl u hu_cell v hv_cell huv
    fun j _ hj₂ hju hjv ↦ hslopes j (hj₂.trans hk₂) hju hjv

/-- For `0 < a`, `0 < b₁ ≤ b₂`, and right-continuous `f : [0, a] → [b₁, b₂]`, there exists a
`b₂`-Lipschitz, `b₁`-steeply increasing solution `x : [0, a / b₂] → [0, a]` to the right-derivative
initial-value problem `x'₊(t) = f(x(t))`, `x(0) = 0`. -/
theorem exists_lipschitz_rightDeriv_eq {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    {f : ℝ → ℝ} (hf_mem : ∀ y ∈ Set.Icc 0 a, f y ∈ Set.Icc b₁ b₂)
    (hf_rc : ∀ y ∈ Set.Ico 0 a, Tendsto f (nhdsWithin y (Set.Ioi y)) (nhds (f y))) :
    ∃ x : ℝ → ℝ,
      LipschitzOnWith b₂.toNNReal x (Set.Icc 0 (a / b₂)) ∧
      IsSteeplyIncreasingOn b₁ (Set.Icc 0 (a / b₂)) x ∧
      Set.MapsTo x (Set.Icc 0 (a / b₂)) (Set.Icc 0 a) ∧
      x 0 = 0 ∧
      ∀ t ∈ Set.Ico 0 (a / b₂), HasDerivWithinAt x (f (x t)) (Set.Ici t) t := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb₁₂
  set T := a / b₂
  have hT : 0 < T := div_pos ha hb₂
  have hgrid_slope : ∀ m : ℕ, ∀ j ≤ m, f (eulerGrid a b₂ f m j) ∈ Set.Icc b₁ b₂ := by
    intro m j hj
    have hh : 0 < eulerStep a b₂ m := eulerStep_pos ha hb₂ m
    obtain ⟨h0, hup⟩ := eulerGrid_bounds ha hb₁ hb₁₂ hf_mem m j (hj.trans (Nat.le_succ m))
    have hja : eulerGrid a b₂ f m j ≤ a := by
      calc eulerGrid a b₂ f m j
          ≤ (j : ℝ) * eulerStep a b₂ m * b₂ := hup
        _ ≤ (m + 1 : ℝ) * eulerStep a b₂ m * b₂ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.trans (Nat.le_succ m)) hh.le)
              hb₂.le
        _ = a := mul_eulerStep_mul_eq hb₂ m
    exact hf_mem _ ⟨h0, hja⟩
  have hpoly_zero : ∀ m : ℕ, eulerPoly a b₂ f m 0 = 0 := by
    intro m
    simp [eulerPoly, eulerGrid]
  have hpoly_steep : ∀ m : ℕ, IsSteeplyIncreasingOn b₁ (Set.Icc 0 T) (eulerPoly a b₂ f m) := by
    intro m t₁ ht₁ t₂ ht₂ ht₁₂
    have hb := (eulerPoly_sub_bounds ha hb₂ f m b₁ b₂ ht₁.1 ht₁₂ ht₂.2
      fun j hj _ _ ↦ hgrid_slope m j hj).1
    linarith
  have hpoly_lip : ∀ m : ℕ,
      LipschitzOnWith b₂.toNNReal (eulerPoly a b₂ f m) (Set.Icc 0 T) := by
    intro m
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_toNNReal b₂ hb₂.le, Real.dist_eq, Real.dist_eq]
    rcases le_total t₁ t₂ with h12 | h21
    · obtain ⟨hlo, hhi⟩ := eulerPoly_sub_bounds ha hb₂ f m b₁ b₂ ht₁.1 h12 ht₂.2
        fun j hj _ _ ↦ hgrid_slope m j hj
      have hnonneg : 0 ≤ eulerPoly a b₂ f m t₂ - eulerPoly a b₂ f m t₁ := by
        nlinarith [sub_nonneg.mpr h12]
      rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hhi
    · obtain ⟨hlo, hhi⟩ := eulerPoly_sub_bounds ha hb₂ f m b₁ b₂ ht₂.1 h21 ht₁.2
        fun j hj _ _ ↦ hgrid_slope m j hj
      have hnonneg : 0 ≤ eulerPoly a b₂ f m t₁ - eulerPoly a b₂ f m t₂ := by
        nlinarith [sub_nonneg.mpr h21]
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hhi
  have hpoly_maps : ∀ m : ℕ, Set.MapsTo (eulerPoly a b₂ f m) (Set.Icc 0 T) (Set.Icc 0 a) := by
    intro m t ht
    have h0 : 0 ≤ eulerPoly a b₂ f m t := by
      have := hpoly_steep m 0 ⟨le_rfl, hT.le⟩ t ht ht.1
      rw [hpoly_zero m] at this
      nlinarith [ht.1]
    have ha' : eulerPoly a b₂ f m t ≤ a := by
      have hhi := (eulerPoly_sub_bounds ha hb₂ f m b₁ b₂ le_rfl ht.1 ht.2
        fun j hj _ _ ↦ hgrid_slope m j hj).2
      rw [hpoly_zero m, sub_zero, sub_zero] at hhi
      calc eulerPoly a b₂ f m t ≤ b₂ * t := hhi
        _ ≤ b₂ * T := mul_le_mul_of_nonneg_left ht.2 hb₂.le
        _ = a := mul_div_cancel₀ a hb₂.ne'
    exact ⟨h0, ha'⟩
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) T) ℝ := fun m ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ eulerPoly a b₂ f m t.1,
        (hpoly_lip m).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) T) ℝ) := Set.range g
  have hA_in : ∀ (h : BoundedContinuousFunction (Set.Icc (0 : ℝ) T) ℝ)
      (t : Set.Icc (0 : ℝ) T), h ∈ A → h t ∈ Set.Icc 0 a := by
    rintro _ t ⟨m, rfl⟩
    exact hpoly_maps m t.2
  have hA_equi : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) T → ℝ) := by
    rw [Equicontinuous]
    intro t
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    have hrad : 0 < ε / (2 * b₂) := by positivity
    refine ⟨Metric.ball t (ε / (2 * b₂)),
      Metric.ball_mem_nhds t hrad, fun y hy z hz ⟨_, m, rfl⟩ ↦ ?_⟩
    have hlip := hpoly_lip m y.2 z.2
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg),
      Real.coe_toNNReal b₂ hb₂.le] at hlip
    have hyz : dist y z < ε / b₂ := by
      calc dist y z ≤ dist y t + dist z t := dist_triangle_right y z t
        _ < ε / (2 * b₂) + ε / (2 * b₂) :=
            add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)
        _ = ε / b₂ := by field_simp [hb₂.ne']; ring
    calc dist (g m y) (g m z)
        ≤ b₂ * dist y z := hlip
      _ < b₂ * (ε / b₂) := mul_lt_mul_of_pos_left hyz hb₂
      _ = ε := mul_div_cancel₀ ε hb₂.ne'
  have hA_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc 0 a) isCompact_Icc A hA_in hA_equi
  obtain ⟨xlim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_iff_isSeqCompact.mp hA_compact) fun m ↦ subset_closure ⟨m, rfl⟩
  let x : ℝ → ℝ := fun t ↦ if h : t ∈ Set.Icc 0 T then xlim ⟨t, h⟩ else 0
  have hx_unif : TendstoUniformlyOn (fun k ↦ eulerPoly a b₂ f (φ k)) x atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    rw [dist_comm]
    calc dist (eulerPoly a b₂ f (φ k) t) (x t)
        = dist (g (φ k) ⟨t, ht⟩) (xlim ⟨t, ht⟩) := by simp [g, x, ht.1, ht.2]
      _ ≤ dist (g (φ k)) xlim := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := hN k hk
  have hx_pt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun k ↦ eulerPoly a b₂ f (φ k) t) atTop (nhds (x t)) :=
    fun t ht ↦ hx_unif.tendsto_at ht
  have hx_zero : x 0 = 0 :=
    tendsto_nhds_unique (hx_pt 0 ⟨le_rfl, hT.le⟩)
      (tendsto_const_nhds.congr fun k ↦ (hpoly_zero (φ k)).symm)
  have hx_steep : IsSteeplyIncreasingOn b₁ (Set.Icc 0 T) x := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    exact le_of_tendsto_of_tendsto ((hx_pt t₁ ht₁).add tendsto_const_nhds) (hx_pt t₂ ht₂)
      (Eventually.of_forall fun k ↦ hpoly_steep (φ k) t₁ ht₁ t₂ ht₂ ht₁₂)
  have hx_lip : LipschitzOnWith b₂.toNNReal x (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_toNNReal b₂ hb₂.le]
    refine le_of_tendsto ((hx_pt t₁ ht₁).dist (hx_pt t₂ ht₂)) (Eventually.of_forall fun k ↦ ?_)
    have hlip := hpoly_lip (φ k) ht₁ ht₂
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg),
      Real.coe_toNNReal b₂ hb₂.le] at hlip
    exact hlip
  have hx_maps : Set.MapsTo x (Set.Icc 0 T) (Set.Icc 0 a) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact isClosed_Ici.mem_of_tendsto (hx_pt t ht)
        (Eventually.of_forall fun k ↦ (hpoly_maps (φ k) ht).1)
    · exact isClosed_Iic.mem_of_tendsto (hx_pt t ht)
        (Eventually.of_forall fun k ↦ (hpoly_maps (φ k) ht).2)
  refine ⟨x, hx_lip, hx_steep, hx_maps, hx_zero, fun t ht ↦ ?_⟩
  have hxt_mem : x t ∈ Set.Ico 0 a := by
    refine ⟨(hx_maps ⟨ht.1, ht.2.le⟩).1, ?_⟩
    have hsteep := hx_steep t ⟨ht.1, ht.2.le⟩ T ⟨hT.le, le_rfl⟩ ht.2.le
    have hxT := (hx_maps ⟨hT.le, le_rfl⟩).2
    nlinarith [sub_pos.mpr ht.2]
  have hdiff_set : Set.Ici t \ {t} = Set.Ioi t := by
    ext r
    simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hrc_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf_rc (x t) hxt_mem) (ε / 2) (half_pos hε)
  refine ⟨min (δ / (2 * b₂)) (T - t),
    lt_min (div_pos hδ (by positivity)) (sub_pos.mpr ht.2), fun s hs hdist ↦ ?_⟩
  have hs_gt : t < s := hs
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)] at hdist
  have hs_lt_δ : s - t < δ / (2 * b₂) := lt_of_lt_of_le hdist (min_le_left _ _)
  have hs_lt_T : s < T := by linarith [lt_of_lt_of_le hdist (min_le_right (δ / (2 * b₂)) (T - t))]
  have hsecant_bound : ∀ t' ∈ Set.Ioo t s,
      |x s - x t' - f (x t) * (s - t')| ≤ (ε / 2) * (s - t') := by
    intro t' ht'
    have ht'_mid_lt : (t + t') / 2 < s := by linarith [ht'.1, ht'.2]
    have hη_pos : 0 < min (δ / 2) (b₁ * (t' - t) / 2) :=
      lt_min (half_pos hδ) (by nlinarith [sub_pos.mpr ht'.1])
    have hunif_ev := (Metric.tendstoUniformlyOn_iff.mp hx_unif)
      (min (δ / 2) (b₁ * (t' - t) / 2)) hη_pos
    have hstep_lim : Tendsto (fun k ↦ eulerStep a b₂ (φ k)) atTop (nhds 0) := by
      simp only [eulerStep]
      exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hstep_ev := (tendsto_order.mp hstep_lim).2 ((t' - t) / 2) (half_pos (sub_pos.mpr ht'.1))
    have hbound_k : ∀ᶠ k in atTop,
        |eulerPoly a b₂ f (φ k) s - eulerPoly a b₂ f (φ k) t' - f (x t) * (s - t')| ≤
          (ε / 2) * (s - t') := by
      filter_upwards [hunif_ev, hstep_ev] with k hk_unif hk_step
      have hslopes : ∀ j ≤ φ k,
          t' < ((j + 1 : ℕ) : ℝ) * eulerStep a b₂ (φ k) →
          (j : ℝ) * eulerStep a b₂ (φ k) < s →
          f (eulerGrid a b₂ f (φ k) j) ∈ Set.Icc (f (x t) - ε / 2) (f (x t) + ε / 2) := by
        intro j hj hju hjv
        let τ := (j : ℝ) * eulerStep a b₂ (φ k)
        have hτ_ge_mid : (t + t') / 2 ≤ τ := by
          have : t' < τ + eulerStep a b₂ (φ k) := by
            simpa [τ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hju
          linarith
        have hτ_le_s : τ ≤ s := hjv.le
        have hτ_mem : τ ∈ Set.Icc 0 T :=
          ⟨ht.1.trans (by linarith [ht'.1]), hτ_le_s.trans hs_lt_T.le⟩
        have hpoly_τ : eulerPoly a b₂ f (φ k) τ = eulerGrid a b₂ f (φ k) j := by
          have hcell : τ ∈ Set.Icc ((j : ℝ) * eulerStep a b₂ (φ k))
              (((j + 1 : ℕ) : ℝ) * eulerStep a b₂ (φ k)) :=
            ⟨le_rfl, mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j)
              (eulerStep_pos ha hb₂ (φ k)).le⟩
          rw [eulerPoly_eq_on_cell ha hb₂ f (φ k) j hcell]
          simp [τ]
        have hτ_dist : dist (x τ) (eulerPoly a b₂ f (φ k) τ) <
            min (δ / 2) (b₁ * (t' - t) / 2) := hk_unif τ hτ_mem
        rw [Real.dist_eq, abs_sub_lt_iff] at hτ_dist
        have hxτ_lt : eulerPoly a b₂ f (φ k) τ < x t + δ := by
          have hlip_t : x τ - x t ≤ b₂ * (τ - t) := by
            have hlip := hx_lip hτ_mem ⟨ht.1, ht.2.le⟩
            rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg),
              Real.coe_toNNReal b₂ hb₂.le, Real.dist_eq, Real.dist_eq] at hlip
            have hτt : 0 ≤ τ - t := by linarith [ht'.1]
            have hlip' : x τ - x t ≤ b₂ * |τ - t| := (le_abs_self _).trans hlip
            rwa [abs_of_nonneg hτt] at hlip'
          have hb₂_lt : b₂ * (τ - t) < δ / 2 := by
            calc b₂ * (τ - t) ≤ b₂ * (s - t) := mul_le_mul_of_nonneg_left (by linarith) hb₂.le
              _ < b₂ * (δ / (2 * b₂)) := mul_lt_mul_of_pos_left hs_lt_δ hb₂
              _ = δ / 2 := by field_simp [hb₂.ne']
          linarith [hτ_dist.2, lt_of_lt_of_le hτ_dist.2 (min_le_left _ _)]
        have hxτ_gt : x t < eulerPoly a b₂ f (φ k) τ := by
          have hmid_mem : (t + t') / 2 ∈ Set.Icc 0 T :=
            ⟨ht.1.trans (by linarith [ht'.1]), (ht'_mid_lt.trans hs_lt_T).le⟩
          have hsteep_mid :=
            hx_steep t ⟨ht.1, ht.2.le⟩ ((t + t') / 2) hmid_mem (by linarith [ht'.1])
          have hsteep_τ := hx_steep ((t + t') / 2) hmid_mem τ hτ_mem hτ_ge_mid
          have hb₁_nonneg : 0 ≤ b₁ * (τ - (t + t') / 2) :=
            mul_nonneg hb₁.le (sub_nonneg.mpr hτ_ge_mid)
          have hmid_eq : b₁ * ((t + t') / 2 - t) = b₁ * (t' - t) / 2 := by ring
          linarith [lt_of_lt_of_le hτ_dist.1 (min_le_right (δ / 2) (b₁ * (t' - t) / 2))]
        have hf_close : dist (f (eulerPoly a b₂ f (φ k) τ)) (f (x t)) < ε / 2 := by
          refine hrc_bound hxτ_gt ?_
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxτ_gt)]
          linarith
        rw [Real.dist_eq, abs_lt, hpoly_τ] at hf_close
        exact ⟨by linarith [hf_close.1], by linarith [hf_close.2]⟩
      obtain ⟨hlo, hhi⟩ := eulerPoly_sub_bounds ha hb₂ f (φ k) (f (x t) - ε / 2) (f (x t) + ε / 2)
        (ht.1.trans ht'.1.le) ht'.2.le hs_lt_T.le hslopes
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have ht'_mem : t' ∈ Set.Icc 0 T := ⟨ht.1.trans ht'.1.le, (ht'.2.trans hs_lt_T).le⟩
    have hs_mem : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs_gt.le, hs_lt_T.le⟩
    have hlim_sub : Tendsto (fun k ↦
        |eulerPoly a b₂ f (φ k) s - eulerPoly a b₂ f (φ k) t' - f (x t) * (s - t')|)
        atTop (nhds |x s - x t' - f (x t) * (s - t')|) :=
      (((hx_pt s hs_mem).sub (hx_pt t' ht'_mem)).sub tendsto_const_nhds).abs
    exact le_of_tendsto hlim_sub hbound_k
  let tn : ℕ → ℝ := fun k ↦ t + (s - t) / (k + 2 : ℝ)
  have htn_mem : ∀ k, tn k ∈ Set.Ioo t s := by
    intro k
    refine ⟨lt_add_of_pos_right t (div_pos (sub_pos.mpr hs_gt) (by positivity)), ?_⟩
    have hdiv : (s - t) / (k + 2 : ℝ) < s - t := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    linarith
  have htn_lim : Tendsto tn atTop (nhds t) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (s - t) / (k + 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tn] using tendsto_const_nhds.add hdiv
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := hx_lip.continuousOn
  have htn_Icc : ∀ k, tn k ∈ Set.Icc 0 T := fun k ↦
    ⟨ht.1.trans (htn_mem k).1.le, ((htn_mem k).2.trans hs_lt_T).le⟩
  have hxtn_lim : Tendsto (fun k ↦ x (tn k)) atTop (nhds (x t)) :=
    (hx_cont.continuousWithinAt ⟨ht.1, ht.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_lim
        (Eventually.of_forall htn_Icc))
  have hlimit_s : |x s - x t - f (x t) * (s - t)| ≤ (ε / 2) * (s - t) := by
    have hlhs : Tendsto (fun k ↦ |x s - x (tn k) - f (x t) * (s - tn k)|) atTop
        (nhds |x s - x t - f (x t) * (s - t)|) :=
      ((tendsto_const_nhds.sub hxtn_lim).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub htn_lim))).abs
    have hrhs : Tendsto (fun k ↦ (ε / 2) * (s - tn k)) atTop (nhds ((ε / 2) * (s - t))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub htn_lim)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k ↦ hsecant_bound (tn k) (htn_mem k))
  have hquot : |(s - t)⁻¹ * (x s - x t) - f (x t)| =
      (s - t)⁻¹ * |x s - x t - f (x t) * (s - t)| := by
    have hne : s - t ≠ 0 := (sub_pos.mpr hs_gt).ne'
    have heq : (s - t)⁻¹ * (x s - x t) - f (x t) =
        (s - t)⁻¹ * (x s - x t - f (x t) * (s - t)) := by field_simp [hne]
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hs_gt))]
  rw [dist_eq_norm, Real.norm_eq_abs, slope_def_field, div_eq_inv_mul, hquot]
  calc (s - t)⁻¹ * |x s - x t - f (x t) * (s - t)|
      ≤ (s - t)⁻¹ * ((ε / 2) * (s - t)) :=
        mul_le_mul_of_nonneg_left hlimit_s (inv_nonneg.mpr (sub_pos.mpr hs_gt).le)
    _ = ε / 2 := by field_simp [(sub_pos.mpr hs_gt).ne']
    _ < ε := half_lt_self hε

end Papers.arxiv_2202_13629
