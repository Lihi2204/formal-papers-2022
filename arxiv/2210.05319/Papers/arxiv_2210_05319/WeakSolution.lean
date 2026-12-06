module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05319.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Kinetic Fuzzy Alignment Force, Convolution Identity, and Weak Formulation

This module defines the nonlocal smoothed velocity average `fuzzyNonlocalVel`, the kinetic fuzzy
alignment force `fuzzyForce`, the full phase-space drift `phaseVelocity`, the repaired convolution
representation of `fuzzyForce` (together with a compiling counterexample for the omitted `-v`
drift term), admissible spacetime test functions `IsWeakTestFunction`, and distributional
measure-valued solutions `IsWeakFuzzySolution` for `arXiv:2210.05319v1`.

## Main declarations

- `fuzzyNonlocalVel`, `fuzzyForce`, `phaseVelocity`,
  `fuzzyForce_eq_neg_phaseVel_add_fuzzyNonlocalVel`,
  `fuzzyForce_eq_neg_phaseVel_add_setIntegral_mollifiedVelMoment`,
  `fuzzyNonlocalVel_sub_anchor`, `convolution_force_missing_drift_counterexample`:
  kinetic alignment force, Galilean shift identity, repaired convolution representation, and
  counterexample witnessing the omitted `-v` drift term in the unshifted convolution integral.
- `IsWeakTestFunction`, `IsWeakTestFunction.of_compactSupport_Ioo`,
  `fderiv_spacetime_apply_phaseMk`, `IsWeakFuzzySolution`,
  `continuousOn_wassersteinSpace_iff`, `IsWeakFuzzySolution.wassersteinCurve`,
  `IsWeakFuzzySolution.continuousOn_wassersteinCurve`,
  `isWeakFuzzySolution_dirac_zero`, `not_isWeakFuzzySolution_zero`:
  distributional weak formulation, `TauCeti.WassersteinSpace` continuity bridge, and positive and
  negative witnesses.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - `\eqref{fuzzy}` & `\eqref{mezo1}` (lines 223–251): `fuzzyNonlocalVel`, `fuzzyForce`,
    `phaseVelocity`.
  - Definition 1 (`\label{weaksol}`, `\eqref{weaksol-1}`, lines 470–498): `IsWeakTestFunction`,
    `IsWeakFuzzySolution`.
  - Remark 2 (`\label{rem-convol}`, lines 502–516):
    `fuzzyForce_eq_neg_phaseVel_add_setIntegral_mollifiedVelMoment`,
    `convolution_force_missing_drift_counterexample`.

## Formalization Notes

1. Line 249 (`\eqref{mezo1}`) omits the leading minus sign present in `\eqref{fuzzy}` (line 226)
   and required for velocity alignment and for Proposition `\ref{chain}`; `fuzzyForce` uses the
   alignment sign `-(η⁻¹)` (see `unsigned_force_atomic_weak_solution_counterexample` in
   `ParticleSystem.lean`).
2. Line 505 (Remark `\ref{rem-convol}`) omits the `-v` drift term when rewriting `F[f_t](x, v)` via
   `φ * m_1 f_t`; `convolution_force_missing_drift_counterexample` refutes the unshifted formula on
   a stationary translating Dirac measure, and
   `fuzzyForce_eq_neg_phaseVel_add_setIntegral_mollifiedVelMoment` proves the repaired identity
   `-v + η⁻¹ ∫_{B(x, R[f_t](x))} (φ * m_1 f_t)(z) dz`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_05319

/-! ### Alignment Force, Repaired Convolution Representation, and Weak Formulation -/

section AlignmentForceAndWeakSolution

/-- Nonlocal smoothed neighbor velocity average at spatial point `x`. -/
def fuzzyNonlocalVel {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  η⁻¹ • ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) • phaseVel w ∂μ

theorem fuzzyNonlocalVel_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    fuzzyNonlocalVel φ η μ x =
      η⁻¹ • ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) • phaseVel w ∂μ := rfl

/-- Kinetic fuzzy alignment force `F[μ](x, v)` acting at phase-space point `z = (x, v)`. -/
def fuzzyForce {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  -(η⁻¹) • ∫ w, ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z)) (phasePos w) •
    (phaseVel z - phaseVel w) ∂μ

theorem fuzzyForce_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) :
    fuzzyForce φ η μ z = -(η⁻¹) • ∫ w,
      ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z)) (phasePos w) •
        (phaseVel z - phaseVel w) ∂μ := rfl

/-- Full phase-space velocity field `(v, F[μ](x, v))` driving the kinetic alignment equation. -/
def phaseVelocity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) : PhaseSpace d :=
  phaseMk (phaseVel z) (fuzzyForce φ η μ z)

theorem phaseVelocity_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) :
    phaseVelocity φ η μ z = phaseMk (phaseVel z) (fuzzyForce φ η μ z) := rfl

@[simp, grind =]
theorem phasePos_phaseVelocity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) :
    phasePos (phaseVelocity φ η μ z) = phaseVel z := rfl

@[simp, grind =]
theorem phaseVel_phaseVelocity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (μ : Measure (PhaseSpace d)) (z : PhaseSpace d) :
    phaseVel (phaseVelocity φ η μ z) = fuzzyForce φ η μ z := rfl

/-- Integrability of `w ↦ ballKernelWeight φ x r (phasePos w) • phaseVel w` whenever
`Integrable phaseVel μ`. -/
theorem integrable_ballKernelWeight_smul_phaseVel {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    {μ : Measure (PhaseSpace d)} (hvel : Integrable phaseVel μ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (fun w ↦ ballKernelWeight φ x r (phasePos w) • phaseVel w) μ := by
  refine Integrable.mono' hvel.norm
    ((continuous_ballKernelWeight_phasePos hφ x r).aestronglyMeasurable.smul
      hvel.aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ballKernelWeight_nonneg hφ.nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ballKernelWeight_le_one hφ _ _ _)

private lemma ofReal_lt_one_measure {d : ℕ} {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    {η : ℝ} (hη₁ : η < 1) : ENNReal.ofReal η < μ Set.univ := by
  rw [measure_univ]
  exact ENNReal.ofReal_lt_one.mpr hη₁

/-- Galilean shift identity: for any reference velocity `w₀`, `fuzzyNonlocalVel φ η μ x` equals
`w₀ + η⁻¹ • ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) • (phaseVel w - w₀) ∂μ`. -/
theorem fuzzyNonlocalVel_sub_anchor {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hvel : Integrable phaseVel μ) (x w₀ : EuclideanSpace ℝ (Fin d)) :
    fuzzyNonlocalVel φ η μ x =
      w₀ + η⁻¹ • ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) •
        (phaseVel w - w₀) ∂μ := by
  set r := fuzzyRadius φ η μ x
  have hi₁ := integrable_ballKernelWeight_smul_phaseVel hφ hvel x r
  have hi₂ : Integrable (fun w ↦ ballKernelWeight φ x r (phasePos w) • w₀) μ :=
    (integrable_ballKernelWeight_phasePos hφ μ x r).smul_const w₀
  have hsub : ∫ w, ballKernelWeight φ x r (phasePos w) • (phaseVel w - w₀) ∂μ =
      (∫ w, ballKernelWeight φ x r (phasePos w) • phaseVel w ∂μ) -
        (∫ w, ballKernelWeight φ x r (phasePos w) • w₀ ∂μ) := by
    simp_rw [smul_sub]
    exact integral_sub hi₁ hi₂
  have hint_w₀ : ∫ w, ballKernelWeight φ x r (phasePos w) • w₀ ∂μ = η • w₀ := by
    rw [integral_smul_const,
      integral_ballKernelWeight_fuzzyRadius_eq hφ hη₀ (ofReal_lt_one_measure hη₁) x]
  rw [hsub, hint_w₀, smul_sub, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul,
    ← fuzzyNonlocalVel_def, add_sub_cancel]

/-- Decomposition of the alignment force as `-phaseVel z + fuzzyNonlocalVel φ η μ (phasePos z)`. -/
theorem fuzzyForce_eq_neg_phaseVel_add_fuzzyNonlocalVel {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hvel : Integrable phaseVel μ) (z : PhaseSpace d) :
    fuzzyForce φ η μ z = -phaseVel z + fuzzyNonlocalVel φ η μ (phasePos z) := by
  have hshift := fuzzyNonlocalVel_sub_anchor hφ hη₀ hη₁ hvel (phasePos z) (phaseVel z)
  have hneg : ∫ w, ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z)) (phasePos w) •
      (phaseVel z - phaseVel w) ∂μ =
      -∫ w, ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z)) (phasePos w) •
        (phaseVel w - phaseVel z) ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← smul_neg, neg_sub]
  rw [fuzzyForce_def, hneg, neg_smul, smul_neg, neg_neg]
  rw [eq_sub_iff_add_eq'.mpr hshift.symm, sub_eq_neg_add]

/-- Repaired convolution representation of `fuzzyForce φ η μ z` as
`-phaseVel z + η⁻¹ • ∫ y in Metric.ball (phasePos z) (fuzzyRadius φ η μ (phasePos z)),`
`mollifiedVelMoment φ μ y`. -/
theorem fuzzyForce_eq_neg_phaseVel_add_setIntegral_mollifiedVelMoment {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hvel : Integrable phaseVel μ) (z : PhaseSpace d) :
    fuzzyForce φ η μ z = -phaseVel z +
      η⁻¹ • ∫ y in Metric.ball (phasePos z) (fuzzyRadius φ η μ (phasePos z)),
        mollifiedVelMoment φ μ y := by
  rw [fuzzyForce_eq_neg_phaseVel_add_fuzzyNonlocalVel hφ hη₀ hη₁ hvel z,
    fuzzyNonlocalVel_def, setIntegral_mollifiedVelMoment_ball hφ hvel]

/-- Counterexample showing that the unshifted convolution integral
`η⁻¹ • ∫_{B(x, R[μ](x))} (φ * m_1 μ)(y) dy` does not equal `fuzzyForce φ η μ (x, v)` (nor its
negation) when `v ≠ 0`: for a Dirac probability measure concentrated at `(0, e₀)` on
`PhaseSpace 1`, all relative velocities on `μ.support` vanish so `fuzzyForce = 0`, whereas the
unshifted convolution integral evaluates to `e₀ ≠ 0`. -/
theorem convolution_force_missing_drift_counterexample :
    let φ := canonicalFuzzyKernel 1 (1 / 2)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let z₀ : PhaseSpace 1 := phaseMk 0 e₀
    let μ : Measure (PhaseSpace 1) := Measure.dirac z₀
    IsFuzzyKernel (1 / 2) φ ∧ IsProbabilityMeasure μ ∧ Bornology.IsBounded μ.support ∧
      fuzzyForce φ (1 / 2) μ z₀ = 0 ∧
      (1 / 2 : ℝ)⁻¹ •
          (∫ y in Metric.ball (phasePos z₀) (fuzzyRadius φ (1 / 2) μ (phasePos z₀)),
            mollifiedVelMoment φ μ y) = e₀ ∧
      fuzzyForce φ (1 / 2) μ z₀ ≠
        (1 / 2 : ℝ)⁻¹ •
          (∫ y in Metric.ball (phasePos z₀) (fuzzyRadius φ (1 / 2) μ (phasePos z₀)),
            mollifiedVelMoment φ μ y) := by
  dsimp only
  set φ := canonicalFuzzyKernel 1 (1 / 2)
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set z₀ : PhaseSpace 1 := phaseMk 0 e₀
  set μ : Measure (PhaseSpace 1) := Measure.dirac z₀
  have hφ : IsFuzzyKernel (1 / 2) φ := isFuzzyKernel_canonicalFuzzyKernel (by norm_num)
  have hsupp : Bornology.IsBounded μ.support :=
    (Bornology.isBounded_singleton (x := z₀)).subset
      (Measure.support_subset_of_isClosed isClosed_singleton (by simp [μ]))
  have hf0 : fuzzyForce φ (1 / 2) μ z₀ = 0 := by simp [fuzzyForce_def, μ]
  have hvel : Integrable phaseVel μ := integrable_phaseVel_of_isBounded_support hsupp
  have hrep := fuzzyForce_eq_neg_phaseVel_add_setIntegral_mollifiedVelMoment hφ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hvel z₀
  rw [hf0, phaseVel_phaseMk] at hrep
  have hconv : (1 / 2 : ℝ)⁻¹ •
      (∫ y in Metric.ball (phasePos z₀) (fuzzyRadius φ (1 / 2) μ (phasePos z₀)),
        mollifiedVelMoment φ μ y) = e₀ := by
    calc (1 / 2 : ℝ)⁻¹ •
          (∫ y in Metric.ball (phasePos z₀) (fuzzyRadius φ (1 / 2) μ (phasePos z₀)),
            mollifiedVelMoment φ μ y)
        = e₀ + (-e₀ + (1 / 2 : ℝ)⁻¹ •
            (∫ y in Metric.ball (phasePos z₀) (fuzzyRadius φ (1 / 2) μ (phasePos z₀)),
              mollifiedVelMoment φ μ y)) := by abel
      _ = e₀ := by rw [← hrep, add_zero]
  have he₀_ne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
    simp [e₀] at h0
  exact ⟨hφ, inferInstance, hsupp, hf0, hconv, by rw [hf0, hconv]; exact he₀_ne⟩

/-- Admissible spacetime test function `ψ ∈ C^1_b([0, T] × ℝ^{2d})` vanishing on `[T', T]` for
some `T' < T`. -/
structure IsWeakTestFunction {d : ℕ} (T : ℝ) (ψ : ℝ × PhaseSpace d → ℝ) : Prop where
  /-- `ψ` is continuously differentiable on spacetime `ℝ × PhaseSpace d`. -/
  contDiff : ContDiff ℝ 1 ψ
  /-- `ψ` is uniformly bounded. -/
  norm_le : ∃ M : ℝ, ∀ q, ‖ψ q‖ ≤ M
  /-- The Fréchet derivative `fderiv ℝ ψ` is uniformly bounded. -/
  norm_fderiv_le : ∃ M' : ℝ, ∀ q, ‖fderiv ℝ ψ q‖ ≤ M'
  /-- `ψ` vanishes identically for `t ≥ T'` for some `T' < T`. -/
  vanish_near_end : ∃ T' < T, ∀ t, T' ≤ t → ∀ z, ψ (t, z) = 0

/-- Any `C¹` compactly supported test function whose topological support lies inside
`(0, T) × ℝ^{2d}` satisfies `IsWeakTestFunction T ψ`. -/
theorem IsWeakTestFunction.of_compactSupport_Ioo {d : ℕ} {T : ℝ}
    {ψ : ℝ × PhaseSpace d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcomp : IsCompact (tsupport ψ))
    (hsupp : tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Set.univ) :
    IsWeakTestFunction T ψ where
  contDiff := hψ
  norm_le := hψ.continuous.bounded_above_of_compact_support hcomp
  norm_fderiv_le := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) hcomp)
  vanish_near_end := by
    by_cases hne : (tsupport ψ).Nonempty
    · have hK : IsCompact (Prod.fst '' tsupport ψ) := hcomp.image continuous_fst
      have hK_ne : (Prod.fst '' tsupport ψ).Nonempty := hne.image Prod.fst
      obtain ⟨q, hq, hq_eq⟩ := hK.sSup_mem hK_ne
      have hq_lt : sSup (Prod.fst '' tsupport ψ) < T := by
        rw [← hq_eq]
        exact (hsupp hq).1.2
      refine ⟨(sSup (Prod.fst '' tsupport ψ) + T) / 2, by linarith, fun t ht z ↦ ?_⟩
      by_contra hnz
      have hle : t ≤ sSup (Prod.fst '' tsupport ψ) :=
        le_csSup hK.bddAbove ⟨(t, z), subset_tsupport ψ (Function.mem_support.mpr hnz), rfl⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨T - 1, by linarith, fun t _ z ↦ ?_⟩
      by_contra hnz
      have htz := subset_tsupport ψ (Function.mem_support.mpr hnz)
      rw [hne] at htz
      exact htz

/-- Any function whose topological support lies in `Set.Ioo 0 T ×ˢ Set.univ` vanishes at `t = 0`. -/
theorem eq_zero_at_zero_of_tsupport_subset_Ioo {d : ℕ} {T : ℝ}
    {ψ : ℝ × PhaseSpace d → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Set.univ)
    (z : PhaseSpace d) : ψ (0, z) = 0 := by
  by_contra hnz
  exact lt_irrefl 0 (hsupp (subset_tsupport ψ (Function.mem_support.mpr hnz))).1.1

/-- Positive nontrivial witness for `IsWeakTestFunction`: on `ℝ × PhaseSpace 1` with `T = 1`,
there exists a weak test function with `ψ (0, 0) = 1 ≠ 0`. -/
theorem exists_nontrivial_isWeakTestFunction :
    ∃ ψ : ℝ × PhaseSpace 1 → ℝ, IsWeakTestFunction 1 ψ ∧ ψ (0, 0) ≠ 0 := by
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bz : ContDiffBump (0 : PhaseSpace 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψ : ℝ × PhaseSpace 1 → ℝ := fun q ↦ bt q.1 * bz q.2
  have hdiff : ContDiff ℝ 1 ψ := (bt.contDiff.comp contDiff_fst).mul (bz.contDiff.comp contDiff_snd)
  have hts : tsupport ψ ⊆ Metric.closedBall (0 : ℝ) (1 / 2) ×ˢ
      Metric.closedBall (0 : PhaseSpace 1) (1 / 2) := by
    refine closure_minimal (fun q hq ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
    obtain ⟨ht, hz⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hq)
    have ht' : q.1 ∈ Function.support bt := ht
    have hz' : q.2 ∈ Function.support bz := hz
    rw [bt.support_eq] at ht'
    rw [bz.support_eq] at hz'
    exact ⟨Metric.ball_subset_closedBall ht', Metric.ball_subset_closedBall hz'⟩
  have hcomp : IsCompact (tsupport ψ) :=
    IsCompact.of_isClosed_subset
      ((isCompact_closedBall 0 (1 / 2)).prod (isCompact_closedBall 0 (1 / 2)))
      isClosed_closure hts
  refine ⟨ψ, ⟨hdiff, hdiff.continuous.bounded_above_of_compact_support hcomp,
    (hdiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hcomp), ⟨3 / 4, by norm_num, fun t ht z ↦ ?_⟩⟩, ?_⟩
  · have hbt0 : bt t = 0 := bt.zero_of_le_dist (by
      change (1 / 2 : ℝ) ≤ dist t 0
      rw [Real.dist_eq, sub_zero]
      linarith [le_abs_self t])
    simp [ψ, hbt0]
  · have hbt1 : bt 0 = 1 := bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hbz1 : bz 0 = 1 := bz.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [ψ, hbt1, hbz1]

/-- Negative witness for `IsWeakTestFunction`: the constant function `1` fails
`vanish_near_end`. -/
theorem not_isWeakTestFunction_one (d : ℕ) (T : ℝ) :
    ¬ IsWeakTestFunction T (fun _ : ℝ × PhaseSpace d ↦ (1 : ℝ)) := fun h ↦ by
  obtain ⟨T', _, hvan⟩ := h.vanish_near_end
  have h0 := hvan T' le_rfl 0
  norm_num at h0

/-- Coordinate derivative decomposition on spacetime `ℝ × PhaseSpace d`:
`fderiv ℝ ψ (t, z) (1, phaseMk v F)` splits into the time derivative plus the spatial and
velocity directional derivatives. -/
theorem fderiv_spacetime_apply_phaseMk {d : ℕ} {ψ : ℝ × PhaseSpace d → ℝ} {t : ℝ}
    {z : PhaseSpace d} (hdiff : DifferentiableAt ℝ ψ (t, z))
    (v F : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ψ (t, z) (1, phaseMk v F) =
      deriv (fun τ ↦ ψ (τ, z)) t +
        fderiv ℝ (fun x ↦ ψ (t, phaseMk x (phaseVel z))) (phasePos z) v +
        fderiv ℝ (fun w ↦ ψ (t, phaseMk (phasePos z) w)) (phaseVel z) F := by
  set L := fderiv ℝ ψ (t, z)
  have hψ : HasFDerivAt ψ L (t, z) := hdiff.hasFDerivAt
  have hsplit : ((1 : ℝ), phaseMk v F) =
      ((1 : ℝ), (0 : PhaseSpace d)) + ((0 : ℝ), phaseMk v 0) + ((0 : ℝ), phaseMk 0 F) := by
    ext1 <;> simp [← phaseMk_add]
  have ht_deriv : HasDerivAt (fun τ ↦ ψ (τ, z)) (L (1, 0)) t :=
    hψ.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  have hx_fderiv : HasFDerivAt (fun x ↦ ψ (t, phaseMk x (phaseVel z)))
      (L.comp ((ContinuousLinearMap.inr ℝ ℝ (PhaseSpace d)).comp
        ((phaseMkCLM d).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)))))) (phasePos z) := by
    have hin := (hasFDerivAt_const t (phasePos z)).prodMk ((phaseMkCLM d).hasFDerivAt.comp
      (phasePos z) ((hasFDerivAt_id (phasePos z)).prodMk
        (hasFDerivAt_const (phaseVel z) (phasePos z))))
    have hψ' : HasFDerivAt ψ L (t, phaseMk (phasePos z) (phaseVel z)) := by
      simpa [phaseMk_phasePos_phaseVel] using hψ
    exact hψ'.comp (phasePos z) hin
  have hv_fderiv : HasFDerivAt (fun w ↦ ψ (t, phaseMk (phasePos z) w))
      (L.comp ((ContinuousLinearMap.inr ℝ ℝ (PhaseSpace d)).comp
        ((phaseMkCLM d).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)))))) (phaseVel z) := by
    have hin := (hasFDerivAt_const t (phaseVel z)).prodMk ((phaseMkCLM d).hasFDerivAt.comp
      (phaseVel z) ((hasFDerivAt_const (phasePos z) (phaseVel z)).prodMk
        (hasFDerivAt_id (phaseVel z))))
    have hψ' : HasFDerivAt ψ L (t, phaseMk (phasePos z) (phaseVel z)) := by
      simpa [phaseMk_phasePos_phaseVel] using hψ
    exact hψ'.comp (phaseVel z) hin
  rw [hsplit, L.map_add, L.map_add, ht_deriv.deriv, hx_fderiv.fderiv, hv_fderiv.fderiv]
  simp [ContinuousLinearMap.comp_apply]

/-- Measure-valued weak solution to the kinetic fuzzy $q$-closest alignment equation on `[0, T]`
issued at initial datum `f₀`. -/
structure IsWeakFuzzySolution {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η T : ℝ) (f₀ : Measure (PhaseSpace d)) (f : ℝ → Measure (PhaseSpace d)) : Prop where
  /-- Initial condition `f 0 = f₀`. -/
  init_eq : f 0 = f₀
  /-- Each time slice `f t` for `t ∈ [0, T]` is a probability measure. -/
  isProbabilityMeasure : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (f t)
  /-- Each time slice `f t` for `t ∈ [0, T]` has finite second moment. -/
  hasFiniteMoment_two : ∀ t ∈ Set.Icc 0 T, TauCeti.HasFiniteMoment 2 (f t)
  /-- Continuity of `t ↦ f t` on `[0, T]` in the $2$-Wasserstein distance. -/
  continuousOn_wasserstein : ∀ t ∈ Set.Icc 0 T,
    Filter.Tendsto (fun s ↦ TauCeti.wassersteinEDist 2 (f s) (f t)) (𝓝[Set.Icc 0 T] t) (𝓝 0)
  /-- Uniformly bounded support over `t ∈ [0, T]`. -/
  isBounded_iUnion_support : Bornology.IsBounded (⋃ t ∈ Set.Icc 0 T, (f t).support)
  /-- Linear-in-time spatial support diameter bound `diamX (f t) ≤ diamX f₀ + t * diamV f₀`. -/
  diamX_le : ∀ t ∈ Set.Icc 0 T, diamX (f t) ≤ diamX f₀ + t * diamV f₀
  /-- Non-expansion of velocity support diameter `diamV (f t) ≤ diamV f₀`. -/
  diamV_le : ∀ t ∈ Set.Icc 0 T, diamV (f t) ≤ diamV f₀
  /-- Distributional kinetic transport-alignment identity against every `IsWeakTestFunction T ψ`. -/
  weak_eq : ∀ ψ : ℝ × PhaseSpace d → ℝ, IsWeakTestFunction T ψ →
    ∫ t in (0 : ℝ)..T, (∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (f t) z) ∂(f t)) =
      -∫ z, ψ (0, z) ∂f₀

/-- Bridge identifying `continuousOn_wasserstein` with `ContinuousOn` into
`TauCeti.WassersteinSpace 2 (PhaseSpace d)` on `Set.Icc 0 T`. -/
theorem continuousOn_wassersteinSpace_iff {d : ℕ} {T : ℝ}
    {f : ℝ → Measure (PhaseSpace d)}
    (F : ℝ → TauCeti.WassersteinSpace 2 (PhaseSpace d))
    (hF : ∀ t ∈ Set.Icc 0 T,
      ((F t : ProbabilityMeasure (PhaseSpace d)) : Measure (PhaseSpace d)) = f t) :
    ContinuousOn F (Set.Icc 0 T) ↔
      ∀ t ∈ Set.Icc 0 T,
        Filter.Tendsto (fun s ↦ TauCeti.wassersteinEDist 2 (f s) (f t))
          (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
  refine ⟨fun hcont t ht ↦ ?_, fun htend t ht ↦ ?_⟩
  · have hlim := EMetric.tendsto_nhds.mp (hcont t ht)
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_mem_nhdsWithin, hlim ε hε] with s hs hdist
    rw [TauCeti.WassersteinSpace.edist_def, hF s hs, hF t ht] at hdist
    exact hdist.le
  · refine EMetric.tendsto_nhds.mpr fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | htop
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [TauCeti.WassersteinSpace.edist_def]
      exact lt_top_iff_ne_top.mpr (TauCeti.WassersteinSpace.wassersteinEDist_ne_top
        measurable_edist (F s) (F t))
    · filter_upwards [eventually_mem_nhdsWithin,
        (ENNReal.tendsto_nhds_zero.mp (htend t ht)) (ε / 2) (ENNReal.half_pos hε.ne')]
        with s hs hdist
      rw [TauCeti.WassersteinSpace.edist_def, hF s hs, hF t ht]
      exact hdist.trans_lt (ENNReal.half_lt_self hε.ne' htop)

/-- Lift a weak fuzzy solution to a curve `ℝ → TauCeti.WassersteinSpace 2 (PhaseSpace d)`
agreeing with `f t` on `Set.Icc 0 T`. -/
def IsWeakFuzzySolution.wassersteinCurve {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η T : ℝ} {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) :
    TauCeti.WassersteinSpace 2 (PhaseSpace d) :=
  if ht : t ∈ Set.Icc 0 T then
    TauCeti.WassersteinSpace.mk ⟨f t, hsol.isProbabilityMeasure t ht⟩
      (hsol.hasFiniteMoment_two t ht)
  else
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac 0, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 2 0)

theorem IsWeakFuzzySolution.coe_wassersteinCurve_of_mem {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {η T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ((hsol.wassersteinCurve t : ProbabilityMeasure (PhaseSpace d)) : Measure (PhaseSpace d)) =
      f t := by
  rw [IsWeakFuzzySolution.wassersteinCurve]
  split_ifs
  exact (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Every weak fuzzy solution induces a `ContinuousOn` curve into
`TauCeti.WassersteinSpace 2 (PhaseSpace d)` on `Set.Icc 0 T`. -/
theorem IsWeakFuzzySolution.continuousOn_wassersteinCurve {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {η T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ContinuousOn hsol.wassersteinCurve (Set.Icc 0 T) :=
  (continuousOn_wassersteinSpace_iff hsol.wassersteinCurve
    fun _ ht ↦ hsol.coe_wassersteinCurve_of_mem ht).mpr hsol.continuousOn_wasserstein

/-- Positive witness for `IsWeakFuzzySolution`: the stationary Dirac mass at `0 : PhaseSpace d`
is a weak fuzzy solution on `[0, T]` for any kernel `φ` and parameter `η`. -/
theorem isWeakFuzzySolution_dirac_zero {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η T : ℝ) :
    IsWeakFuzzySolution φ η T (Measure.dirac 0) (fun _ ↦ Measure.dirac 0) where
  init_eq := rfl
  isProbabilityMeasure _ _ := inferInstance
  hasFiniteMoment_two _ _ := TauCeti.hasFiniteMoment_dirac 2 0
  continuousOn_wasserstein _ _ := by
    simp [TauCeti.wassersteinEDist_self, tendsto_const_nhds]
  isBounded_iUnion_support := by
    have hsub : (Measure.dirac (0 : PhaseSpace d)).support ⊆ {(0 : PhaseSpace d)} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    exact (Bornology.isBounded_singleton (x := (0 : PhaseSpace d))).subset
      (Set.iUnion₂_subset fun _ _ ↦ hsub)
  diamX_le t _ := by
    have hsub : (Measure.dirac (0 : PhaseSpace d)).support ⊆ {(0 : PhaseSpace d)} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by simp)
    have hdx : diamX (Measure.dirac (0 : PhaseSpace d)) = 0 := by
      refine le_antisymm ?_ (diamX_nonneg _)
      calc diamX (Measure.dirac (0 : PhaseSpace d))
          ≤ Metric.diam ({(0 : EuclideanSpace ℝ (Fin d))}) :=
            Metric.diam_mono (by
              rintro _ ⟨z, hz, rfl⟩
              have hz0 : z = 0 := hsub hz
              simp [hz0])
              Bornology.isBounded_singleton
        _ = 0 := Metric.diam_singleton
    have hdv : diamV (Measure.dirac (0 : PhaseSpace d)) = 0 := by
      refine le_antisymm ?_ (diamV_nonneg _)
      calc diamV (Measure.dirac (0 : PhaseSpace d))
          ≤ Metric.diam ({(0 : EuclideanSpace ℝ (Fin d))}) :=
            Metric.diam_mono (by
              rintro _ ⟨z, hz, rfl⟩
              have hz0 : z = 0 := hsub hz
              simp [hz0])
              Bornology.isBounded_singleton
        _ = 0 := Metric.diam_singleton
    simp [hdx, hdv]
  diamV_le _ _ := le_rfl
  weak_eq ψ hψ := by
    have hvel0 : phaseVelocity φ η (Measure.dirac 0) 0 = 0 := by
      have hf0 : fuzzyForce φ η (Measure.dirac 0) 0 = 0 := by simp [fuzzyForce_def]
      rw [phaseVelocity_def, phaseVel_zero, hf0, phaseMk_zero]
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun s ↦ ψ (s, (0 : PhaseSpace d)))
        (fderiv ℝ ψ (τ, 0) (1, 0)) τ := fun τ ↦
      (hψ.contDiff.differentiable one_ne_zero (τ, (0 : PhaseSpace d))).hasFDerivAt.comp_hasDerivAt
        τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0))
    have hfun : (fun t ↦ ∫ z, fderiv ℝ ψ (t, z) (1, phaseVelocity φ η (Measure.dirac 0) z)
        ∂(Measure.dirac (0 : PhaseSpace d))) = fun t ↦ fderiv ℝ ψ (t, 0) (1, 0) := by
      ext t
      rw [integral_dirac, hvel0]
    have hcont : Continuous (fun τ ↦ fderiv ℝ ψ (τ, (0 : PhaseSpace d)) (1, 0)) :=
      ((hψ.contDiff.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) (hcont.intervalIntegrable 0 T)
    obtain ⟨T', hT', hvan⟩ := hψ.vanish_near_end
    rw [hfun, hftc, hvan T hT'.le 0, zero_sub, integral_dirac]

/-- Negative witness for `IsWeakFuzzySolution` on the nontrivial phase space `PhaseSpace 1`:
the zero measure fails `isProbabilityMeasure`. -/
theorem not_isWeakFuzzySolution_zero (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    ¬ IsWeakFuzzySolution φ η T 0 (fun _ ↦ 0) := fun h ↦ by
  have hp := h.isProbabilityMeasure 0 ⟨le_rfl, hT⟩
  simpa using hp.measure_univ

end AlignmentForceAndWeakSolution

end Papers.arxiv_2210_05319
