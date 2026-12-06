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

public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Papers.arxiv_2210_05319.WeakSolution

import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Force Regularity and Characteristic Flow for Fuzzy Alignment

This module establishes the boundedness and spatial-velocity/$W_1$/$W_2$-Lipschitz regularity of
the kinetic fuzzy alignment force `fuzzyForce` and the global characteristic ODE flow
`characteristicFlow`, its uniqueness on `[0, T]`, and the Lagrangian pushforward representation
`f t = f₀.map (characteristicFlow ... t)` for measure-valued weak solutions (`arXiv:2210.05319v1`).

## Main declarations

- `not_bddAbove_norm_fuzzyForce`, `norm_fuzzyNonlocalVel_le`,
  `norm_fuzzyForce_le_of_norm_vel_le`,
  `IsWeakFuzzySolution.exists_norm_fuzzyNonlocalVel_le`,
  `IsWeakFuzzySolution.exists_norm_fuzzyForce_le_on_support`:
  unrestricted-`v` unboundedness witness for `fuzzyForce` and sharp velocity-bounded estimates.
- `fuzzyForceLipConst`, `norm_fuzzyForce_sub_le`, `lipschitzWith_phaseVelocity`:
  spatial-velocity Lipschitz regularity of `fuzzyForce` and global Lipschitz continuity of
  `phaseVelocity` for all dimensions `d : ℕ` and all mass proportions `0 < η ≤ 1`.
- `fuzzyForceWassersteinConst`, `norm_fuzzyForce_sub_le_wassersteinOne`,
  `norm_fuzzyForce_sub_le_wassersteinTwo`, `continuousOn_fuzzyForce_spacetime`,
  `continuousOn_phaseVelocity_spacetime`:
  uniform $W_1$ and $W_2$ Lipschitz stability of `fuzzyForce` across bounded-support probability
  measures and joint spacetime continuity along weak solutions.
- `clampedPhaseVelocity`, `characteristicFlow`, `characteristicPos`, `characteristicVel`,
  `hasDerivAt_characteristicFlow`, `hasDerivWithinAt_characteristicFlow`,
  `hasDerivWithinAt_characteristicPos`, `hasDerivWithinAt_characteristicVel`,
  `characteristicFlow_unique`, `eq_map_characteristicFlow`:
  global characteristic ODE flow, uniqueness on `[0, T]`, and pushforward representation
  `f t = f₀.map (characteristicFlow ... t)`.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - Proposition 2 (`\label{character}`, lines 682–710): `characteristicFlow`,
    `characteristicPos`, `characteristicVel`, `hasDerivWithinAt_characteristicPos`,
    `hasDerivWithinAt_characteristicVel`, `characteristicFlow_unique`,
    `eq_map_characteristicFlow`.
  - Lemma 2 (`\label{lip}`, lines 716–836) & spacetime continuity (lines 1034–1042):
    `norm_fuzzyNonlocalVel_le`, `norm_fuzzyForce_le_of_norm_vel_le`, `fuzzyForceLipConst`,
    `norm_fuzzyForce_sub_le`, `lipschitzWith_phaseVelocity`, `fuzzyForceWassersteinConst`,
    `norm_fuzzyForce_sub_le_wassersteinOne`, `norm_fuzzyForce_sub_le_wassersteinTwo`,
    `IsWeakFuzzySolution.norm_fuzzyForce_sub_le`,
    `IsWeakFuzzySolution.norm_fuzzyForce_sub_le_wassersteinTwo`,
    `continuousOn_fuzzyForce_spacetime`, `continuousOn_phaseVelocity_spacetime`.

## Formalization Notes

1. Line 717 (Lemma `\ref{lip}`) states that `F[f_t](x, v)` is bounded as a function of
   unrestricted `(t, x, v)`. Because `F[μ](x, v) = -v + fuzzyNonlocalVel φ η μ x`, its norm grows
   linearly as `‖v‖ → ∞` (`not_bddAbove_norm_fuzzyForce`). In fact `fuzzyNonlocalVel` is
   globally bounded on `ℝ^d` (`norm_fuzzyNonlocalVel_le`), so `fuzzyForce` is uniformly bounded
   on any velocity-bounded set and in particular on `⋃ t ∈ [0, T], (f t).support`
   (`norm_fuzzyForce_le_of_norm_vel_le`,
   `IsWeakFuzzySolution.exists_norm_fuzzyForce_le_on_support`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Force Boundedness, Erratum Witness, and Lipschitz Regularity -/

section EtaOneHelpers

private lemma nontrivial_euclidean_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h⟩⟩

private lemma nonempty_admissibleFuzzyRadii_of_le_one {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    (x : EuclideanSpace ℝ (Fin d)) : (admissibleFuzzyRadii φ η μ x).Nonempty := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x).mp (isBounded_phasePos_image hμ)
  set r₀ : ℝ := max R 0 + σ
  have hae : ∀ᵐ w ∂μ, ballKernelWeight φ x r₀ (phasePos w) = 1 := by
    filter_upwards [μ.support_mem_ae] with w hw
    have hd := (Metric.mem_closedBall.mp
      (hR (mem_image_of_mem phasePos hw))).trans (le_max_left R 0)
    exact ballKernelWeight_eq_one_of_dist_add_le hφ (by dsimp only [r₀]; linarith)
  refine ⟨r₀, mem_admissibleFuzzyRadii.mpr ⟨add_pos_of_nonneg_of_pos (le_max_right R 0)
    hφ.sigma_pos, ?_⟩⟩
  rw [integral_congr_ae hae]; simpa using hη₁

private lemma integral_ballKernelWeight_fuzzyRadius_eq_of_isBounded {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hμ : Bornology.IsBounded μ.support) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ w, ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) ∂μ = η := by
  rcases lt_or_eq_of_le hη₁ with hlt | rfl
  · exact integral_ballKernelWeight_fuzzyRadius_eq hφ hη₀
      (by rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr hlt) x
  · set ν := mollifiedSpatialMeasure φ μ; set R := fuzzyRadius φ 1 μ x
    have : IsFiniteMeasure ν := isFiniteMeasure_mollifiedSpatialMeasure hφ μ
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclidean_of_neZero d
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball x (R + 1 / ((n : ℝ) + 1))
    have hB_inter : (⋂ n : ℕ, B n) = Metric.closedBall x R := by
      ext z; simp only [mem_iInter, B, Metric.mem_ball, Metric.mem_closedBall]
      refine ⟨fun hz ↦ ?_, fun hz n ↦ lt_add_of_le_of_pos hz (by positivity)⟩
      by_contra hgt; push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [hz n]
    have htend : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 (ν (Metric.closedBall x R))) := by
      rw [← hB_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
        (fun _ _ hmn ↦ Metric.ball_subset_ball (by gcongr)) ⟨0, measure_ne_top ν _⟩
    have hge_one : (1 : ℝ≥0∞) ≤ ν (Metric.closedBall x R) := by
      refine ge_of_tendsto' htend fun n ↦ ?_
      obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt
        (nonempty_admissibleFuzzyRadii_of_le_one hφ le_rfl hμ x)
        (lt_add_of_pos_right R (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      rw [mem_admissibleFuzzyRadii] at hr_mem
      exact ENNReal.ofReal_one.symm.trans_le ((ENNReal.ofReal_le_ofReal hr_mem.2).trans
        ((mollifiedSpatialMeasure_ball hφ μ x r).symm.trans_le
          (measure_mono (Metric.ball_subset_ball hr_lt.le))))
    have hsphere : ν (Metric.sphere x R) = 0 :=
      mollifiedSpatialMeasure_absolutelyContinuous φ μ (Measure.addHaar_sphere volume x R)
    have hball_ge : (1 : ℝ≥0∞) ≤ ν (Metric.ball x R) :=
      hge_one.trans ((by rw [Metric.ball_union_sphere] : ν (Metric.closedBall x R) =
        ν (Metric.ball x R ∪ Metric.sphere x R)).trans_le
        ((measure_union_le _ _).trans_eq (by rw [hsphere, add_zero])))
    have hball_le : ν (Metric.ball x R) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq
      (by rw [mollifiedSpatialMeasure_univ hφ μ, measure_univ])
    have hball_eq : ν.real (Metric.ball x R) = 1 := by
      rw [measureReal_def, le_antisymm hball_le hball_ge, ENNReal.toReal_one]
    rwa [mollifiedSpatialMeasure_real_ball hφ μ x R,
      setIntegral_mollifiedMassDensity_ball hφ μ x R] at hball_eq

private lemma fuzzyNonlocalVel_one_eq_integral {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    (x : EuclideanSpace ℝ (Fin d)) : fuzzyNonlocalVel φ 1 μ x = ∫ w, phaseVel w ∂μ := by
  have hae : ∀ᵐ w ∂μ, ballKernelWeight φ x (fuzzyRadius φ 1 μ x) (phasePos w) = 1 :=
    (integral_eq_iff_of_ae_le
      (integrable_ballKernelWeight_phasePos hφ μ x (fuzzyRadius φ 1 μ x)) (integrable_const 1)
      (ae_of_all _ fun w ↦ ballKernelWeight_le_one hφ x _ (phasePos w))).mp
      ((integral_ballKernelWeight_fuzzyRadius_eq_of_isBounded hφ one_pos le_rfl hμ x).trans
        (by simp : (1 : ℝ) = ∫ _w : PhaseSpace d, (1 : ℝ) ∂μ))
  rw [fuzzyNonlocalVel_def, inv_one, one_smul]
  exact integral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw, one_smul])

private lemma fuzzyNonlocalVel_sub_anchor_of_le_one {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hμ : Bornology.IsBounded μ.support) (x w₀ : EuclideanSpace ℝ (Fin d)) :
    fuzzyNonlocalVel φ η μ x = w₀ + η⁻¹ • ∫ w,
      ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) • (phaseVel w - w₀) ∂μ := by
  have hvel := integrable_phaseVel_of_isBounded_support hμ; set r := fuzzyRadius φ η μ x
  have hsub : ∫ w, ballKernelWeight φ x r (phasePos w) • (phaseVel w - w₀) ∂μ =
      (∫ w, ballKernelWeight φ x r (phasePos w) • phaseVel w ∂μ) -
        (∫ w, ballKernelWeight φ x r (phasePos w) • w₀ ∂μ) := by
    simp_rw [smul_sub]
    exact integral_sub (integrable_ballKernelWeight_smul_phaseVel hφ hvel x r)
      ((integrable_ballKernelWeight_phasePos hφ μ x r).smul_const w₀)
  have hint_w₀ : ∫ w, ballKernelWeight φ x r (phasePos w) • w₀ ∂μ = η • w₀ := by
    rw [integral_smul_const, integral_ballKernelWeight_fuzzyRadius_eq_of_isBounded hφ hη₀ hη₁ hμ x]
  rw [hsub, hint_w₀, smul_sub, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul,
    ← fuzzyNonlocalVel_def, add_sub_cancel]

private lemma fuzzyForce_eq_neg_phaseVel_add_of_le_one {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hμ : Bornology.IsBounded μ.support) (z : PhaseSpace d) :
    fuzzyForce φ η μ z = -phaseVel z + fuzzyNonlocalVel φ η μ (phasePos z) := by
  by_cases hd : d = 0
  · subst hd; exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd⟩
    have hshift := fuzzyNonlocalVel_sub_anchor_of_le_one hφ hη₀ hη₁ hμ (phasePos z) (phaseVel z)
    have hneg : ∫ w, ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z))
        (phasePos w) • (phaseVel z - phaseVel w) ∂μ =
        -∫ w, ballKernelWeight φ (phasePos z) (fuzzyRadius φ η μ (phasePos z)) (phasePos w) •
          (phaseVel w - phaseVel z) ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [← smul_neg, neg_sub])
    rw [fuzzyForce_def, hneg, neg_smul, smul_neg, neg_neg,
      eq_sub_iff_add_eq'.mpr hshift.symm, sub_eq_neg_add]

private lemma norm_phaseVel_le_of_mem_closedBall {d : ℕ} {R : ℝ} {z : PhaseSpace d}
    (hz : z ∈ Metric.closedBall (0 : PhaseSpace d) R) : ‖phaseVel z‖ ≤ max R 0 :=
  (norm_phaseVel_le z).trans
    ((by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans
      (le_max_left R 0))

end EtaOneHelpers

section ForceBoundedness

/-- For every dimension `d ≥ 1`, mass threshold `0 < η ≤ 1`, bounded-support probability measure
`μ`, and spatial point `x`, the alignment force `fuzzyForce φ η μ (phaseMk x v)` is unbounded in
norm as `v` ranges over `EuclideanSpace ℝ (Fin d)`. -/
theorem not_bddAbove_norm_fuzzyForce {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    (hμ : Bornology.IsBounded μ.support) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ M : ℝ, ∃ v : EuclideanSpace ℝ (Fin d), M < ‖fuzzyForce φ η μ (phaseMk x v)‖ := by
  intro M; let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  set R : ℝ := max M 0 + 1; have hR_pos : 0 < R := by dsimp only [R]; positivity
  refine ⟨fuzzyNonlocalVel φ η μ x - R • e, ?_⟩
  rw [fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hμ, phasePos_phaseMk, phaseVel_phaseMk,
    show -(fuzzyNonlocalVel φ η μ x - R • e) + fuzzyNonlocalVel φ η μ x = R • e by abel,
    norm_smul, Real.norm_of_nonneg hR_pos.le, show ‖e‖ = 1 by simp [e], mul_one]
  dsimp only [R]; linarith [le_max_left M 0]

/-- Uniform spatial bound on `fuzzyNonlocalVel`: if every point in `μ.support` has velocity norm
at most `M_v`, then `‖fuzzyNonlocalVel φ η μ x‖ ≤ M_v` at every spatial point `x`. -/
theorem norm_fuzzyNonlocalVel_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    {M_v : ℝ} (hvel : ∀ z ∈ μ.support, ‖phaseVel z‖ ≤ M_v) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fuzzyNonlocalVel φ η μ x‖ ≤ M_v := by
  have : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨z₀, hz₀⟩ := Filter.Eventually.exists (μ.support_mem_ae : ∀ᵐ z ∂μ, z ∈ μ.support)
  have hMv : 0 ≤ M_v := (norm_nonneg _).trans (hvel z₀ hz₀)
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim (fuzzyNonlocalVel φ η μ x) 0, norm_zero]; exact hMv
  · have : NeZero d := ⟨hd⟩; set r := fuzzyRadius φ η μ x
    rw [fuzzyNonlocalVel_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη₀.le)]
    have hbound : ∀ᵐ w ∂μ, ‖ballKernelWeight φ x r (phasePos w) • phaseVel w‖ ≤
        ballKernelWeight φ x r (phasePos w) * M_v := by
      filter_upwards [μ.support_mem_ae] with w hw
      rw [norm_smul, Real.norm_of_nonneg (ballKernelWeight_nonneg hφ.nonneg x r (phasePos w))]
      exact mul_le_mul_of_nonneg_left (hvel w hw) (ballKernelWeight_nonneg hφ.nonneg x r _)
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
      ((integrable_ballKernelWeight_phasePos hφ μ x r).mul_const M_v) hbound)
      (inv_nonneg.mpr hη₀.le)).trans_eq (by
        rw [integral_mul_const,
          integral_ballKernelWeight_fuzzyRadius_eq_of_isBounded hφ hη₀ hη₁ hμ x,
          inv_mul_cancel_left₀ hη₀.ne'])

/-- Velocity-bounded estimate for `fuzzyForce`: if `μ` is supported in `{w | ‖phaseVel w‖ ≤ M_v}`
and `‖phaseVel z‖ ≤ R_v`, then `‖fuzzyForce φ η μ z‖ ≤ R_v + M_v`. -/
theorem norm_fuzzyForce_le_of_norm_vel_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    {M_v R_v : ℝ} (hvel : ∀ w ∈ μ.support, ‖phaseVel w‖ ≤ M_v)
    {z : PhaseSpace d} (hz : ‖phaseVel z‖ ≤ R_v) : ‖fuzzyForce φ η μ z‖ ≤ R_v + M_v := by
  rw [fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hμ z]
  exact (norm_add_le _ _).trans (by
    rw [norm_neg]; exact add_le_add hz (norm_fuzzyNonlocalVel_le hφ hη₀ hη₁ hμ hvel (phasePos z)))

/-- Every time slice `f t` (`t ∈ [0, T]`) of a weak fuzzy solution has bounded support. -/
theorem IsWeakFuzzySolution.isBounded_support {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η T : ℝ} {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Bornology.IsBounded (f t).support :=
  hsol.isBounded_iUnion_support.subset fun _ hz ↦ Set.mem_biUnion ht hz

/-- When `0 ≤ T`, the initial measure `f₀` of a weak fuzzy solution has bounded support. -/
theorem IsWeakFuzzySolution.isBounded_init_support {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η T : ℝ} {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (hT : 0 ≤ T) : Bornology.IsBounded f₀.support :=
  hsol.init_eq ▸ hsol.isBounded_support ⟨le_rfl, hT⟩

/-- Along any weak fuzzy solution, `fuzzyNonlocalVel φ η (f t) x` is uniformly bounded over all
`t ∈ [0, T]` and `x : EuclideanSpace ℝ (Fin d)`. -/
theorem IsWeakFuzzySolution.exists_norm_fuzzyNonlocalVel_le {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fuzzyNonlocalVel φ η (f t) x‖ ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp
    hsol.isBounded_iUnion_support
  refine ⟨max R 0, le_max_right R 0, fun t ht x ↦ ?_⟩
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  exact norm_fuzzyNonlocalVel_le hφ hη₀ hη₁ (hsol.isBounded_support ht)
    (fun z hz ↦ norm_phaseVel_le_of_mem_closedBall (hR (Set.mem_biUnion ht hz))) x

/-- Along any weak fuzzy solution, `fuzzyForce φ η (f t) z` is uniformly bounded over all
`t ∈ [0, T]` and all `z` in the joint spacetime support `⋃ s ∈ [0, T], (f s).support`. -/
theorem IsWeakFuzzySolution.exists_norm_fuzzyForce_le_on_support {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ z ∈ ⋃ s ∈ Set.Icc 0 T, (f s).support,
      ‖fuzzyForce φ η (f t) z‖ ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp
    hsol.isBounded_iUnion_support
  refine ⟨2 * max R 0, by positivity, fun t ht z hz ↦ ?_⟩
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  exact (norm_fuzzyForce_le_of_norm_vel_le hφ hη₀ hη₁ (hsol.isBounded_support ht)
    (fun w hw ↦ norm_phaseVel_le_of_mem_closedBall (hR (Set.mem_biUnion ht hw)))
    (norm_phaseVel_le_of_mem_closedBall (hR hz))).trans_eq (by ring)

end ForceBoundedness

section ForceLipschitz

/-- Explicit positive Lipschitz constant bounding the spatial and velocity variation of
`fuzzyForce φ η μ` when `diamV μ ≤ D_v`. -/
def fuzzyForceLipConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v : ℝ) : ℝ :=
  max 1 (4 * hφ.supBound * MeasureTheory.shellCapConst d σ * max D_v 0 / η)

/-- Definitional unfolding lemma for `fuzzyForceLipConst`. -/
theorem fuzzyForceLipConst_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v : ℝ) :
    fuzzyForceLipConst hφ η D_v =
      max 1 (4 * hφ.supBound * MeasureTheory.shellCapConst d σ * max D_v 0 / η) := rfl

/-- `fuzzyForceLipConst` is always at least `1`. -/
theorem one_le_fuzzyForceLipConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v : ℝ) : 1 ≤ fuzzyForceLipConst hφ η D_v := le_max_left 1 _

/-- `fuzzyForceLipConst` is strictly positive. -/
theorem fuzzyForceLipConst_pos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v : ℝ) : 0 < fuzzyForceLipConst hφ η D_v :=
  zero_lt_one.trans_le (one_le_fuzzyForceLipConst hφ η D_v)

/-- Monotonicity of `fuzzyForceLipConst` in the velocity diameter bound `D_v` when `0 < η`. -/
theorem fuzzyForceLipConst_mono {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    fuzzyForceLipConst hφ η D₁ ≤ fuzzyForceLipConst hφ η D₂ := by
  rw [fuzzyForceLipConst_def, fuzzyForceLipConst_def]
  have hsup := hφ.supBound_nonneg; have hcap := MeasureTheory.shellCapConst_nonneg d σ; gcongr

/-- Spatial-velocity Lipschitz estimate for `fuzzyForce` on any bounded-support probability
measure `μ` with `diamV μ ≤ D_v` and `0 < η ≤ 1`. -/
theorem norm_fuzzyForce_sub_le {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    {D_v : ℝ} (hDv : diamV μ ≤ D_v) (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    ‖fuzzyForce φ η μ (phaseMk x v) - fuzzyForce φ η μ (phaseMk x' v')‖ ≤
      fuzzyForceLipConst hφ η D_v * (‖x - x'‖ + ‖v - v'‖) := by
  have hc₀_one := one_le_fuzzyForceLipConst hφ η D_v
  have hc₀_pos := fuzzyForceLipConst_pos hφ η D_v
  by_cases hd : d = 0
  · subst hd
    rw [Subsingleton.elim (fuzzyForce φ η μ (phaseMk x v) - fuzzyForce φ η μ (phaseMk x' v')) 0,
      norm_zero]; positivity
  · have : NeZero d := ⟨hd⟩
    rw [fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hμ (phaseMk x v),
      fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hμ (phaseMk x' v'),
      phasePos_phaseMk, phasePos_phaseMk, phaseVel_phaseMk, phaseVel_phaseMk,
      show (-v + fuzzyNonlocalVel φ η μ x) - (-v' + fuzzyNonlocalVel φ η μ x') =
        -(v - v') + (fuzzyNonlocalVel φ η μ x - fuzzyNonlocalVel φ η μ x') by abel]
    have hnonlocal : ‖fuzzyNonlocalVel φ η μ x - fuzzyNonlocalVel φ η μ x'‖ ≤
        fuzzyForceLipConst hφ η D_v * ‖x - x'‖ := by
      rcases lt_or_eq_of_le hη₁ with hlt | rfl
      · have : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
        obtain ⟨z₀, hz₀⟩ := Filter.Eventually.exists (μ.support_mem_ae : ∀ᵐ z ∂μ, z ∈ μ.support)
        set w₀ := phaseVel z₀; have hvel := integrable_phaseVel_of_isBounded_support hμ
        have hmeas_lt : ENNReal.ofReal η < μ Set.univ := by
          rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr hlt
        rw [fuzzyNonlocalVel_sub_anchor hφ hη₀ hlt hvel x w₀,
          fuzzyNonlocalVel_sub_anchor hφ hη₀ hlt hvel x' w₀, add_sub_add_left_eq_sub, ← smul_sub,
          ← integral_sub
            ((integrable_ballKernelWeight_smul_phaseVel hφ hvel x _).sub
              ((integrable_ballKernelWeight_phasePos hφ μ x _).smul_const w₀)
              |>.congr (ae_of_all _ fun w ↦ (smul_sub _ _ _).symm))
            ((integrable_ballKernelWeight_smul_phaseVel hφ hvel x' _).sub
              ((integrable_ballKernelWeight_phasePos hφ μ x' _).smul_const w₀)
              |>.congr (ae_of_all _ fun w ↦ (smul_sub _ _ _).symm))]
        simp_rw [← sub_smul]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη₀.le)]
        set C : ℝ := 4 * hφ.supBound * MeasureTheory.shellCapConst d σ * diamV μ * ‖x - x'‖
        have hsup := hφ.supBound_nonneg; have hcap := MeasureTheory.shellCapConst_nonneg d σ
        have hpt : ∀ᵐ w ∂μ,
            ‖(ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) -
                ballKernelWeight φ x' (fuzzyRadius φ η μ x') (phasePos w)) •
              (phaseVel w - w₀)‖ ≤ C := by
          filter_upwards [μ.support_mem_ae] with w hw
          rw [norm_smul, Real.norm_eq_abs]
          have hK := abs_ballKernelWeight_fuzzyRadius_sub_le_dist hφ hmeas_lt x x' (phasePos w)
          rw [dist_eq_norm] at hK
          exact (mul_le_mul hK (dist_eq_norm (phaseVel w) w₀ ▸ dist_phaseVel_le_diamV hμ hw hz₀)
            (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring)
        have hint_le : ‖∫ w, (ballKernelWeight φ x (fuzzyRadius φ η μ x) (phasePos w) -
              ballKernelWeight φ x' (fuzzyRadius φ η μ x') (phasePos w)) •
            (phaseVel w - w₀) ∂μ‖ ≤ C := by simpa using norm_integral_le_of_norm_le_const hpt
        have hDv_max : diamV μ ≤ max D_v 0 := hDv.trans (le_max_left D_v 0)
        have hcoef : 4 * hφ.supBound * MeasureTheory.shellCapConst d σ * diamV μ / η ≤
            fuzzyForceLipConst hφ η D_v :=
          (div_le_div_of_nonneg_right (by gcongr) hη₀.le).trans (le_max_right 1 _)
        exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hη₀.le)).trans
          ((by dsimp only [C]; ring : η⁻¹ * C =
            (4 * hφ.supBound * MeasureTheory.shellCapConst d σ * diamV μ / η) * ‖x - x'‖).trans_le
            (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)))
      · rw [fuzzyNonlocalVel_one_eq_integral hφ hμ x, fuzzyNonlocalVel_one_eq_integral hφ hμ x',
          sub_self, norm_zero]; positivity
    have h1 := norm_add_le (-(v - v')) (fuzzyNonlocalVel φ η μ x - fuzzyNonlocalVel φ η μ x')
    rw [norm_neg] at h1; nlinarith [norm_nonneg (v - v')]

/-- Global `LipschitzWith` regularity of `phaseVelocity φ η μ` on `PhaseSpace d` for any
bounded-support probability measure `μ` with `diamV μ ≤ D_v` and `0 < η ≤ 1`. -/
theorem lipschitzWith_phaseVelocity {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] (hμ : Bornology.IsBounded μ.support)
    {D_v : ℝ} (hDv : diamV μ ≤ D_v) :
    LipschitzWith (1 + 2 * fuzzyForceLipConst hφ η D_v).toNNReal (phaseVelocity φ η μ) := by
  have hc₀ := fuzzyForceLipConst_pos hφ η D_v
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  rw [Real.coe_toNNReal _ (by linarith), phaseVelocity_def, phaseVelocity_def]
  have hF : dist (fuzzyForce φ η μ z) (fuzzyForce φ η μ z') ≤ fuzzyForceLipConst hφ η D_v *
      (dist (phasePos z) (phasePos z') + dist (phaseVel z) (phaseVel z')) := by
    simpa only [phaseMk_phasePos_phaseVel, dist_eq_norm] using norm_fuzzyForce_sub_le hφ hη₀ hη₁
      hμ hDv (phasePos z) (phasePos z') (phaseVel z) (phaseVel z')
  exact (dist_phaseMk_le_add _ _ _ _).trans ((add_le_add (dist_phaseVel_le z z')
    (hF.trans (mul_le_mul_of_nonneg_left
      (add_le_add (dist_phasePos_le z z') (dist_phaseVel_le z z')) hc₀.le))).trans_eq (by ring))

/-- Explicit positive constant bounding the Wasserstein variation of `fuzzyForce φ η μ`
against `fuzzyForce φ η ν` when `diamV μ ≤ D_v` and `diamV ν ≤ D_v'`. -/
def fuzzyForceWassersteinConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) : ℝ :=
  max 2 ((1 + 4 * hφ.supBound * MeasureTheory.shellCapConst d σ * max (max D_v D_v') 0) / η)

/-- Definitional unfolding lemma for `fuzzyForceWassersteinConst`. -/
theorem fuzzyForceWassersteinConst_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    fuzzyForceWassersteinConst hφ η D_v D_v' =
      max 2 ((1 + 4 * hφ.supBound * MeasureTheory.shellCapConst d σ *
        max (max D_v D_v') 0) / η) := rfl

/-- `fuzzyForceWassersteinConst` is always at least `2`. -/
theorem two_le_fuzzyForceWassersteinConst {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    2 ≤ fuzzyForceWassersteinConst hφ η D_v D_v' := le_max_left 2 _

/-- `fuzzyForceWassersteinConst` is strictly positive. -/
theorem fuzzyForceWassersteinConst_pos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    0 < fuzzyForceWassersteinConst hφ η D_v D_v' :=
  zero_lt_two.trans_le (two_le_fuzzyForceWassersteinConst hφ η D_v D_v')

/-- Symmetry of `fuzzyForceWassersteinConst` in the two velocity diameter bounds. -/
theorem fuzzyForceWassersteinConst_symm {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) (η D_v D_v' : ℝ) :
    fuzzyForceWassersteinConst hφ η D_v D_v' = fuzzyForceWassersteinConst hφ η D_v' D_v := by
  rw [fuzzyForceWassersteinConst_def, fuzzyForceWassersteinConst_def, max_comm D_v D_v']

private lemma exists_optimal_coupling_wassersteinOne {d : ℕ}
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Bornology.IsBounded μ.support) (hν : Bornology.IsBounded ν.support) :
    ∃ π : Measure (PhaseSpace d × PhaseSpace d), TauCeti.IsCoupling π μ ν ∧
      Integrable (fun p : PhaseSpace d × PhaseSpace d ↦ dist p.1 p.2) π ∧
      ∫ p, dist p.1 p.2 ∂π = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_of_isBounded_support hμ)).mp (hasFiniteMoment_of_isBounded_support hν)
  obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hne_top
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ ν ⟨π₀, hπ₀⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨B₁, hB₁⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hμ
  obtain ⟨B₂, hB₂⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp hν
  have hdist_int : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦ dist p.1 p.2) π := by
    refine Integrable.of_bound continuous_dist.aestronglyMeasurable (B₁ + B₂) ?_
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae μ.support_mem_ae,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae ν.support_mem_ae] with p hp₁ hp₂
    rw [Real.norm_of_nonneg dist_nonneg]
    exact (dist_triangle p.1 0 p.2).trans (add_le_add (Metric.mem_closedBall.mp (hB₁ hp₁))
      (by rw [dist_comm]; exact Metric.mem_closedBall.mp (hB₂ hp₂)))
  have heLp : TauCeti.wassersteinEDist 1 μ ν = ENNReal.ofReal (∫ p, dist p.1 p.2 ∂π) := by
    rw [← hπ_eq, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp_rw [eNorm_eq_self, edist_dist]
    exact (ofReal_integral_eq_lintegral_ofReal hdist_int (ae_of_all _ fun _ ↦ dist_nonneg)).symm
  refine ⟨π, hπ, hdist_int, ?_⟩
  have htoReal := congrArg ENNReal.toReal heLp.symm
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ dist_nonneg)] at htoReal

private lemma norm_fuzzyNonlocalVel_sub_le_of_radius_le {d : ℕ} [NeZero d] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) {μ ν : Measure (PhaseSpace d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Bornology.IsBounded μ.support) (hν : Bornology.IsBounded ν.support)
    {D_v D_v' : ℝ} (hDv' : diamV ν ≤ D_v') {x : EuclideanSpace ℝ (Fin d)}
    (hR : fuzzyRadius φ η ν x ≤ fuzzyRadius φ η μ x) :
    ‖fuzzyNonlocalVel φ η μ x - fuzzyNonlocalVel φ η ν x‖ ≤
      fuzzyForceWassersteinConst hφ η D_v D_v' * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨π, hπ, hdist_int, hdist_eq⟩ := exists_optimal_coupling_wassersteinOne hμ hν
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : NeBot (ae ν) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero ν)
  obtain ⟨z_ν, hz_ν⟩ := Filter.Eventually.exists (ν.support_mem_ae : ∀ᵐ z ∂ν, z ∈ ν.support)
  set w₀ := phaseVel z_ν; set R_μ := fuzzyRadius φ η μ x; set R_ν := fuzzyRadius φ η ν x
  have hvel_μ := integrable_phaseVel_of_isBounded_support hμ
  have hvel_ν := integrable_phaseVel_of_isBounded_support hν
  let g_μ : PhaseSpace d → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ ballKernelWeight φ x R_μ (phasePos w) • (phaseVel w - w₀)
  let g_ν : PhaseSpace d → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ ballKernelWeight φ x R_ν (phasePos w) • (phaseVel w - w₀)
  have hg_μ_int : Integrable g_μ μ :=
    ((integrable_ballKernelWeight_smul_phaseVel hφ hvel_μ x R_μ).sub
      ((integrable_ballKernelWeight_phasePos hφ μ x R_μ).smul_const w₀)).congr
      (ae_of_all _ fun w ↦ (smul_sub _ _ _).symm)
  have hg_ν_int : Integrable g_ν ν :=
    ((integrable_ballKernelWeight_smul_phaseVel hφ hvel_ν x R_ν).sub
      ((integrable_ballKernelWeight_phasePos hφ ν x R_ν).smul_const w₀)).congr
      (ae_of_all _ fun w ↦ (smul_sub _ _ _).symm)
  have hdiff_eq : fuzzyNonlocalVel φ η μ x - fuzzyNonlocalVel φ η ν x =
      η⁻¹ • ∫ p, (g_μ p.1 - g_ν p.2) ∂π := by
    rw [fuzzyNonlocalVel_sub_anchor hφ hη₀ hη₁ hvel_μ x w₀,
      fuzzyNonlocalVel_sub_anchor hφ hη₀ hη₁ hvel_ν x w₀, add_sub_add_left_eq_sub, ← smul_sub,
      ← hπ.integral_comp_fst hg_μ_int.aestronglyMeasurable,
      ← hπ.integral_comp_snd hg_ν_int.aestronglyMeasurable,
      ← integral_sub (hπ.integrable_comp_fst hg_μ_int) (hπ.integrable_comp_snd hg_ν_int)]
  set L_K : ℝ := 2 * hφ.supBound * MeasureTheory.shellCapConst d σ
  have hL_K_nn : 0 ≤ L_K :=
    mul_nonneg (mul_nonneg zero_le_two hφ.supBound_nonneg) (MeasureTheory.shellCapConst_nonneg d σ)
  let dom : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦ (1 + L_K * diamV ν) * dist p.1 p.2 +
    (ballKernelWeight φ x R_μ (phasePos p.2) - ballKernelWeight φ x R_ν (phasePos p.2)) * diamV ν
  have hK_μ_snd := hπ.integrable_comp_snd (integrable_ballKernelWeight_phasePos hφ ν x R_μ)
  have hK_ν_snd := hπ.integrable_comp_snd (integrable_ballKernelWeight_phasePos hφ ν x R_ν)
  have hdom_int : Integrable dom π :=
    (hdist_int.const_mul (1 + L_K * diamV ν)).add ((hK_μ_snd.sub hK_ν_snd).mul_const (diamV ν))
  have hpt : ∀ᵐ p ∂π, ‖g_μ p.1 - g_ν p.2‖ ≤ dom p := by
    filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae ν.support_mem_ae]
      with p hp₂
    let A₁ := ballKernelWeight φ x R_μ (phasePos p.1) • (phaseVel p.1 - phaseVel p.2)
    let A₂ := (ballKernelWeight φ x R_μ (phasePos p.1) -
      ballKernelWeight φ x R_μ (phasePos p.2)) • (phaseVel p.2 - w₀)
    let A₃ := (ballKernelWeight φ x R_μ (phasePos p.2) -
      ballKernelWeight φ x R_ν (phasePos p.2)) • (phaseVel p.2 - w₀)
    have hV₂ := dist_eq_norm (phaseVel p.2) w₀ ▸ dist_phaseVel_le_diamV hν hp₂ hz_ν
    have h1 : ‖A₁‖ ≤ dist p.1 p.2 := by
      dsimp only [A₁]
      rw [norm_smul, Real.norm_of_nonneg (ballKernelWeight_nonneg hφ.nonneg _ _ _), ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (ballKernelWeight_le_one hφ _ _ _)).trans
        (dist_phaseVel_le p.1 p.2)
    have h2 : ‖A₂‖ ≤ L_K * diamV ν * dist p.1 p.2 := by
      dsimp only [A₂]; rw [norm_smul, Real.norm_eq_abs]
      have hK := (abs_ballKernelWeight_sub_le_dist_center hφ x (phasePos p.1)
        (phasePos p.2) R_μ).trans (mul_le_mul_of_nonneg_left (dist_phasePos_le p.1 p.2) hL_K_nn)
      exact (mul_le_mul hK hV₂ (norm_nonneg _)
        (mul_nonneg hL_K_nn dist_nonneg)).trans_eq (by ring)
    have hK_mono := sub_nonneg.mpr (ballKernelWeight_mono hφ x hR (phasePos p.2))
    have h3 : ‖A₃‖ ≤ (ballKernelWeight φ x R_μ (phasePos p.2) -
        ballKernelWeight φ x R_ν (phasePos p.2)) * diamV ν := by
      dsimp only [A₃]; rw [norm_smul, Real.norm_of_nonneg hK_mono]
      exact mul_le_mul_of_nonneg_left hV₂ hK_mono
    rw [show g_μ p.1 - g_ν p.2 = A₁ + A₂ + A₃ by
      dsimp only [g_μ, g_ν, A₁, A₂, A₃]; simp only [smul_sub, sub_smul]; abel]
    exact ((norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp only [dom]; ring))
  have hterm3 : ∫ p, (ballKernelWeight φ x R_μ (phasePos p.2) -
      ballKernelWeight φ x R_ν (phasePos p.2)) ∂π ≤ L_K * ∫ p, dist p.1 p.2 ∂π := by
    have hK_μ_fst := hπ.integrable_comp_fst (integrable_ballKernelWeight_phasePos hφ μ x R_μ)
    have hη_lt_μ : ENNReal.ofReal η < μ Set.univ := by
      rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr hη₁
    have hη_lt_ν : ENNReal.ofReal η < ν Set.univ := by
      rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr hη₁
    rw [integral_sub hK_μ_snd hK_ν_snd,
      hπ.integral_comp_snd (integrable_ballKernelWeight_phasePos hφ ν x R_μ).aestronglyMeasurable,
      hπ.integral_comp_snd (integrable_ballKernelWeight_phasePos hφ ν x R_ν).aestronglyMeasurable,
      integral_ballKernelWeight_fuzzyRadius_eq hφ hη₀ hη_lt_ν x,
      ← integral_ballKernelWeight_fuzzyRadius_eq hφ hη₀ hη_lt_μ x,
      ← hπ.integral_comp_snd (integrable_ballKernelWeight_phasePos hφ ν x R_μ).aestronglyMeasurable,
      ← hπ.integral_comp_fst (integrable_ballKernelWeight_phasePos hφ μ x R_μ).aestronglyMeasurable,
      ← integral_sub hK_μ_snd hK_μ_fst]
    refine (integral_mono (hK_μ_snd.sub hK_μ_fst) (hdist_int.const_mul L_K) fun p ↦ ?_).trans_eq
      (integral_const_mul _ _)
    change ballKernelWeight φ x R_μ (phasePos p.2) - ballKernelWeight φ x R_μ (phasePos p.1) ≤ _
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
      ((abs_ballKernelWeight_sub_le_dist_center hφ x (phasePos p.1) (phasePos p.2) R_μ).trans
        (mul_le_mul_of_nonneg_left (dist_phasePos_le p.1 p.2) hL_K_nn)))
  have hdom_le : ∫ p, dom p ∂π ≤
      (1 + 2 * L_K * diamV ν) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have hi₁ : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
        (1 + L_K * diamV ν) * dist p.1 p.2) π := hdist_int.const_mul _
    have hi₂ : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
        (ballKernelWeight φ x R_μ (phasePos p.2) -
          ballKernelWeight φ x R_ν (phasePos p.2)) * diamV ν) π :=
      (hK_μ_snd.sub hK_ν_snd).mul_const _
    have heq : ∫ p, dom p ∂π = (1 + L_K * diamV ν) * (∫ p, dist p.1 p.2 ∂π) +
        (∫ p, (ballKernelWeight φ x R_μ (phasePos p.2) -
          ballKernelWeight φ x R_ν (phasePos p.2)) ∂π) * diamV ν := by
      dsimp only [dom]; rw [integral_add hi₁ hi₂, integral_const_mul, integral_mul_const]
    have hmul := mul_le_mul_of_nonneg_right hterm3 (diamV_nonneg ν)
    rw [heq]; rw [hdist_eq] at hmul ⊢; linarith
  have hDv'_max : diamV ν ≤ max (max D_v D_v') 0 :=
    hDv'.trans ((le_max_right D_v D_v').trans (le_max_left _ 0))
  have hcoef : (1 + 2 * L_K * diamV ν) / η ≤ fuzzyForceWassersteinConst hφ η D_v D_v' := by
    rw [fuzzyForceWassersteinConst_def]
    refine (div_le_div_of_nonneg_right ?_ hη₀.le).trans (le_max_right 2 _)
    rw [show 2 * L_K * diamV ν = 4 * hφ.supBound * MeasureTheory.shellCapConst d σ * diamV ν by
      dsimp only [L_K]; ring]
    have hsup := hφ.supBound_nonneg; have hcap := MeasureTheory.shellCapConst_nonneg d σ; gcongr
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη₀.le)]
  exact ((mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le hdom_int hpt).trans hdom_le)
    (inv_nonneg.mpr hη₀.le)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg)

/-- Uniform $1$-Wasserstein Lipschitz bound on `fuzzyForce φ η μ z - fuzzyForce φ η ν z` across
bounded-support probability measures `μ, ν` with `diamV μ ≤ D_v`, `diamV ν ≤ D_v'`, and
`0 < η ≤ 1`. -/
theorem norm_fuzzyForce_sub_le_wassersteinOne {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Bornology.IsBounded μ.support) (hν : Bornology.IsBounded ν.support)
    {D_v D_v' : ℝ} (hDv : diamV μ ≤ D_v) (hDv' : diamV ν ≤ D_v') (z : PhaseSpace d) :
    ‖fuzzyForce φ η μ z - fuzzyForce φ η ν z‖ ≤
      fuzzyForceWassersteinConst hφ η D_v D_v' * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hc₁_pos := fuzzyForceWassersteinConst_pos hφ η D_v D_v'
  by_cases hd : d = 0
  · subst hd
    rw [Subsingleton.elim (fuzzyForce φ η μ z - fuzzyForce φ η ν z) 0, norm_zero]
    exact mul_nonneg hc₁_pos.le ENNReal.toReal_nonneg
  · have : NeZero d := ⟨hd⟩
    rw [fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hμ z,
      fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ hν z, add_sub_add_left_eq_sub]
    set x := phasePos z
    rcases lt_or_eq_of_le hη₁ with hlt | rfl
    · rcases le_total (fuzzyRadius φ η ν x) (fuzzyRadius φ η μ x) with hR | hR
      · exact norm_fuzzyNonlocalVel_sub_le_of_radius_le hφ hη₀ hlt hμ hν hDv' hR
      · rw [norm_sub_rev, fuzzyForceWassersteinConst_symm,
          TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν]
        exact norm_fuzzyNonlocalVel_sub_le_of_radius_le hφ hη₀ hlt hν hμ hDv hR
    · obtain ⟨π, hπ, hdist_int, hdist_eq⟩ := exists_optimal_coupling_wassersteinOne hμ hν
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hvel_μ := integrable_phaseVel_of_isBounded_support hμ
      have hvel_ν := integrable_phaseVel_of_isBounded_support hν
      rw [fuzzyNonlocalVel_one_eq_integral hφ hμ x, fuzzyNonlocalVel_one_eq_integral hφ hν x,
        ← hπ.integral_comp_fst hvel_μ.aestronglyMeasurable,
        ← hπ.integral_comp_snd hvel_ν.aestronglyMeasurable,
        ← integral_sub (hπ.integrable_comp_fst hvel_μ) (hπ.integrable_comp_snd hvel_ν)]
      have h1 : ‖∫ p, (phaseVel p.1 - phaseVel p.2) ∂π‖ ≤ ∫ p, dist p.1 p.2 ∂π :=
        norm_integral_le_of_norm_le hdist_int (ae_of_all _ fun p ↦
          dist_eq_norm (phaseVel p.1) (phaseVel p.2) ▸ dist_phaseVel_le p.1 p.2)
      rw [hdist_eq] at h1
      have hc₁_two := two_le_fuzzyForceWassersteinConst hφ 1 D_v D_v'
      nlinarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ ν)]

/-- Uniform $2$-Wasserstein Lipschitz bound on `fuzzyForce φ η μ z - fuzzyForce φ η ν z` across
bounded-support probability measures `μ, ν` with `diamV μ ≤ D_v`, `diamV ν ≤ D_v'`, and
`0 < η ≤ 1`. -/
theorem norm_fuzzyForce_sub_le_wassersteinTwo {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    {μ ν : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Bornology.IsBounded μ.support) (hν : Bornology.IsBounded ν.support)
    {D_v D_v' : ℝ} (hDv : diamV μ ≤ D_v) (hDv' : diamV ν ≤ D_v') (z : PhaseSpace d) :
    ‖fuzzyForce φ η μ z - fuzzyForce φ η ν z‖ ≤
      fuzzyForceWassersteinConst hφ η D_v D_v' * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have hne_top : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_of_isBounded_support hμ)).mp (hasFiniteMoment_of_isBounded_support hν)
  exact (norm_fuzzyForce_sub_le_wassersteinOne hφ hη₀ hη₁ hμ hν hDv hDv' z).trans
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hne_top (TauCeti.wassersteinEDist_mono_exponent (by norm_num) μ ν))
      (fuzzyForceWassersteinConst_pos hφ η D_v D_v').le)

/-- Spatial-velocity Lipschitz bound on `fuzzyForce φ η (f t)` along a weak fuzzy solution
`hsol : IsWeakFuzzySolution φ η T f₀ f` at every `t ∈ [0, T]`. -/
theorem IsWeakFuzzySolution.norm_fuzzyForce_sub_le {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x x' v v' : EuclideanSpace ℝ (Fin d)) :
    ‖fuzzyForce φ η (f t) (phaseMk x v) - fuzzyForce φ η (f t) (phaseMk x' v')‖ ≤
      fuzzyForceLipConst hφ η (diamV f₀) * (‖x - x'‖ + ‖v - v'‖) := by
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  exact Papers.arxiv_2210_05319.norm_fuzzyForce_sub_le hφ hη₀ hη₁ (hsol.isBounded_support ht)
    (hsol.diamV_le t ht) x x' v v'

/-- Global `LipschitzWith` regularity of `phaseVelocity φ η (f t)` along a weak fuzzy solution at
every `t ∈ [0, T]`, uniformly in `t`. -/
theorem IsWeakFuzzySolution.lipschitzWith_phaseVelocity {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    LipschitzWith (1 + 2 * fuzzyForceLipConst hφ η (diamV f₀)).toNNReal
      (phaseVelocity φ η (f t)) := by
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  exact Papers.arxiv_2210_05319.lipschitzWith_phaseVelocity hφ hη₀ hη₁ (hsol.isBounded_support ht)
    (hsol.diamV_le t ht)

/-- Pointwise $2$-Wasserstein Lipschitz bound between `fuzzyForce φ η (f t) z` and
`fuzzyForce φ η (f' t) z` for any two weak fuzzy solutions at `t ∈ [0, T]`. -/
theorem IsWeakFuzzySolution.norm_fuzzyForce_sub_le_wassersteinTwo {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ f₀' : Measure (PhaseSpace d)}
    {f f' : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    (hsol' : IsWeakFuzzySolution φ η T f₀' f') {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    ‖fuzzyForce φ η (f t) z - fuzzyForce φ η (f' t) z‖ ≤
      fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀') *
        (TauCeti.wassersteinEDist 2 (f t) (f' t)).toReal := by
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  have : IsProbabilityMeasure (f' t) := hsol'.isProbabilityMeasure t ht
  exact Papers.arxiv_2210_05319.norm_fuzzyForce_sub_le_wassersteinTwo hφ hη₀ hη₁
    (hsol.isBounded_support ht) (hsol'.isBounded_support ht)
    (hsol.diamV_le t ht) (hsol'.diamV_le t ht) z

/-- Joint spacetime continuity of `(t, z) ↦ fuzzyForce φ η (f t) z` on `Set.Icc 0 T ×ˢ Set.univ`
for any weak fuzzy solution `hsol`. -/
theorem continuousOn_fuzzyForce_spacetime {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ContinuousOn (fun q : ℝ × PhaseSpace d ↦ fuzzyForce φ η (f q.1) q.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set c₀ := fuzzyForceLipConst hφ η (diamV f₀)
  set c₁ := fuzzyForceWassersteinConst hφ η (diamV f₀) (diamV f₀)
  have hc₀_pos := fuzzyForceLipConst_pos hφ η (diamV f₀)
  have hc₁_pos := fuzzyForceWassersteinConst_pos hφ η (diamV f₀) (diamV f₀)
  rintro ⟨t, z⟩ ⟨ht, _⟩; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hsol.continuousOn_wassersteinCurve t ht)
      (ε / (2 * c₁)) (div_pos hε (by positivity))
  set δ₂ : ℝ := ε / (4 * c₀)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (div_pos hε (by positivity)),
    fun ⟨s, z'⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
  have hprod : max (dist s t) (dist z' z) < min δ₁ δ₂ := by
    rwa [← Prod.dist_eq (x := (s, z')) (y := (t, z))]
  have hs_dist := (le_max_left (dist s t) (dist z' z)).trans_lt (hprod.trans_le (min_le_left _ _))
  have hz_dist := (le_max_right (dist s t) (dist z' z)).trans_lt (hprod.trans_le (min_le_right _ _))
  have : IsProbabilityMeasure (f s) := hsol.isProbabilityMeasure s hs
  have : IsProbabilityMeasure (f t) := hsol.isProbabilityMeasure t ht
  have hW_lt : (TauCeti.wassersteinEDist 2 (f s) (f t)).toReal < ε / (2 * c₁) := by
    have hcurve := hδ₁ hs hs_dist
    rwa [TauCeti.WassersteinSpace.dist_def, hsol.coe_wassersteinCurve_of_mem hs,
      hsol.coe_wassersteinCurve_of_mem ht] at hcurve
  have hterm1 : ‖fuzzyForce φ η (f s) z' - fuzzyForce φ η (f t) z'‖ < ε / 2 :=
    (norm_fuzzyForce_sub_le_wassersteinTwo hφ hη₀ hη₁ (hsol.isBounded_support hs)
      (hsol.isBounded_support ht) (hsol.diamV_le s hs) (hsol.diamV_le t ht) z').trans_lt
      ((mul_lt_mul_of_pos_left hW_lt hc₁_pos).trans_eq (by dsimp only [c₁]; field_simp))
  have hterm2 : ‖fuzzyForce φ η (f t) z' - fuzzyForce φ η (f t) z‖ < ε / 2 := by
    have hle : ‖fuzzyForce φ η (f t) z' - fuzzyForce φ η (f t) z‖ ≤
        c₀ * (dist (phasePos z') (phasePos z) + dist (phaseVel z') (phaseVel z)) := by
      simpa only [phaseMk_phasePos_phaseVel, dist_eq_norm] using
        hsol.norm_fuzzyForce_sub_le hφ hη₀ hη₁ ht (phasePos z') (phasePos z)
          (phaseVel z') (phaseVel z)
    exact (hle.trans (mul_le_mul_of_nonneg_left
      (by linarith [dist_phasePos_le z' z, dist_phaseVel_le z' z]) hc₀_pos.le)).trans_lt
      ((mul_lt_mul_of_pos_left (by linarith : 2 * dist z' z < 2 * δ₂) hc₀_pos).trans_eq
        (by dsimp only [δ₂, c₀]; field_simp; ring))
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fuzzyForce φ η (f t) z') _).trans_lt
    ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

/-- Joint spacetime continuity of `(t, z) ↦ phaseVelocity φ η (f t) z` on
`Set.Icc 0 T ×ˢ Set.univ` for any weak fuzzy solution `hsol`. -/
theorem continuousOn_phaseVelocity_spacetime {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ContinuousOn (fun q : ℝ × PhaseSpace d ↦ phaseVelocity φ η (f q.1) q.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  rw [show (fun q : ℝ × PhaseSpace d ↦ phaseVelocity φ η (f q.1) q.2) =
      fun q ↦ phaseMk (phaseVel q.2) (fuzzyForce φ η (f q.1) q.2) from
    funext fun q ↦ phaseVelocity_def φ η (f q.1) q.2]
  exact continuous_phaseMk.comp_continuousOn
    ((continuous_phaseVel.comp continuous_snd).continuousOn.prodMk
      (continuousOn_fuzzyForce_spacetime hφ hη₀ hη₁ hsol))

end ForceLipschitz

/-! ### Part 2: Characteristic Flow, Uniqueness, and Pushforward Representation -/

section CharacteristicRepresentation

private lemma clamp_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : max 0 (min T t) ∈ Set.Icc 0 T :=
  ⟨le_max_left 0 _, max_le hT (min_le_left T t)⟩

private lemma clamp_eq_of_mem_Icc {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : max 0 (min T t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Time-clamped phase-space velocity field `phaseVelocity φ η (f (max 0 (min T t))) z`
extending the kinetic alignment drift from `[0, T]` to all times `t : ℝ`. -/
def clampedPhaseVelocity {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η T : ℝ)
    (f : ℝ → Measure (PhaseSpace d)) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  phaseVelocity φ η (f (max 0 (min T t))) z

/-- Definitional unfolding lemma for `clampedPhaseVelocity`. -/
theorem clampedPhaseVelocity_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η T : ℝ)
    (f : ℝ → Measure (PhaseSpace d)) (t : ℝ) (z : PhaseSpace d) :
    clampedPhaseVelocity φ η T f t z = phaseVelocity φ η (f (max 0 (min T t))) z := rfl

/-- On `[0, T]`, `clampedPhaseVelocity` agrees with `phaseVelocity`. -/
@[simp, grind =]
theorem clampedPhaseVelocity_of_mem_Icc {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η T : ℝ)
    (f : ℝ → Measure (PhaseSpace d)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (z : PhaseSpace d) :
    clampedPhaseVelocity φ η T f t z = phaseVelocity φ η (f t) z := by
  rw [clampedPhaseVelocity_def, clamp_eq_of_mem_Icc ht]

/-- Joint continuity on `ℝ × PhaseSpace d` of `clampedPhaseVelocity` along a weak fuzzy
solution when `0 ≤ T`. -/
theorem continuous_clampedPhaseVelocity {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    Continuous (uncurry (clampedPhaseVelocity φ η T f)) :=
  (continuousOn_phaseVelocity_spacetime hφ hη₀ hη₁ hsol).comp_continuous
    ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
    fun p ↦ ⟨clamp_mem_Icc hT p.1, mem_univ p.2⟩

/-- Uniform global spatial `LipschitzWith` bound on `clampedPhaseVelocity` along a weak fuzzy
solution when `0 ≤ T`. -/
theorem lipschitzWith_clampedPhaseVelocity {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) :
    LipschitzWith (1 + 2 * fuzzyForceLipConst hφ η (diamV f₀)).toNNReal
      (clampedPhaseVelocity φ η T f t) :=
  hsol.lipschitzWith_phaseVelocity hφ hη₀ hη₁ (clamp_mem_Icc hT t)

/-- Uniform norm bound at `0 : PhaseSpace d` for `clampedPhaseVelocity` across all `t : ℝ`. -/
theorem exists_norm_clampedPhaseVelocity_zero_le {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f) :
    ∃ M : ℝ, ∀ t : ℝ, ‖clampedPhaseVelocity φ η T f t 0‖ ≤ M := by
  obtain ⟨M, hM_nn, hM⟩ := hsol.exists_norm_fuzzyNonlocalVel_le hφ hη₀ hη₁
  refine ⟨M, fun t ↦ ?_⟩
  set s := max 0 (min T t); have hs := clamp_mem_Icc hT t
  have : IsProbabilityMeasure (f s) := hsol.isProbabilityMeasure s hs
  rw [clampedPhaseVelocity_def, phaseVelocity_def, phaseVel_zero,
    fuzzyForce_eq_neg_phaseVel_add_of_le_one hφ hη₀ hη₁ (hsol.isBounded_support hs) 0,
    phaseVel_zero, phasePos_zero, neg_zero, zero_add]
  exact le_of_sq_le_sq (by
    rw [norm_phaseMk_sq, norm_zero, zero_pow two_ne_zero, zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM s hs 0) 2) hM_nn

/-- Global characteristic flow `Z_t[f](z)` on `PhaseSpace d` associated with a weak fuzzy
solution `hsol`, initialized at `t = 0`. -/
def characteristicFlow {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  ODE.nonautonomousFlow (clampedPhaseVelocity φ η T f)
    (continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol) 0 t z

/-- Definitional unfolding lemma for `characteristicFlow`. -/
theorem characteristicFlow_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) :
    characteristicFlow hφ hη₀ hη₁ hT hsol t z =
      ODE.nonautonomousFlow (clampedPhaseVelocity φ η T f)
        (continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
        (lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
        (exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol) 0 t z := rfl

/-- `characteristicFlow` equals the identity at `t = 0`. -/
@[simp, grind =]
theorem characteristicFlow_zero {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (z : PhaseSpace d) :
    characteristicFlow hφ hη₀ hη₁ hT hsol 0 z = z := ODE.nonautonomousFlow_self _ _ _ _ 0 z

/-- Spatial position component `X_t[f](z)` of `characteristicFlow`. -/
def characteristicPos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) :
    EuclideanSpace ℝ (Fin d) := phasePos (characteristicFlow hφ hη₀ hη₁ hT hsol t z)

/-- Definitional unfolding lemma for `characteristicPos`. -/
theorem characteristicPos_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) :
    characteristicPos hφ hη₀ hη₁ hT hsol t z =
      phasePos (characteristicFlow hφ hη₀ hη₁ hT hsol t z) := rfl

/-- `characteristicPos` equals `phasePos z` at `t = 0`. -/
@[simp, grind =]
theorem characteristicPos_zero {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (z : PhaseSpace d) :
    characteristicPos hφ hη₀ hη₁ hT hsol 0 z = phasePos z := by
  rw [characteristicPos_def, characteristicFlow_zero]

/-- Velocity component `V_t[f](z)` of `characteristicFlow`. -/
def characteristicVel {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) :
    EuclideanSpace ℝ (Fin d) := phaseVel (characteristicFlow hφ hη₀ hη₁ hT hsol t z)

/-- Definitional unfolding lemma for `characteristicVel`. -/
theorem characteristicVel_def {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (t : ℝ) (z : PhaseSpace d) :
    characteristicVel hφ hη₀ hη₁ hT hsol t z =
      phaseVel (characteristicFlow hφ hη₀ hη₁ hT hsol t z) := rfl

/-- `characteristicVel` equals `phaseVel z` at `t = 0`. -/
@[simp, grind =]
theorem characteristicVel_zero {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) (z : PhaseSpace d) :
    characteristicVel hφ hη₀ hη₁ hT hsol 0 z = phaseVel z := by
  rw [characteristicVel_def, characteristicFlow_zero]

/-- Pairing `characteristicPos` and `characteristicVel` reconstructs `characteristicFlow`. -/
@[simp, grind =]
theorem phaseMk_characteristicPos_characteristicVel {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    (t : ℝ) (z : PhaseSpace d) :
    phaseMk (characteristicPos hφ hη₀ hη₁ hT hsol t z)
      (characteristicVel hφ hη₀ hη₁ hT hsol t z) =
      characteristicFlow hφ hη₀ hη₁ hT hsol t z := phaseMk_phasePos_phaseVel _

/-- At every time `t ∈ [0, T]`, `characteristicFlow` satisfies the exact two-sided time
derivative `HasDerivAt` driven by `phaseVelocity φ η (f t)`. -/
theorem hasDerivAt_characteristicFlow {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    HasDerivAt (fun u ↦ characteristicFlow hφ hη₀ hη₁ hT hsol u z)
      (phaseVelocity φ η (f t) (characteristicFlow hφ hη₀ hη₁ hT hsol t z)) t := by
  rw [← clampedPhaseVelocity_of_mem_Icc φ η T f ht]
  exact ODE.hasDerivAt_nonautonomousFlow (clampedPhaseVelocity φ η T f)
    (continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol)
    (exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol) 0 t z

/-- Interior `HasDerivAt` specialization on `Set.Ioo 0 T` for `characteristicFlow`. -/
theorem hasDerivAt_characteristicFlow_of_mem_Ioo {d : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T) {f₀ : Measure (PhaseSpace d)}
    {f : ℝ → Measure (PhaseSpace d)} (hsol : IsWeakFuzzySolution φ η T f₀ f)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (z : PhaseSpace d) :
    HasDerivAt (fun u ↦ characteristicFlow hφ hη₀ hη₁ hT hsol u z)
      (phaseVelocity φ η (f t) (characteristicFlow hφ hη₀ hη₁ hT hsol t z)) t :=
  hasDerivAt_characteristicFlow hφ hη₀ hη₁ hT hsol (Ioo_subset_Icc_self ht) z

/-- Within `[0, T]`, `characteristicFlow` satisfies `HasDerivWithinAt` driven by
`phaseVelocity φ η (f t)`. -/
theorem hasDerivWithinAt_characteristicFlow {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    HasDerivWithinAt (fun u ↦ characteristicFlow hφ hη₀ hη₁ hT hsol u z)
      (phaseVelocity φ η (f t) (characteristicFlow hφ hη₀ hη₁ hT hsol t z)) (Set.Icc 0 T) t :=
  (hasDerivAt_characteristicFlow hφ hη₀ hη₁ hT hsol ht z).hasDerivWithinAt

/-- Position ODE `(d/dt) X_t(z) = V_t(z)` on `Set.Icc 0 T`. -/
theorem hasDerivWithinAt_characteristicPos {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    HasDerivWithinAt (fun u ↦ characteristicPos hφ hη₀ hη₁ hT hsol u z)
      (characteristicVel hφ hη₀ hη₁ hT hsol t z) (Set.Icc 0 T) t := by
  simpa only [Function.comp_def, phasePosCLM_apply, phasePos_phaseVelocity,
    ← characteristicPos_def, ← characteristicVel_def] using
    (phasePosCLM d).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_characteristicFlow hφ hη₀ hη₁ hT hsol ht z)

/-- Velocity ODE `(d/dt) V_t(z) = F[f_t](X_t(z), V_t(z))` on `Set.Icc 0 T`. -/
theorem hasDerivWithinAt_characteristicVel {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (z : PhaseSpace d) :
    HasDerivWithinAt (fun u ↦ characteristicVel hφ hη₀ hη₁ hT hsol u z)
      (fuzzyForce φ η (f t) (characteristicFlow hφ hη₀ hη₁ hT hsol t z)) (Set.Icc 0 T) t := by
  simpa only [Function.comp_def, phaseVelCLM_apply, phaseVel_phaseVelocity,
    ← characteristicVel_def] using
    (phaseVelCLM d).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_characteristicFlow hφ hη₀ hη₁ hT hsol ht z)

/-- Uniqueness of characteristics on `[0, T]`: any curve `γ : ℝ → PhaseSpace d` initialized at
`γ 0 = z` with `HasDerivWithinAt γ (phaseVelocity φ η (f t) (γ t)) (Set.Icc 0 T) t` for all
`t ∈ Set.Icc 0 T` coincides with `characteristicFlow` on `[0, T]`. -/
theorem characteristicFlow_unique {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {γ : ℝ → PhaseSpace d} {z : PhaseSpace d}
    (hγ₀ : γ 0 = z)
    (hγ : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (phaseVelocity φ η (f t) (γ t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, γ t = characteristicFlow hφ hη₀ hη₁ hT hsol t z := by
  set K : ℝ := 1 + 2 * fuzzyForceLipConst hφ η (diamV f₀)
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith [fuzzyForceLipConst_pos hφ η (diamV f₀)]
  have hdiff := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun u ↦ γ u - characteristicFlow hφ hη₀ hη₁ hT hsol u z)
    (f' := fun u ↦ phaseVelocity φ η (f u) (γ u) -
      phaseVelocity φ η (f u) (characteristicFlow hφ hη₀ hη₁ hT hsol u z))
    (K := K) (a := 0) (b := T) (c := 0)
    (fun u hu ↦ (hγ u hu).sub (hasDerivWithinAt_characteristicFlow hφ hη₀ hη₁ hT hsol hu z))
    (fun u hu ↦ by
      have hlip := (hsol.lipschitzWith_phaseVelocity hφ hη₀ hη₁ hu).norm_sub_le (γ u)
        (characteristicFlow hφ hη₀ hη₁ hT hsol u z)
      rwa [Real.coe_toNNReal _ hK_nn] at hlip)
    ⟨le_rfl, hT⟩ (by rw [hγ₀, characteristicFlow_zero, sub_self])
  exact fun t ht ↦ sub_eq_zero.mp (hdiff t ht)

/-- **Pushforward representation of weak solutions**: every weak fuzzy solution `f` on `[0, T]`
is the pushforward `f₀.map (characteristicFlow ... t)` of its initial measure `f₀` along its
characteristic flow at every time `t ∈ [0, T]`. -/
theorem eq_map_characteristicFlow {d : ℕ} {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsFuzzyKernel σ φ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : Measure (PhaseSpace d)} {f : ℝ → Measure (PhaseSpace d)}
    (hsol : IsWeakFuzzySolution φ η T f₀ f) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t = f₀.map (characteristicFlow hφ hη₀ hη₁ hT hsol t) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let W_ext : ℝ → TauCeti.WassersteinSpace 2 (PhaseSpace d) :=
    fun s ↦ hsol.wassersteinCurve (max 0 (min T s))
  have hW_cont : Continuous W_ext := hsol.continuousOn_wassersteinCurve.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) (clamp_mem_Icc hT)
  let ν : ℝ → FiniteMeasure (PhaseSpace d) :=
    fun s ↦ (W_ext s : ProbabilityMeasure _).toFiniteMeasure
  have hν_eq : ∀ s ∈ Set.Icc 0 T, (ν s : Measure (PhaseSpace d)) = f s := fun s hs ↦ by
    dsimp only [ν, W_ext]
    rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, clamp_eq_of_mem_Icc hs]
    exact hsol.coe_wassersteinCurve_of_mem hs
  have hν_cont : Continuous ν := ProbabilityMeasure.toFiniteMeasure_continuous.comp
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp hW_cont)
  have hν_meas : Measurable fun s ↦ (ν s : Measure (PhaseSpace d)) :=
    MeasureTheory.measurable_measure_of_measurable_integral_boundedContinuousFunction fun g ↦
      (continuous_iff_continuousAt.mpr fun s₀ ↦
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν_cont.continuousAt g).measurable
  set v := clampedPhaseVelocity φ η T f
  have hv_cont := continuous_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol
  have hv_lip := lipschitzWith_clampedPhaseVelocity hφ hη₀ hη₁ hT hsol
  have hv_bound := exists_norm_clampedPhaseVelocity_zero_le hφ hη₀ hη₁ hT hsol
  have hc : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (PhaseSpace d))) v 0 T := by
    refine ⟨hν_meas, hv_cont.measurable, ?_, ?_, fun ψ hψ hψc hψs ↦ ?_⟩
    · refine (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_Ioo fun s _ ↦ ?_).trans_lt
        (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.one_lt_top measure_Ioo_lt_top)
      dsimp only [ν]
      rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, measure_univ]
    · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PhaseSpace d)).mp
        hsol.isBounded_iUnion_support
      obtain ⟨M_F, _, hMF⟩ := hsol.exists_norm_fuzzyForce_le_on_support hφ hη₀ hη₁
      set B : ℝ := max R 0 + M_F
      refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal B) measurableSet_Ioo
        fun s hs ↦ ?_).trans_lt (by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
      have hs_Icc := Ioo_subset_Icc_self hs; rw [hν_eq s hs_Icc]
      have : IsProbabilityMeasure (f s) := hsol.isProbabilityMeasure s hs_Icc
      have hae : ∀ᵐ z ∂(f s), ‖v s z‖ₑ ≤ ENNReal.ofReal B := by
        filter_upwards [(f s).support_mem_ae] with z hz
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        have hvel_z := norm_phaseVel_le_of_mem_closedBall (hR (Set.mem_biUnion hs_Icc hz))
        have hforce_z := hMF s hs_Icc z (Set.mem_biUnion hs_Icc hz)
        dsimp only [v]
        rw [clampedPhaseVelocity_of_mem_Icc φ η T f hs_Icc z, phaseVelocity_def,
          ← dist_zero_right, ← phaseMk_zero]
        exact (dist_phaseMk_le_add _ _ _ _).trans
          (by simp only [dist_zero_right]; dsimp only [B]; linarith)
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    · have h0 := hsol.weak_eq ψ (IsWeakTestFunction.of_compactSupport_Ioo (hψ.of_le (by simp))
        hψc hψs)
      rw [show ∫ z, ψ (0, z) ∂f₀ = 0 by simp [eq_zero_at_zero_of_tsupport_subset_Ioo hψs],
        neg_zero, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at h0
      refine (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_).trans h0
      have hs_Icc := Ioo_subset_Icc_self hs; rw [hν_eq s hs_Icc]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [v]; rw [clampedPhaseVelocity_of_mem_Icc φ η T f hs_Icc z])
  have hmap := MeasureTheory.eq_map_flow_of_isContinuityEquation hv_cont hv_lip
    (Φ := ODE.nonautonomousFlow v hv_cont hv_lip hv_bound)
    (fun s z ↦ ODE.nonautonomousFlow_self v hv_cont hv_lip hv_bound s z)
    (fun s z τ ↦ ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound s τ z)
    hc hν_cont.continuousOn ht
  rwa [hν_eq t ht, hν_eq 0 ⟨le_rfl, hT⟩, hsol.init_eq] at hmap

end CharacteristicRepresentation

end Papers.arxiv_2210_05319
