module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.HilbertSobolevMetric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Compactness Counterexamples under the Hilbert–Sobolev Distance

This module formalizes two concrete counterexamples on `[0, 1]` and `[0, 1]^2` demonstrating
that compactness under the Hilbert–Sobolev distance $d_{\mathcal{L}}$ alone does not imply
either a uniform Lipschitz constant or uniform ($C^0$) continuity:

1. **1D tent sequence (`tentPolicy`)** on $X = [0, 1], U = [0, 1]$:
   - `tentPolicy n` converges to `zeroPolicy1D` in $d_{\mathcal{L}}$, so
     `{zeroPolicy1D} ∪ Set.range tentPolicy` is compact in $d_{\mathcal{L}}$;
   - yet `tentPolicy n` has slope $2(n+1)^2 \to \infty$, so no uniform Lipschitz constant exists
     (`not_uniform_lipschitzWith_tentPolicy`).
2. **2D radial log-cutoff sequence (`logSpikePolicy`)** on $X = [0, 1]^2, U = [0, 1]$ centered at
   `center2D = (1/2, 1/2)`:
   - `logSpikePolicy n` converges to `zeroPolicy2D` in $d_{\mathcal{L}}$ (since the $H^1$-seminorm
     squared of the radial log-cutoff decays as $O(1/n)$), so
     `{zeroPolicy2D} ∪ Set.range logSpikePolicy` is compact in $d_{\mathcal{L}}$;
   - yet `(logSpikePolicy n center2D) = 1 - 1/n → 1 ≠ 0 = zeroPolicy2D center2D`, so point
     evaluation and uniform $C^0$ domination by $d_{\mathcal{L}}$ fail
     (`tendsto_logSpikePolicy_center_ne_zero`).

## Main declarations

- `Papers.«arxiv-2206.09085».tentPolicy`, `Papers.«arxiv-2206.09085».zeroPolicy1D`,
  `Papers.«arxiv-2206.09085».tendsto_hilbertSobolevDist_tentPolicy`,
  `Papers.«arxiv-2206.09085».isCompact_tentPolicySet`,
  `Papers.«arxiv-2206.09085».not_uniform_lipschitzWith_tentPolicy`.
- `Papers.«arxiv-2206.09085».center2D`, `Papers.«arxiv-2206.09085».logSpikePolicy`,
  `Papers.«arxiv-2206.09085».zeroPolicy2D`,
  `Papers.«arxiv-2206.09085».tendsto_hilbertSobolevDist_logSpikePolicy`,
  `Papers.«arxiv-2206.09085».isCompact_logSpikePolicySet`,
  `Papers.«arxiv-2206.09085».tendsto_logSpikePolicy_center_ne_zero`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 2.2 (`Lemma 1`):
  counterexamples establishing that `d_L`-compactness alone neither implies uniform Lipschitzness
  nor controls $C^0$ deviations in dimension $n_x \ge 2$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

private def e1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem e1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : e1Equiv x = x 0 := rfl

private theorem measurePreserving_e1Equiv : MeasurePreserving e1Equiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem norm_fin_one_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs _

private theorem dist_fin_one_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  simpa [dist_eq_norm] using norm_fin_one_eq (x - y)

private theorem abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private theorem isCompact_insert_range_of_tendsto {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {x₀ : α} (hu : Tendsto (fun n ↦ dist (u n) x₀) atTop (𝓝 0)) :
    IsCompact (insert x₀ (Set.range u)) := by
  classical
  have hu' : Tendsto u atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.2 hu
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hcover
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hcover (Set.mem_insert x₀ _))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu'.eventually ((hUopen i₀).mem_nhds hi₀))
  have hmem : ∀ n : Fin N, ∃ i, u n ∈ U i := fun n ↦
    Set.mem_iUnion.1 (hcover (Set.mem_insert_of_mem x₀ ⟨n, rfl⟩))
  choose f hf using hmem
  refine ⟨insert i₀ (Finset.univ.image f), fun x hx ↦ ?_⟩
  rcases hx with rfl | ⟨n, rfl⟩
  · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hi₀
  · by_cases hn : N ≤ n
    · exact Set.mem_biUnion (Finset.mem_insert_self _ _) (hN n hn)
    · have hlt : n < N := Nat.lt_of_not_le hn
      exact Set.mem_biUnion (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_univ ⟨n, hlt⟩))) (hf ⟨n, hlt⟩)

/-! ### 1. 1D tent sequence on $[0, 1]$:
$d_{\mathcal{L}}$-compactness without uniform Lipschitzness -/

section TentCounterexample

/-- Height $1 / (n + 1)^2$ of the $n$-th 1D tent policy. -/
@[expose] def tentHeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

/-- Half-width $1 / (2 (n + 1)^3)$ of the $n$-th 1D tent policy. -/
@[expose] def tentHalfWidth (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1) ^ 3)

/-- Slope $2 (n + 1)$ of the $n$-th 1D tent policy. -/
@[expose] def tentSlope (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

private theorem tentHeight_eq (n : ℕ) : tentHeight n = tentSlope n * tentHalfWidth n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [tentHeight, tentSlope, tentHalfWidth]
  field_simp

/-- Ambient 1D tent function on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def tentFun (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ max 0 (tentHeight n - tentSlope n * |x 0 - tentHalfWidth n|)

/-- Every value of `tentFun n` lies in `[0, 1]`. -/
theorem tentFun_mem_unitBox (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    tentFun n x ∈ (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [SetLike.mem_coe, mem_unitBoxDomain]
  intro i
  rw [Fin.eq_zero i]
  dsimp only [tentFun, WithLp.ofLp_toLp]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h1 : tentHeight n ≤ 1 := by
    rw [tentHeight, div_le_one (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have h2 : 0 ≤ tentSlope n * |x 0 - tentHalfWidth n| := by
    unfold tentSlope; positivity
  linarith

/-- Global Lipschitz bound for `tentFun n`. -/
theorem lipschitzWith_tentFun (n : ℕ) :
    LipschitzWith ⟨tentSlope n, by unfold tentSlope; positivity⟩ (tentFun n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_fin_one_eq]
  dsimp only [tentFun, WithLp.ofLp_toLp, NNReal.coe_mk]
  have hs : 0 ≤ tentSlope n := by unfold tentSlope; positivity
  calc |max 0 (tentHeight n - tentSlope n * |x 0 - tentHalfWidth n|) -
          max 0 (tentHeight n - tentSlope n * |y 0 - tentHalfWidth n|)|
      ≤ |(tentHeight n - tentSlope n * |x 0 - tentHalfWidth n|) -
          (tentHeight n - tentSlope n * |y 0 - tentHalfWidth n|)| :=
        abs_max_zero_sub_max_zero_le _ _
    _ = |tentSlope n * (|y 0 - tentHalfWidth n| - |x 0 - tentHalfWidth n|)| := by
        congr 1; ring
    _ = tentSlope n * |(|y 0 - tentHalfWidth n| - |x 0 - tentHalfWidth n|)| := by
        rw [abs_mul, abs_of_nonneg hs]
    _ ≤ tentSlope n * |(y 0 - tentHalfWidth n) - (x 0 - tentHalfWidth n)| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hs
    _ = tentSlope n * |x 0 - y 0| := by
        congr 1; rw [show (y 0 - tentHalfWidth n) - (x 0 - tentHalfWidth n) = -(x 0 - y 0) by
          ring, abs_neg]
    _ = tentSlope n * dist x y := by rw [dist_fin_one_eq]

/-- 1D tent policy sequence on $X = [0, 1]$, $U = [0, 1]$. -/
@[expose] def tentPolicy (n : ℕ) : LipPolicy (unitBoxDomain 1) (unitBoxDomain 1) where
  toFun x := ⟨tentFun n x.1, tentFun_mem_unitBox n x.1⟩
  exists_lipschitzWith := ⟨⟨tentSlope n, by unfold tentSlope; positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_tentFun n).dist_le_mul x.1 y.1⟩

/-- Pointwise evaluation of `tentPolicy`. -/
@[simp]
theorem tentPolicy_apply (n : ℕ) (x : ↥(unitBoxDomain 1)) :
    (tentPolicy n x).1 = tentFun n x.1 := rfl

/-- Zero control policy on $[0, 1] \to [0, 1]$. -/
@[expose] def zeroPolicy1D : LipPolicy (unitBoxDomain 1) (unitBoxDomain 1) :=
  zeroPolicy (unitBoxDomain 1) ((mem_unitBoxDomain 0).2 fun _ ↦ ⟨le_rfl, zero_le_one⟩)

private theorem weakJacobian_zeroPolicy {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (h0 : (0 : EuclideanSpace ℝ (Fin nu)) ∈ (U : Set _)) :
    weakJacobian (zeroPolicy X h0) =ᵐ[volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))]
      0 := by
  have heq : Set.EqOn (fun _ : EuclideanSpace ℝ (Fin nx) ↦ (0 : EuclideanSpace ℝ (Fin nu)))
      (policyExtendZero (zeroPolicy X h0)) (X : Set (EuclideanSpace ℝ (Fin nx))) := by
    intro x hx
    rw [policyExtendZero_of_mem _ hx, zeroPolicy_apply]
  have hd : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))),
      DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin nx) ↦ (0 : EuclideanSpace ℝ (Fin nu))) x :=
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const _
  filter_upwards [weakJacobian_ae_eq_of_eqOn (zeroPolicy X h0) heq hd] with x hx
  simp [hx]

/-- The 1D tent sequence converges to `zeroPolicy1D` in `hilbertSobolevDist`. -/
theorem tendsto_hilbertSobolevDist_tentPolicy :
    Tendsto (fun n ↦ hilbertSobolevDist (tentPolicy n) zeroPolicy1D) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, hilbertSobolevDist (tentPolicy n) zeroPolicy1D ^ 2 ≤
      1 / ((n : ℝ) + 1) ^ 7 + 4 / ((n : ℝ) + 1) := by
    intro n
    let S : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | 0 ≤ x 0 ∧ x 0 ≤ 2 * tentHalfWidth n}
    have hS_meas : MeasurableSet S := by
      have heq : S = e1Equiv ⁻¹' Set.Icc 0 (2 * tentHalfWidth n) := by
        ext x; simp [S, e1Equiv_apply]
      rw [heq]
      exact e1Equiv.measurable measurableSet_Icc
    have hS_vol : volume.real S = 2 * tentHalfWidth n := by
      have heq : S = e1Equiv ⁻¹' Set.Icc 0 (2 * tentHalfWidth n) := by
        ext x; simp [S, e1Equiv_apply]
      have hw : 0 ≤ 2 * tentHalfWidth n := by unfold tentHalfWidth; positivity
      rw [heq, measureReal_def, measurePreserving_e1Equiv.measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hw]
    have hS_lt_top : volume S ≠ ⊤ := by
      have heq : S = e1Equiv ⁻¹' Set.Icc 0 (2 * tentHalfWidth n) := by
        ext x; simp [S, e1Equiv_apply]
      rw [heq, measurePreserving_e1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have htent_zero_outside : ∀ x ∉ S, tentFun n x = 0 := by
      intro x hxS
      have hor : x 0 < 0 ∨ 2 * tentHalfWidth n < x 0 := by
        simp only [S, Set.mem_ofPred_eq, not_and_or, not_le] at hxS
        exact hxS
      have hwpos : 0 < tentHalfWidth n := by unfold tentHalfWidth; positivity
      have hge : tentHalfWidth n ≤ |x 0 - tentHalfWidth n| := by
        rcases hor with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hs0 : tentHeight n - tentSlope n * |x 0 - tentHalfWidth n| ≤ 0 := by
        rw [tentHeight_eq]
        nlinarith [show 0 ≤ tentSlope n by unfold tentSlope; positivity]
      ext i
      rw [Fin.eq_zero i]
      dsimp only [tentFun, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
      exact max_eq_left hs0
    have hval_le : ∀ x ∈ (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ‖policyExtendZero (tentPolicy n) x - policyExtendZero zeroPolicy1D x‖ ^ 2 ≤
          S.indicator (fun _ ↦ tentHeight n ^ 2) x := by
      intro x hx
      rw [policyExtendZero_of_mem _ hx, policyExtendZero_of_mem _ hx, tentPolicy_apply,
        zeroPolicy1D, zeroPolicy_apply, sub_zero]
      dsimp only
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, norm_fin_one_eq]
        have h1 : |tentFun n x 0| ≤ tentHeight n := by
          dsimp only [tentFun, WithLp.ofLp_toLp]
          have hnn : 0 ≤ max 0 (tentHeight n - tentSlope n * |x 0 - tentHalfWidth n|) :=
            le_max_left _ _
          rw [abs_of_nonneg hnn]
          exact max_le (by unfold tentHeight; positivity)
            (sub_le_self _ (mul_nonneg (by unfold tentSlope; positivity) (abs_nonneg _)))
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [Set.indicator_of_notMem hxS, htent_zero_outside x hxS]
        simp
    have hval_int : ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ‖policyExtendZero (tentPolicy n) x - policyExtendZero zeroPolicy1D x‖ ^ 2 ≤
        2 * tentHalfWidth n * tentHeight n ^ 2 := by
      have hint_ind : Integrable (S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ tentHeight n ^ 2))
          volume := (integrableOn_const (hs := hS_lt_top)).integrable_indicator hS_meas
      calc ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
              ‖policyExtendZero (tentPolicy n) x - policyExtendZero zeroPolicy1D x‖ ^ 2
          ≤ ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
              S.indicator (fun _ ↦ tentHeight n ^ 2) x :=
            setIntegral_mono_on (integrableOn_policyExtendZero_sub_sq _ _)
              hint_ind.integrableOn (unitBoxDomain 1).isCompact.isClosed.measurableSet hval_le
        _ ≤ ∫ x, S.indicator (fun _ ↦ tentHeight n ^ 2) x :=
            setIntegral_le_integral hint_ind
              (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
        _ = 2 * tentHalfWidth n * tentHeight n ^ 2 := by
            rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, hS_vol]
    have hgrad_ae : (fun x ↦ ‖weakJacobian (tentPolicy n) x - weakJacobian zeroPolicy1D x‖ ^ 2)
        ≤ᵐ[volume.restrict (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))]
        S.indicator (fun _ ↦ tentSlope n ^ 2) := by
      have heq_on : Set.EqOn (tentFun n) (policyExtendZero (tentPolicy n))
          (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
        intro x hx
        rw [policyExtendZero_of_mem _ hx, tentPolicy_apply]
      have hdiff : ∀ᵐ x ∂(volume.restrict (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))),
          DifferentiableAt ℝ (tentFun n) x :=
        ae_restrict_of_ae (lipschitzWith_tentFun n).ae_differentiableAt
      have hz0 : weakJacobian zeroPolicy1D =ᵐ[
          volume.restrict (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1)))] 0 :=
        weakJacobian_zeroPolicy ((mem_unitBoxDomain 0).2 fun _ ↦ ⟨le_rfl, zero_le_one⟩)
      filter_upwards [weakJacobian_ae_eq_of_eqOn (tentPolicy n) heq_on hdiff, hz0]
        with x hx1 hx0
      rw [hx1, hx0, Pi.zero_apply, sub_zero]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        have hnorm : ‖clmToJacobianCLM 1 1 (fderiv ℝ (tentFun n) x)‖ ≤ tentSlope n := by
          calc ‖clmToJacobianCLM 1 1 (fderiv ℝ (tentFun n) x)‖
              ≤ √((1 : ℕ) : ℝ) * ‖fderiv ℝ (tentFun n) x‖ :=
                norm_clmToJacobianCLM_le (fderiv ℝ (tentFun n) x)
            _ = ‖fderiv ℝ (tentFun n) x‖ := by simp
            _ ≤ tentSlope n := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_tentFun n)
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      · rw [Set.indicator_of_notMem hxS]
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0 ∨ 2 * tentHalfWidth n < y 0} :=
          (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) continuous_const).union
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
        have hxopen : x ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0 ∨ 2 * tentHalfWidth n < y 0} := by
          simp only [S, Set.mem_ofPred_eq, not_and_or, not_le] at hxS
          exact hxS
        have hev : tentFun n =ᶠ[𝓝 x] fun _ ↦ 0 :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds hxopen) fun y hy ↦
            htent_zero_outside y fun hmem ↦ hy.elim (fun hlt ↦ not_le_of_gt hlt hmem.1)
              (fun hgt ↦ not_le_of_gt hgt hmem.2)
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero, norm_zero, sq, mul_zero]
    have hgrad_int : ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ‖weakJacobian (tentPolicy n) x - weakJacobian zeroPolicy1D x‖ ^ 2 ≤
        2 * tentHalfWidth n * tentSlope n ^ 2 := by
      have hint_ind : Integrable (S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) ↦ tentSlope n ^ 2))
          volume := (integrableOn_const (hs := hS_lt_top)).integrable_indicator hS_meas
      calc ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
              ‖weakJacobian (tentPolicy n) x - weakJacobian zeroPolicy1D x‖ ^ 2
          ≤ ∫ x in (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))),
              S.indicator (fun _ ↦ tentSlope n ^ 2) x :=
            integral_mono_ae (integrableOn_weakJacobian_sub_sq _ _) hint_ind.integrableOn hgrad_ae
        _ ≤ ∫ x, S.indicator (fun _ ↦ tentSlope n ^ 2) x :=
            setIntegral_le_integral hint_ind
              (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
        _ = 2 * tentHalfWidth n * tentSlope n ^ 2 := by
            rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, hS_vol]
    rw [hilbertSobolevDist_sq_eq_integral]
    have halg : 2 * tentHalfWidth n * tentHeight n ^ 2 + 2 * tentHalfWidth n * tentSlope n ^ 2 =
        1 / ((n : ℝ) + 1) ^ 7 + 4 / ((n : ℝ) + 1) := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [tentHalfWidth, tentHeight, tentSlope]
      field_simp
      ring
    linarith [hval_int, hgrad_int, halg]
  have hsq_tend : Tendsto (fun n ↦ hilbertSobolevDist (tentPolicy n) zeroPolicy1D ^ 2) atTop
      (𝓝 0) := by
    have h7 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 7) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 7) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hpow
    have h1 : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 7 + 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using h7.add h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ sq_nonneg _) hbound
  have hsqrt := hsq_tend.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)

/-- `{zeroPolicy1D} ∪ Set.range tentPolicy` is compact in `hilbertSobolevDist`. -/
theorem isCompact_tentPolicySet :
    IsCompact (insert zeroPolicy1D (Set.range tentPolicy)) :=
  isCompact_insert_range_of_tendsto tendsto_hilbertSobolevDist_tentPolicy

/-- No uniform Lipschitz constant covers `tentPolicy`. -/
theorem not_uniform_lipschitzWith_tentPolicy :
    ∀ C : ℝ≥0, ∃ n : ℕ, ¬ LipschitzWith C (tentPolicy n) := by
  intro C
  let n := Nat.ceil (C : ℝ) + 1
  refine ⟨n, fun hC ↦ ?_⟩
  have hn_gt : (C : ℝ) < n := by
    have hceil : (C : ℝ) ≤ Nat.ceil (C : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (C : ℝ) : ℝ) < (Nat.ceil (C : ℝ) + 1 : ℕ) := by
      push_cast; linarith
    exact hceil.trans_lt hlt
  have hw0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    (mem_unitBoxDomain 0).2 fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hwm : WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n) ∈
      (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_unitBoxDomain]
    intro i
    rw [Fin.eq_zero i]
    have h0 : 0 ≤ tentHalfWidth n := by unfold tentHalfWidth; positivity
    have h1 : tentHalfWidth n ≤ 1 := by
      rw [tentHalfWidth, div_le_one (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    exact ⟨h0, h1⟩
  have hdist_x : dist (⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n), hwm⟩ :
      ↥(unitBoxDomain 1 : Set _)) ⟨0, hw0⟩ = tentHalfWidth n := by
    change dist (WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n)) 0 = _
    rw [dist_fin_one_eq]
    simp [abs_of_nonneg (show 0 ≤ tentHalfWidth n by unfold tentHalfWidth; positivity)]
  have hdist_y : dist (tentPolicy n ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n), hwm⟩)
      (tentPolicy n ⟨0, hw0⟩) = tentHeight n := by
    change dist (tentFun n (WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n))) (tentFun n 0) = _
    rw [dist_fin_one_eq]
    have h1 : tentFun n (WithLp.toLp 2 (fun _ : Fin 1 ↦ tentHalfWidth n)) 0 = tentHeight n := by
      simp [tentFun, max_eq_right (show 0 ≤ tentHeight n by unfold tentHeight; positivity)]
    have h0 : tentFun n 0 0 = 0 := by
      have hw : 0 ≤ tentHalfWidth n := by unfold tentHalfWidth; positivity
      have heq : tentHeight n - tentSlope n * |0 - tentHalfWidth n| = 0 := by
        rw [zero_sub, abs_neg, abs_of_nonneg hw, ← tentHeight_eq, sub_self]
      dsimp only [tentFun, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
      rw [heq, max_self]
    rw [h1, h0, sub_zero, abs_of_nonneg (show 0 ≤ tentHeight n by unfold tentHeight; positivity)]
  have hlip := hC.dist_le_mul ⟨WithLp.toLp 2 (fun _ ↦ tentHalfWidth n), hwm⟩ ⟨0, hw0⟩
  rw [hdist_y, hdist_x, tentHeight_eq, mul_comm (tentSlope n) (tentHalfWidth n),
    mul_comm (C : ℝ) (tentHalfWidth n)] at hlip
  have hwpos : 0 < tentHalfWidth n := by unfold tentHalfWidth; positivity
  have hslope_le : tentSlope n ≤ C := (mul_le_mul_iff_right₀ hwpos).1 hlip
  have hslope_gt : (C : ℝ) < tentSlope n := by
    have h2 : (n : ℝ) < tentSlope n := by
      unfold tentSlope
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hn_gt.trans h2
  linarith

end TentCounterexample

/-! ### 2. 2D radial log-cutoff sequence on $[0, 1]^2$:
$d_{\mathcal{L}}$-compactness without $C^0$ continuity -/

section LogSpikeCounterexample

/-- Center $(1/2, 1/2)$ of the 2D radial log-cutoff spike. -/
@[expose] def center2D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Membership of `center2D` in `unitBoxDomain 2`. -/
theorem center2D_mem_unitBox :
    center2D ∈ (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [SetLike.mem_coe, mem_unitBoxDomain]
  intro i
  fin_cases i <;> simp [center2D] <;> norm_num

/-- Peak amplitude $1 - 1/n$ (for $n \ge 1$, and $0$ for $n = 0$). -/
@[expose] def logSpikeAmp (n : ℕ) : ℝ := if n = 0 then 0 else 1 - 1 / (n : ℝ)

/-- Outer cutoff radius $2^{-(n+2)} \le 1/4$. -/
@[expose] def logSpikeOuter (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

/-- Inner plateau radius $2^{-(2n+3)}$. -/
@[expose] def logSpikeInner (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * n + 3)

private theorem logSpikeAmp_nonneg (n : ℕ) : 0 ≤ logSpikeAmp n := by
  by_cases hn : n = 0
  · simp [logSpikeAmp, hn]
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
    simp only [logSpikeAmp, hn, ↓reduceIte, sub_nonneg]
    exact div_le_one_of_le₀ hn1 (by positivity)

private theorem logSpikeAmp_le_one (n : ℕ) : logSpikeAmp n ≤ 1 := by
  by_cases hn : n = 0
  · simp [logSpikeAmp, hn]
  · simp only [logSpikeAmp, hn, ↓reduceIte]
    linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

private theorem logSpikeOuter_pos (n : ℕ) : 0 < logSpikeOuter n := by
  unfold logSpikeOuter; positivity

private theorem logSpikeInner_pos (n : ℕ) : 0 < logSpikeInner n := by
  unfold logSpikeInner; positivity

private theorem logSpikeOuter_eq_pow_mul_inner (n : ℕ) :
    logSpikeOuter n = (2 : ℝ) ^ (n + 1) * logSpikeInner n := by
  unfold logSpikeOuter logSpikeInner
  have h2 : (1 / 2 : ℝ) ^ (2 * n + 3) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 2) := by
    rw [← pow_add]; ring_nf
  rw [h2]
  have hmul : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (n + 2)
      = 1 * (1 / 2 : ℝ) ^ (n + 2) := (one_mul _).symm
    _ = ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ (n + 2) := by rw [hmul]
    _ = (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 2)) := by ring

private theorem log_outer_sub_log_inner (n : ℕ) :
    Real.log (logSpikeOuter n) - Real.log (logSpikeInner n) = ((n : ℝ) + 1) * Real.log 2 := by
  rw [logSpikeOuter_eq_pow_mul_inner, Real.log_mul (by positivity) (logSpikeInner_pos n).ne',
    Real.log_pow]
  push_cast
  ring

/-- Radial log-cutoff profile on $[0, \infty)$. -/
@[expose] def logCutoffProfile (n : ℕ) (t : ℝ) : ℝ :=
  logSpikeAmp n * min 1 (max 0
    ((Real.log (logSpikeOuter n) - Real.log (max t (logSpikeInner n))) /
      (Real.log (logSpikeOuter n) - Real.log (logSpikeInner n))))

private theorem logCutoffProfile_nonneg (n : ℕ) (t : ℝ) : 0 ≤ logCutoffProfile n t := by
  unfold logCutoffProfile
  exact mul_nonneg (logSpikeAmp_nonneg n) (le_min zero_le_one (le_max_left _ _))

private theorem logCutoffProfile_le_one (n : ℕ) (t : ℝ) : logCutoffProfile n t ≤ 1 := by
  unfold logCutoffProfile
  calc logSpikeAmp n * min 1 (max 0 _)
      ≤ logSpikeAmp n * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (logSpikeAmp_nonneg n)
    _ ≤ 1 := by rw [mul_one]; exact logSpikeAmp_le_one n

private theorem logCutoffProfile_eq_amp_of_le {n : ℕ} {t : ℝ} (ht : t ≤ logSpikeInner n) :
    logCutoffProfile n t = logSpikeAmp n := by
  have hden : Real.log (logSpikeOuter n) - Real.log (logSpikeInner n) ≠ 0 := by
    rw [log_outer_sub_log_inner]
    exact mul_ne_zero (by positivity) (Real.log_pos one_lt_two).ne'
  dsimp only [logCutoffProfile]
  rw [max_eq_right ht, div_self hden, max_eq_right zero_le_one, min_self, mul_one]

private theorem logCutoffProfile_eq_zero_of_ge {n : ℕ} {t : ℝ} (ht : logSpikeOuter n ≤ t) :
    logCutoffProfile n t = 0 := by
  have hlt : logSpikeInner n ≤ logSpikeOuter n := by
    rw [logSpikeOuter_eq_pow_mul_inner]
    exact le_mul_of_one_le_left (logSpikeInner_pos n).le (one_le_pow₀ (by norm_num))
  have hmax : max t (logSpikeInner n) = t := max_eq_left (hlt.trans ht)
  have hnum : Real.log (logSpikeOuter n) - Real.log t ≤ 0 :=
    sub_nonpos.2 (Real.log_le_log (logSpikeOuter_pos n) ht)
  have hden : 0 < Real.log (logSpikeOuter n) - Real.log (logSpikeInner n) := by
    rw [log_outer_sub_log_inner]
    exact mul_pos (by positivity) (Real.log_pos one_lt_two)
  have hdiv : (Real.log (logSpikeOuter n) - Real.log (max t (logSpikeInner n))) /
      (Real.log (logSpikeOuter n) - Real.log (logSpikeInner n)) ≤ 0 := by
    rw [hmax]
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  dsimp only [logCutoffProfile]
  rw [max_eq_left hdiv, min_eq_right zero_le_one, mul_zero]

private theorem lipschitzOnWith_log_Ici {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith r⁻¹.toNNReal Real.log (Set.Ici r) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hr.le)]
  refine (convex_Ici r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ Real.differentiableAt_log (by linarith [Set.mem_Ici.1 hz]))
    (fun z hz ↦ ?_) hy hx
  have hzpos : 0 < z := lt_of_lt_of_le hr (Set.mem_Ici.1 hz)
  rw [Real.deriv_log, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hzpos.le)]
  exact inv_anti₀ hr (Set.mem_Ici.1 hz)

private theorem lipschitzOnWith_logCutoffProfile (n : ℕ) {S : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ t ∈ S, r ≤ max t (logSpikeInner n)) :
    LipschitzOnWith ((logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r⁻¹).toNNReal
      (logCutoffProfile n) S := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro t₁ ht₁ t₂ ht₂
  have hden : Real.log (logSpikeOuter n) - Real.log (logSpikeInner n) =
      ((n : ℝ) + 1) * Real.log 2 := log_outer_sub_log_inner n
  have hden_pos : 0 < ((n : ℝ) + 1) * Real.log 2 :=
    mul_pos (by positivity) (Real.log_pos one_lt_two)
  have hconst_nn : 0 ≤ (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r⁻¹ :=
    mul_nonneg (div_nonneg (logSpikeAmp_nonneg n) hden_pos.le) (inv_nonneg.2 hr.le)
  rw [Real.coe_toNNReal _ hconst_nn]
  let u : ℝ → ℝ := fun t ↦
    (Real.log (logSpikeOuter n) - Real.log (max t (logSpikeInner n))) /
      (((n : ℝ) + 1) * Real.log 2)
  have hclamp : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    intro a b
    have hmin : ∀ x y : ℝ, |min 1 x - min 1 y| ≤ |x - y| := fun x y ↦ by
      rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hx, min_eq_right hy, abs_le]
        constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
      · rw [min_eq_right hx, min_eq_left hy, abs_le]
        constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
      · rw [min_eq_right hx, min_eq_right hy]
    exact (hmin _ _).trans (abs_max_zero_sub_max_zero_le a b)
  have hlog : |Real.log (max t₁ (logSpikeInner n)) - Real.log (max t₂ (logSpikeInner n))| ≤
      r⁻¹ * |t₁ - t₂| := by
    have hlog1 := lipschitzOnWith_iff_norm_sub_le.1 (lipschitzOnWith_log_Ici hr)
      (hS t₁ ht₁) (hS t₂ ht₂)
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hr.le)] at hlog1
    change |Real.log (max t₁ (logSpikeInner n)) - Real.log (max t₂ (logSpikeInner n))| ≤
      r⁻¹ * |max t₁ (logSpikeInner n) - max t₂ (logSpikeInner n)| at hlog1
    have hmax_le : |max t₁ (logSpikeInner n) - max t₂ (logSpikeInner n)| ≤ |t₁ - t₂| := by
      rcases le_total t₁ (logSpikeInner n) with h1 | h1 <;>
        rcases le_total t₂ (logSpikeInner n) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right h1, max_eq_left h2, abs_le]
        constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
      · rw [max_eq_left h1, max_eq_right h2, abs_le]
        constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
      · rw [max_eq_left h1, max_eq_left h2]
    exact hlog1.trans (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.2 hr.le))
  have hu : |u t₁ - u t₂| ≤ (r⁻¹ / (((n : ℝ) + 1) * Real.log 2)) * |t₁ - t₂| := by
    have hsub : u t₁ - u t₂ =
        -(Real.log (max t₁ (logSpikeInner n)) - Real.log (max t₂ (logSpikeInner n))) /
          (((n : ℝ) + 1) * Real.log 2) := by
      dsimp only [u]; ring
    rw [hsub, abs_div, abs_neg, abs_of_pos hden_pos]
    calc |Real.log (max t₁ (logSpikeInner n)) - Real.log (max t₂ (logSpikeInner n))| /
            (((n : ℝ) + 1) * Real.log 2)
        ≤ (r⁻¹ * |t₁ - t₂|) / (((n : ℝ) + 1) * Real.log 2) :=
          div_le_div_of_nonneg_right hlog hden_pos.le
      _ = (r⁻¹ / (((n : ℝ) + 1) * Real.log 2)) * |t₁ - t₂| := by ring
  change |logCutoffProfile n t₁ - logCutoffProfile n t₂| ≤
    (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2) * r⁻¹) * |t₁ - t₂|
  calc |logCutoffProfile n t₁ - logCutoffProfile n t₂|
      = |logSpikeAmp n * min 1 (max 0 (u t₁)) - logSpikeAmp n * min 1 (max 0 (u t₂))| := by
        simp [logCutoffProfile, hden, u]
    _ = logSpikeAmp n * |min 1 (max 0 (u t₁)) - min 1 (max 0 (u t₂))| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (logSpikeAmp_nonneg n)]
    _ ≤ logSpikeAmp n * |u t₁ - u t₂| :=
        mul_le_mul_of_nonneg_left (hclamp _ _) (logSpikeAmp_nonneg n)
    _ ≤ logSpikeAmp n * ((r⁻¹ / (((n : ℝ) + 1) * Real.log 2)) * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left hu (logSpikeAmp_nonneg n)
    _ = (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2) * r⁻¹) * |t₁ - t₂| := by ring

/-- Ambient 2D radial log-cutoff function centered at `(1/2, 1/2)`. -/
@[expose] def logSpikeFun (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ logCutoffProfile n ‖x - center2D‖

/-- Every value of `logSpikeFun n` lies in `[0, 1]`. -/
theorem logSpikeFun_mem_unitBox (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    logSpikeFun n x ∈ (unitBoxDomain 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [SetLike.mem_coe, mem_unitBoxDomain]
  intro i
  rw [Fin.eq_zero i]
  exact ⟨logCutoffProfile_nonneg n _, logCutoffProfile_le_one n _⟩

/-- Local Lipschitz bound for `logSpikeFun n` on `{x | ‖x - center2D‖ ∈ S}`. -/
theorem lipschitzOnWith_logSpikeFun (n : ℕ) {S : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hS : ∀ t ∈ S, r ≤ max t (logSpikeInner n)) :
    LipschitzOnWith ((logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r⁻¹).toNNReal
      (logSpikeFun n) {x : EuclideanSpace ℝ (Fin 2) | ‖x - center2D‖ ∈ S} := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  have hden_pos : 0 < ((n : ℝ) + 1) * Real.log 2 :=
    mul_pos (by positivity) (Real.log_pos one_lt_two)
  have hconst_nn : 0 ≤ (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r⁻¹ :=
    mul_nonneg (div_nonneg (logSpikeAmp_nonneg n) hden_pos.le) (inv_nonneg.2 hr.le)
  rw [Real.coe_toNNReal _ hconst_nn]
  have hdist : |‖x - center2D‖ - ‖y - center2D‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - center2D) (y - center2D)
  have hprof := lipschitzOnWith_iff_norm_sub_le.1
    (lipschitzOnWith_logCutoffProfile n hr hS) hx hy
  rw [Real.coe_toNNReal _ hconst_nn] at hprof
  change |logCutoffProfile n ‖x - center2D‖ - logCutoffProfile n ‖y - center2D‖| ≤
    (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2) * r⁻¹) *
      |‖x - center2D‖ - ‖y - center2D‖| at hprof
  calc ‖logSpikeFun n x - logSpikeFun n y‖
      = |logCutoffProfile n ‖x - center2D‖ - logCutoffProfile n ‖y - center2D‖| := by
        simpa [logSpikeFun] using norm_fin_one_eq (logSpikeFun n x - logSpikeFun n y)
    _ ≤ (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2) * r⁻¹) *
          |‖x - center2D‖ - ‖y - center2D‖| := hprof
    _ ≤ (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2) * r⁻¹) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hdist hconst_nn

/-- Existence of a global Lipschitz bound for `logSpikeFun n`. -/
theorem lipschitzWith_logSpikeFun (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (logSpikeFun n) := by
  let K : ℝ≥0 := ((logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * (logSpikeInner n)⁻¹).toNNReal
  have h := lipschitzOnWith_logSpikeFun n (S := Set.univ) (logSpikeInner_pos n)
    fun t _ ↦ le_max_right t _
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h' := lipschitzOnWith_iff_norm_sub_le.1 h (Set.mem_univ x) (Set.mem_univ y)
  simpa [K, dist_eq_norm] using h'

/-- 2D radial log-cutoff policy sequence on $[0, 1]^2 \to [0, 1]$. -/
@[expose] def logSpikePolicy (n : ℕ) : LipPolicy (unitBoxDomain 2) (unitBoxDomain 1) where
  toFun x := ⟨logSpikeFun n x.1, logSpikeFun_mem_unitBox n x.1⟩
  exists_lipschitzWith :=
    let ⟨K, hK⟩ := lipschitzWith_logSpikeFun n
    ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ hK.dist_le_mul x.1 y.1⟩

/-- Pointwise evaluation of `logSpikePolicy`. -/
@[simp]
theorem logSpikePolicy_apply (n : ℕ) (x : ↥(unitBoxDomain 2)) :
    (logSpikePolicy n x).1 = logSpikeFun n x.1 := rfl

/-- At `(1/2, 1/2)` and `n ≥ 1`, `logSpikePolicy n (1/2, 1/2) = 1 - 1 / n`. -/
theorem logSpikePolicy_center {n : ℕ} (hn : n ≠ 0) :
    (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0 = 1 - 1 / (n : ℝ) := by
  dsimp only [logSpikePolicy_apply, logSpikeFun, WithLp.ofLp_toLp]
  rw [sub_self, norm_zero, logCutoffProfile_eq_amp_of_le (logSpikeInner_pos n).le]
  simp [logSpikeAmp, hn]

/-- Zero control policy on $[0, 1]^2 \to [0, 1]$. -/
@[expose] def zeroPolicy2D : LipPolicy (unitBoxDomain 2) (unitBoxDomain 1) :=
  zeroPolicy (unitBoxDomain 2) ((mem_unitBoxDomain 0).2 fun _ ↦ ⟨le_rfl, zero_le_one⟩)

private theorem volume_closedBall_fin2 (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (Metric.closedBall c r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_closedBall_fin_two]

private theorem logSpikePolicy_grad_sq_bound (n : ℕ) :
    ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
      ‖weakJacobian (logSpikePolicy n) x - weakJacobian zeroPolicy2D x‖ ^ 2 ≤
      8 * Real.pi / (((n : ℝ) + 1) * (Real.log 2) ^ 2) := by
  let K_idx : Finset ℕ := Finset.Ico (n + 2) (2 * n + 3)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    {x | (1 / 2 : ℝ) ^ (k + 1) < ‖x - center2D‖ ∧ ‖x - center2D‖ < (1 / 2 : ℝ) ^ k}
  let a_n : ℝ := 1 / (((n : ℝ) + 1) * Real.log 2)
  let M : ℕ → ℝ := fun k ↦ 2 * (a_n * (2 : ℝ) ^ (k + 1)) ^ 2
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_lt measurable_const (continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_lt (continuous_norm.comp
        (continuous_id.sub continuous_const)).measurable measurable_const)
  have hA_lt_top : ∀ k, volume (A k) ≠ ⊤ := fun k ↦ by
    have hsub : A k ⊆ Metric.closedBall center2D ((1 / 2 : ℝ) ^ k) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx.2.le
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [volume_closedBall_fin2]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hS_null : volume (⋃ k ∈ Finset.Icc (n + 2) (2 * n + 3),
      Metric.sphere center2D ((1 / 2 : ℝ) ^ k)) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun k _ ↦
      Measure.addHaar_sphere volume center2D _
  have hS_ae : ∀ᵐ x ∂(volume.restrict (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2)))),
      x ∉ (⋃ k ∈ Finset.Icc (n + 2) (2 * n + 3), Metric.sphere center2D ((1 / 2 : ℝ) ^ k)) :=
    ae_restrict_of_ae (ae_iff.2 (by convert hS_null using 2; ext x; simp [and_assoc]))
  have heq_on : Set.EqOn (logSpikeFun n) (policyExtendZero (logSpikePolicy n))
      (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
    rw [policyExtendZero_of_mem _ hx, logSpikePolicy_apply]
  obtain ⟨K, hK⟩ := lipschitzWith_logSpikeFun n
  have hdiff : ∀ᵐ x ∂(volume.restrict (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2)))),
      DifferentiableAt ℝ (logSpikeFun n) x :=
    ae_restrict_of_ae hK.ae_differentiableAt
  have hz0 : weakJacobian zeroPolicy2D =ᵐ[
      volume.restrict (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
    weakJacobian_zeroPolicy ((mem_unitBoxDomain 0).2 fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hgrad_ae : (fun x ↦ ‖weakJacobian (logSpikePolicy n) x - weakJacobian zeroPolicy2D x‖ ^ 2)
      ≤ᵐ[volume.restrict (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ ∑ k ∈ K_idx, (A k).indicator (fun _ ↦ M k) x := by
    filter_upwards [weakJacobian_ae_eq_of_eqOn (logSpikePolicy n) heq_on hdiff, hz0, hS_ae]
      with x hx1 hx0 hxnotS
    rw [hx1, hx0, Pi.zero_apply, sub_zero]
    by_cases hx_out : logSpikeOuter n < ‖x - center2D‖
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | logSpikeOuter n < ‖y - center2D‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hev : logSpikeFun n =ᶠ[𝓝 x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hx_out) fun y hy ↦ by
          ext i; rw [Fin.eq_zero i]
          simp [logSpikeFun, logCutoffProfile_eq_zero_of_ge (le_of_lt hy)]
      rw [hev.fderiv_eq, fderiv_const_apply, map_zero, norm_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    · by_cases hx_in : ‖x - center2D‖ < logSpikeInner n
      · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - center2D‖ < logSpikeInner n} :=
          isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
        have hev : logSpikeFun n =ᶠ[𝓝 x]
            fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ logSpikeAmp n) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds hx_in) fun y hy ↦ by
            ext i; rw [Fin.eq_zero i]
            simp [logSpikeFun, logCutoffProfile_eq_amp_of_le (le_of_lt hy)]
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero, norm_zero, sq, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
      · have hle_out : ‖x - center2D‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
          simpa [logSpikeOuter] using le_of_not_gt hx_out
        have hge_in : (1 / 2 : ℝ) ^ (2 * n + 3) ≤ ‖x - center2D‖ := by
          simpa [logSpikeInner] using le_of_not_gt hx_in
        have hne_sphere : ∀ k ∈ Finset.Icc (n + 2) (2 * n + 3),
            ‖x - center2D‖ ≠ (1 / 2 : ℝ) ^ k := by
          intro k hk heq
          have hmem : x ∈ Metric.sphere center2D ((1 / 2 : ℝ) ^ k) := by
            rw [Metric.mem_sphere, dist_eq_norm]; exact heq
          exact hxnotS (Set.mem_iUnion₂.2 ⟨k, hk, hmem⟩)
        have hlt_out : ‖x - center2D‖ < (1 / 2 : ℝ) ^ (n + 2) :=
          lt_of_le_of_ne hle_out (hne_sphere (n + 2) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))
        have hgt_in : (1 / 2 : ℝ) ^ (2 * n + 3) < ‖x - center2D‖ :=
          lt_of_le_of_ne hge_in (hne_sphere (2 * n + 3) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).symm
        let F : Finset ℕ :=
          (Finset.Icc (n + 2) (2 * n + 3)).filter (fun k ↦ ‖x - center2D‖ < (1 / 2 : ℝ) ^ k)
        have hFne : F.Nonempty := ⟨n + 2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩,
          hlt_out⟩⟩
        let k₀ := F.max' hFne
        have hk₀F := Finset.max'_mem F hFne
        have hk₀_Icc := (Finset.mem_filter.1 hk₀F).1
        obtain ⟨hk₀_lo, hk₀_hi⟩ := Finset.mem_Icc.1 hk₀_Icc
        have hk₀_lt : ‖x - center2D‖ < (1 / 2 : ℝ) ^ k₀ := (Finset.mem_filter.1 hk₀F).2
        have hk₀_ne_top : k₀ ≠ 2 * n + 3 := by
          intro heq
          rw [heq] at hk₀_lt
          linarith
        have hk₀_Ico : k₀ ∈ K_idx :=
          Finset.mem_Ico.2 ⟨hk₀_lo, lt_of_le_of_ne hk₀_hi hk₀_ne_top⟩
        have hk₀_succ_notF : k₀ + 1 ∉ F := fun hmem ↦
          Nat.not_succ_le_self k₀ (Finset.le_max' F (k₀ + 1) hmem)
        have hk₀_succ_le : (1 / 2 : ℝ) ^ (k₀ + 1) ≤ ‖x - center2D‖ := by
          by_contra hnot
          rw [not_le] at hnot
          exact hk₀_succ_notF (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hnot⟩)
        have hk₀_gt : (1 / 2 : ℝ) ^ (k₀ + 1) < ‖x - center2D‖ :=
          lt_of_le_of_ne hk₀_succ_le
            (hne_sphere (k₀ + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).symm
        have hxAk₀ : x ∈ A k₀ := ⟨hk₀_gt, hk₀_lt⟩
        let r_k : ℝ := (1 / 2 : ℝ) ^ (k₀ + 1)
        have hrk_pos : 0 < r_k := by dsimp only [r_k]; positivity
        have hOk_lip := lipschitzOnWith_logSpikeFun n (S := Set.Ioi r_k) hrk_pos fun t ht ↦
          (le_of_lt (Set.mem_Ioi.1 ht)).trans (le_max_left t _)
        have hOk_open : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - center2D‖ ∈ Set.Ioi r_k} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hderiv_le : ‖fderiv ℝ (logSpikeFun n) x‖ ≤ a_n * (2 : ℝ) ^ (k₀ + 1) := by
          have hf := norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (hOk_open.mem_nhds hk₀_gt) hOk_lip
          have hden_pos : 0 < ((n : ℝ) + 1) * Real.log 2 :=
            mul_pos (by positivity) (Real.log_pos one_lt_two)
          have hconst_nn : 0 ≤ (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r_k⁻¹ :=
            mul_nonneg (div_nonneg (logSpikeAmp_nonneg n) hden_pos.le) (inv_nonneg.2 hrk_pos.le)
          rw [Real.coe_toNNReal _ hconst_nn] at hf
          have hrk_inv : r_k⁻¹ = (2 : ℝ) ^ (k₀ + 1) := by
            dsimp only [r_k]; rw [one_div, inv_pow, inv_inv]
          have hamp1 : logSpikeAmp n ≤ 1 := logSpikeAmp_le_one n
          have hconst : (logSpikeAmp n / (((n : ℝ) + 1) * Real.log 2)) * r_k⁻¹ ≤
              a_n * (2 : ℝ) ^ (k₀ + 1) := by
            rw [hrk_inv]
            dsimp only [a_n]
            gcongr
          exact hf.trans hconst
        have hjac_le : ‖clmToJacobianCLM 2 1 (fderiv ℝ (logSpikeFun n) x)‖ ^ 2 ≤ M k₀ := by
          have h1 : ‖clmToJacobianCLM 2 1 (fderiv ℝ (logSpikeFun n) x)‖ ≤
              √2 * (a_n * (2 : ℝ) ^ (k₀ + 1)) :=
            (norm_clmToJacobianCLM_le _).trans
              (mul_le_mul_of_nonneg_left hderiv_le (Real.sqrt_nonneg _))
          calc ‖clmToJacobianCLM 2 1 (fderiv ℝ (logSpikeFun n) x)‖ ^ 2
              ≤ (√2 * (a_n * (2 : ℝ) ^ (k₀ + 1))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = M k₀ := by
                dsimp only [M]
                rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hsingle : M k₀ = (A k₀).indicator (fun _ ↦ M k₀) x :=
          (Set.indicator_of_mem hxAk₀ (fun _ ↦ M k₀)).symm
        calc ‖clmToJacobianCLM 2 1 (fderiv ℝ (logSpikeFun n) x)‖ ^ 2
            ≤ M k₀ := hjac_le
          _ = (A k₀).indicator (fun _ ↦ M k₀) x := hsingle
          _ ≤ ∑ k ∈ K_idx, (A k).indicator (fun _ ↦ M k) x :=
              Finset.single_le_sum (f := fun k ↦ (A k).indicator (fun _ ↦ M k) x)
                (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) hk₀_Ico
  have hint_term : ∀ k, Integrable ((A k).indicator (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M k))
      volume := fun k ↦ (integrableOn_const (hs := hA_lt_top k)).integrable_indicator (hA_meas k)
  have hint_sum : Integrable (fun x ↦ ∑ k ∈ K_idx, (A k).indicator (fun _ ↦ M k) x) volume :=
    integrable_finsetSum K_idx fun k _ ↦ hint_term k
  have hsum_term : ∀ k, ∫ x, (A k).indicator (fun _ ↦ M k) x ≤ 8 * Real.pi * a_n ^ 2 := by
    intro k
    rw [integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul]
    have hsub : A k ⊆ Metric.closedBall center2D ((1 / 2 : ℝ) ^ k) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2.le
    have hvol_ball : volume.real (Metric.closedBall center2D ((1 / 2 : ℝ) ^ k)) =
        Real.pi * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [measureReal_def, volume_closedBall_fin2, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), mul_comm]
    have hvol_le : volume.real (A k) ≤ Real.pi * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [← hvol_ball]
      exact measureReal_mono hsub (by
        rw [volume_closedBall_fin2]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    calc volume.real (A k) * M k
        ≤ (Real.pi * ((1 / 2 : ℝ) ^ k) ^ 2) * M k :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = 8 * Real.pi * a_n ^ 2 := by
          dsimp only [M]
          have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 := by
            have h1 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) = 2 := by
              rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
            calc ((1 / 2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2
                = ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1)) ^ 2 := (mul_pow _ _ 2).symm
              _ = (2 : ℝ) ^ 2 := by rw [h1]
              _ = 4 := by norm_num
          calc Real.pi * ((1 / 2 : ℝ) ^ k) ^ 2 * (2 * (a_n * (2 : ℝ) ^ (k + 1)) ^ 2)
              = 2 * Real.pi * a_n ^ 2 * (((1 / 2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2) := by
                ring
            _ = 2 * Real.pi * a_n ^ 2 * 4 := by rw [hpow]
            _ = 8 * Real.pi * a_n ^ 2 := by ring
  calc ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
          ‖weakJacobian (logSpikePolicy n) x - weakJacobian zeroPolicy2D x‖ ^ 2
      ≤ ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
          ∑ k ∈ K_idx, (A k).indicator (fun _ ↦ M k) x :=
        integral_mono_ae (integrableOn_weakJacobian_sub_sq _ _) hint_sum.integrableOn hgrad_ae
    _ ≤ ∫ x, ∑ k ∈ K_idx, (A k).indicator (fun _ ↦ M k) x :=
        setIntegral_le_integral hint_sum (Filter.Eventually.of_forall fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    _ = ∑ k ∈ K_idx, ∫ x, (A k).indicator (fun _ ↦ M k) x :=
        integral_finsetSum K_idx fun k _ ↦ hint_term k
    _ ≤ ∑ _k ∈ K_idx, (8 * Real.pi * a_n ^ 2) := Finset.sum_le_sum fun k _ ↦ hsum_term k
    _ = (K_idx.card : ℝ) * (8 * Real.pi * a_n ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ = 8 * Real.pi / (((n : ℝ) + 1) * (Real.log 2) ^ 2) := by
        have hcard : K_idx.card = n + 1 := by dsimp only [K_idx]; rw [Nat.card_Ico]; omega
        rw [hcard]
        dsimp only [a_n]
        push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp

/-- `logSpikePolicy n` converges to `zeroPolicy2D` in `hilbertSobolevDist`. -/
theorem tendsto_hilbertSobolevDist_logSpikePolicy :
    Tendsto (fun n ↦ hilbertSobolevDist (logSpikePolicy n) zeroPolicy2D) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, hilbertSobolevDist (logSpikePolicy n) zeroPolicy2D ^ 2 ≤
      Real.pi * (1 / 4 : ℝ) ^ (n + 2) +
        8 * Real.pi / (((n : ℝ) + 1) * (Real.log 2) ^ 2) := by
    intro n
    let B_out := Metric.closedBall center2D (logSpikeOuter n)
    have hB_out_lt : volume B_out ≠ ⊤ := by
      rw [volume_closedBall_fin2]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hB_out_vol : volume.real B_out = Real.pi * (1 / 4 : ℝ) ^ (n + 2) := by
      rw [measureReal_def, volume_closedBall_fin2, ← ENNReal.ofReal_pow
        (logSpikeOuter_pos n).le, ← ENNReal.ofReal_mul (pow_nonneg (logSpikeOuter_pos n).le 2),
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (logSpikeOuter_pos n).le 2)
          Real.pi_nonneg)]
      have hpow : (logSpikeOuter n) ^ 2 = (1 / 4 : ℝ) ^ (n + 2) := by
        rw [logSpikeOuter, ← pow_mul, show (n + 2) * 2 = 2 * (n + 2) by ring, pow_mul]
        norm_num
      rw [hpow, mul_comm]
    have hval_le : ∀ x ∈ (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
        ‖policyExtendZero (logSpikePolicy n) x - policyExtendZero zeroPolicy2D x‖ ^ 2 ≤
          B_out.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x hx
      rw [policyExtendZero_of_mem _ hx, policyExtendZero_of_mem _ hx, logSpikePolicy_apply,
        zeroPolicy2D, zeroPolicy_apply, sub_zero]
      by_cases hxB : x ∈ B_out
      · rw [Set.indicator_of_mem hxB, norm_fin_one_eq, sq_abs]
        have hle1 : |logSpikeFun n x 0| ≤ 1 := by
          dsimp only [logSpikeFun, WithLp.ofLp_toLp]
          rw [abs_of_nonneg (logCutoffProfile_nonneg n _)]
          exact logCutoffProfile_le_one n _
        have hsq : |logSpikeFun n x 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (logSpikeFun n x 0)]
        simpa [sq_abs] using hsq
      · rw [Set.indicator_of_notMem hxB]
        have hgt : logSpikeOuter n ≤ ‖x - center2D‖ := by
          simp only [B_out, Metric.mem_closedBall, dist_eq_norm, not_le] at hxB
          exact hxB.le
        have h0 : logSpikeFun n x = 0 := by
          ext i; rw [Fin.eq_zero i]
          simp [logSpikeFun, logCutoffProfile_eq_zero_of_ge hgt]
        simp [h0]
    have hval_int : ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
        ‖policyExtendZero (logSpikePolicy n) x - policyExtendZero zeroPolicy2D x‖ ^ 2 ≤
        Real.pi * (1 / 4 : ℝ) ^ (n + 2) := by
      have hint_ind : Integrable (B_out.indicator (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)))
          volume := (integrableOn_const (hs := hB_out_lt)).integrable_indicator
            measurableSet_closedBall
      calc ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
              ‖policyExtendZero (logSpikePolicy n) x - policyExtendZero zeroPolicy2D x‖ ^ 2
          ≤ ∫ x in (unitBoxDomain 2 : Set (EuclideanSpace ℝ (Fin 2))),
              B_out.indicator (fun _ ↦ (1 : ℝ)) x :=
            setIntegral_mono_on (integrableOn_policyExtendZero_sub_sq _ _) hint_ind.integrableOn
              (unitBoxDomain 2).isCompact.isClosed.measurableSet hval_le
        _ ≤ ∫ x, B_out.indicator (fun _ ↦ (1 : ℝ)) x :=
            setIntegral_le_integral hint_ind
              (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        _ = Real.pi * (1 / 4 : ℝ) ^ (n + 2) := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
              mul_one, hB_out_vol]
    rw [hilbertSobolevDist_sq_eq_integral]
    exact add_le_add hval_int (logSpikePolicy_grad_sq_bound n)
  have hsq_tend : Tendsto (fun n ↦ hilbertSobolevDist (logSpikePolicy n) zeroPolicy2D ^ 2) atTop
      (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ Real.pi * (1 / 4 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.mul (ht.comp (tendsto_add_atTop_nat 2))
    have hinv : Tendsto (fun n : ℕ ↦
        8 * Real.pi / (((n : ℝ) + 1) * (Real.log 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (sq_pos_of_pos (Real.log_pos one_lt_two)))
    have hsum : Tendsto (fun n : ℕ ↦ Real.pi * (1 / 4 : ℝ) ^ (n + 2) +
        8 * Real.pi / (((n : ℝ) + 1) * (Real.log 2) ^ 2)) atTop (𝓝 0) := by
      simpa using hpow.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n ↦ sq_nonneg _) hbound
  have hsqrt := hsq_tend.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)

/-- `{zeroPolicy2D} ∪ Set.range logSpikePolicy` is compact in `hilbertSobolevDist`. -/
theorem isCompact_logSpikePolicySet :
    IsCompact (insert zeroPolicy2D (Set.range logSpikePolicy)) :=
  isCompact_insert_range_of_tendsto tendsto_hilbertSobolevDist_logSpikePolicy

/-- Point evaluation at `(1/2, 1/2)` converges to `1 ≠ 0 = zeroPolicy2D (1/2, 1/2)`, so
`logSpikePolicy` fails $C^0$ convergence and uniform $C^0$ domination by `hilbertSobolevDist`. -/
theorem tendsto_logSpikePolicy_center_ne_zero :
    Tendsto (fun n ↦ (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0) atTop (𝓝 1) ∧
      (zeroPolicy2D ⟨center2D, center2D_mem_unitBox⟩).1 0 = 0 ∧
      ¬ ∃ C : ℝ, ∀ μ ∈ insert zeroPolicy2D (Set.range logSpikePolicy),
        ∀ ν ∈ insert zeroPolicy2D (Set.range logSpikePolicy),
        dist (μ ⟨center2D, center2D_mem_unitBox⟩) (ν ⟨center2D, center2D_mem_unitBox⟩) ≤
          C * hilbertSobolevDist μ ν := by
  have ht1 : Tendsto (fun n : ℕ ↦ (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0)
      atTop (𝓝 1) := by
    have ht0 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    refine ht0.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    exact (logSpikePolicy_center (Nat.pos_of_ne_zero (by omega)).ne').symm
  have hz : (zeroPolicy2D ⟨center2D, center2D_mem_unitBox⟩).1 0 = 0 := by
    dsimp only [zeroPolicy2D]
    rw [zeroPolicy_apply]
    simp
  refine ⟨ht1, hz, ?_⟩
  rintro ⟨C, hC⟩
  have hprod : Tendsto (fun n ↦ C * hilbertSobolevDist (logSpikePolicy n) zeroPolicy2D)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_hilbertSobolevDist_logSpikePolicy
  have hdist_tend : Tendsto (fun n ↦ dist (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩)
      (zeroPolicy2D ⟨center2D, center2D_mem_unitBox⟩)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
      (fun _ ↦ dist_nonneg)
      (fun n ↦ hC (logSpikePolicy n) (Set.mem_insert_of_mem _ ⟨n, rfl⟩) zeroPolicy2D
        (Set.mem_insert _ _))
  have h0 : Tendsto (fun n ↦ (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tend
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    change |(logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0 - 0| ≤
      dist (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1
        (zeroPolicy2D ⟨center2D, center2D_mem_unitBox⟩).1
    rw [sub_zero, dist_eq_norm, norm_fin_one_eq]
    have hsub0 : ((logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 -
        (zeroPolicy2D ⟨center2D, center2D_mem_unitBox⟩).1) 0 =
        (logSpikePolicy n ⟨center2D, center2D_mem_unitBox⟩).1 0 := by
      simp [hz]
    rw [hsub0]
  exact one_ne_zero (tendsto_nhds_unique ht1 h0)

end LogSpikeCounterexample

end Papers.arxiv_2206_09085

end
