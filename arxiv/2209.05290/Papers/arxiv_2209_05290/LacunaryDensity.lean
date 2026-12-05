module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05290.SpectralErgodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Lacunary Dyadic Spectral Density on the Unit Circle

Separable `L²(Circle, Circle.haarCircle)` setup, angle pullback of normalized Haar measure on
`Circle`, and explicit construction of a nonzero vector `lacunaryCounterexampleVec` supported on
triply-exponentially separated dyadic angle blocks around `1 : Circle` whose spectral measure under
`Circle.mulZUnitary` has exact lower and upper pointwise scaling exponents `1 / 2` and `3 / 2`,
proved under standard Lean axioms.

## Main declarations

- Separable `L²(Circle, Circle.haarCircle)` setup and angle pullback of Haar measure:
  `separableSpace_lp_two_haarCircle`, `invariantProj_mulZUnitary_apply`,
  `argPullbackMeasure_haarCircle`.
- Lacunary dyadic parameters, blocks, amplitude, and `L²` vector:
  `lacunaryRadius`, `lacunaryRadius_def`, `lacunaryRadius_pos`, `lacunaryRadius_zero`,
  `lacunaryRadius_le_zero`, `two_mul_lacunaryRadius_lt_pi`, `tendsto_lacunaryRadius_zero`,
  `lacunaryMass`, `lacunaryMass_def`, `lacunaryMass_pos`, `lacunaryMass_sq`, `lacunaryMass_succ`,
  `lacunaryBlock`, `lacunaryBlock_def`, `measurableSet_lacunaryBlock`, `lacunaryAmp`,
  `lacunaryAmp_def`, `memLp_lacunaryAmp_arg`, `lacunaryCounterexampleVec`,
  `lacunaryCounterexampleVec_def`.
- Spectral measure density and exact pointwise scaling exponents at `1`:
  `lacunarySpecMeas`, `lacunarySpecMeas_def`, `instIsFiniteMeasureLacunarySpecMeas`,
  `lacunarySpecMeas_eq_withDensity`, `restrict_argPullbackMeasure_lacunary_of_subset_block`,
  `lacunaryCounterexampleVec_ne_zero`, `lowerPointwiseExpAtOne_lacunaryCounterexampleVec`,
  `upperPointwiseExpAtOne_lacunaryCounterexampleVec`.

## Source correspondence

Supports the spectral-measure analysis of Section 1 (`\label{sec1}`, lines 171 and 192–203) of
M. Aloisio, S. L. de Carvalho, C. R. de Oliveira, and E. Souza, *On spectral measures and
convergence rates in von Neumann's Ergodic Theorem*
(`sn-article.tex`, `arXiv:2209.05290`), providing the explicit
separable `L²(Circle, Circle.haarCircle)` spectral-density construction used in
`Papers/arxiv_2209_05290/Counterexamples.lean` for Theorem 3 (`\label{maintheorem}`,
`\eqref{eq0010}`, lines 196–203).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Real ContinuousLinearMap

/-! ### `L²(Circle, Circle.haarCircle)` Setup and Angle Pullback of Haar Measure -/

/-- The Hilbert space `Lp ℂ 2 Circle.haarCircle` is separable. -/
theorem separableSpace_lp_two_haarCircle :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 Circle.haarCircle) :=
  (ContinuousMap.toLp_denseRange (p := 2) ℂ Circle.haarCircle ℂ
    ENNReal.ofNat_ne_top).separableSpace
    (ContinuousMap.toLp (E := ℂ) 2 Circle.haarCircle ℂ).continuous

/-- The fixed-point spectral projection of `Circle.mulZUnitary` vanishes identically. -/
theorem invariantProj_mulZUnitary_apply (ψ : Lp ℂ 2 Circle.haarCircle) :
    invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ = 0 := by
  have hdiag :
      ((Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag ψ) {1} = 0 := by
    rw [Circle.circleSpectralPVM_diag_mulZUnitary,
      withDensity_apply _ (measurableSet_singleton 1),
      setLIntegral_measure_zero _ _ (Circle.haarCircle_singleton 1)]
  have hsq : ‖invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary ψ‖ ^ 2 = 0 := by
    rw [invariantProj_def, TauCeti.ProjValMeasure.norm_sq_proj_apply, hdiag, ENNReal.toReal_zero]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- The angle pullback of `Circle.haarCircle` is `(2π)⁻¹` times Lebesgue measure restricted to
`(-π, π]`. -/
theorem argPullbackMeasure_haarCircle :
    argPullbackMeasure Circle.haarCircle =
      ENNReal.ofReal (2 * Real.pi)⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hhaar_eq_vol :
      (AddCircle.haarAddCircle (T := (1 : ℝ))) = (volume : Measure (AddCircle (1 : ℝ))) := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      ((volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))
      (volume : Measure (AddCircle (1 : ℝ))) := by
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      AddCircle.measurePreserving_mk (T := (1 : ℝ)) (-1 / 2 : ℝ)
  have hmap : argPullbackMeasure Circle.haarCircle =
      Measure.map (fun x : ℝ ↦ 2 * Real.pi * x)
        ((volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) := by
    rw [argPullbackMeasure_def, Circle.haarCircle_def, hhaar_eq_vol, ← hmp.map_eq,
      Measure.map_map AddCircle.continuous_toCircle.measurable hmp.measurable,
      Measure.map_map measurable_coe_arg
        (AddCircle.continuous_toCircle.measurable.comp hmp.measurable)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ).arg = 2 * Real.pi * x
    rw [AddCircle.toCircle_apply_mk, div_one]
    exact Circle.arg_exp (by nlinarith [hx.1, Real.pi_pos]) (by nlinarith [hx.2, Real.pi_pos])
  rw [hmap]
  refine Measure.ext fun s hs ↦ ?_
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Measure.map_apply (measurable_const_mul (2 * Real.pi)) hs,
    Measure.restrict_apply ((measurable_const_mul (2 * Real.pi)) hs),
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hpre : (fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' s ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) =
      (fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' (s ∩ Set.Ioc (-Real.pi) Real.pi) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨hxs, hx₁, hx₂⟩ ↦ ⟨hxs, by nlinarith, by nlinarith⟩,
      fun ⟨hxs, hx₁, hx₂⟩ ↦ ⟨hxs, by nlinarith, by nlinarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left h2pi_pos.ne', abs_of_pos (inv_pos.2 h2pi_pos)]

private lemma argPullbackMeasure_withDensity_haarCircle {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    argPullbackMeasure (Circle.haarCircle.withDensity fun z : Circle ↦ h (z : ℂ).arg) =
      ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)).withDensity
        (fun θ : ℝ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * h θ) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [argPullbackMeasure_def, Measure.map_apply measurable_coe_arg hs,
    withDensity_apply _ (measurable_coe_arg hs),
    ← setLIntegral_map hs hh measurable_coe_arg, ← argPullbackMeasure_def,
    argPullbackMeasure_haarCircle, setLIntegral_smul_measure, smul_eq_mul,
    withDensity_apply _ hs, lintegral_const_mul _ hh]

/-! ### Lacunary Dyadic Spectral-Density Construction -/

/-- Lacunary geometric-triply-exponential radius `r_n = (1 / 16) ^ (3 ^ (n + 1))`. -/
noncomputable def lacunaryRadius (n : ℕ) : ℝ := (1 / 16 : ℝ) ^ (3 ^ (n + 1))

/-- Definitional characterization of `lacunaryRadius`. -/
theorem lacunaryRadius_def (n : ℕ) :
    lacunaryRadius n = (1 / 16 : ℝ) ^ (3 ^ (n + 1)) := (rfl)

/-- Lacunary block mass `w_n = (1 / 4) ^ (3 ^ (n + 1))` satisfying `w_n ^ 2 = r_n`. -/
noncomputable def lacunaryMass (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (3 ^ (n + 1))

/-- Definitional characterization of `lacunaryMass`. -/
theorem lacunaryMass_def (n : ℕ) :
    lacunaryMass n = (1 / 4 : ℝ) ^ (3 ^ (n + 1)) := (rfl)

/-- Half-open dyadic angle block `(r_n, 2 r_n]` on `ℝ`. -/
noncomputable def lacunaryBlock (n : ℕ) : Set ℝ :=
  Set.Ioc (lacunaryRadius n) (2 * lacunaryRadius n)

/-- Definitional characterization of `lacunaryBlock`. -/
theorem lacunaryBlock_def (n : ℕ) :
    lacunaryBlock n = Set.Ioc (lacunaryRadius n) (2 * lacunaryRadius n) := (rfl)

/-- Every dyadic angle block `lacunaryBlock n` is Borel measurable on `ℝ`. -/
theorem measurableSet_lacunaryBlock (n : ℕ) : MeasurableSet (lacunaryBlock n) := by
  rw [lacunaryBlock_def]; exact measurableSet_Ioc

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (by positivity : 0 < Real.pi / 6)
  rw [Real.sin_pi_div_six] at h; linarith

/-- Positivity of `lacunaryRadius n`. -/
theorem lacunaryRadius_pos (n : ℕ) : 0 < lacunaryRadius n := by
  rw [lacunaryRadius_def]; positivity

/-- Positivity of `lacunaryMass n`. -/
theorem lacunaryMass_pos (n : ℕ) : 0 < lacunaryMass n := by
  rw [lacunaryMass_def]; positivity

/-- Evaluation `lacunaryRadius 0 = 1 / 4096`. -/
theorem lacunaryRadius_zero : lacunaryRadius 0 = 1 / 4096 := by
  rw [lacunaryRadius_def]; norm_num

private lemma lacunaryMass_zero : lacunaryMass 0 = 1 / 64 := by
  rw [lacunaryMass_def]; norm_num

/-- Quadratic relation `lacunaryMass n ^ 2 = lacunaryRadius n`. -/
theorem lacunaryMass_sq (n : ℕ) : lacunaryMass n ^ 2 = lacunaryRadius n := by
  rw [lacunaryMass_def, lacunaryRadius_def, ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma lacunaryRadius_succ (n : ℕ) : lacunaryRadius (n + 1) = lacunaryRadius n ^ 3 := by
  rw [lacunaryRadius_def, lacunaryRadius_def, pow_succ, pow_mul]

/-- Cubic recurrence `lacunaryMass (n + 1) = lacunaryMass n ^ 3`. -/
theorem lacunaryMass_succ (n : ℕ) : lacunaryMass (n + 1) = lacunaryMass n ^ 3 := by
  rw [lacunaryMass_def, lacunaryMass_def, pow_succ, pow_mul]

private lemma lacunaryRadius_antitone : Antitone lacunaryRadius := fun m n hmn ↦ by
  rw [lacunaryRadius_def, lacunaryRadius_def]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hmn 1))

/-- Uniform upper bound `lacunaryRadius n ≤ 1 / 4096`. -/
theorem lacunaryRadius_le_zero (n : ℕ) : lacunaryRadius n ≤ 1 / 4096 :=
  (lacunaryRadius_antitone (Nat.zero_le n)).trans_eq lacunaryRadius_zero

private lemma lacunaryMass_antitone : Antitone lacunaryMass := fun m n hmn ↦ by
  rw [lacunaryMass_def, lacunaryMass_def]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hmn 1))

private lemma lacunaryMass_le_zero (n : ℕ) : lacunaryMass n ≤ 1 / 64 :=
  (lacunaryMass_antitone (Nat.zero_le n)).trans_eq lacunaryMass_zero

private lemma two_mul_lacunaryRadius_succ_lt (n : ℕ) :
    2 * lacunaryRadius (n + 1) < lacunaryRadius n := by
  rw [lacunaryRadius_succ]
  have hr₀ := lacunaryRadius_pos n
  have hr₁ := lacunaryRadius_le_zero n
  nlinarith [sq_nonneg (lacunaryRadius n)]

private lemma two_mul_lacunaryRadius_lt_of_lt {m n : ℕ} (h : m < n) :
    2 * lacunaryRadius n < lacunaryRadius m :=
  (mul_le_mul_of_nonneg_left (lacunaryRadius_antitone h) zero_le_two).trans_lt
    (two_mul_lacunaryRadius_succ_lt m)

private lemma lacunaryRadius_lt_one (n : ℕ) : lacunaryRadius n < 1 :=
  (lacunaryRadius_le_zero n).trans_lt (by norm_num)

/-- Every doubled radius `2 * lacunaryRadius n` is strictly less than `π`. -/
theorem two_mul_lacunaryRadius_lt_pi (n : ℕ) : 2 * lacunaryRadius n < Real.pi := by
  linarith [lacunaryRadius_le_zero n, three_lt_pi]

private lemma lacunaryBlock_subset_Ioc_pi (n : ℕ) :
    lacunaryBlock n ⊆ Set.Ioc (-Real.pi) Real.pi := fun θ hθ ↦ by
  rw [lacunaryBlock_def] at hθ
  exact ⟨by linarith [hθ.1, lacunaryRadius_pos n, Real.pi_pos],
    hθ.2.trans (two_mul_lacunaryRadius_lt_pi n).le⟩

private lemma pairwise_disjoint_lacunaryBlock :
    Pairwise (Function.onFun Disjoint lacunaryBlock) := by
  intro m n hmn
  refine Set.disjoint_left.2 fun θ hθm hθn ↦ ?_
  rw [lacunaryBlock_def] at hθm hθn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [hθm.1, hθn.2, two_mul_lacunaryRadius_lt_of_lt hlt]
  · linarith [hθn.1, hθm.2, two_mul_lacunaryRadius_lt_of_lt hgt]

private lemma lacunaryMass_add_le (n m : ℕ) :
    lacunaryMass (n + m) ≤ lacunaryMass n * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc, lacunaryMass_succ]
      have hw₀ := lacunaryMass_pos (n + k)
      have hw₁ := lacunaryMass_le_zero (n + k)
      calc
        lacunaryMass (n + k) ^ 3 ≤ lacunaryMass (n + k) * (1 / 2 : ℝ) := by
          nlinarith [sq_nonneg (lacunaryMass (n + k))]
        _ ≤ (lacunaryMass n * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = lacunaryMass n * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_assoc]

private lemma summable_lacunaryMass_add (n : ℕ) : Summable (fun m : ℕ ↦ lacunaryMass (n + m)) :=
  Summable.of_nonneg_of_le (fun m ↦ (lacunaryMass_pos (n + m)).le) (lacunaryMass_add_le n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (lacunaryMass n))

private lemma summable_lacunaryMass : Summable lacunaryMass := by
  simpa using summable_lacunaryMass_add 0

private lemma tsum_lacunaryMass_add_le (n : ℕ) :
    ∑' m : ℕ, lacunaryMass (n + m) ≤ 2 * lacunaryMass n := by
  have hgeom : ∑' m : ℕ, lacunaryMass n * (1 / 2 : ℝ) ^ m = 2 * lacunaryMass n := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  calc
    ∑' m : ℕ, lacunaryMass (n + m) ≤ ∑' m : ℕ, lacunaryMass n * (1 / 2 : ℝ) ^ m :=
      (summable_lacunaryMass_add n).tsum_le_tsum (lacunaryMass_add_le n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (lacunaryMass n))
    _ = 2 * lacunaryMass n := hgeom

/-- The radii `lacunaryRadius n` converge to `0` as `n → ∞`. -/
theorem tendsto_lacunaryRadius_zero : Tendsto lacunaryRadius atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, lacunaryRadius n ≤ (1 / 16 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [lacunaryRadius_def]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.lt_pow_self (a := 3) (by norm_num)).le
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun n ↦ (lacunaryRadius_pos n).le) hle h0

/-- Real amplitude function on `ℝ` supported on the pairwise disjoint dyadic blocks
`lacunaryBlock n`, taking value `√(2π) · 2^(3^(n + 1))` on `lacunaryBlock n`. -/
noncomputable def lacunaryAmp (θ : ℝ) : ℝ :=
  ∑' n : ℕ, (lacunaryBlock n).indicator
    (fun _ ↦ Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (3 ^ (n + 1))) θ

/-- Definitional characterization of `lacunaryAmp`. -/
theorem lacunaryAmp_def (θ : ℝ) :
    lacunaryAmp θ = ∑' n : ℕ, (lacunaryBlock n).indicator
      (fun _ ↦ Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (3 ^ (n + 1))) θ := (rfl)

private lemma lacunaryAmp_of_mem {n : ℕ} {θ : ℝ} (hθ : θ ∈ lacunaryBlock n) :
    lacunaryAmp θ = Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (3 ^ (n + 1)) := by
  rw [lacunaryAmp_def, tsum_eq_single n]
  · simp [hθ]
  · intro m hm
    exact Set.indicator_of_notMem
      (Set.disjoint_left.1 (pairwise_disjoint_lacunaryBlock hm.symm) hθ) _

private lemma lacunaryAmp_of_notMem {θ : ℝ} (hθ : ∀ n : ℕ, θ ∉ lacunaryBlock n) :
    lacunaryAmp θ = 0 := by
  rw [lacunaryAmp_def]; simp [hθ]

private lemma lacunaryAmp_nonneg (θ : ℝ) : 0 ≤ lacunaryAmp θ := by
  by_cases h : ∃ n : ℕ, θ ∈ lacunaryBlock n
  · obtain ⟨n, hn⟩ := h; rw [lacunaryAmp_of_mem hn]; positivity
  · push Not at h; rw [lacunaryAmp_of_notMem h]

private lemma measurable_lacunaryAmp : Measurable lacunaryAmp := by
  let F : ℕ → ℝ → ℝ := fun N θ ↦ ∑ n ∈ Finset.range N, (lacunaryBlock n).indicator
    (fun _ ↦ Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ (3 ^ (n + 1))) θ
  have hF_meas : ∀ N : ℕ, Measurable (F N) := fun N ↦
    Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (measurableSet_lacunaryBlock n)
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.2 fun θ ↦ ?_)
  by_cases h : ∃ n : ℕ, θ ∈ lacunaryBlock n
  · obtain ⟨k, hk⟩ := h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    dsimp only [F]
    rw [lacunaryAmp_of_mem hk, Finset.sum_eq_single k]
    · simp [hk]
    · intro m _ hm
      exact Set.indicator_of_notMem
        (Set.disjoint_left.1 (pairwise_disjoint_lacunaryBlock hm.symm) hk) _
    · exact fun hkN ↦ (hkN (Finset.mem_range.2 hN)).elim
  · push Not at h
    rw [lacunaryAmp_of_notMem h]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    symm; exact Finset.sum_eq_zero fun n _ ↦ by simp [h n]

private lemma lacunaryDensity_of_mem {n : ℕ} {θ : ℝ} (hθ : θ ∈ lacunaryBlock n) :
    (2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2 = lacunaryMass n / lacunaryRadius n := by
  rw [lacunaryAmp_of_mem hθ, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
    ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
    lacunaryMass_def, lacunaryRadius_def, ← pow_mul, mul_comm, pow_mul, ← div_pow]
  norm_num

private lemma lintegral_lacunaryAmp_sq :
    ∫⁻ z : Circle, ENNReal.ofReal (lacunaryAmp (z : ℂ).arg ^ 2) ∂Circle.haarCircle =
      ENNReal.ofReal (∑' n : ℕ, lacunaryMass n) := by
  have hmeas : Measurable fun θ : ℝ ↦ ENNReal.ofReal (lacunaryAmp θ ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_lacunaryAmp.pow_const 2)
  rw [← lintegral_map hmeas measurable_coe_arg, ← argPullbackMeasure_def,
    argPullbackMeasure_haarCircle, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hmeas]
  have hset : ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (lacunaryAmp θ ^ 2) ∂volume =
      ∫⁻ θ in ⋃ n : ℕ, lacunaryBlock n,
        ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (lacunaryAmp θ ^ 2) ∂volume := by
    have hsub : (⋃ n : ℕ, lacunaryBlock n) ⊆ Set.Ioc (-Real.pi) Real.pi :=
      Set.iUnion_subset lacunaryBlock_subset_Ioc_pi
    rw [← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator (MeasurableSet.iUnion measurableSet_lacunaryBlock)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ ⋃ n : ℕ, lacunaryBlock n
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem (hsub hθ)]
    · rw [Set.indicator_of_notMem hθ]
      have hnot : ∀ n : ℕ, θ ∉ lacunaryBlock n := by simpa using hθ
      by_cases hpi : θ ∈ Set.Ioc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hpi, lacunaryAmp_of_notMem hnot]; simp
      · rw [Set.indicator_of_notMem hpi]
  rw [hset, lintegral_iUnion measurableSet_lacunaryBlock pairwise_disjoint_lacunaryBlock,
    ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (lacunaryMass_pos n).le) summable_lacunaryMass]
  refine tsum_congr fun n ↦ ?_
  have hr_pos := lacunaryRadius_pos n
  have hw_pos := lacunaryMass_pos n
  have hcongr : Set.EqOn
      (fun θ : ℝ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (lacunaryAmp θ ^ 2))
      (fun _ : ℝ ↦ ENNReal.ofReal (lacunaryMass n / lacunaryRadius n)) (lacunaryBlock n) := by
    intro θ hθ
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), lacunaryDensity_of_mem hθ]
  rw [setLIntegral_congr_fun (measurableSet_lacunaryBlock n) hcongr, setLIntegral_const,
    lacunaryBlock_def, Real.volume_Ioc,
    show 2 * lacunaryRadius n - lacunaryRadius n = lacunaryRadius n by ring,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hr_pos.ne']

/-- The complex-valued lacunary amplitude function on `Circle` lies in `L²(Circle.haarCircle)`. -/
theorem memLp_lacunaryAmp_arg :
    MemLp (fun z : Circle ↦ ((lacunaryAmp (z : ℂ).arg : ℝ) : ℂ)) 2 Circle.haarCircle := by
  have hmeas : Measurable (fun z : Circle ↦ ((lacunaryAmp (z : ℂ).arg : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_lacunaryAmp.comp measurable_coe_arg)
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun z : Circle ↦ ‖‖((lacunaryAmp (z : ℂ).arg : ℝ) : ℂ)‖ ^ 2‖ₑ) =
      fun z : Circle ↦ ENNReal.ofReal (lacunaryAmp (z : ℂ).arg ^ 2) := by
    ext z
    rw [Complex.norm_real, Real.norm_of_nonneg (lacunaryAmp_nonneg _),
      Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [heq, lintegral_lacunaryAmp_sq]; exact ENNReal.ofReal_lt_top

/-- Explicit vector in `Lp ℂ 2 Circle.haarCircle` whose spectral measure under
`Circle.mulZUnitary` has `d^- = 1 / 2` and `d^+ = 3 / 2`. -/
noncomputable def lacunaryCounterexampleVec : Lp ℂ 2 Circle.haarCircle :=
  memLp_lacunaryAmp_arg.toLp (fun z : Circle ↦ ((lacunaryAmp (z : ℂ).arg : ℝ) : ℂ))

/-- Definitional characterization of `lacunaryCounterexampleVec`. -/
theorem lacunaryCounterexampleVec_def :
    lacunaryCounterexampleVec =
      memLp_lacunaryAmp_arg.toLp (fun z : Circle ↦ ((lacunaryAmp (z : ℂ).arg : ℝ) : ℂ)) := (rfl)

/-- Deflated spectral measure of `lacunaryCounterexampleVec` under `Circle.mulZUnitary`. -/
noncomputable def lacunarySpecMeas : Measure Circle :=
  (Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
    (lacunaryCounterexampleVec -
      invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary lacunaryCounterexampleVec)

/-- Definitional characterization of `lacunarySpecMeas`. -/
theorem lacunarySpecMeas_def :
    lacunarySpecMeas =
      (Circle.mulZUnitary.circleSpectralPVM Circle.mulZUnitary_mem_unitary).diag
        (lacunaryCounterexampleVec -
          invariantProj Circle.mulZUnitary Circle.mulZUnitary_mem_unitary
            lacunaryCounterexampleVec) := (rfl)

/-- The spectral measure `lacunarySpecMeas` is a finite Borel measure on `Circle`. -/
instance instIsFiniteMeasureLacunarySpecMeas : IsFiniteMeasure lacunarySpecMeas := by
  rw [lacunarySpecMeas_def]; infer_instance

/-- Radon–Nikodym density representation of `lacunarySpecMeas` with respect to
`Circle.haarCircle`. -/
theorem lacunarySpecMeas_eq_withDensity :
    lacunarySpecMeas = Circle.haarCircle.withDensity
      fun z : Circle ↦ ENNReal.ofReal (lacunaryAmp (z : ℂ).arg ^ 2) := by
  rw [lacunarySpecMeas_def, invariantProj_mulZUnitary_apply, sub_zero,
    Circle.circleSpectralPVM_diag_mulZUnitary]
  refine withDensity_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp memLp_lacunaryAmp_arg] with z hz
  rw [lacunaryCounterexampleVec_def, hz, Complex.norm_real,
    Real.norm_of_nonneg (lacunaryAmp_nonneg _)]

private lemma argPullbackMeasure_lacunarySpecMeas :
    argPullbackMeasure lacunarySpecMeas =
      (volume : Measure ℝ).withDensity
        fun θ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2) := by
  have hh : Measurable fun θ : ℝ ↦ ENNReal.ofReal (lacunaryAmp θ ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_lacunaryAmp.pow_const 2)
  rw [lacunarySpecMeas_eq_withDensity, argPullbackMeasure_withDensity_haarCircle hh]
  refine Measure.ext fun s hs ↦ ?_
  have hpi_meas : MeasurableSet (Set.Ioc (-Real.pi) Real.pi) := measurableSet_Ioc
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter hpi_meas), ← lintegral_indicator hs]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθs : θ ∈ s
  · by_cases hpi : θ ∈ Set.Ioc (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem (⟨hθs, hpi⟩ : θ ∈ s ∩ Set.Ioc (-Real.pi) Real.pi),
        Set.indicator_of_mem hθs, ENNReal.ofReal_mul (by positivity)]
    · rw [Set.indicator_of_notMem (fun h : θ ∈ s ∩ Set.Ioc (-Real.pi) Real.pi ↦ hpi h.2),
        Set.indicator_of_mem hθs]
      have hnot : ∀ n : ℕ, θ ∉ lacunaryBlock n := fun n hn ↦ hpi (lacunaryBlock_subset_Ioc_pi n hn)
      rw [lacunaryAmp_of_notMem hnot]; simp
  · rw [Set.indicator_of_notMem (fun h : θ ∈ s ∩ Set.Ioc (-Real.pi) Real.pi ↦ hθs h.1),
      Set.indicator_of_notMem hθs]

/-- On any measurable subset `S ⊆ lacunaryBlock n`, `argPullbackMeasure lacunarySpecMeas`
coincides with `(lacunaryMass n / lacunaryRadius n)` times Lebesgue measure. -/
theorem restrict_argPullbackMeasure_lacunary_of_subset_block {n : ℕ} {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ lacunaryBlock n) :
    (argPullbackMeasure lacunarySpecMeas).restrict S =
      ENNReal.ofReal (lacunaryMass n / lacunaryRadius n) • (volume : Measure ℝ).restrict S := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    argPullbackMeasure_lacunarySpecMeas, withDensity_apply _ (hA.inter hS)]
  have hcongr : Set.EqOn (fun θ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2))
      (fun _ : ℝ ↦ ENNReal.ofReal (lacunaryMass n / lacunaryRadius n)) (A ∩ S) :=
    fun θ hθ ↦ congrArg ENNReal.ofReal (lacunaryDensity_of_mem (hsub hθ.2))
  rw [setLIntegral_congr_fun (hA.inter hS) hcongr, setLIntegral_const]

private lemma argPullbackMeasure_lacunarySpecMeas_apply {S : Set ℝ} (hS : MeasurableSet S) :
    argPullbackMeasure lacunarySpecMeas S =
      ∑' n : ℕ, ENNReal.ofReal (lacunaryMass n / lacunaryRadius n) *
        volume (S ∩ lacunaryBlock n) := by
  rw [argPullbackMeasure_lacunarySpecMeas, withDensity_apply _ hS]
  have hsupp : ∫⁻ θ in S, ENNReal.ofReal ((2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2) ∂volume =
      ∫⁻ θ in ⋃ n : ℕ, S ∩ lacunaryBlock n,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2) ∂volume := by
    rw [← lintegral_indicator hS,
      ← lintegral_indicator (MeasurableSet.iUnion fun n ↦ hS.inter (measurableSet_lacunaryBlock n))]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ ⋃ n : ℕ, S ∩ lacunaryBlock n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hθ
      rw [Set.indicator_of_mem hn.1, Set.indicator_of_mem hθ]
    · rw [Set.indicator_of_notMem hθ]
      by_cases hθS : θ ∈ S
      · rw [Set.indicator_of_mem hθS]
        have hnot : ∀ n : ℕ, θ ∉ lacunaryBlock n := fun n hn ↦
          hθ (Set.mem_iUnion.2 ⟨n, hθS, hn⟩)
        rw [lacunaryAmp_of_notMem hnot]; simp
      · rw [Set.indicator_of_notMem hθS]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ S ∩ lacunaryBlock n) := fun m n hmn ↦
    (pairwise_disjoint_lacunaryBlock hmn).mono Set.inter_subset_right Set.inter_subset_right
  rw [hsupp, lintegral_iUnion (fun n ↦ hS.inter (measurableSet_lacunaryBlock n)) hdisj]
  refine tsum_congr fun n ↦ ?_
  have hcongr : Set.EqOn (fun θ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * lacunaryAmp θ ^ 2))
      (fun _ : ℝ ↦ ENNReal.ofReal (lacunaryMass n / lacunaryRadius n)) (S ∩ lacunaryBlock n) :=
    fun θ hθ ↦ congrArg ENNReal.ofReal (lacunaryDensity_of_mem hθ.2)
  rw [setLIntegral_congr_fun (hS.inter (measurableSet_lacunaryBlock n)) hcongr, setLIntegral_const]

private lemma argPullbackMeasure_lacunarySpecMeas_block (n : ℕ) :
    argPullbackMeasure lacunarySpecMeas (lacunaryBlock n) = ENNReal.ofReal (lacunaryMass n) := by
  have hr_pos := lacunaryRadius_pos n
  have hw_pos := lacunaryMass_pos n
  rw [argPullbackMeasure_lacunarySpecMeas_apply (measurableSet_lacunaryBlock n), tsum_eq_single n]
  · rw [Set.inter_self, lacunaryBlock_def, Real.volume_Ioc,
      show 2 * lacunaryRadius n - lacunaryRadius n = lacunaryRadius n by ring,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hr_pos.ne']
  · intro m hm
    rw [(pairwise_disjoint_lacunaryBlock hm.symm).inter_eq, measure_empty, mul_zero]

/-- The lacunary counterexample vector `lacunaryCounterexampleVec` is nonzero. -/
theorem lacunaryCounterexampleVec_ne_zero : lacunaryCounterexampleVec ≠ 0 := by
  intro h0
  have htot : lacunarySpecMeas Set.univ = 0 := by
    rw [lacunarySpecMeas_def, invariantProj_mulZUnitary_apply, sub_zero, h0,
      TauCeti.ProjValMeasure.diag_univ]; simp
  have hpos : (0 : ℝ≥0∞) < lacunarySpecMeas Set.univ := by
    rw [← argPullbackMeasure_univ]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_univ (lacunaryBlock 0)))
    rw [argPullbackMeasure_lacunarySpecMeas_block 0]
    exact ENNReal.ofReal_pos.2 (lacunaryMass_pos 0)
  exact hpos.ne' htot

/-! ### Exact Lower and Upper Pointwise Scaling Exponents (`1 / 2` and `3 / 2`) -/

private lemma lacunarySpecMeas_halfOpenArc_ge {ε : ℝ} {n : ℕ} (hεπ : ε ≤ Real.pi)
    (h2r : 2 * lacunaryRadius n ≤ ε) :
    lacunaryMass n ≤ lacunarySpecMeas.real (halfOpenArc ε) := by
  have hsub : lacunaryBlock n ⊆ Set.Ioc (-ε) ε := fun θ hθ ↦ by
    rw [lacunaryBlock_def] at hθ
    exact ⟨by linarith [hθ.1, lacunaryRadius_pos n], hθ.2.trans h2r⟩
  have hle : ENNReal.ofReal (lacunaryMass n) ≤ lacunarySpecMeas (halfOpenArc ε) := by
    rw [← argPullbackMeasure_Ioc hεπ, ← argPullbackMeasure_lacunarySpecMeas_block n]
    exact measure_mono hsub
  rw [measureReal_def, ← ENNReal.toReal_ofReal (lacunaryMass_pos n).le]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

private lemma lacunarySpecMeas_halfOpenArc_le {ε : ℝ} {n : ℕ} (hεπ : ε ≤ Real.pi)
    (hεr : ε ≤ lacunaryRadius n) :
    lacunarySpecMeas.real (halfOpenArc ε) ≤ 2 * lacunaryMass (n + 1) := by
  have hsum : argPullbackMeasure lacunarySpecMeas (Set.Ioc (-ε) ε) ≤
      ∑' m : ℕ, ENNReal.ofReal (lacunaryMass (n + 1 + m)) := by
    rw [argPullbackMeasure_lacunarySpecMeas_apply measurableSet_Ioc]
    let g : ℕ → ℝ≥0∞ := fun k ↦ if n + 1 ≤ k then ENNReal.ofReal (lacunaryMass k) else 0
    have hterm : (fun k : ℕ ↦
        ENNReal.ofReal (lacunaryMass k / lacunaryRadius k) *
          volume (Set.Ioc (-ε) ε ∩ lacunaryBlock k)) ≤ g := fun k ↦ by
      dsimp only [g]
      have hrk := lacunaryRadius_pos k
      have hwk := lacunaryMass_pos k
      split_ifs with hk
      · calc
          ENNReal.ofReal (lacunaryMass k / lacunaryRadius k) *
              volume (Set.Ioc (-ε) ε ∩ lacunaryBlock k)
              ≤ ENNReal.ofReal (lacunaryMass k / lacunaryRadius k) *
                volume (lacunaryBlock k) :=
                mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) zero_le
          _ = ENNReal.ofReal (lacunaryMass k) := by
                rw [lacunaryBlock_def, Real.volume_Ioc,
                  show 2 * lacunaryRadius k - lacunaryRadius k = lacunaryRadius k by ring,
                  ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hrk.ne']
      · have hkn : k ≤ n := Nat.le_of_lt_succ (Nat.lt_of_not_ge hk)
        have hempty : Set.Ioc (-ε) ε ∩ lacunaryBlock k = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun θ ⟨hθ₁, hθ₂⟩ ↦ ?_
          rw [lacunaryBlock_def] at hθ₂
          linarith [hθ₁.2, hθ₂.1, hεr, lacunaryRadius_antitone hkn]
        rw [hempty, measure_empty, mul_zero]
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n + 1)]
    have hinit : ∑ i ∈ Finset.range (n + 1), g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        dsimp only [g]
        exact ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_range.1 hi) (not_lt.2 hle)
    rw [hinit, zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g]
    rw [add_comm m (n + 1), ite_eq_left_iff.mpr fun hnot ↦ (hnot (Nat.le_add_right _ _)).elim]
  have hle : lacunarySpecMeas (halfOpenArc ε) ≤ ENNReal.ofReal (2 * lacunaryMass (n + 1)) := by
    rw [← argPullbackMeasure_Ioc hεπ]
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (lacunaryMass_pos _).le)
      (summable_lacunaryMass_add (n + 1))]
    exact ENNReal.ofReal_le_ofReal (tsum_lacunaryMass_add_le (n + 1))
  have hwn1 := lacunaryMass_pos (n + 1)
  rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * lacunaryMass (n + 1))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private lemma eventually_pos_lacunarySpecMeas_halfOpenArc :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < lacunarySpecMeas (halfOpenArc ε) := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε₀, hεπ⟩
  have h2r : Tendsto (fun n : ℕ ↦ 2 * lacunaryRadius n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_lacunaryRadius_zero.const_mul 2
  obtain ⟨n, hn⟩ := (h2r.eventually (Iio_mem_nhds hε₀)).exists
  have hpos : 0 < lacunarySpecMeas.real (halfOpenArc ε) :=
    (lacunaryMass_pos n).trans_le (lacunarySpecMeas_halfOpenArc_ge hεπ.le hn.le)
  exact ENNReal.toReal_pos_iff.1 hpos |>.1

private lemma lacunary_log_ratio_bounds {ε : ℝ} (hε₀ : 0 < ε) (hεr : ε < lacunaryRadius 0) :
    1 / 2 + Real.log 2 / Real.log ε ≤
      Real.log (lacunarySpecMeas.real (halfOpenArc ε)) / Real.log ε ∧
    Real.log (lacunarySpecMeas.real (halfOpenArc ε)) / Real.log ε ≤
      3 / 2 - (3 / 2) * Real.log 2 / Real.log ε := by
  have hε₁ : ε < 1 := hεr.trans (lacunaryRadius_lt_one 0)
  have hεπ : ε ≤ Real.pi := hε₁.le.trans (by linarith [three_lt_pi])
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have hex : ∃ m : ℕ, lacunaryRadius m ≤ ε := by
    obtain ⟨m, hm⟩ := (tendsto_lacunaryRadius_zero.eventually (Iio_mem_nhds hε₀)).exists
    exact ⟨m, hm.le⟩
  classical
  have hk_ne : Nat.find hex ≠ 0 := by
    intro hk0
    have hk0_le := Nat.find_spec hex
    rw [hk0] at hk0_le; linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hk_le : lacunaryRadius (n + 1) ≤ ε := by
    have h := Nat.find_spec hex; rwa [hn] at h
  have hε_lt_rn : ε < lacunaryRadius n :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  have hμ_le : lacunarySpecMeas.real (halfOpenArc ε) ≤ 2 * lacunaryMass (n + 1) :=
    lacunarySpecMeas_halfOpenArc_le hεπ hε_lt_rn.le
  have hμ_ge_lower : 0 < lacunarySpecMeas.real (halfOpenArc ε) ∧
      (ε / 2) ^ 3 ≤ lacunarySpecMeas.real (halfOpenArc ε) ^ 2 := by
    rcases le_or_gt (2 * lacunaryRadius (n + 1)) ε with hge | hlt
    · have hμ_ge : lacunaryMass (n + 1) ≤ lacunarySpecMeas.real (halfOpenArc ε) :=
        lacunarySpecMeas_halfOpenArc_ge hεπ hge
      refine ⟨(lacunaryMass_pos _).trans_le hμ_ge, ?_⟩
      calc
        (ε / 2) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ ≤ lacunaryRadius n ^ 3 := pow_le_pow_left₀ hε₀.le hε_lt_rn.le 3
        _ = lacunaryMass (n + 1) ^ 2 := by rw [← lacunaryRadius_succ, lacunaryMass_sq]
        _ ≤ lacunarySpecMeas.real (halfOpenArc ε) ^ 2 :=
              pow_le_pow_left₀ (lacunaryMass_pos _).le hμ_ge 2
    · have h2r₂ : 2 * lacunaryRadius (n + 2) ≤ ε :=
        (two_mul_lacunaryRadius_succ_lt (n + 1)).le.trans hk_le
      have hμ_ge : lacunaryMass (n + 2) ≤ lacunarySpecMeas.real (halfOpenArc ε) :=
        lacunarySpecMeas_halfOpenArc_ge hεπ h2r₂
      refine ⟨(lacunaryMass_pos _).trans_le hμ_ge, ?_⟩
      calc
        (ε / 2) ^ 3 ≤ lacunaryRadius (n + 1) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = lacunaryMass (n + 2) ^ 2 := by rw [← lacunaryRadius_succ, lacunaryMass_sq]
        _ ≤ lacunarySpecMeas.real (halfOpenArc ε) ^ 2 :=
              pow_le_pow_left₀ (lacunaryMass_pos _).le hμ_ge 2
  have hμ_pos := hμ_ge_lower.1
  constructor
  · have hsq_le : (lacunarySpecMeas.real (halfOpenArc ε) / 2) ^ 2 ≤ ε := by
      calc
        (lacunarySpecMeas.real (halfOpenArc ε) / 2) ^ 2
            ≤ lacunaryMass (n + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = lacunaryRadius (n + 1) := lacunaryMass_sq (n + 1)
        _ ≤ ε := hk_le
    have hlog_le : 2 * (Real.log (lacunarySpecMeas.real (halfOpenArc ε)) - Real.log 2) ≤
        Real.log ε := by
      have h1 := Real.log_le_log
        (by positivity : 0 < (lacunarySpecMeas.real (halfOpenArc ε) / 2) ^ 2) hsq_le
      rwa [Real.log_pow, Real.log_div hμ_pos.ne' two_ne_zero, Nat.cast_ofNat] at h1
    rw [le_div_iff_of_neg hlogε_neg]
    have hcancel : (1 / 2 + Real.log 2 / Real.log ε) * Real.log ε =
        Real.log ε / 2 + Real.log 2 := by field_simp [hlogε_neg.ne]
    linarith
  · have hlog_ge : 3 * (Real.log ε - Real.log 2) ≤
        2 * Real.log (lacunarySpecMeas.real (halfOpenArc ε)) := by
      have h1 := Real.log_le_log (by positivity : 0 < (ε / 2) ^ 3) hμ_ge_lower.2
      rwa [Real.log_pow, Real.log_pow, Real.log_div hε₀.ne' two_ne_zero,
        Nat.cast_ofNat, Nat.cast_ofNat] at h1
    rw [div_le_iff_of_neg hlogε_neg]
    have hcancel : (3 / 2 - 3 / 2 * Real.log 2 / Real.log ε) * Real.log ε =
        (3 / 2) * (Real.log ε - Real.log 2) := by field_simp [hlogε_neg.ne]
    linarith

private lemma tendsto_const_div_log_nhdsGT_zero (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ c / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)

/-- The lower pointwise scaling exponent of the spectral measure of `lacunaryCounterexampleVec`
at `1` equals `1 / 2`. -/
theorem lowerPointwiseExpAtOne_lacunaryCounterexampleVec :
    lowerPointwiseExpAtOne lacunarySpecMeas = ((1 / 2 : ℝ) : EReal) := by
  rw [lowerPointwiseExpAtOne_of_eventually_pos eventually_pos_lacunarySpecMeas_halfOpenArc]
  refine le_antisymm ?_ ?_
  · let u : ℕ → ℝ := fun n ↦ 2 * lacunaryRadius (n + 1)
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by
      dsimp [u]; have hr := lacunaryRadius_pos (n + 1); positivity
    have hu_tendsto : Tendsto u atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa only [mul_zero, Function.comp_def, u] using
          (tendsto_lacunaryRadius_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2,
        Eventually.of_forall hu_pos⟩
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ((1 / 2 - Real.log 2 / (2 * Real.log (u n)) : ℝ) : EReal))
        atTop (𝓝 ((1 / 2 : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      have h0 : Tendsto (fun n : ℕ ↦ (Real.log 2 / 2) / Real.log (u n)) atTop (𝓝 0) :=
        (tendsto_const_div_log_nhdsGT_zero (Real.log 2 / 2)).comp hu_tendsto
      simpa only [sub_zero] using (tendsto_const_nhds.sub h0).congr fun n ↦ by ring
    refine hu_tendsto.liminf_le_liminf_comp.trans ?_
    rw [Function.comp_def, ← hlim_rhs.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    have hu_lt1 : u n < 1 := by
      dsimp [u]; linarith [lacunaryRadius_le_zero (n + 1)]
    have hlog_neg : Real.log (u n) < 0 := Real.log_neg (hu_pos n) hu_lt1
    have hμ_ge : lacunaryMass (n + 1) ≤ lacunarySpecMeas.real (halfOpenArc (u n)) :=
      lacunarySpecMeas_halfOpenArc_ge (two_mul_lacunaryRadius_lt_pi (n + 1)).le le_rfl
    have hlog_ge : Real.log (lacunaryMass (n + 1)) ≤
        Real.log (lacunarySpecMeas.real (halfOpenArc (u n))) :=
      Real.log_le_log (lacunaryMass_pos _) hμ_ge
    have hlog_w : 2 * Real.log (lacunaryMass (n + 1)) = Real.log (u n) - Real.log 2 := by
      have h1 : lacunaryMass (n + 1) ^ 2 = u n / 2 := by
        rw [lacunaryMass_sq]; dsimp [u]; ring
      have h2 := congrArg Real.log h1
      rwa [Real.log_pow, Real.log_div (hu_pos n).ne' two_ne_zero, Nat.cast_ofNat] at h2
    rw [div_le_iff_of_neg hlog_neg]
    have hcancel : (1 / 2 - Real.log 2 / (2 * Real.log (u n))) * Real.log (u n) =
        (Real.log (u n) - Real.log 2) / 2 := by field_simp [hlog_neg.ne]
    linarith
  · have hlim_lhs : Tendsto (fun ε : ℝ ↦ ((1 / 2 + Real.log 2 / Real.log ε : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_log_nhdsGT_zero (Real.log 2))
    rw [← hlim_lhs.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (lacunaryRadius_pos 0)] with ε ⟨hε₀, hεr⟩
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    exact (lacunary_log_ratio_bounds hε₀ hεr).1

/-- The upper pointwise scaling exponent of the spectral measure of `lacunaryCounterexampleVec`
at `1` equals `3 / 2`. -/
theorem upperPointwiseExpAtOne_lacunaryCounterexampleVec :
    upperPointwiseExpAtOne lacunarySpecMeas = ((3 / 2 : ℝ) : EReal) := by
  rw [upperPointwiseExpAtOne_of_eventually_pos eventually_pos_lacunarySpecMeas_halfOpenArc]
  refine le_antisymm ?_ ?_
  · have hlim_rhs :
        Tendsto (fun ε : ℝ ↦ ((3 / 2 - (3 / 2) * Real.log 2 / Real.log ε : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 ((3 / 2 : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_div_log_nhdsGT_zero ((3 / 2) * Real.log 2))
    rw [← hlim_rhs.limsup_eq]
    refine Filter.limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (lacunaryRadius_pos 0)] with ε ⟨hε₀, hεr⟩
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    exact (lacunary_log_ratio_bounds hε₀ hεr).2
  · have hr_tendsto : Tendsto lacunaryRadius atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_lacunaryRadius_zero, Eventually.of_forall lacunaryRadius_pos⟩
    have hlim_lhs :
        Tendsto (fun n : ℕ ↦ ((3 / 2 + Real.log 2 / Real.log (lacunaryRadius n) : ℝ) : EReal))
          atTop (𝓝 ((3 / 2 : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      simpa only [add_zero, Function.comp_def] using
        tendsto_const_nhds.add ((tendsto_const_div_log_nhdsGT_zero (Real.log 2)).comp hr_tendsto)
    refine le_trans ?_ hr_tendsto.limsup_comp_le_limsup
    rw [Function.comp_def, ← hlim_lhs.limsup_eq]
    refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    have hr_pos := lacunaryRadius_pos n
    have hr_lt1 := lacunaryRadius_lt_one n
    have hr_le_pi : lacunaryRadius n ≤ Real.pi := by linarith [three_lt_pi]
    have hlog_neg : Real.log (lacunaryRadius n) < 0 := Real.log_neg hr_pos hr_lt1
    have hμ_pos : 0 < lacunarySpecMeas.real (halfOpenArc (lacunaryRadius n)) :=
      (lacunaryMass_pos (n + 1)).trans_le
        (lacunarySpecMeas_halfOpenArc_ge hr_le_pi (two_mul_lacunaryRadius_succ_lt n).le)
    have hμ_le : lacunarySpecMeas.real (halfOpenArc (lacunaryRadius n)) ≤
        2 * lacunaryMass (n + 1) :=
      lacunarySpecMeas_halfOpenArc_le hr_le_pi le_rfl
    have hlog_le : Real.log (lacunarySpecMeas.real (halfOpenArc (lacunaryRadius n))) ≤
        Real.log (2 * lacunaryMass (n + 1)) :=
      Real.log_le_log hμ_pos hμ_le
    have hlog_w : 2 * Real.log (lacunaryMass (n + 1)) = 3 * Real.log (lacunaryRadius n) := by
      have h1 : lacunaryMass (n + 1) ^ 2 = lacunaryRadius n ^ 3 := by
        rw [lacunaryMass_sq, lacunaryRadius_succ]
      have h2 := congrArg Real.log h1
      rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h2
    rw [Real.log_mul two_ne_zero (lacunaryMass_pos _).ne'] at hlog_le
    rw [le_div_iff_of_neg hlog_neg]
    have hcancel : (3 / 2 + Real.log 2 / Real.log (lacunaryRadius n)) *
        Real.log (lacunaryRadius n) = (3 / 2) * Real.log (lacunaryRadius n) + Real.log 2 := by
      field_simp [hlog_neg.ne]
    linarith

end Papers.arxiv_2209_05290
