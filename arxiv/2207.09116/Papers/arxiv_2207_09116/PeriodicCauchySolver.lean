module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Nemytskii
public import Papers.arxiv_2207_09116.BackgroundFlow
public import Papers.arxiv_2207_09116.ClassicalSystems
public import Papers.arxiv_2207_09116.EnergyEstimate
public import Papers.arxiv_2207_09116.GalerkinExistence
public import Papers.arxiv_2207_09116.PeriodicEnergyNorms
public import Papers.arxiv_2207_09116.PeriodicSobolev
public import Papers.arxiv_2207_09116.PeriodicSobolevBridge
public import Papers.arxiv_2207_09116.PeriodicUniqueness
public import Papers.arxiv_2207_09116.PerturbationRhs
public import Papers.arxiv_2207_09116.SpacetimeCalculus
public import Papers.arxiv_2207_09116.Thermodynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Spatial Well-Posedness of the Time-Periodic Perturbation Cauchy Problem (Theorem 4.1)

Proves Theorem 4.1 (`\label{thm1}`, `(4.19)`–`(4.23)`) of `arXiv:2207.09116v1`: for any spatial
initial slice $x_0 \in [0, L]$ and sufficiently small real-valued $P$-periodic $H^2(0, P)$ data
$(a_{0,1}, a_{0,2})$, the spatial-evolution perturbation Cauchy problem `(4.1)` admits a unique
$P$-periodic $C^1$ classical solution $m$ on $\mathbb{R} \times [0, L]$ whose spatial slices
$(u_1, u_2)$ belong to $C([0, L]; H^2(0, P)) \cap C^1([0, L]; H^1(0, P))$ and satisfy the squared
$H^2(0, P)$ energy bound `(4.20)` and uniform supersonic lower bounds.

## Main declarations

- `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy`: periodic perturbation Cauchy theorem for
  arbitrary period $P > 0$ and arbitrary spatial anchor $x_0 \in [0, L]$, including the $H^2$ and
  spatial-derivative $H^1$ bounds.
- `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy_period_one`: specialization of
  `theorem4_1_periodic_cauchy` to the normalized unit period $P = 1$.
- `Papers.arxiv_2207_09116.theorem4_1_periodic_cauchy_wkp_period_one`: unit-period Cauchy theorem
  stated directly on `TauCeti.Wkp` $H^2(T_0, T_0 + 1)$ and `TauCeti.W1p` $H^1(T_0, T_0 + 1)$.

## Source correspondence

Corresponds to Theorem 4.1, system `(4.1)` / `(4.3)`, and estimate `(4.19)`
(`\label{1thm1}`, `(4.20)`–`(4.23)`) in Section 4 of `Manuscript1.tex` (`arXiv:2207.09116v1`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Real Topology

/-! ### 1. Real-Valued Representatives and $H^0$ Slice Continuity -/

section RealRepresentativeAndH0Continuity

private theorem eq_of_isRealValued_and_realToContinuousMap_eq (P : ℝ) [Fact (0 < P)] {s : ℝ}
    (hs : 1 / 2 < s) {a b : CircleSobolev s ℂ} (ha : IsRealValued a) (hb : IsRealValued b)
    (heq : ∀ t : ℝ, realToContinuousMap P hs a t = realToContinuousMap P hs b t) : a = b := by
  refine CircleSobolev.toContinuousMap_injective P hs (ContinuousMap.ext fun y ↦ ?_)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [toContinuousMap_eq_ofReal_realToContinuousMap P hs ha t,
    toContinuousMap_eq_ofReal_realToContinuousMap P hs hb t, heq t]

private theorem periodic_vec2_of_realToContinuousMap (P : ℝ) [Fact (0 < P)]
    {u₁ u₂ : ℝ → CircleSobolev 2 ℂ} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ t x, m (t, x) = vec2OfComponents
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t))
    (x : ℝ) : Function.Periodic (fun t ↦ m (t, x)) P := fun t ↦ by
  dsimp only
  rw [hm (t + P) x, hm t x,
    realToContinuousMap_periodic P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t,
    realToContinuousMap_periodic P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t]

private theorem abs_le_of_periodic_and_Icc_bound {P M : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg : Function.Periodic g P) (hM : ∀ r ∈ Icc 0 P, |g r| ≤ M) (t : ℝ) : |g t| ≤ M := by
  let k : ℤ := Int.floor (t / P)
  let r : ℝ := t - (k : ℝ) * P
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))]
  have hrP : r ≤ P := by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]
  have heq : t = r + k • P := by simp [r, zsmul_eq_mul]
  rw [heq, hg.zsmul k r]
  exact hM r ⟨hr0, hrP⟩

/-- If `u : ℝ → CircleSobolev 2 ℂ` is real-valued on `[0, L]` and its continuous representative
matches a spacetime-continuous function `F` on `fullStripDomain L`, then the `H^0` inclusion of
`u` is continuous on `[0, L]`. -/
private theorem continuousOn_inclusion_zero_of_strip_rep (P : ℝ) [hP : Fact (0 < P)] {L : ℝ}
    {u : ℝ → CircleSobolev 2 ℂ} {F : ℝ × ℝ → ℝ} (hreal : ∀ x ∈ Icc 0 L, IsRealValued (u x))
    (hF : ContinuousOn F (fullStripDomain L))
    (hrep : ∀ t : ℝ, ∀ x ∈ Icc 0 L,
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u x) t = F (t, x)) :
    ContinuousOn (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u x))
      (Icc 0 L) := by
  let hs2 : (1 : ℝ) / 2 < 2 := by norm_num
  let K : Set (ℝ × ℝ) := Icc 0 P ×ˢ Icc 0 L
  have huc : UniformContinuousOn F K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hF.mono fun p hp ↦ ⟨trivial, hp.2⟩)
  rw [Metric.continuousOn_iff]
  intro x_a hx_a ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub,
    ← CircleSobolev.ofContinuousMap_toContinuousMap P hs2 (u x - u x_a)]
  refine lt_of_le_of_lt (norm_ofContinuousMap_le_of_le P _ (half_pos hε).le fun y ↦ ?_)
    (half_lt_self hε)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [toContinuousMap_eq_ofReal_realToContinuousMap P hs2
      (isRealValued_sub (hreal x hx) (hreal x_a hx_a)) t,
    Complex.norm_real, Real.norm_eq_abs]
  refine abs_le_of_periodic_and_Icc_bound hP.out
    (realToContinuousMap_periodic P hs2 (u x - u x_a)) (fun r hr ↦ ?_) t
  rw [realToContinuousMap_sub, hrep r x hx, hrep r x_a hx_a, ← Real.dist_eq]
  have hdp : dist (r, x) (r, x_a) < δ := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (hδF (r, x) ⟨hr, hx⟩ (r, x_a) ⟨hr, hx_a⟩ hdp).le

end RealRepresentativeAndH0Continuity

/-! ### 2. Strong $C([0, L]; H^2(0, P))$ Continuity via Re-Anchored Energy Bounds -/

section StrongH2Continuity

private def h2ModeWeight (P : ℝ) (k : ℤ) : ℝ :=
  P * (1 + (2 * π * (k : ℝ) / P) ^ 2 + (2 * π * (k : ℝ) / P) ^ 4)

private theorem h2ModeWeight_nonneg {P : ℝ} (hP : 0 < P) (k : ℤ) : 0 ≤ h2ModeWeight P k := by
  unfold h2ModeWeight; positivity

private theorem hasSum_periodicH2EnergySq_modes (P : ℝ) [hP : Fact (0 < P)]
    (a : CircleSobolev 2 ℂ) :
    HasSum (fun k : ℤ ↦ h2ModeWeight P k * ‖a.coeff k‖ ^ 2) (periodicH2EnergySq P a) := by
  have hsum := (((CircleSobolev.hasSum_norm_sq
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a)).add
    (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)))).add
    (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.derivative P (s := 1) (by norm_num) a)))).mul_left P
  rw [← periodicH2EnergySq_def] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, mul_zero,
    CircleSobolev.weight_zero_left, one_mul, norm_smul]
  have hnorm : ‖(2 * (π : ℂ) * I * (k : ℂ) / (P : ℂ))‖ = 2 * π / P * |(k : ℝ)| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hP.out]; ring
  rw [hnorm]
  have hk : (2 * π / P * |(k : ℝ)|) ^ 2 = (2 * π * (k : ℝ) / P) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [h2ModeWeight,
    show (2 * π * (k : ℝ) / P) ^ 4 = ((2 * π * (k : ℝ) / P) ^ 2) ^ 2 by ring, ← hk]
  ring

private theorem continuousWithinAt_h2_pair_of_sum_energy_le (P C : ℝ) [hP : Fact (0 < P)]
    {L : ℝ} {u v : ℝ → CircleSobolev 2 ℂ} {x_a : ℝ}
    (hu0 : ContinuousWithinAt
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u x)) (Icc 0 L) x_a)
    (hv0 : ContinuousWithinAt
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (v x)) (Icc 0 L) x_a)
    (hsum : ∀ x ∈ Icc 0 L, periodicH2EnergySq P (u x) + periodicH2EnergySq P (v x) ≤
      (periodicH2EnergySq P (u x_a) + periodicH2EnergySq P (v x_a)) * Real.exp (C * |x - x_a|)) :
    ContinuousWithinAt u (Icc 0 L) x_a := by
  let E_a : ℝ := periodicH2EnergySq P (u x_a) + periodicH2EnergySq P (v x_a)
  have hcont_rhs : Continuous (fun x : ℝ ↦ E_a * Real.exp (C * |x - x_a|)) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have hrhs_at : E_a * Real.exp (C * |x_a - x_a|) = E_a := by simp
  have hbd : ∃ M, ∀ᶠ x in 𝓝[Icc 0 L] x_a, periodicH2EnergySq P (u x) ≤ M := by
    have hc : ContinuousWithinAt (fun x ↦ E_a * Real.exp (C * |x - x_a|)) (Icc 0 L) x_a :=
      hcont_rhs.continuousWithinAt
    rw [ContinuousWithinAt, hrhs_at] at hc
    refine ⟨E_a + 1, (eventually_mem_nhdsWithin.and
      (hc.eventually (Iio_mem_nhds (lt_add_one E_a)))).mono fun x ⟨hx, hlt⟩ ↦ ?_⟩
    have htot := hsum x hx; dsimp only [E_a] at hlt
    linarith [periodicH2EnergySq_nonneg P (v x)]
  refine tendsto_h2_of_tendsto_h0_and_limsup_energy_le P hbd hu0 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨S, hS⟩ := ((hasSum_periodicH2EnergySq_modes P (v x_a)).eventually
    (Ioi_mem_nhds (sub_lt_self (periodicH2EnergySq P (v x_a)) hε3))).exists
  change periodicH2EnergySq P (v x_a) - ε / 3 <
    ∑ k ∈ S, h2ModeWeight P k * ‖(v x_a).coeff k‖ ^ 2 at hS
  have hcoeff_v : ∀ k : ℤ,
      Tendsto (fun x ↦ (v x).coeff k) (𝓝[Icc 0 L] x_a) (𝓝 ((v x_a).coeff k)) := fun k ↦ by
    have ht := ((CircleSobolev.coeffCLM (s := 0) (E := ℂ) k).continuous.tendsto _).comp hv0
    simpa only [Function.comp_def, CircleSobolev.coeffCLM_apply,
      CircleSobolev.coeff_inclusion] using ht
  have hfin_tend : Tendsto (fun x ↦ ∑ k ∈ S, h2ModeWeight P k * ‖(v x).coeff k‖ ^ 2)
      (𝓝[Icc 0 L] x_a) (𝓝 (∑ k ∈ S, h2ModeWeight P k * ‖(v x_a).coeff k‖ ^ 2)) :=
    tendsto_finsetSum S fun k _ ↦ (((hcoeff_v k).norm.pow 2).const_mul (h2ModeWeight P k))
  have hev_v := hfin_tend.eventually (Ioi_mem_nhds (sub_lt_self _ hε3))
  have hc_rhs : ContinuousWithinAt (fun x ↦ E_a * Real.exp (C * |x - x_a|)) (Icc 0 L) x_a :=
    hcont_rhs.continuousWithinAt
  rw [ContinuousWithinAt, hrhs_at] at hc_rhs
  have hev_rhs := hc_rhs.eventually (Iio_mem_nhds (lt_add_of_pos_right E_a hε3))
  refine (eventually_mem_nhdsWithin.and (hev_v.and hev_rhs)).mono fun x ⟨hx, hv_gt, hrhs_lt⟩ ↦ ?_
  have hv_le : ∑ k ∈ S, h2ModeWeight P k * ‖(v x).coeff k‖ ^ 2 ≤ periodicH2EnergySq P (v x) :=
    sum_le_hasSum S (fun k _ ↦ mul_nonneg (h2ModeWeight_nonneg hP.out k) (sq_nonneg _))
      (hasSum_periodicH2EnergySq_modes P (v x))
  have htot := hsum x hx; dsimp only [E_a] at hrhs_lt; linarith

private theorem continuousOn_h2_pair_of_reanchored_energy (P C : ℝ) [Fact (0 < P)] {L : ℝ}
    {u₁ u₂ : ℝ → CircleSobolev 2 ℂ}
    (hu₁_0 : ContinuousOn
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₁ x)) (Icc 0 L))
    (hu₂_0 : ContinuousOn
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ x)) (Icc 0 L))
    (hreanchor : ∀ x_a ∈ Icc 0 L, ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤
        (periodicH2EnergySq P (u₁ x_a) + periodicH2EnergySq P (u₂ x_a)) *
          Real.exp (C * |x - x_a|)) :
    ContinuousOn u₁ (Icc 0 L) ∧ ContinuousOn u₂ (Icc 0 L) := by
  refine ⟨fun x_a hx_a ↦
      continuousWithinAt_h2_pair_of_sum_energy_le P C (hu₁_0 x_a hx_a) (hu₂_0 x_a hx_a)
        (hreanchor x_a hx_a),
    fun x_a hx_a ↦
      continuousWithinAt_h2_pair_of_sum_energy_le P C (hu₂_0 x_a hx_a) (hu₁_0 x_a hx_a)
        fun x hx ↦ ?_⟩
  rw [add_comm (periodicH2EnergySq P (u₂ x)), add_comm (periodicH2EnergySq P (u₂ x_a))]
  exact hreanchor x_a hx_a x hx

end StrongH2Continuity

/-! ### 3. $C^1([0, L]; H^1(0, P))$ Regularity via Holomorphic Nemytskii & Bochner FTC -/

section SpatialC1RegularityInH1

private local instance instFactOneHalfLtOne : Fact ((1 : ℝ) / 2 < 1) := ⟨by norm_num⟩

private theorem realToContinuousMap_mul_of_isRealValued (P : ℝ) [Fact (0 < P)] {s : ℝ}
    [hs : Fact (1 / 2 < s)] {a b : CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) (t : ℝ) :
    realToContinuousMap P hs.out (a * b) t =
      realToContinuousMap P hs.out a t * realToContinuousMap P hs.out b t := by
  rw [realToContinuousMap_def, CircleSobolev.toContinuousMap_mul, ContinuousMap.mul_apply,
    toContinuousMap_eq_ofReal_realToContinuousMap P hs.out ha t,
    toContinuousMap_eq_ofReal_realToContinuousMap P hs.out hb t,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem isRealValued_and_rep_nemytskii_inv (P : ℝ) [Fact (0 < P)] {s : ℝ}
    [hs : Fact (1 / 2 < s)] {u : CircleSobolev s ℂ}
    (hu : IsRealValued u) (hpos : ∀ t : ℝ, 0 < realToContinuousMap P hs.out u t) :
    (∀ y : AddCircle P, CircleSobolev.toContinuousMap P hs.out u y ∈ ({0}ᶜ : Set ℂ)) ∧
      IsRealValued (CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) u) ∧
      (∀ t : ℝ, realToContinuousMap P hs.out (CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) u) t =
        1 / realToContinuousMap P hs.out u t) := by
  have hmem : ∀ y : AddCircle P,
      CircleSobolev.toContinuousMap P hs.out u y ∈ ({0}ᶜ : Set ℂ) := fun y ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [Set.mem_compl_singleton_iff, toContinuousMap_eq_ofReal_realToContinuousMap P hs.out hu t]
    exact Complex.ofReal_ne_zero.mpr (hpos t).ne'
  have hU_open : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hinv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) :=
    fun z hz ↦ (differentiableAt_inv_iff.mpr (Set.mem_compl_singleton_iff.mp hz)
      |>.differentiableWithinAt)
  let w : CircleSobolev s ℂ := CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) u
  have hval : ∀ t : ℝ, CircleSobolev.toContinuousMap P hs.out w (t : AddCircle P) =
      (((realToContinuousMap P hs.out u t)⁻¹ : ℝ) : ℂ) := fun t ↦ by
    rw [CircleSobolev.toContinuousMap_nemytskii P hU_open hinv_diff hmem (t : AddCircle P),
      toContinuousMap_eq_ofReal_realToContinuousMap P hs.out hu t, ← Complex.ofReal_inv]
  refine ⟨hmem, ?_, fun t ↦ ?_⟩
  · have him : ∀ y : AddCircle P, (CircleSobolev.toContinuousMap P hs.out w y).im = 0 :=
      fun y ↦ by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [hval t, Complex.ofReal_im]
    have h0 := isRealValued_ofContinuousMap P (CircleSobolev.toContinuousMap P hs.out w) him
    have hinc := CircleSobolev.ofContinuousMap_toContinuousMap P hs.out w
    intro n; have hn := h0 n; rw [hinc] at hn
    simpa only [CircleSobolev.coeff_inclusion] using hn
  · rw [realToContinuousMap_def, hval t, Complex.ofReal_re]; exact (one_div _).symm

private theorem hasDerivWithinAt_slice_x_fullStrip {L : ℝ} {f : ℝ × ℝ → ℝ} {t₀ x₀ : ℝ}
    (hf : DifferentiableWithinAt ℝ f (fullStripDomain L) (t₀, x₀)) :
    HasDerivWithinAt (fun x ↦ f (t₀, x)) (partialX (fullStripDomain L) f (t₀, x₀))
      (Icc 0 L) x₀ := by
  have hinj : MapsTo (fun x : ℝ ↦ (t₀, x)) (Icc 0 L) (fullStripDomain L) :=
    fun x hx ↦ ⟨trivial, hx⟩
  have hγ : HasDerivWithinAt (fun x : ℝ ↦ (t₀, x)) (0, 1) (Icc 0 L) x₀ :=
    (hasDerivAt_const x₀ t₀).hasDerivWithinAt.prodMk (hasDerivAt_id x₀).hasDerivWithinAt
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt x₀ hγ hinj

/-- Bochner FTC criterion for `C^1([0, L]; CircleSobolev 1 ℂ)` regularity: if `R_H1` is continuous
on `[0, L]`, real-valued, and matches `partialX F` pointwise on `ℝ × [0, L]`, then `u_H1` equals
`u_H1 x₀ + ∫ ξ in x₀..x, R_H1 ξ` on `[0, L]` and hence is `ContDiffOn ℝ 1` on `[0, L]`. -/
private theorem contDiffOn_h1_of_bochner_rhs (P : ℝ) [Fact (0 < P)] {L x₀ : ℝ}
    (hL : 0 < L) (hx₀ : x₀ ∈ Icc 0 L) {u_H1 R_H1 : ℝ → CircleSobolev 1 ℂ} {F : ℝ × ℝ → ℝ}
    (hu_real : ∀ x ∈ Icc 0 L, IsRealValued (u_H1 x))
    (hR_real : ∀ x ∈ Icc 0 L, IsRealValued (R_H1 x))
    (hR_cont : ContinuousOn R_H1 (Icc 0 L))
    (hF_cd : ContDiffOn ℝ 1 F (fullStripDomain L))
    (hF_rep : ∀ t : ℝ, ∀ x ∈ Icc 0 L,
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (u_H1 x) t = F (t, x))
    (hF_px : ∀ t : ℝ, ∀ x ∈ Icc 0 L,
      partialX (fullStripDomain L) F (t, x) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (R_H1 x) t) :
    ContDiffOn ℝ 1 u_H1 (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, HasDerivWithinAt u_H1 (R_H1 x) (Icc 0 L) x) ∧
      (∀ t : ℝ, ∀ x ∈ Icc 0 L,
        partialX (fullStripDomain L) F (t, x) =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (R_H1 x) t) := by
  let hs1_lt : (1 : ℝ) / 2 < 1 := by norm_num
  have hboc : ∀ x ∈ Icc 0 L, u_H1 x - u_H1 x₀ = ∫ ξ in x₀..x, R_H1 ξ := fun x hx ↦ by
    have hsub_u : uIcc x₀ x ⊆ Icc 0 L := uIcc_subset_Icc hx₀ hx
    have hR_int : IntervalIntegrable R_H1 volume x₀ x := (hR_cont.mono hsub_u).intervalIntegrable
    refine CircleSobolev.toContinuousMap_injective P hs1_lt (ContinuousMap.ext fun y ↦ ?_)
    let ev : CircleSobolev 1 ℂ →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ y).comp (CircleSobolev.toContinuousMap P hs1_lt)
    have hcomm : CircleSobolev.toContinuousMap P hs1_lt (∫ ξ in x₀..x, R_H1 ξ) y =
        ∫ ξ in x₀..x, ev (R_H1 ξ) := (ev.intervalIntegral_comp_comm hR_int).symm
    rw [hcomm, map_sub, ContinuousMap.sub_apply]
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [toContinuousMap_eq_ofReal_realToContinuousMap P hs1_lt (hu_real x hx) t,
      toContinuousMap_eq_ofReal_realToContinuousMap P hs1_lt (hu_real x₀ hx₀) t,
      hF_rep t x hx, hF_rep t x₀ hx₀, ← Complex.ofReal_sub]
    have hint_eq : (∫ ξ in x₀..x, ev (R_H1 ξ)) =
        ∫ ξ in x₀..x, (realToContinuousMap P hs1_lt (R_H1 ξ) t : ℂ) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        dsimp only [ev, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
        exact toContinuousMap_eq_ofReal_realToContinuousMap P hs1_lt (hR_real ξ (hsub_u hξ)) t
    rw [hint_eq, intervalIntegral.integral_ofReal]
    have hd_slice : ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (fun z ↦ F (t, z))
        (realToContinuousMap P hs1_lt (R_H1 ξ) t) (Icc 0 L) ξ := fun ξ hξ ↦ by
      rw [← hF_px t ξ hξ]
      exact hasDerivWithinAt_slice_x_fullStrip
        (hF_cd.differentiableOn one_ne_zero (t, ξ) ⟨trivial, hξ⟩)
    have hev_re_c : Continuous (fun w : CircleSobolev 1 ℂ ↦ realToContinuousMap P hs1_lt w t) :=
      Complex.continuous_re.comp ((ContinuousMap.evalCLM ℂ (t : AddCircle P)).continuous.comp
        (CircleSobolev.toContinuousMap P hs1_lt).continuous)
    have hR_re_c : ContinuousOn (fun ξ ↦ realToContinuousMap P hs1_lt (R_H1 ξ) t) (uIcc x₀ x) :=
      hev_re_c.comp_continuousOn (hR_cont.mono hsub_u)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun ξ hξ ↦ (hd_slice ξ (hsub_u hξ)).continuousWithinAt.mono hsub_u)
      (fun ξ hξ ↦ (hd_slice ξ (hsub_u (Ioo_subset_Icc_self hξ))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨(hsub_u (Ioo_subset_Icc_self hξ)).1,
          lt_of_lt_of_le hξ.2 (max_le hx₀.2 hx.2)⟩))
      hR_re_c.intervalIntegrable]
  let R_ext : ℝ → CircleSobolev 1 ℂ := fun ξ ↦ R_H1 (projIcc 0 L hL.le ξ : ℝ)
  have hR_ext_cont : Continuous R_ext :=
    hR_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun ξ ↦ (projIcc 0 L hL.le ξ).2
  let G : ℝ → CircleSobolev 1 ℂ := fun x ↦ u_H1 x₀ + ∫ ξ in x₀..x, R_ext ξ
  have hdG : ∀ x : ℝ, HasDerivAt G (R_ext x) x :=
    fun x ↦ ((hR_ext_cont.integral_hasStrictDerivAt x₀ x).hasDerivAt).const_add (u_H1 x₀)
  have hG_cd : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hdG x).differentiableAt, ?_⟩
    rw [show deriv G = R_ext from funext fun x ↦ (hdG x).deriv]; exact hR_ext_cont
  have hG_eq : ∀ x ∈ Icc 0 L, G x = u_H1 x := fun x hx ↦ by
    have hsub_u : uIcc x₀ x ⊆ Icc 0 L := uIcc_subset_Icc hx₀ hx
    have hint_ext : (∫ ξ in x₀..x, R_H1 ξ) = ∫ ξ in x₀..x, R_ext ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        dsimp only [R_ext]; rw [congrArg Subtype.val (projIcc_of_mem hL.le (hsub_u hξ))]
    dsimp only [G]; rw [← hint_ext, ← hboc x hx]; abel
  refine ⟨hG_cd.contDiffOn.congr fun x hx ↦ (hG_eq x hx).symm, fun x hx ↦ ?_, hF_px⟩
  have hRx : R_ext x = R_H1 x := by
    dsimp only [R_ext]; rw [congrArg Subtype.val (projIcc_of_mem hL.le hx)]
  rw [← hRx]
  exact (hdG x).hasDerivWithinAt.congr (fun y hy ↦ (hG_eq y hy).symm) (hG_eq x hx).symm

/-- Pointwise evaluation of the `CircleSobolev 1 ℂ` right-hand side `(-1) • (invLam * du) +
(halfαSob * invLam) * (u₁_H1 + u₂_H1)` against a scalar spatial-evolution equation. -/
private theorem rep_h1_rhs_eq_of_scalar_pde (P : ℝ) [Fact (0 < P)]
    {halfαSob lamSob : CircleSobolev 1 ℂ} {u u₁ u₂ : CircleSobolev 2 ℂ}
    {px αt lamVal : ℝ} {t : ℝ}
    (hhalfα_real : IsRealValued halfαSob)
    (hhalfα_eq : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) halfαSob t =
      αt * (1 / 2 : ℝ))
    (hlam_real : IsRealValued lamSob)
    (hlam_pos : ∀ τ : ℝ, 0 < realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) lamSob τ)
    (hlam_eq : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) lamSob t = lamVal)
    (hu_real : IsRealValued u) (hu₁_real : IsRealValued u₁) (hu₂_real : IsRealValued u₂)
    (hpde : px + (1 / lamVal) *
        deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u) t =
      (αt / (2 * lamVal)) * (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u₁ t +
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u₂ t)) :
    px = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      ((-1 : ℝ) • (CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) lamSob *
          CircleSobolev.derivative P (s := 1) (by norm_num) u) +
        (halfαSob * CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) lamSob) *
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₁ +
            CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂)) t := by
  obtain ⟨_, hinv_r, hinv_eq⟩ := isRealValued_and_rep_nemytskii_inv P hlam_real hlam_pos
  have hdu_r : IsRealValued (CircleSobolev.derivative P (s := 1) (by norm_num) u) :=
    isRealValued_derivative P (s := 1) (by norm_num) hu_real
  have hu₁_r1 : IsRealValued (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₁) :=
    isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) hu₁_real
  have hu₂_r1 : IsRealValued (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u₂) :=
    isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) hu₂_real
  have hdu_eq : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative P (s := 1) (by norm_num) u) t =
      deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) u) t :=
    (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) u t).deriv.symm
  rw [realToContinuousMap_add, realToContinuousMap_smul,
    realToContinuousMap_mul_of_isRealValued P hinv_r hdu_r t,
    realToContinuousMap_mul_of_isRealValued P (isRealValued_mul 1 hhalfα_real hinv_r)
      (isRealValued_add hu₁_r1 hu₂_r1) t,
    realToContinuousMap_mul_of_isRealValued P hhalfα_real hinv_r t,
    realToContinuousMap_add, hinv_eq t, hlam_eq, hdu_eq, hhalfα_eq,
    realToContinuousMap_inclusion, realToContinuousMap_inclusion]
  rw [div_eq_mul_inv αt, mul_inv, one_div] at hpde
  simp only [one_div]
  linear_combination hpde

/-- Upgrade a `C([0, L]; H^2(0, P))` classical periodic perturbation solution to
`C^1([0, L]; H^1(0, P))` and construct explicit spatial derivative slices `R₁_H1, R₂_H1`
in `CircleSobolev 1 ℂ`. -/
private theorem contDiffOn_h1_pair_of_periodic_solution {a γ L P ρBar uBar x₀ : ℝ}
    [hP : Fact (0 < P)] (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (hx₀ : x₀ ∈ Icc 0 L) {u₁ u₂ : ℝ → CircleSobolev 2 ℂ}
    {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hreal : ∀ x ∈ Icc 0 L, IsRealValued (u₁ x) ∧ IsRealValued (u₂ x))
    (hu₁_cont : ContinuousOn u₁ (Icc 0 L)) (hu₂_cont : ContinuousOn u₂ (Icc 0 L))
    (hm_eq : ∀ t x, m (t, x) = vec2OfComponents
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t))
    (hm_pde : SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m)
    (hlam : ∀ p ∈ fullStripDomain L,
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)
      (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ p.1 ∧
      (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ p.1)
    {δ_rhs C_rhs C_pair : ℝ} (hC_rhs : 0 < C_rhs)
    (hpair : ∀ (c : ℝ) (f₁ f₂ : ℝ → ℝ),
      ContDiff ℝ 3 f₁ → ContDiff ℝ 3 f₂ →
      Function.Periodic f₁ P → Function.Periodic f₂ P →
      (∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
        f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2)) ≤ δ_rhs ^ 2 →
      let R₁ := pertRhs1 a γ ρBar uBar α f₁ f₂
      let R₂ := pertRhs2 a γ ρBar uBar α f₁ f₂
      (∀ t, (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
        (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t) ∧
      ContDiff ℝ 2 R₁ ∧ ContDiff ℝ 2 R₂ ∧
      Function.Periodic R₁ P ∧ Function.Periodic R₂ P ∧
      |∫ t in c..c + P, (f₁ t * R₁ t + deriv f₁ t * deriv R₁ t +
          iteratedDeriv 2 f₁ t * iteratedDeriv 2 R₁ t +
          f₂ t * R₂ t + deriv f₂ t * deriv R₂ t +
          iteratedDeriv 2 f₂ t * iteratedDeriv 2 R₂ t)| ≤
        (C_pair / 2) * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ∧
      (∫ t in c..c + P, (R₁ t ^ 2 + deriv R₁ t ^ 2 + R₂ t ^ 2 + deriv R₂ t ^ 2)) ≤
        C_rhs * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2)) :
    ∃ u₁' u₂' : ℝ → CircleSobolev 1 ℂ,
      ContDiffOn ℝ 1 (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x))
        (Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x))
        (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, IsRealValued (u₁' x) ∧ IsRealValued (u₂' x)) ∧
      ContinuousOn u₁' (Icc 0 L) ∧ ContinuousOn u₂' (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L,
        HasDerivWithinAt (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ ξ))
          (u₁' x) (Icc 0 L) x ∧
        HasDerivWithinAt (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ ξ))
          (u₂' x) (Icc 0 L) x) ∧
      (∀ t : ℝ, ∀ x ∈ Icc 0 L,
        partialX (fullStripDomain L) m (t, x) 0 =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (u₁' x) t ∧
        partialX (fullStripDomain L) m (t, x) 1 =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (u₂' x) t) ∧
      (∀ x ∈ Icc 0 L,
        periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ (δ_rhs / 2) ^ 2 →
        periodicH1EnergySq P (u₁' x) + periodicH1EnergySq P (u₂' x) ≤
          C_rhs * (periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x))) := by
  let hs1_lt : (1 : ℝ) / 2 < 1 := by norm_num
  let hs2_lt : (1 : ℝ) / 2 < 2 := by norm_num
  let u₁_H1 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x)
  let u₂_H1 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x)
  let du₁ : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.derivative P (s := 1) (by norm_num) (u₁ x)
  let du₂ : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.derivative P (s := 1) (by norm_num) (u₂ x)
  obtain ⟨bg1Sob, hbg1_real, hbg1_eq, -⟩ := periodicH1EnergySq_of_contDiff (P := P)
    ((contDiff_one_bgVelocity hα.continuous uBar).sub contDiff_const)
    (fun t ↦ congrArg (· - _) (bgVelocity_periodic hα uBar t))
  obtain ⟨bg2Sob, hbg2_real, hbg2_eq, -⟩ := periodicH1EnergySq_of_contDiff (P := P)
    ((contDiff_one_bgVelocity hα.continuous uBar).add contDiff_const)
    (fun t ↦ congrArg (· + _) (bgVelocity_periodic hα uBar t))
  obtain ⟨halfαSob, hhalfα_real, hhalfα_eq, -⟩ := periodicH1EnergySq_of_contDiff (P := P)
    ((hα.contDiff.of_le one_le_two).mul contDiff_const : ContDiff ℝ 1 fun t ↦ α t * (1 / 2 : ℝ))
    (fun t ↦ congrArg (· * (1 / 2 : ℝ)) (hα.periodic t))
  let lam1Sob : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ bg1Sob + ((γ + 1) / 2 : ℝ) • u₁_H1 x - ((γ - 3) / 2 : ℝ) • u₂_H1 x
  let lam2Sob : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ bg2Sob + ((3 - γ) / 2 : ℝ) • u₁_H1 x + ((γ + 1) / 2 : ℝ) • u₂_H1 x
  have hu₁_H1_real : ∀ x ∈ Icc 0 L, IsRealValued (u₁_H1 x) :=
    fun x hx ↦ isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (hreal x hx).1
  have hu₂_H1_real : ∀ x ∈ Icc 0 L, IsRealValued (u₂_H1 x) :=
    fun x hx ↦ isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (hreal x hx).2
  have hlam1_real : ∀ x ∈ Icc 0 L, IsRealValued (lam1Sob x) := fun x hx ↦
    isRealValued_sub
      (isRealValued_add hbg1_real (isRealValued_real_smul _ (hu₁_H1_real x hx)))
      (isRealValued_real_smul _ (hu₂_H1_real x hx))
  have hlam2_real : ∀ x ∈ Icc 0 L, IsRealValued (lam2Sob x) := fun x hx ↦
    isRealValued_add
      (isRealValued_add hbg2_real (isRealValued_real_smul _ (hu₁_H1_real x hx)))
      (isRealValued_real_smul _ (hu₂_H1_real x hx))
  have hlam1_rep : ∀ t : ℝ, ∀ x ∈ Icc 0 L,
      realToContinuousMap P hs1_lt (lam1Sob x) t =
        pertLambda1 a γ ρBar uBar α
          (realToContinuousMap P hs2_lt (u₁ x)) (realToContinuousMap P hs2_lt (u₂ x)) t := by
    intro t x _; dsimp only [lam1Sob, u₁_H1, u₂_H1]
    rw [realToContinuousMap_sub, realToContinuousMap_add, realToContinuousMap_smul,
      realToContinuousMap_smul, realToContinuousMap_inclusion, realToContinuousMap_inclusion,
      hbg1_eq t, pertLambda1_eq hγ.ne']
  have hlam2_rep : ∀ t : ℝ, ∀ x ∈ Icc 0 L,
      realToContinuousMap P hs1_lt (lam2Sob x) t =
        pertLambda2 a γ ρBar uBar α
          (realToContinuousMap P hs2_lt (u₁ x)) (realToContinuousMap P hs2_lt (u₂ x)) t := by
    intro t x _; dsimp only [lam2Sob, u₁_H1, u₂_H1]
    rw [realToContinuousMap_add, realToContinuousMap_add, realToContinuousMap_smul,
      realToContinuousMap_smul, realToContinuousMap_inclusion, realToContinuousMap_inclusion,
      hbg2_eq t, pertLambda2_eq hγ.ne']
  have hc_pos : 0 < isenSoundSpeed a γ ρBar := isenSoundSpeed_pos ha (zero_lt_one.trans hγ) hρBar
  have hlam1_pos : ∀ x ∈ Icc 0 L, ∀ t : ℝ, 0 < realToContinuousMap P hs1_lt (lam1Sob x) t := by
    intro x hx t; rw [hlam1_rep t x hx]; linarith [(hlam (t, x) ⟨trivial, hx⟩).1]
  have hlam2_pos : ∀ x ∈ Icc 0 L, ∀ t : ℝ, 0 < realToContinuousMap P hs1_lt (lam2Sob x) t := by
    intro x hx t; rw [hlam2_rep t x hx]; linarith [(hlam (t, x) ⟨trivial, hx⟩).2]
  let invLam1 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) (lam1Sob x)
  let invLam2 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) (lam2Sob x)
  let R₁_H1 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ (-1 : ℝ) • (invLam1 x * du₁ x) + (halfαSob * invLam1 x) * (u₁_H1 x + u₂_H1 x)
  let R₂_H1 : ℝ → CircleSobolev 1 ℂ :=
    fun x ↦ (-1 : ℝ) • (invLam2 x * du₂ x) + (halfαSob * invLam2 x) * (u₁_H1 x + u₂_H1 x)
  have hu₁_H1_c : ContinuousOn u₁_H1 (Icc 0 L) :=
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.comp_continuousOn hu₁_cont
  have hu₂_H1_c : ContinuousOn u₂_H1 (Icc 0 L) :=
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.comp_continuousOn hu₂_cont
  have hdu₁_c : ContinuousOn du₁ (Icc 0 L) :=
    (CircleSobolev.derivative P (s := 1) (by norm_num)).continuous.comp_continuousOn hu₁_cont
  have hdu₂_c : ContinuousOn du₂ (Icc 0 L) :=
    (CircleSobolev.derivative P (s := 1) (by norm_num)).continuous.comp_continuousOn hu₂_cont
  have hlam1_c : ContinuousOn lam1Sob (Icc 0 L) :=
    (continuousOn_const.add (continuousOn_const.smul hu₁_H1_c)).sub
      (continuousOn_const.smul hu₂_H1_c)
  have hlam2_c : ContinuousOn lam2Sob (Icc 0 L) :=
    (continuousOn_const.add (continuousOn_const.smul hu₁_H1_c)).add
      (continuousOn_const.smul hu₂_H1_c)
  have hU_open : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hinv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) ({0}ᶜ : Set ℂ) :=
    fun z hz ↦ (differentiableAt_inv_iff.mpr (Set.mem_compl_singleton_iff.mp hz)
      |>.differentiableWithinAt)
  have hinv1_c : ContinuousOn invLam1 (Icc 0 L) := fun x hx ↦
    ((CircleSobolev.analyticOnNhd_nemytskii P hU_open hinv_diff (lam1Sob x)
        (isRealValued_and_rep_nemytskii_inv P (hlam1_real x hx) (hlam1_pos x hx)).1
      |>.differentiableAt.continuousAt).comp_continuousWithinAt (hlam1_c x hx))
  have hinv2_c : ContinuousOn invLam2 (Icc 0 L) := fun x hx ↦
    ((CircleSobolev.analyticOnNhd_nemytskii P hU_open hinv_diff (lam2Sob x)
        (isRealValued_and_rep_nemytskii_inv P (hlam2_real x hx) (hlam2_pos x hx)).1
      |>.differentiableAt.continuousAt).comp_continuousWithinAt (hlam2_c x hx))
  have hR₁_c : ContinuousOn R₁_H1 (Icc 0 L) :=
    (continuousOn_const.smul (hinv1_c.mul hdu₁_c)).add
      ((continuousOn_const.mul hinv1_c).mul (hu₁_H1_c.add hu₂_H1_c))
  have hR₂_c : ContinuousOn R₂_H1 (Icc 0 L) :=
    (continuousOn_const.smul (hinv2_c.mul hdu₂_c)).add
      ((continuousOn_const.mul hinv2_c).mul (hu₁_H1_c.add hu₂_H1_c))
  have hR₁_real : ∀ x ∈ Icc 0 L, IsRealValued (R₁_H1 x) := fun x hx ↦ by
    have hinv_r := (isRealValued_and_rep_nemytskii_inv P (hlam1_real x hx) (hlam1_pos x hx)).2.1
    have hdu_r := isRealValued_derivative P (s := 1) (by norm_num) (hreal x hx).1
    exact isRealValued_add (isRealValued_real_smul _ (isRealValued_mul 1 hinv_r hdu_r))
      (isRealValued_mul 1 (isRealValued_mul 1 hhalfα_real hinv_r)
        (isRealValued_add (hu₁_H1_real x hx) (hu₂_H1_real x hx)))
  have hR₂_real : ∀ x ∈ Icc 0 L, IsRealValued (R₂_H1 x) := fun x hx ↦ by
    have hinv_r := (isRealValued_and_rep_nemytskii_inv P (hlam2_real x hx) (hlam2_pos x hx)).2.1
    have hdu_r := isRealValued_derivative P (s := 1) (by norm_num) (hreal x hx).2
    exact isRealValued_add (isRealValued_real_smul _ (isRealValued_mul 1 hinv_r hdu_r))
      (isRealValued_mul 1 (isRealValued_mul 1 hhalfα_real hinv_r)
        (isRealValued_add (hu₁_H1_real x hx) (hu₂_H1_real x hx)))
  have hF₀_cd : ContDiffOn ℝ 1 (fun q ↦ m q 0) (fullStripDomain L) :=
    contDiffOn_coord_of_euclidean2 hm_pde.1 0
  have hF₁_cd : ContDiffOn ℝ 1 (fun q ↦ m q 1) (fullStripDomain L) :=
    contDiffOn_coord_of_euclidean2 hm_pde.1 1
  have hΩ : UniqueDiffOn ℝ (fullStripDomain L) := uniqueDiffOn_fullStripDomain hL
  have hBoc1 := contDiffOn_h1_of_bochner_rhs P hL hx₀ hu₁_H1_real hR₁_real hR₁_c hF₀_cd
    (fun t x _ ↦ by
      dsimp only [u₁_H1]
      rw [realToContinuousMap_inclusion, hm_eq t x, vec2OfComponents_zero_apply])
    (fun t x hx ↦ by
      have hp : (t, x) ∈ fullStripDomain L := ⟨trivial, hx⟩
      have hm_diff := hm_pde.1.differentiableOn one_ne_zero (t, x) hp
      have hd_t0 := hasDerivAt_slice_t_fullStrip hx (hF₀_cd.differentiableOn one_ne_zero (t, x) hp)
      have hm0_fn : (fun τ ↦ m (τ, x) 0) = realToContinuousMap P hs2_lt (u₁ x) :=
        funext fun τ ↦ by rw [hm_eq τ x, vec2OfComponents_zero_apply]
      have hpt0 : partialT (fullStripDomain L) m (t, x) 0 =
          deriv (realToContinuousMap P hs2_lt (u₁ x)) t := by
        rw [partialT_euclidean2_apply hΩ hp hm_diff 0, ← hd_t0.deriv, hm0_fn]
      have hm0 : m (t, x) 0 = realToContinuousMap P hs2_lt (u₁ x) t := by
        rw [hm_eq t x, vec2OfComponents_zero_apply]
      have hm1 : m (t, x) 1 = realToContinuousMap P hs2_lt (u₂ x) t := by
        rw [hm_eq t x, vec2OfComponents_one_apply]
      have hpde1 := (hm_pde.2.2 (t, x) hp).1
      dsimp only at hpde1
      rw [hm0, hm1, partialX_euclidean2_apply hΩ hp hm_diff 0, hpt0] at hpde1
      exact rep_h1_rhs_eq_of_scalar_pde P hhalfα_real (hhalfα_eq t)
        (hlam1_real x hx) (hlam1_pos x hx) (hlam1_rep t x hx)
        (hreal x hx).1 (hreal x hx).1 (hreal x hx).2 hpde1)
  have hBoc2 := contDiffOn_h1_of_bochner_rhs P hL hx₀ hu₂_H1_real hR₂_real hR₂_c hF₁_cd
    (fun t x _ ↦ by
      dsimp only [u₂_H1]
      rw [realToContinuousMap_inclusion, hm_eq t x, vec2OfComponents_one_apply])
    (fun t x hx ↦ by
      have hp : (t, x) ∈ fullStripDomain L := ⟨trivial, hx⟩
      have hm_diff := hm_pde.1.differentiableOn one_ne_zero (t, x) hp
      have hd_t1 := hasDerivAt_slice_t_fullStrip hx (hF₁_cd.differentiableOn one_ne_zero (t, x) hp)
      have hm1_fn : (fun τ ↦ m (τ, x) 1) = realToContinuousMap P hs2_lt (u₂ x) :=
        funext fun τ ↦ by rw [hm_eq τ x, vec2OfComponents_one_apply]
      have hpt1 : partialT (fullStripDomain L) m (t, x) 1 =
          deriv (realToContinuousMap P hs2_lt (u₂ x)) t := by
        rw [partialT_euclidean2_apply hΩ hp hm_diff 1, ← hd_t1.deriv, hm1_fn]
      have hm0 : m (t, x) 0 = realToContinuousMap P hs2_lt (u₁ x) t := by
        rw [hm_eq t x, vec2OfComponents_zero_apply]
      have hm1 : m (t, x) 1 = realToContinuousMap P hs2_lt (u₂ x) t := by
        rw [hm_eq t x, vec2OfComponents_one_apply]
      have hpde2 := (hm_pde.2.2 (t, x) hp).2
      dsimp only at hpde2
      rw [hm0, hm1, partialX_euclidean2_apply hΩ hp hm_diff 1, hpt1] at hpde2
      exact rep_h1_rhs_eq_of_scalar_pde P hhalfα_real (hhalfα_eq t)
        (hlam2_real x hx) (hlam2_pos x hx) (hlam2_rep t x hx)
        (hreal x hx).2 (hreal x hx).1 (hreal x hx).2 hpde2)
  refine ⟨R₁_H1, R₂_H1, hBoc1.1, hBoc2.1, fun x hx ↦ ⟨hR₁_real x hx, hR₂_real x hx⟩,
    hR₁_c, hR₂_c, fun x hx ↦ ⟨hBoc1.2.1 x hx, hBoc2.2.1 x hx⟩,
    fun t x hx ↦ ⟨by
        rw [partialX_euclidean2_apply hΩ ⟨trivial, hx⟩
          (hm_pde.1.differentiableOn one_ne_zero (t, x) ⟨trivial, hx⟩) 0]
        exact hBoc1.2.2 t x hx,
      by
        rw [partialX_euclidean2_apply hΩ ⟨trivial, hx⟩
          (hm_pde.1.differentiableOn one_ne_zero (t, x) ⟨trivial, hx⟩) 1]
        exact hBoc2.2.2 t x hx⟩,
    fun x hx hE_le ↦ ?_⟩
  have hEn_d : periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ δ_rhs ^ 2 :=
    hE_le.trans (by nlinarith [sq_nonneg δ_rhs])
  let lift4 (w : CircleSobolev 2 ℂ) (N : ℕ) : CircleSobolev 4 ℂ :=
    ⟨fun n ↦ if |n| ≤ (N : ℤ) then w.coeff n else 0,
      (CircleSobolev.memℓp_weight_smul_iff _).2 <|
        summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
          have : ¬ |n| ≤ (N : ℤ) := fun h ↦ hn (Finset.mem_Icc.mpr (abs_le.mp h))
          simp [this]⟩
  have hlift_inc2 : ∀ (w : CircleSobolev 2 ℂ) (N : ℕ),
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (lift4 w N) = projN 2 N w :=
    fun w N ↦ CircleSobolev.ext (funext fun n ↦ by simp [lift4])
  let fN₁ : ℕ → ℝ → ℝ := fun N ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
    (lift4 (u₁ x) N)
  let fN₂ : ℕ → ℝ → ℝ := fun N ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
    (lift4 (u₂ x) N)
  have hfN_rep1 : ∀ N, fN₁ N = realToContinuousMap P hs2_lt (projN 2 N (u₁ x)) := fun N ↦
    funext fun t ↦ by dsimp only [fN₁]; rw [← hlift_inc2 (u₁ x) N, realToContinuousMap_inclusion]
  have hfN_rep2 : ∀ N, fN₂ N = realToContinuousMap P hs2_lt (projN 2 N (u₂ x)) := fun N ↦
    funext fun t ↦ by dsimp only [fN₂]; rw [← hlift_inc2 (u₂ x) N, realToContinuousMap_inclusion]
  have hfN_cd1 : ∀ N, ContDiff ℝ 3 (fN₁ N) := fun N ↦ (contDiff_three_of_four P _).1
  have hfN_cd2 : ∀ N, ContDiff ℝ 3 (fN₂ N) := fun N ↦ (contDiff_three_of_four P _).1
  have hfN_per1 : ∀ N, Function.Periodic (fN₁ N) P := fun N ↦ realToContinuousMap_periodic P _ _
  have hfN_per2 : ∀ N, Function.Periodic (fN₂ N) P := fun N ↦ realToContinuousMap_periodic P _ _
  have hEN_sum : ∀ N, ∫ t in (0 : ℝ)..(0 + P),
      (fN₁ N t ^ 2 + deriv (fN₁ N) t ^ 2 + iteratedDeriv 2 (fN₁ N) t ^ 2 +
        fN₂ N t ^ 2 + deriv (fN₂ N) t ^ 2 + iteratedDeriv 2 (fN₂ N) t ^ 2) =
      periodicH2EnergySq P (projN 2 N (u₁ x)) + periodicH2EnergySq P (projN 2 N (u₂ x)) := by
    intro N
    have hcd1_2 : ContDiff ℝ 2 (fN₁ N) := (hfN_cd1 N).of_le (by norm_num)
    have hcd2_2 : ContDiff ℝ 2 (fN₂ N) := (hfN_cd2 N).of_le (by norm_num)
    have he1 := periodicH2EnergySq_eq_integral P 0 hcd1_2 (isRealValued_projN N (hreal x hx).1)
      (fun t ↦ (congrFun (hfN_rep1 N) t).symm)
    have he2 := periodicH2EnergySq_eq_integral P 0 hcd2_2 (isRealValued_projN N (hreal x hx).2)
      (fun t ↦ (congrFun (hfN_rep2 N) t).symm)
    have hi1 : IntervalIntegrable (fun t ↦ fN₁ N t ^ 2 + deriv (fN₁ N) t ^ 2 +
        iteratedDeriv 2 (fN₁ N) t ^ 2) volume 0 P :=
      (((hcd1_2.continuous.pow 2).add ((hcd1_2.continuous_deriv one_le_two).pow 2)).add
        ((hcd1_2.continuous_iteratedDeriv 2 le_rfl).pow 2)).intervalIntegrable 0 P
    have hi2 : IntervalIntegrable (fun t ↦ fN₂ N t ^ 2 + deriv (fN₂ N) t ^ 2 +
        iteratedDeriv 2 (fN₂ N) t ^ 2) volume 0 P :=
      (((hcd2_2.continuous.pow 2).add ((hcd2_2.continuous_deriv one_le_two).pow 2)).add
        ((hcd2_2.continuous_iteratedDeriv 2 le_rfl).pow 2)).intervalIntegrable 0 P
    rw [he1, he2, zero_add, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hEN_le : ∀ N, ∫ t in (0 : ℝ)..(0 + P),
      (fN₁ N t ^ 2 + deriv (fN₁ N) t ^ 2 + iteratedDeriv 2 (fN₁ N) t ^ 2 +
        fN₂ N t ^ 2 + deriv (fN₂ N) t ^ 2 + iteratedDeriv 2 (fN₂ N) t ^ 2) ≤ δ_rhs ^ 2 := by
    intro N; rw [hEN_sum N]
    exact (add_le_add (periodicH2EnergySq_projN_le P N (u₁ x))
      (periodicH2EnergySq_projN_le P N (u₂ x))).trans hEn_d
  let uN₁_H1 : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (projN 2 N (u₁ x))
  let uN₂_H1 : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (projN 2 N (u₂ x))
  let duN₁ : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.derivative P (s := 1) (by norm_num) (projN 2 N (u₁ x))
  let duN₂ : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.derivative P (s := 1) (by norm_num) (projN 2 N (u₂ x))
  let lam1N : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ bg1Sob + ((γ + 1) / 2 : ℝ) • uN₁_H1 N - ((γ - 3) / 2 : ℝ) • uN₂_H1 N
  let lam2N : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ bg2Sob + ((3 - γ) / 2 : ℝ) • uN₁_H1 N + ((γ + 1) / 2 : ℝ) • uN₂_H1 N
  let invLam1N : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) (lam1N N)
  let invLam2N : ℕ → CircleSobolev 1 ℂ :=
    fun N ↦ CircleSobolev.nemytskii (fun z : ℂ ↦ z⁻¹) (lam2N N)
  let RN₁_H1 : ℕ → CircleSobolev 1 ℂ := fun N ↦
    (-1 : ℝ) • (invLam1N N * duN₁ N) + (halfαSob * invLam1N N) * (uN₁_H1 N + uN₂_H1 N)
  let RN₂_H1 : ℕ → CircleSobolev 1 ℂ := fun N ↦
    (-1 : ℝ) • (invLam2N N * duN₂ N) + (halfαSob * invLam2N N) * (uN₁_H1 N + uN₂_H1 N)
  have hRN_bd : ∀ N, periodicH1EnergySq P (RN₁_H1 N) + periodicH1EnergySq P (RN₂_H1 N) ≤
      C_rhs * (periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x)) := by
    intro N
    have hpr := hpair 0 (fN₁ N) (fN₂ N) (hfN_cd1 N) (hfN_cd2 N) (hfN_per1 N) (hfN_per2 N)
      (hEN_le N)
    have hlam1N_r : IsRealValued (lam1N N) := isRealValued_sub
      (isRealValued_add hbg1_real (isRealValued_real_smul _
        (isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).1))))
      (isRealValued_real_smul _
        (isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).2)))
    have hlam2N_r : IsRealValued (lam2N N) := isRealValued_add
      (isRealValued_add hbg2_real (isRealValued_real_smul _
        (isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).1))))
      (isRealValued_real_smul _
        (isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).2)))
    have hlam1N_rep : ∀ t, realToContinuousMap P hs1_lt (lam1N N) t =
        pertLambda1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t := fun t ↦ by
      dsimp only [lam1N, uN₁_H1, uN₂_H1]
      rw [realToContinuousMap_sub, realToContinuousMap_add, realToContinuousMap_smul,
        realToContinuousMap_smul, realToContinuousMap_inclusion, realToContinuousMap_inclusion,
        hbg1_eq t, ← hfN_rep1 N, ← hfN_rep2 N, pertLambda1_eq hγ.ne']
    have hlam2N_rep : ∀ t, realToContinuousMap P hs1_lt (lam2N N) t =
        pertLambda2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t := fun t ↦ by
      dsimp only [lam2N, uN₁_H1, uN₂_H1]
      rw [realToContinuousMap_add, realToContinuousMap_add, realToContinuousMap_smul,
        realToContinuousMap_smul, realToContinuousMap_inclusion, realToContinuousMap_inclusion,
        hbg2_eq t, ← hfN_rep1 N, ← hfN_rep2 N, pertLambda2_eq hγ.ne']
    have hlam1N_pos : ∀ t, 0 < realToContinuousMap P hs1_lt (lam1N N) t := fun t ↦ by
      rw [hlam1N_rep t]; linarith [(hpr.1 t).1]
    have hlam2N_pos : ∀ t, 0 < realToContinuousMap P hs1_lt (lam2N N) t := fun t ↦ by
      rw [hlam2N_rep t]; linarith [(hpr.1 t).2]
    have hinv1N := isRealValued_and_rep_nemytskii_inv P hlam1N_r hlam1N_pos
    have hinv2N := isRealValued_and_rep_nemytskii_inv P hlam2N_r hlam2N_pos
    have huN1_r : IsRealValued (uN₁_H1 N) :=
      isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).1)
    have huN2_r : IsRealValued (uN₂_H1 N) :=
      isRealValued_inclusion (by norm_num : (1 : ℝ) ≤ 2) (isRealValued_projN N (hreal x hx).2)
    have hRN1_real : IsRealValued (RN₁_H1 N) :=
      isRealValued_add (isRealValued_real_smul _ (isRealValued_mul 1 hinv1N.2.1
        (isRealValued_derivative P (s := 1) (by norm_num) (isRealValued_projN N (hreal x hx).1))))
        (isRealValued_mul 1 (isRealValued_mul 1 hhalfα_real hinv1N.2.1)
          (isRealValued_add huN1_r huN2_r))
    have hRN2_real : IsRealValued (RN₂_H1 N) :=
      isRealValued_add (isRealValued_real_smul _ (isRealValued_mul 1 hinv2N.2.1
        (isRealValued_derivative P (s := 1) (by norm_num) (isRealValued_projN N (hreal x hx).2))))
        (isRealValued_mul 1 (isRealValued_mul 1 hhalfα_real hinv2N.2.1)
          (isRealValued_add huN1_r huN2_r))
    have hRN1_rep : ∀ t, realToContinuousMap P hs1_lt (RN₁_H1 N) t =
        pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t := fun t ↦ by
      have hpde := pertRhs1_def a γ ρBar uBar α (fN₁ N) (fN₂ N) t
      have hsym : pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t = _ :=
        rep_h1_rhs_eq_of_scalar_pde P hhalfα_real (hhalfα_eq t) hlam1N_r hlam1N_pos
          (hlam1N_rep t) (isRealValued_projN N (hreal x hx).1)
          (isRealValued_projN N (hreal x hx).1) (isRealValued_projN N (hreal x hx).2)
          (by
            rw [← hfN_rep1 N, ← hfN_rep2 N]
            rw [div_eq_mul_inv (α t) 2] at hpde
            rw [div_eq_mul_inv (α t), mul_inv, one_div]
            simp only [one_div] at hpde
            linear_combination hpde)
      exact hsym.symm
    have hRN2_rep : ∀ t, realToContinuousMap P hs1_lt (RN₂_H1 N) t =
        pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t := fun t ↦ by
      have hpde := pertRhs2_def a γ ρBar uBar α (fN₁ N) (fN₂ N) t
      have hsym : pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t = _ :=
        rep_h1_rhs_eq_of_scalar_pde P hhalfα_real (hhalfα_eq t) hlam2N_r hlam2N_pos
          (hlam2N_rep t) (isRealValued_projN N (hreal x hx).2)
          (isRealValued_projN N (hreal x hx).1) (isRealValued_projN N (hreal x hx).2)
          (by
            rw [← hfN_rep1 N, ← hfN_rep2 N]
            rw [div_eq_mul_inv (α t) 2] at hpde
            rw [div_eq_mul_inv (α t), mul_inv, one_div]
            simp only [one_div] at hpde
            linear_combination hpde)
      exact hsym.symm
    obtain ⟨w1, hw1_real, hw1_eq, hw1_en⟩ := periodicH1EnergySq_of_contDiff (P := P)
      (hpr.2.1.of_le one_le_two) hpr.2.2.2.1
    obtain ⟨w2, hw2_real, hw2_eq, hw2_en⟩ := periodicH1EnergySq_of_contDiff (P := P)
      (hpr.2.2.1.of_le one_le_two) hpr.2.2.2.2.1
    have h_eq_w1 : RN₁_H1 N = w1 :=
      eq_of_isRealValued_and_realToContinuousMap_eq P hs1_lt hRN1_real hw1_real fun t ↦ by
        rw [hRN1_rep t, hw1_eq t]
    have h_eq_w2 : RN₂_H1 N = w2 :=
      eq_of_isRealValued_and_realToContinuousMap_eq P hs1_lt hRN2_real hw2_real fun t ↦ by
        rw [hRN2_rep t, hw2_eq t]
    rw [h_eq_w1, h_eq_w2]
    have hint_add : ∫ t in (0 : ℝ)..0 + P,
          (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
            deriv (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2 +
            pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
            deriv (pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2) =
        (∫ t in (0 : ℝ)..P,
          (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
            deriv (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2)) +
        (∫ t in (0 : ℝ)..P,
          (pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
            deriv (pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2)) := by
      have hi1 : IntervalIntegrable (fun t ↦ pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
          deriv (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2) volume 0 P :=
        ((hpr.2.1.continuous.pow 2).add
          ((hpr.2.1.continuous_deriv one_le_two).pow 2)).intervalIntegrable 0 P
      have hi2 : IntervalIntegrable (fun t ↦ pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
          deriv (pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2) volume 0 P :=
        ((hpr.2.2.1.continuous.pow 2).add
          ((hpr.2.2.1.continuous_deriv one_le_two).pow 2)).intervalIntegrable 0 P
      rw [zero_add, ← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    calc periodicH1EnergySq P w1 + periodicH1EnergySq P w2
        = ∫ t in (0 : ℝ)..0 + P,
            (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
              deriv (pertRhs1 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2 +
              pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N) t ^ 2 +
              deriv (pertRhs2 a γ ρBar uBar α (fN₁ N) (fN₂ N)) t ^ 2) := by
          rw [hw1_en, hw2_en, ← hint_add]
      _ ≤ C_rhs * ∫ t in (0 : ℝ)..0 + P,
            (fN₁ N t ^ 2 + deriv (fN₁ N) t ^ 2 + iteratedDeriv 2 (fN₁ N) t ^ 2 +
              fN₂ N t ^ 2 + deriv (fN₂ N) t ^ 2 + iteratedDeriv 2 (fN₂ N) t ^ 2) := hpr.2.2.2.2.2.2
      _ = C_rhs * (periodicH2EnergySq P (projN 2 N (u₁ x)) +
            periodicH2EnergySq P (projN 2 N (u₂ x))) := by rw [hEN_sum N]
      _ ≤ C_rhs * (periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x)) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (periodicH2EnergySq_projN_le P N (u₁ x))
              (periodicH2EnergySq_projN_le P N (u₂ x)))
            hC_rhs.le
  have hproj_inc1 : Tendsto uN₁_H1 atTop (𝓝 (u₁_H1 x)) :=
    ((CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.tendsto _).comp
      (tendsto_projN 2 (u₁ x))
  have hproj_inc2 : Tendsto uN₂_H1 atTop (𝓝 (u₂_H1 x)) :=
    ((CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.tendsto _).comp
      (tendsto_projN 2 (u₂ x))
  have hproj_du1 : Tendsto duN₁ atTop (𝓝 (du₁ x)) :=
    ((CircleSobolev.derivative P (s := 1) (by norm_num)).continuous.tendsto _).comp
      (tendsto_projN 2 (u₁ x))
  have hproj_du2 : Tendsto duN₂ atTop (𝓝 (du₂ x)) :=
    ((CircleSobolev.derivative P (s := 1) (by norm_num)).continuous.tendsto _).comp
      (tendsto_projN 2 (u₂ x))
  have hlam1_lim : Tendsto lam1N atTop (𝓝 (lam1Sob x)) :=
    ((tendsto_const_nhds.add (hproj_inc1.const_smul ((γ + 1) / 2 : ℝ))).sub
      (hproj_inc2.const_smul ((γ - 3) / 2 : ℝ)))
  have hlam2_lim : Tendsto lam2N atTop (𝓝 (lam2Sob x)) :=
    ((tendsto_const_nhds.add (hproj_inc1.const_smul ((3 - γ) / 2 : ℝ))).add
      (hproj_inc2.const_smul ((γ + 1) / 2 : ℝ)))
  have hinv1_lim : Tendsto invLam1N atTop (𝓝 (invLam1 x)) :=
    ((CircleSobolev.analyticOnNhd_nemytskii P hU_open hinv_diff (lam1Sob x)
      (isRealValued_and_rep_nemytskii_inv P (hlam1_real x hx) (hlam1_pos x hx)).1
      |>.differentiableAt.continuousAt).tendsto).comp hlam1_lim
  have hinv2_lim : Tendsto invLam2N atTop (𝓝 (invLam2 x)) :=
    ((CircleSobolev.analyticOnNhd_nemytskii P hU_open hinv_diff (lam2Sob x)
      (isRealValued_and_rep_nemytskii_inv P (hlam2_real x hx) (hlam2_pos x hx)).1
      |>.differentiableAt.continuousAt).tendsto).comp hlam2_lim
  have hRN1_lim : Tendsto RN₁_H1 atTop (𝓝 (R₁_H1 x)) :=
    (((hinv1_lim.mul hproj_du1).const_smul (-1 : ℝ)).add
      ((tendsto_const_nhds.mul hinv1_lim).mul (hproj_inc1.add hproj_inc2)))
  have hRN2_lim : Tendsto RN₂_H1 atTop (𝓝 (R₂_H1 x)) :=
    (((hinv2_lim.mul hproj_du2).const_smul (-1 : ℝ)).add
      ((tendsto_const_nhds.mul hinv2_lim).mul (hproj_inc1.add hproj_inc2)))
  have hEn_cont : Continuous (fun w : CircleSobolev 1 ℂ ↦ periodicH1EnergySq P w) := by
    have h0 : Continuous fun w : CircleSobolev 1 ℂ ↦
        ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ ^ 2 :=
      ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.norm).pow 2
    have h1 : Continuous fun w : CircleSobolev 1 ℂ ↦
        ‖CircleSobolev.derivative P (s := 0) (by norm_num) w‖ ^ 2 :=
      ((CircleSobolev.derivative P (s := 0) (by norm_num)).continuous.norm).pow 2
    have hmul : Continuous fun w : CircleSobolev 1 ℂ ↦
        P * (‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w‖ ^ 2 +
          ‖CircleSobolev.derivative P (s := 0) (by norm_num) w‖ ^ 2) :=
      continuous_const.mul (h0.add h1)
    simpa only [periodicH1EnergySq_def] using hmul
  have hEn_lim : Tendsto (fun N ↦ periodicH1EnergySq P (RN₁_H1 N) +
        periodicH1EnergySq P (RN₂_H1 N)) atTop
      (𝓝 (periodicH1EnergySq P (R₁_H1 x) + periodicH1EnergySq P (R₂_H1 x))) :=
    (hEn_cont.continuousAt.tendsto.comp hRN1_lim).add
      (hEn_cont.continuousAt.tendsto.comp hRN2_lim)
  exact le_of_tendsto hEn_lim (Eventually.of_forall hRN_bd)

end SpatialC1RegularityInH1

/-! ### 4. Spatial Well-Posedness of the Periodic Perturbation Cauchy Problem -/

section Theorem41

/-- For any supersonic background state $(\underline{\rho}, \underline{u})$ with
$\underline{u} > \underline{c}$ and any $P$-periodic admissible forcing $\alpha$, there exist
$\varepsilon > 0$ and $C_0 > 0$ such that for every spatial slice $x_0 \in [0, L]$ and every
real-valued initial pair $(a_{0,1}, a_{0,2}) \in H^2(0, P)^2$ with
$\|a_{0,1}\|_{H^2(0, P)}^2 + \|a_{0,2}\|_{H^2(0, P)}^2 \le \varepsilon^2$, there exists a unique
$P$-periodic $C^1$ classical perturbation solution $m$ on $\mathbb{R} \times [0, L]$ matching
$(a_{0,1}, a_{0,2})$ at $x_0$, with spatial slices
$u_1, u_2 \in C([0, L]; H^2(0, P)) \cap C^1([0, L]; H^1(0, P))$, spatial derivative slices
$(u_1', u_2') \in C([0, L]; H^1(0, P)^2)$, linear squared $H^2(0, P)$ and $H^1(0, P)$
energy control, and uniform supersonic lower bounds on $\lambda_1, \lambda_2$. -/
theorem theorem4_1_periodic_cauchy {a γ L P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ ε > 0, ∃ C₀ > 0,
      ∀ {x₀ : ℝ}, x₀ ∈ Icc 0 L →
      ∀ {a₀₁ a₀₂ : CircleSobolev 2 ℂ}, IsRealValued a₀₁ → IsRealValued a₀₂ →
        periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂ ≤ ε ^ 2 →
        ∃ (u₁ u₂ : ℝ → CircleSobolev 2 ℂ) (u₁' u₂' : ℝ → CircleSobolev 1 ℂ)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          u₁ x₀ = a₀₁ ∧ u₂ x₀ = a₀₂ ∧
          (∀ x ∈ Icc 0 L, IsRealValued (u₁ x) ∧ IsRealValued (u₂ x)) ∧
          (∀ x ∈ Icc 0 L, IsRealValued (u₁' x) ∧ IsRealValued (u₂' x)) ∧
          ContinuousOn u₁ (Icc 0 L) ∧ ContinuousOn u₂ (Icc 0 L) ∧
          ContinuousOn u₁' (Icc 0 L) ∧ ContinuousOn u₂' (Icc 0 L) ∧
          ContDiffOn ℝ 1
            (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1
            (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt
              (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ ξ))
              (u₁' x) (Icc 0 L) x ∧
            HasDerivWithinAt
              (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ ξ))
              (u₂' x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L, periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤
            C₀ * (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂)) ∧
          (∀ x ∈ Icc 0 L, periodicH1EnergySq P (u₁' x) + periodicH1EnergySq P (u₂' x) ≤
            C₀ * (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂)) ∧
          (∀ t x, m (t, x) = vec2OfComponents
            (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
            (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t)) ∧
          (∀ t : ℝ, ∀ x ∈ Icc 0 L,
            partialX (fullStripDomain L) m (t, x) 0 =
              realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (u₁' x) t ∧
            partialX (fullStripDomain L) m (t, x) 1 =
              realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (u₂' x) t) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m ∧
          (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) P) ∧
          (∀ p ∈ fullStripDomain L,
            let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)
            let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ p.1 ∧
            (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ p.1) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m' →
            (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m' (t, x)) P) →
            (∀ t : ℝ, m' (t, x₀) = m (t, x₀)) →
            ∀ p ∈ fullStripDomain L, m' p = m p) := by
  obtain ⟨δ, hδ, C, hC, _, _, hex⟩ :=
    exists_periodic_perturbation_from_slice ha hγ hL hρBar huBar hsnc hα
  obtain ⟨δ_rhs, hδ_rhs, C_pair, -, C_rhs, hC_rhs, hpair⟩ :=
    exists_periodicH2_rhs_pairing_le ha hγ hP.out hρBar huBar hsnc hα
  let δ_min : ℝ := min δ δ_rhs
  have hδ_min : 0 < δ_min := lt_min hδ hδ_rhs
  let ε : ℝ := (δ_min / 2) * Real.exp (-C * L)
  let C_exp : ℝ := Real.exp (C * L)
  let C₀ : ℝ := max C_exp (C_rhs * C_exp)
  have hC₀_pos : 0 < C₀ := lt_max_of_lt_left (Real.exp_pos _)
  have hε_sq : ε ^ 2 * Real.exp (2 * C * L) = (δ_min / 2) ^ 2 := by
    dsimp only [ε]; rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    have hz : ((2 : ℕ) : ℝ) * (-C * L) + 2 * C * L = 0 := by push_cast; ring
    rw [hz, Real.exp_zero, mul_one]
  refine ⟨ε, mul_pos (half_pos hδ_min) (Real.exp_pos _), C₀, hC₀_pos,
    fun {x₀} hx₀ {a₀₁ a₀₂} ha₀₁ ha₀₂ hE₀_le ↦ ?_⟩
  let E₀ : ℝ := periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂
  have hE₀_nn : 0 ≤ E₀ :=
    add_nonneg (periodicH2EnergySq_nonneg P a₀₁) (periodicH2EnergySq_nonneg P a₀₂)
  have hE₀_exp2 : E₀ * Real.exp (2 * C * L) ≤ (δ_min / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_right hE₀_le (Real.exp_pos _).le).trans_eq hε_sq
  have hδ_sq_le : (δ_min / 2) ^ 2 ≤ (δ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two) 2
  have hδ_rhs_sq_le : (δ_min / 2) ^ 2 ≤ (δ_rhs / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two) 2
  have hE₀_exp1 : E₀ * Real.exp (C * L) ≤ (δ / 2) ^ 2 :=
    ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hC.le, hL.le] : C * L ≤ 2 * C * L))
      hE₀_nn).trans hE₀_exp2).trans hδ_sq_le
  obtain ⟨u₁, u₂, m, hu₁_init, hu₂_init, hreal, hE_from_x₀, hm_eq, hm_pde, hlam⟩ :=
    hex hx₀ ha₀₁ ha₀₂ hE₀_exp1
  have hm_per : ∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) P :=
    fun x _ ↦ periodic_vec2_of_realToContinuousMap P hm_eq x
  have henergy_exp : ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ C_exp * E₀ := fun x hx ↦ by
    have habs : |x - x₀| ≤ L :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩
    calc periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x)
        ≤ E₀ * Real.exp (C * |x - x₀|) := hE_from_x₀ x hx
      _ ≤ E₀ * Real.exp (C * L) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hC.le)) hE₀_nn
      _ = C_exp * E₀ := mul_comm _ _
  have henergy : ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ C₀ * E₀ := fun x hx ↦
    (henergy_exp x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE₀_nn)
  have hreanchor : ∀ x_a ∈ Icc 0 L, ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤
        (periodicH2EnergySq P (u₁ x_a) + periodicH2EnergySq P (u₂ x_a)) *
          Real.exp (C * |x - x_a|) := by
    intro x_a hx_a x hx
    have hExa_exp : (periodicH2EnergySq P (u₁ x_a) + periodicH2EnergySq P (u₂ x_a)) *
        Real.exp (C * L) ≤ (δ / 2) ^ 2 := by
      calc (periodicH2EnergySq P (u₁ x_a) + periodicH2EnergySq P (u₂ x_a)) * Real.exp (C * L)
          ≤ (C_exp * E₀) * Real.exp (C * L) :=
            mul_le_mul_of_nonneg_right (henergy_exp x_a hx_a) (Real.exp_pos _).le
        _ = E₀ * Real.exp (2 * C * L) := by
            dsimp only [C_exp]; rw [mul_comm (Real.exp (C * L)) E₀, mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ (δ_min / 2) ^ 2 := hE₀_exp2
        _ ≤ (δ / 2) ^ 2 := hδ_sq_le
    obtain ⟨u₁_a, u₂_a, m_a, hu₁_a_init, hu₂_a_init, hu_a_real, hu_a_energy,
        hm_a_eq, hm_a_pde, -⟩ :=
      hex hx_a (hreal x_a hx_a).1 (hreal x_a hx_a).2 hExa_exp
    have hm_all : ∀ t : ℝ, ∀ z ∈ Icc 0 L, m_a (t, z) = m (t, z) :=
      periodic_perturbation_unique_on_Icc hP.out hL hx_a.1 hx_a.2 hα hm_a_pde hm_pde
        (fun z _ ↦ periodic_vec2_of_realToContinuousMap P hm_a_eq z) hm_per
        fun t ↦ by rw [hm_a_eq t x_a, hm_eq t x_a, hu₁_a_init, hu₂_a_init]
    have hu₁_a_eq : u₁_a x = u₁ x :=
      eq_of_isRealValued_and_realToContinuousMap_eq P (by norm_num : (1 : ℝ) / 2 < 2)
        (hu_a_real x hx).1 (hreal x hx).1 fun t ↦ by
        simpa only [hm_a_eq, hm_eq, vec2OfComponents_zero_apply] using
          congrArg (fun v ↦ v 0) (hm_all t x hx)
    have hu₂_a_eq : u₂_a x = u₂ x :=
      eq_of_isRealValued_and_realToContinuousMap_eq P (by norm_num : (1 : ℝ) / 2 < 2)
        (hu_a_real x hx).2 (hreal x hx).2 fun t ↦ by
        simpa only [hm_a_eq, hm_eq, vec2OfComponents_one_apply] using
          congrArg (fun v ↦ v 1) (hm_all t x hx)
    rw [← hu₁_a_eq, ← hu₂_a_eq]; exact hu_a_energy x hx
  have hu₁_0 : ContinuousOn
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₁ x)) (Icc 0 L) :=
    continuousOn_inclusion_zero_of_strip_rep P (fun x hx ↦ (hreal x hx).1)
      (contDiffOn_coord_of_euclidean2 hm_pde.1 0).continuousOn
      fun t x _ ↦ by rw [hm_eq t x, vec2OfComponents_zero_apply]
  have hu₂_0 : ContinuousOn
      (fun x ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u₂ x)) (Icc 0 L) :=
    continuousOn_inclusion_zero_of_strip_rep P (fun x hx ↦ (hreal x hx).2)
      (contDiffOn_coord_of_euclidean2 hm_pde.1 1).continuousOn
      fun t x _ ↦ by rw [hm_eq t x, vec2OfComponents_one_apply]
  obtain ⟨hu₁_cont, hu₂_cont⟩ :=
    continuousOn_h2_pair_of_reanchored_energy P C hu₁_0 hu₂_0 hreanchor
  obtain ⟨u₁', u₂', hu₁_cd, hu₂_cd, hu'_real, hu₁'_c, hu₂'_c, hu'_der, hpx_eq, hdx_bd⟩ :=
    contDiffOn_h1_pair_of_periodic_solution ha hγ hL hρBar hsnc hα hx₀ hreal
      hu₁_cont hu₂_cont hm_eq hm_pde hlam hC_rhs hpair
  have hdx_energy : ∀ x ∈ Icc 0 L,
      periodicH1EnergySq P (u₁' x) + periodicH1EnergySq P (u₂' x) ≤ C₀ * E₀ := fun x hx ↦ by
    have hEx_le : periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤
        (δ_rhs / 2) ^ 2 := by
      have h1 : C_exp * E₀ ≤ E₀ * Real.exp (2 * C * L) := by
        rw [mul_comm C_exp E₀]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hC.le, hL.le] : C * L ≤ 2 * C * L)) hE₀_nn
      exact (henergy_exp x hx).trans ((h1.trans hE₀_exp2).trans hδ_rhs_sq_le)
    calc periodicH1EnergySq P (u₁' x) + periodicH1EnergySq P (u₂' x)
        ≤ C_rhs * (periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x)) :=
          hdx_bd x hx hEx_le
      _ ≤ C_rhs * (C_exp * E₀) := mul_le_mul_of_nonneg_left (henergy_exp x hx) hC_rhs.le
      _ = (C_rhs * C_exp) * E₀ := (mul_assoc _ _ _).symm
      _ ≤ C₀ * E₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE₀_nn
  refine ⟨u₁, u₂, u₁', u₂', m, hu₁_init, hu₂_init, hreal, hu'_real, hu₁_cont, hu₂_cont,
    hu₁'_c, hu₂'_c, hu₁_cd, hu₂_cd, hu'_der, henergy, hdx_energy, hm_eq, hpx_eq, hm_pde,
    hm_per, hlam, fun {m'} hm' hm'_per hm'_init p hp ↦ ?_⟩
  exact periodic_perturbation_unique_on_Icc hP.out hL hx₀.1 hx₀.2 hα
    hm' hm_pde hm'_per hm_per hm'_init p.1 p.2 hp.2

/-- Specialization of `theorem4_1_periodic_cauchy` to the normalized unit period $P = 1$. -/
theorem theorem4_1_periodic_cauchy_period_one {a γ L ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing 1 α) :
    ∃ ε > 0, ∃ C₀ > 0,
      ∀ {x₀ : ℝ}, x₀ ∈ Icc 0 L →
      ∀ {a₀₁ a₀₂ : CircleSobolev 2 ℂ}, IsRealValued a₀₁ → IsRealValued a₀₂ →
        periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂ ≤ ε ^ 2 →
        ∃ (u₁ u₂ : ℝ → CircleSobolev 2 ℂ) (u₁' u₂' : ℝ → CircleSobolev 1 ℂ)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          u₁ x₀ = a₀₁ ∧ u₂ x₀ = a₀₂ ∧
          (∀ x ∈ Icc 0 L, IsRealValued (u₁ x) ∧ IsRealValued (u₂ x)) ∧
          (∀ x ∈ Icc 0 L, IsRealValued (u₁' x) ∧ IsRealValued (u₂' x)) ∧
          ContinuousOn u₁ (Icc 0 L) ∧ ContinuousOn u₂ (Icc 0 L) ∧
          ContinuousOn u₁' (Icc 0 L) ∧ ContinuousOn u₂' (Icc 0 L) ∧
          ContDiffOn ℝ 1
            (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1
            (fun x ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt
              (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ ξ))
              (u₁' x) (Icc 0 L) x ∧
            HasDerivWithinAt
              (fun ξ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ ξ))
              (u₂' x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L, periodicH2EnergySq 1 (u₁ x) + periodicH2EnergySq 1 (u₂ x) ≤
            C₀ * (periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂)) ∧
          (∀ x ∈ Icc 0 L, periodicH1EnergySq 1 (u₁' x) + periodicH1EnergySq 1 (u₂' x) ≤
            C₀ * (periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂)) ∧
          (∀ t x, m (t, x) = vec2OfComponents
            (realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
            (realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t)) ∧
          (∀ t : ℝ, ∀ x ∈ Icc 0 L,
            partialX (fullStripDomain L) m (t, x) 0 =
              realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) (u₁' x) t ∧
            partialX (fullStripDomain L) m (t, x) 1 =
              realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 1) (u₂' x) t) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m ∧
          (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) 1) ∧
          (∀ p ∈ fullStripDomain L,
            let f₁ := realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)
            let f₂ := realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ p.1 ∧
            (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ p.1) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m' →
            (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m' (t, x)) 1) →
            (∀ t : ℝ, m' (t, x₀) = m (t, x₀)) →
            ∀ p ∈ fullStripDomain L, m' p = m p) :=
  theorem4_1_periodic_cauchy (P := 1) ha hγ hL hρBar huBar hsnc hα

/-- Shifted periodic $H^2(T_0, T_0 + P) \hookrightarrow C^1(\mathbb{R})$ regularity: any
continuous `P`-periodic function (`P > 0`) differentiable at `T₀` agreeing a.e. on `(T₀, T₀ + P)`
with `TauCeti.Wkp ... 2 2` is globally `ContDiff ℝ 1`. -/
private theorem contDiff_one_of_periodic_wkp_two_shifted {P : ℝ} (hP : 0 < P) (T₀ : ℝ)
    (w : TauCeti.Wkp volume (intervalOpens T₀ (T₀ + P)) 2 2) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f P)
    (hf_dT₀ : DifferentiableAt ℝ f T₀)
    (hw : TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))] f) :
    ContDiff ℝ 1 f := by
  have hlt : T₀ < T₀ + P := lt_add_of_pos_right T₀ hP
  obtain ⟨_, hdf_Icc⟩ :=
    contDiffOn_one_of_wkp_two_and_continuousOn_Icc hlt w hf_cont.continuousOn hw
  let w' : TauCeti.Wkp volume ⟨Ioo T₀ (T₀ + P), isOpen_Ioo⟩ 2 2 := w
  let dRep := TauCeti.Wkp.derivIntervalRepresentativeL hlt w'
  have hdT0_eq : dRep ⟨T₀, left_mem_Icc.2 hlt.le⟩ = deriv f T₀ :=
    (uniqueDiffOn_Icc hlt T₀ ⟨le_rfl, hlt.le⟩).eq_deriv _
      (hdf_Icc T₀ ⟨le_rfl, hlt.le⟩) hf_dT₀.hasDerivAt.hasDerivWithinAt
  have hdfP : HasDerivAt f (deriv f T₀) (T₀ + P) := by
    have hd_0 : HasDerivAt f (deriv f T₀) ((T₀ + P) - P) := by
      rw [add_sub_cancel_right]; exact hf_dT₀.hasDerivAt
    have hd_in : HasDerivAt (fun t : ℝ ↦ t - P) 1 (T₀ + P) :=
      (hasDerivAt_id (T₀ + P)).sub_const P
    have hshift : HasDerivAt (fun t ↦ f (t - P)) (deriv f T₀) (T₀ + P) := by
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp (h := fun t : ℝ ↦ t - P) (T₀ + P) hd_0 hd_in
    exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simpa using hf_per (t - P))
  have hdP_eq : dRep ⟨T₀ + P, right_mem_Icc.2 hlt.le⟩ = deriv f T₀ :=
    (uniqueDiffOn_Icc hlt (T₀ + P) ⟨hlt.le, le_rfl⟩).eq_deriv _
      (hdf_Icc (T₀ + P) ⟨hlt.le, le_rfl⟩) hdfP.hasDerivWithinAt
  have hderiv_Ioo : ∀ t (ht : t ∈ Ioo T₀ (T₀ + P)),
      HasDerivAt f (dRep ⟨t, Ioo_subset_Icc_self ht⟩) t :=
    fun t ht ↦ (hdf_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hall : ∀ x : ℝ, HasDerivAt f
      (dRep (projIcc T₀ (T₀ + P) hlt.le (x - (Int.floor ((x - T₀) / P) : ℝ) * P))) x :=
    fun x ↦ by
      let k : ℤ := Int.floor ((x - T₀) / P)
      let r : ℝ := x - (k : ℝ) * P
      have hr0 : T₀ ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le ((x - T₀) / P))]
      have hrP : r < T₀ + P := by
        linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((x - T₀) / P))]
      have hr_mem : r ∈ Icc T₀ (T₀ + P) := ⟨hr0, hrP.le⟩
      have hproj : projIcc T₀ (T₀ + P) hlt.le r = ⟨r, hr_mem⟩ := projIcc_of_mem hlt.le hr_mem
      have hshift_eq : ∀ y : ℝ, f y = f (y - (k : ℝ) * P) := fun y ↦ by
        have hy : y = (y - (k : ℝ) * P) + k • P := by simp [zsmul_eq_mul]
        conv_lhs => rw [hy, hf_per.zsmul k]
      have hd_in : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ) * P) 1 x :=
        (hasDerivAt_id x).sub_const ((k : ℝ) * P)
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_gt
      · have hxr : r = T₀ := hr_eq.symm
        have hd_r : HasDerivAt f (deriv f T₀) (x - (k : ℝ) * P) := by
          change HasDerivAt f (deriv f T₀) r; rw [hxr]; exact hf_dT₀.hasDerivAt
        have hd_x : HasDerivAt (fun y ↦ f (y - (k : ℝ) * P)) (deriv f T₀) x := by
          simpa only [Function.comp_def, mul_one] using
            HasDerivAt.comp (h := fun y : ℝ ↦ y - (k : ℝ) * P) x hd_r hd_in
        have hd_f : HasDerivAt f (deriv f T₀) x :=
          hd_x.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)
        have hrep_r : dRep (projIcc T₀ (T₀ + P) hlt.le r) = deriv f T₀ := by
          rw [hproj]
          have hsub : (⟨r, hr_mem⟩ : Icc T₀ (T₀ + P)) = ⟨T₀, left_mem_Icc.2 hlt.le⟩ :=
            Subtype.ext hxr
          rw [hsub, hdT0_eq]
        rwa [← hrep_r] at hd_f
      · have hd_r : HasDerivAt f (dRep (projIcc T₀ (T₀ + P) hlt.le r)) (x - (k : ℝ) * P) := by
          change HasDerivAt f (dRep (projIcc T₀ (T₀ + P) hlt.le r)) r
          rw [hproj]; exact hderiv_Ioo r ⟨hr_gt, hrP⟩
        have hd_x : HasDerivAt (fun y ↦ f (y - (k : ℝ) * P))
            (dRep (projIcc T₀ (T₀ + P) hlt.le r)) x := by
          simpa only [Function.comp_def, mul_one] using
            HasDerivAt.comp (h := fun y : ℝ ↦ y - (k : ℝ) * P) x hd_r hd_in
        exact hd_x.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hall x).differentiableAt, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := Int.floor ((x - T₀) / P)
  let r : ℝ := x - (k : ℝ) * P
  have hr0 : T₀ ≤ r := by linarith [(le_div_iff₀ hP).mp (Int.floor_le ((x - T₀) / P))]
  have hrP : r < T₀ + P := by
    linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((x - T₀) / P))]
  rcases eq_or_lt_of_le hr0 with hr_eq | hr_gt
  · have hxr : x = T₀ + (k : ℝ) * P := by dsimp only [r] at hr_eq; linarith
    have hderiv_at : deriv f x = deriv f T₀ := by
      rw [(hall x).deriv]
      have hr_mem : r ∈ Icc T₀ (T₀ + P) := ⟨hr0, hrP.le⟩
      change dRep (projIcc T₀ (T₀ + P) hlt.le r) = deriv f T₀
      rw [projIcc_of_mem hlt.le hr_mem,
        show (⟨r, hr_mem⟩ : Icc T₀ (T₀ + P)) = ⟨T₀, left_mem_Icc.2 hlt.le⟩ from
          Subtype.ext hr_eq.symm,
        hdT0_eq]
    rw [ContinuousAt, hderiv_at, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h0_near⟩ := Metric.continuousAt_iff.mp
      (dRep.continuous.continuousAt (x := ⟨T₀, left_mem_Icc.2 hlt.le⟩)) ε hε
    obtain ⟨δ₂, hδ₂, hP_near⟩ := Metric.continuousAt_iff.mp
      (dRep.continuous.continuousAt (x := ⟨T₀ + P, right_mem_Icc.2 hlt.le⟩)) ε hε
    let δ : ℝ := min (P / 2) (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min (half_pos hP) (lt_min hδ₁ hδ₂)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy
    rw [(hall y).deriv]
    rcases le_or_gt x y with hxy | hyx
    · have hy_lt : y - T₀ < (k : ℝ) * P + P := by
        have : y - x < P / 2 := (abs_lt.mp hy).2.trans_le (min_le_left _ _)
        linarith
      have hfl : Int.floor ((y - T₀) / P) = k :=
        Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; linarith,
          by rw [div_lt_iff₀ hP]; linarith⟩
      have hym : y - (k : ℝ) * P ∈ Icc T₀ (T₀ + P) := ⟨by linarith, by linarith⟩
      rw [hfl, projIcc_of_mem hlt.le hym]
      have hd_sub : dist (⟨y - (k : ℝ) * P, hym⟩ : Icc T₀ (T₀ + P))
          ⟨T₀, left_mem_Icc.2 hlt.le⟩ < δ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hym.1)]
        have : y - x < δ₁ := (abs_lt.mp hy).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      simpa [hdT0_eq] using h0_near hd_sub
    · have hy_gt : (k - 1 : ℝ) * P < y - T₀ := by
        have : -(P / 2) < y - x := (neg_le_neg (min_le_left _ _)).trans_lt (abs_lt.mp hy).1
        linarith
      have hfl : Int.floor ((y - T₀) / P) = k - 1 :=
        Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; push_cast; linarith,
          by rw [div_lt_iff₀ hP]; push_cast; linarith⟩
      have hym : y - ((k - 1 : ℤ) : ℝ) * P ∈ Icc T₀ (T₀ + P) :=
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl, projIcc_of_mem hlt.le hym]
      have hd_sub : dist (⟨y - ((k - 1 : ℤ) : ℝ) * P, hym⟩ : Icc T₀ (T₀ + P))
          ⟨T₀ + P, right_mem_Icc.2 hlt.le⟩ < δ₂ := by
        rw [Subtype.dist_eq, Real.dist_eq]; push_cast
        rw [show y - (k - 1) * P - (T₀ + P) = y - x by rw [hxr]; ring]
        exact hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      simpa [hdP_eq] using hP_near hd_sub
  · have hnhds : Ioo (T₀ + (k : ℝ) * P) (T₀ + ((k : ℝ) + 1) * P) ∈ 𝓝 x :=
      Ioo_mem_nhds (by dsimp only [r] at hr_gt; linarith) (by dsimp only [r] at hrP; linarith)
    have hc_loc : ContinuousAt
        (fun y ↦ dRep (projIcc T₀ (T₀ + P) hlt.le (y - (k : ℝ) * P))) x :=
      (dRep.continuous.comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const))).continuousAt
    refine hc_loc.congr ?_
    filter_upwards [hnhds] with y hy
    rw [(hall y).deriv]
    have hfl : Int.floor ((y - T₀) / P) = k :=
      Int.floor_eq_iff.mpr ⟨by rw [le_div_iff₀ hP]; linarith [hy.1],
        by rw [div_lt_iff₀ hP]; linarith [hy.2]⟩
    simp only [hfl]

/-- Unit-period periodic Cauchy theorem stated directly on the interval Sobolev spaces
`TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2` and `TauCeti.W1p` on `[T₀, T₀ + 1]` for any
real `T₀`, deriving global $C^1(\mathbb{R})$ regularity of continuous `1`-periodic boundary data
automatically from the Sobolev hypotheses together with `DifferentiableAt ℝ m₀ T₀` (which encodes
periodic derivative continuity $m_0'(T_0^+) = m_0'(T_0 + 1^-)$ at the interval endpoints). -/
theorem theorem4_1_periodic_cauchy_wkp_period_one {a γ L T₀ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing 1 α) :
    ∃ ε > 0, ∃ C₀ > 0,
      ∀ {x₀ : ℝ}, x₀ ∈ Icc 0 L →
      ∀ (w₀₁ w₀₂ : TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2)
        (m₀ : ℝ → EuclideanSpace ℝ (Fin 2)),
        Continuous m₀ → Function.Periodic m₀ 1 →
        DifferentiableAt ℝ m₀ T₀ →
        (TauCeti.Wkp.value 2 w₀₁ =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))] fun t ↦ m₀ t 0) →
        (TauCeti.Wkp.value 2 w₀₂ =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))] fun t ↦ m₀ t 1) →
        Real.sqrt (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) ≤ ε →
        ∃ (w₁ w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2)
          (dx₁ dx₂ : ℝ → TauCeti.W1p volume (intervalOpens T₀ (T₀ + 1)) 2)
          (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          w₁ x₀ = w₀₁ ∧ w₂ x₀ = w₀₂ ∧
          ContinuousOn w₁ (Icc 0 L) ∧ ContinuousOn w₂ (Icc 0 L) ∧
          ContinuousOn dx₁ (Icc 0 L) ∧ ContinuousOn dx₂ (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (w₁ x)) (Icc 0 L) ∧
          ContDiffOn ℝ 1 (fun x ↦ TauCeti.Wkp.lowerOrder 1 (w₂ x)) (Icc 0 L) ∧
          (∀ x ∈ Icc 0 L,
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (w₁ ξ)) (dx₁ x) (Icc 0 L) x ∧
            HasDerivWithinAt (fun ξ ↦ TauCeti.Wkp.lowerOrder 1 (w₂ ξ)) (dx₂ x) (Icc 0 L) x) ∧
          (∀ x ∈ Icc 0 L,
            Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
              C₀ * Real.sqrt (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2)) ∧
          (∀ x ∈ Icc 0 L,
            (TauCeti.Wkp.value 2 (w₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))] fun t ↦ m (t, x) 0) ∧
            (TauCeti.Wkp.value 2 (w₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))] fun t ↦ m (t, x) 1) ∧
            (TauCeti.W1p.value (dx₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
              fun t ↦ partialX (fullStripDomain L) m (t, x) 0) ∧
            (TauCeti.W1p.value (dx₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
              fun t ↦ partialX (fullStripDomain L) m (t, x) 1)) ∧
          (∀ t : ℝ, m (t, x₀) = m₀ t) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m ∧
          (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m (t, x)) 1) ∧
          (∀ p ∈ fullStripDomain L,
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤
              lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
                (bgRiemannS a γ ρBar uBar α p.1 + m p 1) ∧
            (uBar + isenSoundSpeed a γ ρBar) / 2 ≤
              lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
                (bgRiemannS a γ ρBar uBar α p.1 + m p 1)) ∧
          (∀ {m' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
            SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m' →
            (∀ x ∈ Icc 0 L, Function.Periodic (fun t ↦ m' (t, x)) 1) →
            (∀ t : ℝ, m' (t, x₀) = m (t, x₀)) →
            ∀ p ∈ fullStripDomain L, m' p = m p) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨ε, hε, C_per, hC_per, hper⟩ :=
    theorem4_1_periodic_cauchy_period_one ha hγ hL hρBar huBar hsnc hα
  let C₀ : ℝ := 2 * Real.sqrt C_per
  have hC₀ : 0 < C₀ := mul_pos two_pos (Real.sqrt_pos.mpr hC_per)
  refine ⟨ε, hε, C₀, hC₀, fun {x₀} hx₀ w₀₁ w₀₂ m₀ hm₀_c hm₀_per hm₀_dT₀ hw₀₁ hw₀₂ hnorm ↦ ?_⟩
  let pr (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have hm₀_cd : ∀ i : Fin 2, ContDiff ℝ 1 (fun t ↦ m₀ t i) := fun i ↦
    contDiff_one_of_periodic_wkp_two_shifted zero_lt_one T₀ (if i = 0 then w₀₁ else w₀₂)
      ((pr i).continuous.comp hm₀_c) (fun t ↦ by dsimp only; rw [hm₀_per t])
      ((pr i).differentiableAt.comp T₀ hm₀_dT₀) (by fin_cases i <;> assumption)
  obtain ⟨a₀₁, ha₀₁_real, ha₀₁_eq, -, ha₀₁_en⟩ :=
    wkp2_to_circleSobolevTwo 1 T₀ w₀₁ (hm₀_cd 0) (fun t ↦ by dsimp only; rw [hm₀_per t]) hw₀₁
  obtain ⟨a₀₂, ha₀₂_real, ha₀₂_eq, -, ha₀₂_en⟩ :=
    wkp2_to_circleSobolevTwo 1 T₀ w₀₂ (hm₀_cd 1) (fun t ↦ by dsimp only; rw [hm₀_per t]) hw₀₂
  have hE₀_sq : periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂ = ‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2 := by
    rw [ha₀₁_en, ha₀₂_en]
  have hE₀_le : periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂ ≤ ε ^ 2 := by
    rw [hE₀_sq]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  obtain ⟨u₁, u₂, u₁', u₂', m, hu₁_0, hu₂_0, hreal, -, hu₁_c, hu₂_c, hu₁'_c, hu₂'_c,
      hu₁_cd, hu₂_cd, hu'_der, hu_en, hu'_en, hm_eq, hpx_eq, hm_pde, hm_per, hlam, huniq⟩ :=
    hper hx₀ ha₀₁_real ha₀₂_real hE₀_le
  let L_w2 : CircleSobolev 2 ℂ →L[ℝ] TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2 :=
    circleToWkp2L 1 T₀
  let L_w1 : CircleSobolev 1 ℂ →L[ℝ] TauCeti.W1p volume (intervalOpens T₀ (T₀ + 1)) 2 :=
    circleToW1pL 1 T₀
  let w₁ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2 := fun x ↦ L_w2 (u₁ x)
  let w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2 := fun x ↦ L_w2 (u₂ x)
  let dx₁ : ℝ → TauCeti.W1p volume (intervalOpens T₀ (T₀ + 1)) 2 := fun x ↦ L_w1 (u₁' x)
  let dx₂ : ℝ → TauCeti.W1p volume (intervalOpens T₀ (T₀ + 1)) 2 := fun x ↦ L_w1 (u₂' x)
  have hw₁_low : (fun x ↦ TauCeti.Wkp.lowerOrder 1 (w₁ x)) =
      fun x ↦ L_w1 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₁ x)) :=
    funext fun x ↦ lowerOrder_circleToWkp2L 1 T₀ (u₁ x)
  have hw₂_low : (fun x ↦ TauCeti.Wkp.lowerOrder 1 (w₂ x)) =
      fun x ↦ L_w1 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u₂ x)) :=
    funext fun x ↦ lowerOrder_circleToWkp2L 1 T₀ (u₂ x)
  have hw₁_x₀ : w₁ x₀ = w₀₁ := by
    apply Wkp.ext 2; apply Lp.ext
    filter_upwards [value_circleToWkp2L_ae 1 T₀ (u₁ x₀), hw₀₁] with t h1 h2
    rw [h1, hu₁_0, ha₀₁_eq t, h2]
  have hw₂_x₀ : w₂ x₀ = w₀₂ := by
    apply Wkp.ext 2; apply Lp.ext
    filter_upwards [value_circleToWkp2L_ae 1 T₀ (u₂ x₀), hw₀₂] with t h1 h2
    rw [h1, hu₂_0, ha₀₂_eq t, h2]
  have hbd_sqrt : ∀ x ∈ Icc 0 L,
      Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) + Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
        C₀ * Real.sqrt (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) := fun x hx ↦ by
    have hs1 : Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) ≤
        Real.sqrt C_per * Real.sqrt (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) := by
      rw [← Real.sqrt_mul hC_per.le]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [w₁, w₂, L_w2]
      calc ‖circleToWkp2L 1 T₀ (u₁ x)‖ ^ 2 + ‖circleToWkp2L 1 T₀ (u₂ x)‖ ^ 2
          ≤ periodicH2EnergySq 1 (u₁ x) + periodicH2EnergySq 1 (u₂ x) :=
            add_le_add (exists_circleToWkp2 1 T₀ (u₁ x)).choose_spec.2.2.1
              (exists_circleToWkp2 1 T₀ (u₂ x)).choose_spec.2.2.1
        _ ≤ C_per * (periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂) := hu_en x hx
        _ = C_per * (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) := by rw [hE₀_sq]
    have hs2 : Real.sqrt (‖dx₁ x‖ ^ 2 + ‖dx₂ x‖ ^ 2) ≤
        Real.sqrt C_per * Real.sqrt (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) := by
      rw [← Real.sqrt_mul hC_per.le]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [dx₁, dx₂, L_w1]
      calc ‖circleToW1pL 1 T₀ (u₁' x)‖ ^ 2 + ‖circleToW1pL 1 T₀ (u₂' x)‖ ^ 2
          ≤ periodicH1EnergySq 1 (u₁' x) + periodicH1EnergySq 1 (u₂' x) :=
            add_le_add (exists_circleToW1p 1 T₀ (u₁' x)).choose_spec.2.1
              (exists_circleToW1p 1 T₀ (u₂' x)).choose_spec.2.1
        _ ≤ C_per * (periodicH2EnergySq 1 a₀₁ + periodicH2EnergySq 1 a₀₂) := hu'_en x hx
        _ = C_per * (‖w₀₁‖ ^ 2 + ‖w₀₂‖ ^ 2) := by rw [hE₀_sq]
    dsimp only [C₀]; linarith
  refine ⟨w₁, w₂, dx₁, dx₂, m, hw₁_x₀, hw₂_x₀,
    L_w2.continuous.comp_continuousOn hu₁_c, L_w2.continuous.comp_continuousOn hu₂_c,
    L_w1.continuous.comp_continuousOn hu₁'_c, L_w1.continuous.comp_continuousOn hu₂'_c,
    by rw [hw₁_low]; exact L_w1.contDiff.comp_contDiffOn hu₁_cd,
    by rw [hw₂_low]; exact L_w1.contDiff.comp_contDiffOn hu₂_cd,
    fun x hx ↦ ⟨by rw [hw₁_low]; exact L_w1.hasFDerivAt.comp_hasDerivWithinAt x (hu'_der x hx).1,
      by rw [hw₂_low]; exact L_w1.hasFDerivAt.comp_hasDerivWithinAt x (hu'_der x hx).2⟩,
    hbd_sqrt, fun x hx ↦ ⟨(value_circleToWkp2L_ae 1 T₀ (u₁ x)).trans (Eventually.of_forall
        fun t ↦ by dsimp only; rw [hm_eq t x, vec2OfComponents_zero_apply]),
      (value_circleToWkp2L_ae 1 T₀ (u₂ x)).trans (Eventually.of_forall
        fun t ↦ by dsimp only; rw [hm_eq t x, vec2OfComponents_one_apply]),
      (value_circleToW1pL_ae 1 T₀ (u₁' x)).trans (Eventually.of_forall
        fun t ↦ (hpx_eq t x hx).1.symm),
      (value_circleToW1pL_ae 1 T₀ (u₂' x)).trans (Eventually.of_forall
        fun t ↦ (hpx_eq t x hx).2.symm)⟩,
    fun t ↦ by rw [hm_eq t x₀, hu₁_0, hu₂_0, ha₀₁_eq t, ha₀₂_eq t, vec2OfComponents_eta],
    hm_pde, hm_per, fun ⟨t, x⟩ hp ↦ ?_, huniq⟩
  have hm0 : m (t, x) 0 = realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t := by
    rw [hm_eq t x, vec2OfComponents_zero_apply]
  have hm1 : m (t, x) 1 = realToContinuousMap 1 (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t := by
    rw [hm_eq t x, vec2OfComponents_one_apply]
  have hl := hlam (t, x) hp
  dsimp only at hl ⊢
  rw [pertLambda1_def, pertLambda2_def] at hl
  rw [hm0, hm1]; exact hl

end Theorem41

end Papers.arxiv_2207_09116

end

