module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ComplexSemigroup
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Imaginary-Axis Resolvent Set and 1D Agmon Trace Multiplier Identity

First half of the Gearhart–Prüss–Huang spectral verification for `arXiv:2205.04337v1` (Section 3,
Theorem 2) under standard Lean axioms:

- `trace_sq_le_agmon`: 1D Agmon boundary-trace inequality on `BeamH1 l`.
- `lyapunovG_boundary_term_abs_le`, `exists_phi_h20_of_domain`,
  `lyapunovG_strong_eq2_inner_of_h20`: elliptic `H²` lift for `φ` and strong-form boundary-trace
  multiplier identity eliminating `u_{xx}` via Eq. 1.
- `imag_mem_resolventSet_porousComplexGenerator`: `i ℝ ⊆ ρ(porousComplexGenerator P)` via compact
  resolvent, spectral mapping, Fredholm alternative, and second-spectrum-free uniqueness.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Elementary Young, energy-component, and 1D Agmon trace estimates -/

/-- Weighted scalar Young inequality `a * b ≤ η * a² + (1 / (4 * η)) * b²` for `η > 0`. -/
theorem young_mul_le {a b η : ℝ} (hη : 0 < η) :
    a * b ≤ η * a ^ 2 + (1 / (4 * η)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt η * a - b / (2 * Real.sqrt η)) ^ 2 := sq_nonneg _
  have hrt : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  rw [sub_sq, mul_pow, div_pow, mul_pow, hs] at hsq
  have hex : 2 * (Real.sqrt η * a) * (b / (2 * Real.sqrt η)) = a * b := by
    field_simp [hrt.ne']
  have hdiv : b ^ 2 / (2 ^ 2 * η) = (1 / (4 * η)) * b ^ 2 := by ring
  rw [hex, hdiv] at hsq; linarith

private lemma agmon_rep_sq_bound {l : ℝ} (hl : 0 < l) (g : BeamH1 l) (x₀ : Icc 0 l) :
    TauCeti.W1p.intervalRepresentativeL hl g x₀ ^ 2 ≤
      (1 / l) * ‖TauCeti.W1p.value g‖ ^ 2 +
        2 * ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖ := by
  let G : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hl g (projIcc 0 l hl.le t)
  have hGx₀ : G x₀.1 = TauCeti.W1p.intervalRepresentativeL hl g x₀ := by
    dsimp [G]; rw [projIcc_of_mem hl.le x₀.2]
  have hG_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hl g
  have hG_der := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hl g
  have hG_cont : Continuous G :=
    (TauCeti.W1p.intervalRepresentativeL hl g).continuous.comp continuous_projIcc
  have hval_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl g
  have : IsFiniteMeasure (volume.restrict (beamInterval l : Set ℝ)) :=
    ⟨by change volume.restrict (Ioo 0 l) Set.univ < ⊤; simp [Real.volume_Ioo]⟩
  have hm1 : MemLp (fun t ↦ |G t|) 2 (volume.restrict (beamInterval l : Set ℝ)) :=
    (Lp.memLp (TauCeti.W1p.value g)).abs.ae_eq (by
      filter_upwards [hval_ae] with t ht; simp [ht, G])
  have hm2 : MemLp (fun t ↦ |TauCeti.W1p.gradient g t|) 2
      (volume.restrict (beamInterval l : Set ℝ)) :=
    (Lp.memLp (TauCeti.W1p.gradient g)).abs
  have hcs : ∫ t in (0 : ℝ)..l, |G t| * |TauCeti.W1p.gradient g t| ≤
      ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖ := by
    let lp1 := hm1.toLp (fun t ↦ |G t|)
    let lp2 := hm2.toLp (fun t ↦ |TauCeti.W1p.gradient g t|)
    have h1_norm : ‖lp1‖ = ‖TauCeti.W1p.value g‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq lp1,
        ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value g)]
      refine integral_congr_ae ?_
      filter_upwards [hm1.coeFn_toLp, hval_ae] with t hlt hvt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hlt, sq_abs, hvt]
    have h2_norm : ‖lp2‖ = ‖TauCeti.W1p.gradient g‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq lp2,
        ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient g)]
      refine integral_congr_ae ?_
      filter_upwards [hm2.coeFn_toLp] with t hlt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hlt, sq_abs]
    have hin : ∫ t in (0 : ℝ)..l, |G t| * |TauCeti.W1p.gradient g t| = ⟪lp1, lp2⟫_ℝ := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hl.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with t ht1 ht2
      rw [RCLike.inner_apply, conj_trivial, ht1, ht2, mul_comm]
    rw [hin, ← h1_norm, ← h2_norm]; exact real_inner_le_norm lp1 lp2
  have hpt : ∀ x ∈ Icc 0 l, G x₀.1 ^ 2 ≤ G x ^ 2 +
      2 * ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖ := fun x hx ↦ by
    have hsub : uIcc x₀.1 x ⊆ uIcc 0 l := by
      rw [uIcc_of_le hl.le]; exact uIcc_subset_Icc x₀.2 hx
    have hsub_ioc : uIoc x₀.1 x ⊆ uIoc 0 l := by
      rw [uIoc_of_le hl.le]
      rcases le_total x₀.1 x with hle | hle
      · rw [uIoc_of_le hle]; exact Ioc_subset_Ioc x₀.2.1 hx.2
      · rw [uIoc_of_ge hle]; exact Ioc_subset_Ioc hx.1 x₀.2.2
    have hd_sub : ∀ᵐ t, t ∈ uIoc x₀.1 x → HasDerivAt G (TauCeti.W1p.gradient g t) t := by
      filter_upwards [hG_der] with t ht hmem; exact ht (hsub_ioc hmem)
    have hibp := (hG_ac.mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hG_ac.mono hsub) hd_sub hd_sub
    have hcomm : ∫ t in x₀.1..x, TauCeti.W1p.gradient g t * G t =
        ∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    rw [hcomm] at hibp
    have hdiff : G x ^ 2 - G x₀.1 ^ 2 = 2 * ∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t := by
      linarith [show G x * G x = G x ^ 2 by ring, show G x₀.1 * G x₀.1 = G x₀.1 ^ 2 by ring]
    have hi_le : IntervalIntegrable (fun t ↦ |G t| * |TauCeti.W1p.gradient g t|) volume 0 l := by
      have hint_dom : Integrable (fun t ↦ G t ^ 2 + (TauCeti.W1p.gradient g t) ^ 2)
          (volume.restrict (Ioo 0 l)) :=
        ((hG_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
          (Lp.memLp (TauCeti.W1p.gradient g)).integrable_sq
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr ?_
      refine hint_dom.mono' (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (|G t| - |TauCeti.W1p.gradient g t|), sq_abs (G t),
        sq_abs (TauCeti.W1p.gradient g t)]
    have hi1 : |∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t| ≤
        abs (∫ t in x₀.1..x, |G t| * |TauCeti.W1p.gradient g t|) := by
      rcases le_total x₀.1 x with hle | hle
      · calc |∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t|
            ≤ ∫ t in x₀.1..x, |G t * TauCeti.W1p.gradient g t| := by
              have hn : ‖∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t‖ ≤
                  ∫ t in x₀.1..x, ‖G t * TauCeti.W1p.gradient g t‖ :=
                intervalIntegral.norm_integral_le_integral_norm hle
              simpa only [Real.norm_eq_abs] using hn
          _ = abs (∫ t in x₀.1..x, |G t| * |TauCeti.W1p.gradient g t|) := by
              simp_rw [abs_mul]
              exact (abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ by
                positivity)).symm
      · rw [intervalIntegral.integral_symm x x₀.1, abs_neg,
          intervalIntegral.integral_symm x x₀.1, abs_neg]
        calc |∫ t in x..x₀.1, G t * TauCeti.W1p.gradient g t|
            ≤ ∫ t in x..x₀.1, |G t * TauCeti.W1p.gradient g t| := by
              have hn : ‖∫ t in x..x₀.1, G t * TauCeti.W1p.gradient g t‖ ≤
                  ∫ t in x..x₀.1, ‖G t * TauCeti.W1p.gradient g t‖ :=
                intervalIntegral.norm_integral_le_integral_norm hle
              simpa only [Real.norm_eq_abs] using hn
          _ = abs (∫ t in x..x₀.1, |G t| * |TauCeti.W1p.gradient g t|) := by
              simp_rw [abs_mul]
              exact (abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ by
                positivity)).symm
    have hi2 : abs (∫ t in x₀.1..x, |G t| * |TauCeti.W1p.gradient g t|) ≤
        ∫ t in (0 : ℝ)..l, |G t| * |TauCeti.W1p.gradient g t| := by
      rcases le_total x₀.1 x with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity)]
        exact intervalIntegral.integral_mono_interval x₀.2.1 hle hx.2
          (Eventually.of_forall fun _ ↦ by positivity) hi_le
      · rw [intervalIntegral.integral_symm x x₀.1, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity)]
        exact intervalIntegral.integral_mono_interval hx.1 hle x₀.2.2
          (Eventually.of_forall fun _ ↦ by positivity) hi_le
    have hi_abs : |∫ t in x₀.1..x, G t * TauCeti.W1p.gradient g t| ≤
        ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖ := (hi1.trans hi2).trans hcs
    linarith [(abs_le.mp hi_abs).1, (abs_le.mp hi_abs).2]
  have hnorm_int : ∫ x in (0 : ℝ)..l, G x ^ 2 = ‖TauCeti.W1p.value g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value g),
      intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  have hint := intervalIntegral.integral_mono_on hl.le
    (intervalIntegrable_const (μ := volume))
    (((hG_cont.pow 2).intervalIntegrable 0 l).add (intervalIntegrable_const (μ := volume))) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      ((hG_cont.pow 2).intervalIntegrable 0 l) (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero] at hint
  dsimp only [Pi.pow_apply] at hint
  rw [hnorm_int] at hint
  have hdiv : l * G x₀.1 ^ 2 ≤ ‖TauCeti.W1p.value g‖ ^ 2 +
      l * (2 * ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hl.le)
  rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hl.ne',
    one_mul, hGx₀] at hmul
  linarith [show l⁻¹ * ‖TauCeti.W1p.value g‖ ^ 2 = (1 / l) * ‖TauCeti.W1p.value g‖ ^ 2 by ring]

/-- One-dimensional Agmon boundary-trace inequality on `H¹(0, l)`:
`g(0)² + g(l)² ≤ (2 / l) ‖g‖_{L²}² + 4 ‖g‖_{L²} ‖g_x‖_{L²}`. -/
theorem trace_sq_le_agmon {l : ℝ} (hl : 0 < l) (g : BeamH1 l) :
    (TauCeti.W1p.intervalTraceL hl g).1 ^ 2 + (TauCeti.W1p.intervalTraceL hl g).2 ^ 2 ≤
      (2 / l) * ‖TauCeti.W1p.value g‖ ^ 2 +
        4 * ‖TauCeti.W1p.value g‖ * ‖TauCeti.W1p.gradient g‖ := by
  rw [TauCeti.W1p.intervalTraceL_apply]; dsimp only
  have h0 := agmon_rep_sq_bound hl g ⟨0, left_mem_Icc.mpr hl.le⟩
  have hl' := agmon_rep_sq_bound hl g ⟨l, right_mem_Icc.mpr hl.le⟩
  have hadd := add_le_add h0 hl'
  have h2l : (1 / l) * ‖TauCeti.W1p.value g‖ ^ 2 + (1 / l) * ‖TauCeti.W1p.value g‖ ^ 2 =
      (2 / l) * ‖TauCeti.W1p.value g‖ ^ 2 := by ring
  linarith [hadd, h2l]

/-- Exact squared-norm expansion `‖X‖²` on `EnergySpace P` in terms of all seven energy terms. -/
theorem energySpace_norm_sq_eq (P : PorousCoefficients) (X : EnergySpace P) :
    ‖X‖ ^ 2 = P.ρ * ‖h10ValL P.l X.v‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖daeAccelL P (X.u, X.w)‖ ^ 2 +
      (P.μ - P.b ^ 2 / P.ξ) * ‖h20GradL P.l X.u‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l X.v‖ ^ 2 +
      P.δ * ‖h10GradL P.l (daePhiL P (X.u, X.w))‖ ^ 2 +
      ‖(P.b / Real.sqrt P.ξ) • h20GradL P.l X.u +
        Real.sqrt P.ξ • h10ValL P.l (daePhiL P (X.u, X.w))‖ ^ 2 +
      P.α * ‖X.w‖ ^ 2 := by
  rw [norm_energySpace_sq_eq_two_mul_energy, energySpaceToPhase_apply, energy_def, h20GradL_apply]
  ring

/-- Agmon boundary-trace bound on the `U_x, Φ_x` boundary term appearing in the `G` multiplier. -/
theorem lyapunovG_boundary_term_abs_le (P : PorousCoefficients) (U Φ : BeamH20 P.l) :
    |(P.δ * P.b / Real.sqrt P.ξ) *
      ((TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).2 *
          (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).2 -
        (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).1 *
          (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).1)| ≤
      (P.δ * P.b / Real.sqrt P.ξ) *
        (Real.sqrt ((2 / P.l) * ‖h20GradL P.l Φ‖ ^ 2 +
            4 * ‖h20GradL P.l Φ‖ * ‖h20LaplacianL P.l Φ‖) *
          Real.sqrt ((2 / P.l) * ‖h20GradL P.l U‖ ^ 2 +
            4 * ‖h20GradL P.l U‖ * ‖h20LaplacianL P.l U‖)) := by
  have hc_pos : 0 < P.δ * P.b / Real.sqrt P.ξ := by
    have := P.δ_pos; have := P.b_pos; have := P.sqrt_ξ_pos; positivity
  set tΦ := TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)
  set tU := TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)
  have hcs : |tΦ.2 * tU.2 - tΦ.1 * tU.1| ≤
      Real.sqrt (tΦ.1 ^ 2 + tΦ.2 ^ 2) * Real.sqrt (tU.1 ^ 2 + tU.2 ^ 2) := by
    have hsq : (tΦ.2 * tU.2 - tΦ.1 * tU.1) ^ 2 ≤ (tΦ.1 ^ 2 + tΦ.2 ^ 2) * (tU.1 ^ 2 + tU.2 ^ 2) := by
      have hlag : (tΦ.1 ^ 2 + tΦ.2 ^ 2) * (tU.1 ^ 2 + tU.2 ^ 2) -
          (tΦ.2 * tU.2 - tΦ.1 * tU.1) ^ 2 = (tΦ.1 * tU.2 + tΦ.2 * tU.1) ^ 2 := by ring
      linarith [sq_nonneg (tΦ.1 * tU.2 + tΦ.2 * tU.1)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at hrt
  have hΦ := trace_sq_le_agmon P.l_pos (h20DerivH1L P.l Φ)
  have hU := trace_sq_le_agmon P.l_pos (h20DerivH1L P.l U)
  rw [value_h20DerivH1L, ← h20LaplacianL_apply] at hΦ hU
  rw [abs_mul, abs_of_pos hc_pos]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hΦ) (Real.sqrt_le_sqrt hU)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hc_pos.le

private lemma eq_zero_of_forall_inner_h10ValL_zero {l : ℝ} {f : BeamL2 l}
    (hf : ∀ v : BeamH10 l, ⟪f, h10ValL l v⟫_ℝ = 0) : f = 0 :=
  inner_self_eq_zero.mp ((denseRange_h10ValL l).induction_on (p := fun y ↦ ⟪f, y⟫_ℝ = 0) f
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hf)

/-- Elliptic `H²(0, l) ∩ H₀¹(0, l)` lift of the porosity variable `daePhiL P (X.1.u, X.1.w)`
for every `X ∈ porousGeneratorDomain P`. -/
theorem exists_phi_h20_of_domain (P : PorousCoefficients) (X : porousGeneratorDomain P) :
    ∃ Φ : BeamH20 P.l, h20ToH10L P.l Φ = daePhiL P (X.1.u, X.1.w) ∧
      h20LaplacianL P.l Φ = P.δ⁻¹ • (-P.J • h10GradL P.l (domainAccelH10 P X) +
        P.b • h20GradL P.l X.1.u + P.ξ • h10ValL P.l (daePhiL P (X.1.u, X.1.w)) +
        P.d • h20GradL P.l (domainTempH20 P X)) := by
  let φ := daePhiL P (X.1.u, X.1.w)
  let g := P.δ⁻¹ • (-P.J • h10GradL P.l (domainAccelH10 P X) +
    P.b • h20GradL P.l X.1.u + P.ξ • h10ValL P.l φ + P.d • h20GradL P.l (domainTempH20 P X))
  refine (exists_h20_of_weakLaplacian φ g fun φ_bar ↦ ?_).exists
  have h2 := weakEq2_of_domain P X φ_bar
  have hibp := inner_h10Val_h10Grad_eq_neg P.l_pos (domainAccelH10 P X) φ_bar
  rw [← h20GradL_apply, ← h20GradL_apply, hibp] at h2
  have hinv : P.δ⁻¹ * (P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ) =
      ⟪h10GradL P.l φ, h10GradL P.l φ_bar⟫_ℝ := by field_simp [P.δ_pos.ne']
  rw [← hinv]
  simp only [g, inner_smul_left, inner_add_left, conj_trivial]
  linear_combination P.δ⁻¹ * h2

/-- Second-derivative formula `U_{xx} = (ρ / μ) z - (b / μ) φ_x` deduced from `WeakEq1`. -/
theorem h20Laplacian_eq_of_weakEq1_h20 (P : PorousCoefficients) (U : BeamH20 P.l)
    (z : BeamL2 P.l) (φ : BeamH10 P.l) (h1 : WeakEq1 P (h20ToH10L P.l U) z φ) :
    h20LaplacianL P.l U = (P.ρ / P.μ) • z - (P.b / P.μ) • h10GradL P.l φ := by
  have hin := congrArg ((P.ρ / P.μ) • ·) ((weakEq1_h20_iff P U z φ).mp h1)
  rw [smul_add, smul_smul, smul_smul, (by field_simp [P.ρ_pos.ne', P.μ_pos.ne'] :
      (P.ρ / P.μ) * (P.μ / P.ρ) = 1), (by field_simp [P.ρ_pos.ne', P.μ_pos.ne'] :
      (P.ρ / P.μ) * (P.b / P.ρ) = P.b / P.μ), one_smul] at hin
  exact eq_sub_of_add_eq hin.symm

private lemma lyapunovG_ibp_phi_of_h20 (P : PorousCoefficients) (U Φ : BeamH20 P.l)
    (z : BeamH10 P.l) (h1 : WeakEq1 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ))
    (ψ₁ : BeamH1 P.l)
    (hψ₁_val : TauCeti.W1p.value ψ₁ =
      (P.b / Real.sqrt P.ξ) • h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ))
    (hψ₁_grad : TauCeti.W1p.gradient ψ₁ = (P.b / Real.sqrt P.ξ) • h20LaplacianL P.l U +
      Real.sqrt P.ξ • h10GradL P.l (h20ToH10L P.l Φ))
    (hψ₁_trace : TauCeti.W1p.intervalTraceL P.l_pos ψ₁ =
      (P.b / Real.sqrt P.ξ) • TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)) :
    P.δ * ⟪h20LaplacianL P.l Φ, (P.b / Real.sqrt P.ξ) • h20GradL P.l U +
        Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ =
      (P.δ * P.b / Real.sqrt P.ξ) *
        ((TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).2 *
            (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).2 -
          (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).1 *
            (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).1) +
        P.δ * (P.b * P.ρ / (P.μ * Real.sqrt P.ξ)) *
          ⟪h10GradL P.l z, h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ -
        P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
          ‖h10GradL P.l (h20ToH10L P.l Φ)‖ ^ 2 := by
  have hibp := inner_h1Val_h1Grad_eq_trace_sub P.l_pos ψ₁ (h20DerivH1L P.l Φ)
  rw [hψ₁_val, hψ₁_trace, ← h20LaplacianL_apply, value_h20DerivH1L, h20GradL_apply Φ] at hibp
  have hc2 : Real.sqrt P.ξ - P.b / Real.sqrt P.ξ * (P.b / P.μ) =
      (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) := by
    field_simp [P.μ_pos.ne', P.ξ_pos.ne', P.sqrt_ξ_pos.ne']; rw [Real.sq_sqrt P.ξ_pos.le]; ring
  have hgrad_vec : TauCeti.W1p.gradient ψ₁ =
      (P.b * P.ρ / (P.μ * Real.sqrt P.ξ)) • h10ValL P.l z +
        ((P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ)) • h10GradL P.l (h20ToH10L P.l Φ) := by
    rw [hψ₁_grad, h20Laplacian_eq_of_weakEq1_h20 P U (h10ValL P.l z) (h20ToH10L P.l Φ) h1,
      smul_sub, smul_smul, smul_smul,
      (by ring : P.b / Real.sqrt P.ξ * (P.ρ / P.μ) = P.b * P.ρ / (P.μ * Real.sqrt P.ξ)),
      sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, neg_add_eq_sub, hc2]
  have hgi := congrArg (⟪·, h10GradL P.l (h20ToH10L P.l Φ)⟫_ℝ) hgrad_vec
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_h10Val_h10Grad_eq_neg P.l_pos z (h20ToH10L P.l Φ), real_inner_self_eq_norm_sq] at hgi
  rw [real_inner_comm _ (h20LaplacianL P.l Φ), hibp]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -P.δ * hgi

/-- Strong-form `H²(0, l)` multiplier identity on `WeakEq2` pairing with
`ψ = (b / √ξ) u_x + √ξ φ`, replacing `u_{xx}` via `WeakEq1` and keeping the explicit boundary
trace term `U_x(l) Φ_x(l) - U_x(0) Φ_x(0)`. -/
theorem lyapunovG_strong_eq2_inner_of_h20 (P : PorousCoefficients) (U Φ : BeamH20 P.l)
    (z w : BeamH10 P.l) (h1 : WeakEq1 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ))
    (h2 : WeakEq2 P (h20ToH10L P.l U) (h10ValL P.l z) (h20ToH10L P.l Φ) w) :
    -P.J * ⟪h10GradL P.l z, (P.b / Real.sqrt P.ξ) • h20GradL P.l U +
        Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ -
      P.δ * (P.ρ * P.b / (P.μ * Real.sqrt P.ξ)) *
        ⟪h10GradL P.l z, h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ =
      -P.δ * (P.μ - P.b ^ 2 / P.ξ) * (Real.sqrt P.ξ / P.μ) *
        ‖h10GradL P.l (h20ToH10L P.l Φ)‖ ^ 2 - Real.sqrt P.ξ * ‖(P.b / Real.sqrt P.ξ) •
        h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)‖ ^ 2 -
        P.d * ⟪h10GradL P.l w, (P.b / Real.sqrt P.ξ) • h20GradL P.l U +
          Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)⟫_ℝ +
        (P.δ * P.b / Real.sqrt P.ξ) *
          ((TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).2 *
              (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).2 -
            (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l Φ)).1 *
              (TauCeti.W1p.intervalTraceL P.l_pos (h20DerivH1L P.l U)).1) := by
  let ψ := (P.b / Real.sqrt P.ξ) • h20GradL P.l U + Real.sqrt P.ξ • h10ValL P.l (h20ToH10L P.l Φ)
  have hstrong : (-P.J) • h10GradL P.l z - P.δ • h20LaplacianL P.l Φ + P.b • h20GradL P.l U +
      P.ξ • h10ValL P.l (h20ToH10L P.l Φ) + P.d • h10GradL P.l w = 0 :=
    eq_zero_of_forall_inner_h10ValL_zero fun φ_bar ↦ by
      have e2 := h2 φ_bar
      have hΦl := inner_h20Laplacian_h10Val_eq_neg P.l_pos Φ φ_bar; rw [h20GradL_apply] at hΦl
      simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
      rw [h20GradL_apply]
      linear_combination e2 - P.J * inner_h10Val_h10Grad_eq_neg P.l_pos z φ_bar - P.δ * hΦl
  have hpde := congrArg (⟪·, ψ⟫_ℝ) hstrong
  rw [inner_zero_left, inner_add_left, inner_add_left, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left] at hpde
  have hΦ_inner := lyapunovG_ibp_phi_of_h20 P U Φ z h1 ((P.b / Real.sqrt P.ξ) • h20DerivH1L P.l U +
      Real.sqrt P.ξ • ((h20ToH10L P.l Φ : BeamH10 P.l) : BeamH1 P.l))
    (by rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, value_h20DerivH1L, ← h10ValL_apply])
    (by rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, ← h20LaplacianL_apply, ← h10GradL_apply])
    (by rw [map_add, map_smul, map_smul,
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule P.l_pos (h20ToH10L P.l Φ).2,
      smul_zero, add_zero])
  have hψ_rhs : P.b * ⟪h20GradL P.l U, ψ⟫_ℝ + P.ξ * ⟪h10ValL P.l (h20ToH10L P.l Φ), ψ⟫_ℝ =
      Real.sqrt P.ξ * ‖ψ‖ ^ 2 := by
    have hψ_in : ⟪ψ, ψ⟫_ℝ = (P.b / Real.sqrt P.ξ) * ⟪h20GradL P.l U, ψ⟫_ℝ +
        Real.sqrt P.ξ * ⟪h10ValL P.l (h20ToH10L P.l Φ), ψ⟫_ℝ := by
      rw [show ψ = _ from rfl, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq ψ, hψ_in, mul_add, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ _ P.sqrt_ξ_pos.ne', Real.mul_self_sqrt P.ξ_pos.le]
  linear_combination hpde - hψ_rhs + hΦ_inner

/-! ### Imaginary axis lies in the resolvent set of `porousComplexGenerator P` -/

/-- Skew-adjointness of `(i ω) • id`: `Re ⟪(i ω) • Z, Z⟫_ℂ = 0`. -/
theorem re_inner_i_mul_self_eq_zero (P : PorousCoefficients) (ω : ℝ)
    (Z : ComplexEnergySpace P) : (⟪((ω : ℂ) * Complex.I) • Z, Z⟫_ℂ).re = 0 := by
  have hre_c : ((ω : ℂ) * Complex.I).re = 0 := by simp
  have him_c : ((ω : ℂ) * Complex.I).im = ω := by simp
  have hre : (((ω : ℂ) * Complex.I) • Z).ofLp.re = -ω • Z.ofLp.im := by
    rw [WithLp.ofLp_smul, TauCeti.Complexification.smul_re, hre_c, him_c, zero_smul, zero_sub,
      neg_smul]
  have him : (((ω : ℂ) * Complex.I) • Z).ofLp.im = ω • Z.ofLp.re := by
    rw [WithLp.ofLp_smul, TauCeti.Complexification.smul_im, hre_c, him_c, zero_smul, add_zero]
  rw [WithLp.complexification_re_inner, hre, him, neg_smul, inner_neg_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm Z.ofLp.im Z.ofLp.re]
  ring

private lemma real_resolventEq_static_zero (P : PorousCoefficients) (S : porousGeneratorDomain P)
    (hSw : S.1.w = 0) (hSv : S.1.v = 0) (hSW : domainTempH20 P S = 0)
    (hSz : domainAccelH10 P S = 0) : S.1 = 0 := by
  let u1 := h20ToH10L P.l S.1.u
  let φ1 := daePhiL P (S.1.u, S.1.w)
  have hz0 : h10ValL P.l (domainAccelH10 P S) = 0 := by rw [hSz, map_zero]
  have hw0 : h10GradL P.l (h20ToH10L P.l (domainTempH20 P S)) = 0 := by
    rw [hSW, (h20ToH10L P.l).map_zero, (h10GradL P.l).map_zero]
  have hdae0 : daeAccelL P (S.1.u, S.1.w) = 0 := by rw [← h10ValL_domainAccelH10 P S, hz0]
  have e1 := weakEq1_of_domain P S u1
  have e2 := weakEq2_of_domain P S φ1
  have h1z : ⟪h10ValL P.l (domainAccelH10 P S), h10ValL P.l u1⟫_ℝ = 0 := by
    rw [hz0]; exact inner_zero_left _
  have h2z : ⟪h10ValL P.l (domainAccelH10 P S), h10GradL P.l φ1⟫_ℝ = 0 := by
    rw [hz0]; exact inner_zero_left _
  have h2w : ⟪h10GradL P.l (h20ToH10L P.l (domainTempH20 P S)), h10ValL P.l φ1⟫_ℝ = 0 := by
    rw [hw0]; exact inner_zero_left _
  have hv0 : h10ValL P.l S.1.v = 0 := by rw [hSv, (h10ValL P.l).map_zero]
  have hvg0 : h10GradL P.l S.1.v = 0 := by rw [hSv, (h10GradL P.l).map_zero]
  have hE0 : energy P (energySpaceToPhase P S.1) = 0 := by
    have hw_norm : ‖S.1.w‖ ^ 2 = 0 := by rw [hSw, norm_zero, zero_pow two_ne_zero]
    have hv_norm : ‖h10ValL P.l S.1.v‖ ^ 2 = 0 := by rw [hv0, norm_zero, zero_pow two_ne_zero]
    have hvg_norm : ‖h10GradL P.l S.1.v‖ ^ 2 = 0 := by rw [hvg0, norm_zero, zero_pow two_ne_zero]
    have hdae_norm : ‖daeAccelL P (S.1.u, S.1.w)‖ ^ 2 = 0 := by
      rw [hdae0, norm_zero, zero_pow two_ne_zero]
    rw [← energyQuadratic_eq_energy, energySpaceToPhase_apply, energyQuadratic_def]
    dsimp only
    rw [hv_norm, hvg_norm, hdae_norm, hw_norm, ← real_inner_self_eq_norm_sq (h10GradL P.l u1),
      ← real_inner_self_eq_norm_sq (h10GradL P.l φ1),
      ← real_inner_self_eq_norm_sq (h10ValL P.l φ1)]
    have hc : ⟪h10ValL P.l φ1, h10GradL P.l u1⟫_ℝ = ⟪h10GradL P.l u1, h10ValL P.l φ1⟫_ℝ :=
      real_inner_comm _ _
    linear_combination (1 / 2 : ℝ) * (e1 + e2 - P.ρ * h1z - P.b * hc - P.J * h2z - P.d * h2w)
  exact energySpaceToPhase_injective P (((energy_eq_zero_iff P _).mp hE0).trans (map_zero _).symm)

private lemma daePhiL_eq_zero_of_vel_smul (P : PorousCoefficients) {c : ℝ} (hc : c ≠ 0)
    (A B : porousGeneratorDomain P) (hWA0 : domainTempH20 P A = 0) (hwB0 : B.1.w = 0)
    (hVA : domainVelH20 P A = c • B.1.u) (hwtA : domainTempRate P A = 0) :
    daePhiL P (B.1.u, B.1.w) = 0 := by
  have hp : (domainVelH20 P A, domainTempRate P A) = c • (B.1.u, B.1.w) :=
    Prod.ext hVA (by dsimp; rw [hwtA, hwB0, smul_zero])
  have hphi_eq : daePhiL P (domainVelH20 P A, domainTempRate P A) =
      c • daePhiL P (B.1.u, B.1.w) := by
    rw [hp, map_smul]
  have hg0 : h10GradL P.l (daePhiL P (B.1.u, B.1.w)) = 0 :=
    eq_zero_of_forall_inner_h10ValL_zero fun w_bar ↦ by
      have hw := weakEq3_of_domain P A w_bar
      have ha : ⟪domainTempRate P A, h10ValL P.l w_bar⟫_ℝ = 0 := by
        rw [hwtA]; exact inner_zero_left _
      have hb : ⟪h10GradL P.l (h20ToH10L P.l (domainTempH20 P A)), h10GradL P.l w_bar⟫_ℝ = 0 := by
        rw [hWA0, (h20ToH10L P.l).map_zero, (h10GradL P.l).map_zero]; exact inner_zero_left _
      have hc0 : ⟪h10ValL P.l (h20ToH10L P.l (domainTempH20 P A)), h10ValL P.l w_bar⟫_ℝ = 0 := by
        rw [hWA0, (h20ToH10L P.l).map_zero, (h10ValL P.l).map_zero]; exact inner_zero_left _
      have hd : ⟪h10GradL P.l (daePhiL P (domainVelH20 P A, domainTempRate P A)),
          h10ValL P.l w_bar⟫_ℝ =
          c * ⟪h10GradL P.l (daePhiL P (B.1.u, B.1.w)), h10ValL P.l w_bar⟫_ℝ := by
        rw [hphi_eq, (h10GradL P.l).map_smul, real_inner_smul_left]
      have he : P.d * c * ⟪h10GradL P.l (daePhiL P (B.1.u, B.1.w)), h10ValL P.l w_bar⟫_ℝ = 0 := by
        linear_combination hw - P.α * ha - P.κ * hb - P.d * hd - P.k * hc0
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero P.d_pos.ne' hc)
  exact h10GradL_injective P.l_pos (hg0.trans (map_zero _).symm)

private lemma domainU_eq_zero_of_phi_zero (P : PorousCoefficients) (ω : ℝ)
    (S : porousGeneratorDomain P) (hSφ : daePhiL P (S.1.u, S.1.w) = 0)
    (hSW : domainTempH20 P S = 0) (hzS : domainAccelH10 P S = -(ω ^ 2) • h20ToH10L P.l S.1.u) :
    S.1.u = 0 := by
  have h2 : ∀ φ_bar : BeamH10 P.l,
      (P.J * ω ^ 2 + P.b) * ⟪h20GradL P.l S.1.u, h10ValL P.l φ_bar⟫_ℝ = 0 := fun φ_bar ↦ by
    have e2 := weakEq2_of_domain P S φ_bar
    have h1 : ⟪h10ValL P.l (domainAccelH10 P S), h10GradL P.l φ_bar⟫_ℝ =
        ω ^ 2 * ⟪h20GradL P.l S.1.u, h10ValL P.l φ_bar⟫_ℝ := by
      rw [hzS, (h10ValL P.l).map_smul, real_inner_smul_left,
        inner_h10Val_h10Grad_eq_neg P.l_pos (h20ToH10L P.l S.1.u) φ_bar, ← h20GradL_apply]
      ring
    have h2a : ⟪h10GradL P.l (daePhiL P (S.1.u, S.1.w)), h10GradL P.l φ_bar⟫_ℝ = 0 := by
      rw [hSφ, (h10GradL P.l).map_zero]; exact inner_zero_left _
    have h2b : ⟪h10ValL P.l (daePhiL P (S.1.u, S.1.w)), h10ValL P.l φ_bar⟫_ℝ = 0 := by
      rw [hSφ, (h10ValL P.l).map_zero]; exact inner_zero_left _
    have h2c : ⟪h10GradL P.l (h20ToH10L P.l (domainTempH20 P S)), h10ValL P.l φ_bar⟫_ℝ = 0 := by
      rw [hSW, (h20ToH10L P.l).map_zero, (h10GradL P.l).map_zero]; exact inner_zero_left _
    rw [← h20GradL_apply] at e2
    linear_combination e2 - P.J * h1 - P.δ * h2a - P.ξ * h2b - P.d * h2c
  have hc_pos : 0 < P.J * ω ^ 2 + P.b := by have := P.J_pos; have := P.b_pos; positivity
  exact h20ToH10L_injective P.l <| h10GradL_injective P.l_pos <| by
    rw [← h20GradL_apply, (h20ToH10L P.l).map_zero, (h10GradL P.l).map_zero]
    exact eq_zero_of_forall_inner_h10ValL_zero fun φ_bar ↦
      (mul_eq_zero.mp (h2 φ_bar)).resolve_left hc_pos.ne'

private lemma real_resolventEq_zero_eq_zero (P : PorousCoefficients) (ω : ℝ)
    (X Y : porousGeneratorDomain P)
    (hWX0 : domainTempH20 P X = 0) (hWY0 : domainTempH20 P Y = 0)
    (hwX0 : (X : EnergySpace P).w = 0) (hwY0 : (Y : EnergySpace P).w = 0)
    (hAre' : porousGenerator P ⟨X.1, X.2⟩ = (-ω) • (Y : EnergySpace P))
    (hAim' : porousGenerator P ⟨Y.1, Y.2⟩ = ω • (X : EnergySpace P)) :
    (X : EnergySpace P) = 0 ∧ (Y : EnergySpace P) = 0 := by
  have hVX : domainVelH20 P X = (-ω) • Y.1.u := by
    have h := congrArg EnergySpace.u hAre'; rwa [porousGenerator_apply] at h
  have hVY : domainVelH20 P Y = ω • X.1.u := by
    have h := congrArg EnergySpace.u hAim'; rwa [porousGenerator_apply] at h
  have hzX : domainAccelH10 P X = (-ω) • Y.1.v := by
    have h := congrArg EnergySpace.v hAre'; rwa [porousGenerator_apply] at h
  have hzY : domainAccelH10 P Y = ω • X.1.v := by
    have h := congrArg EnergySpace.v hAim'; rwa [porousGenerator_apply] at h
  have hwtX : domainTempRate P X = 0 := by
    have h := congrArg EnergySpace.w hAre'
    rw [porousGenerator_apply, EnergySpace.smul_w, hwY0, smul_zero] at h; exact h
  have hwtY : domainTempRate P Y = 0 := by
    have h := congrArg EnergySpace.w hAim'
    rw [porousGenerator_apply, EnergySpace.smul_w, hwX0, smul_zero] at h; exact h
  have hvX : X.1.v = (-ω) • h20ToH10L P.l Y.1.u := by
    rw [← h20ToH10L_domainVelH20 P X, hVX, map_smul]
  have hvY : Y.1.v = ω • h20ToH10L P.l X.1.u := by
    rw [← h20ToH10L_domainVelH20 P Y, hVY, map_smul]
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [neg_zero, zero_smul] at hvX; rw [zero_smul] at hvY
    have hzX0 : domainAccelH10 P X = 0 := by rw [hzX, neg_zero, zero_smul]
    have hzY0 : domainAccelH10 P Y = 0 := by rw [hzY, zero_smul]
    exact ⟨real_resolventEq_static_zero P X hwX0 hvX hWX0 hzX0,
      real_resolventEq_static_zero P Y hwY0 hvY hWY0 hzY0⟩
  · have hφY0 := daePhiL_eq_zero_of_vel_smul P (neg_ne_zero.mpr hω) X Y hWX0 hwY0 hVX hwtX
    have hφX0 := daePhiL_eq_zero_of_vel_smul P hω Y X hWY0 hwX0 hVY hwtY
    have hzX' : domainAccelH10 P X = -(ω ^ 2) • h20ToH10L P.l X.1.u := by
      rw [hzX, hvY, smul_smul]; congr 1; ring
    have hzY' : domainAccelH10 P Y = -(ω ^ 2) • h20ToH10L P.l Y.1.u := by
      rw [hzY, hvX, smul_smul]; congr 1; ring
    have huX0 := domainU_eq_zero_of_phi_zero P ω X hφX0 hWX0 hzX'
    have huY0 := domainU_eq_zero_of_phi_zero P ω Y hφY0 hWY0 hzY'
    have hvX0 : X.1.v = 0 := by rw [hvX, huY0, map_zero, smul_zero]
    have hvY0 : Y.1.v = 0 := by rw [hvY, huX0, map_zero, smul_zero]
    exact ⟨EnergySpace.ext huX0 hvX0 hwX0, EnergySpace.ext huY0 hvY0 hwY0⟩

private lemma resolventEq_zero_eq_zero (P : PorousCoefficients) (ω : ℝ)
    (Z : (porousComplexGenerator P).domain)
    (hZ : porousComplexGenerator P Z = ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P)) :
    (Z : ComplexEnergySpace P) = 0 := by
  have hre_inner := congrArg Complex.re (congrArg (⟪·, (Z : ComplexEnergySpace P)⟫_ℂ) hZ)
  rw [re_inner_porousComplexGenerator_eq, re_inner_i_mul_self_eq_zero] at hre_inner
  obtain ⟨hX_mem, hY_mem⟩ := (mem_porousComplexGenerator_domain_iff P Z.1).1 Z.2
  let X : porousGeneratorDomain P := ⟨Z.1.ofLp.re, hX_mem⟩
  let Y : porousGeneratorDomain P := ⟨Z.1.ofLp.im, hY_mem⟩
  set a := ‖h20GradL P.l (domainTempH20 P X)‖
  set b := ‖h20GradL P.l (domainTempH20 P Y)‖
  set c := ‖X.1.w‖
  set d := ‖Y.1.w‖
  have hsum : P.κ * (a ^ 2 + b ^ 2) + P.k * (c ^ 2 + d ^ 2) = 0 := by
    change -P.κ * (a ^ 2 + b ^ 2) - P.k * (c ^ 2 + d ^ 2) = 0 at hre_inner
    linarith only [hre_inner]
  have hk_pos := P.k_pos; have hκ_pos := P.κ_pos
  have ha2 := sq_nonneg a; have hb2 := sq_nonneg b; have hc2 := sq_nonneg c; have hd2 := sq_nonneg d
  have ha0 : a = 0 :=
    sq_eq_zero_iff.mp (by nlinarith only [hk_pos, hκ_pos, ha2, hb2, hc2, hd2, hsum])
  have hb0 : b = 0 :=
    sq_eq_zero_iff.mp (by nlinarith only [hk_pos, hκ_pos, ha2, hb2, hc2, hd2, hsum])
  have hc0 : c = 0 :=
    sq_eq_zero_iff.mp (by nlinarith only [hk_pos, hκ_pos, ha2, hb2, hc2, hd2, hsum])
  have hd0 : d = 0 :=
    sq_eq_zero_iff.mp (by nlinarith only [hk_pos, hκ_pos, ha2, hb2, hc2, hd2, hsum])
  have hWX0 : domainTempH20 P X = 0 :=
    h20ToH10L_injective P.l <| h10GradL_injective P.l_pos <| by
      rw [← h20GradL_apply, norm_eq_zero.mp ha0, map_zero (h20ToH10L P.l), map_zero (h10GradL P.l)]
  have hWY0 : domainTempH20 P Y = 0 :=
    h20ToH10L_injective P.l <| h10GradL_injective P.l_pos <| by
      rw [← h20GradL_apply, norm_eq_zero.mp hb0, map_zero (h20ToH10L P.l), map_zero (h10GradL P.l)]
  have hwX0 : X.1.w = 0 := norm_eq_zero.mp hc0
  have hwY0 : Y.1.w = 0 := norm_eq_zero.mp hd0
  have hre_c : ((ω : ℂ) * Complex.I).re = 0 := by simp
  have him_c : ((ω : ℂ) * Complex.I).im = ω := by simp
  have hAre' : porousGenerator P ⟨X.1, X.2⟩ = (-ω) • Y.1 := by
    have h := congrArg (fun p : ComplexEnergySpace P ↦ p.ofLp.re) hZ
    rw [porousComplexGenerator_apply_re, WithLp.ofLp_smul, TauCeti.Complexification.smul_re,
      hre_c, him_c, zero_smul, zero_sub, ← neg_smul] at h
    exact h
  have hAim' : porousGenerator P ⟨Y.1, Y.2⟩ = ω • X.1 := by
    have h := congrArg (fun p : ComplexEnergySpace P ↦ p.ofLp.im) hZ
    rw [porousComplexGenerator_apply_im, WithLp.ofLp_smul, TauCeti.Complexification.smul_im,
      hre_c, him_c, zero_smul, add_zero] at h
    exact h
  have hX0_Y0 := real_resolventEq_zero_eq_zero P ω X Y hWX0 hWY0 hwX0 hwY0 hAre' hAim'
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext
  · exact hX0_Y0.1
  · exact hX0_Y0.2

/-- Every purely imaginary spectral parameter `(ω : ℂ) * Complex.I` (`ω : ℝ`) lies in the
resolvent set of `porousComplexGenerator P`. -/
theorem imag_mem_resolventSet_porousComplexGenerator (P : PorousCoefficients) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (porousComplexGenerator P).resolventSet := by
  let A := porousComplexGenerator P
  let z0 : ℂ := 1 - (ω : ℂ) * Complex.I
  have hz0 : z0 ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp [z0] at hre
  let μ : ℂ := z0⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero hz0
  have hsub : (1 : ℂ) - μ⁻¹ = (ω : ℂ) * Complex.I := by
    rw [inv_inv]; simp [z0]
  rw [← hsub, ← TauCeti.LinearPMap.notMem_spectrum_resolvent_iff
    (one_mem_resolventSet_porousComplexGenerator P) hμ]
  intro hmem
  have hev := (isCompactOperator_porousComplexGenerator_resolvent_one P
    |>.hasEigenvalue_iff_mem_spectrum hμ).mpr hmem
  obtain ⟨Y, hY_ev⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hev
  have hY_apply : A.resolvent (1 : ℂ) Y = μ • Y := hY_ev.apply_eq_smul
  have hY_ne : Y ≠ 0 := hY_ev.2
  let Z : A.domain := ⟨A.resolvent (1 : ℂ) Y,
    LinearPMap.resolvent_mem_domain (one_mem_resolventSet_porousComplexGenerator P) Y⟩
  have hZ_apply : (1 : ℂ) • (Z : ComplexEnergySpace P) - A Z = Y :=
    LinearPMap.smul_sub_apply_resolvent (one_mem_resolventSet_porousComplexGenerator P) Y
  have hZ_eq : (Z : ComplexEnergySpace P) = μ • Y := hY_apply
  have hY_eq : Y = μ⁻¹ • (Z : ComplexEnergySpace P) := by
    rw [hZ_eq, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hAZ : A Z = ((ω : ℂ) * Complex.I) • (Z : ComplexEnergySpace P) := by
    have h1 : (Z : ComplexEnergySpace P) - A Z = μ⁻¹ • (Z : ComplexEnergySpace P) := by
      rwa [one_smul, hY_eq] at hZ_apply
    have h2 : A Z = ((1 : ℂ) - μ⁻¹) • (Z : ComplexEnergySpace P) := by
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
    rwa [hsub] at h2
  have hZ0 := resolventEq_zero_eq_zero P ω Z hAZ
  rw [hZ_eq, smul_eq_zero] at hZ0
  exact hY_ne (hZ0.resolve_left hμ)

end Papers.arxiv_2205_04337
