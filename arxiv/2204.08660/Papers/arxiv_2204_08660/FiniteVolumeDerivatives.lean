module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.AndersonConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite-Volume Rank-One Update, Proposition 2.4, and Energy-Shift Expansion

Formalization of Section 2 finite-volume rank-one and derivative-expansion results for
`arXiv:2204.08660`: positivity of the imaginary part of diagonal Green's functions and Krein's
rank-one perturbation formula, Proposition 2.4, and the energy-shift
derivative expansion.

## Main declarations

* `Papers.arxiv_2204_08660.im_finiteGreen_diag_pos`,
  `Papers.arxiv_2204_08660.im_inv_finiteGreen_diag_lt_zero`,
  `Papers.arxiv_2204_08660.finiteGreen_update_diag_eq`: strict positivity of the imaginary
  part and rank-one site-update resolvent identity.
* `Papers.arxiv_2204_08660.norm_integral_finiteGreen_diff_mul_le`: Proposition 2.4.
* `Papers.arxiv_2204_08660.siteDerivCount`,
  `Papers.arxiv_2204_08660.hasCompactSupport_iteratedDeriv`,
  `Papers.arxiv_2204_08660.iteratedDeriv_expectedFiniteGreen_eq`: energy-shift derivative
  expansion of `iteratedDeriv ℓ (expectedFiniteGreen ... M) z`.

## Source correspondence

* Section 2 of `main.tex` (Proposition 2.4
  and derivative expansion ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Rank-One Perturbation and Positivity of Diagonal Imaginary Part -/

section RankOneUpdate

/-- For `0 < z.im` and `v ∈ ballVertices G origin L`, the diagonal finite-volume Green's
function has strictly positive imaginary part. -/
theorem im_finiteGreen_diag_pos {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) {v : B} (hv : v ∈ ballVertices G origin L) {z : ℂ} (hz : 0 < z.im) :
    0 < (finiteGreen G hd origin lam L ω z v v).im := by
  let A := finiteAndersonOp G hd origin lam L ω
  let e : L2Ball G origin L := deltaBall G origin L ⟨v, hv⟩
  let u : L2Ball G origin L := greenOp A z e
  have hA : IsSelfAdjoint A := isSelfAdjoint_finiteAndersonOp G hd origin lam L ω
  have hres : z ∈ resolventSet ℂ A := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero hA hz.ne'
  have he_norm : ‖e‖ = 1 := by
    rw [← (ballInclusion G origin L).norm_map, ballInclusion_deltaBall, norm_delta]
  have huv : (A - z • 1) u = e := sub_smul_apply_greenOp hres e
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : (A - z • 1) u = 0 := by rw [h0, map_zero]
    rw [huv] at h1
    rw [h1, norm_zero] at he_norm
    exact zero_ne_one he_norm
  have hA_symm : (⟪u, A u⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪u, A u⟫_ℂ = ⟪u, A u⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
    exact Complex.conj_eq_iff_im.mp hconj
  have him : ⟪u, (A - z • 1) u⟫_ℂ = ⟪u, A u⟫_ℂ - z * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have him_part : (⟪u, e⟫_ℂ).im = -z.im * ‖u‖ ^ 2 := by
    rw [← huv, him, Complex.sub_im, hA_symm, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    ring
  have hdiag : finiteGreen G hd origin lam L ω z v v = starRingEnd ℂ ⟪u, e⟫_ℂ := by
    rw [finiteGreen_eq_inner_ball G hd origin lam L ω z hv hv, inner_conj_symm]
  have him_neg : 0 < -(-z.im * ‖u‖ ^ 2) := by
    rw [neg_mul_eq_neg_mul, neg_neg]
    exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hu0))
  rw [hdiag, Complex.conj_im, him_part]
  exact him_neg

/-- For `0 < z.im` and `v ∈ ballVertices G origin L`, the reciprocal diagonal Green's function
has strictly negative imaginary part. -/
theorem im_inv_finiteGreen_diag_lt_zero {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) {v : B} (hv : v ∈ ballVertices G origin L) {z : ℂ} (hz : 0 < z.im) :
    ((finiteGreen G hd origin lam L ω z v v)⁻¹).im < 0 := by
  have hpos := im_finiteGreen_diag_pos G hd origin lam L ω hv hz
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos)
    (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hpos)

private lemma finiteAndersonOp_update_sub_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ) (L : ℕ)
    (ω : B → ℝ) {v : B} (hv : v ∈ ballVertices G origin L) (t : ℝ) (w : L2Ball G origin L) :
    (finiteAndersonOp G hd origin lam L (Function.update ω v t) -
        finiteAndersonOp G hd origin lam L (Function.update ω v 0)) w =
      ((lam : ℂ) * (t : ℂ) * w ⟨v, hv⟩) • deltaBall G origin L ⟨v, hv⟩ := by
  ext m
  simp only [sub_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, finiteAndersonOp_apply, deltaBall_apply]
  by_cases hm : m = ⟨v, hv⟩
  · subst hm
    simp only [Function.update_self, Complex.ofReal_zero, mul_zero, zero_mul, ↓reduceIte]
    ring
  · have hm' : m.1 ≠ v := fun h ↦ hm (Subtype.ext h)
    simp only [Function.update_of_ne hm', hm, ↓reduceIte]
    ring

/-- Krein's rank-one perturbation identity at a single site `v ∈ ballVertices G origin L`. -/
theorem finiteGreen_update_diag_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) {v : B} (hv : v ∈ ballVertices G origin L) (t : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    finiteGreen G hd origin lam L (Function.update ω v t) z v v =
      ((lam : ℂ) * (t : ℂ) +
        (finiteGreen G hd origin lam L (Function.update ω v 0) z v v)⁻¹)⁻¹ := by
  let At := finiteAndersonOp G hd origin lam L (Function.update ω v t)
  let A0 := finiteAndersonOp G hd origin lam L (Function.update ω v 0)
  let e : L2Ball G origin L := deltaBall G origin L ⟨v, hv⟩
  have hrest : z ∈ resolventSet ℂ At :=
    mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteAndersonOp G hd origin lam L (Function.update ω v t)) hz.ne'
  have hres0 : z ∈ resolventSet ℂ A0 :=
    mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteAndersonOp G hd origin lam L (Function.update ω v 0)) hz.ne'
  let gt := finiteGreen G hd origin lam L (Function.update ω v t) z v v
  let g0 := finiteGreen G hd origin lam L (Function.update ω v 0) z v v
  have hg0_pos : 0 < g0.im := im_finiteGreen_diag_pos G hd origin lam L _ hv hz
  have hg0_ne : g0 ≠ 0 := fun h0 ↦ by simp [h0] at hg0_pos
  have hident := greenOp_sub_greenOp hres0 hrest
  have happ := DFunLike.congr_fun hident e
  rw [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    finiteAndersonOp_update_sub_eq G hd origin lam L ω hv t (greenOp At z e), map_smul] at happ
  have hinner := congrArg (fun w : L2Ball G origin L ↦ ⟪e, w⟫_ℂ) happ
  have hge0 : ⟪e, greenOp A0 z e⟫_ℂ = g0 :=
    (finiteGreen_eq_inner_ball G hd origin lam L (Function.update ω v 0) z hv hv).symm
  have hget : ⟪e, greenOp At z e⟫_ℂ = gt :=
    (finiteGreen_eq_inner_ball G hd origin lam L (Function.update ω v t) z hv hv).symm
  have hwt : greenOp At z e ⟨v, hv⟩ = gt := by
    rw [← inner_deltaBall_left G origin L ⟨v, hv⟩ (greenOp At z e), hget]
  rw [inner_sub_right, inner_smul_right, hge0, hget, hwt] at hinner
  change g0 - gt = (lam : ℂ) * (t : ℂ) * gt * g0 at hinner
  have hmul : gt * ((lam : ℂ) * (t : ℂ) + g0⁻¹) = 1 := by
    have hg0_mul : g0 * g0⁻¹ = 1 := mul_inv_cancel₀ hg0_ne
    calc gt * ((lam : ℂ) * (t : ℂ) + g0⁻¹)
        = gt * ((lam : ℂ) * (t : ℂ)) * (g0 * g0⁻¹) + gt * g0⁻¹ := by
          rw [mul_add, hg0_mul, mul_one]
      _ = (gt * ((lam : ℂ) * (t : ℂ) * g0 + 1)) * g0⁻¹ := by ring
      _ = g0 * g0⁻¹ := by
          congr 1
          linear_combination -hinner
      _ = 1 := hg0_mul
  exact eq_inv_of_mul_eq_one_left hmul

/-- Specialization of `finiteGreen_update_diag_eq` to `v = origin`. -/
theorem finiteGreen_update_origin_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin =
      ((lam : ℂ) * (t : ℂ) +
        (finiteGreen G hd origin lam L (Function.update ω origin 0) z origin origin)⁻¹)⁻¹ :=
  finiteGreen_update_diag_eq G hd origin lam L ω (self_mem_ballVertices G origin L) t hz

end RankOneUpdate

/-! ### Proposition 2.4 -/

section Proposition24

/-- **Proposition 2.4:** Rank-one fractional-moment comparison for
the difference of finite-volume Green's functions integrated against a compactly supported `C^1`
function `g` of arbitrary sign. -/
theorem norm_integral_finiteGreen_diff_mul_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam s R₀ : ℝ}
    (hlam : 0 < lam) (hs0 : 0 < s) (hs2 : s < 2) (hR₀ : 0 < R₀)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Set.Icc (-R₀) R₀) :
    ∃ Ξ > 0, ∀ (L : ℕ) (ω : B → ℝ) {z : ℂ}, 0 < z.im →
      ‖∫ t : ℝ,
          (finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
            finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin) *
            (g t : ℂ)‖ ≤
        Ξ * ∫ t : ℝ,
          ‖finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
            finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin‖ ^ (s / 2) *
            smoothBump R₀ t := by
  obtain ⟨Ξ, hΞ, hbound⟩ := norm_integral_resolventDiff_mul_le hg hgs hlam hs0 hs2 hR₀ hsupp
  refine ⟨Ξ, hΞ, fun L ω z hz ↦ ?_⟩
  let a := (finiteGreen G hd origin lam (L + 1) (Function.update ω origin 0) z origin origin)⁻¹
  let b := (finiteGreen G hd origin lam L (Function.update ω origin 0) z origin origin)⁻¹
  have ha : a.im < 0 := im_inv_finiteGreen_diag_lt_zero G hd origin lam (L + 1) _
    (self_mem_ballVertices G origin (L + 1)) hz
  have hb : b.im < 0 := im_inv_finiteGreen_diag_lt_zero G hd origin lam L _
    (self_mem_ballVertices G origin L) hz
  have hcongr : ∀ t : ℝ,
      finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
        finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin =
        ((lam : ℂ) * (t : ℂ) + a)⁻¹ - ((lam : ℂ) * (t : ℂ) + b)⁻¹ := fun t ↦ by
    rw [finiteGreen_update_origin_eq G hd origin lam (L + 1) ω t hz,
      finiteGreen_update_origin_eq G hd origin lam L ω t hz]
  simpa only [hcongr] using hbound a b ha hb

end Proposition24

/-! ### Energy-Shift Derivative Expansion -/

section EnergyShiftDerivative

private lemma finiteAndersonOpOfTuple_sub_smul_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) (M : ℕ) (x : ↥(ballVertices G origin M) → ℝ) (E ε : ℝ) :
    finiteAndersonOpOfTuple G hd origin lam M x - (((E : ℂ) + (ε : ℂ) * I) • 1) =
      finiteAndersonOpOfTuple G hd origin lam M (fun v ↦ x v - E / lam) -
        (((ε : ℂ) * I) • 1) := by
  ext w m
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteAndersonOpOfTuple_def, add_apply,
    lp.coeFn_add, Pi.add_apply, finitePotentialOpOfTuple_apply]
  push_cast
  field_simp [hlamC]
  ring

private lemma finiteGreenOfTuple_shift {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) (M : ℕ) (x : ↥(ballVertices G origin M) → ℝ) (E ε : ℝ) :
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) ((E : ℂ) + (ε : ℂ) * I)
          (ballRestriction G origin M (delta B origin)))⟫_ℂ =
      ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam M (fun v ↦ x v - E / lam))
          ((ε : ℂ) * I) (ballRestriction G origin M (delta B origin)))⟫_ℂ := by
  let A₁ := finiteAndersonOpOfTuple G hd origin lam M x
  let A₂ := finiteAndersonOpOfTuple G hd origin lam M (fun v ↦ x v - E / lam)
  let z₁ : ℂ := (E : ℂ) + (ε : ℂ) * I
  let z₂ : ℂ := (ε : ℂ) * I
  have hop : A₁ - z₁ • 1 = A₂ - z₂ • 1 :=
    finiteAndersonOpOfTuple_sub_smul_eq G hd origin hlam M x E ε
  have hgreen : greenOp A₁ z₁ = greenOp A₂ z₂ := by
    rw [greenOp_eq_ringInverse, greenOp_eq_ringInverse, hop]
  rw [hgreen]

lemma norm_greenOp_finiteAndersonOpOfTuple_le {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    (lam : ℝ) (M : ℕ) (x : ↥(ballVertices G origin M) → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
          (ballRestriction G origin M (delta B origin)))⟫_ℂ‖ ≤ |z.im|⁻¹ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_delta, one_mul, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖ballRestriction G origin M (delta B origin)‖ ≤ 1 := by
    simpa [norm_delta] using norm_ballRestriction_apply_le G origin M (delta B origin)
  calc ‖greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z‖ *
        ‖ballRestriction G origin M (delta B origin)‖
      ≤ |z.im|⁻¹ * 1 := mul_le_mul (norm_greenOp_le
        (isSelfAdjoint_finiteAndersonOpOfTuple G hd origin lam M x) hz) h1 (norm_nonneg _)
        (inv_nonneg.mpr (abs_nonneg z.im))
    _ = |z.im|⁻¹ := mul_one _

lemma integrable_density_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf_int : ∀ i, Integrable (f i) volume) :
    Integrable (fun x : ι → ℝ ↦ ∏ i : ι, (f i (x i) : ℂ)) (Measure.pi fun _ : ι ↦ volume) := by
  have hc : ∀ i : ι, Integrable (fun t : ℝ ↦ (f i t : ℂ)) volume := fun i ↦
    (hf_int i).ofReal
  exact Integrable.fintype_prod hc

private lemma integral_volume_pi_shift {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → ℝ) → E) (c : ι → ℝ) :
    ∫ x : ι → ℝ, f (fun i ↦ x i + c i) ∂(Measure.pi fun _ : ι ↦ volume) =
      ∫ y : ι → ℝ, f y ∂(Measure.pi fun _ : ι ↦ volume) := by
  have hvol : (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) = (volume : Measure (ι → ℝ)) :=
    (volume_pi : (volume : Measure (ι → ℝ)) = Measure.pi fun _ ↦ volume).symm
  rw [hvol]
  simpa [Pi.add_def] using integral_add_right_eq_self f c

private lemma integral_densityMeasure_pi_eq {ι : Type*} [Fintype ι] (ρ : ι → ℝ → ℝ)
    (hρ_meas : ∀ i, Measurable (ρ i)) (hρ_nn : ∀ i x, 0 ≤ ρ i x)
    (hρ_int : ∀ i, Integrable (ρ i) volume) {F : (ι → ℝ) → ℂ} :
    ∫ x : ι → ℝ, F x ∂(Measure.pi fun i ↦ densityMeasure (ρ i)) =
      ∫ x : ι → ℝ, F x * ∏ i : ι, (ρ i (x i) : ℂ) ∂(Measure.pi fun _ : ι ↦ volume) := by
  have : ∀ i, IsFiniteMeasure (densityMeasure (ρ i)) := fun i ↦ by
    refine ⟨?_⟩
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρ_int i) (ae_of_all _ (hρ_nn i))]
    exact ENNReal.ofReal_lt_top
  have hpi : (Measure.pi fun i ↦ densityMeasure (ρ i)) =
      (Measure.pi fun _ : ι ↦ volume).withDensity
        fun x : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (ρ i (x i)) := by
    simp_rw [densityMeasure_def]
    exact TauCeti.pi_withDensity (fun _ : ι ↦ volume) fun i ↦
      (hρ_meas i).ennreal_ofReal
  have hprod_meas : Measurable fun x : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (ρ i (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (hρ_meas i).ennreal_ofReal.comp (measurable_pi_apply i)
  have hlt : ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ volume),
      (∏ i : ι, ENNReal.ofReal (ρ i (x i))) < ∞ :=
    ae_of_all _ fun x ↦ ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top
  rw [hpi, integral_withDensity_eq_integral_toReal_smul hprod_meas hlt]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have htoReal : (∏ i : ι, ENNReal.ofReal (ρ i (x i))).toReal = ∏ i : ι, ρ i (x i) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hρ_nn i (x i))
  dsimp only
  rw [htoReal, Complex.real_smul, Complex.ofReal_prod, mul_comm]

private lemma expectedFiniteGreen_shift {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (M : ℕ) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    expectedFiniteGreen G hd origin lam μ M ((E : ℂ) + (ε : ℂ) * I) =
      ∫ y : ↥(ballVertices G origin M) → ℝ,
        ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((ε : ℂ) * I)
            (ballRestriction G origin M (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin M), (g (y v + E / lam) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) := by
  let ι := ↥(ballVertices G origin M)
  let z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : z.im ≠ 0 := by simpa [z, Complex.add_im] using hε.ne'
  let G_tuple : (ι → ℝ) → ℂ → ℂ := fun x w ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) w
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  have hcont_z : Continuous fun x : ι → ℝ ↦ G_tuple x z :=
    continuous_finiteGreen_ofTuple G hd origin lam M hz origin origin
  have hmeas_z : Measurable fun x : ι → ℝ ↦ G_tuple x z := hcont_z.measurable
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [expectedFiniteGreen_def]
  have hrestr : ∫ ω, finiteGreen G hd origin lam M ω z origin origin ∂(andersonMeasure B μ) =
      ∫ x : ι → ℝ, G_tuple x z ∂(finiteBallMeasure B (ballVertices G origin M) fun _ ↦ μ) := by
    have hfn : (fun ω : B → ℝ ↦ finiteGreen G hd origin lam M ω z origin origin) =
        fun ω ↦ G_tuple ((ballVertices G origin M).restrict ω) z := by
      ext ω
      exact finiteGreen_eq_ofTuple G hd origin lam M ω z origin origin
    rw [hfn]
    exact integral_comp_restrict_andersonMeasure (ballVertices G origin M) μ
      hmeas_z.aestronglyMeasurable
  rw [hrestr, finiteBallMeasure_def, hμ]
  rw [integral_densityMeasure_pi_eq (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
    (fun _ ↦ hg_nn) (fun _ ↦ hg_int)]
  have hshift : ∫ x : ι → ℝ, G_tuple x z * ∏ v : ι, (g (x v) : ℂ) ∂(Measure.pi fun _ ↦ volume) =
      ∫ y : ι → ℝ, G_tuple (fun v ↦ y v + E / lam) z * ∏ v : ι, (g (y v + E / lam) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) :=
    (integral_volume_pi_shift (fun x : ι → ℝ ↦ G_tuple x z * ∏ v : ι, (g (x v) : ℂ))
      (fun _ ↦ E / lam)).symm
  rw [hshift]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hop_eq := finiteGreenOfTuple_shift G hd origin hlam M
    (fun v ↦ y v + E / lam) E ε
  have hy_eq : (fun v : ι ↦ (y v + E / lam) - E / lam) = y := by
    ext v
    ring
  rw [hy_eq] at hop_eq
  dsimp only [G_tuple]
  rw [hop_eq]

private lemma iteratedDeriv_holomorphic_slice {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {ε : ℝ} (hε : 0 < ε) :
    ∀ ℓ : ℕ, ∀ E : ℝ,
      iteratedDeriv ℓ F ((E : ℂ) + (ε : ℂ) * I) =
        iteratedDeriv ℓ (fun t : ℝ ↦ F ((t : ℂ) + (ε : ℂ) * I)) E := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hk_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F) {z : ℂ | 0 < z.im} := by
    intro k
    induction k with
    | zero => exact hF
    | succ k ih => rw [iteratedDeriv_succ]; exact DifferentiableOn.deriv ih hopen
  intro ℓ
  induction ℓ with
  | zero => intro E; simp
  | succ ℓ ih =>
    intro E
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show
      iteratedDeriv ℓ (fun t : ℝ ↦ F ((t : ℂ) + (ε : ℂ) * I)) =
        fun t : ℝ ↦ iteratedDeriv ℓ F ((t : ℂ) + (ε : ℂ) * I) from funext fun t ↦ (ih t).symm]
    have hz : (E : ℂ) + (ε : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
      change 0 < ((E : ℂ) + (ε : ℂ) * I).im
      simpa using hε
    have hhas : HasDerivAt (iteratedDeriv ℓ F)
        (deriv (iteratedDeriv ℓ F) ((E : ℂ) + (ε : ℂ) * I)) ((E : ℂ) + (ε : ℂ) * I) :=
      ((hk_diff ℓ).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (ε : ℂ) * I) 1 E := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := E)).hasDerivAt.add_const ((ε : ℂ) * I)
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv ℓ F ((t : ℂ) + (ε : ℂ) * I))
        (deriv (iteratedDeriv ℓ F) ((E : ℂ) + (ε : ℂ) * I)) E := by
      simpa [Function.comp_def, one_smul] using
        ((hhas.hasFDerivAt.restrictScalars ℝ).comp E hline.hasFDerivAt).hasDerivAt
    exact hcomp.deriv.symm

/-- Multiplicity of vertex `v` in a tuple `α : Fin ℓ → ι`. -/
def siteDerivCount {ι : Type*} [DecidableEq ι] {ℓ : ℕ} (α : Fin ℓ → ι) (v : ι) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ ↦ α i = v).card

/-- Definitional unfolding for `siteDerivCount`. -/
theorem siteDerivCount_def {ι : Type*} [DecidableEq ι] {ℓ : ℕ} (α : Fin ℓ → ι) (v : ι) :
    siteDerivCount α v = (Finset.univ.filter fun i : Fin ℓ ↦ α i = v).card := by
  rfl

lemma siteDerivCount_le {ι : Type*} [DecidableEq ι] {ℓ : ℕ} (α : Fin ℓ → ι) (v : ι) :
    siteDerivCount α v ≤ ℓ := by
  simpa [siteDerivCount_def, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) (fun i ↦ α i = v)

private lemma siteDerivCount_snoc {ι : Type*} [DecidableEq ι] {ℓ : ℕ} (α : Fin ℓ → ι)
    (w v : ι) :
    siteDerivCount (Fin.snoc α w) v = siteDerivCount α v + if w = v then 1 else 0 := by
  simp only [siteDerivCount_def]
  have hsplit : (Finset.univ.filter fun i : Fin (ℓ + 1) ↦
        Fin.snoc (α := fun _ ↦ ι) α w i = v).card =
      ((Finset.univ : Finset (Fin ℓ)).filter fun j ↦
        Fin.snoc (α := fun _ ↦ ι) α w (Fin.castSucc j) = v).card +
        if Fin.snoc (α := fun _ ↦ ι) α w (Fin.last ℓ) = v then 1 else 0 := by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rw [hsplit]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private def finSnocEquiv (ι : Type*) (ℓ : ℕ) :
    (Fin (ℓ + 1) → ι) ≃ (Fin ℓ → ι) × ι where
  toFun β := (fun j ↦ β (Fin.castSucc j), β (Fin.last ℓ))
  invFun p := Fin.snoc p.1 p.2
  left_inv β := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

private lemma siteDerivCount_zero {ι : Type*} [DecidableEq ι] (α : Fin 0 → ι) (v : ι) :
    siteDerivCount α v = 0 := by
  simp [siteDerivCount_def]

lemma tsupport_iteratedDeriv_subset {g : ℝ → ℝ} :
    ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ tsupport g
  | 0 => by simp [iteratedDeriv_zero]
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset k)

lemma hasCompactSupport_iteratedDeriv {g : ℝ → ℝ} (hg : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact
    ((subset_tsupport _).trans (tsupport_iteratedDeriv_subset k))

lemma exists_sup_bound_iteratedDeriv {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k g t| ≤ B := by
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall 0
  have hsub : ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ Set.Icc (-R) R := fun k t ht ↦ by
    have ht0 : t ∈ tsupport g := tsupport_iteratedDeriv_subset k ht
    simpa [Real.closedBall_eq_Icc] using hR ht0
  have hbd : ∀ k ≤ m, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ t : ℝ, |iteratedDeriv k g t| ≤ B_k := fun k hk ↦ by
    have hcont : Continuous (iteratedDeriv k g) :=
      hg_smooth.continuous_iteratedDeriv k (by exact_mod_cast hk)
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max B₀ 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact (Real.norm_eq_abs _ ▸ hB₀ t ht).trans (le_max_left _ _)
    · have hz : iteratedDeriv k g t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        ht (hsub k hm)
      simp [hz]
  choose B_fun hB_nn hB_le using fun k : {k : ℕ // k ≤ m} ↦ hbd k.1 k.2
  refine ⟨∑ k ∈ (Finset.range (m + 1)).attach,
      B_fun ⟨k.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)⟩,
    Finset.sum_nonneg fun k _ ↦ hB_nn ⟨k.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)⟩,
    fun k hk t ↦ ?_⟩
  have hk_mem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  refine (hB_le ⟨k, hk⟩ t).trans ?_
  exact Finset.single_le_sum
    (fun j _ ↦ hB_nn ⟨j.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)⟩)
    (Finset.mem_attach (Finset.range (m + 1)) ⟨k, hk_mem⟩)

private lemma hasDerivAt_prod_iteratedDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} {m : ℕ} (hg_smooth : ContDiff ℝ m g) {ℓ : ℕ} (hℓ : ℓ < m)
    (α : Fin ℓ → ι) (y : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + s) : ℝ) : ℂ))
      (∑ w : ι, ∏ v : ι,
        ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g (y v + t) : ℝ) : ℂ))
      t := by
  have hfactor : ∀ v : ι, HasDerivAt
      (fun s : ℝ ↦ ((iteratedDeriv (siteDerivCount α v) g (y v + s) : ℝ) : ℂ))
      ((iteratedDeriv (siteDerivCount α v + 1) g (y v + t) : ℝ) : ℂ) t := fun v ↦ by
    have hk_lt : siteDerivCount α v < m := (siteDerivCount_le α v).trans_lt hℓ
    have hdiff_g : DifferentiableAt ℝ (iteratedDeriv (siteDerivCount α v) g) (y v + t) :=
      (hg_smooth.differentiable_iteratedDeriv (siteDerivCount α v)
        (by exact_mod_cast hk_lt)) (y v + t)
    have hadd : HasDerivAt (fun s : ℝ ↦ y v + s) 1 t := (hasDerivAt_id t).const_add (y v)
    have hreal : HasDerivAt (fun s : ℝ ↦ iteratedDeriv (siteDerivCount α v) g (y v + s))
        (iteratedDeriv (siteDerivCount α v + 1) g (y v + t)) t := by
      rw [iteratedDeriv_succ]
      simpa [Function.comp_def, one_smul] using hdiff_g.hasDerivAt.comp t hadd
    exact hreal.ofReal_comp
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι))
    fun v _ ↦ hfactor v
  refine hprod.congr_deriv ?_
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [smul_eq_mul]
  have hw_term : ((iteratedDeriv (siteDerivCount (Fin.snoc α w) w) g (y w + t) : ℝ) : ℂ) =
      ((iteratedDeriv (siteDerivCount α w + 1) g (y w + t) : ℝ) : ℂ) := by
    simp only [siteDerivCount_snoc α w w, ↓reduceIte]
  have hother : ∏ v ∈ Finset.univ.erase w,
      ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g (y v + t) : ℝ) : ℂ) =
      ∏ v ∈ Finset.univ.erase w,
        ((iteratedDeriv (siteDerivCount α v) g (y v + t) : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : w ≠ v := (Finset.mem_erase.mp hv).1.symm
    simp only [siteDerivCount_snoc α w v, ite_eq_right hne, add_zero]
  rw [mul_comm, ← hw_term, ← hother]
  exact Finset.mul_prod_erase Finset.univ
    (fun v ↦ ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g (y v + t) : ℝ) : ℂ))
    (Finset.mem_univ w)

private lemma integrable_green_prod_iteratedDeriv {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (M : ℕ) {g : ℝ → ℝ} {m : ℕ} (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (hℓ : ℓ ≤ m) (α : Fin ℓ → ↥(ballVertices G origin M))
    (E : ℝ) :
    Integrable (fun y : ↥(ballVertices G origin M) → ℝ ↦
      ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((ε : ℂ) * I)
          (ballRestriction G origin M (delta B origin)))⟫_ℂ *
        ∏ v : ↥(ballVertices G origin M),
          ((iteratedDeriv (siteDerivCount α v) g (y v + E / lam) : ℝ) : ℂ))
      (Measure.pi fun _ ↦ volume) := by
  let ι := ↥(ballVertices G origin M)
  have hzε : ((ε : ℂ) * I).im ≠ 0 := by simpa using hε.ne'
  let G_fn : (ι → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((ε : ℂ) * I)
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  have hG_meas : AEStronglyMeasurable G_fn (Measure.pi fun _ : ι ↦ volume) :=
    (continuous_finiteGreen_ofTuple G hd origin lam M hzε origin
      origin).measurable.aestronglyMeasurable
  have hG_bdd : ∀ y : ι → ℝ, ‖G_fn y‖ ≤ ε⁻¹ := fun y ↦ by
    have hle := norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam M y hzε
    have him : |((ε : ℂ) * I).im| = ε := by simp [abs_of_pos hε]
    rwa [him] at hle
  have hfac_int : ∀ v : ι, Integrable (fun t : ℝ ↦
      iteratedDeriv (siteDerivCount α v) g (t + E / lam)) volume := fun v ↦ by
    have hk_le : siteDerivCount α v ≤ m := (siteDerivCount_le α v).trans hℓ
    have hcont : Continuous (iteratedDeriv (siteDerivCount α v) g) :=
      hg_smooth.continuous_iteratedDeriv (siteDerivCount α v) (by exact_mod_cast hk_le)
    have hsupp := hasCompactSupport_iteratedDeriv hg_supp (siteDerivCount α v)
    exact (hcont.integrable_of_hasCompactSupport hsupp).comp_add_right (E / lam)
  exact (integrable_density_prod
    (fun v t ↦ iteratedDeriv (siteDerivCount α v) g (t + E / lam)) hfac_int).bdd_mul
    hG_meas (ae_of_all _ hG_bdd)

private lemma iteratedDeriv_expectedFiniteGreen_slice_sum {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ ℓ : ℕ, ℓ ≤ m → ∀ E : ℝ,
      iteratedDeriv ℓ (fun t : ℝ ↦
        expectedFiniteGreen G hd origin lam μ M ((t : ℂ) + (ε : ℂ) * I)) E =
        ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ↥(ballVertices G origin M),
          ∫ y : ↥(ballVertices G origin M) → ℝ,
            ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
              (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((ε : ℂ) * I)
                (ballRestriction G origin M (delta B origin)))⟫_ℂ *
              ∏ v : ↥(ballVertices G origin M),
                ((iteratedDeriv (siteDerivCount α v) g (y v + E / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by
  let ι := ↥(ballVertices G origin M)
  let G_fn : (ι → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((ε : ℂ) * I)
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  have hzε : ((ε : ℂ) * I).im ≠ 0 := by simpa using hε.ne'
  have hG_bdd : ∀ y : ι → ℝ, ‖G_fn y‖ ≤ ε⁻¹ := fun y ↦ by
    have hle := norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam M y hzε
    have him : |((ε : ℂ) * I).im| = ε := by simp [abs_of_pos hε]
    rwa [him] at hle
  obtain ⟨B_g, hBg_nn, hBg_le⟩ := exists_sup_bound_iteratedDeriv hg_smooth hg_supp
  obtain ⟨R_g, hRg⟩ := hg_supp.isCompact.isBounded.subset_closedBall 0
  have hsupp_sub : ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ Set.Icc (-R_g) R_g := fun k t ht ↦ by
    simpa [Real.closedBall_eq_Icc] using hRg (tsupport_iteratedDeriv_subset k ht)
  let R : ℝ := max R_g 0
  have hsupp_R : ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ Set.Icc (-R) R := fun k t ht ↦ by
    have hmem := hsupp_sub k ht
    exact ⟨(neg_le_neg (le_max_left R_g 0)).trans hmem.1, hmem.2.trans (le_max_left R_g 0)⟩
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ E
    simp only [iteratedDeriv_zero, pow_zero, one_mul, Fintype.sum_unique, siteDerivCount_zero]
    exact expectedFiniteGreen_shift G hd origin hlam hg_smooth.continuous hg_supp hg_nn hμ M E hε
  | succ ℓ ih =>
    intro hℓ E₀
    have ih' : iteratedDeriv ℓ (fun t : ℝ ↦
        expectedFiniteGreen G hd origin lam μ M ((t : ℂ) + (ε : ℂ) * I)) =
        fun t : ℝ ↦ ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ι,
          ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + t / lam) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume) :=
      funext fun t ↦ ih (Nat.le_of_succ_le hℓ) t
    rw [iteratedDeriv_succ, ih']
    let s : Set ℝ := Set.Ioo (E₀ - 1) (E₀ + 1)
    have hs : s ∈ 𝓝 E₀ := Ioo_mem_nhds (by linarith) (by linarith)
    let box_bound : ℝ :=
      ε⁻¹ * (B_g ^ (Fintype.card ι)) * (lam : ℝ)⁻¹
    have hterm_deriv : ∀ α : Fin ℓ → ι,
        HasDerivAt (fun t : ℝ ↦ ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + t / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume))
          (∑ w : ι, (lam : ℂ)⁻¹ * ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + E₀ / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume)) E₀ := fun α ↦ by
      let F : ℝ → (ι → ℝ) → ℂ := fun t y ↦
        G_fn y * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + t / lam) : ℝ) : ℂ)
      let F' : ℝ → (ι → ℝ) → ℂ := fun t y ↦
        (lam : ℂ)⁻¹ * (G_fn y * ∑ w : ι,
          ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g (y v + t / lam) : ℝ) : ℂ))
      let M_box : ℝ := R + (|E₀| + 1) / lam
      let ind : (ι → ℝ) → ℝ :=
        (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-M_box) M_box).indicator
          fun _ ↦ ((Fintype.card ι : ℝ) * box_bound)
      have hF_int : ∀ t : ℝ, Integrable (F t) (Measure.pi fun _ : ι ↦ volume) := fun t ↦
        integrable_green_prod_iteratedDeriv G hd origin M hg_smooth hg_supp hε ℓ
          (Nat.le_of_succ_le hℓ) α t
      have hF_meas : ∀ᶠ t in 𝓝 E₀,
          AEStronglyMeasurable (F t) (Measure.pi fun _ : ι ↦ volume) :=
        Eventually.of_forall fun t ↦ (hF_int t).aestronglyMeasurable
      have hF'_int_at : ∀ t : ℝ, Integrable (F' t) (Measure.pi fun _ : ι ↦ volume) := fun t ↦ by
        have hsum : Integrable (fun y : ι → ℝ ↦ ∑ w : ι, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + t / lam) : ℝ) : ℂ))
            (Measure.pi fun _ : ι ↦ volume) :=
          integrable_finsetSum Finset.univ fun w _ ↦
            integrable_green_prod_iteratedDeriv G hd origin M hg_smooth hg_supp hε (ℓ + 1)
              hℓ (Fin.snoc α w) t
        simpa only [F', Finset.mul_sum] using hsum.const_mul (lam : ℂ)⁻¹
      have hF'_meas : AEStronglyMeasurable (F' E₀) (Measure.pi fun _ : ι ↦ volume) :=
        (hF'_int_at E₀).aestronglyMeasurable
      have hInd_int : Integrable ind (Measure.pi fun _ : ι ↦ volume) := by
        have hbox_meas : MeasurableSet (Set.pi Set.univ fun _ : ι ↦ Set.Icc (-M_box) M_box) :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        rw [integrable_indicator_iff hbox_meas]
        refine integrableOn_const (C := (Fintype.card ι : ℝ) * box_bound) ?_
        rw [Measure.pi_pi]
        refine (ENNReal.prod_lt_top fun _ _ ↦ ?_).ne
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have h_bound : ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ volume), ∀ t ∈ s, ‖F' t y‖ ≤ ind y :=
        ae_of_all _ fun y t ht ↦ by
          have ht_abs : |t| ≤ |E₀| + 1 := abs_le.mpr
            ⟨by linarith [ht.1, neg_abs_le E₀], by linarith [ht.2, le_abs_self E₀]⟩
          by_cases hy_mem : y ∈ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-M_box) M_box
          · dsimp only [ind]
            rw [Set.indicator_of_mem hy_mem]
            have hterm_norm : ∀ w : ι,
                ‖∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
                  (y v + t / lam) : ℝ) : ℂ)‖ ≤ B_g ^ (Fintype.card ι) := fun w ↦ by
              rw [norm_prod]
              refine (Finset.prod_le_prod₀ (g := fun _ : ι ↦ B_g)
                (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_).trans_eq ?_
              · rw [Complex.norm_real, Real.norm_eq_abs]
                exact hBg_le _ ((siteDerivCount_le (Fin.snoc α w) v).trans hℓ) _
              · simp
            calc ‖F' t y‖
                = (lam : ℝ)⁻¹ * (‖G_fn y‖ * ‖∑ w : ι, ∏ v : ι,
                    ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
                      (y v + t / lam) : ℝ) : ℂ)‖) := by
                  dsimp only [F']
                  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le]
              _ ≤ (lam : ℝ)⁻¹ * (ε⁻¹ * ((Fintype.card ι : ℝ) * B_g ^ Fintype.card ι)) := by
                  gcongr
                  · exact hG_bdd y
                  · exact (norm_sum_le _ _).trans
                      ((Finset.sum_le_sum fun w _ ↦ hterm_norm w).trans_eq (by simp))
              _ = (Fintype.card ι : ℝ) * box_bound := by
                  dsimp only [box_bound]
                  ring
          · dsimp only [ind]
            rw [Set.indicator_of_notMem hy_mem]
            simp only [Set.mem_univ_pi, not_forall] at hy_mem
            obtain ⟨v₀, hv₀⟩ := hy_mem
            have hzero_term : ∀ w : ι,
                ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v₀) g
                  (y v₀ + t / lam) : ℝ) : ℂ) = 0 :=
              fun w ↦ by
                have hnot : y v₀ + t / lam ∉ Set.Icc (-R) R := fun hmem ↦ by
                  have h1 : |y v₀ + t / lam| ≤ R := abs_le.mpr hmem
                  have h2 : |t / lam| ≤ (|E₀| + 1) / lam := by
                    rw [abs_div, abs_of_pos hlam]
                    exact div_le_div_of_nonneg_right ht_abs hlam.le
                  have h3 : |y v₀| ≤ M_box := by
                    have htri := abs_add_le (y v₀ + t / lam) (-(t / lam))
                    have hsub : y v₀ + t / lam + -(t / lam) = y v₀ := by ring
                    rw [hsub, abs_neg] at htri
                    exact htri.trans (add_le_add h1 h2)
                  exact hv₀ (abs_le.mp h3)
                have hg0 : iteratedDeriv (siteDerivCount (Fin.snoc α w) v₀) g
                    (y v₀ + t / lam) = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (hsupp_R _ hmem)
                simp [hg0]
            have hF'0 : F' t y = 0 := by
              have hprod0 : ∀ w : ι, (∏ v : ι,
                  ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
                    (y v + t / lam) : ℝ) : ℂ)) = 0 :=
                fun w ↦ Finset.prod_eq_zero (Finset.mem_univ v₀) (hzero_term w)
              simp [F', hprod0]
            rw [hF'0, norm_zero]
      have h_diff : ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ volume), ∀ t ∈ s,
          HasDerivAt (fun x ↦ F x y) (F' t y) t := ae_of_all _ fun y t _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ x / lam) lam⁻¹ t := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const lam
        have h0 := (hasDerivAt_prod_iteratedDeriv hg_smooth (Nat.lt_of_succ_le hℓ) α y
          (t / lam)).scomp t hlin
        have hcomp : HasDerivAt (fun x : ℝ ↦ ∏ v : ι,
              ((iteratedDeriv (siteDerivCount α v) g (y v + x / lam) : ℝ) : ℂ))
            ((lam : ℂ)⁻¹ * ∑ w : ι, ∏ v : ι,
              ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g (y v + t / lam) : ℝ) : ℂ)) t := by
          refine h0.congr_deriv ?_
          rw [Complex.real_smul]
          push_cast
          rfl
        have hcomp' : HasDerivAt (fun x : ℝ ↦ G_fn y *
              ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + x / lam) : ℝ) : ℂ))
            (G_fn y * ((lam : ℂ)⁻¹ * ∑ w : ι, ∏ v : ι,
              ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
                (y v + t / lam) : ℝ) : ℂ))) t :=
          hcomp.const_mul (G_fn y)
        refine hcomp'.congr_deriv ?_
        dsimp only [F']
        ring
      have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hF_int E₀)
        hF'_meas h_bound hInd_int h_diff).2
      refine hdom.congr_deriv ?_
      have hsum_F' : ∫ y : ι → ℝ, F' E₀ y ∂(Measure.pi fun _ : ι ↦ volume) =
          (lam : ℂ)⁻¹ * ∑ w : ι, ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + E₀ / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ : ι ↦ volume) := by
        have hint_w : ∀ w ∈ (Finset.univ : Finset ι), Integrable (fun y : ι → ℝ ↦ G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + E₀ / lam) : ℝ) : ℂ)) (Measure.pi fun _ : ι ↦ volume) := fun w _ ↦
          integrable_green_prod_iteratedDeriv G hd origin M hg_smooth hg_supp hε (ℓ + 1)
            hℓ (Fin.snoc α w) E₀
        have hcongr : (fun y : ι → ℝ ↦ F' E₀ y) = fun y ↦ (lam : ℂ)⁻¹ *
            ∑ w ∈ (Finset.univ : Finset ι), G_fn y *
              ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
                (y v + E₀ / lam) : ℝ) : ℂ) := by
          ext y
          simp only [F', Finset.mul_sum]
        rw [hcongr, integral_const_mul, integral_finsetSum _ hint_w]
      simpa only [Finset.mul_sum] using hsum_F'
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ι,
          ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + t / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume))
        (((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ι, ∑ w : ι, (lam : ℂ)⁻¹ *
          ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + E₀ / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume)) E₀ := by
      simpa only [Finset.sum_apply] using
        (HasDerivAt.sum (u := Finset.univ) fun α _ ↦ hterm_deriv α).const_mul _
    rw [hsum_deriv.deriv]
    have hreidx : (∑ α : Fin ℓ → ι, ∑ w : ι, (lam : ℂ)⁻¹ *
          ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount (Fin.snoc α w) v) g
              (y v + E₀ / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume)) =
        (lam : ℂ)⁻¹ * ∑ β : Fin (ℓ + 1) → ι,
          ∫ y : ι → ℝ, G_fn y *
            ∏ v : ι, ((iteratedDeriv (siteDerivCount β v) g (y v + E₀ / lam) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by
      rw [← Finset.sum_product']
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (finSnocEquiv ι ℓ).symm _ _ fun _ ↦ rfl
    rw [hreidx, ← mul_assoc, ← pow_succ]

/-- Energy-shift derivative expansion: for `0 < lam`, `μ = densityMeasure g`
with `g ∈ C^m_c(ℝ)`, `0 ≤ g`, `ℓ ≤ m`, and `0 < z.im`,
`iteratedDeriv ℓ (expectedFiniteGreen ... M) z` equals `(lam : ℂ)⁻¹ ^ ℓ` times the sum over
`α : Fin ℓ → ↥(ballVertices G origin M)` of the finite-volume Green's function integrated against
`∏ v, iteratedDeriv (siteDerivCount α v) g (x v)`. -/
theorem iteratedDeriv_expectedFiniteGreen_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (M : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ m) {z : ℂ} (hz : 0 < z.im) :
    iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ M) z =
      ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ↥(ballVertices G origin M),
        ∫ x : ↥(ballVertices G origin M) → ℝ,
          ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
              (ballRestriction G origin M (delta B origin)))⟫_ℂ *
            ∏ v : ↥(ballVertices G origin M),
              ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume) := by
  let ι := ↥(ballVertices G origin M)
  have hz_eq : z = ((z.re : ℝ) : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  have hslice := iteratedDeriv_holomorphic_slice
    (differentiableOn_expectedFiniteGreen G hd origin lam μ M) hz ℓ z.re
  rw [← hz_eq] at hslice
  rw [hslice, iteratedDeriv_expectedFiniteGreen_slice_sum G hd origin hlam hg_smooth hg_supp
    hg_nn hμ M hz ℓ hℓ z.re]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let G₀ : (ι → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M y) ((z.im : ℂ) * I)
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  have hshift := integral_volume_pi_shift
    (fun x : ι → ℝ ↦ G₀ (fun v ↦ x v - z.re / lam) *
      ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ))
    (fun _ ↦ z.re / lam)
  have hsub : ∀ y : ι → ℝ, (fun v : ι ↦ (y v + z.re / lam) - z.re / lam) = y := fun y ↦ by
    ext v; ring
  have hshift' : ∫ y : ι → ℝ, G₀ y *
        ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (y v + z.re / lam) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      ∫ x : ι → ℝ, G₀ (fun v ↦ x v - z.re / lam) *
        ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) := by
    simpa [hsub] using hshift
  rw [hshift']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hop := finiteGreenOfTuple_shift G hd origin hlam M x z.re z.im
  rw [← hz_eq] at hop
  dsimp only [G₀]
  rw [← hop]

end EnergyShiftDerivative

end Papers.arxiv_2204_08660
