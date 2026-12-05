module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic

import TauCeti.Analysis.Calculus.Gradient

/-!
# Benchmark Statistical and Physics Target Models for `arXiv:2206.07202`

Formalizes the three target distributions and conservative drift fields studied in Section 4 of
Ruzayqat, Chada, and Jasra, *Unbiased Estimation Using Underdamped Langevin Dynamics*
(`arXiv:2206.07202`, `ub_under_damped_06_10.tex`): Bayesian
logistic regression, the quartic double-well potential, and the 3D periodic lattice
Ginzburg–Landau model. All proofs rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* `ub_under_damped_06_10.tex:683`: `positionGibbsDensity_of_two_mul_eq_sq`.
* `ub_under_damped_06_10.tex:685-708` (Section 4.1 BLR): `logisticLink`, `blrPrecisionMatrix`,
  `blrPotential`, `blrGrad`, `hasGradientAt_blrPotential`,
  `integrable_positionGibbsDensity_blrPotential`.
* `ub_under_damped_06_10.tex:709-720` (Section 4.2 Double-Well): `doubleWellPotential`,
  `doubleWellGrad`, `hasGradientAt_doubleWellPotential`,
  `measureEval_coord_underdampedGibbsMeasure_doubleWellPotential`.
* `ub_under_damped_06_10.tex:723-762` (Section 4.3 Ginzburg–Landau): `GLLattice`,
  `glLatticePotential`, `glDiscreteNegLaplacian`, `glLatticeGrad`,
  `hasGradientAt_glLatticePotential`, `glLattice_benchmark_instantiation`.
-/

public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### 0. Shared Coercivity, Normalizability, and Reflection-Symmetry Infrastructure -/

/-- Under $2\kappa = \sigma^2$ ($\sigma \neq 0$), `positionGibbsDensity U κ σ x` equals
$\exp(-U(x))$. -/
theorem positionGibbsDensity_of_two_mul_eq_sq {ι : Type*} (U : EuclideanSpace ℝ ι → ℝ)
    {κ σ : ℝ} (hscale : 2 * κ = σ ^ 2) (hσ : σ ≠ 0) (x : EuclideanSpace ℝ ι) :
    positionGibbsDensity U κ σ x = Real.exp (-U x) := by
  rw [positionGibbsDensity_def, hscale, div_self (pow_ne_zero 2 hσ), neg_one_mul]

section GradientHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} {f' : α → E} {x : E}
    (hf : ∀ a ∈ s, HasGradientAt (f a) (f' a) x) :
    HasGradientAt (fun y ↦ ∑ a ∈ s, f a y) (∑ a ∈ s, f' a) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt
private lemma hasGradientAt_add {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private lemma hasGradientAt_sub {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt
private lemma hasGradientAt_neg {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ -f y) (-f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hf.hasFDerivAt.neg
private lemma hasGradientAt_const_mul {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  simpa [Function.comp_def] using ((hasDerivAt_id _).const_mul c).comp_hasGradientAt (g := f) hf
private lemma hasGradientAt_inner_const (v x : E) : HasGradientAt (fun y ↦ ⟪y, v⟫) v x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y : E ↦ ⟪y, v⟫) =
    fun y ↦ (InnerProductSpace.toDual ℝ E v) y by ext y; simp [real_inner_comm]]
  exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt

end GradientHelpers

private lemma continuous_positionGibbsDensity {ι : Type*} {U : EuclideanSpace ℝ ι → ℝ}
    (hU : Continuous U) (κ σ : ℝ) : Continuous (positionGibbsDensity U κ σ) := by
  rw [funext (positionGibbsDensity_def U κ σ)]
  exact Real.continuous_exp.comp (continuous_const.mul hU)

section EuclideanHelpers
variable {ι : Type*} [Fintype ι]

private lemma hasGradientAt_half_quadForm {Λ : Matrix ι ι ℝ} (hΛ : Λ.IsSymm)
    (α : EuclideanSpace ℝ ι) :
    HasGradientAt (fun β : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪β, WithLp.toLp 2 (Λ *ᵥ β.ofLp)⟫)
      (WithLp.toLp 2 (Λ *ᵥ α.ofLp)) α := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Λ
  have hL : ∀ β : EuclideanSpace ℝ ι, L β = WithLp.toLp 2 (Λ *ᵥ β.ofLp) := fun β ↦ by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hsymm : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫ := fun u v ↦ by
    simpa [L] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr (by simpa using hΛ)) u v
  have hraw : HasFDerivAt (fun β : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪β, L β⟫)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (α, L α)).comp
        ((ContinuousLinearMap.id ℝ _).prod L))) α :=
    ((hasFDerivAt_id α).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [show (fun β : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪β, WithLp.toLp 2 (Λ *ᵥ β.ofLp)⟫) =
    fun β ↦ (1 / 2 : ℝ) * ⟪β, L β⟫ by ext β; rw [hL]]
  refine hraw.congr_fderiv ?_; ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← hsymm α h, real_inner_comm (L α) h, hL α]; ring

private lemma exists_pos_quad_lower_bound_of_posDef {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ α : EuclideanSpace ℝ ι, c * ‖α‖ ^ 2 ≤ ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫ := by
  classical
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Λ
    have hL : ∀ β : EuclideanSpace ℝ ι, L β = WithLp.toLp 2 (Λ *ᵥ β.ofLp) := fun β ↦ by
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, L u⟫
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (Continuous.inner (𝕜 := ℝ) continuous_id L.continuous).continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀S
      simp [WithLp.ofLp_injective 2 h0] at h1
    have hqu₀_pos : 0 < q u₀ := by
      dsimp only [q]; rw [hL, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
        star_trivial, dotProduct_comm]
      exact hΛ.dotProduct_mulVec_pos hu₀_ne
    refine ⟨q u₀, hqu₀_pos, fun α ↦ ?_⟩
    by_cases hα : α = 0
    · simp [hα]
    · have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hle : q u₀ ≤ q (‖α‖⁻¹ • α) := hu₀_min (by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hn.ne'])
      have hsc : q (‖α‖⁻¹ • α) = (‖α‖ ^ 2)⁻¹ * ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫ := by
        dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hL]; ring
      have hmul := mul_le_mul_of_nonneg_left (hsc ▸ hle) (sq_nonneg ‖α‖)
      rwa [mul_comm (‖α‖ ^ 2), mul_inv_cancel_left₀ (pow_ne_zero 2 hn.ne')] at hmul
  · rw [not_nonempty_iff] at hne
    exact ⟨1, zero_lt_one, fun α ↦ by simp [Subsingleton.elim α 0]⟩

private lemma integrable_positionGibbsDensity_of_quad_lower_bound
    {U : EuclideanSpace ℝ ι → ℝ} (hU_cont : Continuous U) (c B : ℝ) {κ σ : ℝ}
    (hc : 0 < c) (hbound : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 - B ≤ U x)
    (hκ : 0 < κ) (hσ : 0 < σ) : Integrable (positionGibbsDensity U κ σ) volume := by
  let β : ℝ := 2 * κ / σ ^ 2
  refine ((integrable_positionGibbsDensity_hmcHarmonicPotential (by positivity : 0 < 2 * c * κ)
    hσ).const_mul (Real.exp (β * B))).mono'
    (continuous_positionGibbsDensity hU_cont κ σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (positionGibbsDensity_nonneg U κ σ x), positionGibbsDensity_def,
    positionGibbsDensity_def, hmcHarmonicPotential_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_left (hbound x) (by positivity : 0 ≤ β)
  linarith [show β * B + -(2 * (2 * c * κ) / σ ^ 2) * (1 / 2 * ‖x‖ ^ 2) =
    -(β * (c * ‖x‖ ^ 2 - B)) by dsimp only [β]; ring]

private lemma integrable_coord_positionGibbsMeasure_of_quad_lower_bound
    {U : EuclideanSpace ℝ ι → ℝ} (hU_cont : Continuous U) (c B : ℝ) {κ σ : ℝ}
    (hc : 0 < c) (hbound : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 - B ≤ U x)
    (hκ : 0 < κ) (hσ : 0 < σ) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (positionGibbsMeasure U κ σ) := by
  let φ := positionGibbsDensity U κ σ
  let w : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hφ_int := integrable_positionGibbsDensity_of_quad_lower_bound hU_cont c B hc hbound hκ hσ
  have hφ_cont : Continuous φ := continuous_positionGibbsDensity hU_cont κ σ
  have hw_ne0 : ∫⁻ x, w x ≠ 0 := fun h0 ↦ by
    have hpos := integral_positionGibbsDensity_pos hφ_int
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      (positionGibbsDensity_nonneg U κ σ)) hφ_cont.aestronglyMeasurable, h0] at hpos
    simp at hpos
  rw [positionGibbsMeasure_def, normalizedDensityMeasure_def]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hw_ne0)
  rw [integrable_withDensity_iff hφ_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let a : ℝ := c * κ / σ ^ 2
  have ha : 0 < a := by positivity
  let C : ℝ := (1 + a⁻¹) * Real.exp ((2 * κ / σ ^ 2) * B)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i * (w x).toReal) volume := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ x i * (w x).toReal) = fun x ↦ x i * φ x by
      ext x; rw [ENNReal.toReal_ofReal (positionGibbsDensity_nonneg U κ σ x)]]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul hφ_cont).aestronglyMeasurable
  refine ((integrable_positionGibbsDensity_hmcHarmonicPotential (mul_pos hc hκ) hσ).const_mul
    C).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (positionGibbsDensity_nonneg U κ σ x), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (positionGibbsDensity_nonneg U κ σ x)]
  have hx_bd : |x i| ≤ (1 + a⁻¹) * Real.exp (a * ‖x‖ ^ 2) := by
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * ‖x‖ ^ 2))
      (by positivity : 0 ≤ 1 + a⁻¹)
    nlinarith [inv_mul_cancel₀ ha.ne', inv_nonneg.mpr ha.le, norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  have hφ_bd : φ x ≤ Real.exp ((2 * κ / σ ^ 2) * B - 2 * a * ‖x‖ ^ 2) := by
    dsimp only [φ]; rw [positionGibbsDensity_def]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (hbound x) (by positivity : 0 ≤ 2 * κ / σ ^ 2)
    linarith [show (2 * κ / σ ^ 2) * B - 2 * a * ‖x‖ ^ 2 =
      -((2 * κ / σ ^ 2) * (c * ‖x‖ ^ 2 - B)) by dsimp only [a]; ring]
  have hprod := mul_le_mul hx_bd hφ_bd (positionGibbsDensity_nonneg U κ σ x) (by positivity)
  rwa [show ((1 + a⁻¹) * Real.exp (a * ‖x‖ ^ 2)) *
      Real.exp ((2 * κ / σ ^ 2) * B - 2 * a * ‖x‖ ^ 2) =
      C * positionGibbsDensity hmcHarmonicPotential (c * κ) σ x by
    rw [positionGibbsDensity_def, hmcHarmonicPotential_def]
    dsimp only [C, a]; simp only [mul_assoc, ← Real.exp_add]; congr 2; ring] at hprod

private lemma measureEval_odd_positionGibbsMeasure_eq_zero {U : EuclideanSpace ℝ ι → ℝ}
    (hU_cont : Continuous U) (hU_even : ∀ x : EuclideanSpace ℝ ι, U (-x) = U x) (κ σ : ℝ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ_odd : ∀ x : EuclideanSpace ℝ ι, φ (-x) = -φ x) :
    measureEval (positionGibbsMeasure U κ σ) φ = 0 := by
  let w : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (positionGibbsDensity U κ σ x)
  rw [measureEval_apply, positionGibbsMeasure_def, normalizedDensityMeasure_def,
    integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
      (continuous_positionGibbsDensity hU_cont κ σ).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ (w x).toReal • φ x
  have hg_odd : ∀ x : EuclideanSpace ℝ ι, g (-x) = -g x := fun x ↦ by
    dsimp only [g, w]
    rw [positionGibbsDensity_def, hU_even x, ← positionGibbsDensity_def, hφ_odd x, smul_neg]
  have hpres :=
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι))).integral_comp
      (MeasurableEquiv.neg (EuclideanSpace ℝ ι)).measurableEmbedding g
  have hneg : ∫ x, g (-x) ∂(volume : Measure (EuclideanSpace ℝ ι)) = -∫ x, g x ∂volume := by
    simp_rw [hg_odd]; exact integral_neg g
  change ((∫⁻ x, w x)⁻¹).toReal • ∫ x, g x ∂volume = 0
  rw [show ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ ι)) = 0 by linarith, smul_zero]
private lemma measureEval_odd_underdampedGibbsMeasure_eq_zero {U : EuclideanSpace ℝ ι → ℝ}
    (hU_cont : Continuous U) (hU_even : ∀ x : EuclideanSpace ℝ ι, U (-x) = U x) {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (hint : Integrable (positionGibbsDensity U κ σ) volume)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ_odd : ∀ x : EuclideanSpace ℝ ι, φ (-x) = -φ x) :
    measureEval (underdampedGibbsMeasure U κ σ) (fun u ↦ φ u.1) = 0 := by
  rw [measureEval_apply, integral_fst_underdampedGibbsMeasure hκ hσ hint φ, ← measureEval_apply]
  exact measureEval_odd_positionGibbsMeasure_eq_zero hU_cont hU_even κ σ φ hφ_odd
private lemma integral_underdampedGenerator_eq_zero_of_hasGradientAt
    {U : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : ∀ x, HasGradientAt U (g x) x) (hU : ContDiff ℝ 1 U) (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : PhaseSpace ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (-g) κ σ f p ∂(underdampedGibbsMeasure U κ σ) = 0 := by
  rw [← gradient_eq hg]
  exact integral_underdampedGenerator_underdampedGibbsMeasure_eq_zero κ hσ hU hf hfc

end EuclideanHelpers

/-! ### 1. Bayesian Logistic Regression Model -/

/-- Logistic link function $\rho(w) = e^w / (1 + e^w)$ mapping $\mathbb{R}$ into $(0, 1)$. -/
noncomputable def logisticLink (w : ℝ) : ℝ := Real.exp w / (1 + Real.exp w)
lemma logisticLink_def : logisticLink = fun w : ℝ ↦ Real.exp w / (1 + Real.exp w) := by rfl
@[simp] lemma logisticLink_apply (w : ℝ) :
    logisticLink w = Real.exp w / (1 + Real.exp w) := by rfl

theorem logisticLink_eq_sigmoid (w : ℝ) : logisticLink w = Real.sigmoid w := by
  rw [logisticLink_apply, Real.sigmoid_def]
  have hden1 : 1 + Real.exp w ≠ 0 := by linarith [Real.exp_pos w]
  have hden2 : 1 + Real.exp (-w) ≠ 0 := by linarith [Real.exp_pos (-w)]
  field_simp [hden1, hden2]; rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring
theorem logisticLink_pos (w : ℝ) : 0 < logisticLink w := by
  rw [logisticLink_eq_sigmoid]; exact Real.sigmoid_pos w
theorem logisticLink_lt_one (w : ℝ) : logisticLink w < 1 := by
  rw [logisticLink_eq_sigmoid]; exact Real.sigmoid_lt_one w
theorem hasDerivAt_log_one_add_exp (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t)) (logisticLink w) w := by
  simpa [logisticLink_apply, div_eq_mul_inv] using
    ((Real.hasDerivAt_exp w).const_add 1).log (by linarith [Real.exp_pos w])

/-- Empirical prior precision matrix $\Sigma_\alpha^{-1} = n^{-1} \sum_k x_k x_k^\top$. -/
noncomputable def blrPrecisionMatrix {n : ℕ} {ι : Type*}
    (x : Fin n → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.vecMulVec (x k).ofLp (x k).ofLp
lemma blrPrecisionMatrix_def {n : ℕ} {ι : Type*} (x : Fin n → EuclideanSpace ℝ ι) :
    blrPrecisionMatrix x =
      (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.vecMulVec (x k).ofLp (x k).ofLp := by rfl
@[simp] lemma blrPrecisionMatrix_apply {n : ℕ} {ι : Type*} (x : Fin n → EuclideanSpace ℝ ι)
    (i j : ι) : blrPrecisionMatrix x i j = (n : ℝ)⁻¹ * ∑ k : Fin n, x k i * x k j := by
  simp [blrPrecisionMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem isSymm_blrPrecisionMatrix {n : ℕ} {ι : Type*} (x : Fin n → EuclideanSpace ℝ ι) :
    (blrPrecisionMatrix x).IsSymm := by ext i j; simp [mul_comm]
theorem posSemidef_blrPrecisionMatrix {n : ℕ} {ι : Type*} [Finite ι]
    (x : Fin n → EuclideanSpace ℝ ι) : (blrPrecisionMatrix x).PosSemidef := by
  cases nonempty_fintype ι; rw [blrPrecisionMatrix_def]
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).smul (by positivity)
  simpa using Matrix.posSemidef_vecMulVec_self_star (x k).ofLp

section BLRFintype
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Bayesian logistic regression negative log-posterior potential $U(\alpha)$. -/
noncomputable def blrPotential (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (Λ : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : ℝ :=
  -∑ k : Fin n, (y k * ⟪α, x k⟫ - Real.log (1 + Real.exp ⟪α, x k⟫)) +
    (1 / 2 : ℝ) * ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫
lemma blrPotential_def (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (Λ : Matrix ι ι ℝ) :
    blrPotential x y Λ = fun α : EuclideanSpace ℝ ι ↦
      -∑ k : Fin n, (y k * ⟪α, x k⟫ - Real.log (1 + Real.exp ⟪α, x k⟫)) +
        (1 / 2 : ℝ) * ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫ := by rfl
@[simp] lemma blrPotential_apply (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (Λ : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    blrPotential x y Λ α = -∑ k : Fin n, (y k * ⟪α, x k⟫ - Real.log (1 + Real.exp ⟪α, x k⟫)) +
      (1 / 2 : ℝ) * ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫ := by rfl

/-- Explicit gradient vector field $\nabla U(\alpha)$ for Bayesian logistic regression. -/
noncomputable def blrGrad (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (Λ : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -∑ k : Fin n, y k • x k + ∑ k : Fin n, logisticLink ⟪α, x k⟫ • x k + WithLp.toLp 2 (Λ *ᵥ α.ofLp)
lemma blrGrad_def (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (Λ : Matrix ι ι ℝ) :
    blrGrad x y Λ = fun α : EuclideanSpace ℝ ι ↦ -∑ k : Fin n, y k • x k +
      ∑ k : Fin n, logisticLink ⟪α, x k⟫ • x k + WithLp.toLp 2 (Λ *ᵥ α.ofLp) := by rfl
@[simp] lemma blrGrad_apply (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (Λ : Matrix ι ι ℝ)
    (α : EuclideanSpace ℝ ι) : blrGrad x y Λ α = -∑ k : Fin n, y k • x k +
      ∑ k : Fin n, logisticLink ⟪α, x k⟫ • x k + WithLp.toLp 2 (Λ *ᵥ α.ofLp) := by rfl

theorem hasGradientAt_blrPotential (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {Λ : Matrix ι ι ℝ} (hΛ : Λ.IsSymm) (α : EuclideanSpace ℝ ι) :
    HasGradientAt (blrPotential x y Λ) (blrGrad x y Λ α) α := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasGradientAt (fun β : EuclideanSpace ℝ ι ↦
          y k * ⟪β, x k⟫ - Real.log (1 + Real.exp ⟪β, x k⟫))
        (y k • x k - logisticLink ⟪α, x k⟫ • x k) α := fun k _ ↦
    hasGradientAt_sub (hasGradientAt_const_mul (y k) (hasGradientAt_inner_const (x k) α))
      ((hasDerivAt_log_one_add_exp ⟪α, x k⟫).comp_hasGradientAt
        (g := fun β : EuclideanSpace ℝ ι ↦ ⟪β, x k⟫) (hasGradientAt_inner_const (x k) α))
  have htot := hasGradientAt_add (hasGradientAt_neg (hasGradientAt_sum Finset.univ hterm))
    (hasGradientAt_half_quadForm hΛ α)
  rwa [show -(∑ k : Fin n, (y k • x k - logisticLink ⟪α, x k⟫ • x k)) +
      WithLp.toLp 2 (Λ *ᵥ α.ofLp) = blrGrad x y Λ α by
    rw [blrGrad_apply, Finset.sum_sub_distrib]; abel] at htot
theorem gradient_blrPotential (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    {Λ : Matrix ι ι ℝ} (hΛ : Λ.IsSymm) (α : EuclideanSpace ℝ ι) :
    ∇ (blrPotential x y Λ) α = blrGrad x y Λ α := (hasGradientAt_blrPotential x y hΛ α).gradient

theorem contDiff_blrPotential (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (Λ : Matrix ι ι ℝ) : ContDiff ℝ 1 (blrPotential x y Λ) := by
  classical
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) Λ
  rw [show blrPotential x y Λ = fun α : EuclideanSpace ℝ ι ↦
      -∑ k : Fin n, (y k * ⟪α, x k⟫ - Real.log (1 + Real.exp ⟪α, x k⟫)) +
        (1 / 2 : ℝ) * ⟪α, L α⟫ by
    ext α; rw [blrPotential_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]]
  refine (ContDiff.neg (ContDiff.sum fun k _ ↦ ?_)).add
    (contDiff_const.mul (contDiff_id.inner ℝ L.contDiff))
  have hinner : ContDiff ℝ 1 (fun α : EuclideanSpace ℝ ι ↦ ⟪α, x k⟫) :=
    contDiff_id.inner ℝ contDiff_const
  exact (contDiff_const.mul hinner).sub
    ((contDiff_const.add (Real.contDiff_exp.comp hinner)).log fun α ↦ by
      dsimp only [Function.comp_def]; linarith [Real.exp_pos ⟪α, x k⟫])

theorem blrPotential_ge_quad_of_mem_Icc (x : Fin n → EuclideanSpace ℝ ι) {y : Fin n → ℝ}
    (hy : ∀ k : Fin n, y k ∈ Icc (0 : ℝ) 1) (Λ : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ⟪α, WithLp.toLp 2 (Λ *ᵥ α.ofLp)⟫ ≤ blrPotential x y Λ α := by
  rw [blrPotential_apply]
  have hsum : ∑ k : Fin n, (y k * ⟪α, x k⟫ - Real.log (1 + Real.exp ⟪α, x k⟫)) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    obtain ⟨hy0, hy1⟩ := hy k
    rcases le_or_gt ⟪α, x k⟫ 0 with ht | ht
    · linarith [mul_nonpos_of_nonneg_of_nonpos hy0 ht,
        Real.log_nonneg (by linarith [Real.exp_pos ⟪α, x k⟫] : 1 ≤ 1 + Real.exp ⟪α, x k⟫)]
    · linarith [mul_le_mul_of_nonneg_right hy1 ht.le, Real.log_exp ⟪α, x k⟫,
        Real.log_le_log (Real.exp_pos ⟪α, x k⟫)
          (by linarith : Real.exp ⟪α, x k⟫ ≤ 1 + Real.exp ⟪α, x k⟫)]
  linarith

theorem integrable_positionGibbsDensity_blrPotential (x : Fin n → EuclideanSpace ℝ ι)
    {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k ∈ Icc (0 : ℝ) 1) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    Integrable (positionGibbsDensity (blrPotential x y Λ) κ σ) volume := by
  obtain ⟨c, hc, hquad⟩ := exists_pos_quad_lower_bound_of_posDef hΛ
  refine integrable_positionGibbsDensity_of_quad_lower_bound
    (contDiff_blrPotential x y Λ).continuous (c / 2) 0 (by positivity) (fun α ↦ ?_) hκ hσ
  linarith [blrPotential_ge_quad_of_mem_Icc x hy Λ α, hquad α]

theorem isProbabilityMeasure_positionGibbsMeasure_blrPotential (x : Fin n → EuclideanSpace ℝ ι)
    {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k ∈ Icc (0 : ℝ) 1) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (positionGibbsMeasure (blrPotential x y Λ) κ σ) :=
  isProbabilityMeasure_positionGibbsMeasure
    (integrable_positionGibbsDensity_blrPotential x hy hΛ hκ hσ)
theorem isProbabilityMeasure_underdampedGibbsMeasure_blrPotential (x : Fin n → EuclideanSpace ℝ ι)
    {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k ∈ Icc (0 : ℝ) 1) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (underdampedGibbsMeasure (blrPotential x y Λ) κ σ) :=
  isProbabilityMeasure_underdampedGibbsMeasure hκ hσ
    (integrable_positionGibbsDensity_blrPotential x hy hΛ hκ hσ)

theorem integral_underdampedGenerator_blrPotential_eq_zero (x : Fin n → EuclideanSpace ℝ ι)
    (y : Fin n → ℝ) {Λ : Matrix ι ι ℝ} (hΛ : Λ.IsSymm) (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : PhaseSpace ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (-blrGrad x y Λ) κ σ f p
      ∂(underdampedGibbsMeasure (blrPotential x y Λ) κ σ) = 0 :=
  integral_underdampedGenerator_eq_zero_of_hasGradientAt
    (hasGradientAt_blrPotential x y hΛ) (contDiff_blrPotential x y Λ) κ hσ hf hfc

end BLRFintype

/-! ### 2. Double-Well Potential Model -/

section DoubleWell
variable {ι : Type*} [Fintype ι]

/-- Radial quartic double-well potential $U(x) = \frac{1}{4}\|x\|_2^4 - \frac{1}{2}\|x\|_2^2$. -/
noncomputable def doubleWellPotential (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 4 - (1 / 2 : ℝ) * ‖x‖ ^ 2
lemma doubleWellPotential_def : doubleWellPotential (ι := ι) =
    fun x : EuclideanSpace ℝ ι ↦ (1 / 4 : ℝ) * ‖x‖ ^ 4 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl
@[simp] lemma doubleWellPotential_apply (x : EuclideanSpace ℝ ι) :
    doubleWellPotential x = (1 / 4 : ℝ) * ‖x‖ ^ 4 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Gradient vector field $\nabla U(x) = (\|x\|_2^2 - 1)x$ of `doubleWellPotential`. -/
noncomputable def doubleWellGrad (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (‖x‖ ^ 2 - 1) • x
lemma doubleWellGrad_def :
    doubleWellGrad (ι := ι) = fun x : EuclideanSpace ℝ ι ↦ (‖x‖ ^ 2 - 1) • x := by rfl
@[simp] lemma doubleWellGrad_apply (x : EuclideanSpace ℝ ι) :
    doubleWellGrad x = (‖x‖ ^ 2 - 1) • x := by rfl

theorem doubleWellPotential_neg (x : EuclideanSpace ℝ ι) :
    doubleWellPotential (-x) = doubleWellPotential x := by simp
theorem doubleWellGrad_neg (x : EuclideanSpace ℝ ι) :
    doubleWellGrad (-x) = -doubleWellGrad x := by simp

theorem hasGradientAt_doubleWellPotential (x : EuclideanSpace ℝ ι) :
    HasGradientAt doubleWellPotential (doubleWellGrad x) x := by
  have hnsq : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ ι) x
  have hpoly : HasDerivAt (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * r)
      ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2) (‖x‖ ^ 2) :=
    (((hasDerivAt_pow 2 (‖x‖ ^ 2)).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)).sub
      (by simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul (1 / 2 : ℝ))
  have hcomp := hpoly.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) hnsq
  rwa [show ((fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ 2 - (1 / 2 : ℝ) * r) ∘
      fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) = doubleWellPotential by
      ext y; simp [doubleWellPotential_apply]; ring,
    show ((1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2) • ((2 : ℝ) • x) = doubleWellGrad x by
      rw [smul_smul, doubleWellGrad_apply]; congr 1; ring] at hcomp
theorem gradient_doubleWellPotential (x : EuclideanSpace ℝ ι) :
    ∇ doubleWellPotential x = doubleWellGrad x := (hasGradientAt_doubleWellPotential x).gradient
theorem contDiff_doubleWellPotential : ContDiff ℝ 1 (doubleWellPotential (ι := ι)) := by
  have hnsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  rw [show doubleWellPotential (ι := ι) =
      fun x ↦ (1 / 4 : ℝ) * (‖x‖ ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 by ext x; simp; ring]
  exact (contDiff_const.mul (hnsq.pow 2)).sub (contDiff_const.mul hnsq)

theorem doubleWellPotential_quadratic_lower_bound (x : EuclideanSpace ℝ ι) :
    (1 / 8 : ℝ) * ‖x‖ ^ 2 - 25 / 64 ≤ doubleWellPotential x := by
  rw [doubleWellPotential_apply]; nlinarith [sq_nonneg (‖x‖ ^ 2 - 5 / 4)]
theorem integrable_positionGibbsDensity_doubleWellPotential {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) :
    Integrable (positionGibbsDensity (ι := ι) doubleWellPotential κ σ) volume :=
  integrable_positionGibbsDensity_of_quad_lower_bound contDiff_doubleWellPotential.continuous
    (1 / 8) (25 / 64) (by positivity) doubleWellPotential_quadratic_lower_bound hκ hσ
theorem isProbabilityMeasure_positionGibbsMeasure_doubleWellPotential {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (positionGibbsMeasure (ι := ι) doubleWellPotential κ σ) :=
  isProbabilityMeasure_positionGibbsMeasure
    (integrable_positionGibbsDensity_doubleWellPotential hκ hσ)
theorem isProbabilityMeasure_underdampedGibbsMeasure_doubleWellPotential {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (underdampedGibbsMeasure (ι := ι) doubleWellPotential κ σ) :=
  isProbabilityMeasure_underdampedGibbsMeasure hκ hσ
    (integrable_positionGibbsDensity_doubleWellPotential hκ hσ)

theorem integrable_coord_positionGibbsMeasure_doubleWellPotential {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i)
      (positionGibbsMeasure doubleWellPotential κ σ) :=
  integrable_coord_positionGibbsMeasure_of_quad_lower_bound
    contDiff_doubleWellPotential.continuous (1 / 8) (25 / 64) (by positivity)
    doubleWellPotential_quadratic_lower_bound hκ hσ i
theorem measureEval_coord_positionGibbsMeasure_doubleWellPotential (κ σ : ℝ) (i : ι) :
    measureEval (positionGibbsMeasure doubleWellPotential κ σ) (fun x ↦ x i) = 0 :=
  measureEval_odd_positionGibbsMeasure_eq_zero contDiff_doubleWellPotential.continuous
    doubleWellPotential_neg κ σ (fun x ↦ x i) fun x ↦ by simp
theorem measureEval_coord_underdampedGibbsMeasure_doubleWellPotential {κ σ : ℝ}
    (hκ : 0 < κ) (hσ : 0 < σ) (i : ι) :
    measureEval (underdampedGibbsMeasure doubleWellPotential κ σ) (fun u ↦ u.1 i) = 0 :=
  measureEval_odd_underdampedGibbsMeasure_eq_zero contDiff_doubleWellPotential.continuous
    doubleWellPotential_neg hκ hσ (integrable_positionGibbsDensity_doubleWellPotential hκ hσ)
    (fun x ↦ x i) fun x ↦ by simp

theorem integral_underdampedGenerator_doubleWellPotential_eq_zero (κ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {f : PhaseSpace ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (-doubleWellGrad) κ σ f p
      ∂(underdampedGibbsMeasure doubleWellPotential κ σ) = 0 :=
  integral_underdampedGenerator_eq_zero_of_hasGradientAt
    hasGradientAt_doubleWellPotential contDiff_doubleWellPotential κ hσ hf hfc

end DoubleWell

/-! ### 3. Three-Dimensional Periodic Lattice Ginzburg–Landau Model -/

/-- Three-dimensional periodic cubic torus $(\mathbb{Z}/d_0\mathbb{Z})^3$ of lattice sites. -/
abbrev GLLattice (d₀ : ℕ) : Type := ZMod d₀ × ZMod d₀ × ZMod d₀
theorem card_glLattice (d₀ : ℕ) [NeZero d₀] : Fintype.card (GLLattice d₀) = d₀ ^ 3 := by
  simp [GLLattice, ZMod.card, pow_three]

/-- Forward unit lattice shift along the first spatial axis. -/
abbrev glShift1 {d₀ : ℕ} (s : GLLattice d₀) : GLLattice d₀ := (s.1 + 1, s.2.1, s.2.2)
/-- Forward unit lattice shift along the second spatial axis. -/
abbrev glShift2 {d₀ : ℕ} (s : GLLattice d₀) : GLLattice d₀ := (s.1, s.2.1 + 1, s.2.2)
/-- Forward unit lattice shift along the third spatial axis. -/
abbrev glShift3 {d₀ : ℕ} (s : GLLattice d₀) : GLLattice d₀ := (s.1, s.2.1, s.2.2 + 1)

/-- Seven-point central finite-difference negative Laplacian stencil $\vartheta_{i,j,k}$. -/
def glDiscreteNegLaplacian {d₀ : ℕ} (ψ : EuclideanSpace ℝ (GLLattice d₀))
    (s : GLLattice d₀) : ℝ :=
  6 * ψ s - (ψ (s.1 + 1, s.2.1, s.2.2) + ψ (s.1 - 1, s.2.1, s.2.2) +
    ψ (s.1, s.2.1 + 1, s.2.2) + ψ (s.1, s.2.1 - 1, s.2.2) +
    ψ (s.1, s.2.1, s.2.2 + 1) + ψ (s.1, s.2.1, s.2.2 - 1))
lemma glDiscreteNegLaplacian_def {d₀ : ℕ} (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    glDiscreteNegLaplacian ψ = fun s : GLLattice d₀ ↦ 6 * ψ s -
      (ψ (s.1 + 1, s.2.1, s.2.2) + ψ (s.1 - 1, s.2.1, s.2.2) +
        ψ (s.1, s.2.1 + 1, s.2.2) + ψ (s.1, s.2.1 - 1, s.2.2) +
        ψ (s.1, s.2.1, s.2.2 + 1) + ψ (s.1, s.2.1, s.2.2 - 1)) := by rfl
@[simp] lemma glDiscreteNegLaplacian_apply {d₀ : ℕ} (ψ : EuclideanSpace ℝ (GLLattice d₀))
    (s : GLLattice d₀) : glDiscreteNegLaplacian ψ s = 6 * ψ s -
      (ψ (s.1 + 1, s.2.1, s.2.2) + ψ (s.1 - 1, s.2.1, s.2.2) +
        ψ (s.1, s.2.1 + 1, s.2.2) + ψ (s.1, s.2.1 - 1, s.2.2) +
        ψ (s.1, s.2.1, s.2.2 + 1) + ψ (s.1, s.2.1, s.2.2 - 1)) := by rfl

/-- Lattice gradient vector field $\widetilde{\nabla_{\bm{\psi}} U}$ of `glLatticePotential`. -/
noncomputable def glLatticeGrad {d₀ : ℕ} (Tbar γ ζ : ℝ)
    (ψ : EuclideanSpace ℝ (GLLattice d₀)) : EuclideanSpace ℝ (GLLattice d₀) :=
  WithLp.toLp 2 fun s ↦
    (1 - Tbar) * ψ s + γ * Tbar * glDiscreteNegLaplacian ψ s + ζ * Tbar * (ψ s) ^ 3
lemma glLatticeGrad_def {d₀ : ℕ} (Tbar γ ζ : ℝ) :
    glLatticeGrad (d₀ := d₀) Tbar γ ζ = fun ψ ↦ WithLp.toLp 2 fun s ↦
      (1 - Tbar) * ψ s + γ * Tbar * glDiscreteNegLaplacian ψ s + ζ * Tbar * (ψ s) ^ 3 := by rfl
@[simp] lemma glLatticeGrad_apply {d₀ : ℕ} (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀))
    (s : GLLattice d₀) : glLatticeGrad Tbar γ ζ ψ s =
      (1 - Tbar) * ψ s + γ * Tbar * glDiscreteNegLaplacian ψ s + ζ * Tbar * (ψ s) ^ 3 := by rfl

theorem glDiscreteNegLaplacian_neg {d₀ : ℕ} (ψ : EuclideanSpace ℝ (GLLattice d₀))
    (s : GLLattice d₀) : glDiscreteNegLaplacian (-ψ) s = -glDiscreteNegLaplacian ψ s := by
  simp [glDiscreteNegLaplacian_apply]; ring
@[simp] theorem glLatticeGrad_neg {d₀ : ℕ} (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    glLatticeGrad Tbar γ ζ (-ψ) = -glLatticeGrad Tbar γ ζ ψ := by ext s; simp; ring

section GinzburgLandau
variable {d₀ : ℕ} [NeZero d₀]

/-- Discretized 3D Ginzburg–Landau free energy $\widetilde{U}(\bm{\psi})$ on `GLLattice d₀`. -/
noncomputable def glLatticePotential (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) : ℝ :=
  ∑ s : GLLattice d₀, (((1 - Tbar) / 2) * (ψ s) ^ 2 +
    (γ * Tbar / 2) * ((ψ (glShift1 s) - ψ s) ^ 2 + (ψ (glShift2 s) - ψ s) ^ 2 +
      (ψ (glShift3 s) - ψ s) ^ 2) + (ζ * Tbar / 4) * (ψ s) ^ 4)
lemma glLatticePotential_def (Tbar γ ζ : ℝ) :
    glLatticePotential (d₀ := d₀) Tbar γ ζ = fun ψ ↦ ∑ s : GLLattice d₀,
      (((1 - Tbar) / 2) * (ψ s) ^ 2 + (γ * Tbar / 2) * ((ψ (glShift1 s) - ψ s) ^ 2 +
        (ψ (glShift2 s) - ψ s) ^ 2 + (ψ (glShift3 s) - ψ s) ^ 2) +
        (ζ * Tbar / 4) * (ψ s) ^ 4) := by rfl
@[simp] lemma glLatticePotential_apply (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    glLatticePotential Tbar γ ζ ψ = ∑ s : GLLattice d₀,
      (((1 - Tbar) / 2) * (ψ s) ^ 2 + (γ * Tbar / 2) * ((ψ (glShift1 s) - ψ s) ^ 2 +
        (ψ (glShift2 s) - ψ s) ^ 2 + (ψ (glShift3 s) - ψ s) ^ 2) +
        (ζ * Tbar / 4) * (ψ s) ^ 4) := by rfl

theorem glLatticePotential_neg (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    glLatticePotential Tbar γ ζ (-ψ) = glLatticePotential Tbar γ ζ ψ := by
  rw [glLatticePotential_apply, glLatticePotential_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by simp; ring

private lemma hasGradientAt_coord (s : GLLattice d₀) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    HasGradientAt (fun φ : EuclideanSpace ℝ (GLLattice d₀) ↦ φ s)
      (EuclideanSpace.single s 1) ψ := by
  rw [show (fun φ : EuclideanSpace ℝ (GLLattice d₀) ↦ φ s) =
    fun φ ↦ ⟪φ, EuclideanSpace.single s 1⟫ by ext φ; simp [EuclideanSpace.inner_single_right]]
  exact hasGradientAt_inner_const (EuclideanSpace.single s 1) ψ
private lemma hasGradientAt_shift_diff_sq (e : GLLattice d₀)
    (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    HasGradientAt (fun φ : EuclideanSpace ℝ (GLLattice d₀) ↦
        (1 / 2 : ℝ) * ∑ s : GLLattice d₀, (φ (s + e) - φ s) ^ 2)
      (WithLp.toLp 2 fun s ↦ 2 * ψ s - ψ (s + e) - ψ (s - e)) ψ := by
  have hterm : ∀ s ∈ (Finset.univ : Finset (GLLattice d₀)),
      HasGradientAt (fun φ : EuclideanSpace ℝ _ ↦ (1 / 2 : ℝ) * (φ (s + e) - φ s) ^ 2)
        ((ψ (s + e) - ψ s) • (EuclideanSpace.single (s + e) 1 - EuclideanSpace.single s 1)) ψ :=
    fun s _ ↦ (((hasDerivAt_pow 2 (ψ (s + e) - ψ s)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)).comp_hasGradientAt (g := fun φ : EuclideanSpace ℝ _ ↦ φ (s + e) - φ s)
      (hasGradientAt_sub (hasGradientAt_coord (s + e) ψ) (hasGradientAt_coord s ψ))
  have hsum := hasGradientAt_sum Finset.univ hterm
  rw [show (fun y : EuclideanSpace ℝ _ ↦ ∑ s, (1 / 2 : ℝ) * (y (s + e) - y s) ^ 2) =
    fun y ↦ (1 / 2 : ℝ) * ∑ s, (y (s + e) - y s) ^ 2 by ext y; rw [Finset.mul_sum]] at hsum
  refine (show _ = WithLp.toLp 2 fun s ↦ 2 * ψ s - ψ (s + e) - ψ (s - e) from ?_) ▸ hsum
  ext t; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  have h1 : (∑ s : GLLattice d₀, (ψ (s + e) - ψ s) * (if t = s + e then (1 : ℝ) else 0)) =
      ψ t - ψ (t - e) := by
    rw [← Equiv.sum_comp (Equiv.subRight e)]; simp [Equiv.subRight_apply, sub_add_cancel]
  have h2 : (∑ s : GLLattice d₀, (ψ (s + e) - ψ s) * (if t = s then (1 : ℝ) else 0)) =
      ψ (t + e) - ψ t := by simp
  rw [h1, h2]; ring

theorem hasGradientAt_glLatticePotential (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    HasGradientAt (glLatticePotential Tbar γ ζ) (glLatticeGrad Tbar γ ζ ψ) ψ := by
  let e₁ : GLLattice d₀ := (1, 0, 0); let e₂ : GLLattice d₀ := (0, 1, 0)
  let e₃ : GLLattice d₀ := (0, 0, 1)
  have hloc : HasGradientAt (fun φ : EuclideanSpace ℝ (GLLattice d₀) ↦
        ∑ s : GLLattice d₀, (((1 - Tbar) / 2) * (φ s) ^ 2 + (ζ * Tbar / 4) * (φ s) ^ 4))
      (WithLp.toLp 2 fun s ↦ (1 - Tbar) * ψ s + ζ * Tbar * (ψ s) ^ 3) ψ := by
    have hterm : ∀ s ∈ (Finset.univ : Finset (GLLattice d₀)),
        HasGradientAt (fun φ : EuclideanSpace ℝ _ ↦
            ((1 - Tbar) / 2) * (φ s) ^ 2 + (ζ * Tbar / 4) * (φ s) ^ 4)
          (((1 - Tbar) * ψ s + ζ * Tbar * (ψ s) ^ 3) • EuclideanSpace.single s 1) ψ :=
      fun s _ ↦ ((((hasDerivAt_pow 2 (ψ s)).const_mul ((1 - Tbar) / 2)).congr_deriv (by ring)).add
        (((hasDerivAt_pow 4 (ψ s)).const_mul (ζ * Tbar / 4)).congr_deriv
          (by ring))).comp_hasGradientAt (g := fun φ : EuclideanSpace ℝ _ ↦ φ s)
        (hasGradientAt_coord s ψ)
    have hsum := hasGradientAt_sum Finset.univ hterm
    rwa [show (∑ s : GLLattice d₀,
        ((1 - Tbar) * ψ s + ζ * Tbar * (ψ s) ^ 3) • EuclideanSpace.single s (1 : ℝ)) =
      WithLp.toLp 2 fun s ↦ (1 - Tbar) * ψ s + ζ * Tbar * (ψ s) ^ 3 by
      ext t; simp [EuclideanSpace.single, Pi.single_apply]] at hsum
  have hcomb := hasGradientAt_add hloc (hasGradientAt_const_mul (γ * Tbar) (hasGradientAt_add
    (hasGradientAt_add (hasGradientAt_shift_diff_sq e₁ ψ) (hasGradientAt_shift_diff_sq e₂ ψ))
    (hasGradientAt_shift_diff_sq e₃ ψ)))
  have hfun : (fun y : EuclideanSpace ℝ (GLLattice d₀) ↦
      (∑ s : GLLattice d₀, (((1 - Tbar) / 2) * (y s) ^ 2 + (ζ * Tbar / 4) * (y s) ^ 4)) +
        (γ * Tbar) * (((1 / 2 : ℝ) * ∑ s, (y (s + e₁) - y s) ^ 2 +
          (1 / 2 : ℝ) * ∑ s, (y (s + e₂) - y s) ^ 2) +
          (1 / 2 : ℝ) * ∑ s, (y (s + e₃) - y s) ^ 2)) = glLatticePotential Tbar γ ζ := by
    ext y; rw [glLatticePotential_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ by
      simp only [e₁, e₂, e₃, Prod.mk_add_mk, add_zero, glShift1, glShift2, glShift3]; ring
  have hgrad : (WithLp.toLp 2 fun s : GLLattice d₀ ↦ (1 - Tbar) * ψ s + ζ * Tbar * (ψ s) ^ 3) +
      (γ * Tbar) • ((WithLp.toLp 2 (fun s ↦ 2 * ψ s - ψ (s + e₁) - ψ (s - e₁)) +
        WithLp.toLp 2 (fun s ↦ 2 * ψ s - ψ (s + e₂) - ψ (s - e₂))) +
        WithLp.toLp 2 (fun s ↦ 2 * ψ s - ψ (s + e₃) - ψ (s - e₃))) =
      glLatticeGrad Tbar γ ζ ψ := by
    ext ⟨i, j, k⟩; simp only [e₁, e₂, e₃, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      glLatticeGrad_apply, glDiscreteNegLaplacian_apply]; ring
  rwa [hfun, hgrad] at hcomb
theorem gradient_glLatticePotential (Tbar γ ζ : ℝ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    ∇ (glLatticePotential Tbar γ ζ) ψ = glLatticeGrad Tbar γ ζ ψ :=
  (hasGradientAt_glLatticePotential Tbar γ ζ ψ).gradient
theorem contDiff_glLatticePotential (Tbar γ ζ : ℝ) :
    ContDiff ℝ 1 (glLatticePotential (d₀ := d₀) Tbar γ ζ) := by
  rw [glLatticePotential_def]; refine ContDiff.sum fun s _ ↦ ?_
  let hc := fun t : GLLattice d₀ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) t).contDiff : ContDiff ℝ 1 fun ψ : EuclideanSpace ℝ _ ↦ ψ t)
  exact ((contDiff_const.mul ((hc s).pow 2)).add
    (contDiff_const.mul ((((hc (glShift1 s)).sub (hc s)).pow 2).add
      (((hc (glShift2 s)).sub (hc s)).pow 2) |>.add
      (((hc (glShift3 s)).sub (hc s)).pow 2)))).add (contDiff_const.mul ((hc s).pow 4))

theorem glLatticePotential_quadratic_lower_bound {Tbar γ ζ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (ψ : EuclideanSpace ℝ (GLLattice d₀)) :
    ‖ψ‖ ^ 2 - (d₀ ^ 3 : ℝ) * (((1 - Tbar) / 2 - 1) ^ 2 / (ζ * Tbar)) ≤
      glLatticePotential Tbar γ ζ ψ := by
  have hζT : 0 < ζ * Tbar := mul_pos hζ hTbar
  let c₀ : ℝ := ((1 - Tbar) / 2 - 1) ^ 2 / (ζ * Tbar)
  have hsite : ∀ s : GLLattice d₀, (ψ s) ^ 2 - c₀ ≤
      ((1 - Tbar) / 2) * (ψ s) ^ 2 + (γ * Tbar / 2) * ((ψ (glShift1 s) - ψ s) ^ 2 +
        (ψ (glShift2 s) - ψ s) ^ 2 + (ψ (glShift3 s) - ψ s) ^ 2) +
        (ζ * Tbar / 4) * (ψ s) ^ 4 := fun s ↦ by
    have hgrad_nn : 0 ≤ (γ * Tbar / 2) * ((ψ (glShift1 s) - ψ s) ^ 2 +
        (ψ (glShift2 s) - ψ s) ^ 2 + (ψ (glShift3 s) - ψ s) ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hloc : 0 ≤ (ζ * Tbar / 2 * (ψ s) ^ 2 + ((1 - Tbar) / 2 - 1)) ^ 2 / (ζ * Tbar) :=
      div_nonneg (sq_nonneg _) hζT.le
    linarith [show ((1 - Tbar) / 2) * (ψ s) ^ 2 + (ζ * Tbar / 4) * (ψ s) ^ 4 - ((ψ s) ^ 2 - c₀) =
      (ζ * Tbar / 2 * (ψ s) ^ 2 + ((1 - Tbar) / 2 - 1)) ^ 2 / (ζ * Tbar) by
      dsimp only [c₀]; field_simp [hζT.ne']; ring]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hsite s
  have hnorm : (∑ s : GLLattice d₀, (ψ s) ^ 2) = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_sub_distrib, hnorm, Finset.sum_const, Finset.card_univ, card_glLattice,
    nsmul_eq_mul, Nat.cast_pow] at hsum
  rwa [← glLatticePotential_apply] at hsum
theorem integrable_positionGibbsDensity_glLatticePotential {Tbar γ ζ κ σ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hκ : 0 < κ) (hσ : 0 < σ) :
    Integrable (positionGibbsDensity (glLatticePotential (d₀ := d₀) Tbar γ ζ) κ σ) volume :=
  integrable_positionGibbsDensity_of_quad_lower_bound
    (contDiff_glLatticePotential Tbar γ ζ).continuous 1
    ((d₀ ^ 3 : ℝ) * (((1 - Tbar) / 2 - 1) ^ 2 / (ζ * Tbar))) zero_lt_one
    (fun ψ ↦ by simpa using glLatticePotential_quadratic_lower_bound hTbar hγ hζ ψ) hκ hσ
theorem isProbabilityMeasure_positionGibbsMeasure_glLatticePotential {Tbar γ ζ κ σ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (positionGibbsMeasure (glLatticePotential (d₀ := d₀) Tbar γ ζ) κ σ) :=
  isProbabilityMeasure_positionGibbsMeasure
    (integrable_positionGibbsDensity_glLatticePotential hTbar hγ hζ hκ hσ)
theorem isProbabilityMeasure_underdampedGibbsMeasure_glLatticePotential {Tbar γ ζ κ σ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hκ : 0 < κ) (hσ : 0 < σ) :
    IsProbabilityMeasure (underdampedGibbsMeasure (glLatticePotential (d₀ := d₀) Tbar γ ζ) κ σ) :=
  isProbabilityMeasure_underdampedGibbsMeasure hκ hσ
    (integrable_positionGibbsDensity_glLatticePotential hTbar hγ hζ hκ hσ)

theorem integrable_coord_positionGibbsMeasure_glLatticePotential {Tbar γ ζ κ σ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hκ : 0 < κ) (hσ : 0 < σ) (s : GLLattice d₀) :
    Integrable (fun ψ : EuclideanSpace ℝ (GLLattice d₀) ↦ ψ s)
      (positionGibbsMeasure (glLatticePotential Tbar γ ζ) κ σ) :=
  integrable_coord_positionGibbsMeasure_of_quad_lower_bound
    (contDiff_glLatticePotential Tbar γ ζ).continuous 1
    ((d₀ ^ 3 : ℝ) * (((1 - Tbar) / 2 - 1) ^ 2 / (ζ * Tbar))) zero_lt_one
    (fun ψ ↦ by simpa [one_mul] using glLatticePotential_quadratic_lower_bound hTbar hγ hζ ψ)
    hκ hσ s
theorem measureEval_coord_positionGibbsMeasure_glLatticePotential (Tbar γ ζ κ σ : ℝ)
    (s : GLLattice d₀) :
    measureEval (positionGibbsMeasure (glLatticePotential Tbar γ ζ) κ σ) (fun ψ ↦ ψ s) = 0 :=
  measureEval_odd_positionGibbsMeasure_eq_zero (contDiff_glLatticePotential Tbar γ ζ).continuous
    (glLatticePotential_neg Tbar γ ζ) κ σ (fun ψ ↦ ψ s) fun ψ ↦ by simp
theorem measureEval_coord_underdampedGibbsMeasure_glLatticePotential {Tbar γ ζ κ σ : ℝ}
    (hTbar : 0 < Tbar) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hκ : 0 < κ) (hσ : 0 < σ) (s : GLLattice d₀) :
    measureEval (underdampedGibbsMeasure (glLatticePotential Tbar γ ζ) κ σ) (fun u ↦ u.1 s) = 0 :=
  measureEval_odd_underdampedGibbsMeasure_eq_zero
    (contDiff_glLatticePotential Tbar γ ζ).continuous (glLatticePotential_neg Tbar γ ζ) hκ hσ
    (integrable_positionGibbsDensity_glLatticePotential hTbar hγ hζ hκ hσ) (fun ψ ↦ ψ s)
    fun ψ ↦ by simp

theorem integral_underdampedGenerator_glLatticePotential_eq_zero (Tbar γ ζ κ : ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) {f : PhaseSpace (GLLattice d₀) → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∫ p, underdampedGenerator (-glLatticeGrad Tbar γ ζ) κ σ f p
      ∂(underdampedGibbsMeasure (glLatticePotential Tbar γ ζ) κ σ) = 0 :=
  integral_underdampedGenerator_eq_zero_of_hasGradientAt
    (hasGradientAt_glLatticePotential Tbar γ ζ) (contDiff_glLatticePotential Tbar γ ζ) κ hσ hf hfc

end GinzburgLandau

/-- Non-vacuity instantiation on the benchmark parameter configuration ($d_0 = 10$,
$d = 10^3 = 1000$, $\overline{T} = 2$, $\gamma = 1/10$, $\zeta = 1/2$, $\sigma = 3$,
$\kappa = 9/2$ with $2\kappa = \sigma^2$). -/
theorem glLattice_benchmark_instantiation (s : GLLattice 10) :
    Fintype.card (GLLattice 10) = 1000 ∧
      IsProbabilityMeasure
        (underdampedGibbsMeasure (glLatticePotential (d₀ := 10) 2 (1 / 10) (1 / 2)) (9 / 2) 3) ∧
      measureEval
        (underdampedGibbsMeasure (glLatticePotential (d₀ := 10) 2 (1 / 10) (1 / 2)) (9 / 2) 3)
        (fun u ↦ u.1 s) = 0 :=
  ⟨by norm_num [card_glLattice], isProbabilityMeasure_underdampedGibbsMeasure_glLatticePotential
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    measureEval_coord_underdampedGibbsMeasure_glLatticePotential
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s⟩

end Papers.arxiv_2206_07202
