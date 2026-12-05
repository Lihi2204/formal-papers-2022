module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshi Mukherjee, Constantinos Psomas,
   Ioannis Krikidis, "On the Level Crossing Rate of Fluid Antenna Systems", arXiv:2205.01711
   (v1), https://arxiv.org/abs/2205.01711. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01711.SystemModel
public import TauCeti.Probability.Distributions.NoncentralChi.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Joint Envelope Law and Conditional Rician Density

Derives the marginal Rayleigh laws, conditional Rician laws, and full $N$-port joint envelope
density (Section II, Eq. 4) directly from the complex Gaussian channel model (Section II, Eq. 1),
and establishes the Rayleigh law of the fully correlated $N$-port envelope for Priyadarshi
Mukherjee, Constantinos Psomas, and Ioannis Krikidis, *On the Level Crossing Rate of Fluid Antenna
Systems* (`arXiv:2205.01711v1`).

## Main declarations

* `Papers.arxiv_2205_01711.hasLaw_norm_fasReferenceChannel`,
  `Papers.arxiv_2205_01711.hasLaw_norm_fasPortChannel`,
  `Papers.arxiv_2205_01711.hasLaw_fasEnvelope_of_fullyCorrelated`: marginal Rayleigh distribution
  `ProbabilityTheory.rayleighMeasure (σ / √2)` of the reference port envelope, any individual port
  envelope, and the $N$-port selected envelope in the fully correlated case $\mu_k = 1$.
* `Papers.arxiv_2205_01711.hasLaw_norm_fasPortChannel_cond`,
  `Papers.arxiv_2205_01711.map_fasChannelVec_norm_eq_withDensity`,
  `Papers.arxiv_2205_01711.setIntegral_fasJointEnvelopePDF_eq_one`: conditional degree-two
  noncentral chi (Rice) law of port $k$ given the reference channel, probabilistic derivation of
  the $N$-port joint envelope PDF `fasJointEnvelopePDF` from `fasChannelVec`, and normalization of
  the joint density over $(0, \infty)^N$.

## Source correspondence

* `Draft_SPAWC22.tex` (`arXiv:2205.01711v1`):
  - Section II, Eqs. (1), (3), (4) (lines 75–93): `hasLaw_norm_fasReferenceChannel`,
    `hasLaw_norm_fasPortChannel`, `hasLaw_fasEnvelope_of_fullyCorrelated`,
    `hasLaw_norm_fasPortChannel_cond`, `map_fasChannelVec_norm_eq_withDensity`,
    `setIntegral_fasJointEnvelopePDF_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_01711

/-! ### Marginal Rayleigh law and fully correlated FAS envelope law -/

section EnvelopeDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On the canonical product of two $\mathcal{N}(0, 1/2)$ Gaussians, the reference port channel
envelope $\lvert h_1\rvert = \sigma \sqrt{x_0^2 + y_0^2}$ pushes forward to
`ProbabilityTheory.rayleighMeasure (σ / √2)`. -/
theorem map_norm_fasReferenceChannel_prod {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))).map
        (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) =
      ProbabilityTheory.rayleighMeasure (σ / √2) := by
  have hs : 0 < σ / √2 := div_pos hσ (Real.sqrt_pos.mpr two_pos)
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0))
      ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) :=
    measurePreserving_finTwoArrow (gaussianReal 0 (2⁻¹ : ℝ≥0))
  have hmeas_norm : Measurable (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) =
        fun p : ℝ × ℝ ↦ σ * √(p.1 ^ 2 + p.2 ^ 2) := by
      ext p
      have hsq := norm_sq_fasReferenceChannel σ p.1 p.2
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hfun]; fun_prop
  rw [← hmp.map_eq, Measure.map_map hmeas_norm MeasurableEquiv.finTwoArrow.measurable]
  have hcomp : ((fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) ∘
      MeasurableEquiv.finTwoArrow) =
      (fun t : ℝ ↦ σ * √t) ∘ (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2) := by
    ext y
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two]
    have hsq := norm_sq_fasReferenceChannel σ (y 0) (y 1)
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) (2⁻¹ : ℝ≥0),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun2 : ((fun t : ℝ ↦ σ * √t) ∘ (fun x : ℝ ↦ ((2⁻¹ : ℝ≥0) : ℝ) * x)) =
      fun t : ℝ ↦ (σ / √2) * √t := by
    ext t
    rw [Function.comp_apply, NNReal.coe_inv, NNReal.coe_ofNat,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹), Real.sqrt_inv]
    ring
  rw [hfun2, ProbabilityTheory.rayleighMeasure_eq_chiMeasure hs,
    TauCeti.Probability.chiMeasure_of_scale_pos hs]
  norm_num

private lemma isProbabilityMeasure_of_hasLaw_prob {α : Type*} [MeasurableSpace α]
    {X : Ω → α} {ν : Measure α} [IsProbabilityMeasure ν] (hX : HasLaw X ν P) :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h1 : P univ = (P.map X) univ := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, Set.preimage_univ]
  rw [h1, hX.map_eq, measure_univ]

/-- The reference port channel envelope $\lvert h_1\rvert = \lvert \sigma x_0 + j \sigma y_0\rvert$
has Rayleigh distribution `ProbabilityTheory.rayleighMeasure (σ / √2)` when $x_0, y_0$ are
independent zero-mean Gaussians with variance $1/2$ and $\sigma > 0$. -/
theorem hasLaw_norm_fasReferenceChannel {X₀ Y₀ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun X₀ Y₀ P) :
    HasLaw (fun ω ↦ ‖fasReferenceChannel σ (X₀ ω) (Y₀ ω)‖)
      (ProbabilityTheory.rayleighMeasure (σ / √2)) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_prob hX₀
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) =
        fun p : ℝ × ℝ ↦ σ * √(p.1 ^ 2 + p.2 ^ 2) := by
      ext p
      have hsq := norm_sq_fasReferenceChannel σ p.1 p.2
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hfun]; fun_prop
  have hprod : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) P := by
    refine ⟨hX₀.aemeasurable.prodMk hY₀.aemeasurable, ?_⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hX₀.aemeasurable hY₀.aemeasurable] at hindep
    rw [hindep, hX₀.map_eq, hY₀.map_eq]
  refine ⟨hmeas.comp_aemeasurable hprod.aemeasurable, ?_⟩
  change P.map ((fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) ∘ fun ω ↦ (X₀ ω, Y₀ ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, map_norm_fasReferenceChannel_prod hσ]

/-- Each port channel envelope $\lvert h_k\rvert$ has marginal Rayleigh distribution
`ProbabilityTheory.rayleighMeasure (σ / √2)` when $\sigma > 0$, $\mu^2 \le 1$, the in-phase inputs
$X_0, X_k$ and quadrature inputs $Y_0, Y_k$ are independent zero-mean Gaussians with variance
$1/2$, and the in-phase pair $(X_0, X_k)$ is independent of the quadrature pair $(Y_0, Y_k)$. -/
theorem hasLaw_norm_fasPortChannel {X₀ Y₀ Xk Yk : Ω → ℝ} {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 ≤ 1)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hXk : HasLaw Xk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hYk : HasLaw Yk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindepX : IndepFun Xk X₀ P) (hindepY : IndepFun Yk Y₀ P)
    (hindepXY : IndepFun (fun ω ↦ (X₀ ω, Xk ω)) (fun ω ↦ (Y₀ ω, Yk ω)) P) :
    HasLaw (fun ω ↦ ‖fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)‖)
      (ProbabilityTheory.rayleighMeasure (σ / √2)) P := by
  have hre := hasLaw_re_fasPortChannel (Y₀ := Y₀) (Yk := Yk) σ μ hμ hX₀ hXk hindepX
  have him := hasLaw_im_fasPortChannel (X₀ := X₀) (Xk := Xk) σ μ hμ hY₀ hYk hindepY
  let U : Ω → ℝ := fun ω ↦ (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re / σ
  let V : Ω → ℝ := fun ω ↦ (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).im / σ
  have hvar : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) * (σ ^ 2 / 2).toNNReal = (2⁻¹ : ℝ≥0) := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp [hσ.ne']
  have hU_law : HasLaw U (gaussianReal 0 (2⁻¹ : ℝ≥0)) P := by
    have h1 := gaussianReal_const_mul hre σ⁻¹
    rw [mul_zero, hvar] at h1
    have hfun : U = fun ω ↦ σ⁻¹ * (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).re := by
      ext ω; dsimp [U]; ring
    rwa [hfun]
  have hV_law : HasLaw V (gaussianReal 0 (2⁻¹ : ℝ≥0)) P := by
    have h1 := gaussianReal_const_mul him σ⁻¹
    rw [mul_zero, hvar] at h1
    have hfun : V = fun ω ↦ σ⁻¹ * (fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)).im := by
      ext ω; dsimp [V]; ring
    rwa [hfun]
  have hUV_indep : IndepFun U V P := by
    have hU_eq : U = (fun p : ℝ × ℝ ↦ √(1 - μ ^ 2) * p.2 + μ * p.1) ∘ fun ω ↦ (X₀ ω, Xk ω) := by
      ext ω; simp only [U, Function.comp_apply, fasPortChannel_re]; field_simp [hσ.ne']
    have hV_eq : V = (fun p : ℝ × ℝ ↦ √(1 - μ ^ 2) * p.2 + μ * p.1) ∘ fun ω ↦ (Y₀ ω, Yk ω) := by
      ext ω; simp only [V, Function.comp_apply, fasPortChannel_im]; field_simp [hσ.ne']
    rw [hU_eq, hV_eq]
    exact hindepXY.comp (by fun_prop) (by fun_prop)
  have href := hasLaw_norm_fasReferenceChannel hσ hU_law hV_law hUV_indep
  have heq : (fun ω ↦ ‖fasPortChannel σ μ (X₀ ω) (Y₀ ω) (Xk ω) (Yk ω)‖) =
      fun ω ↦ ‖fasReferenceChannel σ (U ω) (V ω)‖ := by
    ext ω
    apply congrArg (‖·‖)
    apply Complex.ext <;> simp [U, V, mul_div_cancel₀ _ hσ.ne']
  rwa [heq]

/-- In the fully correlated case $\mu_k = 1$ for all $k \ge 2$, the $N$-port selected FAS envelope
$\lvert h_{\mathrm{FAS}}\rvert = \max\{\lvert h_1\rvert, \dots, \lvert h_N\rvert\}$ has Rayleigh
distribution `ProbabilityTheory.rayleighMeasure (σ / √2)`, independently of the port count $N$. -/
theorem hasLaw_fasEnvelope_of_fullyCorrelated {N : ℕ} [NeZero N] {X₀ Y₀ : Ω → ℝ}
    {X Y : Ω → Fin N → ℝ} {σ : ℝ} (hσ : 0 < σ) {μ : Fin N → ℝ}
    (hμ : ∀ k : Fin N, k.val ≠ 0 → μ k = 1)
    (hX₀ : HasLaw X₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hY₀ : HasLaw Y₀ (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun X₀ Y₀ P) :
    HasLaw (fun ω ↦ fasEnvelope (fasChannelVec σ μ (X₀ ω) (Y₀ ω) (X ω) (Y ω)))
      (ProbabilityTheory.rayleighMeasure (σ / √2)) P := by
  simp_rw [fasEnvelope_eq_reference_of_fullyCorrelated σ μ hμ]
  exact hasLaw_norm_fasReferenceChannel hσ hX₀ hY₀ hindep

/-! ### Conditional Rician law and full $N$-port joint envelope PDF derivation -/

/-- On the canonical product of two $\mathcal{N}(0, 1/2)$ Gaussians, for fixed reference channel
components $(x_0, y_0)$, $\sigma > 0$, and $\mu^2 < 1$, the port envelope
$\lvert h_k\rvert$ pushes forward to `TauCeti.Probability.noncentralChiMeasure 2` with scale
$s = \sqrt{\sigma^2 (1 - \mu^2) / 2}$ and noncentrality
$\delta = \lvert\mu\rvert \lvert h_1\rvert / s$. -/
theorem map_norm_fasPortChannel_prod {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1) (x₀ y₀ : ℝ) :
    ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))).map
        (fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) =
      TauCeti.Probability.noncentralChiMeasure 2
        ((|μ| * ‖fasReferenceChannel σ x₀ y₀‖).toNNReal /
          (√(σ ^ 2 * (1 - μ ^ 2) / 2)).toNNReal)
        (√(σ ^ 2 * (1 - μ ^ 2) / 2)) := by
  set A : ℝ := σ ^ 2 * (1 - μ ^ 2)
  have hA : 0 < A := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  set s : ℝ := √(A / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = A / 2 := Real.sq_sqrt (by positivity)
  set m : Fin 2 → ℝ := ![σ * μ * x₀ / s, σ * μ * y₀ / s]
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0))
      ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) :=
    measurePreserving_finTwoArrow (gaussianReal 0 (2⁻¹ : ℝ≥0))
  have hstd (i : Fin 2) :
      (gaussianReal 0 (2⁻¹ : ℝ≥0)).map (fun z : ℝ ↦ √2 * z + m i) = gaussianReal (m i) 1 := by
    have hmul : (gaussianReal 0 (2⁻¹ : ℝ≥0)).map (fun z : ℝ ↦ √2 * z) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      simp only [mul_zero]
      congr 1
      ext
      push_cast
      rw [Real.sq_sqrt two_pos.le]
      norm_num
    have hadd : (gaussianReal 0 1).map (fun z : ℝ ↦ z + m i) = gaussianReal (m i) 1 := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [show (fun z : ℝ ↦ √2 * z + m i) = (fun z : ℝ ↦ z + m i) ∘ (fun z : ℝ ↦ √2 * z) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul, hadd]
  have hpi_map :
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)).map
          (fun y i ↦ √2 * y i + m i) =
        Measure.pi (fun i : Fin 2 ↦ gaussianReal (m i) 1) := by
    rw [Measure.pi_map_pi
      (fun i ↦ (by fun_prop : Measurable fun z : ℝ ↦ √2 * z + m i).aemeasurable)]
    exact congrArg Measure.pi (funext hstd)
  have hmeas_norm : Measurable (fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) =
        fun p : ℝ × ℝ ↦
          √(σ ^ 2 * ((√(1 - μ ^ 2) * p.1 + μ * x₀) ^ 2 + (√(1 - μ ^ 2) * p.2 + μ * y₀) ^ 2)) := by
      ext p
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasPortChannel]
    rw [hfun]; fun_prop
  have hfactor :
      ((fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) ∘ MeasurableEquiv.finTwoArrow) =
        (fun t : ℝ ↦ s * √t) ∘ (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, z i ^ 2) ∘
          (fun y i ↦ √2 * y i + m i) := by
    ext y
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, Fin.sum_univ_two, m,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : σ * √(1 - μ ^ 2) = s * √2 := by
      dsimp [s, A]
      rw [← Real.sqrt_mul (by positivity),
        show σ ^ 2 * (1 - μ ^ 2) / 2 * 2 = σ ^ 2 * (1 - μ ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    have hsq := norm_sq_fasPortChannel σ μ x₀ y₀ (y 0) (y 1)
    have hsum_eq : s ^ 2 * ((√2 * y 0 + σ * μ * x₀ / s) ^ 2 + (√2 * y 1 + σ * μ * y₀ / s) ^ 2) =
        σ ^ 2 * ((√(1 - μ ^ 2) * y 0 + μ * x₀) ^ 2 + (√(1 - μ ^ 2) * y 1 + μ * y₀) ^ 2) := by
      have hs_ne : s ≠ 0 := hs.ne'
      have hre : s * (√2 * y 0 + σ * μ * x₀ / s) = σ * (√(1 - μ ^ 2) * y 0 + μ * x₀) := by
        calc s * (√2 * y 0 + σ * μ * x₀ / s)
            = (s * √2) * y 0 + σ * μ * x₀ := by field_simp [hs_ne]
          _ = (σ * √(1 - μ ^ 2)) * y 0 + σ * μ * x₀ := by rw [h1]
          _ = σ * (√(1 - μ ^ 2) * y 0 + μ * x₀) := by ring
      have him : s * (√2 * y 1 + σ * μ * y₀ / s) = σ * (√(1 - μ ^ 2) * y 1 + μ * y₀) := by
        calc s * (√2 * y 1 + σ * μ * y₀ / s)
            = (s * √2) * y 1 + σ * μ * y₀ := by field_simp [hs_ne]
          _ = (σ * √(1 - μ ^ 2)) * y 1 + σ * μ * y₀ := by rw [h1]
          _ = σ * (√(1 - μ ^ 2) * y 1 + μ * y₀) := by ring
      calc s ^ 2 * ((√2 * y 0 + σ * μ * x₀ / s) ^ 2 + (√2 * y 1 + σ * μ * y₀ / s) ^ 2)
          = (s * (√2 * y 0 + σ * μ * x₀ / s)) ^ 2 +
              (s * (√2 * y 1 + σ * μ * y₀ / s)) ^ 2 := by ring
        _ = (σ * (√(1 - μ ^ 2) * y 0 + μ * x₀)) ^ 2 +
              (σ * (√(1 - μ ^ 2) * y 1 + μ * y₀)) ^ 2 := by rw [hre, him]
        _ = σ ^ 2 * ((√(1 - μ ^ 2) * y 0 + μ * x₀) ^ 2 +
              (√(1 - μ ^ 2) * y 1 + μ * y₀) ^ 2) := by ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, ← hsum_eq,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [← hmp.map_eq, Measure.map_map hmeas_norm MeasurableEquiv.finTwoArrow.measurable, hfactor,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    hpi_map, TauCeti.Probability.map_sum_sq_pi_gaussianReal_noncentral m]
  have hnc : (∑ i : Fin 2, ‖m i‖₊ ^ 2) =
      ((|μ| * ‖fasReferenceChannel σ x₀ y₀‖).toNNReal / s.toNNReal) ^ 2 := by
    ext
    push_cast
    rw [Fin.sum_univ_two, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hs.le]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    have hsq := norm_sq_fasReferenceChannel σ x₀ y₀
    field_simp [hs.ne']
    rw [sq_abs, hsq]
    ring
  rw [hnc, TauCeti.Probability.noncentralChiMeasure_of_scale_pos hs]
  norm_num

/-- Conditional on fixed reference channel components $(x_0, y_0)$, when $X_k, Y_k$ are independent
zero-mean Gaussians with variance $1/2$, $\sigma > 0$, and $\mu^2 < 1$, the port envelope
$\lvert h_k\rvert$ has degree-two noncentral chi (Rice) law
`TauCeti.Probability.noncentralChiMeasure 2`. -/
theorem hasLaw_norm_fasPortChannel_cond {Xk Yk : Ω → ℝ} {σ μ : ℝ} (hσ : 0 < σ) (hμ : μ ^ 2 < 1)
    (x₀ y₀ : ℝ)
    (hXk : HasLaw Xk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hYk : HasLaw Yk (gaussianReal 0 (2⁻¹ : ℝ≥0)) P)
    (hindep : IndepFun Xk Yk P) :
    HasLaw (fun ω ↦ ‖fasPortChannel σ μ x₀ y₀ (Xk ω) (Yk ω)‖)
      (TauCeti.Probability.noncentralChiMeasure 2
        ((|μ| * ‖fasReferenceChannel σ x₀ y₀‖).toNNReal /
          (√(σ ^ 2 * (1 - μ ^ 2) / 2)).toNNReal)
        (√(σ ^ 2 * (1 - μ ^ 2) / 2))) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_prob hXk
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) =
        fun p : ℝ × ℝ ↦
          √(σ ^ 2 * ((√(1 - μ ^ 2) * p.1 + μ * x₀) ^ 2 + (√(1 - μ ^ 2) * p.2 + μ * y₀) ^ 2)) := by
      ext p
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasPortChannel]
    rw [hfun]; fun_prop
  have hprod : HasLaw (fun ω ↦ (Xk ω, Yk ω))
      ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) P := by
    refine ⟨hXk.aemeasurable.prodMk hYk.aemeasurable, ?_⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hXk.aemeasurable hYk.aemeasurable] at hindep
    rw [hindep, hXk.map_eq, hYk.map_eq]
  refine ⟨hmeas.comp_aemeasurable hprod.aemeasurable, ?_⟩
  change P.map ((fun p : ℝ × ℝ ↦ ‖fasPortChannel σ μ x₀ y₀ p.1 p.2‖) ∘ fun ω ↦ (Xk ω, Yk ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, map_norm_fasPortChannel_prod hσ hμ x₀ y₀]

/-- The degree-two noncentral chi (Rice) measure equals `volume.withDensity` with the positive-line
truncation of `fasPortConditionalPDF`. -/
theorem noncentralChiMeasure_eq_withDensity_fasPortConditionalPDF {σ μ x₁ : ℝ} (hσ : 0 < σ)
    (hμ : μ ^ 2 < 1) (hx₁ : 0 ≤ x₁) :
    TauCeti.Probability.noncentralChiMeasure 2
        ((|μ| * x₁).toNNReal / (√(σ ^ 2 * (1 - μ ^ 2) / 2)).toNNReal)
        (√(σ ^ 2 * (1 - μ ^ 2) / 2)) =
      volume.withDensity (fun xk : ℝ ↦
        if 0 < xk then ENNReal.ofReal (fasPortConditionalPDF σ μ x₁ xk) else 0) := by
  have hA : 0 < σ ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hσ) (sub_pos.mpr hμ)
  have hs : 0 < √(σ ^ 2 * (1 - μ ^ 2) / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs]
  refine withDensity_congr_ae (ae_of_all _ fun xk ↦ ?_)
  dsimp only
  split_ifs with hxk
  · rw [TauCeti.Probability.noncentralChiPDF_eq_ofReal,
      ← fasPortConditionalPDF_eq_noncentralChiPDFReal hσ hμ hx₁ hxk]
  · rw [TauCeti.Probability.noncentralChiPDF_of_nonpos (le_of_not_gt hxk)]

/-- **Probabilistic derivation of the $N$-port joint envelope PDF.** If the $N$ complex Gaussian
input pairs $((X_k, Y_k))_{k \in \mathrm{Fin}\, N}$ are independent with each real component
distributed as $\mathcal{N}(0, 1/2)$, then for $\sigma > 0$, $\mu_1 = \mu(0) = 0$, and
$\mu_k^2 < 1$, the joint law of the $N$-port channel envelopes
$(\lvert h_1\rvert, \dots, \lvert h_N\rvert)$ equals `volume.withDensity` with density
`fasJointEnvelopePDF σ μ` on $(0, \infty)^N$ (and $0$ outside). -/
theorem map_fasChannelVec_norm_eq_withDensity {N : ℕ} [NeZero N] {X Y : Ω → Fin N → ℝ}
    {σ : ℝ} (hσ : 0 < σ) {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1)
    (hlaw : HasLaw (fun ω (k : Fin N) ↦ (X ω k, Y ω k))
      (Measure.pi fun _ : Fin N ↦
        (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) P) :
    P.map (fun ω (k : Fin N) ↦ ‖fasChannelVec σ μ (X ω 0) (Y ω 0) (X ω) (Y ω) k‖) =
      volume.withDensity (fun x : Fin N → ℝ ↦
        if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0) := by
  let g₂ : Measure (ℝ × ℝ) := (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))
  let Φ : (Fin N → ℝ × ℝ) → (Fin N → ℝ) := fun xy k ↦
    ‖fasChannelVec σ μ (xy 0).1 (xy 0).2 (fun j ↦ (xy j).1) (fun j ↦ (xy j).2) k‖
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : k.val = 0
    · have hfun : (fun xy : Fin N → ℝ × ℝ ↦ Φ xy k) =
          fun xy ↦ σ * √((xy 0).1 ^ 2 + (xy 0).2 ^ 2) := by
        ext xy; simp only [Φ, fasChannelVec_def, hk, ↓reduceIte]
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasReferenceChannel,
          Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [hfun]; fun_prop
    · have hfun : (fun xy : Fin N → ℝ × ℝ ↦ Φ xy k) =
          fun xy ↦ √(σ ^ 2 * ((√(1 - μ k ^ 2) * (xy k).1 + μ k * (xy 0).1) ^ 2 +
            (√(1 - μ k ^ 2) * (xy k).2 + μ k * (xy 0).2) ^ 2)) := by
        ext xy; simp only [Φ, fasChannelVec_def, hk, ↓reduceIte]
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasPortChannel]
      rw [hfun]; fun_prop
  have hmap_eq : P.map (fun ω (k : Fin N) ↦ ‖fasChannelVec σ μ (X ω 0) (Y ω 0) (X ω) (Y ω) k‖) =
      (Measure.pi fun _ : Fin N ↦ g₂).map Φ := by
    change P.map (Φ ∘ fun ω k ↦ (X ω k, Y ω k)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  rw [hmap_eq]
  let eXY : (Fin N → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ({k : Fin N // k ≠ 0} → ℝ × ℝ) :=
    (Homeomorph.piSplitAt (0 : Fin N) (fun _ : Fin N ↦ ℝ × ℝ)).toMeasurableEquiv
  let eR : (Fin N → ℝ) ≃ᵐ ℝ × ({k : Fin N // k ≠ 0} → ℝ) :=
    (Homeomorph.piSplitAt (0 : Fin N) (fun _ : Fin N ↦ ℝ)).toMeasurableEquiv
  have hmpXY : MeasurePreserving eXY (Measure.pi fun _ : Fin N ↦ g₂)
      (g₂.prod (Measure.pi fun _ : {k : Fin N // k ≠ 0} ↦ g₂)) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ g₂) 0
  have hmpR : MeasurePreserving eR (volume : Measure (Fin N → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ({k : Fin N // k ≠ 0} → ℝ))) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ (volume : Measure ℝ)) 0
  have hdens_meas : Measurable (fun x : Fin N → ℝ ↦
      if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0) := by
    have hset : MeasurableSet {x : Fin N → ℝ | ∀ k, 0 < x k} := by
      have : {x : Fin N → ℝ | ∀ k, 0 < x k} = ⋂ k : Fin N, (fun x : Fin N → ℝ ↦ x k) ⁻¹' Ioi 0 := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun k ↦ measurableSet_Ioi.preimage (measurable_pi_apply k)
    have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have hpdf_cont : Continuous (fasJointEnvelopePDF σ μ) := by
      rw [funext (fasJointEnvelopePDF_def σ μ)]
      have hfac (k : Fin N) : Continuous (fun x : Fin N → ℝ ↦
          fasPortConditionalPDF σ (μ k) (x 0) (x k)) := by
        simp_rw [fasPortConditionalPDF_def]
        have h1 : Continuous (fun x : Fin N → ℝ ↦
            2 * x k / (σ ^ 2 * (1 - μ k ^ 2)) *
              Real.exp (-(x k ^ 2 + μ k ^ 2 * x 0 ^ 2) / (σ ^ 2 * (1 - μ k ^ 2)))) := by fun_prop
        have h2 : Continuous (fun x : Fin N → ℝ ↦
            Real.besselI 0 (2 * μ k * x 0 * x k / (σ ^ 2 * (1 - μ k ^ 2)))) :=
          hI0.comp (by fun_prop)
        exact h1.mul h2
      fun_prop
    exact Measurable.ite hset (ENNReal.measurable_ofReal.comp hpdf_cont.measurable) measurable_const
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  have h_lhs : (Measure.pi fun _ : Fin N ↦ g₂) (Φ ⁻¹' s) =
      ∫⁻ xy : Fin N → ℝ × ℝ, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ xy)
        ∂(Measure.pi fun _ : Fin N ↦ g₂) := by
    rw [← Measure.map_apply hΦ_meas hs, ← lintegral_indicator_one hs]
    exact lintegral_map (measurable_const.indicator hs) hΦ_meas
  rw [h_lhs]
  change (∫⁻ xy : Fin N → ℝ × ℝ, ((s.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ Φ) xy
    ∂(Measure.pi fun _ : Fin N ↦ g₂)) = _
  rw [← (hmpXY.symm eXY).lintegral_comp ((measurable_const.indicator hs).comp hΦ_meas),
    lintegral_prod (fun a ↦ ((s.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ Φ) (eXY.symm a))
      (((measurable_const.indicator hs).comp hΦ_meas).comp
        (hmpXY.symm eXY).measurable).aemeasurable]
  have hΦ_split (p₀ : ℝ × ℝ) (z : {k : Fin N // k ≠ 0} → ℝ × ℝ) :
      Φ (eXY.symm (p₀, z)) =
        eR.symm (‖fasReferenceChannel σ p₀.1 p₀.2‖,
          fun k : {k : Fin N // k ≠ 0} ↦ ‖fasPortChannel σ (μ k.1) p₀.1 p₀.2 (z k).1 (z k).2‖) := by
    ext k
    have h0 : eXY.symm (p₀, z) 0 = p₀ := by simp [eXY]
    by_cases hk : k = 0
    · subst hk
      simp only [Φ, fasChannelVec_zero, h0]
      symm; simp [eR]
    · have hk' : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hzk : eXY.symm (p₀, z) k = z ⟨k, hk⟩ := by simp [eXY, hk]
      simp only [Φ, fasChannelVec_def, hk', ↓reduceIte, h0, hzk]
      symm; simp [eR, hk]
  simp only [Function.comp_apply]
  simp_rw [hΦ_split]
  have hinner (p₀ : ℝ × ℝ) :
      (∫⁻ z : {k : Fin N // k ≠ 0} → ℝ × ℝ,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm (‖fasReferenceChannel σ p₀.1 p₀.2‖,
            fun k ↦ ‖fasPortChannel σ (μ k.1) p₀.1 p₀.2 (z k).1 (z k).2‖))
          ∂Measure.pi fun _ : {k : Fin N // k ≠ 0} ↦ g₂) =
        ∫⁻ y : {k : Fin N // k ≠ 0} → ℝ,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm (‖fasReferenceChannel σ p₀.1 p₀.2‖, y)) *
            (∏ k : {k : Fin N // k ≠ 0},
              if 0 < y k then
                ENNReal.ofReal
                  (fasPortConditionalPDF σ (μ k.1) ‖fasReferenceChannel σ p₀.1 p₀.2‖ (y k))
              else 0)
          ∂(volume : Measure ({k : Fin N // k ≠ 0} → ℝ)) := by
    let ψ : {k : Fin N // k ≠ 0} → ℝ × ℝ → ℝ :=
      fun k q ↦ ‖fasPortChannel σ (μ k.1) p₀.1 p₀.2 q.1 q.2‖
    have hψ_meas (k : {k : Fin N // k ≠ 0}) : Measurable (ψ k) := by
      have hfun : ψ k = fun q : ℝ × ℝ ↦
          √(σ ^ 2 * ((√(1 - μ k.1 ^ 2) * q.1 + μ k.1 * p₀.1) ^ 2 +
            (√(1 - μ k.1 ^ 2) * q.2 + μ k.1 * p₀.2) ^ 2)) := by
        ext q; dsimp [ψ]; rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasPortChannel]
      rw [hfun]; fun_prop
    let r : ℝ := ‖fasReferenceChannel σ p₀.1 p₀.2‖
    have hr : 0 ≤ r := norm_nonneg _
    have hF_meas : Measurable (fun y : {k : Fin N // k ≠ 0} → ℝ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm (r, y))) :=
      (measurable_const.indicator hs).comp
        (eR.symm.measurable.comp (measurable_const.prodMk measurable_id))
    change (∫⁻ z : {k : Fin N // k ≠ 0} → ℝ × ℝ,
        (fun y : {k : Fin N // k ≠ 0} → ℝ ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm (r, y))) (fun k ↦ ψ k (z k))
        ∂Measure.pi fun _ : {k : Fin N // k ≠ 0} ↦ g₂) = _
    have hmap_ψ : Measurable (fun (z : {k : Fin N // k ≠ 0} → ℝ × ℝ) k ↦ ψ k (z k)) :=
      measurable_pi_iff.mpr fun k ↦ (hψ_meas k).comp (measurable_pi_apply k)
    rw [← lintegral_map hF_meas hmap_ψ, Measure.pi_map_pi (fun k ↦ (hψ_meas k).aemeasurable)]
    have hfactor_meas (k : {k : Fin N // k ≠ 0}) :
        g₂.map (ψ k) =
          volume.withDensity (fun xk : ℝ ↦
            if 0 < xk then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) r xk) else 0) := by
      dsimp [g₂, ψ, r]
      rw [map_norm_fasPortChannel_prod hσ (hμ k.1) p₀.1 p₀.2,
        noncentralChiMeasure_eq_withDensity_fasPortConditionalPDF hσ (hμ k.1) hr]
    simp_rw [hfactor_meas]
    have hf_meas (k : {k : Fin N // k ≠ 0}) :
        Measurable (fun xk : ℝ ↦
          if 0 < xk then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) r xk) else 0) := by
      have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
      have hcont : Continuous (fun xk : ℝ ↦ fasPortConditionalPDF σ (μ k.1) r xk) := by
        simp_rw [fasPortConditionalPDF_def]
        exact (by fun_prop : Continuous fun xk : ℝ ↦
          2 * xk / (σ ^ 2 * (1 - μ k.1 ^ 2)) *
            Real.exp (-(xk ^ 2 + μ k.1 ^ 2 * r ^ 2) / (σ ^ 2 * (1 - μ k.1 ^ 2)))).mul
          (hI0.comp (by fun_prop))
      exact Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp hcont.measurable)
        measurable_const
    have (k : {k : Fin N // k ≠ 0}) :
        SigmaFinite (volume.withDensity (fun xk : ℝ ↦
          if 0 < xk then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) r xk) else 0)) := by
      rw [← hfactor_meas k]
      have : IsProbabilityMeasure (g₂.map (ψ k)) :=
        ⟨by rw [Measure.map_apply (hψ_meas k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
    rw [TauCeti.pi_withDensity (fun _ : {k : Fin N // k ≠ 0} ↦ (volume : Measure ℝ)) hf_meas]
    have hprod_meas : Measurable (fun y : {k : Fin N // k ≠ 0} → ℝ ↦
        ∏ k : {k : Fin N // k ≠ 0},
          if 0 < y k then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) r (y k)) else 0) :=
      Finset.measurable_prod _ fun k _ ↦ (hf_meas k).comp (measurable_pi_apply k)
    rw [lintegral_withDensity_eq_lintegral_mul _ hprod_meas hF_meas]
    refine lintegral_congr fun y ↦ mul_comm _ _
  simp_rw [hinner]
  let G : ℝ → ℝ≥0∞ := fun r ↦
    ∫⁻ y : {k : Fin N // k ≠ 0} → ℝ,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm (r, y)) *
        (∏ k : {k : Fin N // k ≠ 0},
          if 0 < y k then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) r (y k)) else 0)
      ∂(volume : Measure ({k : Fin N // k ≠ 0} → ℝ))
  have hG_meas : Measurable G := by
    have hker : Measurable (fun q : ℝ × ({k : Fin N // k ≠ 0} → ℝ) ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (eR.symm q) *
          ∏ k : {k : Fin N // k ≠ 0},
            if 0 < q.2 k then ENNReal.ofReal (fasPortConditionalPDF σ (μ k.1) q.1 (q.2 k))
            else 0) := by
      refine ((measurable_const.indicator hs).comp eR.symm.measurable).mul ?_
      refine Finset.measurable_prod _ fun k _ ↦ ?_
      have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
      have hcont : Continuous (fun q : ℝ × ({k : Fin N // k ≠ 0} → ℝ) ↦
          fasPortConditionalPDF σ (μ k.1) q.1 (q.2 k)) := by
        simp_rw [fasPortConditionalPDF_def]
        exact (by fun_prop : Continuous fun q : ℝ × ({k : Fin N // k ≠ 0} → ℝ) ↦
          2 * q.2 k / (σ ^ 2 * (1 - μ k.1 ^ 2)) *
            Real.exp (-(q.2 k ^ 2 + μ k.1 ^ 2 * q.1 ^ 2) / (σ ^ 2 * (1 - μ k.1 ^ 2)))).mul
          (hI0.comp (by fun_prop))
      have hset : MeasurableSet {q : ℝ × ({k : Fin N // k ≠ 0} → ℝ) | 0 < q.2 k} :=
        measurableSet_Ioi.preimage ((measurable_pi_apply k).comp measurable_snd)
      exact Measurable.ite hset (ENNReal.measurable_ofReal.comp hcont.measurable) measurable_const
    exact hker.lintegral_prod_right'
  have hnorm0_meas : Measurable (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) := by
    have hfun : (fun p : ℝ × ℝ ↦ ‖fasReferenceChannel σ p.1 p.2‖) =
        fun p : ℝ × ℝ ↦ σ * √(p.1 ^ 2 + p.2 ^ 2) := by
      ext p
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasReferenceChannel,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    rw [hfun]; fun_prop
  change (∫⁻ p₀ : ℝ × ℝ, G ‖fasReferenceChannel σ p₀.1 p₀.2‖ ∂g₂) = _
  rw [← lintegral_map hG_meas hnorm0_meas, map_norm_fasReferenceChannel_prod hσ,
    ProbabilityTheory.rayleighMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_rayleighPDF (σ / √2))
      hG_meas]
  have hrhs_split :
      (∫⁻ x : Fin N → ℝ,
          s.indicator
            (fun x ↦ if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0) x) =
        ∫⁻ r : ℝ, ∫⁻ y : {k : Fin N // k ≠ 0} → ℝ,
          s.indicator
            (fun x ↦ if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0)
            (eR.symm (r, y))
          ∂(volume : Measure ({k : Fin N // k ≠ 0} → ℝ)) ∂(volume : Measure ℝ) := by
    rw [← (hmpR.symm eR).lintegral_comp (hdens_meas.indicator hs),
      lintegral_prod (fun a ↦ s.indicator
        (fun x ↦ if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0)
        (eR.symm a))
        ((hdens_meas.indicator hs).comp (hmpR.symm eR).measurable).aemeasurable]
  rw [hrhs_split]
  refine lintegral_congr fun r ↦ ?_
  dsimp [G]
  rw [← lintegral_const_mul' _ _ (by
    rw [ProbabilityTheory.rayleighPDF_eq_ofReal]
    exact ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hmem : eR.symm (r, y) ∈ s
  · simp only [Set.indicator_of_mem hmem, one_mul]
    have h0 : eR.symm (r, y) 0 = r := by simp [eR]
    have hne (k : {k : Fin N // k ≠ 0}) : eR.symm (r, y) k.1 = y k := by simp [eR, k.2]
    split_ifs with hall
    · have hr0 : 0 < r := by simpa [h0] using hall 0
      have hy0 (k : {k : Fin N // k ≠ 0}) : 0 < y k := by simpa [hne k] using hall k.1
      simp only [hy0, ↓reduceIte]
      rw [ProbabilityTheory.rayleighPDF_eq_ofReal,
        ← fasPortConditionalPDF_zero_corr_eq_rayleighPDFReal hσ hr0.le r,
        ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦
          fasPortConditionalPDF_nonneg hσ (hμ k.1) r (hy0 k).le),
        ← ENNReal.ofReal_mul (fasPortConditionalPDF_nonneg hσ (by norm_num) r hr0.le)]
      congr 1
      rw [fasJointEnvelopePDF_def, Fintype.prod_eq_mul_prod_subtype_ne _ (0 : Fin N), h0, hμ₀]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hne k]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      by_cases hk0 : k = 0
      · subst hk0
        rw [h0] at hk
        rw [ProbabilityTheory.rayleighPDF_of_nonpos hk, zero_mul]
      · have hky : ¬ (0 < y ⟨k, hk0⟩) := by
          have : y ⟨k, hk0⟩ ≤ 0 := by simpa [hne ⟨k, hk0⟩] using hk
          linarith
        have hprod0 :
            (∏ j : {j : Fin N // j ≠ 0},
              if 0 < y j then ENNReal.ofReal (fasPortConditionalPDF σ (μ j.1) r (y j)) else 0) =
              0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨k, hk0⟩) (by simp [hky])
        rw [hprod0, mul_zero]
  · simp [Set.indicator_of_notMem hmem]

/-- The $N$-port joint envelope PDF `fasJointEnvelopePDF σ μ` integrates to $1$ over $(0, \infty)^N$
whenever $\sigma > 0$, $\mu_1 = 0$, and $\mu_k^2 < 1$ for all $k$. -/
theorem setIntegral_fasJointEnvelopePDF_eq_one {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 0 < σ)
    {μ : Fin N → ℝ} (hμ₀ : μ 0 = 0) (hμ : ∀ k, μ k ^ 2 < 1) :
    (∫ x in Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ)), fasJointEnvelopePDF σ μ x) = 1 := by
  let g₂ : Measure (ℝ × ℝ) := (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))
  let P₀ : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ : Fin N ↦ g₂
  have hlaw : HasLaw (fun (ω : Fin N → ℝ × ℝ) (k : Fin N) ↦ ((ω k).1, (ω k).2)) P₀ P₀ :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmap := map_fasChannelVec_norm_eq_withDensity (P := P₀) (X := fun ω k ↦ (ω k).1)
    (Y := fun ω k ↦ (ω k).2) hσ hμ₀ hμ hlaw
  have hprob : IsProbabilityMeasure (P₀.map
      (fun ω (k : Fin N) ↦
        ‖fasChannelVec σ μ (ω 0).1 (ω 0).2 (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) k‖)) := by
    have hΦ_meas : Measurable (fun (ω : Fin N → ℝ × ℝ) (k : Fin N) ↦
        ‖fasChannelVec σ μ (ω 0).1 (ω 0).2 (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) k‖) := by
      refine measurable_pi_iff.mpr fun k ↦ ?_
      by_cases hk : k.val = 0
      · have hfun : (fun ω : Fin N → ℝ × ℝ ↦
            ‖fasChannelVec σ μ (ω 0).1 (ω 0).2 (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) k‖) =
            fun ω ↦ σ * √((ω 0).1 ^ 2 + (ω 0).2 ^ 2) := by
          ext ω; simp only [fasChannelVec_def, hk, ↓reduceIte]
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasReferenceChannel,
            Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
        rw [hfun]; fun_prop
      · have hfun : (fun ω : Fin N → ℝ × ℝ ↦
            ‖fasChannelVec σ μ (ω 0).1 (ω 0).2 (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) k‖) =
            fun ω ↦ √(σ ^ 2 * ((√(1 - μ k ^ 2) * (ω k).1 + μ k * (ω 0).1) ^ 2 +
              (√(1 - μ k ^ 2) * (ω k).2 + μ k * (ω 0).2) ^ 2)) := by
          ext ω; simp only [fasChannelVec_def, hk, ↓reduceIte]
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fasPortChannel]
        rw [hfun]; fun_prop
    exact ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have huniv :
      (volume.withDensity (fun x : Fin N → ℝ ↦
        if ∀ k, 0 < x k then ENNReal.ofReal (fasJointEnvelopePDF σ μ x) else 0)) univ = 1 := by
    rw [← hmap, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hset_eq : (Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ))) = {x : Fin N → ℝ | ∀ k, 0 < x k} := by
    ext x; simp
  have hmeas_set : MeasurableSet (Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hlint :
      (∫⁻ x in Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal (fasJointEnvelopePDF σ μ x)) = 1 := by
    rw [← lintegral_indicator hmeas_set]
    convert huniv using 1
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ))
    · have hx' : ∀ k, 0 < x k := by simpa [hset_eq] using hx
      simp [hx, hx']
    · have hx' : ¬ ∀ k, 0 < x k := by simpa [hset_eq] using hx
      simp [hx, hx']
  have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous (fasJointEnvelopePDF σ μ) := by
    rw [funext (fasJointEnvelopePDF_def σ μ)]
    have hfac (k : Fin N) : Continuous (fun x : Fin N → ℝ ↦
        fasPortConditionalPDF σ (μ k) (x 0) (x k)) := by
      simp_rw [fasPortConditionalPDF_def]
      exact (by fun_prop : Continuous fun x : Fin N → ℝ ↦
        2 * x k / (σ ^ 2 * (1 - μ k ^ 2)) *
          Real.exp (-(x k ^ 2 + μ k ^ 2 * x 0 ^ 2) / (σ ^ 2 * (1 - μ k ^ 2)))).mul
        (hI0.comp (by fun_prop))
    fun_prop
  have hnn : ∀ᵐ x ∂volume.restrict (Set.univ.pi (fun _ : Fin N ↦ Ioi (0 : ℝ))),
      0 ≤ fasJointEnvelopePDF σ μ x := by
    refine (ae_restrict_mem hmeas_set).mono fun x hx ↦ ?_
    exact fasJointEnvelopePDF_nonneg hσ hμ fun k ↦ (hx k (Set.mem_univ k)).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn hcont.aestronglyMeasurable.restrict, hlint,
    ENNReal.toReal_one]

end EnvelopeDistributions

end Papers.arxiv_2205_01711
