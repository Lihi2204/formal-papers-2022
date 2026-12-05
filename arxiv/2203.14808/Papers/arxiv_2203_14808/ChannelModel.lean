module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lokendra Chouhan, Prabhat Kumar Upadhyay,
   Prabhat Kumar Sharma, Anas M. Salhab, "On Anomalous Diffusion of Devices in Molecular
   Communication Network", arXiv:2203.14808 (v1), https://arxiv.org/abs/2203.14808. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Anomalous-Diffusive Mobile Molecular Communication Channel Model

Formalizes Section II of *On Anomalous Diffusion of Devices in Molecular Communication Network*
(`arXiv:2203.14808v1`):
- Time-scaled Brownian motion (SBM) mean square displacement $2 D_\phi t^\alpha$ and
  instantaneous diffusion coefficient $D_\phi(t) = \alpha t^{\alpha - 1} D_\phi$.
- Static first hitting time density $f_{T_h}(t_h \mid r_0)$ (Eq. (1)).
- Mobile transmitter (TX) and receiver (RX) $k$-step Gaussian displacements and relative
  displacement distribution $\mathcal{N}(z_{0,tx} - z_{0,rx}, 2 k D_{t,r} T_s^\alpha)$.
- Folded-normal probability density function $f_{R_k}(r_k)$ (Eq. (2)) of the random
  inter-device distance $R_k = |Z_{k,tx} - Z_{k,rx}|$ and its connection to
  `ProbabilityTheory.gaussianReal`.

## Main declarations

- `Papers.arxiv_2203_14808.msd`: mean square displacement $2 D_\phi t^\alpha$.
- `Papers.arxiv_2203_14808.instDiffCoeff`: instantaneous diffusion coefficient
  $\alpha t^{\alpha - 1} D_\phi$.
- `Papers.arxiv_2203_14808.staticFHTD`: static first hitting time density (Eq. (1)) and
  `integral_Ioi_staticFHTD` ($\int_0^\infty f_{T_h}(t_h \mid r_0)\, dt_h = 1/\alpha$).
- `Papers.arxiv_2203_14808.stepVar`: single-step variance $2 D_\Phi T_s^\alpha$ of mobile TX/RX.
- `Papers.arxiv_2203_14808.distancePDF`: folded-normal PDF $f_{R_k}(r_k)$ (Eq. (2)) and
  strict positivity at $r_k = 0$ (`distancePDF_zero_pos`).
- `Papers.arxiv_2203_14808.hasLaw_sum_increments`: $k$-step SBM position has Gaussian law
  $\mathcal{N}(z_{0,\Phi}, 2 k D_\Phi T_s^\alpha)$.
- `Papers.arxiv_2203_14808.hasLaw_relDisp`: relative displacement $Z_{k,tx} - Z_{k,rx}$ has
  Gaussian law $\mathcal{N}(z_{0,tx} - z_{0,rx}, 2 k (D_{tx} + D_{rx}) T_s^\alpha)$.
- `Papers.arxiv_2203_14808.integral_Ioi_distancePDF_eq_one`: normalization
  $\int_0^\infty f_{R_k}(r_k)\, dr_k = 1$.
- `Papers.arxiv_2203_14808.gaussianReal_abs_mem_eq_integral` and
  `Papers.arxiv_2203_14808.hasLaw_abs_relDisp_mem`: law of $|Z_{k,tx} - Z_{k,rx}|$ on
  measurable subsets of $(0, \infty)$ has density `distancePDF`.

## Source correspondence

- Section II (`msd`, `instDiffCoeff`, `hasDerivAt_half_msd`).
- Section II, Eq. (1) (`staticFHTD`, `staticFHTD_nonneg`, `integral_Ioi_staticFHTD`,
  `integral_Ioi_staticFHTD_normal`).
- Section II, mobile TX/RX displacements (`stepVar`, `hasLaw_sum_increments`, `hasLaw_relDisp`).
- Section II, Eq. (2) (`distancePDF`, `distancePDF_eq_gaussianPDFReal_add`,
  `integral_Ioi_distancePDF_eq_one`, `gaussianReal_abs_mem_eq_integral`, `distancePDF_zero_pos`,
  `hasLaw_abs_relDisp_mem`).
-/

namespace Papers.arxiv_2203_14808

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Pointwise

public section

/-! ### Scaled Brownian motion MSD and instantaneous diffusion coefficient -/

/-- Mean square displacement $\mathrm{MSD}_\phi(t) = 2 D_\phi t^\alpha$ at time $t$ for an entity
with effective diffusion coefficient $D_\phi$ and anomalous diffusion exponent $\alpha$. -/
@[expose] noncomputable def msd (D α t : ℝ) : ℝ :=
  2 * D * t ^ α

/-- Definitional unfolding of `msd`. -/
lemma msd_def (D α t : ℝ) : msd D α t = 2 * D * t ^ α := rfl

/-- Instantaneous time-varying diffusion coefficient $D_\phi(t) = \alpha t^{\alpha - 1} D_\phi$
in time-scaled Brownian motion. -/
@[expose] noncomputable def instDiffCoeff (D α t : ℝ) : ℝ :=
  α * t ^ (α - 1) * D

/-- Definitional unfolding of `instDiffCoeff`. -/
lemma instDiffCoeff_def (D α t : ℝ) : instDiffCoeff D α t = α * t ^ (α - 1) * D := rfl

/-- For normal diffusion ($\alpha = 1$), the instantaneous diffusion coefficient equals $D$. -/
@[simp]
lemma instDiffCoeff_one (D t : ℝ) : instDiffCoeff D 1 t = D := by
  simp [instDiffCoeff_def]

/-- The time derivative of the half-MSD $D t^\alpha$ at any $t > 0$ equals the instantaneous
diffusion coefficient $D_\phi(t) = \alpha t^{\alpha - 1} D_\phi$. -/
theorem hasDerivAt_half_msd (D α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ D * s ^ α) (instDiffCoeff D α t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  simpa [instDiffCoeff_def, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul D

/-! ### Static first hitting time density (Eq. (1)) -/

/-- First hitting time probability density function $f_{T_h}(t_h \mid r_0)$ (Eq. (1)) for
static transmitter and receiver separated by initial distance $r_0 \ge 0$ in a 1-D anomalous
diffusive medium with molecule diffusion coefficient $D_m$ and exponent $\alpha$. -/
@[expose] noncomputable def staticFHTD (D_m α r₀ t_h : ℝ) : ℝ :=
  r₀ / Real.sqrt (4 * Real.pi * D_m * t_h ^ (α + 2)) *
    Real.exp (-r₀ ^ 2 / (4 * D_m * t_h ^ α))

/-- Definitional unfolding of `staticFHTD`. -/
lemma staticFHTD_def (D_m α r₀ t_h : ℝ) :
    staticFHTD D_m α r₀ t_h =
      r₀ / Real.sqrt (4 * Real.pi * D_m * t_h ^ (α + 2)) *
        Real.exp (-r₀ ^ 2 / (4 * D_m * t_h ^ α)) := rfl

/-- `staticFHTD` is non-negative whenever $r_0 \ge 0$. -/
theorem staticFHTD_nonneg {D_m α r₀ t_h : ℝ} (hr₀ : 0 ≤ r₀) :
    0 ≤ staticFHTD D_m α r₀ t_h := by
  rw [staticFHTD_def]
  exact mul_nonneg (div_nonneg hr₀ (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- `staticFHTD` is strictly positive when $r_0 > 0$, $D_m > 0$, and $t_h > 0$. -/
theorem staticFHTD_pos {D_m α r₀ t_h : ℝ} (hDm : 0 < D_m) (hr₀ : 0 < r₀) (ht : 0 < t_h) :
    0 < staticFHTD D_m α r₀ t_h := by
  rw [staticFHTD_def]
  refine mul_pos (div_pos hr₀ (Real.sqrt_pos.mpr ?_)) (Real.exp_pos _)
  positivity

/-- For normal diffusion ($\alpha = 1$), `staticFHTD` simplifies to the classical
1-D inverse-Gaussian first-passage density
$\frac{r_0}{\sqrt{4 \pi D_m t_h^3}} \exp(-r_0^2 / (4 D_m t_h))$. -/
theorem staticFHTD_normal (D_m r₀ t_h : ℝ) :
    staticFHTD D_m 1 r₀ t_h =
      r₀ / Real.sqrt (4 * Real.pi * D_m * t_h ^ 3) * Real.exp (-r₀ ^ 2 / (4 * D_m * t_h)) := by
  rw [staticFHTD_def]
  norm_num [Real.rpow_natCast]

/-- For any anomalous diffusion exponent $\alpha > 0$, $r_0 > 0$, and $D_m > 0$, the static FHTD
is integrable on $(0, \infty)$ via the substitution
$t_h = (r_0^2 / (2 D_m))^{1 / \alpha} u^{-2 / \alpha}$. -/
theorem integrableOn_Ioi_staticFHTD {D_m α r₀ : ℝ} (hDm : 0 < D_m) (hα : 0 < α) (hr₀ : 0 < r₀) :
    IntegrableOn (fun t_h : ℝ ↦ staticFHTD D_m α r₀ t_h) (Ioi 0) := by
  have hc : 0 < r₀ ^ 2 / (2 * D_m) := by positivity
  let A : ℝ := (r₀ ^ 2 / (2 * D_m)) ^ (1 / α)
  have hA : 0 < A := Real.rpow_pos_of_pos hc _
  let φ : ℝ → ℝ := fun u ↦ A * u ^ (-2 / α)
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ
      (A * (-2 / α) * u ^ (-2 / α - 1)) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 / α)) ((-2 / α) * u ^ (-2 / α - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0)
    simpa [φ, mul_assoc] using (h1.const_mul A).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have hpow : x ^ (-2 / α) = y ^ (-2 / α) := mul_left_cancel₀ hA.ne' hxy
    have hexp : -2 / α ≠ 0 := div_ne_zero (by norm_num) hα.ne'
    calc x = (x ^ (-2 / α)) ^ ((-2 / α)⁻¹) := by
          rw [← Real.rpow_mul (mem_Ioi.mp hx).le, mul_inv_cancel₀ hexp, Real.rpow_one]
      _ = (y ^ (-2 / α)) ^ ((-2 / α)⁻¹) := by rw [hpow]
      _ = y := by
          rw [← Real.rpow_mul (mem_Ioi.mp hy).le, mul_inv_cancel₀ hexp, Real.rpow_one]
  have hφ_image : φ '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [φ, mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hA (Real.rpow_pos_of_pos hu _)
    · intro ht
      have hdiv : 0 < t / A := div_pos ht hA
      refine ⟨(t / A) ^ (-α / 2), Real.rpow_pos_of_pos hdiv _, ?_⟩
      rw [← Real.rpow_mul hdiv.le,
        show (-α / 2) * (-2 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one, mul_div_cancel₀ t hA.ne']
  rw [← hφ_image,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj]
  have heq : EqOn
      (fun u : ℝ ↦ |A * (-2 / α) * u ^ (-2 / α - 1)| • staticFHTD D_m α r₀ (φ u))
      (fun u : ℝ ↦ (2 / α) * gaussianPDFReal 0 1 u) (Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    have hφ_pos : 0 < φ u := mul_pos hA (Real.rpow_pos_of_pos hu0 _)
    have hφ_rpow : (φ u) ^ α = (r₀ ^ 2 / (2 * D_m)) * u ^ (-2 : ℝ) := by
      dsimp only [φ, A]
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul hc.le, one_div_mul_cancel hα.ne', Real.rpow_one,
        ← Real.rpow_mul hu0.le, div_mul_cancel₀ (-2) hα.ne']
    have habs : |A * (-2 / α) * u ^ (-2 / α - 1)| = A * (2 / α) * u ^ (-2 / α - 1) := by
      rw [abs_of_neg]
      · ring
      · have hneg : -2 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hA hneg) (Real.rpow_pos_of_pos hu0 _)
    rw [smul_eq_mul, habs, staticFHTD_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_denom : Real.sqrt (4 * Real.pi * D_m * (φ u) ^ (α + 2)) =
        Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹ := by
      have harg : 4 * Real.pi * D_m * (φ u) ^ (α + 2) =
          (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) ^ 2 := by
        rw [Real.rpow_add hφ_pos, Real.rpow_two, hφ_rpow]
        have hu_neg2 : u ^ (-2 : ℝ) = (u⁻¹) ^ 2 := by
          rw [Real.rpow_neg hu0.le, Real.rpow_two, inv_pow]
        have hsq2 : (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) ^ 2 =
            (2 * Real.pi) * r₀ ^ 2 * φ u ^ 2 * u⁻¹ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        rw [hu_neg2, hsq2]
        field_simp [hDm.ne', hu0.ne']
        ring
      rw [harg, Real.sqrt_sq (by positivity)]
    have hexp_arg : -r₀ ^ 2 / (4 * D_m * (φ u) ^ α) = -u ^ 2 / 2 := by
      rw [hφ_rpow]
      have hu_neg2 : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
        rw [Real.rpow_neg hu0.le, Real.rpow_two]
      rw [hu_neg2]
      field_simp [hDm.ne', hr₀.ne', hu0.ne']
      norm_num
    rw [hsqrt_denom, hexp_arg]
    have hpi2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu_pow : u ^ (-2 / α - 1) * u = u ^ (-2 / α) := by
      rw [Real.rpow_sub hu0, Real.rpow_one, div_mul_cancel₀ _ hu0.ne']
    calc A * (2 / α) * u ^ (-2 / α - 1) *
          (r₀ / (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) * Real.exp (-u ^ 2 / 2))
        = (2 / α) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) *
            ((A * (u ^ (-2 / α - 1) * u)) / φ u) := by
          field_simp [hpi2, hr₀.ne', hφ_pos.ne', hu0.ne', hα.ne']
      _ = (2 / α) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
          rw [hu_pow]
          have hφ_ne : φ u ≠ 0 := hφ_pos.ne'
          have hφ_eq : A * u ^ (-2 / α) = φ u := rfl
          rw [hφ_eq, div_self hφ_ne, mul_one]
          ring
  have hint : IntegrableOn (fun u : ℝ ↦ (2 / α) * gaussianPDFReal 0 1 u) (Ioi 0) :=
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi 0)).const_mul (2 / α)
  exact hint.congr_fun (fun u hu ↦ (heq hu).symm) measurableSet_Ioi

/-- For any anomalous diffusion exponent $\alpha > 0$, $r_0 > 0$, and $D_m > 0$, the static FHTD
integrates to $1 / \alpha$ over $t_h \in (0, \infty)$ via the substitution
$t_h = (r_0^2 / (2 D_m))^{1 / \alpha} u^{-2 / \alpha}$. -/
theorem integral_Ioi_staticFHTD {D_m α r₀ : ℝ} (hDm : 0 < D_m) (hα : 0 < α) (hr₀ : 0 < r₀) :
    ∫ t_h in Ioi (0 : ℝ), staticFHTD D_m α r₀ t_h = 1 / α := by
  have hc : 0 < r₀ ^ 2 / (2 * D_m) := by positivity
  let A : ℝ := (r₀ ^ 2 / (2 * D_m)) ^ (1 / α)
  have hA : 0 < A := Real.rpow_pos_of_pos hc _
  let φ : ℝ → ℝ := fun u ↦ A * u ^ (-2 / α)
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ
      (A * (-2 / α) * u ^ (-2 / α - 1)) (Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 / α)) ((-2 / α) * u ^ (-2 / α - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0)
    simpa [φ, mul_assoc] using (h1.const_mul A).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro x hx y hy hxy
    have hpow : x ^ (-2 / α) = y ^ (-2 / α) := mul_left_cancel₀ hA.ne' hxy
    have hexp : -2 / α ≠ 0 := div_ne_zero (by norm_num) hα.ne'
    calc x = (x ^ (-2 / α)) ^ ((-2 / α)⁻¹) := by
          rw [← Real.rpow_mul (mem_Ioi.mp hx).le, mul_inv_cancel₀ hexp, Real.rpow_one]
      _ = (y ^ (-2 / α)) ^ ((-2 / α)⁻¹) := by rw [hpow]
      _ = y := by
          rw [← Real.rpow_mul (mem_Ioi.mp hy).le, mul_inv_cancel₀ hexp, Real.rpow_one]
  have hφ_image : φ '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [φ, mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hA (Real.rpow_pos_of_pos hu _)
    · intro ht
      have hdiv : 0 < t / A := div_pos ht hA
      refine ⟨(t / A) ^ (-α / 2), Real.rpow_pos_of_pos hdiv _, ?_⟩
      rw [← Real.rpow_mul hdiv.le,
        show (-α / 2) * (-2 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one, mul_div_cancel₀ t hA.ne']
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj (fun t ↦ staticFHTD D_m α r₀ t)
  rw [hφ_image] at hsubst
  rw [hsubst]
  have heq : EqOn
      (fun u : ℝ ↦ |A * (-2 / α) * u ^ (-2 / α - 1)| • staticFHTD D_m α r₀ (φ u))
      (fun u : ℝ ↦ (2 / α) * gaussianPDFReal 0 1 u) (Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    have hφ_pos : 0 < φ u := mul_pos hA (Real.rpow_pos_of_pos hu0 _)
    have hφ_rpow : (φ u) ^ α = (r₀ ^ 2 / (2 * D_m)) * u ^ (-2 : ℝ) := by
      dsimp only [φ, A]
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul hc.le, one_div_mul_cancel hα.ne', Real.rpow_one,
        ← Real.rpow_mul hu0.le, div_mul_cancel₀ (-2) hα.ne']
    have habs : |A * (-2 / α) * u ^ (-2 / α - 1)| = A * (2 / α) * u ^ (-2 / α - 1) := by
      rw [abs_of_neg]
      · ring
      · have hneg : -2 / α < 0 := div_neg_of_neg_of_pos (by norm_num) hα
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hA hneg) (Real.rpow_pos_of_pos hu0 _)
    rw [smul_eq_mul, habs, staticFHTD_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_denom : Real.sqrt (4 * Real.pi * D_m * (φ u) ^ (α + 2)) =
        Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹ := by
      have harg : 4 * Real.pi * D_m * (φ u) ^ (α + 2) =
          (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) ^ 2 := by
        rw [Real.rpow_add hφ_pos, Real.rpow_two, hφ_rpow]
        have hu_neg2 : u ^ (-2 : ℝ) = (u⁻¹) ^ 2 := by
          rw [Real.rpow_neg hu0.le, Real.rpow_two, inv_pow]
        have hsq2 : (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) ^ 2 =
            (2 * Real.pi) * r₀ ^ 2 * φ u ^ 2 * u⁻¹ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        rw [hu_neg2, hsq2]
        field_simp [hDm.ne', hu0.ne']
        ring
      rw [harg, Real.sqrt_sq (by positivity)]
    have hexp_arg : -r₀ ^ 2 / (4 * D_m * (φ u) ^ α) = -u ^ 2 / 2 := by
      rw [hφ_rpow]
      have hu_neg2 : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
        rw [Real.rpow_neg hu0.le, Real.rpow_two]
      rw [hu_neg2]
      field_simp [hDm.ne', hr₀.ne', hu0.ne']
      norm_num
    rw [hsqrt_denom, hexp_arg]
    have hpi2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hu_pow : u ^ (-2 / α - 1) * u = u ^ (-2 / α) := by
      rw [Real.rpow_sub hu0, Real.rpow_one, div_mul_cancel₀ _ hu0.ne']
    calc A * (2 / α) * u ^ (-2 / α - 1) *
          (r₀ / (Real.sqrt (2 * Real.pi) * r₀ * φ u * u⁻¹) * Real.exp (-u ^ 2 / 2))
        = (2 / α) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) *
            ((A * (u ^ (-2 / α - 1) * u)) / φ u) := by
          field_simp [hpi2, hr₀.ne', hφ_pos.ne', hu0.ne', hα.ne']
      _ = (2 / α) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
          rw [hu_pow]
          have hφ_ne : φ u ≠ 0 := hφ_pos.ne'
          have hφ_eq : A * u ^ (-2 / α) = φ u := rfl
          rw [hφ_eq, div_self hφ_ne, mul_one]
          ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul]
  have hhalf : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hrewrite : (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) =
        (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      ext u; congr 2; ring
    rw [hrewrite, MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have htwo_ne : Real.sqrt (2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hdiv, Real.sqrt_mul (by norm_num)]
    field_simp [hpi_ne, htwo_ne]
  rw [hhalf]
  field_simp [hα.ne']

/-- For normal diffusion ($\alpha = 1$), $r_0 > 0$, and $D_m > 0$, the static FHTD integrates to
$1$ over $t_h \in (0, \infty)$. -/
theorem integral_Ioi_staticFHTD_normal {D_m r₀ : ℝ} (hDm : 0 < D_m) (hr₀ : 0 < r₀) :
    ∫ t_h in Ioi (0 : ℝ), staticFHTD D_m 1 r₀ t_h = 1 := by
  simpa using integral_Ioi_staticFHTD hDm zero_lt_one hr₀

/-! ### Mobile TX and RX Gaussian positions and relative displacement -/

/-- Single-step displacement variance $2 D_\Phi T_s^\alpha$ over a sampling interval $T_s$ for
entity $\Phi \in \{tx, rx\}$ with diffusion coefficient $D_\Phi$. -/
@[expose] noncomputable def stepVar (D T_s α : ℝ) : ℝ :=
  2 * D * T_s ^ α

/-- Definitional unfolding of `stepVar`. -/
lemma stepVar_def (D T_s α : ℝ) : stepVar D T_s α = 2 * D * T_s ^ α := rfl

/-- `stepVar` is non-negative when $D \ge 0$ and $T_s \ge 0$. -/
lemma stepVar_nonneg {D T_s α : ℝ} (hD : 0 ≤ D) (hTs : 0 ≤ T_s) :
    0 ≤ stepVar D T_s α := by
  rw [stepVar_def]
  exact mul_nonneg (mul_nonneg zero_le_two hD) (Real.rpow_nonneg hTs α)

private lemma indepFun_of_ae_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    {f f' : Ω → α} {g g' : Ω → β}
    (h : IndepFun f g μ) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    IndepFun f' g' μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 : f' ⁻¹' s =ᵐ[μ] f ⁻¹' s := by
    filter_upwards [hf] with ω hω
    change f' ω ∈ s ↔ f ω ∈ s
    rw [hω]
  have h2 : g' ⁻¹' t =ᵐ[μ] g ⁻¹' t := by
    filter_upwards [hg] with ω hω
    change g' ω ∈ t ↔ g ω ∈ t
    rw [hω]
  have h12 : (f' ⁻¹' s ∩ g' ⁻¹' t : Set Ω) =ᵐ[μ] (f ⁻¹' s ∩ g ⁻¹' t : Set Ω) := by
    filter_upwards [hf, hg] with ω hω1 hω2
    change (f' ω ∈ s ∧ g' ω ∈ t) ↔ (f ω ∈ s ∧ g ω ∈ t)
    rw [hω1, hω2]
  rw [measure_congr h12, measure_congr h1, measure_congr h2]
  exact h s t hs ht

private lemma iIndepFun_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : iIndepFun f P) (hfg : ∀ i, f i =ᵐ[P] g i) :
    iIndepFun g P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have h_each : ∀ i ∈ S, g i ⁻¹' sets i =ᵐ[P] f i ⁻¹' sets i := fun i _ ↦ by
    filter_upwards [hfg i] with ω hω
    change g i ω ∈ sets i ↔ f i ω ∈ sets i
    rw [hω]
  have hall : ∀ T : Finset ℕ, ∀ᵐ ω ∂P, ∀ i ∈ T, f i ω = g i ω := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ by simp at h
    | insert a s _ ih =>
      filter_upwards [hfg a, ih] with ω ha hs i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha
      · exact hs i his
  have h_inter : (⋂ i ∈ S, g i ⁻¹' sets i) =ᵐ[P] (⋂ i ∈ S, f i ⁻¹' sets i) := by
    filter_upwards [hall S] with ω hω
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by rw [hω i hi]; exact h i hi,
      fun h i hi ↦ by rw [← hω i hi]; exact h i hi⟩
  rw [measure_congr h_inter, Finset.prod_congr rfl fun i hi ↦ measure_congr (h_each i hi)]
  exact hf S hsets

private lemma indepFun_finset_sum_of_notMem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hindep : iIndepFun f P) (hmeas : ∀ i, AEMeasurable (f i) P)
    {s : Finset ℕ} {n : ℕ} (hn : n ∉ s) :
    IndepFun (fun ω ↦ ∑ i ∈ s, f i ω) (f n) P := by
  let g : ℕ → Ω → ℝ := fun i ↦ (hmeas i).mk (f i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ (hmeas i).measurable_mk
  have hg_ae : ∀ i, f i =ᵐ[P] g i := fun i ↦ (hmeas i).ae_eq_mk
  have hg_indep : iIndepFun g P := iIndepFun_of_ae_eq hindep hg_ae
  have hfin : IndepFun (fun ω (i : s) ↦ g i ω) (fun ω (i : ({n} : Finset ℕ)) ↦ g i ω) P :=
    hg_indep.indepFun_finset s {n} (Finset.disjoint_singleton_right.mpr hn) hg_meas
  have hφ : Measurable (fun x : s → ℝ ↦ ∑ i : s, x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hψ : Measurable (fun x : ({n} : Finset ℕ) → ℝ ↦ x ⟨n, Finset.mem_singleton_self n⟩) :=
    measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
  have hcomp : IndepFun (fun ω ↦ ∑ i ∈ s, g i ω) (g n) P := by
    have h := hfin.comp hφ hψ
    have hleft : (fun x : s → ℝ ↦ ∑ i : s, x i) ∘ (fun ω (i : s) ↦ g i ω) =
        fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω
      exact Finset.sum_coe_sort s (fun i ↦ g i ω)
    rw [hleft] at h
    exact h
  have hsum_ae : ∀ t : Finset ℕ,
      (fun ω ↦ ∑ i ∈ t, g i ω) =ᵐ[P] (fun ω ↦ ∑ i ∈ t, f i ω) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Filter.EventuallyEq.rfl
    | insert a t hat ih =>
      filter_upwards [hg_ae a, ih] with ω ha ht
      change ∑ i ∈ t, g i ω = ∑ i ∈ t, f i ω at ht
      simp only [Finset.sum_insert hat]
      rw [ha, ht]
  exact indepFun_of_ae_eq hcomp (hsum_ae s) (hg_ae n).symm

/-- Sum of $k$ independent zero-mean Gaussian displacements $\Delta z_\Phi \sim \mathcal{N}(0, v)$
shifted by initial position $z_{0,\Phi}$ follows $\mathcal{N}(z_{0,\Phi}, k v)$. -/
theorem hasLaw_sum_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (z₀ : ℝ) (v : ℝ≥0) (Δz : ℕ → Ω → ℝ)
    (hindep : iIndepFun Δz P)
    (hlaw : ∀ ν, HasLaw (Δz ν) (gaussianReal 0 v) P) (k : ℕ) :
    HasLaw (fun ω ↦ z₀ + ∑ ν ∈ Finset.range k, Δz ν ω) (gaussianReal z₀ (k * v)) P := by
  suffices hsum : HasLaw (fun ω ↦ ∑ ν ∈ Finset.range k, Δz ν ω) (gaussianReal 0 (k * v)) P by
    simpa [add_comm] using gaussianReal_add_const hsum z₀
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  | succ n ih =>
    have hsplit : (fun ω ↦ ∑ ν ∈ Finset.range (n + 1), Δz ν ω) =
        (fun ω ↦ ∑ ν ∈ Finset.range n, Δz ν ω) + Δz n := by
      ext ω; exact Finset.sum_range_succ (fun ν ↦ Δz ν ω) n
    have hind : IndepFun (fun ω ↦ ∑ ν ∈ Finset.range n, Δz ν ω) (Δz n) P :=
      indepFun_finset_sum_of_notMem
        hindep (fun i ↦ (hlaw i).aemeasurable) Finset.notMem_range_self
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind ih (hlaw n)
    have hmeas : AEMeasurable (fun ω ↦ ∑ ν ∈ Finset.range (n + 1), Δz ν ω) P := by
      rw [hsplit]
      exact ih.aemeasurable.add (hlaw n).aemeasurable
    refine ⟨hmeas, ?_⟩
    rw [hsplit, hadd, zero_add]
    congr 1
    push_cast
    ring

/-- Relative displacement $Z_{k,tx} - Z_{k,rx}$ between independent mobile TX and RX at step $k$
follows $\mathcal{N}(z_{0,tx} - z_{0,rx}, 2 k (D_{tx} + D_{rx}) T_s^\alpha)$. -/
theorem hasLaw_relDisp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z₀_tx z₀_rx : ℝ} {v_tx v_rx : ℝ≥0}
    {Z_tx Z_rx : Ω → ℝ} (hind : IndepFun Z_tx Z_rx P)
    (htx : HasLaw Z_tx (gaussianReal z₀_tx v_tx) P)
    (hrx : HasLaw Z_rx (gaussianReal z₀_rx v_rx) P) :
    HasLaw (fun ω ↦ Z_tx ω - Z_rx ω) (gaussianReal (z₀_tx - z₀_rx) (v_tx + v_rx)) P := by
  have hneg : HasLaw (-Z_rx) (gaussianReal (-z₀_rx) v_rx) P := gaussianReal_neg hrx
  have hind_neg : IndepFun Z_tx (-Z_rx) P := hind.comp measurable_id measurable_neg
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_neg htx hneg
  have hsub : (fun ω ↦ Z_tx ω - Z_rx ω) = Z_tx + -Z_rx := by
    ext ω; exact sub_eq_add_neg (Z_tx ω) (Z_rx ω)
  have hmeas : AEMeasurable (fun ω ↦ Z_tx ω - Z_rx ω) P := by
    rw [hsub]
    exact htx.aemeasurable.add hneg.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hsub, hadd, sub_eq_add_neg]

/-! ### Folded-normal distance PDF $f_{R_k}(r_k)$ (Eq. (2)) -/

/-- Folded-normal probability density function $f_{R_k}(r_k)$ (Eq. (2)) of the distance
$R_k = |Z_{k,tx} - Z_{k,rx}|$ between mobile TX and RX in the $k$th sampling interval, where
$r_0 = |z_{0,tx} - z_{0,rx}|$ and $\sigma_k = \sqrt{2 k T_s^\alpha D_{t,r}}$. -/
@[expose] noncomputable def distancePDF (r₀ σ_k r_k : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
    ∑ l ∈ Finset.Icc 1 2,
      Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ l * (r₀ * r_k / σ_k ^ 2))

/-- Definitional unfolding of `distancePDF`. -/
lemma distancePDF_def (r₀ σ_k r_k : ℝ) :
    distancePDF r₀ σ_k r_k =
      1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
        ∑ l ∈ Finset.Icc 1 2,
          Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ l * (r₀ * r_k / σ_k ^ 2)) := rfl

/-- `distancePDF` is non-negative for all $r_0, \sigma_k, r_k \in \mathbb{R}$. -/
theorem distancePDF_nonneg (r₀ σ_k r_k : ℝ) : 0 ≤ distancePDF r₀ σ_k r_k := by
  rw [distancePDF_def]
  refine mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- Exact identity expressing `distancePDF r₀ σ_k r_k` as the sum of two Gaussian densities
`gaussianPDFReal r₀ v r_k + gaussianPDFReal (-r₀) v r_k` where $v = \sigma_k^2 > 0$. -/
theorem distancePDF_eq_gaussianPDFReal_add (r₀ : ℝ) {σ_k : ℝ} (hσ : 0 < σ_k) (r_k : ℝ) :
    distancePDF r₀ σ_k r_k =
      gaussianPDFReal r₀ (Real.toNNReal (σ_k ^ 2)) r_k +
        gaussianPDFReal (-r₀) (Real.toNNReal (σ_k ^ 2)) r_k := by
  have hσ2 : σ_k ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hv_coe : (Real.toNNReal (σ_k ^ 2) : ℝ) = σ_k ^ 2 :=
    Real.coe_toNNReal (σ_k ^ 2) (sq_nonneg σ_k)
  have hsum : (∑ l ∈ Finset.Icc 1 2,
      Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ l * (r₀ * r_k / σ_k ^ 2))) =
      Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) - r₀ * r_k / σ_k ^ 2) +
        Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + r₀ * r_k / σ_k ^ 2) := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [sub_eq_add_neg]
  rw [distancePDF_def, hsum, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [one_div, hv_coe, sub_neg_eq_add]
  have h1 : Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
      Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + r₀ * r_k / σ_k ^ 2) =
      Real.exp (-(r_k - r₀) ^ 2 / (2 * σ_k ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hσ2]
    ring
  have h2 : Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
      Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) - r₀ * r_k / σ_k ^ 2) =
      Real.exp (-(r_k + r₀) ^ 2 / (2 * σ_k ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hσ2]
    ring
  calc (Real.sqrt (2 * Real.pi * σ_k ^ 2))⁻¹ * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
        (Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) - r₀ * r_k / σ_k ^ 2) +
          Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + r₀ * r_k / σ_k ^ 2))
      = (Real.sqrt (2 * Real.pi * σ_k ^ 2))⁻¹ *
          (Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
            Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + r₀ * r_k / σ_k ^ 2)) +
        (Real.sqrt (2 * Real.pi * σ_k ^ 2))⁻¹ *
          (Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
            Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) - r₀ * r_k / σ_k ^ 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi * σ_k ^ 2))⁻¹ * Real.exp (-(r_k - r₀) ^ 2 / (2 * σ_k ^ 2)) +
        (Real.sqrt (2 * Real.pi * σ_k ^ 2))⁻¹ * Real.exp (-(r_k + r₀) ^ 2 / (2 * σ_k ^ 2)) := by
      rw [h1, h2]

private lemma setIntegral_neg_set_eq (f : ℝ → ℝ) (hf : StronglyMeasurable f)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in -s, f x = ∫ x in s, f (-x) := by
  have hrm : (volume.restrict s).map Neg.neg = volume.restrict (-s) := by
    have h1 := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg hs.neg
    rw [Measure.map_neg_eq_self] at h1
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (-s) = s := by
      ext x; simp
    rw [hpre] at h1
    exact h1.symm
  rw [← hrm, MeasureTheory.integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]

/-- The folded-normal distance PDF $f_{R_k}(r_k)$ is integrable on $(0, \infty)$ for every
$r_0 \in \mathbb{R}$ and $\sigma_k > 0$. -/
theorem integrableOn_Ioi_distancePDF (r₀ : ℝ) {σ_k : ℝ} (hσ : 0 < σ_k) :
    IntegrableOn (distancePDF r₀ σ_k) (Ioi 0) := by
  let v : ℝ≥0 := Real.toNNReal (σ_k ^ 2)
  have hsum : IntegrableOn
      (fun r_k : ℝ ↦ gaussianPDFReal r₀ v r_k + gaussianPDFReal (-r₀) v r_k) (Ioi 0) :=
    ((integrable_gaussianPDFReal r₀ v).integrableOn (s := Ioi 0)).add
      ((integrable_gaussianPDFReal (-r₀) v).integrableOn (s := Ioi 0))
  exact hsum.congr_fun (fun r_k _ ↦ (distancePDF_eq_gaussianPDFReal_add r₀ hσ r_k).symm)
    measurableSet_Ioi

/-- The folded-normal distance PDF $f_{R_k}(r_k)$ integrates to $1$ on $(0, \infty)$ for every
$r_0 \in \mathbb{R}$ and $\sigma_k > 0$. -/
theorem integral_Ioi_distancePDF_eq_one (r₀ : ℝ) {σ_k : ℝ} (hσ : 0 < σ_k) :
    ∫ r_k in Ioi (0 : ℝ), distancePDF r₀ σ_k r_k = 1 := by
  let v : ℝ≥0 := Real.toNNReal (σ_k ^ 2)
  have hv : v ≠ 0 := by
    intro h
    have : σ_k ^ 2 = 0 := by
      have := congrArg NNReal.toReal h
      simpa [v, Real.coe_toNNReal (σ_k ^ 2) (sq_nonneg σ_k)] using this
    exact pow_ne_zero 2 hσ.ne' this
  have hcongr : EqOn (distancePDF r₀ σ_k)
      (fun r_k ↦ gaussianPDFReal r₀ v r_k + gaussianPDFReal (-r₀) v r_k) (Ioi 0) :=
    fun r_k _ ↦ distancePDF_eq_gaussianPDFReal_add r₀ hσ r_k
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_add (integrable_gaussianPDFReal r₀ v).integrableOn
      (integrable_gaussianPDFReal (-r₀) v).integrableOn]
  have hrefl : ∫ r_k in Ioi (0 : ℝ), gaussianPDFReal (-r₀) v r_k =
      ∫ r_k in Iic (0 : ℝ), gaussianPDFReal r₀ v r_k := by
    have hneg_Iic : -(Iic (0 : ℝ)) = Ici (0 : ℝ) := by
      ext x; simp
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, ← hneg_Iic,
      setIntegral_neg_set_eq (gaussianPDFReal (-r₀) v)
        (stronglyMeasurable_gaussianPDFReal (-r₀) v) measurableSet_Iic]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    simp only [gaussianPDFReal_def, sub_neg_eq_add]
    congr 2; ring
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := Set.compl_Iic
  rw [hrefl, add_comm, ← hcompl,
    MeasureTheory.integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal r₀ v),
    integral_gaussianPDFReal_eq_one r₀ hv]

/-- For any Gaussian relative displacement $Z \sim \mathcal{N}(\mu, \sigma_k^2)$ with
$|\mu| = r_0$ and $\sigma_k > 0$, and every measurable subset $s \subseteq (0, \infty)$,
the probability $\mathbb{P}(|Z| \in s)$ is given by integrating `distancePDF r₀ σ_k` over $s$. -/
theorem gaussianReal_abs_mem_eq_integral {μ : ℝ} {σ_k : ℝ} (hσ : 0 < σ_k)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_pos : s ⊆ Ioi 0) :
    gaussianReal μ (Real.toNNReal (σ_k ^ 2)) {x : ℝ | |x| ∈ s} =
      ENNReal.ofReal (∫ r_k in s, distancePDF |μ| σ_k r_k) := by
  let v : ℝ≥0 := Real.toNNReal (σ_k ^ 2)
  have hv : v ≠ 0 := by
    intro h
    have : σ_k ^ 2 = 0 := by
      have := congrArg NNReal.toReal h
      simpa [v, Real.coe_toNNReal (σ_k ^ 2) (sq_nonneg σ_k)] using this
    exact pow_ne_zero 2 hσ.ne' this
  have hpre : {x : ℝ | |x| ∈ s} = s ∪ -s := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_neg]
    constructor
    · intro hx
      rcases le_total 0 x with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hx
      · right; rwa [abs_of_nonpos h0] at hx
    · rintro (hx | hx)
      · have hx0 : 0 < x := hs_pos hx
        rwa [abs_of_pos hx0]
      · have hx0 : 0 < -x := hs_pos hx
        rwa [abs_of_neg (by linarith)]
  have hdisj : Disjoint s (-s) := by
    rw [Set.disjoint_left]
    intro x hx hnx
    have hx0 : 0 < x := hs_pos hx
    have hnx0 : 0 < -x := hs_pos (mem_neg.mp hnx)
    linarith
  rw [hpre, measure_union hdisj hs.neg,
    gaussianReal_apply_eq_integral μ hv s, gaussianReal_apply_eq_integral μ hv (-s)]
  have hneg_part : ∫ x in -s, gaussianPDFReal μ v x =
      ∫ r_k in s, gaussianPDFReal (-μ) v r_k := by
    rw [setIntegral_neg_set_eq (gaussianPDFReal μ v)
      (stronglyMeasurable_gaussianPDFReal μ v) hs]
    refine MeasureTheory.setIntegral_congr_fun hs fun r_k _ ↦ ?_
    simp only [gaussianPDFReal_def, sub_neg_eq_add]
    congr 2; ring
  rw [hneg_part, ← ENNReal.ofReal_add
    (MeasureTheory.setIntegral_nonneg hs fun x _ ↦ gaussianPDFReal_nonneg μ v x)
    (MeasureTheory.setIntegral_nonneg hs fun x _ ↦ gaussianPDFReal_nonneg (-μ) v x),
    ← MeasureTheory.integral_add (integrable_gaussianPDFReal μ v).integrableOn
      (integrable_gaussianPDFReal (-μ) v).integrableOn]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hs fun r_k _ ↦ ?_
  change gaussianPDFReal μ (Real.toNNReal (σ_k ^ 2)) r_k +
      gaussianPDFReal (-μ) (Real.toNNReal (σ_k ^ 2)) r_k = distancePDF |μ| σ_k r_k
  have hcongr := distancePDF_eq_gaussianPDFReal_add |μ| hσ r_k
  rcases le_total 0 μ with hμ | hμ
  · rw [abs_of_nonneg hμ] at hcongr ⊢
    exact hcongr.symm
  · rw [abs_of_nonpos hμ] at hcongr ⊢
    rw [neg_neg] at hcongr
    rw [add_comm]
    exact hcongr.symm

/-- At zero inter-device separation $r_k = 0$, the distance density $f_{R_k}(0)$ is strictly
positive for all $r_0 \in \mathbb{R}$ and $\sigma_k > 0$ (Section II). -/
theorem distancePDF_zero_pos (r₀ : ℝ) {σ_k : ℝ} (hσ : 0 < σ_k) :
    0 < distancePDF r₀ σ_k 0 := by
  rw [distancePDF_eq_gaussianPDFReal_add r₀ hσ 0]
  have hp1 : 0 < gaussianPDFReal r₀ (Real.toNNReal (σ_k ^ 2)) 0 := by
    rw [gaussianPDFReal_def]
    have hcoe : (Real.toNNReal (σ_k ^ 2) : ℝ) = σ_k ^ 2 :=
      Real.coe_toNNReal (σ_k ^ 2) (sq_nonneg σ_k)
    rw [hcoe]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hp2 : 0 < gaussianPDFReal (-r₀) (Real.toNNReal (σ_k ^ 2)) 0 := by
    rw [gaussianPDFReal_def]
    have hcoe : (Real.toNNReal (σ_k ^ 2) : ℝ) = σ_k ^ 2 :=
      Real.coe_toNNReal (σ_k ^ 2) (sq_nonneg σ_k)
    rw [hcoe]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  exact add_pos hp1 hp2

/-- End-to-end mobile TX/RX distance law: given $k$ independent Gaussian increments for TX and RX
with variances $v_{tx}, v_{rx} > 0$, initial positions $z_{0,tx}, z_{0,rx}$, and
$\sigma_k = \sqrt{k (v_{tx} + v_{rx})}$, the random inter-device distance
$R_k(\omega) = |Z_{k,tx}(\omega) - Z_{k,rx}(\omega)|$ has density
`distancePDF |z₀_tx - z₀_rx| σ_k` on $(0, \infty)$. -/
theorem hasLaw_abs_relDisp_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (z₀_tx z₀_rx : ℝ) {v_tx v_rx : ℝ≥0}
    (hv : 0 < (v_tx : ℝ) + (v_rx : ℝ))
    {Δz_tx Δz_rx : ℕ → Ω → ℝ}
    (hind_tx : iIndepFun Δz_tx P) (hind_rx : iIndepFun Δz_rx P)
    (hlaw_tx : ∀ ν, HasLaw (Δz_tx ν) (gaussianReal 0 v_tx) P)
    (hlaw_rx : ∀ ν, HasLaw (Δz_rx ν) (gaussianReal 0 v_rx) P)
    {k : ℕ} (hk : 1 ≤ k)
    (hind_pair : IndepFun
      (fun ω ↦ z₀_tx + ∑ ν ∈ Finset.range k, Δz_tx ν ω)
      (fun ω ↦ z₀_rx + ∑ ν ∈ Finset.range k, Δz_rx ν ω) P)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_pos : s ⊆ Ioi 0)
    [IsProbabilityMeasure P] :
    P {ω : Ω | |(z₀_tx + ∑ ν ∈ Finset.range k, Δz_tx ν ω) -
        (z₀_rx + ∑ ν ∈ Finset.range k, Δz_rx ν ω)| ∈ s} =
      ENNReal.ofReal
        (∫ r_k in s, distancePDF |z₀_tx - z₀_rx|
          (Real.sqrt ((k : ℝ) * ((v_tx : ℝ) + (v_rx : ℝ)))) r_k) := by
  have htx := hasLaw_sum_increments z₀_tx v_tx Δz_tx hind_tx hlaw_tx k
  have hrx := hasLaw_sum_increments z₀_rx v_rx Δz_rx hind_rx hlaw_rx k
  have hrel := hasLaw_relDisp hind_pair htx hrx
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  let σ_k : ℝ := Real.sqrt ((k : ℝ) * ((v_tx : ℝ) + (v_rx : ℝ)))
  have hσ : 0 < σ_k := Real.sqrt_pos.mpr (mul_pos hk' hv)
  have hvar : Real.toNNReal (σ_k ^ 2) = (k : ℝ≥0) * v_tx + (k : ℝ≥0) * v_rx := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt (mul_nonneg hk'.le hv.le),
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast]
    ring
  have hset : {x : ℝ | |x| ∈ s} = s ∪ -s := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_neg]
    constructor
    · intro hx
      rcases le_total 0 x with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hx
      · right; rwa [abs_of_nonpos h0] at hx
    · rintro (hx | hx)
      · have hx0 : 0 < x := hs_pos hx
        rwa [abs_of_pos hx0]
      · have hx0 : 0 < -x := hs_pos hx
        rwa [abs_of_neg (by linarith)]
  have hmeas_abs : MeasurableSet {x : ℝ | |x| ∈ s} := by
    rw [hset]
    exact hs.union hs.neg
  have hpre : {ω : Ω | |(z₀_tx + ∑ ν ∈ Finset.range k, Δz_tx ν ω) -
        (z₀_rx + ∑ ν ∈ Finset.range k, Δz_rx ν ω)| ∈ s} =
      (fun ω ↦ (z₀_tx + ∑ ν ∈ Finset.range k, Δz_tx ν ω) -
        (z₀_rx + ∑ ν ∈ Finset.range k, Δz_rx ν ω)) ⁻¹' {x : ℝ | |x| ∈ s} := rfl
  rw [hpre]
  have hmap_eq := congrArg (fun μ : Measure ℝ ↦ μ {x : ℝ | |x| ∈ s}) hrel.map_eq
  rw [Measure.map_apply_of_aemeasurable hrel.aemeasurable hmeas_abs] at hmap_eq
  rw [hmap_eq, ← hvar]
  exact gaussianReal_abs_mem_eq_integral hσ hs hs_pos

end

end Papers.arxiv_2203_14808
