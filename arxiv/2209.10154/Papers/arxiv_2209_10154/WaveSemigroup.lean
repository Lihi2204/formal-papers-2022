module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v1), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_10154.AngularFourier
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Logarithmic Damping Operator and Semigroup Well-Posedness

This module constructs the Cauchy problem for the wave equation with critical logarithmic damping
`u_tt - Δu + μ L u_t = 0` on `ℝⁿ` and proves global well-posedness via the Lumer--Phillips and
bounded perturbation theorems.

## Main declarations

* `Papers.arxiv_2209_10154.logDampingDomain`, `Papers.arxiv_2209_10154.logDamping`,
  `Papers.arxiv_2209_10154.logDampingH1`: the logarithmic damping operator
  `L = log(I + (-Δ)^{1/2})` on `D(L) ⊂ L²(ℝⁿ)` and its bounded restriction to `H¹(ℝⁿ)`.
* `Papers.arxiv_2209_10154.WaveState`, `Papers.arxiv_2209_10154.waveDomain`,
  `Papers.arxiv_2209_10154.waveBaseOp`, `Papers.arxiv_2209_10154.wavePerturb`,
  `Papers.arxiv_2209_10154.waveGenerator`, `Papers.arxiv_2209_10154.waveSemigroup`: the
  first-order phase space `H¹ × L²`, the m-dissipative shifted operator `(v, Δu - u - μ L v)` on
  `H² × H¹`, the bounded perturbation `(0, u)`, and the generated `C₀`-semigroup
  `waveSemigroup n μ`.
* `Papers.arxiv_2209_10154.waveSol`, `Papers.arxiv_2209_10154.waveSolVel`,
  `Papers.arxiv_2209_10154.IsWaveMildSolution`,
  `Papers.arxiv_2209_10154.existsUnique_waveMildSolution`,
  `Papers.arxiv_2209_10154.hasDerivWithinAt_h1ToLp_waveSol`: the unique mild solution
  `(u, u_t) ∈ C([0, ∞); H¹) × C([0, ∞); L²)` with `u ∈ C¹([0, ∞); L²)`.

## Source correspondence

* Section 1 (`\label{eqn}`, `D(L)`, `L`, and mild-solution well-posedness):
  `logDampingDomain`, `logDamping`, `waveGenerator`, `waveSemigroup`, `waveSol`,
  `existsUnique_waveMildSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter
open scoped ENNReal Real InnerProductSpace BesselPotentialSpace SchwartzMap

private lemma log_one_add_norm_sq_le_one_add_norm_sq (r : ℝ) (hr : 0 ≤ r) :
    (Real.log (1 + r)) ^ 2 ≤ 1 + r ^ 2 := by
  have h0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + r) ≤ r :=
    by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
  nlinarith

private lemma log_one_add_norm_le_sqrt_one_add_norm_sq (r : ℝ) (hr : 0 ≤ r) :
    Real.log (1 + r) ≤ (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (log_one_add_norm_sq_le_one_add_norm_sq r hr)

/-! ### Logarithmic damping operator `L = log(I + (-Δ)^{1/2})` -/

private def logSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ)

private theorem continuous_logSymbol (n : ℕ) : Continuous (logSymbol n) :=
  Complex.continuous_ofReal.comp <|
    (continuous_const.add continuous_norm).log fun _ ↦ (by positivity : 1 + ‖_‖ ≠ 0)

/-- The domain `D(L) := { f ∈ L²(ℝⁿ) | ξ ↦ log(1 + ‖ξ‖) * f̂(ξ) ∈ L²(ℝⁿ) }` of the logarithmic
damping operator `L = log(I + (-Δ)^{1/2})`. -/
def logDampingDomain (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) where
  carrier := { f | MemLp (fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
    (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume }
  add_mem' {f g} hf hg := by
    have heq : (fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n (f + g) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =ᵐ[volume]
        (fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
          ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
            (angularFourier n g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      filter_upwards [Lp.coeFn_add (angularFourier n f) (angularFourier n g)] with ξ hξ
      rw [map_add, hξ, Pi.add_apply, mul_add]
    exact (hf.add hg).ae_eq heq.symm
  zero_mem' := by
    have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n 0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with ξ hξ
      rw [map_zero, hξ, Pi.zero_apply, mul_zero]
    exact (MemLp.zero).ae_eq heq.symm
  smul_mem' c {f} hf := by
    have heq : (fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n (c • f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =ᵐ[volume]
        (fun ξ ↦ c * (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ)) := by
      filter_upwards [Lp.coeFn_smul c (angularFourier n f)] with ξ hξ
      rw [map_smul, hξ, Pi.smul_apply, smul_eq_mul]
      ring
    exact (hf.const_mul c).ae_eq heq.symm

/-- Characterization of `logDampingDomain n` via `L²` integrability of `log(1 + ‖ξ‖) * f̂(ξ)`. -/
theorem mem_logDampingDomain_iff {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ logDampingDomain n ↔
      MemLp (fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
  rfl

/-- Equivalence of `f ∈ logDampingDomain n` with the paper's defining integral
`∫⁻ ξ, ENNReal.ofReal (1 + log²(1 + ‖ξ‖)) * ‖f̂(ξ)‖ₑ ^ 2 < ⊤`. -/
theorem mem_logDampingDomain_iff_lintegral_lt_top {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    f ∈ logDampingDomain n ↔
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (1 + (Real.log (1 + ‖ξ‖)) ^ 2) *
          ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ₑ ^ 2 < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℂ := fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
    (angularFourier n f : E → ℂ) ξ
  have haes : AEStronglyMeasurable g volume :=
    (continuous_logSymbol n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have h1_lt : ∫⁻ ξ : E, ‖(angularFourier n f : E → ℂ) ξ‖ₑ ^ 2 < ⊤ := by
    have he := (Lp.memLp (angularFourier n f)).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _)] at he
    simpa [ENNReal.toReal_ofNat] using he
  have hid : ∀ ξ : E,
      ENNReal.ofReal (1 + (Real.log (1 + ‖ξ‖)) ^ 2) *
        ‖(angularFourier n f : E → ℂ) ξ‖ₑ ^ 2 =
      ‖(angularFourier n f : E → ℂ) ξ‖ₑ ^ 2 + ‖g ξ‖ₑ ^ 2 := by
    intro ξ
    have hlog_nn : 0 ≤ Real.log (1 + ‖ξ‖) := Real.log_nonneg (by linarith [norm_nonneg ξ])
    rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, add_mul, one_mul]
    congr 1
    simp only [g, eNorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      ← ENNReal.ofReal_pow hlog_nn]
  rw [mem_logDampingDomain_iff, MemLp,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) haes]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hcongr : (∫⁻ ξ : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (1 + (Real.log (1 + ‖ξ‖)) ^ 2) *
          ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ₑ ^ 2) =
      (∫⁻ ξ : E, ‖(angularFourier n f : E → ℂ) ξ‖ₑ ^ 2) + ∫⁻ ξ : E, ‖g ξ‖ₑ ^ 2 := by
    rw [← lintegral_add_left' ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)]
    simpa only [ENNReal.rpow_two] using lintegral_congr hid
  rw [hcongr]
  exact ⟨fun hg_lt ↦ ENNReal.add_lt_top.mpr ⟨h1_lt, hg_lt⟩,
    fun hsum ↦ (ENNReal.add_lt_top.mp hsum).2⟩

/-- The logarithmic damping operator `L = log(I + (-Δ)^{1/2})` on `L²(ℝⁿ)`, defined as an
unbounded `ℂ`-linear operator with domain `logDampingDomain n`. -/
def logDamping (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  domain := logDampingDomain n
  toFun :=
    { toFun := fun f ↦ (angularFourier n).symm (f.property.toLp _)
      map_add' := fun f g ↦ by
        rw [← map_add]
        refine congrArg (angularFourier n).symm (Lp.ext ?_)
        filter_upwards [(f + g).property.coeFn_toLp,
          Lp.coeFn_add (f.property.toLp _) (g.property.toLp _),
          f.property.coeFn_toLp, g.property.coeFn_toLp,
          Lp.coeFn_add (angularFourier n (f : Lp ℂ 2 volume))
            (angularFourier n (g : Lp ℂ 2 volume))] with ξ hfg hadd hf hg hF
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        change _ = ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * _ + ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * _
        have hsum : (angularFourier n ((f + g : logDampingDomain n) : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ =
            (angularFourier n (f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
              (angularFourier n (g : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
          simpa [Submodule.coe_add, map_add, Pi.add_apply] using hF
        rw [hsum, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg (angularFourier n).symm (Lp.ext ?_)
        filter_upwards [(c • f).property.coeFn_toLp,
          Lp.coeFn_smul c (f.property.toLp _), f.property.coeFn_toLp,
          Lp.coeFn_smul c (angularFourier n (f : Lp ℂ 2 volume))] with ξ hcf hsmul hf hF
        rw [hcf, hsmul, Pi.smul_apply, hf, smul_eq_mul]
        have hF' : (angularFourier n ((c • f : logDampingDomain n) : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ =
            c * (angularFourier n (f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
          simpa [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul] using hF
        rw [hF']; ring }

@[simp]
theorem logDamping_domain (n : ℕ) : (logDamping n).domain = logDampingDomain n := by rfl

/-- In angular frequency, `logDamping n f` multiplies `angularFourier n f` by `log(1 + ‖ξ‖)`
almost everywhere. -/
theorem coeFn_angularFourier_logDamping {n : ℕ} (f : (logDamping n).domain) :
    (angularFourier n (logDamping n f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n (f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have hf_mem : (f : Lp ℂ 2 volume) ∈ logDampingDomain n := logDamping_domain n ▸ f.property
  change (angularFourier n ((angularFourier n).symm (hf_mem.toLp _)) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hf_mem.coeFn_toLp

/-- Inner product identity `⟪L f, f⟫_{L²} = (2π)⁻ⁿ ∫ log(1 + ‖ξ‖) ‖f̂(ξ)‖² dξ` on `D(L)`. -/
theorem inner_logDamping_eq {n : ℕ} (f : (logDamping n).domain) :
    inner ℂ (logDamping n f) (f : Lp ℂ 2 volume) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∫ ξ : EuclideanSpace ℝ (Fin n), ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          ((‖(angularFourier n (f : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_angularFourier_symm n (angularFourier n (logDamping n f))
    (angularFourier n (f : Lp ℂ 2 volume))
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourier_logDamping f] with ξ hξ
  rw [hξ, ← smul_eq_mul (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ)), inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- Nonnegativity of `Re ⟪L f, f⟫_{L²}` for every `f ∈ D(L)`. -/
theorem re_inner_logDamping_nonneg {n : ℕ} (f : (logDamping n).domain) :
    0 ≤ Complex.re (inner ℂ (logDamping n f) (f : Lp ℂ 2 volume)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hint_c : Integrable (fun ξ : E ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
      ((‖(angularFourier n (f : Lp ℂ 2 volume) : E → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
    refine (L2.integrable_inner (angularFourier n (logDamping n f))
      (angularFourier n (f : Lp ℂ 2 volume))).congr ?_
    filter_upwards [coeFn_angularFourier_logDamping f] with ξ hξ
    rw [hξ, ← smul_eq_mul (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ)), inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [inner_logDamping_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (by positivity) ?_
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_nonneg fun ξ ↦ ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ])) (sq_nonneg _)

/-- Every function in `H¹(ℝⁿ)` belongs to `D(L)`. -/
theorem h1ToLp_mem_logDampingDomain (n : ℕ) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    h1ToLp n v ∈ logDampingDomain n := by
  let E := EuclideanSpace ℝ (Fin n)
  have hmem := memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n v
  have haes : AEStronglyMeasurable (fun ξ : E ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
      (angularFourier n (h1ToLp n v) : E → ℂ) ξ) volume :=
    (continuous_logSymbol n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  refine hmem.of_le haes (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hle := log_one_add_norm_le_sqrt_one_add_norm_sq ‖ξ‖ (norm_nonneg ξ)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ])),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- The logarithmic damping operator restricted to `H¹(ℝⁿ)`, as a bounded linear map
`H¹(ℝⁿ) →L[ℂ] L²(ℝⁿ)`. -/
def logDampingH1 (n : ℕ) :
    H^{1}(EuclideanSpace ℝ (Fin n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        logDamping n ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩
      map_add' := fun u v ↦ by
        have h : (⟨h1ToLp n (u + v), logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n (u + v)⟩ :
            (logDamping n).domain) =
            ⟨h1ToLp n u, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n u⟩ +
              ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩ := by
          ext; simp [map_add]
        rw [h]; exact (logDamping n).map_add _ _
      map_smul' := fun c u ↦ by
        have h : (⟨h1ToLp n (c • u), logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n (c • u)⟩ :
            (logDamping n).domain) =
            c • ⟨h1ToLp n u, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n u⟩ := by
          ext; simp [map_smul]
        rw [h]; exact (logDamping n).map_smul c _ }
    (2 * π) fun v ↦ by
      let E := EuclideanSpace ℝ (Fin n)
      let Lf := logDamping n ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩
      have hsq : ‖Lf‖ ^ 2 ≤ ‖(⟨v⟩ : H1Ang n)‖ ^ 2 := by
        have h1 : ‖Lf‖ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
            ∫ ξ : E, ‖(angularFourier n Lf : E → ℂ) ξ‖ ^ 2 := by
          rw [integral_norm_sq_angularFourier, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
            ← mul_assoc, ← Real.rpow_natCast _ n, ← Real.rpow_add Real.two_pi_pos,
            neg_add_cancel, Real.rpow_zero, one_mul]
        rw [h1, norm_sq_h1Ang_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_L : Integrable (fun ξ : E ↦ ‖(angularFourier n Lf : E → ℂ) ξ‖ ^ 2) volume :=
          (Lp.memLp (angularFourier n Lf)).integrable_norm_pow two_ne_zero
        have hint_H1 : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) *
            ‖(angularFourier n (h1ToLp n v) : E → ℂ) ξ‖ ^ 2) volume := by
          refine ((memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n v).integrable_norm_pow
            two_ne_zero).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          norm_num
        refine integral_mono_ae hint_L hint_H1 ?_
        filter_upwards [coeFn_angularFourier_logDamping ⟨h1ToLp n v,
          logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩] with ξ hξ
        rw [hξ, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ]))]
        exact mul_le_mul_of_nonneg_right
          (log_one_add_norm_sq_le_one_add_norm_sq ‖ξ‖ (norm_nonneg ξ)) (sq_nonneg _)
      have hle : ‖Lf‖ ≤ ‖(⟨v⟩ : H1Ang n)‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
      exact hle.trans (norm_h1Ang_le_two_pi_mul_norm_toH1 ⟨v⟩)

/-- Agreement of `logDampingH1` with `logDamping` on `H¹(ℝⁿ)`. -/
theorem logDampingH1_eq_logDamping (n : ℕ) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    logDampingH1 n v =
      logDamping n ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩ := by
  rfl

/-- In angular frequency, `logDampingH1 n v` acts pointwise a.e. by `log(1 + ‖ξ‖)`. -/
theorem coeFn_angularFourier_logDampingH1 (n : ℕ) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    (angularFourier n (logDampingH1 n v) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
        (angularFourier n (h1ToLp n v) : EuclideanSpace ℝ (Fin n) → ℂ) ξ :=
  coeFn_angularFourier_logDamping
    ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩

/-- Nonnegativity of `Re ⟪logDampingH1 n v, h1ToLp n v⟫_{L²}` for every `v ∈ H¹(ℝⁿ)`. -/
theorem re_inner_logDampingH1_nonneg (n : ℕ) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    0 ≤ Complex.re (inner ℂ (logDampingH1 n v) (h1ToLp n v)) :=
  re_inner_logDamping_nonneg
    ⟨h1ToLp n v, logDamping_domain n ▸ h1ToLp_mem_logDampingDomain n v⟩

/-! ### Phase space `H¹ × L²`, shifted dissipative operator, and Lumer--Phillips -/

/-- The energy phase space `H¹(ℝⁿ) × L²(ℝⁿ)` equipped with the `L²`-product Hilbert norm using the
angular-frequency `H¹` inner product `H1Ang n`. -/
abbrev WaveState (n : ℕ) : Type :=
  WithLp 2 (H1Ang n × Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

private def waveDomMap (n : ℕ) :
    (H^{2}(EuclideanSpace ℝ (Fin n)) × H^{1}(EuclideanSpace ℝ (Fin n))) →ₗ[ℂ] WaveState n where
  toFun p := WithLp.toLp 2 (⟨h2ToH1 n p.1⟩, h1ToLp n p.2)
  map_add' p q := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    ext1
    · apply H1Ang.ext; simp [map_add]
    · simp [map_add]
  map_smul' c p := by
    apply (WithLp.equiv 2 _).injective
    simp only [WithLp.equiv_apply]
    ext1
    · apply H1Ang.ext; simp [map_smul]
    · simp [map_smul]

private theorem waveDomMap_injective (n : ℕ) : Function.Injective (waveDomMap n) := by
  intro p q hpq
  have h1 : (⟨h2ToH1 n p.1⟩ : H1Ang n) = ⟨h2ToH1 n q.1⟩ :=
    congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).fst) hpq
  have h2 : h1ToLp n p.2 = h1ToLp n q.2 :=
    congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).snd) hpq
  exact Prod.ext (h2ToH1_injective n (congrArg H1Ang.toH1 h1)) (h1ToLp_injective n h2)

/-- The operator domain `H²(ℝⁿ) × H¹(ℝⁿ)` inside `WaveState n`. -/
def waveDomain (n : ℕ) : Submodule ℂ (WaveState n) :=
  LinearMap.range (waveDomMap n)

private def waveDomEquiv (n : ℕ) :
    (H^{2}(EuclideanSpace ℝ (Fin n)) × H^{1}(EuclideanSpace ℝ (Fin n))) ≃ₗ[ℂ] waveDomain n :=
  LinearEquiv.ofInjective (waveDomMap n) (waveDomMap_injective n)

/-- Membership in `waveDomain n` corresponds to pairs `(h2ToH1 n u, h1ToLp n v)` with
`u ∈ H²(ℝⁿ)` and `v ∈ H¹(ℝⁿ)`. -/
theorem mem_waveDomain_iff {n : ℕ} (x : WaveState n) :
    x ∈ waveDomain n ↔
      ∃ (u : H^{2}(EuclideanSpace ℝ (Fin n))) (v : H^{1}(EuclideanSpace ℝ (Fin n))),
        WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v) = x :=
  ⟨fun ⟨⟨u, v⟩, h⟩ ↦ ⟨u, v, h⟩, fun ⟨u, v, h⟩ ↦ ⟨(u, v), h⟩⟩

/-- Every pair `(u, v) ∈ H²(ℝⁿ) × H¹(ℝⁿ)` embeds into `waveDomain n`. -/
theorem waveState_mem_waveDomain {n : ℕ} (u : H^{2}(EuclideanSpace ℝ (Fin n)))
    (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    WithLp.toLp 2 ((⟨h2ToH1 n u⟩ : H1Ang n), h1ToLp n v) ∈ waveDomain n :=
  ⟨(u, v), rfl⟩

/-- The shifted wave operator `A₀,μ (u, v) = (v, Δu - u - μ L v)` on `H²(ℝⁿ) × H¹(ℝⁿ)`. -/
def waveBaseOp (n : ℕ) (μ : ℝ) : WaveState n →ₗ.[ℝ] WaveState n where
  domain := (waveDomain n).restrictScalars ℝ
  toFun :=
    { toFun := fun x ↦
        let p := (waveDomEquiv n).symm ⟨(x : WaveState n), x.property⟩
        WithLp.toLp 2 ((⟨p.2⟩ : H1Ang n),
          laplacianH2 n p.1 - h2ToLp n p.1 - (μ : ℂ) • logDampingH1 n p.2)
      map_add' := fun x y ↦ by
        have hp : (waveDomEquiv n).symm ⟨((x + y : (waveDomain n).restrictScalars ℝ) : WaveState n),
              (x + y).property⟩ =
            (waveDomEquiv n).symm ⟨(x : WaveState n), x.property⟩ +
              (waveDomEquiv n).symm ⟨(y : WaveState n), y.property⟩ := by
          rw [← map_add]; rfl
        rw [hp]
        apply (WithLp.equiv 2 _).injective
        simp only [WithLp.equiv_apply]
        ext1
        · rfl
        · simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, smul_add]
          abel
      map_smul' := fun r x ↦ by
        have hp : (waveDomEquiv n).symm ⟨((r • x : (waveDomain n).restrictScalars ℝ) : WaveState n),
              (r • x).property⟩ =
            (r : ℂ) • (waveDomEquiv n).symm ⟨(x : WaveState n), x.property⟩ := by
          rw [← map_smul]; rfl
        rw [hp]
        apply (WithLp.equiv 2 _).injective
        simp only [WithLp.equiv_apply]
        ext1
        · simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]
          apply H1Ang.ext
          change (r : ℂ) • ((waveDomEquiv n).symm ⟨(x : WaveState n), x.property⟩).2 =
            (r • (⟨((waveDomEquiv n).symm ⟨(x : WaveState n), x.property⟩).2⟩ : H1Ang n)).toH1
          rw [toH1_real_smul]
          exact BesselPotentialSpace.ext (by
            rw [BesselPotentialSpace.toDistr_smul (r : ℂ), BesselPotentialSpace.toDistr_smul r,
              ← Complex.coe_smul])
        · have hsm : ∀ z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
              (r : ℂ) • z = r • z := fun z ↦ by
            simpa [Complex.real_smul] using smul_one_smul ℂ r z
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
            map_smul, smul_sub, hsm, smul_comm (μ : ℂ) r] }

@[simp]
theorem waveBaseOp_domain (n : ℕ) (μ : ℝ) :
    (waveBaseOp n μ).domain = (waveDomain n).restrictScalars ℝ := by rfl

/-- Evaluation of `waveBaseOp n μ` on `(u, v) ∈ H²(ℝⁿ) × H¹(ℝⁿ)`. -/
theorem waveBaseOp_apply (n : ℕ) (μ : ℝ) (u : H^{2}(EuclideanSpace ℝ (Fin n)))
    (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    waveBaseOp n μ ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
        waveBaseOp_domain n μ ▸ waveState_mem_waveDomain u v⟩ =
      WithLp.toLp 2 ((⟨v⟩ : H1Ang n),
        laplacianH2 n u - h2ToLp n u - (μ : ℂ) • logDampingH1 n v) := by
  have heq : (waveDomEquiv n).symm
      ⟨WithLp.toLp 2 ((⟨h2ToH1 n u⟩ : H1Ang n), h1ToLp n v), waveState_mem_waveDomain u v⟩ =
      (u, v) :=
    (waveDomEquiv n).symm_apply_apply (u, v)
  change WithLp.toLp 2 _ = _
  rw [heq]

/-- Density of `H²(ℝⁿ) × H¹(ℝⁿ)` in `WaveState n`. -/
theorem dense_waveBaseOp_domain (n : ℕ) :
    Dense ((waveBaseOp n 0).domain : Set (WaveState n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ (H1Ang n) (Lp ℂ 2 (volume : Measure E))).symm
  have hd1 : DenseRange (fun φ : 𝓢(E, ℂ) ↦
      (⟨h2ToH1 n (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ)⟩ : H1Ang n)) := by
    have hfun : (fun φ : 𝓢(E, ℂ) ↦
        (⟨h2ToH1 n (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ)⟩ : H1Ang n)) =
        (h1AngEquiv n).symm ∘ SchwartzMap.toBesselPotentialSpaceCLM 1 2 := by
      ext1 φ
      simp only [Function.comp_apply, h1AngEquiv_symm_apply, h2ToH1_def,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    rw [hfun]
    exact (h1AngEquiv n).symm.surjective.denseRange.comp
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM 1 ENNReal.ofNat_ne_top)
      (h1AngEquiv n).symm.continuous
  have hd2 : DenseRange (fun ψ : 𝓢(E, ℂ) ↦
      h1ToLp n (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)) := by
    have hfun : (fun ψ : 𝓢(E, ℂ) ↦
        h1ToLp n (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)) =
        fun ψ ↦ ψ.toLp 2 := by
      ext1 ψ
      rw [h1ToLp_def, ContinuousLinearMap.comp_apply,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        BesselPotentialSpace.toLpₗᵢ_apply, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    rw [hfun]
    exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hd_prod : DenseRange (fun p : 𝓢(E, ℂ) × 𝓢(E, ℂ) ↦
      e ((⟨h2ToH1 n (SchwartzMap.toBesselPotentialSpaceCLM 2 2 p.1)⟩ : H1Ang n),
        h1ToLp n (SchwartzMap.toBesselPotentialSpaceCLM 1 2 p.2))) :=
    e.surjective.denseRange.comp (hd1.prodMap hd2) e.continuous
  refine hd_prod.mono ?_
  rintro x ⟨⟨φ, ψ⟩, rfl⟩
  exact waveState_mem_waveDomain (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ)
    (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)

/-- For `μ ≥ 0`, the shifted operator `waveBaseOp n μ` is dissipative on `WaveState n`. -/
theorem isDissipative_waveBaseOp {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.Semigroups.IsDissipative (waveBaseOp n μ) := by
  intro lam hlam x
  have hx_mem : (x : WaveState n) ∈ waveDomain n := by simpa [waveBaseOp_domain] using x.property
  obtain ⟨u, v, hxy⟩ := (mem_waveDomain_iff (x : WaveState n)).mp hx_mem
  have hx_eq : x = ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
      by rw [waveBaseOp_domain]; exact waveState_mem_waveDomain u v⟩ := Subtype.ext hxy.symm
  have hre_nonpos : Complex.re (inner ℂ (waveBaseOp n μ x) (x : WaveState n)) ≤ 0 := by
    rw [hx_eq, waveBaseOp_apply, WithLp.prod_inner_apply]
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    have hcancel := re_inner_h1Ang_add_laplacianH2 n u v
    have hL := re_inner_logDampingH1_nonneg n v
    have hconj : Complex.re (inner ℂ (h2ToLp n u) (h1ToLp n v)) =
        Complex.re (inner ℂ (h1ToLp n v) (h2ToLp n u)) := by
      rw [← inner_conj_symm (h1ToLp n v) (h2ToLp n u), Complex.conj_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hcancel ⊢
    nlinarith
  have hsm : lam • (x : WaveState n) = (lam : ℂ) • (x : WaveState n) := by
    simpa [Complex.real_smul] using (smul_one_smul ℂ lam (x : WaveState n)).symm
  have hsq : (lam * ‖(x : WaveState n)‖) ^ 2 ≤
      ‖lam • (x : WaveState n) - waveBaseOp n μ x‖ ^ 2 := by
    rw [hsm, norm_sub_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcomm : Complex.re (inner ℂ (x : WaveState n) (waveBaseOp n μ x)) =
        Complex.re (inner ℂ (waveBaseOp n μ x) (x : WaveState n)) := by
      rw [← inner_conj_symm (waveBaseOp n μ x) (x : WaveState n), Complex.conj_re]
    rw [hcomm, ← hsm, norm_smul, Real.norm_of_nonneg hlam.le]
    have hcross : 0 ≤ lam * -Complex.re (inner ℂ (waveBaseOp n μ x) (x : WaveState n)) :=
      mul_nonneg hlam.le (neg_nonneg.mpr hre_nonpos)
    nlinarith [sq_nonneg ‖waveBaseOp n μ x‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma coeFn_angularFourier_resolvent_rhs {n : ℕ} (μ : ℝ)
    (f : H^{1}(EuclideanSpace ℝ (Fin n)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (g + h1ToLp n f + (μ : ℂ) • logDampingH1 n f) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n g : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (angularFourier n (h1ToLp n f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ +
        (μ : ℂ) * (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          (angularFourier n (h1ToLp n f) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
  rw [map_add (angularFourier n), map_add (angularFourier n), map_smul (angularFourier n)]
  filter_upwards [Lp.coeFn_add (angularFourier n g + angularFourier n (h1ToLp n f))
      ((μ : ℂ) • angularFourier n (logDampingH1 n f)),
    Lp.coeFn_add (angularFourier n g) (angularFourier n (h1ToLp n f)),
    Lp.coeFn_smul (μ : ℂ) (angularFourier n (logDampingH1 n f)),
    coeFn_angularFourier_logDampingH1 n f] with ξ h1 h2 h3 hLf
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, hLf]

private lemma complex_resolvent_calc (m uF gF fF lg n2 μ : ℂ)
    (hm : (2 + n2 + μ * lg) * m = 1) (hu : uF = m * (gF + fF + μ * (lg * fF))) :
    (uF - fF) - ((-n2 * uF - uF) - μ * (lg * uF - lg * fF)) = gF := by
  subst hu
  calc (m * (gF + fF + μ * (lg * fF)) - fF) -
        ((-n2 * (m * (gF + fF + μ * (lg * fF))) - m * (gF + fF + μ * (lg * fF))) -
          μ * (lg * (m * (gF + fF + μ * (lg * fF))) - lg * fF))
      = ((2 + n2 + μ * lg) * m) * (gF + fF + μ * (lg * fF)) - fF - μ * (lg * fF) := by ring
    _ = gF := by rw [hm, one_mul]; ring

private lemma surjective_one_sub_waveBaseOp_snd {n : ℕ} {μ : ℝ}
    (u : H^{2}(EuclideanSpace ℝ (Fin n)))
    (f : H^{1}(EuclideanSpace ℝ (Fin n)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (2 + ((‖ξ‖ ^ 2 : ℝ) : ℂ) + (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ)) * m ξ = 1)
    (hmult : (angularFourier n (h2ToLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * (angularFourier n (g + h1ToLp n f + (μ : ℂ) • logDampingH1 n f) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ) :
    h1ToLp n (h2ToH1 n u - f) -
      (laplacianH2 n u - h2ToLp n u - (μ : ℂ) • logDampingH1 n (h2ToH1 n u - f)) = g := by
  let E := EuclideanSpace ℝ (Fin n)
  refine (angularFourier n).injective (Lp.ext ?_)
  have hv_eq : h1ToLp n (h2ToH1 n u - f) = h2ToLp n u - h1ToLp n f := by simp [map_sub]
  have hLv_eq : logDampingH1 n (h2ToH1 n u - f) =
      logDampingH1 n (h2ToH1 n u) - logDampingH1 n f := by simp [map_sub]
  have hlhs_1 : (angularFourier n (h1ToLp n (h2ToH1 n u - f) -
        (laplacianH2 n u - h2ToLp n u - (μ : ℂ) • logDampingH1 n (h2ToH1 n u - f))) :
        E → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (h1ToLp n (h2ToH1 n u - f)) : E → ℂ) ξ -
        ((angularFourier n (laplacianH2 n u - h2ToLp n u) : E → ℂ) ξ -
          (angularFourier n ((μ : ℂ) • logDampingH1 n (h2ToH1 n u - f)) : E → ℂ) ξ) := by
    rw [map_sub (angularFourier n), map_sub (angularFourier n)]
    filter_upwards [Lp.coeFn_sub (angularFourier n (h1ToLp n (h2ToH1 n u - f)))
        (angularFourier n (laplacianH2 n u - h2ToLp n u) -
          angularFourier n ((μ : ℂ) • logDampingH1 n (h2ToH1 n u - f))),
      Lp.coeFn_sub (angularFourier n (laplacianH2 n u - h2ToLp n u))
        (angularFourier n ((μ : ℂ) • logDampingH1 n (h2ToH1 n u - f)))] with ξ ha hb
    rw [ha, Pi.sub_apply, hb, Pi.sub_apply]
  have hlhs_2 : (angularFourier n (h1ToLp n (h2ToH1 n u - f)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (angularFourier n (h2ToLp n u) : E → ℂ) ξ -
        (angularFourier n (h1ToLp n f) : E → ℂ) ξ := by
    rw [hv_eq, map_sub (angularFourier n)]
    exact Lp.coeFn_sub _ _
  have hlhs_3 : (angularFourier n (laplacianH2 n u - h2ToLp n u) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ -((‖ξ‖ ^ 2 : ℝ) : ℂ) * (angularFourier n (h2ToLp n u) : E → ℂ) ξ -
        (angularFourier n (h2ToLp n u) : E → ℂ) ξ := by
    rw [map_sub (angularFourier n)]
    filter_upwards [Lp.coeFn_sub (angularFourier n (laplacianH2 n u))
        (angularFourier n (h2ToLp n u)),
      angularFourier_laplacian_H2 n u] with ξ hs hl
    rw [hs, Pi.sub_apply, hl]
  have hlhs_4 : (angularFourier n ((μ : ℂ) • logDampingH1 n (h2ToH1 n u - f)) :
        E → ℂ) =ᵐ[volume]
      fun ξ ↦ (μ : ℂ) * (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          (angularFourier n (h2ToLp n u) : E → ℂ) ξ -
        ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) * (angularFourier n (h1ToLp n f) : E → ℂ) ξ) := by
    rw [map_smul (angularFourier n), hLv_eq, map_sub (angularFourier n)]
    filter_upwards [Lp.coeFn_smul (μ : ℂ) (angularFourier n (logDampingH1 n (h2ToH1 n u)) -
          angularFourier n (logDampingH1 n f)),
      Lp.coeFn_sub (angularFourier n (logDampingH1 n (h2ToH1 n u)))
        (angularFourier n (logDampingH1 n f)),
      coeFn_angularFourier_logDampingH1 n (h2ToH1 n u),
      coeFn_angularFourier_logDampingH1 n f] with ξ hsm hs hLu hLf
    rw [hsm, Pi.smul_apply, smul_eq_mul, hs, Pi.sub_apply, hLu, hLf, h1ToLp_h2ToH1]
  have ha2 : (angularFourier n (h2ToLp n u) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * ((angularFourier n g : E → ℂ) ξ + (angularFourier n (h1ToLp n f) : E → ℂ) ξ +
        (μ : ℂ) * (((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) *
          (angularFourier n (h1ToLp n f) : E → ℂ) ξ)) := by
    filter_upwards [hmult, coeFn_angularFourier_resolvent_rhs μ f g] with ξ hmu hha
    rw [hmu, hha]
  filter_upwards [hlhs_1, hlhs_2, hlhs_3, hlhs_4, ha2] with ξ h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4]
  exact complex_resolvent_calc (m ξ) _ _ _ ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ)
    ((‖ξ‖ ^ 2 : ℝ) : ℂ) (μ : ℂ) (hm ξ) h5

/-- For `μ ≥ 0`, `I - waveBaseOp n μ` maps `waveDomain n` onto `WaveState n`. -/
theorem surjective_one_sub_waveBaseOp {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    Function.Surjective fun x : (waveBaseOp n μ).domain ↦
      (1 : ℝ) • (x : WaveState n) - waveBaseOp n μ x := by
  let E := EuclideanSpace ℝ (Fin n)
  intro y
  let f : H^{1}(E) := (WithLp.ofLp y).fst.toH1
  let g : Lp ℂ 2 (volume : Measure E) := (WithLp.ofLp y).snd
  let h : Lp ℂ 2 (volume : Measure E) := g + h1ToLp n f + (μ : ℂ) • logDampingH1 n f
  let denom : E → ℝ := fun ξ ↦ 2 + ‖ξ‖ ^ 2 + μ * Real.log (1 + ‖ξ‖)
  have hdenom_ge : ∀ ξ : E, 1 + ‖ξ‖ ^ 2 ≤ denom ξ := fun ξ ↦ by
    have hlog : 0 ≤ μ * Real.log (1 + ‖ξ‖) :=
      mul_nonneg hμ (Real.log_nonneg (by linarith [norm_nonneg ξ] : (1 : ℝ) ≤ 1 + ‖ξ‖))
    dsimp only [denom]; linarith
  have hdenom_pos : ∀ ξ : E, 0 < denom ξ := fun ξ ↦
    lt_of_lt_of_le (by positivity) (hdenom_ge ξ)
  let m : E → ℂ := fun ξ ↦ ((denom ξ)⁻¹ : ℂ)
  have hm_cont : Continuous m := by
    have hden_cont : Continuous denom :=
      (continuous_const.add (continuous_norm.pow 2)).add
        (continuous_const.mul ((continuous_const.add continuous_norm).log
          fun ξ ↦ (by positivity : 1 + ‖ξ‖ ≠ 0)))
    refine (Complex.continuous_ofReal.comp (hden_cont.inv₀ fun ξ ↦ (hdenom_pos ξ).ne')).congr ?_
    intro ξ; simp [m]
  have hm_bnd : ∀ ξ : E, ‖m ξ‖ ≤ 1 := fun ξ ↦ by
    dsimp only [m]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hdenom_pos ξ).le]
    exact inv_le_one_of_one_le₀ ((by linarith [sq_nonneg ‖ξ‖] : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2).trans
      (hdenom_ge ξ))
  let uLp : Lp ℂ 2 (volume : Measure E) :=
    angularMultiplier m hm_cont.aestronglyMeasurable hm_bnd h
  have hu_mem : MemLp (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (angularFourier n uLp : E → ℂ) ξ) 2 volume := by
    have haes : AEStronglyMeasurable (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (angularFourier n uLp : E → ℂ) ξ) volume :=
      (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_norm.pow 2))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    refine (Lp.memLp (angularFourier n h)).of_le haes ?_
    filter_upwards [coeFn_angularFourier_angularMultiplier m hm_cont.aestronglyMeasurable
      hm_bnd h] with ξ hξ
    dsimp only [m] at hξ ⊢
    rw [hξ, ← mul_assoc, norm_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hdenom_pos ξ).le))]
    have hmul_le : (1 + ‖ξ‖ ^ 2) * (denom ξ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hdenom_pos ξ)]
      exact hdenom_ge ξ
    calc (1 + ‖ξ‖ ^ 2) * (denom ξ)⁻¹ * ‖(angularFourier n h : E → ℂ) ξ‖
        ≤ 1 * ‖(angularFourier n h : E → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
      _ = ‖(angularFourier n h : E → ℂ) ξ‖ := one_mul _
  obtain ⟨u, huLp⟩ := exists_H2_of_memLp_angularFourier uLp hu_mem
  let v : H^{1}(E) := h2ToH1 n u - f
  refine ⟨⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
    waveBaseOp_domain n μ ▸ waveState_mem_waveDomain u v⟩, ?_⟩
  change (1 : ℝ) • WithLp.toLp 2 ((⟨h2ToH1 n u⟩ : H1Ang n), h1ToLp n v) -
    waveBaseOp n μ ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
      waveBaseOp_domain n μ ▸ waveState_mem_waveDomain u v⟩ = y
  rw [one_smul, waveBaseOp_apply]
  apply (WithLp.equiv 2 _).injective
  simp only [WithLp.equiv_apply]
  ext1
  · simp only [WithLp.ofLp_sub, Prod.fst_sub]
    apply H1Ang.ext
    simp only [toH1_sub, v]
    abel
  · simp only [WithLp.ofLp_sub, Prod.snd_sub]
    refine surjective_one_sub_waveBaseOp_snd u f g m ?_ ?_
    · intro ξ
      have hd_ne : ((denom ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdenom_pos ξ).ne'
      have hdenom_c : (2 : ℂ) + ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
          (μ : ℂ) * ((Real.log (1 + ‖ξ‖) : ℝ) : ℂ) = ((denom ξ : ℝ) : ℂ) := by
        simp only [denom]; push_cast; ring
      rw [hdenom_c]; exact mul_inv_cancel₀ hd_ne
    · have hmult := coeFn_angularFourier_angularMultiplier m hm_cont.aestronglyMeasurable hm_bnd h
      simpa only [huLp] using hmult

/-- For `μ ≥ 0`, the shifted operator `waveBaseOp n μ` is m-dissipative on `WaveState n`. -/
theorem isMDissipative_waveBaseOp {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.Semigroups.IsMDissipative (waveBaseOp n μ) :=
  (isDissipative_waveBaseOp hμ).isMDissipative one_pos (surjective_one_sub_waveBaseOp hμ)

/-! ### Bounded perturbation, wave semigroup, and mild solutions -/

/-- The bounded perturbation `B (u, v) = (0, u)` restoring `Δu - μ L v` from `Δu - u - μ L v`. -/
def wavePerturb (n : ℕ) : WaveState n →L[ℝ] WaveState n :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ((0 : H1Ang n), h1ToLp n (WithLp.ofLp x).fst.toH1)
      map_add' := fun x y ↦ by
        apply (WithLp.equiv 2 _).injective
        simp only [WithLp.equiv_apply]
        ext1 <;> simp [map_add]
      map_smul' := fun r x ↦ by
        apply (WithLp.equiv 2 _).injective
        simp only [WithLp.equiv_apply, RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst]
        ext1
        · simp
        · simp only [Prod.smul_snd]
          have h1 : (r • (WithLp.ofLp x).fst).toH1 = (r : ℂ) • (WithLp.ofLp x).fst.toH1 := by
            rw [toH1_real_smul]
            exact BesselPotentialSpace.ext (by
              rw [BesselPotentialSpace.toDistr_smul r, BesselPotentialSpace.toDistr_smul (r : ℂ),
                ← Complex.coe_smul])
          rw [h1, map_smul]
          simpa [Complex.real_smul] using smul_one_smul ℂ r (h1ToLp n (WithLp.ofLp x).fst.toH1) }
    1 fun x ↦ by
      rw [one_mul]
      have h1 : ‖WithLp.toLp 2 ((0 : H1Ang n), h1ToLp n (WithLp.ofLp x).fst.toH1)‖ =
          ‖h1ToLp n (WithLp.ofLp x).fst.toH1‖ := by
        rw [WithLp.prod_norm_eq_of_L2]; simp
      have h2 : ‖(WithLp.ofLp x).fst‖ ≤ ‖x‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have hsq := WithLp.prod_norm_sq_eq_of_L2 x
        change ‖x‖ ^ 2 = ‖(WithLp.ofLp x).fst‖ ^ 2 + ‖(WithLp.ofLp x).snd‖ ^ 2 at hsq
        nlinarith [sq_nonneg ‖(WithLp.ofLp x).snd‖]
      exact h1.symm ▸ (norm_h1ToLp_apply_le n _).trans ((norm_toH1_le_norm_h1Ang _).trans h2)

theorem wavePerturb_apply (n : ℕ) (x : WaveState n) :
    wavePerturb n x = WithLp.toLp 2 ((0 : H1Ang n), h1ToLp n (WithLp.ofLp x).fst.toH1) := by rfl

/-- The full first-order wave operator `A_μ (u, v) = (v, Δu - μ L v)` on `H²(ℝⁿ) × H¹(ℝⁿ)`. -/
def waveGenerator (n : ℕ) (μ : ℝ) : WaveState n →ₗ.[ℝ] WaveState n :=
  (wavePerturb n : WaveState n →ₗ[ℝ] WaveState n) +ᵥ waveBaseOp n μ

@[simp]
theorem waveGenerator_domain (n : ℕ) (μ : ℝ) :
    (waveGenerator n μ).domain = (waveDomain n).restrictScalars ℝ := by rfl

/-- Evaluation of `waveGenerator n μ` on `(u, v) ∈ H²(ℝⁿ) × H¹(ℝⁿ)`. -/
theorem waveGenerator_apply (n : ℕ) (μ : ℝ) (u : H^{2}(EuclideanSpace ℝ (Fin n)))
    (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    waveGenerator n μ ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
        waveGenerator_domain n μ ▸ waveState_mem_waveDomain u v⟩ =
      WithLp.toLp 2 ((⟨v⟩ : H1Ang n), laplacianH2 n u - (μ : ℂ) • logDampingH1 n v) := by
  change ((wavePerturb n : WaveState n →ₗ[ℝ] WaveState n) +ᵥ waveBaseOp n μ)
      ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
        waveGenerator_domain n μ ▸ waveState_mem_waveDomain u v⟩ = _
  rw [LinearPMap.vadd_apply]
  change wavePerturb n (WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v)) +
      waveBaseOp n μ ⟨WithLp.toLp 2 (⟨h2ToH1 n u⟩, h1ToLp n v),
        waveBaseOp_domain n μ ▸ waveState_mem_waveDomain u v⟩ = _
  rw [wavePerturb_apply, waveBaseOp_apply]
  apply (WithLp.equiv 2 _).injective
  simp only [WithLp.equiv_apply]
  ext1
  · simp
  · simp only [WithLp.ofLp_add, Prod.snd_add, h1ToLp_h2ToH1]
    abel

private theorem dense_waveBaseOp_domain_of_mu (n : ℕ) (μ : ℝ) :
    Dense ((waveBaseOp n μ).domain : Set (WaveState n)) := by
  rw [waveBaseOp_domain]
  exact (waveBaseOp_domain n 0) ▸ dense_waveBaseOp_domain n

private theorem exists_waveSemigroup (n : ℕ) (μ : ℝ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (WaveState n),
      (0 ≤ μ → S.generator = waveGenerator n μ ∧ S.HasGrowthBound ‖wavePerturb n‖ 1) := by
  by_cases hμ : 0 ≤ μ
  · obtain ⟨S, hgen, hgb⟩ :=
      (isMDissipative_waveBaseOp hμ).exists_stronglyContinuousSemigroup_generator_eq_vadd
        (dense_waveBaseOp_domain_of_mu n μ) (wavePerturb n)
    exact ⟨S, fun _ ↦ ⟨hgen, hgb⟩⟩
  · refine ⟨⟨fun _ ↦ ContinuousLinearMap.id ℝ (WaveState n), rfl, fun _ _ ↦ rfl,
      fun _ ↦ continuousAt_const⟩, fun h ↦ absurd h hμ⟩

/-- The strongly continuous semigroup on `WaveState n` generated by `waveGenerator n μ` for
`μ ≥ 0`, obtained from Lumer--Phillips (`isMDissipative_waveBaseOp`) and the bounded perturbation
theorem. -/
def waveSemigroup (n : ℕ) (μ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (WaveState n) :=
  Classical.choose (exists_waveSemigroup n μ)

/-- For `μ ≥ 0`, the infinitesimal generator of `waveSemigroup n μ` equals `waveGenerator n μ`. -/
theorem waveSemigroup_generator_eq {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    (waveSemigroup n μ).generator = waveGenerator n μ :=
  (Classical.choose_spec (exists_waveSemigroup n μ) hμ).1

/-- For `μ ≥ 0`, `waveSemigroup n μ` satisfies the growth bound `(‖wavePerturb n‖, 1)`. -/
theorem waveSemigroup_hasGrowthBound {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    (waveSemigroup n μ).HasGrowthBound ‖wavePerturb n‖ 1 :=
  (Classical.choose_spec (exists_waveSemigroup n μ) hμ).2

/-- The first component `u(t) ∈ H¹(ℝⁿ)` of the semigroup mild solution to `u_tt - Δu + μ L u_t = 0`
with initial data `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`. -/
def waveSol (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    H^{1}(EuclideanSpace ℝ (Fin n)) :=
  ((WithLp.ofLp ((waveSemigroup n μ).realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)))).fst).toH1

/-- The velocity component `u_t(t) ∈ L²(ℝⁿ)` of the semigroup mild solution. -/
def waveSolVel (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (WithLp.ofLp ((waveSemigroup n μ).realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)))).snd

theorem waveSol_def (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    waveSol n μ u₀ u₁ t =
      ((WithLp.ofLp ((waveSemigroup n μ).realOperator t
        (WithLp.toLp 2 (⟨u₀⟩, u₁)))).fst).toH1 := by
  rfl

theorem waveSolVel_def (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    waveSolVel n μ u₀ u₁ t =
      (WithLp.ofLp ((waveSemigroup n μ).realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)))).snd := by
  rfl

@[simp]
theorem waveSol_zero (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    waveSol n μ u₀ u₁ 0 = u₀ := by
  simp [waveSol_def, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero]

@[simp]
theorem waveSolVel_zero (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    waveSolVel n μ u₀ u₁ 0 = u₁ := by
  simp [waveSolVel_def, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero]

private def projFstH1 (n : ℕ) : WaveState n →L[ℝ] H^{1}(EuclideanSpace ℝ (Fin n)) :=
  (h1AngEquiv n : H1Ang n →L[ℂ] H^{1}(EuclideanSpace ℝ (Fin n))).restrictScalars ℝ ∘L
    (WithLp.fstL 2 ℂ (H1Ang n) _).restrictScalars ℝ

private def projSndL2 (n : ℕ) :
    WaveState n →L[ℝ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (WithLp.sndL 2 ℂ (H1Ang n) _).restrictScalars ℝ

/-- Continuity `u ∈ C([0, ∞); H¹(ℝⁿ))` of the mild solution `waveSol`. -/
theorem continuousOn_waveSol (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (waveSol n μ u₀ u₁) (Set.Ici 0) := by
  have hfun : waveSol n μ u₀ u₁ =
      projFstH1 n ∘ fun t ↦ (waveSemigroup n μ).realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)) := by
    ext t; simp [waveSol_def, projFstH1]
  rw [hfun]
  exact (projFstH1 n).continuous.comp_continuousOn
    ((waveSemigroup n μ).realOperator_continuousOn_Ici _)

/-- Continuity `u_t ∈ C([0, ∞); L²(ℝⁿ))` of the velocity component `waveSolVel`. -/
theorem continuousOn_waveSolVel (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (waveSolVel n μ u₀ u₁) (Set.Ici 0) := by
  have hfun : waveSolVel n μ u₀ u₁ =
      projSndL2 n ∘ fun t ↦ (waveSemigroup n μ).realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)) := by
    ext t; simp [waveSolVel_def, projSndL2]
  rw [hfun]
  exact (projSndL2 n).continuous.comp_continuousOn
    ((waveSemigroup n μ).realOperator_continuousOn_Ici _)

/-- Mild-solution predicate for the first-order Cauchy problem `U' = A_μ U`, `U(0) = (u₀, u₁)`. -/
def IsWaveMildSolution (n : ℕ) (μ : ℝ) (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (U : ℝ → WaveState n) : Prop :=
  TauCeti.Semigroups.IsMildSolution (waveGenerator n μ) (WithLp.toLp 2 (⟨u₀⟩, u₁)) U

theorem isWaveMildSolution_iff {n : ℕ} {μ : ℝ} {u₀ : H^{1}(EuclideanSpace ℝ (Fin n))}
    {u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} {U : ℝ → WaveState n} :
    IsWaveMildSolution n μ u₀ u₁ U ↔
      TauCeti.Semigroups.IsMildSolution (waveGenerator n μ) (WithLp.toLp 2 (⟨u₀⟩, u₁)) U := by
  rfl

/-- Existence and uniqueness on `[0, ∞)` of the mild solution to the log-damped wave Cauchy
problem for `μ ≥ 0` and `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)`. -/
theorem existsUnique_waveMildSolution {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    let U : ℝ → WaveState n :=
      fun t ↦ WithLp.toLp 2 (⟨waveSol n μ u₀ u₁ t⟩, waveSolVel n μ u₀ u₁ t)
    IsWaveMildSolution n μ u₀ u₁ U ∧
      ∀ V : ℝ → WaveState n, IsWaveMildSolution n μ u₀ u₁ V → Set.EqOn V U (Set.Ici 0) := by
  let U₀ : WaveState n := WithLp.toLp 2 (⟨u₀⟩, u₁)
  let U : ℝ → WaveState n := fun t ↦ (waveSemigroup n μ).realOperator t U₀
  have hU_eq : (fun t ↦ WithLp.toLp 2 ((⟨waveSol n μ u₀ u₁ t⟩ : H1Ang n),
      waveSolVel n μ u₀ u₁ t)) = U := by
    ext1 t; apply (WithLp.equiv 2 _).injective; rfl
  rw [hU_eq]
  have hmild : IsWaveMildSolution n μ u₀ u₁ U := by
    rw [isWaveMildSolution_iff, ← waveSemigroup_generator_eq hμ]
    exact (waveSemigroup n μ).isMildSolution_realOperator U₀
  refine ⟨hmild, fun V hV ↦ ?_⟩
  rw [isWaveMildSolution_iff, ← waveSemigroup_generator_eq hμ] at hV hmild
  exact hV.unique hmild

/-- `C¹([0, ∞); L²)` regularity of `waveSol`: the `L²` embedding
`t ↦ h1ToLp n (waveSol n μ u₀ u₁ t)` has derivative within `[0, ∞)` equal to
`waveSolVel n μ u₀ u₁ t` for `μ ≥ 0`. -/
theorem hasDerivWithinAt_h1ToLp_waveSol {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    (u₀ : H^{1}(EuclideanSpace ℝ (Fin n)))
    (u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ h1ToLp n (waveSol n μ u₀ u₁ s))
      (waveSolVel n μ u₀ u₁ t) (Set.Ici 0) t := by
  let E := EuclideanSpace ℝ (Fin n)
  let U₀ : WaveState n := WithLp.toLp 2 (⟨u₀⟩, u₁)
  let U : ℝ → WaveState n := fun s ↦ (waveSemigroup n μ).realOperator s U₀
  have hmild : TauCeti.Semigroups.IsMildSolution (waveGenerator n μ) U₀ U := by
    rw [← waveSemigroup_generator_eq hμ]
    exact (waveSemigroup n μ).isMildSolution_realOperator U₀
  rw [TauCeti.Semigroups.isMildSolution_iff] at hmild
  have hint_eq : ∀ r : ℝ, 0 ≤ r →
      h1ToLp n (waveSol n μ u₀ u₁ r) - h1ToLp n u₀ =
        ∫ s in (0 : ℝ)..r, waveSolVel n μ u₀ u₁ s := by
    intro r hr
    obtain ⟨hut, hmap⟩ := hmild.2.2.2 r hr
    have hmem : (∫ s in Set.Ioc 0 r, U s) ∈ waveDomain n := by
      simpa [waveGenerator_domain] using hut
    obtain ⟨uI, vI, huvI⟩ := (mem_waveDomain_iff _).mp hmem
    have heq_sub : ⟨∫ s in Set.Ioc 0 r, U s, hut⟩ =
        (⟨WithLp.toLp 2 (⟨h2ToH1 n uI⟩, h1ToLp n vI),
          waveGenerator_domain n μ ▸ waveState_mem_waveDomain uI vI⟩ :
          (waveGenerator n μ).domain) := Subtype.ext huvI.symm
    rw [heq_sub, waveGenerator_apply] at hmap
    have hfst := congrArg (fun x : WaveState n ↦ (WithLp.ofLp x).fst) hmap
    have hsnd := congrArg WithLp.snd huvI
    have hint_snd : WithLp.snd (∫ s in Set.Ioc 0 r, U s) =
        ∫ s in Set.Ioc 0 r, waveSolVel n μ u₀ u₁ s := by
      have hcomm := (projSndL2 n).integral_comp_comm
        ((ContinuousOn.integrableOn_Icc (μ := volume)
          (((waveSemigroup n μ).realOperator_continuousOn_Ici U₀).mono
            (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) r ⊆ Set.Ici 0))).mono_set
          Set.Ioc_subset_Icc_self)
      simpa [projSndL2, waveSolVel_def, U] using hcomm.symm
    have hvI_eq : h1ToLp n vI = ∫ s in Set.Ioc 0 r, waveSolVel n μ u₀ u₁ s := by
      simpa [hint_snd] using hsnd
    have hfst_h1 : vI = waveSol n μ u₀ u₁ r - u₀ := by
      have h1 := congrArg H1Ang.toH1 hfst
      simpa [waveSol_def, U, U₀] using h1
    rw [intervalIntegral.integral_of_le hr, ← hvI_eq, hfst_h1, map_sub]
  have hint_vel : IntervalIntegrable (waveSolVel n μ u₀ u₁) volume 0 t :=
    ((continuousOn_waveSolVel n μ u₀ u₁).mono
      (Set.uIcc_of_le ht ▸ Set.Icc_subset_Ici_self)).intervalIntegrable
  have hftc : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, waveSolVel n μ u₀ u₁ s)
      (waveSolVel n μ u₀ u₁ t) (Set.Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right hint_vel
        (((continuousOn_waveSolVel n μ u₀ u₁).mono
          Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
        ((continuousOn_waveSolVel n μ u₀ u₁ 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right hint_vel
        (((continuousOn_waveSolVel n μ u₀ u₁).mono
          Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        ((continuousOn_waveSolVel n μ u₀ u₁ t ht_pos.le).continuousAt
          (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  have hadd := hftc.const_add (h1ToLp n u₀)
  refine hadd.congr (fun r hr ↦ ?_) ?_
  · rw [← hint_eq r hr]; abel
  · rw [← hint_eq t ht]; abel

end Papers.arxiv_2209_10154
