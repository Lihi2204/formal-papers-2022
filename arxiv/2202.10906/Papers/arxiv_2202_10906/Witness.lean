module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.EulerAsymptotics
public import Papers.arxiv_2202_10906.HTheorem
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.MinimumEntropy
public import Papers.arxiv_2202_10906.ModelProperties
public import Papers.arxiv_2202_10906.NavierStokes
public import Papers.arxiv_2202_10906.ReducedEntropy
public import Papers.arxiv_2202_10906.ReducedHTheorem
public import Papers.arxiv_2202_10906.ReducedModel
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concrete Non-Degenerate Non-Vacuity Witnesses

Provides explicit, non-degenerate joint-hypothesis witnesses verifying that all standing and
headline-theorem assumptions in the ES-BGK diatomic gas formalization are jointly satisfiable:

1. **`nitrogen_admissibility_and_realization_witness`**: Non-equilibrium anisotropic diatomic
   nitrogen (`N₂`) state (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`, `Z_{vib} = 10`, `τ = 1`, `τ_c = 1`,
   `R = 1`, `T₀ = 1000`, `ρ = 1`, `u = ![1, 0, 0]`, anisotropic `Θ = diag(1/2, 1, 3/2)`,
   `T_{tr} = 1`, `T_{rot} = 2`, `T_{vib} = 500`) realizing `RealizesMoments`,
   `RelaxationEnergyPosCond`, `RelaxationTensorPosCond`, `τ/(Z_{rot} τ_c) + τ/(Z_{vib} τ_c) ≤ 3/5`,
   positivity/continuity on `ℝ³ × (0, ∞)`, and `HasKineticIntegrals` for target-vs-distribution
   entropy pairing.
2. **`reduced_and_steady_equilibrium_witness`**: Concrete joint witness satisfying the reduced
   H-theorem entropy production inequality (`reducedEntropyProduction_nonpos`), reduced entropy
   monotonicity (`reducedEntropy_esbgkTarget_le`), both full and reduced steady kinetic PDEs
   (`esbgkKineticEquation`, `reducedKineticEquation`), and `IsJeansLandauTellerRelaxation`.
3. **`hydrodynamic_navierStokes_witness`**: Concrete non-degenerate steady local Maxwellian family
   with nonzero bulk velocity `u = ![1, 0, 0]` and nitrogen parameters simultaneously satisfying
   `IsHydrodynamicEsbgkFamily`, `IsNavierStokesEsbgkFamily`, and the pointwise `O(Kn)` Hilbert
   transport remainder hypothesis.
4. **`transport_coefficients_nondegenerate_witness`**: Positivity of `shearViscosity`,
   `thermalConductivity`, and `volumeViscosity`, and non-vanishing of `navierStokesViscousStress`
   and `navierStokesHeatFlux` on explicit velocity and temperature gradients.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  Section 4.4 / Section 5 / Section 7 nitrogen parameters (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`,
  `Z_{vib} = 10`), steady equilibrium solutions of Eqs. `eq-Hineg`, `eq-Htheo-reduced`,
  `eq: nd_kinetic`, and Section 5 hydrodynamic/Navier–Stokes transport coefficients.

## Formalization notes

- None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Non-degenerate joint-hypothesis witness for diatomic nitrogen (`N₂`, `δ = 2`, `Pr = 3/4`,
`Z_{rot} = 5`, `Z_{vib} = 10`, `τ = 1`, `τ_c = 1`, `R = 1`, `T₀ = 1000`, `ρ = 1`,
`u = ![1, 0, 0]`, anisotropic `Θ = diag(1/2, 1, 3/2)`, `T_{tr} = 1`, `T_{rot} = 2`,
`T_{vib} = 500`, and `f = esbgkGaussianParam ...`): proves simultaneously that all standing,
energy-positivity (`eq-erelpositive`), tensor-positive-definiteness (`condpi`), H-theorem rate
(`eq-condZ`), and `RealizesMoments` hypotheses hold on a non-equilibrium anisotropic state. -/
theorem nitrogen_admissibility_and_realization_witness :
    ∃ (δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ)
      (u : EuclideanSpace ℝ (Fin 3)) (Θ : Matrix (Fin 3) (Fin 3) ℝ)
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ),
      0 < δ ∧ δ ≤ 2 ∧ 0 < R ∧ 0 < T₀ ∧ 0 < ρ ∧ 0 < Ttr ∧ 0 < Trot ∧ 0 < Tvib ∧
      0 < τ ∧ 0 < Zrot ∧ 0 < Zvib ∧ 0 < τc ∧ (2 / 3 < Pr ∧ Pr ≤ 1) ∧
      RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr ∧
      RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr ∧
      τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5 ∧
      Θ.PosDef ∧ Θ.trace = 3 * R * Ttr ∧
      (Θ ≠ (R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∀ v ε i, 0 < ε → 0 < f v ε i) ∧
      (∀ i : ℕ, ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2 i)
        (univ ×ˢ Ioi 0)) ∧
      (∀ v ε i, ε ≤ 0 → f v ε i = 0) ∧
      RealizesMoments δ R T₀ ρ u Θ Trot Tvib f ∧
      HasKineticIntegrals (fun v ε i ↦
        esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1))) := by
  let δ : ℝ := 2
  let R : ℝ := 1
  let T₀ : ℝ := 1000
  let ρ : ℝ := 1
  let Ttr : ℝ := 1
  let Trot : ℝ := 2
  let Tvib : ℝ := 500
  let τ : ℝ := 1
  let Zrot : ℝ := 5
  let Zvib : ℝ := 10
  let τc : ℝ := 1
  let Pr : ℝ := 3 / 4
  let u : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let Θ : Mat3 := Matrix.diagonal ![1 / 2, 1, 3 / 2]
  let f : Vec3 → ℝ → ℕ → ℝ := esbgkGaussianParam δ R T₀ ρ u Θ Trot Tvib
  have hΘ : Θ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have htrace : Θ.trace = 3 * R * Ttr := by
    dsimp [Θ, R, Ttr]; rw [Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hΘ_ne : Θ ≠ (R * Ttr) • (1 : Mat3) := by
    intro h
    have h00 := congr_arg (fun M : Mat3 ↦ M 0 0) h
    simp [Θ, R, Ttr] at h00
  have hcvVib_lt : cvVib R T₀ Ttr < R := cvVib_lt_gasConst (by norm_num) (by norm_num) (by norm_num)
  have hcvVib_pos : 0 < cvVib R T₀ Ttr := cvVib_pos (by norm_num) (by norm_num) (by norm_num)
  have hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr := by
    rw [RelaxationEnergyPosCond_def, cvRot_apply, cvTr_apply]
    have hcv_lt1 : cvVib R T₀ Ttr < R := hcvVib_lt
    dsimp [δ, R, T₀, τ, Zrot, Zvib, τc, Ttr] at hcv_lt1 ⊢
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hnum : (1 : ℝ) / (5 * 1) * (2 / 2 * 1 / (3 / 2 * 1)) +
        1 / (10 * 1) * (cvVib 1 1000 1 / (3 / 2 * 1)) =
        2 / 15 + (1 / 15) * cvVib 1 1000 1 := by ring
    rw [hnum]; linarith
  have hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr := by
    rw [RelaxationTensorPosCond_def, cvRot_apply, cvTr_apply]
    have hcv_lt1 : cvVib R T₀ Ttr < R := hcvVib_lt
    dsimp [δ, R, T₀, Pr, τ, Zrot, Zvib, τc, Ttr] at hcv_lt1 ⊢
    have hnum : (1 : ℝ) / (5 * 1) * (2 / 2 * 1 / (3 / 2 * 1)) +
        1 / (10 * 1) * (cvVib 1 1000 1 / (3 / 2 * 1)) =
        2 / 15 + (1 / 15) * cvVib 1 1000 1 := by ring
    have hrhs : (3 : ℝ) / (3 / 4) * (3 / 4 - 2 / 3) = 1 / 3 := by norm_num
    rw [hnum, hrhs]; linarith
  have hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5 := by
    dsimp [τ, Zrot, Zvib, τc]; norm_num
  have hf_pos : ∀ v ε i, 0 < ε → 0 < f v ε i := fun v ε i hε ↦ by
    dsimp [f]
    rw [esbgkGaussianParam_apply, esbgkGaussianTr_eq_formula ρ u hΘ v,
      esbgkGaussianRot_of_pos hε, esbgkGaussianVib_apply]
    have hdet2pi : 0 < ((2 * Real.pi) • Θ).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; have := hΘ.det_pos; positivity
    have hgam : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (by dsimp [δ]; norm_num)
    have hrt : 0 < R * Trot := by dsimp [R, Trot]; norm_num
    have hq1 : Real.exp (-T₀ / Tvib) < 1 :=
      Real.exp_lt_one_iff.mpr (by dsimp [T₀, Tvib]; norm_num)
    positivity
  have hf_nonpos : ∀ v ε i, ε ≤ 0 → f v ε i = 0 := fun v ε i hε ↦ by
    have hrot0 : esbgkGaussianRot δ R Trot ε = 0 := by
      rw [esbgkGaussianRot_def, ite_eq_right_iff]; exact fun hlt ↦ (not_lt_of_ge hε hlt).elim
    dsimp [f]; rw [esbgkGaussianParam_apply, hrot0, mul_zero, zero_mul]
  have hf_cont : ∀ i : ℕ, ContinuousOn (fun p : Vec3 × ℝ ↦ f p.1 p.2 i) (univ ×ˢ Ioi 0) := by
    intro i
    let cTr : ℝ := ρ / Real.sqrt (((2 * Real.pi) • Θ).det)
    let cRot : ℝ := (1 / Real.Gamma (δ / 2)) / (R * Trot) ^ (δ / 2)
    have hquad_cont : Continuous (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫) := by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫) =
          fun v : Vec3 ↦ ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) by
        ext v; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
          ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
        have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
            ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
        rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
      simp only [Fin.sum_univ_three]
      have hc : ∀ a : Fin 3, Continuous (fun v : Vec3 ↦ v a - u a) := fun a ↦
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const
      fun_prop
    have hc : ContinuousOn (fun p : Vec3 × ℝ ↦
        (cTr * Real.exp (-(1 / 2) * ⟪p.1 - u, Θ⁻¹.toEuclideanLin (p.1 - u)⟫)) *
          (cRot * p.2 ^ ((δ - 2) / 2) * Real.exp (-p.2 / (R * Trot))) *
          esbgkGaussianVib T₀ Tvib i) (univ ×ˢ Ioi 0) :=
      ((Continuous.continuousOn (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hquad_cont.comp continuous_fst))))).mul
        ((continuousOn_const.mul ((continuousOn_snd (s := univ ×ˢ Ioi (0 : ℝ))).rpow_const
          fun _ hp ↦ Or.inl hp.2.ne')).mul (Real.continuous_exp.comp
            (continuous_snd.neg.div_const (R * Trot))).continuousOn)).mul continuousOn_const
    exact hc.congr fun p hp ↦ by
      dsimp [f, cTr, cRot]
      rw [esbgkGaussianParam_apply, esbgkGaussianTr_eq_formula ρ u hΘ p.1,
        esbgkGaussianRot_of_pos hp.2]
  have hrot_int_aux : ∀ {T : ℝ}, 0 < T → IntegrableOn (esbgkGaussianRot δ R T) (Ioi 0) :=
    fun {T} hT ↦ by_contra fun h ↦ by
      have hint1 := integral_esbgkGaussianRot (δ := δ) (R := R) (T := T)
        (by dsimp [δ]; norm_num) (by dsimp [R]; norm_num) hT
      rw [integral_undef h] at hint1
      norm_num at hint1
  have hrot1_int_aux : ∀ {T : ℝ}, 0 < T →
      IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R T ε) (Ioi 0) := fun {T} hT ↦
    by_contra fun h ↦ by
      have hint1 := integral_energy_esbgkGaussianRot (δ := δ) (R := R) (T := T)
        (by dsimp [δ]; norm_num) (by dsimp [R]; norm_num) hT
      have hpos := eRot_pos (δ := δ) (R := R) (T := T)
        (by dsimp [δ]; norm_num) (by dsimp [R]; norm_num) hT
      rw [integral_undef h] at hint1
      linarith
  have hvib_summ_aux : ∀ {T : ℝ}, 0 < T → Summable (esbgkGaussianVib T₀ T) := fun {T} hT ↦ by
    set q := Real.exp (-T₀ / T)
    have hnorm : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by dsimp [T₀]; norm_num) hT)
    rw [show esbgkGaussianVib T₀ T = fun i : ℕ ↦ (1 - q) * q ^ i by
      ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]; congr 2; ring]
    exact (summable_geometric_of_norm_lt_one hnorm).mul_left (1 - q)
  have hvib1_summ_aux : ∀ {T : ℝ}, 0 < T →
      Summable (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) := fun {T} hT ↦ by
    set q := Real.exp (-T₀ / T)
    have hnorm : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by dsimp [T₀]; norm_num) hT)
    rw [show (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ T i) =
        fun i : ℕ ↦ (1 - q) * ((i : ℝ) * q ^ i) by
      ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul,
        show -(i : ℝ) * (T₀ / T) = (i : ℝ) * (-T₀ / T) by ring]; ring]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - q)
  have hprod_int : ∀ {A : Vec3 → ℝ} (_ : Integrable A) {B : ℝ → ℝ} (_ : IntegrableOn B (Ioi 0))
      {C : ℕ → ℝ} (_ : Summable C), HasKineticIntegrals (fun v ε i ↦ A v * B ε * C i) ∧
        kineticIntegral (fun v ε i ↦ A v * B ε * C i) =
          (∫ v, A v) * (∫ ε in Ioi (0 : ℝ), B ε) * ∑' i : ℕ, C i := by
    intro A hA B hB C hC
    have h1 : ∀ (i : ℕ) (v : Vec3),
        ∫ ε in Ioi (0 : ℝ), A v * B ε * C i = (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε :=
      fun i v ↦ by
        rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring,
          integral_const_mul]
    have h2 : ∀ i : ℕ,
        ∫ v : Vec3, (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε =
          ((∫ v, A v) * ∫ ε in Ioi (0 : ℝ), B ε) * C i := fun i ↦ by
      rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
          fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring, integral_const_mul]
      ring
    refine ⟨⟨fun i v ↦ ?_, fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring]
      exact hB.const_mul (A v * C i)
    · simp_rw [h1]
      rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
          fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring]
      exact hA.const_mul _
    · simp_rw [h1, h2]; exact hC.mul_left _
    · rw [kineticIntegral_apply]; simp_rw [h1, h2]; exact tsum_mul_left
  have hint_va_gauss : ∀ {M : Mat3} (_ : M.PosDef) (a : Fin 3),
      Integrable (fun v ↦ v a * esbgkGaussianTr ρ u M v) := fun {M} hM a ↦ by
    have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
    have hid : Integrable (fun v : Vec3 ↦ v a) (multivariateGaussian u M) :=
      ((IsGaussian.memLp_two_id).integrable one_le_two).eval_piLp a
    rw [hm, integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))]
      at hid
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hid
    rw [show (fun v : Vec3 ↦ v a * esbgkGaussianTr ρ u M v) =
        fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u M v * v a) by
      ext v; rw [esbgkGaussianTr_apply]; ring]
    exact hid.const_mul ρ
  have hint_cov_gauss : ∀ {M : Mat3} (_ : M.PosDef) (a b : Fin 3),
      Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u M v) :=
    fun {M} hM a b ↦ by
      have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
      have hid : MemLp id 2 (multivariateGaussian u M) := IsGaussian.memLp_two_id
      have hab := ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
        ((hid.eval_piLp b).sub (memLp_const (u b)))
      rw [hm, integrable_withDensity_iff
        (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
        (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))]
        at hab
      simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
      rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u M v) =
          fun v ↦ ρ * ((v a - u a) * (v b - u b) *
            TauCeti.Probability.multivariateGaussianPDFReal u M v) by
        ext v; rw [esbgkGaussianTr_apply]; ring]
      exact hab.const_mul ρ
  have htr0 := integrable_esbgkGaussianTr ρ u hΘ
  have hrot0 := hrot_int_aux (T := Trot) (by norm_num)
  have hrot1 := hrot1_int_aux (T := Trot) (by norm_num)
  have hvib0 := hvib_summ_aux (T := Tvib) (by norm_num)
  have hvib1 := hvib1_summ_aux (T := Tvib) (by norm_num)
  have hint_va := hint_va_gauss hΘ
  have hint_cov := hint_cov_gauss hΘ
  have h_f_int : HasKineticIntegrals f := by
    have hp : f = fun v ε i ↦ esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Trot ε *
        esbgkGaussianVib T₀ Tvib i := by ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]
    rw [hp]; exact (hprod_int htr0 hrot0 hvib0).1
  have h_mom_int : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i) := fun a ↦ by
    have hp : (fun v ε i ↦ v a * f v ε i) = fun v ε i ↦ (v a * esbgkGaussianTr ρ u Θ v) *
        esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
      ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
    rw [hp]; exact (hprod_int (hint_va a) hrot0 hvib0).1
  have h_cov_int : ∀ a b : Fin 3,
      HasKineticIntegrals (fun v ε i ↦ (v a - u a) * (v b - u b) * f v ε i) := fun a b ↦ by
    have hp : (fun v ε i ↦ (v a - u a) * (v b - u b) * f v ε i) = fun v ε i ↦
        ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Θ v) *
          esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
      ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
    rw [hp]; exact (hprod_int (hint_cov a b) hrot0 hvib0).1
  have h_rot_int : HasKineticIntegrals (fun v ε i ↦ ε * f v ε i) := by
    have hp : (fun v ε i ↦ ε * f v ε i) = fun v ε i ↦ esbgkGaussianTr ρ u Θ v *
        (ε * esbgkGaussianRot δ R Trot ε) * esbgkGaussianVib T₀ Tvib i := by
      ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
    rw [hp]; exact (hprod_int htr0 hrot1 hvib0).1
  have h_vib_int : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i) := by
    have hp : (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * f v ε i) =
        fun v ε (i : ℕ) ↦ (R * T₀) *
          (esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Trot ε *
            ((i : ℝ) * esbgkGaussianVib T₀ Tvib i)) := by
      ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
    rw [hp]; exact (hprod_int htr0 hrot0 hvib1).1.const_mul (R * T₀)
  have hint_quad_gauss : ∀ {M : Mat3} (_ : M.PosDef),
      Integrable (fun v ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u M v) :=
    fun {M} hM ↦ by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u M v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
            Θ⁻¹ a b * ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u M v) by
        ext v
        have hinner : ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
      exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (hint_cov_gauss hM a b).const_mul (Θ⁻¹ a b)
  have hint_quad := hint_quad_gauss hΘ
  have hlog_c₀ : ∃ c₁ : ℝ, ∀ v ε i, 0 < ε →
      Real.log (f v ε i / ε ^ (δ / 2 - 1)) =
        c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ -
          ε / (R * Trot) - (i : ℝ) * (T₀ / Tvib) := by
    have hdet2pi : 0 < ((2 * Real.pi) • Θ).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; have := hΘ.det_pos; positivity
    have hgam : 0 < Real.Gamma (δ / 2) := Real.Gamma_pos_of_pos (by dsimp [δ]; norm_num)
    have hrt : 0 < R * Trot := by dsimp [R, Trot]; norm_num
    have h1q : 0 < 1 - Real.exp (-T₀ / Tvib) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [T₀, Tvib]; norm_num))
    refine ⟨Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Θ.det -
      Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * Trot) +
      Real.log (1 - Real.exp (-T₀ / Tvib)), fun v ε i hε ↦ ?_⟩
    have htr_pos : 0 < esbgkGaussianTr ρ u Θ v := by
      rw [esbgkGaussianTr_eq_formula ρ u hΘ v]; positivity
    have hrot_pos : 0 < esbgkGaussianRot δ R Trot ε := by
      rw [esbgkGaussianRot_of_pos hε]; positivity
    have hvib_pos : 0 < esbgkGaussianVib T₀ Tvib i := by
      rw [esbgkGaussianVib_apply]; positivity
    have hq : f v ε i / ε ^ (δ / 2 - 1) = esbgkGaussianTr ρ u Θ v *
        (esbgkGaussianRot δ R Trot ε / ε ^ (δ / 2 - 1)) * esbgkGaussianVib T₀ Tvib i := by
      dsimp [f]; rw [esbgkGaussianParam_apply]; ring
    rw [hq, Real.log_mul (mul_pos htr_pos (div_pos hrot_pos
        (Real.rpow_pos_of_pos hε _))).ne' hvib_pos.ne',
      Real.log_mul htr_pos.ne' (div_pos hrot_pos (Real.rpow_pos_of_pos hε _)).ne']
    have hrho_pos : 0 < ρ := by dsimp [ρ]; norm_num
    have hlt : Real.log (esbgkGaussianTr ρ u Θ v) =
        Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Θ.det -
          (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ := by
      rw [esbgkGaussianTr_eq_formula ρ u hΘ v,
        Real.log_mul (div_pos hrho_pos (Real.sqrt_pos.mpr hdet2pi)).ne' (Real.exp_pos _).ne',
        Real.log_div hrho_pos.ne' (Real.sqrt_pos.mpr hdet2pi).ne', Real.log_exp,
        Matrix.det_smul, Fintype.card_fin,
        Real.log_sqrt (mul_nonneg (by positivity) hΘ.det_pos.le),
        Real.log_mul (by positivity) hΘ.det_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
    have hlr : Real.log (esbgkGaussianRot δ R Trot ε / ε ^ (δ / 2 - 1)) =
        -Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (R * Trot) - ε / (R * Trot) := by
      rw [esbgkGaussianRot_of_pos hε,
        show (1 / Real.Gamma (δ / 2)) / (R * Trot) ^ (δ / 2) * ε ^ ((δ - 2) / 2) *
            Real.exp (-ε / (R * Trot)) / ε ^ (δ / 2 - 1) =
          ((Real.Gamma (δ / 2))⁻¹ * ((R * Trot) ^ (δ / 2))⁻¹) *
            Real.exp (-ε / (R * Trot)) by
          rw [show (δ - 2) / 2 = δ / 2 - 1 by ring]
          field_simp [hgam.ne', (Real.rpow_pos_of_pos hrt _).ne',
            (Real.rpow_pos_of_pos hε _).ne'],
        Real.log_mul (mul_pos (inv_pos.mpr hgam)
          (inv_pos.mpr (Real.rpow_pos_of_pos hrt _))).ne' (Real.exp_pos _).ne',
        Real.log_mul (inv_pos.mpr hgam).ne' (inv_pos.mpr (Real.rpow_pos_of_pos hrt _)).ne',
        Real.log_inv, Real.log_inv, Real.log_rpow hrt, Real.log_exp]; ring
    have hlv : Real.log (esbgkGaussianVib T₀ Tvib i) =
        Real.log (1 - Real.exp (-T₀ / Tvib)) - (i : ℝ) * (T₀ / Tvib) := by
      rw [esbgkGaussianVib_apply, Real.log_mul h1q.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [hlt, hlr, hlv]; ring
  obtain ⟨c₁, hc₁⟩ := hlog_c₀
  have h_abs_int : HasKineticIntegrals
      (fun v ε i ↦ |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) := by
    have hquad_pos : ∀ v : Vec3, 0 ≤ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ := fun v ↦ by
      have hpsd := (Matrix.PosDef.inv hΘ).posSemidef
      have h0 := hpsd.dotProduct_mulVec_nonneg (v - u).ofLp
      have hstar : star (v - u).ofLp = (v - u).ofLp := rfl
      have heq : (v - u).ofLp ⬝ᵥ Θ⁻¹ *ᵥ (v - u).ofLp =
          ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (v.ofLp a - u.ofLp a) * ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) =
          (∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b)) * (v.ofLp a - u.ofLp a)
        ring
      rw [hstar, heq] at h0
      exact h0
    have hbound : HasKineticIntegrals (fun v ε i ↦
        |c₁| * f v ε i + (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) +
          (R * Trot)⁻¹ * (ε * f v ε i) + (T₀ / Tvib) * ((i : ℝ) * f v ε i)) := by
      have hq_f : HasKineticIntegrals
          (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) := by
        have hp : (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) =
            fun v ε i ↦ (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Θ v) *
              esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
          ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
        rw [hp]; exact (hprod_int hint_quad hrot0 hvib0).1
      have hi_f : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * f v ε i) := by
        have hp : (fun v ε (i : ℕ) ↦ (i : ℝ) * f v ε i) = fun v ε (i : ℕ) ↦ (R * T₀)⁻¹ *
            ((i : ℝ) * R * T₀ * f v ε i) := by
          ext v ε i; dsimp [R, T₀]; ring
        rw [hp]; exact h_vib_int.const_mul _
      exact (((h_f_int.const_mul |c₁|).add (hq_f.const_mul (1 / 2))).add
        (h_rot_int.const_mul (R * Trot)⁻¹)).add (hi_f.const_mul (T₀ / Tvib))
    have hdom : ∀ v ε i, 0 < ε →
        |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i ≤
          |c₁| * f v ε i + (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) +
            (R * Trot)⁻¹ * (ε * f v ε i) + (T₀ / Tvib) * ((i : ℝ) * f v ε i) := by
      intro v ε i hε
      have hfnn := (hf_pos v ε i hε).le
      rw [hc₁ v ε i hε]
      have h1 : |c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ - ε / (R * Trot) -
          (i : ℝ) * (T₀ / Tvib)| ≤
          |c₁| + (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ + ε / (R * Trot) +
            (i : ℝ) * (T₀ / Tvib) := by
        have hnn1 : 0 ≤ (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ :=
          mul_nonneg (by norm_num) (hquad_pos v)
        have hnn2 : 0 ≤ ε / (R * Trot) := div_nonneg hε.le (by dsimp [R, Trot]; norm_num)
        have hnn3 : 0 ≤ (i : ℝ) * (T₀ / Tvib) :=
          mul_nonneg (Nat.cast_nonneg i) (by dsimp [T₀, Tvib]; norm_num)
        have ha1 := abs_sub (c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ -
          ε / (R * Trot)) ((i : ℝ) * (T₀ / Tvib))
        have ha2 := abs_sub (c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫) (ε / (R * Trot))
        have ha3 := abs_sub c₁ ((1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫)
        rw [abs_of_nonneg hnn1] at ha3
        rw [abs_of_nonneg hnn2] at ha2
        rw [abs_of_nonneg hnn3] at ha1
        linarith
      calc
        |c₁ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ - ε / (R * Trot) -
            (i : ℝ) * (T₀ / Tvib)| * f v ε i
          ≤ (|c₁| + (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ + ε / (R * Trot) +
              (i : ℝ) * (T₀ / Tvib)) * f v ε i := mul_le_mul_of_nonneg_right h1 hfnn
        _ = |c₁| * f v ε i + (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) +
              (R * Trot)⁻¹ * (ε * f v ε i) + (T₀ / Tvib) * ((i : ℝ) * f v ε i) := by ring
    have h_abs_int_rot : ∀ i v, IntegrableOn
        (fun ε ↦ |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) (Ioi 0) := by
      intro i v
      refine Integrable.mono' (hbound.rot_integrable i v) ?_ ?_
      · have hm_ε : Measurable (fun ε : ℝ ↦ |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) := by
          have hm_f : Measurable (fun ε : ℝ ↦ f v ε i) := by
            dsimp [f]; simp_rw [esbgkGaussianParam_apply, esbgkGaussianRot_def]
            refine Measurable.mul (Measurable.mul measurable_const ?_) measurable_const
            exact Measurable.ite measurableSet_Ioi
              ((measurable_const.mul (measurable_id.pow_const _)).mul
                (Real.continuous_exp.comp (continuous_id.neg.div_const _)).measurable)
              measurable_const
          exact (continuous_abs.measurable.comp
            (hm_f.div (measurable_id.pow_const _)).log).mul hm_f
        exact hm_ε.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
        have hnn : 0 ≤ |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i :=
          mul_nonneg (abs_nonneg _) (hf_pos v ε i hε).le
        rw [Real.norm_of_nonneg hnn]
        exact hdom v ε i hε
    have hm_prod : ∀ i : ℕ, AEStronglyMeasurable (fun p : Vec3 × ℝ ↦
        (Ioi (0 : ℝ)).indicator
          (fun ε ↦ |Real.log (f p.1 ε i / ε ^ (δ / 2 - 1))| * f p.1 ε i) p.2) := by
      intro i
      have hquad_cont : Continuous (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫) := by
        rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫) =
            fun v : Vec3 ↦ ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) by
          ext v; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
        simp only [Fin.sum_univ_three]
        have hc : ∀ a : Fin 3, Continuous (fun v : Vec3 ↦ v a - u a) := fun a ↦
          (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const
        fun_prop
      have hm_f_prod : Measurable (fun p : Vec3 × ℝ ↦ f p.1 p.2 i) := by
        dsimp [f]; simp_rw [esbgkGaussianParam_apply, esbgkGaussianTr_eq_formula ρ u hΘ,
          esbgkGaussianRot_def]
        have hm_tr : Measurable (fun p : Vec3 × ℝ ↦
            (ρ / Real.sqrt (((2 * Real.pi) • Θ).det)) *
              Real.exp (-(1 / 2) * ⟪p.1 - u, Θ⁻¹.toEuclideanLin (p.1 - u)⟫)) :=
          (measurable_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (hquad_cont.comp continuous_fst))).measurable)
        have hm_rot : Measurable (fun p : Vec3 × ℝ ↦
            if 0 < p.2 then (1 / Real.Gamma (δ / 2)) / (R * Trot) ^ (δ / 2) *
              p.2 ^ ((δ - 2) / 2) * Real.exp (-p.2 / (R * Trot)) else 0) :=
          Measurable.ite (measurableSet_Ioi.preimage measurable_snd)
            ((measurable_const.mul (measurable_snd.pow_const _)).mul
              (Real.continuous_exp.comp (continuous_snd.neg.div_const _)).measurable)
            measurable_const
        exact (hm_tr.mul hm_rot).mul measurable_const
      have hm_g_prod : Measurable (fun p : Vec3 × ℝ ↦
          |Real.log (f p.1 p.2 i / p.2 ^ (δ / 2 - 1))| * f p.1 p.2 i) :=
        (continuous_abs.measurable.comp
          (hm_f_prod.div (measurable_snd.pow_const _)).log).mul hm_f_prod
      exact (hm_g_prod.indicator
        (MeasurableSet.univ.prod measurableSet_Ioi)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun p ↦ by
          by_cases hp : p.2 ∈ Ioi (0 : ℝ)
          · have hp' : p ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ p.1, hp⟩
            dsimp only
            rw [indicator_of_mem hp', indicator_of_mem hp]
          · have hp' : p ∉ univ ×ˢ Ioi (0 : ℝ) := fun h ↦ hp h.2
            dsimp only
            rw [indicator_of_notMem hp', indicator_of_notMem hp])
    have h_vel_bound : ∀ i v,
        0 ≤ (∫ ε in Ioi (0 : ℝ), |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) ∧
        (∫ ε in Ioi (0 : ℝ), |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) ≤
          ∫ ε in Ioi (0 : ℝ),
            (|c₁| * f v ε i + (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) +
              (R * Trot)⁻¹ * (ε * f v ε i) + (T₀ / Tvib) * ((i : ℝ) * f v ε i)) := fun i v ↦
      ⟨setIntegral_nonneg measurableSet_Ioi fun ε hε ↦
          mul_nonneg (abs_nonneg _) (hf_pos v ε i hε).le,
        setIntegral_mono_on (h_abs_int_rot i v) (hbound.rot_integrable i v) measurableSet_Ioi
          fun ε hε ↦ hdom v ε i hε⟩
    have h_vel_int : ∀ i : ℕ,
        Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ),
          |Real.log (f v ε i / ε ^ (δ / 2 - 1))| * f v ε i) := by
      intro i
      refine Integrable.mono' (hbound.vel_integrable i) ?_ ?_
      · have h_ind := (hm_prod i).integral_prod_right'
        refine h_ind.congr (Filter.Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [← integral_indicator measurableSet_Ioi]
      · filter_upwards with v
        rw [Real.norm_of_nonneg (h_vel_bound i v).1]
        exact (h_vel_bound i v).2
    refine ⟨h_abs_int_rot, h_vel_int, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun i ↦ integral_nonneg fun v ↦ (h_vel_bound i v).1)
      (fun i ↦ integral_mono (h_vel_int i) (hbound.vel_integrable i) fun v ↦ (h_vel_bound i v).2)
      hbound.vib_summable
  have hf_realizes : RealizesMoments δ R T₀ ρ u Θ Trot Tvib f := by
    refine ⟨fun v ε i ↦ by
        rcases le_or_gt ε 0 with hle | hgt
        · exact (hf_nonpos v ε i hle).ge
        · exact (hf_pos v ε i hgt).le,
      h_f_int, h_mom_int, h_cov_int, h_rot_int, h_vib_int, ?_, h_abs_int, ?_, ?_, ?_, ?_, ?_⟩
    · have hp_ent : ∀ v ε i, 0 < ε →
          f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i =
            (c₁ - 1) * f v ε i - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) -
              (R * Trot)⁻¹ * (ε * f v ε i) - (T₀ / Tvib) * ((i : ℝ) * f v ε i) := by
        intro v ε i hε; rw [hc₁ v ε i hε]; ring
      have hq_f : HasKineticIntegrals (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v -
        u)⟫ * f v ε i) := by
        have hp : (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) =
            fun v ε i ↦ (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u Θ v) *
              esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
          ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
        rw [hp]; exact (hprod_int hint_quad hrot0 hvib0).1
      have hi_f : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * f v ε i) := by
        have hp : (fun v ε (i : ℕ) ↦ (i : ℝ) * f v ε i) = fun v ε (i : ℕ) ↦ (R * T₀)⁻¹ *
            ((i : ℝ) * R * T₀ * f v ε i) := by
          ext v ε i; dsimp [R, T₀]; ring
        rw [hp]; exact h_vib_int.const_mul _
      have hbase := (((h_f_int.const_mul (c₁ - 1)).sub (hq_f.const_mul (1 / 2))).sub
        (h_rot_int.const_mul (R * Trot)⁻¹)).sub (hi_f.const_mul (T₀ / Tvib))
      exact ⟨fun i v ↦ (hbase.rot_integrable i v).congr_fun (fun ε hε ↦ (hp_ent v ε i hε).symm)
          measurableSet_Ioi,
        fun i ↦ (hbase.vel_integrable i).congr (Filter.Eventually.of_forall fun v ↦
          setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ (hp_ent v ε i hε).symm),
        by
          have hseq : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
              f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) - f v ε i) =
              fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
                (c₁ - 1) * f v ε i - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * f v ε i) -
                  (R * Trot)⁻¹ * (ε * f v ε i) - (T₀ / Tvib) * ((i : ℝ) * f v ε i) := by
            ext i; congr 1; ext v
            exact setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ hp_ent v ε i hε
          rw [hseq]; exact hbase.vib_summable⟩
    · have hp : f = fun v ε i ↦ esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Trot ε *
          esbgkGaussianVib T₀ Tvib i := by ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]
      rw [hp, (hprod_int htr0 hrot0 hvib0).2, integral_esbgkGaussianTr ρ u hΘ,
        integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
        tsum_esbgkGaussianVib (by norm_num) (by norm_num)]; ring
    · intro a
      have hp : (fun v ε i ↦ v a * f v ε i) = fun v ε i ↦ (v a * esbgkGaussianTr ρ u Θ v) *
          esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
        ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
      rw [hp, (hprod_int (hint_va a) hrot0 hvib0).2, integral_coord_esbgkGaussianTr ρ u hΘ a,
        integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
        tsum_esbgkGaussianVib (by norm_num) (by norm_num)]; ring
    · intro a b
      have hp : (fun v ε i ↦ (v a - u a) * (v b - u b) * f v ε i) = fun v ε i ↦
          ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Θ v) *
            esbgkGaussianRot δ R Trot ε * esbgkGaussianVib T₀ Tvib i := by
        ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
      rw [hp, (hprod_int (hint_cov a b) hrot0 hvib0).2, integral_outer_esbgkGaussianTr ρ u hΘ a b,
        integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
        tsum_esbgkGaussianVib (by norm_num) (by norm_num)]; ring
    · have hp : (fun v ε i ↦ ε * f v ε i) = fun v ε i ↦ esbgkGaussianTr ρ u Θ v *
          (ε * esbgkGaussianRot δ R Trot ε) * esbgkGaussianVib T₀ Tvib i := by
        ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
      rw [hp, (hprod_int htr0 hrot1 hvib0).2, integral_esbgkGaussianTr ρ u hΘ,
        integral_energy_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
        tsum_esbgkGaussianVib (by norm_num) (by norm_num)]; ring
    · have hp : (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * f v ε i) =
          fun v ε (i : ℕ) ↦ (R * T₀) *
            (esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Trot ε *
              ((i : ℝ) * esbgkGaussianVib T₀ Tvib i)) := by
        ext v ε i; dsimp [f]; rw [esbgkGaussianParam_apply]; ring
      rw [hp, kineticIntegral_const_mul, (hprod_int htr0 hrot0 hvib1).2,
        integral_esbgkGaussianTr ρ u hΘ,
        integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num), mul_one,
        mul_left_comm, ← tsum_mul_left]
      congr 1
      have hts := tsum_energy_esbgkGaussianVib (R := R) (T₀ := T₀) (T := Tvib)
        (by norm_num) (by norm_num)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hts
  have hG_log : HasKineticIntegrals (fun v ε i ↦
      esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1))) := by
    let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
    let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
    let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
    let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
    obtain ⟨hTrotRel, hTvibRel, _⟩ :=
      relaxationTemps_pos (Trot := Trot) (Tvib := Tvib) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hener
    have hPiMat : PiMat.PosDef :=
      relaxationTensorPi_posDef (Trot := Trot) (Tvib := Tvib) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hΘ htrace hener hpi
    have hT_eq : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
        esbgkGaussianParam δ R T₀ ρ u PiMat TrotRel TvibRel :=
      esbgkTarget_of_realizes (by norm_num) (by norm_num) (by norm_num) (by norm_num) htrace
        (by norm_num) hf_realizes
    set G := esbgkGaussianParam δ R T₀ ρ u PiMat TrotRel TvibRel
    have hG_tr0 := integrable_esbgkGaussianTr ρ u hPiMat
    have hG_rot0 := hrot_int_aux hTrotRel
    have hG_rot1 := hrot1_int_aux hTrotRel
    have hG_vib0 := hvib_summ_aux hTvibRel
    have hG_vib1 := hvib1_summ_aux hTvibRel
    have hG_quad : Integrable (fun v ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ *
        esbgkGaussianTr ρ u PiMat v) := hint_quad_gauss hPiMat
    have h_G_int : HasKineticIntegrals G := by
      have hp : G = fun v ε i ↦ esbgkGaussianTr ρ u PiMat v * esbgkGaussianRot δ R TrotRel ε *
          esbgkGaussianVib T₀ TvibRel i := by ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]
      rw [hp]; exact (hprod_int hG_tr0 hG_rot0 hG_vib0).1
    have h_Gq_int : HasKineticIntegrals
        (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * G v ε i) := by
      have hp : (fun v ε i ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * G v ε i) =
          fun v ε i ↦ (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * esbgkGaussianTr ρ u PiMat v) *
            esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i := by
        ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring
      rw [hp]; exact (hprod_int hG_quad hG_rot0 hG_vib0).1
    have h_Grot_int : HasKineticIntegrals (fun v ε i ↦ ε * G v ε i) := by
      have hp : (fun v ε i ↦ ε * G v ε i) = fun v ε i ↦ esbgkGaussianTr ρ u PiMat v *
          (ε * esbgkGaussianRot δ R TrotRel ε) * esbgkGaussianVib T₀ TvibRel i := by
        ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring
      rw [hp]; exact (hprod_int hG_tr0 hG_rot1 hG_vib0).1
    have h_Gi_int : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * G v ε i) := by
      have hp : (fun v ε (i : ℕ) ↦ (i : ℝ) * G v ε i) =
          fun v ε (i : ℕ) ↦ esbgkGaussianTr ρ u PiMat v *
            esbgkGaussianRot δ R TrotRel ε * ((i : ℝ) * esbgkGaussianVib T₀ TvibRel i) := by
        ext v ε i; dsimp [G]; rw [esbgkGaussianParam_apply]; ring
      rw [hp]; exact (hprod_int hG_tr0 hG_rot0 hG_vib1).1
    have hbase := (((h_G_int.const_mul c₁).sub (h_Gq_int.const_mul (1 / 2))).sub
      (h_Grot_int.const_mul (R * Trot)⁻¹)).sub (h_Gi_int.const_mul (T₀ / Tvib))
    have hpt : ∀ v ε i, 0 < ε →
        esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1)) =
          c₁ * G v ε i - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * G v ε i) -
            (R * Trot)⁻¹ * (ε * G v ε i) - (T₀ / Tvib) * ((i : ℝ) * G v ε i) := by
      intro v ε i hε
      rw [hT_eq, hc₁ v ε i hε]
      dsimp only [G]
      ring
    exact ⟨fun i v ↦ (hbase.rot_integrable i v).congr_fun (fun ε hε ↦ (hpt v ε i hε).symm)
        measurableSet_Ioi,
      fun i ↦ (hbase.vel_integrable i).congr (Filter.Eventually.of_forall fun v ↦
        setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ (hpt v ε i hε).symm),
      by
        have hseq : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
            esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i * Real.log (f v ε i / ε ^ (δ / 2 - 1))) =
            fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ),
              c₁ * G v ε i - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * G v ε i) -
                (R * Trot)⁻¹ * (ε * G v ε i) - (T₀ / Tvib) * ((i : ℝ) * G v ε i) := by
          ext i; congr 1; ext v
          exact setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ hpt v ε i hε
        rw [hseq]; exact hbase.vib_summable⟩
  exact ⟨δ, R, T₀, ρ, Ttr, Trot, Tvib, τ, Zrot, Zvib, τc, Pr, u, Θ, f,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    hener, hpi, hZ, hΘ, htrace, hΘ_ne, hf_pos, hf_cont, hf_nonpos, hf_realizes, hG_log⟩

/-- Joint witness for the steady nitrogen equilibrium state (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`,
`Z_{vib} = 10`, `τ = τ_c = R = ρ = T_{eq} = 1`, `T₀ = 1000`, `u = ![1, 0, 0]`) verifying that
both the full kinetic PDE (`esbgkKineticEquation`), reduced kinetic PDE (`reducedKineticEquation`),
Jeans–Landau–Teller relaxation system (`IsJeansLandauTellerRelaxation`), reduced entropy
monotonicity, and reduced entropy production equality (`= 0`) hold simultaneously. -/
theorem reduced_and_steady_equilibrium_witness :
    ∃ (δ R T₀ ρ Teq τ Zrot Zvib τc Pr : ℝ) (u : EuclideanSpace ℝ (Fin 3))
      (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
      (F G H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < δ ∧ δ ≤ 2 ∧ 0 < R ∧ 0 < T₀ ∧ 0 < ρ ∧ 0 < Teq ∧ 0 < τ ∧ 0 < Zrot ∧ 0 < Zvib ∧
      0 < τc ∧ (2 / 3 < Pr ∧ Pr ≤ 1) ∧
      RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Teq ∧
      RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Teq ∧
      τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5 ∧
      (∀ t x v ε i, esbgkKineticEquation δ R T₀ Pr τ Zrot Zvib τc f t x v ε i) ∧
      (∀ t x v, reducedKineticEquation δ R T₀ Pr τ Zrot Zvib τc F G H t x v) ∧
      (∀ t : ℝ, IsJeansLandauTellerRelaxation δ R T₀ Zrot Zvib τc
        (fun _ ↦ Teq) (fun _ ↦ Teq) (fun _ ↦ Teq) t) ∧
      reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) = 0 := by
  let δ : ℝ := 2
  let R : ℝ := 1
  let T₀ : ℝ := 1000
  let ρ : ℝ := 1
  let Teq : ℝ := 1
  let τ : ℝ := 1
  let Zrot : ℝ := 5
  let Zvib : ℝ := 10
  let τc : ℝ := 1
  let Pr : ℝ := 3 / 4
  let u : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let Θ : Mat3 := (R * Teq) • (1 : Mat3)
  let M_eq : Vec3 → ℝ → ℕ → ℝ := localMaxwellianParam δ R T₀ ρ u Teq
  let f : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun _ _ v ε i ↦ M_eq v ε i
  let Mtr : Vec3 → ℝ := reducedMaxwellianTr R ρ u Teq
  let F : ℝ → Vec3 → Vec3 → ℝ := fun _ _ v ↦ Mtr v
  let G : ℝ → Vec3 → Vec3 → ℝ := fun _ _ v ↦ eRot δ R Teq * Mtr v
  let H : ℝ → Vec3 → Vec3 → ℝ := fun _ _ v ↦ eVib R T₀ Teq * Mtr v
  have hΘ : Θ.PosDef := Matrix.PosDef.one.smul (by dsimp [R, Teq]; norm_num)
  have hcvVib_lt : cvVib R T₀ Teq < R := cvVib_lt_gasConst (by norm_num) (by norm_num) (by norm_num)
  have hcvVib_pos : 0 < cvVib R T₀ Teq := cvVib_pos (by norm_num) (by norm_num) (by norm_num)
  have hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Teq := by
    rw [RelaxationEnergyPosCond_def, cvRot_apply, cvTr_apply]
    have hcv_lt1 : cvVib R T₀ Teq < R := hcvVib_lt
    dsimp [δ, R, T₀, τ, Zrot, Zvib, τc, Teq] at hcv_lt1 ⊢
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hnum : (1 : ℝ) / (5 * 1) * (2 / 2 * 1 / (3 / 2 * 1)) +
        1 / (10 * 1) * (cvVib 1 1000 1 / (3 / 2 * 1)) =
        2 / 15 + (1 / 15) * cvVib 1 1000 1 := by ring
    rw [hnum]; linarith
  have hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Teq := by
    rw [RelaxationTensorPosCond_def, cvRot_apply, cvTr_apply]
    have hcv_lt1 : cvVib R T₀ Teq < R := hcvVib_lt
    dsimp [δ, R, T₀, Pr, τ, Zrot, Zvib, τc, Teq] at hcv_lt1 ⊢
    have hnum : (1 : ℝ) / (5 * 1) * (2 / 2 * 1 / (3 / 2 * 1)) +
        1 / (10 * 1) * (cvVib 1 1000 1 / (3 / 2 * 1)) =
        2 / 15 + (1 / 15) * cvVib 1 1000 1 := by ring
    have hrhs : (3 : ℝ) / (3 / 4) * (3 / 4 - 2 / 3) = 1 / 3 := by norm_num
    rw [hnum, hrhs]; linarith
  have hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5 := by dsimp [τ, Zrot, Zvib, τc]; norm_num
  have hm_Mtr : reducedMassDensity Mtr = ρ := by
    dsimp [Mtr]; rw [reducedMassDensity_apply, reducedMaxwellianTr_def,
      integral_esbgkGaussianTr ρ u hΘ]
  have hu_Mtr : reducedBulkVelocity Mtr = u := by
    ext a; dsimp [Mtr]
    rw [reducedBulkVelocity_apply, hm_Mtr, reducedMomentumDensity_apply, reducedMaxwellianTr_def,
      integral_coord_esbgkGaussianTr ρ u hΘ a, inv_mul_cancel_left₀ (by dsimp [ρ]; norm_num)]
  have hΘ_Mtr : reducedTempTensor Mtr = Θ := by
    ext a b; dsimp [Mtr]
    rw [reducedTempTensor_apply, hm_Mtr, reducedPressureTensor_apply, hu_Mtr,
      reducedMaxwellianTr_def, integral_outer_esbgkGaussianTr ρ u hΘ a b,
      inv_mul_cancel_left₀ (by dsimp [ρ]; norm_num)]
  have hTtr_Mtr : reducedTrTemp R Mtr = Teq := by
    rw [reducedTrTemp_apply, reducedSpecificTrEnergy_apply, hm_Mtr, hu_Mtr]
    have htr_tr : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * Mtr v = (1 / 2) * ρ * Θ.trace := by
      dsimp [Mtr]; rw [reducedMaxwellianTr_def]
      exact integral_kineticEnergy_esbgkGaussianTr ρ u hΘ
    rw [htr_tr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, eTrInv_apply]
    dsimp [ρ, R, Teq]; norm_num
  have hTrot_Mtr : reducedRotTemp δ R Mtr (fun v ↦ eRot δ R Teq * Mtr v) = Teq := by
    rw [reducedRotTemp_apply, reducedSpecificRotEnergy_apply, hm_Mtr, integral_const_mul,
      ← reducedMassDensity_apply, hm_Mtr, mul_comm (eRot δ R Teq),
      inv_mul_cancel_left₀ (by dsimp [ρ]; norm_num), eRotInv_eRot (by norm_num) (by norm_num)]
  have hTvib_Mtr : reducedVibTemp R T₀ Mtr (fun v ↦ eVib R T₀ Teq * Mtr v) = Teq := by
    rw [reducedVibTemp_apply, reducedSpecificVibEnergy_apply, hm_Mtr, integral_const_mul,
      ← reducedMassDensity_apply, hm_Mtr, mul_comm (eVib R T₀ Teq),
      inv_mul_cancel_left₀ (by dsimp [ρ]; norm_num),
      eVibInv_eVib (by norm_num) (by norm_num) (by norm_num)]
  have hTtrRel_Teq : relaxationTempTr δ R T₀ τ Zrot Zvib τc Teq Teq Teq = Teq := by
    rw [relaxationTempTr_apply, relaxationEnergyTr_apply, sub_self, mul_zero, sub_self,
      mul_zero, sub_zero, sub_zero, eTrInv_eTr (by dsimp [R]; norm_num)]
  have hTT_tr : reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc Mtr
      (fun v ↦ eRot δ R Teq * Mtr v) (fun v ↦ eVib R T₀ Teq * Mtr v) = Mtr := by
    ext v
    rw [reducedTargetTr_apply, hm_Mtr, hu_Mtr, hΘ_Mtr, hTtr_Mtr, hTrot_Mtr, hTvib_Mtr,
      hTtrRel_Teq, relaxationTensorPi_apply, sub_self, smul_zero, add_zero]
    exact (reducedMaxwellianTr_apply R ρ u Teq v).symm
  have hTT_rot : reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc Mtr
      (fun v ↦ eRot δ R Teq * Mtr v) (fun v ↦ eVib R T₀ Teq * Mtr v) =
      fun v ↦ eRot δ R Teq * Mtr v := by
    ext v
    rw [reducedTargetRot_apply, hTT_tr, hTtr_Mtr, hTrot_Mtr, relaxationTempRot_apply,
      relaxationEnergyRot_apply, sub_self, mul_zero, add_zero,
      eRotInv_eRot (by norm_num) (by norm_num)]
  have hTT_vib : reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc Mtr
      (fun v ↦ eRot δ R Teq * Mtr v) (fun v ↦ eVib R T₀ Teq * Mtr v) =
      fun v ↦ eVib R T₀ Teq * Mtr v := by
    ext v
    rw [reducedTargetVib_apply, hTT_tr, hTtr_Mtr, hTvib_Mtr, relaxationTempVib_apply,
      relaxationEnergyVib_apply, sub_self, mul_zero, add_zero,
      eVibInv_eVib (by norm_num) (by norm_num) (by norm_num)]
  have hkin_full : ∀ t x v ε i, esbgkKineticEquation δ R T₀ Pr τ Zrot Zvib τc f t x v ε i := by
    intro t x v ε i
    rw [esbgkKineticEquation_iff]
    have hdt : deriv (fun s ↦ f s x v ε i) t = 0 := deriv_const t (M_eq v ε i)
    have hdx : fderiv ℝ (fun y ↦ f t y v ε i) x = 0 := fderiv_const_apply (M_eq v ε i)
    have hT := esbgkTarget_localMaxwellian u (δ := δ) (R := R) (T₀ := T₀) (ρ := ρ) (Teq := Teq)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      Pr τ Zrot Zvib τc
    have hop : (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f t x) v ε i - f t x v ε i) =
      0 := by
      have hfx : f t x = M_eq := rfl
      rw [hfx]
      dsimp [M_eq]
      rw [hT, sub_self, mul_zero]
    rw [hdt, hdx, hop]
    simp
  have hkin_red : ∀ t x v, reducedKineticEquation δ R T₀ Pr τ Zrot Zvib τc F G H t x v := by
    intro t x v
    rw [reducedKineticEquation_iff]
    have hFx : F t x = Mtr := rfl
    have hGx : G t x = fun w ↦ eRot δ R Teq * Mtr w := rfl
    have hHx : H t x = fun w ↦ eVib R T₀ Teq * Mtr w := rfl
    refine ⟨?_, ?_, ?_⟩
    · have hdt : deriv (fun s ↦ F s x v) t = 0 := deriv_const t (Mtr v)
      have hdx : fderiv ℝ (fun y ↦ F t y v) x = 0 := fderiv_const_apply (Mtr v)
      have hop : reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v = 0 := by
        rw [reducedCollisionOpTr_apply, hFx, hGx, hHx, hTT_tr, sub_self, mul_zero]
      rw [hdt, hdx, hop]; simp
    · have hdt : deriv (fun s ↦ G s x v) t = 0 := deriv_const t (eRot δ R Teq * Mtr v)
      have hdx : fderiv ℝ (fun y ↦ G t y v) x = 0 := fderiv_const_apply (eRot δ R Teq * Mtr v)
      have hop : reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v = 0 := by
        rw [reducedCollisionOpRot_apply, hFx, hGx, hHx, hTT_rot, sub_self, mul_zero]
      rw [hdt, hdx, hop]; simp
    · have hdt : deriv (fun s ↦ H s x v) t = 0 := deriv_const t (eVib R T₀ Teq * Mtr v)
      have hdx : fderiv ℝ (fun y ↦ H t y v) x = 0 := fderiv_const_apply (eVib R T₀ Teq * Mtr v)
      have hop : reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v = 0 := by
        rw [reducedCollisionOpVib_apply, hFx, hGx, hHx, hTT_vib, sub_self, mul_zero]
      rw [hdt, hdx, hop]; simp
  have hjlt : ∀ t : ℝ, IsJeansLandauTellerRelaxation δ R T₀ Zrot Zvib τc
      (fun _ ↦ Teq) (fun _ ↦ Teq) (fun _ ↦ Teq) t := fun t ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simpa [sub_self, zero_div] using hasDerivAt_const t (eRot δ R Teq)
    · simpa [sub_self, zero_div] using hasDerivAt_const t (eVib R T₀ Teq)
    · simpa using hasDerivAt_const t (eTr R Teq + eRot δ R Teq + eVib R T₀ Teq)
  have hprod0 : reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) = 0 := by
    rw [reducedEntropyProduction_apply]
    have hF0 : F 0 u = Mtr := rfl
    have hG0 : G 0 u = fun w ↦ eRot δ R Teq * Mtr w := rfl
    have hH0 : H 0 u = fun w ↦ eVib R T₀ Teq * Mtr w := rfl
    have hpt0 : (fun v ↦
        (reducedEntropyGrad δ R T₀ (F 0 u v) (G 0 u v) (H 0 u v)).1 *
            reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v +
          (reducedEntropyGrad δ R T₀ (F 0 u v) (G 0 u v) (H 0 u v)).2.1 *
            reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v +
          (reducedEntropyGrad δ R T₀ (F 0 u v) (G 0 u v) (H 0 u v)).2.2 *
            reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v) =
        fun _ ↦ (0 : ℝ) := by
      ext v
      have h1 : reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v = 0 := by
        rw [reducedCollisionOpTr_apply, hF0, hG0, hH0, hTT_tr, sub_self, mul_zero]
      have h2 : reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v = 0 := by
        rw [reducedCollisionOpRot_apply, hF0, hG0, hH0, hTT_rot, sub_self, mul_zero]
      have h3 : reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc (F 0 u) (G 0 u) (H 0 u) v = 0 := by
        rw [reducedCollisionOpVib_apply, hF0, hG0, hH0, hTT_vib, sub_self, mul_zero]
      rw [h1, h2, h3]; simp
    rw [hpt0, integral_zero]
  exact ⟨δ, R, T₀, ρ, Teq, τ, Zrot, Zvib, τc, Pr, u, f, F, G, H,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hener, hpi, hZ,
    hkin_full, hkin_red, hjlt, hprod0⟩

private lemma hasKineticIntegrals_zero :
    HasKineticIntegrals (fun (_ : Vec3) (_ : ℝ) (_ : ℕ) ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ integrable_zero _ _ _,
    fun _ ↦ by simp,
    by simp⟩

private lemma kineticIntegral_zero_fn :
    kineticIntegral (fun (_ : Vec3) (_ : ℝ) (_ : ℕ) ↦ (0 : ℝ)) = 0 := by
  rw [kineticIntegral_apply]; simp

private lemma hasKineticIntegrals_prod {A : Vec3 → ℝ} (hA : Integrable A)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Ioi 0)) {C : ℕ → ℝ} (hC : Summable C) :
    HasKineticIntegrals (fun v ε i ↦ A v * B ε * C i) ∧
      kineticIntegral (fun v ε i ↦ A v * B ε * C i) =
        (∫ v, A v) * (∫ ε in Ioi (0 : ℝ), B ε) * ∑' i : ℕ, C i := by
  have h1 : ∀ (i : ℕ) (v : Vec3),
      ∫ ε in Ioi (0 : ℝ), A v * B ε * C i = (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε :=
    fun i v ↦ by
      rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring,
        integral_const_mul]
  have h2 : ∀ i : ℕ,
      ∫ v : Vec3, (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε =
        ((∫ v, A v) * ∫ ε in Ioi (0 : ℝ), B ε) * C i := fun i ↦ by
    rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
        fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring, integral_const_mul]; ring
  refine ⟨⟨fun i v ↦ ?_, fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [show (fun ε ↦ A v * B ε * C i) = fun ε ↦ (A v * C i) * B ε by ext ε; ring]
    exact hB.const_mul (A v * C i)
  · simp_rw [h1]
    rw [show (fun v : Vec3 ↦ (A v * C i) * ∫ ε in Ioi (0 : ℝ), B ε) =
        fun v ↦ (C i * ∫ ε in Ioi (0 : ℝ), B ε) * A v by ext v; ring]
    exact hA.const_mul _
  · simp_rw [h1, h2]; exact hC.mul_left _
  · rw [kineticIntegral_apply]; simp_rw [h1, h2]; exact tsum_mul_left

private lemma integrable_coord_esbgkGaussianTr (ρ : ℝ) (u : Vec3) {M : Mat3} (hM : M.PosDef)
    (a : Fin 3) : Integrable (fun v ↦ v a * esbgkGaussianTr ρ u M v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
  have hid : Integrable (fun v : Vec3 ↦ v a) (multivariateGaussian u M) :=
    ((IsGaussian.memLp_two_id).integrable one_le_two).eval_piLp a
  rw [hm, integrable_withDensity_iff_integrable_smul'
    (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))] at hid
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hid
  rw [show (fun v : Vec3 ↦ v a * esbgkGaussianTr ρ u M v) =
      fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u M v * v a) by
    ext v; rw [esbgkGaussianTr_apply]; ring]
  exact hid.const_mul ρ

private lemma integrable_outer_esbgkGaussianTr (ρ : ℝ) (u : Vec3) {M : Mat3} (hM : M.PosDef)
    (a b : Fin 3) : Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u M v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
  have hid : MemLp id 2 (multivariateGaussian u M) := IsGaussian.memLp_two_id
  have hab := ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
    ((hid.eval_piLp b).sub (memLp_const (u b)))
  rw [hm, integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))] at hab
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
  rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u M v) =
      fun v ↦ ρ * ((v a - u a) * (v b - u b) *
        TauCeti.Probability.multivariateGaussianPDFReal u M v) by
    ext v; rw [esbgkGaussianTr_apply]; ring]
  exact hab.const_mul ρ

private lemma integrable_cubic_esbgkGaussianTr (ρ : ℝ) (u : Vec3) {M : Mat3} (hM : M.PosDef)
    (b : Fin 3) : Integrable (fun v ↦ ‖v - u‖ ^ 2 * (v b - u b) * esbgkGaussianTr ρ u M v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
  have hid4 : MemLp id 4 (multivariateGaussian u M) := IsGaussian.memLp_id _ 4 (by norm_num)
  have hnorm4 : Integrable (fun v : Vec3 ↦ ‖v - u‖ ^ 4) (multivariateGaussian u M) := by
    have h4 := (hid4.sub (memLp_const u)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [show (4 : ENNReal).toReal = (4 : ℝ) by norm_num, Real.rpow_ofNat] using h4
  have hdom : Integrable (fun v : Vec3 ↦ ‖v - u‖ ^ 2 * (v b - u b)) (multivariateGaussian u M) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hnorm4) ?_ (Filter.Eventually.of_forall
      fun v ↦ ?_)
    · exact (((continuous_id.sub continuous_const).norm.pow 2).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.sub continuous_const)).aestronglyMeasurable
    · have hcoord : |v b - u b| ≤ ‖v - u‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (v - u) b
      have hr : 0 ≤ ‖v - u‖ := norm_nonneg _
      have h34 : ‖v - u‖ ^ 3 ≤ 1 + ‖v - u‖ ^ 4 := by
        rcases le_or_gt ‖v - u‖ 1 with hle | hgt
        · nlinarith [sq_nonneg ‖v - u‖, pow_nonneg hr 4]
        · nlinarith [pow_nonneg hr 3]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc ‖v - u‖ ^ 2 * |v b - u b| ≤ ‖v - u‖ ^ 2 * ‖v - u‖ :=
            mul_le_mul_of_nonneg_left hcoord (sq_nonneg _)
        _ = ‖v - u‖ ^ 3 := by ring
        _ ≤ 1 + ‖v - u‖ ^ 4 := h34
  rw [hm, integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))] at hdom
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hdom
  rw [show (fun v : Vec3 ↦ ‖v - u‖ ^ 2 * (v b - u b) * esbgkGaussianTr ρ u M v) =
      fun v ↦ ρ * (‖v - u‖ ^ 2 * (v b - u b) *
        TauCeti.Probability.multivariateGaussianPDFReal u M v) by
    ext v; rw [esbgkGaussianTr_apply]; ring]
  exact hdom.const_mul ρ

/-- Non-degenerate joint-hypothesis witness certifying that `IsHydrodynamicEsbgkFamily`,
`IsNavierStokesEsbgkFamily`, and the pointwise `O(Kn)` Hilbert transport remainder hypothesis are
simultaneously satisfied by a steady local Maxwellian solution of `nonDimEsbgkEquation` with
nitrogen parameters (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`, `Z_{vib} = 10`, `τ = τ_c = R = 1`,
`T₀ = 1000`) and nonzero bulk velocity `u = ![1, 0, 0]`. -/
theorem hydrodynamic_navierStokes_witness :
    ∃ (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
      (f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
      (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ 2 ∧ 0 < R ∧ 0 < T₀ ∧ (2 / 3 < Pr ∧ Pr ≤ 1) ∧ 0 < τ ∧ 0 < Zrot ∧ 0 < Zvib ∧
      0 < τc ∧
      bulkVelocity (f 1 t x) ≠ 0 ∧
      IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x ∧
      IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x ∧
      (∀ v ε i, (fun Kn ↦ kineticTransportOp (f Kn) t x v ε i -
        kineticTransportOp (localMaxwellianField δ R T₀ (f Kn)) t x v ε i)
        =O[𝓝[≠] (0 : ℝ)] id) := by
  let δ : ℝ := 2; let R : ℝ := 1; let T₀ : ℝ := 1000; let ρ : ℝ := 1; let Teq : ℝ := 1
  let τ : ℝ := 1; let Zrot : ℝ := 5; let Zvib : ℝ := 10; let τc : ℝ := 1; let Pr : ℝ := 3 / 4
  let u : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let Θ : Mat3 := (R * Teq) • (1 : Mat3)
  let M_eq : Vec3 → ℝ → ℕ → ℝ := localMaxwellianParam δ R T₀ ρ u Teq
  let f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun _ _ _ v ε i ↦ M_eq v ε i
  let t : ℝ := 0; let x : Vec3 := 0
  have hΘ : Θ.PosDef := Matrix.PosDef.one.smul (by dsimp [R, Teq]; norm_num)
  have hM_eq : M_eq = fun v ε i ↦ esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Teq ε *
      esbgkGaussianVib T₀ Teq i := by
    ext v ε i; dsimp [M_eq, Θ]; rw [localMaxwellianParam_apply, esbgkGaussianParam_apply]
  have htr0 : Integrable (esbgkGaussianTr ρ u Θ) := integrable_esbgkGaussianTr ρ u hΘ
  have htr_va : ∀ a : Fin 3, Integrable (fun v ↦ v a * esbgkGaussianTr ρ u Θ v) :=
    integrable_coord_esbgkGaussianTr ρ u hΘ
  have htr_cov : ∀ a b : Fin 3,
      Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Θ v) :=
    integrable_outer_esbgkGaussianTr ρ u hΘ
  have htr_cub : ∀ b : Fin 3,
      Integrable (fun v ↦ ‖v - u‖ ^ 2 * (v b - u b) * esbgkGaussianTr ρ u Θ v) :=
    integrable_cubic_esbgkGaussianTr ρ u hΘ
  have hrot0 : IntegrableOn (esbgkGaussianRot δ R Teq) (Ioi 0) := by_contra fun h ↦ by
    have h1 := integral_esbgkGaussianRot (δ := δ) (R := R) (T := Teq)
      (by norm_num) (by norm_num) (by norm_num)
    rw [integral_undef h] at h1; norm_num at h1
  have hrot1 : IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R Teq ε) (Ioi 0) :=
    by_contra fun h ↦ by
      have h1 := integral_energy_esbgkGaussianRot (δ := δ) (R := R) (T := Teq)
        (by norm_num) (by norm_num) (by norm_num)
      have hp := eRot_pos (δ := δ) (R := R) (T := Teq) (by norm_num) (by norm_num) (by norm_num)
      rw [integral_undef h] at h1; linarith
  have hvib0 : Summable (esbgkGaussianVib T₀ Teq) := by
    set q := Real.exp (-T₀ / Teq)
    have hq : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by dsimp [T₀, Teq]; norm_num)
    rw [show esbgkGaussianVib T₀ Teq = fun i : ℕ ↦ (1 - q) * q ^ i by
      ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]; congr 2; ring]
    exact (summable_geometric_of_norm_lt_one hq).mul_left (1 - q)
  have hvib1 : Summable (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ Teq i) := by
    set q := Real.exp (-T₀ / Teq)
    have hq : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by dsimp [T₀, Teq]; norm_num)
    rw [show (fun i : ℕ ↦ (i : ℝ) * esbgkGaussianVib T₀ Teq i) =
        fun i : ℕ ↦ (1 - q) * ((i : ℝ) * q ^ i) by
      ext i; rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul,
        show -(i : ℝ) * (T₀ / Teq) = (i : ℝ) * (-T₀ / Teq) by ring]; ring]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.mul_left (1 - q)
  have hint_M : HasKineticIntegrals M_eq := hM_eq ▸ (hasKineticIntegrals_prod htr0 hrot0 hvib0).1
  have hint_va : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * M_eq v ε i) := fun a ↦ by
    rw [show (fun v ε i ↦ v a * M_eq v ε i) = fun v ε i ↦ (v a * esbgkGaussianTr ρ u Θ v) *
        esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i by
      ext v ε i; rw [hM_eq]; ring]
    exact (hasKineticIntegrals_prod (htr_va a) hrot0 hvib0).1
  have hint_cov : ∀ a b : Fin 3,
      HasKineticIntegrals (fun v ε i ↦ (v a - u a) * (v b - u b) * M_eq v ε i) := fun a b ↦ by
    rw [show (fun v ε i ↦ (v a - u a) * (v b - u b) * M_eq v ε i) = fun v ε i ↦
        ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Θ v) *
          esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i by
      ext v ε i; rw [hM_eq]; ring]
    exact (hasKineticIntegrals_prod (htr_cov a b) hrot0 hvib0).1
  have hint_tr : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * M_eq v ε i) := by
    rw [show (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * M_eq v ε i) = fun v ε i ↦ (1 / 2) *
        (((v 0 - u 0) * (v 0 - u 0) * M_eq v ε i + (v 1 - u 1) * (v 1 - u 1) * M_eq v ε i) +
          (v 2 - u 2) * (v 2 - u 2) * M_eq v ε i) by
      ext v ε i; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; ring]
    exact (((hint_cov 0 0).add (hint_cov 1 1)).add (hint_cov 2 2)).const_mul (1 / 2)
  have hint_rot : HasKineticIntegrals (fun v ε i ↦ ε * M_eq v ε i) := by
    rw [show (fun v ε i ↦ ε * M_eq v ε i) = fun v ε i ↦ esbgkGaussianTr ρ u Θ v *
        (ε * esbgkGaussianRot δ R Teq ε) * esbgkGaussianVib T₀ Teq i by
      ext v ε i; rw [hM_eq]; ring]
    exact (hasKineticIntegrals_prod htr0 hrot1 hvib0).1
  have hint_vib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * M_eq v ε i) := by
    rw [show (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * M_eq v ε i) = fun v ε (i : ℕ) ↦ (R * T₀) *
        (esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Teq ε *
          ((i : ℝ) * esbgkGaussianVib T₀ Teq i)) by
      ext v ε i; rw [hM_eq]; ring]
    exact (hasKineticIntegrals_prod htr0 hrot0 hvib1).1.const_mul (R * T₀)
  have hint_en : HasKineticIntegrals
      (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * M_eq v ε i) := by
    have hv_cent : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ (v a - u a) * M_eq v ε i) :=
      fun a ↦ by
        rw [show (fun v ε i ↦ (v a - u a) * M_eq v ε i) =
            fun v ε i ↦ v a * M_eq v ε i - u a * M_eq v ε i by ext v ε i; ring]
        exact (hint_va a).sub (hint_M.const_mul (u a))
    rw [show (fun v ε (i : ℕ) ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * M_eq v ε i) =
        fun v ε (i : ℕ) ↦ (1 / 2) * ‖v - u‖ ^ 2 * M_eq v ε i + ((1 / 2) * ‖u‖ ^ 2) * M_eq v ε i +
          (u 0 * ((v 0 - u 0) * M_eq v ε i) + u 1 * ((v 1 - u 1) * M_eq v ε i) +
            u 2 * ((v 2 - u 2) * M_eq v ε i)) + ε * M_eq v ε i +
          (i : ℝ) * R * T₀ * M_eq v ε i by
      ext v ε i
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; ring]
    exact ((((hint_tr.add (hint_M.const_mul _)).add
      (((hv_cent 0).const_mul _ |>.add ((hv_cent 1).const_mul _)).add
        ((hv_cent 2).const_mul _))).add hint_rot).add hint_vib)
  have hint_q : ∀ b : Fin 3, HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * (v b - u b) * M_eq v ε i) := fun b ↦ by
    have hvb : Integrable (fun v ↦ (v b - u b) * esbgkGaussianTr ρ u Θ v) := by
      rw [show (fun v ↦ (v b - u b) * esbgkGaussianTr ρ u Θ v) =
          fun v ↦ v b * esbgkGaussianTr ρ u Θ v - u b * esbgkGaussianTr ρ u Θ v by ext v; ring]
      exact (htr_va b).sub (htr0.const_mul (u b))
    have h1 : HasKineticIntegrals
        (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * (v b - u b) * M_eq v ε i) := by
      rw [show (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * (v b - u b) * M_eq v ε i) = fun v ε i ↦
          (1 / 2) * ((‖v - u‖ ^ 2 * (v b - u b) * esbgkGaussianTr ρ u Θ v) *
            esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i) by
        ext v ε i; rw [hM_eq]; ring]
      exact (hasKineticIntegrals_prod (htr_cub b) hrot0 hvib0).1.const_mul (1 / 2)
    have h2 : HasKineticIntegrals (fun v ε i ↦ ε * (v b - u b) * M_eq v ε i) := by
      rw [show (fun v ε i ↦ ε * (v b - u b) * M_eq v ε i) = fun v ε i ↦
          ((v b - u b) * esbgkGaussianTr ρ u Θ v) * (ε * esbgkGaussianRot δ R Teq ε) *
            esbgkGaussianVib T₀ Teq i by
        ext v ε i; rw [hM_eq]; ring]
      exact (hasKineticIntegrals_prod hvb hrot1 hvib0).1
    have h3 : HasKineticIntegrals
        (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * (v b - u b) * M_eq v ε i) :=
      by
        rw [show (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * (v b - u b) * M_eq v ε i) =
            fun v ε (i : ℕ) ↦ (R * T₀) * (((v b - u b) * esbgkGaussianTr ρ u Θ v) *
              esbgkGaussianRot δ R Teq ε * ((i : ℝ) * esbgkGaussianVib T₀ Teq i)) by
          ext v ε i; rw [hM_eq]; ring]
        exact (hasKineticIntegrals_prod hvb hrot0 hvib1).1.const_mul (R * T₀)
    rw [show (fun v ε (i : ℕ) ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * (v b - u b) *
          M_eq v ε i) = fun v ε (i : ℕ) ↦ (1 / 2) * ‖v - u‖ ^ 2 * (v b - u b) * M_eq v ε i +
          ε * (v b - u b) * M_eq v ε i + (i : ℝ) * R * T₀ * (v b - u b) * M_eq v ε i by
      ext v ε i; ring]
    exact (h1.add h2).add h3
  have hρ_eq : massDensity M_eq = ρ := by
    rw [massDensity_apply, hM_eq, (hasKineticIntegrals_prod htr0 hrot0 hvib0).2,
      integral_esbgkGaussianTr ρ u hΘ,
      integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
      tsum_esbgkGaussianVib (by norm_num) (by norm_num)]; ring
  have hu_eq : bulkVelocity M_eq = u := by
    ext a
    rw [bulkVelocity_apply, hρ_eq, momentumDensity_apply,
      show (fun v ε i ↦ v a * M_eq v ε i) = fun v ε i ↦ (v a * esbgkGaussianTr ρ u Θ v) *
        esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i by ext v ε i; rw [hM_eq]; ring,
      (hasKineticIntegrals_prod (htr_va a) hrot0 hvib0).2, integral_coord_esbgkGaussianTr ρ u hΘ a,
      integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
      tsum_esbgkGaussianVib (by norm_num) (by norm_num)]
    dsimp [ρ]; ring
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : Vec3 ↦ w 0) h; simp [u] at h0
  have hΘ_eq : tempTensor M_eq = Θ := by
    ext a b
    rw [tempTensor_apply, hρ_eq, pressureTensor_apply, hu_eq,
      show (fun v ε i ↦ (v a - u a) * (v b - u b) * M_eq v ε i) = fun v ε i ↦
        ((v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Θ v) *
          esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i by ext v ε i; rw [hM_eq]; ring,
      (hasKineticIntegrals_prod (htr_cov a b) hrot0 hvib0).2,
      integral_outer_esbgkGaussianTr ρ u hΘ a b,
      integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
      tsum_esbgkGaussianVib (by norm_num) (by norm_num)]
    dsimp [ρ]; ring
  have hTtr_eq : trTemp R M_eq = Teq := by
    rw [trTemp_apply, specificTrEnergy_apply, hρ_eq, hu_eq,
      show (fun v ε i ↦ (1 / 2) * ‖v - u‖ ^ 2 * M_eq v ε i) = fun v ε i ↦
        ((1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u Θ v) *
          esbgkGaussianRot δ R Teq ε * esbgkGaussianVib T₀ Teq i by ext v ε i; rw [hM_eq]; ring]
    have htr_ke : Integrable (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u Θ v) := by
      rw [show (fun v : Vec3 ↦ (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u Θ v) = fun v ↦ (1 / 2) *
          (((v 0 - u 0) * (v 0 - u 0) * esbgkGaussianTr ρ u Θ v +
            (v 1 - u 1) * (v 1 - u 1) * esbgkGaussianTr ρ u Θ v) +
            (v 2 - u 2) * (v 2 - u 2) * esbgkGaussianTr ρ u Θ v) by
        ext v; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply]; ring]
      exact (((htr_cov 0 0).add (htr_cov 1 1)).add (htr_cov 2 2)).const_mul (1 / 2)
    rw [(hasKineticIntegrals_prod htr_ke hrot0 hvib0).2,
      integral_kineticEnergy_esbgkGaussianTr ρ u hΘ,
      integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
      tsum_esbgkGaussianVib (by norm_num) (by norm_num),
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, eTrInv_apply]
    dsimp [ρ, R, Teq]; norm_num
  have hTrot_eq : rotTemp δ R M_eq = Teq := by
    rw [rotTemp_apply, specificRotEnergy_apply, hρ_eq,
      show (fun v ε i ↦ ε * M_eq v ε i) = fun v ε i ↦ esbgkGaussianTr ρ u Θ v *
        (ε * esbgkGaussianRot δ R Teq ε) * esbgkGaussianVib T₀ Teq i by ext v ε i; rw [hM_eq]; ring,
      (hasKineticIntegrals_prod htr0 hrot1 hvib0).2, integral_esbgkGaussianTr ρ u hΘ,
      integral_energy_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num),
      tsum_esbgkGaussianVib (by norm_num) (by norm_num), mul_one,
      inv_mul_cancel_left₀ (by dsimp [ρ]; norm_num), eRotInv_eRot (by norm_num) (by norm_num)]
  have hEvib_eq : specificVibEnergy R T₀ M_eq = eVib R T₀ Teq := by
    rw [specificVibEnergy_apply, hρ_eq,
      show (fun v ε (i : ℕ) ↦ (i : ℝ) * R * T₀ * M_eq v ε i) = fun v ε (i : ℕ) ↦ (R * T₀) *
        (esbgkGaussianTr ρ u Θ v * esbgkGaussianRot δ R Teq ε *
          ((i : ℝ) * esbgkGaussianVib T₀ Teq i)) by ext v ε i; rw [hM_eq]; ring,
      kineticIntegral_const_mul, (hasKineticIntegrals_prod htr0 hrot0 hvib1).2,
      integral_esbgkGaussianTr ρ u hΘ,
      integral_esbgkGaussianRot (by norm_num) (by norm_num) (by norm_num), mul_one]
    have hts := tsum_energy_esbgkGaussianVib (R := R) (T₀ := T₀) (T := Teq)
      (by norm_num) (by norm_num)
    rw [show ρ⁻¹ * (R * T₀ * (ρ * ∑' i : ℕ, (i : ℝ) * esbgkGaussianVib T₀ Teq i)) =
        (R * T₀) * ∑' i : ℕ, (i : ℝ) * esbgkGaussianVib T₀ Teq i by
      dsimp [ρ]; simp only [inv_one, one_mul], ← tsum_mul_left]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hts
  have hTvib_eq : vibTemp R T₀ M_eq = Teq := by
    rw [vibTemp_apply, hEvib_eq, eVibInv_eVib (by norm_num) (by norm_num) (by norm_num)]
  have hEint_eq : specificInternalEnergy R T₀ M_eq = eTot δ R T₀ Teq := by
    have hEtr : specificTrEnergy M_eq = eTr R Teq := by
      have h := congrArg (eTr R) hTtr_eq
      rwa [trTemp_apply, eTr_eTrInv (by dsimp [R]; norm_num)] at h
    have hErot : specificRotEnergy M_eq = eRot δ R Teq := by
      have h := congrArg (eRot δ R) hTrot_eq
      rwa [rotTemp_apply, eRot_eRotInv (by dsimp [δ]; norm_num) (by dsimp [R]; norm_num)] at h
    rw [specificInternalEnergy_eq_add (by simpa [hu_eq] using hint_tr) hint_rot hint_vib,
      hEtr, hErot, hEvib_eq, eTot_apply]
  have hTeq_eq : eqTemp δ R T₀ M_eq = Teq := by
    rw [eqTemp_apply, hEint_eq,
      eTotInv_eTot (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have htarget_eq : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc M_eq = M_eq :=
    esbgkTarget_localMaxwellian u (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Pr τ Zrot Zvib τc
  have hMfield_eq : ∀ Kn, localMaxwellianField δ R T₀ (f Kn) = f Kn := fun Kn ↦ by
    ext s y v ε i; dsimp only [f]
    rw [localMaxwellianField_apply, hρ_eq, hu_eq, hTeq_eq]
  have hTrotRel_eq : relaxationTempRot δ R τ Zrot τc Teq Teq = Teq := by
    rw [relaxationTempRot_apply, relaxationEnergyRot_apply, sub_self, mul_zero, add_zero,
      eRotInv_eRot (by norm_num) (by norm_num)]
  have hEvibRel_eq : relaxationEnergyVib R T₀ τ Zvib τc Teq Teq = eVib R T₀ Teq := by
    rw [relaxationEnergyVib_apply, sub_self, mul_zero, add_zero]
  have hTtrRel_eq : relaxationTempTr δ R T₀ τ Zrot Zvib τc Teq Teq Teq = Teq := by
    rw [relaxationTempTr_apply, relaxationEnergyTr_apply, sub_self, mul_zero, sub_self, mul_zero,
      sub_zero, sub_zero, eTrInv_eTr (by dsimp [R]; norm_num)]
  have hPi_eq : relaxationTensorPi R Pr Teq Teq Θ = Θ := by
    rw [relaxationTensorPi_apply, sub_self, smul_zero, add_zero]
  have htrOp0 : ∀ Kn s y v ε i, kineticTransportOp (f Kn) s y v ε i = 0 := fun Kn s y v ε i ↦ by
    rw [kineticTransportOp_apply]
    simp [f, deriv_const, fderiv_const_apply]
  have htrRot0 : ∀ Kn s y, transportRotMoment (f Kn) s y = 0 := fun Kn s y ↦ by
    rw [transportRotMoment_apply]; simp_rw [htrOp0, mul_zero]; exact kineticIntegral_zero_fn
  have htrVib0 : ∀ Kn s y, transportVibMoment R T₀ (f Kn) s y = 0 := fun Kn s y ↦ by
    rw [transportVibMoment_apply]; simp_rw [htrOp0, mul_zero]; exact kineticIntegral_zero_fn
  have htrStress0 : ∀ Kn s y a b, transportStressMoment (f Kn) s y a b = 0 := fun Kn s y a b ↦ by
    rw [transportStressMoment_apply]; simp_rw [htrOp0, mul_zero]; exact kineticIntegral_zero_fn
  have htrHeat0 : ∀ Kn s y a, transportHeatMoment R T₀ (f Kn) s y a = 0 := fun Kn s y a ↦ by
    rw [transportHeatMoment_apply]; simp_rw [htrOp0, mul_zero]; exact kineticIntegral_zero_fn
  have hO_zero_one : (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_zero _ _
  have hO_zero_id : (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝[≠] (0 : ℝ)] (id : ℝ → ℝ) :=
    Asymptotics.isBigO_zero _ _
  have hhydro : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x := by
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, 1, 1, 1, 1, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num,
        Eventually.of_forall fun _ ↦ ?_⟩
      dsimp only [f]
      have hu_norm : ‖u‖ ≤ 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [u]
        nlinarith [norm_nonneg u]
      rw [hρ_eq, hTtr_eq, hTrot_eq, hTvib_eq, hTeq_eq, hu_eq]
      exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩,
        ⟨le_rfl, le_rfl⟩, hu_norm⟩
    · exact Eventually.of_forall fun Kn ↦ Eventually.of_forall fun y v ε i ↦ by
        rw [nonDimEsbgkEquation_iff]
        have hdt : deriv (fun s ↦ f Kn s y v ε i) t = 0 := deriv_const t (M_eq v ε i)
        have hdx : fderiv ℝ (fun z ↦ f Kn t z v ε i) y = 0 := fderiv_const_apply (M_eq v ε i)
        have hT : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc (f Kn t y) v ε i - f Kn t y v ε i = 0 := by
          change esbgkTarget δ R T₀ Pr τ Zrot Zvib τc M_eq v ε i - M_eq v ε i = 0
          rw [htarget_eq, sub_self]
        rw [hdt, hdx, hT]; simp
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]
        rw [hρ_eq, hTtr_eq, hTrot_eq, hEvib_eq, hTvib_eq, hΘ_eq, hTrotRel_eq, hEvibRel_eq,
          hTtrRel_eq, hPi_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, eVib_pos (by norm_num) (by norm_num)
          (by norm_num), by norm_num, eVib_pos (by norm_num) (by norm_num) (by norm_num), hΘ⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]; rw [hu_eq]
        exact ⟨hint_M, hint_va, hint_tr, hint_rot, hint_vib, hint_en, hint_cov, hint_q⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]; rw [htarget_eq, hu_eq]
        exact ⟨hint_rot, hint_vib, hint_cov, hint_q⟩
    · exact Eventually.of_forall fun Kn ↦ by
        simp only [htrRot0, htrVib0, htrStress0, htrHeat0]
        dsimp only [f]
        exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
          differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
          fun _ _ ↦ differentiableAt_const _, differentiableAt_const _,
          fun _ ↦ differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
          fun _ _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _⟩
    · exact Eventually.of_forall fun Kn ↦ by
        refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_,
          fun _ ↦ ?_, fun _ _ ↦ ?_, ?_, fun _ ↦ ?_⟩ <;>
          simp [f, deriv_const, fderiv_const_apply, hasKineticIntegrals_zero]
    · refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        · dsimp only [f]; simp only [fderiv_const_apply, zero_apply]
          exact hO_zero_one
    · refine ⟨?_, ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_,
        fun _ _ ↦ ?_⟩ <;>
        · simp only [htrRot0, htrVib0, htrStress0, htrHeat0, fderiv_const_apply, zero_apply]
          exact hO_zero_one
  have hresM0 : ∀ Kn y, eulerResMass (f Kn) t y = 0 := fun Kn y ↦ by
    rw [eulerResMass_apply]; dsimp only [f]
    have hgrad : spatialGrad (fun _ : Vec3 ↦ massDensity M_eq) y = 0 := by
      ext a; rw [spatialGrad_apply, fderiv_const_apply]; rfl
    rw [deriv_const, hgrad, inner_zero_left, spatialDiv_apply]
    simp [fderiv_const_apply]
  have hresMom0 : ∀ Kn y a, eulerResMom δ R T₀ (f Kn) t y a = 0 := fun Kn y a ↦ by
    rw [eulerResMom_apply]; dsimp only [f]
    simp [deriv_const, velGrad_apply, matrixMulVec_apply, spatialGrad_apply, fderiv_const_apply]
  have hresT0 : ∀ Kn y, eulerResTemp δ R T₀ (f Kn) t y = 0 := fun Kn y ↦ by
    rw [eulerResTemp_apply]; dsimp only [f]
    have hgrad : spatialGrad (fun _ : Vec3 ↦ eqTemp δ R T₀ M_eq) y = 0 := by
      ext a; rw [spatialGrad_apply, fderiv_const_apply]; rfl
    rw [deriv_const, hgrad, inner_zero_left, spatialDiv_apply]
    simp [fderiv_const_apply]
  have hns : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x := by
    refine ⟨hhydro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]
        exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]
        exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [f]; rw [hu_eq, hEint_eq]
        have hint_int : HasKineticIntegrals
            (fun v ε i ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * M_eq v ε i) := by
          rw [show (fun v ε (i : ℕ) ↦ ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
              M_eq v ε i) = fun v ε (i : ℕ) ↦ (1 / 2) * ‖v - u‖ ^ 2 * M_eq v ε i +
              ε * M_eq v ε i + (i : ℝ) * R * T₀ * M_eq v ε i by ext v ε i; ring]
          exact (hint_tr.add hint_rot).add hint_vib
        exact ⟨hint_M, hint_va, hint_int,
          eTot_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact Eventually.of_forall fun Kn ↦ Eventually.of_forall fun y ↦ hresM0 Kn y
    · exact Eventually.of_forall fun Kn ↦ by
        simp only [hresMom0, hresT0]
        exact ⟨fun _ ↦ differentiableAt_const _, differentiableAt_const _⟩
    · refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        · simp only [hresMom0, hresT0, fderiv_const_apply, zero_apply]
          exact hO_zero_id
    · exact Eventually.of_forall fun _ ↦ by
        dsimp only [f]
        simp only [velGrad_apply, spatialGrad_apply, fderiv_const_apply, zero_apply]
        exact ⟨fun _ _ ↦ differentiableAt_const _, fun _ ↦ differentiableAt_const _⟩
    · refine ⟨fun _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
        · dsimp only [f]
          simp only [velGrad_apply, spatialGrad_apply, fderiv_const_apply, zero_apply]
          exact hO_zero_one
    · refine ⟨?_, ?_, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;>
        · simp only [hMfield_eq, sub_self]
          exact hO_zero_id
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
        · simp only [hMfield_eq, sub_self, fderiv_const_apply, zero_apply]
          exact hO_zero_id
  have hrem_pt : ∀ v ε i, (fun Kn ↦ kineticTransportOp (f Kn) t x v ε i -
      kineticTransportOp (localMaxwellianField δ R T₀ (f Kn)) t x v ε i) =O[𝓝[≠] (0 : ℝ)] id :=
    fun v ε i ↦ by
      simp only [hMfield_eq, sub_self]
      exact hO_zero_id
  exact ⟨δ, R, T₀, Pr, τ, Zrot, Zvib, τc, f, t, x,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by dsimp only [f]; rw [hu_eq]; exact hu_ne, hhydro, hns, hrem_pt⟩

/-- Non-degeneracy witness for the Navier–Stokes transport coefficients and constitutive fluxes:
for nitrogen parameters (`δ = 2`, `Pr = 3/4`, `Z_{rot} = 5`, `Z_{vib} = 10`, `τ = τ_c = R = p = 1`,
`T_{eq} = 1`, `T₀ = 1000`), `shearViscosity`, `thermalConductivity`, and `volumeViscosity` are
strictly positive, and `navierStokesViscousStress` and `navierStokesHeatFlux` are nonzero on
explicit shear velocity and linear temperature gradients. -/
theorem transport_coefficients_nondegenerate_witness :
    ∃ (δ R T₀ p Teq τ Zrot Zvib τc Pr : ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ 2 ∧ 0 < R ∧ 0 < T₀ ∧ 0 < p ∧ 0 < Teq ∧ (2 / 3 < Pr ∧ Pr ≤ 1) ∧
      0 < τ ∧ 0 < Zrot ∧ 0 < Zvib ∧ 0 < τc ∧
      0 < shearViscosity τ p Pr ∧
      0 < thermalConductivity δ R T₀ (shearViscosity τ p Pr) Pr Teq ∧
      0 < volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq ∧
      navierStokesViscousStress (shearViscosity τ p Pr)
        (volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq) u x ≠ 0 ∧
      navierStokesHeatFlux (thermalConductivity δ R T₀ (shearViscosity τ p Pr) Pr Teq) T x ≠ 0 := by
  let δ : ℝ := 2; let R : ℝ := 1; let T₀ : ℝ := 1000; let p : ℝ := 1; let Teq : ℝ := 1
  let τ : ℝ := 1; let Zrot : ℝ := 5; let Zvib : ℝ := 10; let τc : ℝ := 1; let Pr : ℝ := 3 / 4
  let u : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![y 1, 0, 0]
  let T : Vec3 → ℝ := fun y ↦ 1 + y 0
  let x : Vec3 := 0
  have hμ : 0 < shearViscosity τ p Pr := by
    rw [shearViscosity_apply]; dsimp [τ, p, Pr]; norm_num
  have hcvVib : 0 < cvVib R T₀ Teq := cvVib_pos (by norm_num) (by norm_num) (by norm_num)
  have hcvTot : 0 < cvTot δ R T₀ Teq := by
    rw [cvTot_apply, cvTr_apply, cvRot_apply]; dsimp [δ, R]; linarith
  have hκ : 0 < thermalConductivity δ R T₀ (shearViscosity τ p Pr) Pr Teq := by
    rw [thermalConductivity_apply, cpTot_apply]
    have hPr : (0 : ℝ) < Pr := by dsimp [Pr]; norm_num
    have hR : (0 : ℝ) < R := by dsimp [R]; norm_num
    exact div_pos (mul_pos hμ (add_pos hcvTot hR)) hPr
  have hζ : 0 < volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq := by
    rw [volumeViscosity_apply, cvRot_apply]
    have hcv2 : 0 < (cvTot δ R T₀ Teq) ^ 2 := sq_pos_of_pos hcvTot
    have hpR : 0 < p * R := by dsimp [p, R]; norm_num
    have hrot : 0 < Zrot * τc * (δ / 2 * R / (cvTot δ R T₀ Teq) ^ 2) :=
      mul_pos (by dsimp [Zrot, τc]; norm_num) (div_pos (by dsimp [δ, R]; norm_num) hcv2)
    have hvib : 0 < Zvib * τc * (cvVib R T₀ Teq / (cvTot δ R T₀ Teq) ^ 2) :=
      mul_pos (by dsimp [Zvib, τc]; norm_num) (div_pos hcvVib hcv2)
    exact mul_pos hpR (add_pos hrot hvib)
  have hσ_ne : navierStokesViscousStress (shearViscosity τ p Pr)
      (volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq) u x ≠ 0 := by
    intro h
    have h01 := congr_arg (fun M : Mat3 ↦ M 0 1) h
    rw [navierStokesViscousStress_apply, Matrix.zero_apply] at h01
    have hvg01 : velGrad u x 0 1 = 1 := by
      rw [velGrad_apply]
      have hfun : (fun y : Vec3 ↦ u y 0) = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) := by
        ext y; simp [u]
      rw [hfun, ContinuousLinearMap.fderiv]; simp
    have hvg10 : velGrad u x 1 0 = 0 := by
      rw [velGrad_apply]
      have hfun : (fun y : Vec3 ↦ u y 1) = fun _ ↦ (0 : ℝ) := by ext y; simp [u]
      rw [hfun, fderiv_const_apply]; rfl
    have hone01 : (1 : Mat3) 0 1 = 0 := by simp
    rw [hvg01, hvg10, hone01] at h01
    linarith
  have hq_ne : navierStokesHeatFlux
      (thermalConductivity δ R T₀ (shearViscosity τ p Pr) Pr Teq) T x ≠ 0 := by
    intro h
    have h0 := congr_arg (fun w : Vec3 ↦ w 0) h
    rw [navierStokesHeatFlux_apply, PiLp.zero_apply, spatialGrad_apply] at h0
    have hg0 : fderiv ℝ T x (EuclideanSpace.single 0 1) = 1 := by
      have hfun : T = fun y : Vec3 ↦ (1 : ℝ) + EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y := by
        ext y; simp [T]
      rw [hfun, fderiv_fun_add (differentiableAt_const (1 : ℝ))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt,
        fderiv_const_apply, ContinuousLinearMap.fderiv]
      simp
    rw [hg0] at h0
    linarith
  exact ⟨δ, R, T₀, p, Teq, τ, Zrot, Zvib, τc, Pr, u, T, x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    hμ, hκ, hζ, hσ_ne, hq_ne⟩

end Papers.arxiv_2202_10906
