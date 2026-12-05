module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.BirmanSchwinger

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Konno–Kuroda Resolvent Factorization and `A_ε^(λ), C_ε^(λ)` Hilbert–Schmidt Limits

Formalization of Propositions 3.2, 3.3, and Remark
3.4 of Section 3 of `arXiv:2209.07207` (`v1`) under standard
Lean axioms:

* Compact Fredholm invertibility helper `isUnit_one_add_of_isCompactOperator` and open-unit
  stability `eventually_isUnit_of_tendsto`.
* Hilbert–Schmidt factors `A_ε^(λ), C_ε^(λ)` and rank-one limits `A^(λ), C^(λ)` (`opAeps`,
  `opCeps`, `opAlim`, `opClim`), Proposition 3.3 (`tendsto_hilbertSchmidtNorm_opAeps`,
  `tendsto_hilbertSchmidtNorm_opCeps`), and Remark 3.4 (`adjoint_opAeps_and_opAlim_of_ae_nonneg`).
* Scaled Birman–Schwinger inverse factor `F_ε^(λ)` (`opFeps`, `opFeps_eq_scaled_inverse`), spectral
  invertibility equivalence `konnoKuroda_iff_and_resolvent_eq`, and Proposition 3.2 (`prop_AFC`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: Compact Fredholm helper, `A_ε^(λ)` and `C_ε^(λ)`, and Proposition 3.3 -/

/-- Compact Fredholm alternative for `1 + K` on `L²(ℝ³)`: if `K` is compact and `ker(1 + K) = {0}`,
then `1 + K` is an invertible bounded operator (`IsUnit (1 + K)`). -/
theorem isUnit_one_add_of_isCompactOperator {K : L2R3 →L[ℂ] L2R3} (hK : IsCompactOperator K)
    (hinj : ∀ φ : L2R3, φ + K φ = 0 → φ = 0) : IsUnit (1 + K) := by
  rcases hK.hasEigenvalue_or_mem_resolventSet (μ := (-1 : ℂ)) (by norm_num) with heig | hres
  · rw [Module.End.hasEigenvalue_iff] at heig
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff] at hφ_mem
    have h0 : φ + K φ = 0 := by
      have h1 : K φ = -φ := by simpa using hφ_mem
      rw [h1, add_neg_cancel]
    exact False.elim (hφ_ne (hinj φ h0))
  · rw [spectrum.mem_resolventSet_iff] at hres
    have heq : algebraMap ℂ (L2R3 →L[ℂ] L2R3) (-1) - K = -(1 + K) := by
      rw [map_neg, map_one]; abel
    rwa [heq, IsUnit.neg_iff] at hres

theorem eventually_isUnit_of_tendsto {α : Type*} {l : Filter α}
    {T : α → L2R3 →L[ℂ] L2R3} {T₀ : L2R3 →L[ℂ] L2R3} (hT₀ : IsUnit T₀)
    (h : Tendsto T l (𝓝 T₀)) : ∀ᶠ i in l, IsUnit (T i) := by
  obtain ⟨u, rfl⟩ := hT₀
  set uinv : L2R3 →L[ℂ] L2R3 := ↑u⁻¹
  have hlim : Tendsto (fun i ↦ (1 : L2R3 →L[ℂ] L2R3) - uinv * T i) l (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := uinv)).mul h
    have h2 : uinv * (u : L2R3 →L[ℂ] L2R3) = 1 := u.inv_mul
    have h3 := (tendsto_const_nhds (x := (1 : L2R3 →L[ℂ] L2R3))).sub h1
    simpa only [h2, sub_self] using h3
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
    (gt_mem_nhds one_pos)] with i hi
  rw [sub_zero] at hi
  have hu1 : IsUnit (uinv * T i) := by
    have heq : uinv * T i = 1 - (1 - uinv * T i) := by abel
    rw [heq]; exact isUnit_one_sub_of_norm_lt_one hi
  have hmul : (u : L2R3 →L[ℂ] L2R3) * (uinv * T i) = T i := by
    rw [← mul_assoc, show (u : L2R3 →L[ℂ] L2R3) * uinv = 1 from u.mul_inv, one_mul]
  rw [← hmul]; exact u.isUnit.mul hu1

/-- Integral kernel `G_λ(x - ε y) √|V(y)|` of `A_ε^(λ)`. -/
def opAepsKernel (V : R3 → ℝ) (lam ε : ℝ) (x y : R3) : ℂ :=
  ((greenKernel lam (x - ε • y) * potSqrt V y : ℝ) : ℂ)

/-- Integral kernel `sign(V(x)) √|V(x)| G_λ(ε x - y)` of `C_ε^(λ)`. -/
def opCepsKernel (V : R3 → ℝ) (lam ε : ℝ) (x y : R3) : ℂ :=
  ((potSignedSqrt V x * greenKernel lam (ε • x - y) : ℝ) : ℂ)

private theorem integrable_greenKernel_sq {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun z : R3 ↦ greenKernel lam z ^ 2) MeasureTheory.volume ∧
      (∫ z : R3, greenKernel lam z ^ 2) = 1 / (8 * Real.pi * Real.sqrt lam) := by
  refine ⟨((memLp_greenKernel_two hlam).integrable_norm_rpow two_ne_zero
    ENNReal.ofNat_ne_top).congr (ae_of_all _ fun _ ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]), ?_⟩
  have hto : (Lp.memLp (greenKernelL2 lam hlam)).toLp _ = greenKernelL2 lam hlam :=
    Lp.ext (Lp.memLp _).coeFn_toLp
  rw [← norm_greenKernelL2_sq hlam, ← hto, MeasureTheory.MemLp.norm_toLp_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_greenKernelL2 lam hlam] with z hz
  rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem memLp_uncurry_opAepsKernel {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    MemLp (Function.uncurry (opAepsKernel V lam ε)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  obtain ⟨hg2, -⟩ := integrable_greenKernel_sq hlam
  have hm1 : Measurable (fun p : R3 × R3 ↦ greenKernel lam (p.1 - ε • p.2)) := by
    simp only [greenKernel_apply]; fun_prop
  have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hV_int.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable (Function.uncurry (opAepsKernel V lam ε))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.aestronglyMeasurable.mul hm2)
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨(Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun p : R3 × R3 ↦ ‖‖Function.uncurry (opAepsKernel V lam ε) p‖ ^
        (2 : ℝ≥0∞).toReal‖ₑ) =
      fun p : R3 × R3 ↦ ENNReal.ofReal (greenKernel lam (p.1 - ε • p.2) ^ 2 * |V p.2|) := by
    ext p; dsimp only [Function.uncurry, opAepsKernel]
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq]
  have hm_abs : AEMeasurable (fun p : R3 × R3 ↦ |V p.2|)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hV_int.aestronglyMeasurable.norm.aemeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  rw [heq, MeasureTheory.lintegral_prod_symm
    (fun p : R3 × R3 ↦ ENNReal.ofReal (greenKernel lam (p.1 - ε • p.2) ^ 2 * |V p.2|))
    (ENNReal.measurable_ofReal.comp_aemeasurable ((hm1.pow_const 2).aemeasurable.mul hm_abs))]
  have hconst (y : R3) :
      (∫⁻ x : R3, ENNReal.ofReal (greenKernel lam (x - ε • y) ^ 2 * |V y|)) =
        ENNReal.ofReal ((∫ z : R3, greenKernel lam z ^ 2) * |V y|) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hg2.comp_sub_right (ε • y)).mul_const |V y|)
      (ae_of_all _ fun _ ↦ by positivity), integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun z : R3 ↦ greenKernel lam z ^ 2) (ε • y)]
  simp_rw [hconst]
  rw [← ofReal_integral_eq_lintegral_ofReal (hV_int.abs.const_mul _)
    (ae_of_all _ fun _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (abs_nonneg _))]
  exact ENNReal.ofReal_lt_top

theorem memLp_uncurry_opCepsKernel {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    MemLp (Function.uncurry (opCepsKernel V lam ε)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSignedSqrt V p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSignedSqrt hV_int.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hm2 : Measurable (fun p : R3 × R3 ↦ greenKernel lam (ε • p.1 - p.2)) := by
    simp only [greenKernel_apply]; fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (opCepsKernel V lam ε))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.mul hm2.aestronglyMeasurable)
  refine ((memLp_uncurry_opAepsKernel hV_int hlam ε).comp_measurePreserving
    (MeasureTheory.Measure.measurePreserving_swap
      (μ := (MeasureTheory.volume : MeasureTheory.Measure R3))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure R3)))).mono hm (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, Function.comp_apply, Prod.swap]
  have hgn : greenKernel lam (ε • p.1 - p.2) = greenKernel lam (p.2 - ε • p.1) := by
    simpa only [neg_sub] using (greenKernel_neg lam (ε • p.1 - p.2)).symm
  exact (by dsimp only [opCepsKernel, opAepsKernel]
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_mul, abs_potSignedSqrt, abs_of_nonneg (potSqrt_nonneg V p.1), hgn,
              mul_comm] :
      ‖opCepsKernel V lam ε p.1 p.2‖ = ‖opAepsKernel V lam ε p.2 p.1‖).le

/-- Hilbert–Schmidt operator `A_ε^(λ)` on `L²(ℝ³)`. -/
@[expose] def opAeps (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_uncurry_opAepsKernel hV_int hlam ε)

/-- Hilbert–Schmidt operator `C_ε^(λ)` on `L²(ℝ³)`. -/
@[expose] def opCeps (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_uncurry_opCepsKernel hV_int hlam ε)

/-- Limiting rank-one operator `A^(λ) = |G_λ⟩⟨√|V||`. -/
@[expose] def opAlim (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] L2R3 :=
  ketBra (greenKernelL2 lam hlam) (potSqrtL2 V hV_int)

theorem opAlim_def (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) :
    opAlim V hV_int lam hlam = ketBra (greenKernelL2 lam hlam) (potSqrtL2 V hV_int) :=
  rfl

/-- Limiting rank-one operator `C^(λ) = |sign(V)√|V||⟨G_λ|`. -/
@[expose] def opClim (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] L2R3 :=
  ketBra (potSignedSqrtL2 V hV_int) (greenKernelL2 lam hlam)

theorem opClim_def (V : R3 → ℝ) (hV_int : Integrable V MeasureTheory.volume)
    (lam : ℝ) (hlam : 0 < lam) :
    opClim V hV_int lam hlam = ketBra (potSignedSqrtL2 V hV_int) (greenKernelL2 lam hlam) :=
  rfl

theorem isHilbertSchmidt_opAeps {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) : (opAeps V hV_int lam hlam ε).IsHilbertSchmidt :=
  MeasureTheory.Lp.isHilbertSchmidt_hilbertSchmidtIntegralOfKernel _

theorem isHilbertSchmidt_opCeps {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) : (opCeps V hV_int lam hlam ε).IsHilbertSchmidt :=
  MeasureTheory.Lp.isHilbertSchmidt_hilbertSchmidtIntegralOfKernel _

theorem hilbertSchmidtNorm_opAeps_sq {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    (opAeps V hV_int lam hlam ε).hilbertSchmidtNorm ^ 2 =
      (∫ y : R3, |V y|) / (8 * Real.pi * Real.sqrt lam) := by
  obtain ⟨_, hg_val⟩ := integrable_greenKernel_sq hlam
  rw [opAeps, MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hint_p : Integrable (fun p : R3 × R3 ↦ ‖opAepsKernel V lam ε p.1 p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((memLp_uncurry_opAepsKernel hV_int hlam ε).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
  rw [MeasureTheory.integral_prod_symm _ hint_p]
  have hinner (y : R3) : (∫ x : R3, ‖opAepsKernel V lam ε x y‖ ^ 2) =
      |V y| * (1 / (8 * Real.pi * Real.sqrt lam)) := by
    have heq_x : (fun x : R3 ↦ ‖opAepsKernel V lam ε x y‖ ^ 2) =
        fun x : R3 ↦ greenKernel lam (x - ε • y) ^ 2 * |V y| := by
      ext x; dsimp only [opAepsKernel]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq]
    rw [heq_x, integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun z : R3 ↦ greenKernel lam z ^ 2) (ε • y),
      hg_val, mul_comm]
  simp_rw [hinner]; rw [integral_mul_const]; ring

theorem hilbertSchmidtNorm_opCeps_sq {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    (opCeps V hV_int lam hlam ε).hilbertSchmidtNorm ^ 2 =
      (∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt lam) := by
  obtain ⟨_, hg_val⟩ := integrable_greenKernel_sq hlam
  rw [opCeps, MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hint_p : Integrable (fun p : R3 × R3 ↦ ‖opCepsKernel V lam ε p.1 p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((memLp_uncurry_opCepsKernel hV_int hlam ε).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
  rw [MeasureTheory.integral_prod _ hint_p]
  have hinner (x : R3) : (∫ y : R3, ‖opCepsKernel V lam ε x y‖ ^ 2) =
      |V x| * (1 / (8 * Real.pi * Real.sqrt lam)) := by
    have heq_y : (fun y : R3 ↦ ‖opCepsKernel V lam ε x y‖ ^ 2) =
        fun y : R3 ↦ |V x| * greenKernel lam (ε • x - y) ^ 2 := by
      ext y; dsimp only [opCepsKernel]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, abs_potSignedSqrt, potSqrt_sq,
        sq_abs]
    rw [heq_y, integral_const_mul,
      MeasureTheory.integral_sub_left_eq_self (fun z : R3 ↦ greenKernel lam z ^ 2)
        MeasureTheory.volume (ε • x), hg_val]
  simp_rw [hinner]; rw [integral_mul_const]; ring

theorem opAeps_zero {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) :
    opAeps V hV_int lam hlam 0 = opAlim V hV_int lam hlam := by
  ext f : 1
  rw [opAeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
  refine MeasureTheory.Lp.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (memLp_uncurry_opAepsKernel hV_int hlam 0).coeFn_toLp,
    Lp.coeFn_smul ⟪potSqrtL2 V hV_int, f⟫_ℂ (greenKernelL2 lam hlam),
    coeFn_greenKernelL2 lam hlam] with x hkx hsm hgx
  rw [opAlim, ketBra_apply, hsm, Pi.smul_apply, hgx, inner_potSqrtL2_eq_integral hV_int f,
    smul_eq_mul, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (hkx.mono fun y hky ↦ ?_)
  dsimp only; rw [hky, Function.uncurry_apply_pair, opAepsKernel, zero_smul, sub_zero,
    Complex.ofReal_mul, mul_assoc]

theorem opCeps_zero {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) :
    opCeps V hV_int lam hlam 0 = opClim V hV_int lam hlam := by
  ext f : 1
  rw [opCeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
  refine MeasureTheory.Lp.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  have hg_in : ⟪greenKernelL2 lam hlam, f⟫_ℂ = ∫ y : R3, (greenKernel lam y : ℂ) * f y := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_greenKernelL2 lam hlam] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  filter_upwards [Measure.ae_ae_of_ae_prod (memLp_uncurry_opCepsKernel hV_int hlam 0).coeFn_toLp,
    Lp.coeFn_smul ⟪greenKernelL2 lam hlam, f⟫_ℂ (potSignedSqrtL2 V hV_int),
    coeFn_potSignedSqrtL2 V hV_int] with x hkx hsm hux
  rw [opClim, ketBra_apply, hsm, Pi.smul_apply, hux, hg_in, smul_eq_mul, mul_comm,
    ← integral_const_mul]
  refine integral_congr_ae (hkx.mono fun y hky ↦ ?_)
  dsimp only; rw [hky, Function.uncurry_apply_pair, opCepsKernel, zero_smul, zero_sub,
    greenKernel_neg, Complex.ofReal_mul, mul_assoc]

/-- **Proposition 3.3 — part 1**: `A_ε^(λ) → A^(λ)` in Hilbert–Schmidt
norm as `ε → 0+`. -/
theorem tendsto_hilbertSchmidtNorm_opAeps {V : R3 → ℝ}
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
      (opAeps V hV_int lam hlam ε - opAlim V hV_int lam hlam).hilbertSchmidtNorm)
      (𝓝[>] 0) (𝓝 0) := by
  rw [← opAeps_zero hV_int hlam]
  set G := greenKernelL2 lam hlam
  let innerSq (ε : ℝ) (y : R3) : ℝ :=
    ‖MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G - G‖ ^ 2
  have hinner_eq (ε : ℝ) (y : R3) :
      (∫ x : R3, ‖opAepsKernel V lam ε x y - opAepsKernel V lam 0 x y‖ ^ 2) =
        |V y| * innerSq ε y := by
    set T := MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G - G
    have hto : (Lp.memLp T).toLp T = T := Lp.ext (Lp.memLp T).coeFn_toLp
    have hnormT : innerSq ε y =
        ∫ x : R3, (greenKernel lam (x - ε • y) - greenKernel lam x) ^ 2 := by
      rw [show innerSq ε y = ‖T‖ ^ 2 from rfl, ← hto, MeasureTheory.MemLp.norm_toLp_sq]
      refine integral_congr_ae ?_
      have hmp := MeasureTheory.measurePreserving_add_right MeasureTheory.volume (-ε • y)
      filter_upwards [Lp.coeFn_sub
          (MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G) G,
        MeasureTheory.Measure.coeFn_translateLp (mu := MeasureTheory.volume) (-ε • y) G,
        hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_greenKernelL2 lam hlam),
        coeFn_greenKernelL2 lam hlam] with x hsub htr hg_sh hg
      change ‖T x‖ ^ 2 = _; dsimp only [T]
      simp only [Function.comp_apply] at htr hg_sh
      rw [hsub, Pi.sub_apply, htr, hg_sh, hg, sub_eq_add_neg x (ε • y), neg_smul,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpt (x : R3) : ‖opAepsKernel V lam ε x y - opAepsKernel V lam 0 x y‖ ^ 2 =
        |V y| * (greenKernel lam (x - ε • y) - greenKernel lam x) ^ 2 := by
      dsimp only [opAepsKernel]
      rw [zero_smul, sub_zero, ← Complex.ofReal_sub, ← sub_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq, mul_comm]
    simp_rw [hpt]; rw [integral_const_mul, hnormT]
  have hsq_eq (ε : ℝ) :
      (opAeps V hV_int lam hlam ε - opAeps V hV_int lam hlam 0).hilbertSchmidtNorm ^ 2 =
        ∫ y : R3, |V y| * innerSq ε y := by
    set mε := memLp_uncurry_opAepsKernel hV_int hlam ε
    set m0 := memLp_uncurry_opAepsKernel hV_int hlam 0
    let kSub (x y : R3) : ℂ := opAepsKernel V lam ε x y - opAepsKernel V lam 0 x y
    have mSub : MemLp (Function.uncurry kSub) 2 (MeasureTheory.volume.prod MeasureTheory.volume) :=
      mε.sub m0
    rw [opAeps, opAeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      ← MeasureTheory.Lp.hilbertSchmidtIntegralCLM_sub]
    have hsub_toLp : mε.toLp _ - m0.toLp _ = mSub.toLp (Function.uncurry kSub) :=
      Lp.ext (((Lp.coeFn_sub _ _).trans (mε.coeFn_toLp.sub m0.coeFn_toLp)).trans
        mSub.coeFn_toLp.symm)
    rw [hsub_toLp, ← MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hint_p : Integrable (fun p : R3 × R3 ↦ ‖kSub p.1 p.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (mSub.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hinner_eq ε y)
  have hcont_in (ε : ℝ) : Continuous (innerSq ε) := by
    have h1 := (MeasureTheory.Measure.continuous_translateLp
      (mu := (MeasureTheory.volume : MeasureTheory.Measure R3)) ENNReal.ofNat_ne_top G).comp
      (continuous_id.const_smul (-ε))
    exact ((h1.sub continuous_const).norm).pow 2
  have hlim_sq : Tendsto (fun ε : ℝ ↦ ∫ y : R3, |V y| * innerSq ε y) (𝓝 0) (𝓝 0) := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (y : R3) ↦ |V y| * innerSq ε y) (f := fun _ : R3 ↦ (0 : ℝ))
      (fun y : R3 ↦ 4 * ‖G‖ ^ 2 * |V y|)
      (Eventually.of_forall fun ε ↦
        hV_int.abs.aestronglyMeasurable.mul (hcont_in ε).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun y ↦ by
        have htr_le : ‖MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G - G‖ ≤
            2 * ‖G‖ := by
          calc ‖MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G - G‖
              ≤ ‖MeasureTheory.Measure.translateLp MeasureTheory.volume 2 (-ε • y) G‖ + ‖G‖ :=
                norm_sub_le _ _
            _ = 2 * ‖G‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]
        have hsq_le : innerSq ε y ≤ 4 * ‖G‖ ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) htr_le 2
          dsimp only [innerSq]; linarith [show (2 * ‖G‖) ^ 2 = 4 * ‖G‖ ^ 2 by ring]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), mul_comm |V y|]
        exact mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _))
      (hV_int.abs.const_mul (4 * ‖G‖ ^ 2))
      (ae_of_all _ fun y ↦ by
        have hsm : Tendsto (fun ε : ℝ ↦ -ε • y) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id.neg.smul (tendsto_const_nhds (x := y)) :
            Tendsto (fun ε : ℝ ↦ (-ε) • y) (𝓝 (0 : ℝ)) (𝓝 ((-0 : ℝ) • y)))
        have htr := ((MeasureTheory.Measure.continuous_translateLp
          (mu := (MeasureTheory.volume : MeasureTheory.Measure R3))
            ENNReal.ofNat_ne_top G).tendsto 0).comp hsm
        rw [MeasureTheory.Measure.translateLp_zero] at htr
        have hn := tendsto_iff_norm_sub_tendsto_zero.mp htr
        simpa [innerSq] using (hn.pow 2).const_mul |V y|)
    rwa [MeasureTheory.integral_zero] at ht
  have hrt := ((Real.continuous_sqrt.tendsto 0).comp hlim_sq).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [Real.sqrt_zero] at hrt
  refine hrt.congr fun ε ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← hsq_eq ε, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]

/-- **Proposition 3.3 — part 2**: `C_ε^(λ) → C^(λ)` in Hilbert–Schmidt
norm as `ε → 0+`. -/
theorem tendsto_hilbertSchmidtNorm_opCeps {V : R3 → ℝ}
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
      (opCeps V hV_int lam hlam ε - opClim V hV_int lam hlam).hilbertSchmidtNorm)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_hilbertSchmidtNorm_opAeps hV_int hlam).congr fun ε ↦ ?_
  rw [← opAeps_zero hV_int hlam, ← opCeps_zero hV_int hlam]
  set mAε := memLp_uncurry_opAepsKernel hV_int hlam ε
  set mA0 := memLp_uncurry_opAepsKernel hV_int hlam 0
  set mCε := memLp_uncurry_opCepsKernel hV_int hlam ε
  set mC0 := memLp_uncurry_opCepsKernel hV_int hlam 0
  let kSubA (x y : R3) : ℂ := opAepsKernel V lam ε x y - opAepsKernel V lam 0 x y
  let kSubC (x y : R3) : ℂ := opCepsKernel V lam ε x y - opCepsKernel V lam 0 x y
  have mSubA : MemLp (Function.uncurry kSubA) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := mAε.sub mA0
  have mSubC : MemLp (Function.uncurry kSubC) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := mCε.sub mC0
  have hA : opAeps V hV_int lam hlam ε - opAeps V hV_int lam hlam 0 =
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel mSubA := by
    rw [opAeps, opAeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      ← MeasureTheory.Lp.hilbertSchmidtIntegralCLM_sub,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
    congr 1
  have hC : opCeps V hV_int lam hlam ε - opCeps V hV_int lam hlam 0 =
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel mSubC := by
    rw [opCeps, opCeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      ← MeasureTheory.Lp.hilbertSchmidtIntegralCLM_sub,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
    congr 1
  rw [hA, hC, MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel,
    MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel]
  congr 1
  have hintA : Integrable (fun p : R3 × R3 ↦ ‖kSubA p.1 p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (mSubA.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
  have hintC : Integrable (fun p : R3 × R3 ↦ ‖kSubC p.1 p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (mSubC.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
  rw [MeasureTheory.integral_prod_symm _ hintA, MeasureTheory.integral_prod _ hintC]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only [kSubA, kSubC, opAepsKernel, opCepsKernel]
  have hgn1 : greenKernel lam (ε • x - y) = greenKernel lam (y - ε • x) := by
    rw [← greenKernel_neg, neg_sub]
  have hgn0 : greenKernel lam ((0 : ℝ) • x - y) = greenKernel lam (y - (0 : ℝ) • x) := by
    rw [← greenKernel_neg, neg_sub]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← sub_mul, ← mul_sub, hgn1, hgn0,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_potSignedSqrt, abs_of_nonneg (potSqrt_nonneg V x), mul_comm]

theorem tendsto_opAeps {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ opAeps V hV_int lam hlam ε) (𝓝[>] 0)
      (𝓝 (opAlim V hV_int lam hlam)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ L2R3
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_)
    (tendsto_hilbertSchmidtNorm_opAeps hV_int hlam)
  rw [← opAeps_zero hV_int hlam]
  have hhs := (isHilbertSchmidt_opAeps hV_int hlam ε).sub (isHilbertSchmidt_opAeps hV_int hlam 0)
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mp hhs)

theorem tendsto_opCeps {V : R3 → ℝ} (hV_int : Integrable V MeasureTheory.volume)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ opCeps V hV_int lam hlam ε) (𝓝[>] 0)
      (𝓝 (opClim V hV_int lam hlam)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ L2R3
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_)
    (tendsto_hilbertSchmidtNorm_opCeps hV_int hlam)
  rw [← opCeps_zero hV_int hlam]
  have hhs := (isHilbertSchmidt_opCeps hV_int hlam ε).sub (isHilbertSchmidt_opCeps hV_int hlam 0)
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mp hhs)

/-- **Remark 3.4 (`main.tex`, line 585)**: when `V ≥ 0` a.e., `C_ε^(λ) = (A_ε^(λ))^*` and
`C^(λ) = (A^(λ))^*`. -/
theorem adjoint_opAeps_and_opAlim_of_ae_nonneg {V : R3 → ℝ}
    (hV_int : Integrable V MeasureTheory.volume) (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V)
    {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    ContinuousLinearMap.adjoint (opAeps V hV_int lam hlam ε) = opCeps V hV_int lam hlam ε ∧
      ContinuousLinearMap.adjoint (opAlim V hV_int lam hlam) = opClim V hV_int lam hlam := by
  refine ⟨?_, ?_⟩
  · rw [opAeps, opCeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
      MeasureTheory.Lp.adjoint_hilbertSchmidtIntegralCLM]
    congr 1; apply Lp.ext
    have hmp := MeasureTheory.Measure.measurePreserving_swap
      (μ := (MeasureTheory.volume : MeasureTheory.Measure R3))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure R3))
    have hp_nn : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume), 0 ≤ V p.1 :=
      (MeasureTheory.Measure.quasiMeasurePreserving_fst
        (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)).tendsto_ae.eventually hV_nn
    filter_upwards [MeasureTheory.Lp.coeFn_adjointKernel
        ((memLp_uncurry_opAepsKernel hV_int hlam ε).toLp _),
      hmp.quasiMeasurePreserving.ae_eq_comp
        (memLp_uncurry_opAepsKernel hV_int hlam ε).coeFn_toLp,
      (memLp_uncurry_opCepsKernel hV_int hlam ε).coeFn_toLp, hp_nn] with p hadj hsw hC hp
    rw [hadj, hC]; dsimp only [Function.comp_apply] at hsw
    rw [congrArg star hsw]; dsimp only [Prod.swap, Function.uncurry, opAepsKernel, opCepsKernel]
    have hgn : greenKernel lam (p.2 - ε • p.1) = greenKernel lam (ε • p.1 - p.2) := by
      simpa only [neg_sub] using (greenKernel_neg lam (p.2 - ε • p.1)).symm
    rw [RCLike.star_def, Complex.conj_ofReal, hgn, potSignedSqrt_eq_potSqrt_of_nonneg hp, mul_comm]
  · rw [opAlim, opClim, adjoint_ketBra]
    have huv : potSqrtL2 V hV_int = potSignedSqrtL2 V hV_int := by
      apply Lp.ext
      filter_upwards [coeFn_potSqrtL2 V hV_int, coeFn_potSignedSqrtL2 V hV_int, hV_nn]
        with x hv hu hx
      rw [hv, hu, potSignedSqrt_eq_potSqrt_of_nonneg hx]
    rw [huv]

/-! ### Section 2: `F_ε^(λ)` and Proposition 3.2 (`\label{prop:AFC}` — Konno–Kuroda formula) -/

/-- Bounded operator `F_ε^(λ) = ε^{3 - σ} η(ε) (1 + ε^{2 - σ} η(ε) u(-\Delta + ε²λ)⁻¹v)⁻¹`
(`\label{eq:defFeps}`, `main.tex` lines 475, 525). -/
@[expose] def opFeps (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (hV : MemRealRollnik V)
    (lam : ℝ) (_hlam : 0 ≤ lam) (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
  ((max ε 0 ^ (3 - σ) * η ε : ℝ) : ℂ) •
    Ring.inverse (1 + ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ) •
      birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity))

theorem opFeps_def (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (hV : MemRealRollnik V)
    (lam : ℝ) (hlam : 0 ≤ lam) (ε : ℝ) :
    opFeps η σ V hV lam hlam ε =
      ((max ε 0 ^ (3 - σ) * η ε : ℝ) : ℂ) •
        Ring.inverse (1 + ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ) •
          birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity)) :=
  rfl

/-- Equivalence between `opFeps` and `ε η(ε) (ε^{σ - 2} 1 + η(ε) u(-\Delta + ε²λ)⁻¹v)⁻¹`
(`\eqref{eq:defFeps}`) for `ε > 0`. -/
theorem opFeps_eq_scaled_inverse (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (hV : MemRealRollnik V)
    {lam : ℝ} (hlam : 0 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    opFeps η σ V hV lam hlam ε =
      ((ε * η ε : ℝ) : ℂ) •
        Ring.inverse (((ε ^ (σ - 2) : ℝ) : ℂ) • (1 : L2R3 →L[ℂ] L2R3) +
          (η ε : ℂ) • birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)) := by
  have hm : max ε 0 = ε := max_eq_left hε.le
  rw [opFeps]; simp only [hm]
  set B := birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)
  set c : ℂ := ((ε ^ (σ - 2) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hε _).ne'
  have hcinv : c⁻¹ = ((ε ^ (2 - σ) : ℝ) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_inv, ← Real.rpow_neg hε.le, show -(σ - 2) = 2 - σ by ring]
  set A := (1 : L2R3 →L[ℂ] L2R3) + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) • B
  let uc : (L2R3 →L[ℂ] L2R3)ˣ :=
    ⟨algebraMap ℂ (L2R3 →L[ℂ] L2R3) c, algebraMap ℂ (L2R3 →L[ℂ] L2R3) c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]⟩
  have hfac : c • (1 : L2R3 →L[ℂ] L2R3) + (η ε : ℂ) • B = (uc : L2R3 →L[ℂ] L2R3) * A := by
    change c • (1 : L2R3 →L[ℂ] L2R3) + (η ε : ℂ) • B =
      algebraMap ℂ (L2R3 →L[ℂ] L2R3) c * (1 + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) • B)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, smul_smul,
      Complex.ofReal_mul, ← mul_assoc, ← hcinv, mul_inv_cancel₀ hc_ne, one_mul]
  have hinv_mul : Ring.inverse ((uc : L2R3 →L[ℂ] L2R3) * A) =
      Ring.inverse A * (↑uc⁻¹ : L2R3 →L[ℂ] L2R3) := by
    by_cases hAu : IsUnit A
    · obtain ⟨uA, huA⟩ := hAu
      rw [← huA]
      change Ring.inverse (↑(uc * uA) : L2R3 →L[ℂ] L2R3) =
        Ring.inverse (uA : L2R3 →L[ℂ] L2R3) * ↑uc⁻¹
      rw [Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]; rfl
    · have hnu : ¬ IsUnit ((uc : L2R3 →L[ℂ] L2R3) * A) := fun h ↦ hAu <| by
        have h1 := uc⁻¹.isUnit.mul h
        rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
      rw [Ring.inverse_non_unit _ hnu, Ring.inverse_non_unit _ hAu, zero_mul]
  rw [hfac, hinv_mul, show (↑uc⁻¹ : L2R3 →L[ℂ] L2R3) = algebraMap ℂ _ c⁻¹ from rfl,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, hcinv]
  congr 1
  have hrp : ε * ε ^ (2 - σ) = ε ^ (3 - σ) := by
    nth_rw 1 [← Real.rpow_one ε]
    rw [← Real.rpow_add hε, show (1 : ℝ) + (2 - σ) = 3 - σ by ring]
  have hreal : ε ^ (3 - σ) * η ε = (ε * η ε) * ε ^ (2 - σ) := by rw [← hrp]; ring
  exact_mod_cast hreal

private def scaledPullSqrtCLM (V : R3 → ℝ) (hV : MemRealRollnik V) (ε : ℝ) (hε : 0 < ε) :
    H1R3 →L[ℂ] L2R3 :=
  ((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) •
    (dilationL2 ε hε).symm.toLinearIsometry.toContinuousLinearMap.comp
      (potSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε)
        (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty (fun _ ↦ 1) 0 hε))

private def scaledPullSignedSqrtCLM (V : R3 → ℝ) (hV : MemRealRollnik V) (ε : ℝ) (hε : 0 < ε) :
    H1R3 →L[ℂ] L2R3 :=
  ((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) •
    (dilationL2 ε hε).symm.toLinearIsometry.toContinuousLinearMap.comp
      (potSignedSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε)
        (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty (fun _ ↦ 1) 0 hε))

private theorem coeFn_scaledPullSqrtCLM {V : R3 → ℝ} (hV : MemRealRollnik V)
    {ε : ℝ} (hε : 0 < ε) (u : H1R3) :
    (scaledPullSqrtCLM V hV ε hε u : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun y ↦ (potSqrt V y : ℂ) * (h1ToL2 u : R3 → ℂ) (ε • y) := by
  set hVP1 := memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty (fun _ ↦ 1) 0 hε
  set g := potSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 u
  filter_upwards [Lp.coeFn_smul ((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ((dilationL2 ε hε).symm g),
    coeFn_dilationL2_symm ε hε g, ae_comp_smul_r3 (coeFn_potSqrtCLM hVP1 u) hε.ne']
    with y hsm hdil hg
  change (((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) • (dilationL2 ε hε).symm g : L2R3) y = _
  rw [hsm, Pi.smul_apply, hdil, hg, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hε, show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero,
    Complex.ofReal_one, one_mul, potSqrt_scaledPotential 0 V hε zero_le_one (ε • y),
    Real.rpow_zero, div_one, Real.sqrt_one, one_mul, inv_smul_smul₀ hε.ne']

private theorem coeFn_scaledPullSignedSqrtCLM {V : R3 → ℝ} (hV : MemRealRollnik V)
    {ε : ℝ} (hε : 0 < ε) (u : H1R3) :
    (scaledPullSignedSqrtCLM V hV ε hε u : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun y ↦ (potSignedSqrt V y : ℂ) * (h1ToL2 u : R3 → ℂ) (ε • y) := by
  set hVP1 := memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty (fun _ ↦ 1) 0 hε
  set g := potSignedSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 u
  filter_upwards [Lp.coeFn_smul ((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ((dilationL2 ε hε).symm g),
    coeFn_dilationL2_symm ε hε g, ae_comp_smul_r3 (coeFn_potSignedSqrtCLM hVP1 u) hε.ne']
    with y hsm hdil hg
  change (((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) • (dilationL2 ε hε).symm g : L2R3) y = _
  rw [hsm, Pi.smul_apply, hdil, hg, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hε, show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero,
    Complex.ofReal_one, one_mul, potSignedSqrt_scaledPotential 0 V hε zero_le_one (ε • y),
    Real.rpow_zero, div_one, Real.sqrt_one, one_mul, inv_smul_smul₀ hε.ne']

private theorem potentialForm_scaledPotential_eq_inner {V : R3 → ℝ} (hV : MemRealRollnik V)
    (η : ℝ → ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) (hη : 0 ≤ η ε) (w u : H1R3) :
    potentialForm (scaledPotential η σ V ε)
        (memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε) w u =
      ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) *
        ⟪scaledPullSqrtCLM V hV ε hε w, scaledPullSignedSqrtCLM V hV ε hε u⟫_ℂ := by
  set hVPε := memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε
  set hVP1 := memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty (fun _ ↦ 1) 0 hε
  rw [potentialForm_apply, L2.inner_def, L2.inner_def]
  have h1 : (∫ x : R3, ⟪(potSqrtCLM (scaledPotential η σ V ε) hVPε w : R3 → ℂ) x,
        (potSignedSqrtCLM (scaledPotential η σ V ε) hVPε u : R3 → ℂ) x⟫_ℂ) =
      ((η ε / ε ^ σ : ℝ) : ℂ) *
        ∫ x : R3, ⟪(potSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 w : R3 → ℂ) x,
          (potSignedSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 u : R3 → ℂ) x⟫_ℂ := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [coeFn_potSqrtCLM hVPε w, coeFn_potSignedSqrtCLM hVPε u,
      coeFn_potSqrtCLM hVP1 w, coeFn_potSignedSqrtCLM hVP1 u] with x h1w h1u h0w h0u
    rw [h1w, h1u, h0w, h0u, RCLike.inner_apply, RCLike.inner_apply,
      potSqrt_scaledPotential σ V hε hη x, potSignedSqrt_scaledPotential σ V hε hη x,
      potSqrt_scaledPotential 0 V hε zero_le_one x,
      potSignedSqrt_scaledPotential 0 V hε zero_le_one x]
    simp only [Real.rpow_zero, div_one, Real.sqrt_one, one_mul, map_mul, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (η ε / ε ^ σ) : ℂ) * (Real.sqrt (η ε / ε ^ σ) : ℂ)) =
        ((η ε / ε ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hη (Real.rpow_pos_of_pos hε σ).le)]
    push_cast at hsq ⊢; linear_combination conj (h1ToL2 w x) * h1ToL2 u x *
      (potSqrt V (ε⁻¹ • x) : ℂ) * (potSignedSqrt V (ε⁻¹ • x) : ℂ) * hsq
  have hiso := (dilationL2 ε hε).symm.inner_map_map
    (potSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 w)
    (potSignedSqrtCLM (scaledPotential (fun _ ↦ 1) 0 V ε) hVP1 u)
  rw [L2.inner_def, L2.inner_def] at hiso; rw [h1, ← hiso]
  change ((η ε / ε ^ σ : ℝ) : ℂ) *
      ⟪(dilationL2 ε hε).symm _, (dilationL2 ε hε).symm _⟫_ℂ =
    ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) *
      ⟪((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) • (dilationL2 ε hε).symm _,
        ((ε ^ (-3 / 2 : ℝ) : ℝ) : ℂ) • (dilationL2 ε hε).symm _⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc]; congr 1
  have hrp : ε ^ (3 - σ) * ε ^ (-3 / 2 : ℝ) * ε ^ (-3 / 2 : ℝ) = (ε ^ σ)⁻¹ := by
    rw [← Real.rpow_neg hε.le, mul_assoc, ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
  have hreal : η ε / ε ^ σ = (ε ^ (3 - σ) * η ε) * ε ^ (-3 / 2 : ℝ) * ε ^ (-3 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← hrp]; ring
  exact_mod_cast hreal

private theorem konnoKuroda_aux {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam)
    {ε : ℝ} (hε : 0 < ε) :
    let q_lam := MagneticSchrodinger.shiftedForm h1ToL2 freeDirichletForm lam
    let hq_herm := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm lam
    let hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
      freeDirichletForm_shift_coercive hlam
    let zMap : L2R3 →L[ℂ] H1R3 :=
      hq_coer.solutionOfFunctional.comp
        (ContinuousLinearMap.toSesqForm (scaledPullSqrtCLM V hV ε hε))
    (∀ (f : L2R3) (w : H1R3), q_lam w (zMap f) = ⟪scaledPullSqrtCLM V hV ε hε w, f⟫_ℂ) ∧
    (∀ f : L2R3, h1ToL2 (zMap f) = opAeps V hV_int lam hlam ε f) ∧
    (∀ f : L2R3, scaledPullSignedSqrtCLM V hV ε hε (zMap f) =
      ((ε⁻¹ : ℝ) : ℂ) • birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) f) ∧
    (∀ F : L2R3,
      scaledPullSignedSqrtCLM V hV ε hε (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm
        hq_coer F) = opCeps V hV_int lam hlam ε F) := by
  intro q_lam hq_herm hq_coer zMap
  have hz_var (f : L2R3) (w : H1R3) : q_lam w (zMap f) = ⟪scaledPullSqrtCLM V hV ε hε w, f⟫_ℂ := by
    have h1 : q_lam (zMap f) w = ⟪f, scaledPullSqrtCLM V hV ε hε w⟫_ℂ := by
      simpa only [zMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
        innerSL_apply_apply] using
        hq_coer.apply_solutionOfFunctional_eq
          (ContinuousLinearMap.toSesqForm (scaledPullSqrtCLM V hV ε hε) f) w
    rw [← hq_herm, h1, inner_conj_symm]
  have hformInv_l2 (g : L2R3) :
      h1ToL2 (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer g) =
        (-freeNegLaplacian.resolvent (-(lam : ℂ))) g := by
    rw [freeNegLaplacian_eq_formOperator,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg,
      MagneticSchrodinger.formInv_apply]
  have hz_l2 (f : L2R3) : h1ToL2 (zMap f) = opAeps V hV_int lam hlam ε f := by
    apply ext_inner_left ℂ; intro g
    set wg := MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer g
    set K := (memLp_uncurry_opAepsKernel hV_int hlam ε).toLp
      (Function.uncurry (opAepsKernel V lam ε))
    have hadj_eq : scaledPullSqrtCLM V hV ε hε wg =
        MeasureTheory.Lp.hilbertSchmidtIntegralCLM (MeasureTheory.Lp.adjointKernel K) g := by
      apply Lp.ext
      have hmp := MeasureTheory.Measure.measurePreserving_swap
        (μ := (MeasureTheory.volume : MeasureTheory.Measure R3))
        (ν := (MeasureTheory.volume : MeasureTheory.Measure R3))
      have hswap : (fun q : R3 × R3 ↦ star (K q.swap)) =ᵐ[MeasureTheory.volume.prod
          MeasureTheory.volume] fun q ↦ star (opAepsKernel V lam ε q.2 q.1) := by
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
          (memLp_uncurry_opAepsKernel hV_int hlam ε).coeFn_toLp] with q hq
        exact congrArg star hq
      filter_upwards [coeFn_scaledPullSqrtCLM hV hε wg,
        ae_comp_smul_r3 (coeFn_neg_resolvent_freeNegLaplacian hlam g) hε.ne',
        MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralCLM (MeasureTheory.Lp.adjointKernel K) g,
        Measure.ae_ae_of_ae_prod ((MeasureTheory.Lp.coeFn_adjointKernel K).trans hswap)]
        with y hvy hRy hTy hky
      rw [hvy, hformInv_l2 g] at *; rw [hRy, hTy, ← integral_const_mul]
      refine integral_congr_ae (hky.mono fun x hkx ↦ ?_)
      have hgn : greenKernel lam (x - ε • y) = greenKernel lam (ε • y - x) := by
        simpa only [neg_sub] using (greenKernel_neg lam (x - ε • y)).symm
      dsimp only; rw [hkx]; dsimp only [opAepsKernel]
      rw [RCLike.star_def, Complex.conj_ofReal, hgn]; push_cast; ring
    calc ⟪g, h1ToL2 (zMap f)⟫_ℂ
        = conj ⟪h1ToL2 (zMap f), g⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj (q_lam (zMap f) wg) := by rw [MagneticSchrodinger.apply_formInvV hq_herm hq_coer g]
      _ = q_lam wg (zMap f) := hq_herm (zMap f) wg
      _ = ⟪scaledPullSqrtCLM V hV ε hε wg, f⟫_ℂ := hz_var f wg
      _ = ⟪g, opAeps V hV_int lam hlam ε f⟫_ℂ := by
          rw [hadj_eq, opAeps, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
            ← MeasureTheory.Lp.adjoint_hilbertSchmidtIntegralCLM,
            ContinuousLinearMap.adjoint_inner_left]
  refine ⟨hz_var, hz_l2, fun f ↦ ?_, fun F ↦ ?_⟩
  · apply Lp.ext
    filter_upwards [coeFn_scaledPullSignedSqrtCLM hV hε (zMap f),
      ae_comp_smul_r3 (MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_opAepsKernel hV_int hlam ε) f) hε.ne',
      Lp.coeFn_smul ((ε⁻¹ : ℝ) : ℂ) (birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) f),
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_birmanSchwingerKernel hV (by positivity : 0 ≤ ε ^ 2 * lam)) f]
      with x hux hAx hsm hBx
    rw [hux, hz_l2 f, opAeps, hAx, hsm, Pi.smul_apply, birmanSchwingerOp_def, hBx, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [opAepsKernel]; rw [birmanSchwingerKernel_apply, greenKernel_apply]
    have hsm_sub : ‖ε • x - ε • y‖ = ε * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [hsm_sub, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    by_cases hxy : x = y
    · simp [hxy]
    · have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      have heq_r : potSignedSqrt V x * (Real.exp (-Real.sqrt lam * (ε * ‖x - y‖)) /
          (4 * Real.pi * (ε * ‖x - y‖)) * potSqrt V y) =
          ε⁻¹ * (potSignedSqrt V x * (Real.exp (-(ε * Real.sqrt lam) * ‖x - y‖) /
            (4 * Real.pi * ‖x - y‖)) * potSqrt V y) := by
        have hex : -Real.sqrt lam * (ε * ‖x - y‖) = -(ε * Real.sqrt lam) * ‖x - y‖ := by ring
        rw [hex]; field_simp [hε.ne', Real.pi_ne_zero, hn]
      have heq_c := congrArg Complex.ofReal heq_r
      push_cast at heq_c ⊢
      linear_combination heq_c * f y
  · apply Lp.ext
    filter_upwards [coeFn_scaledPullSignedSqrtCLM hV hε
        (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer F),
      ae_comp_smul_r3 (coeFn_neg_resolvent_freeNegLaplacian hlam F) hε.ne',
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_opCepsKernel hV_int hlam ε) F] with x hux hRx hCx
    rw [hux, hformInv_l2 F, hRx, opCeps, hCx, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [opCepsKernel]; push_cast; ring)

/-- **Konno–Kuroda Spectral Invertibility Equivalence & Resolvent Formula
(`\label{prop:AFC}`, Proposition 3.2)**: for `V ∈ ℛ ∩ L¹(ℝ³)`, `σ : ℝ`, `ε > 0`, `η(ε) ≥ 0`, and
`lam > 0`, `-(lam : ℂ) ∈ H_ε.resolventSet` if and only if
`1 + ε^{2 - σ} η(ε) u(-\Delta + ε²λ)⁻¹v` is a unit, in which case
`(-H_ε.resolvent (-lam)) - (-freeNegLaplacian.resolvent (-lam)) = -A_ε^(λ) F_ε^(λ) C_ε^(λ)`. -/
theorem konnoKuroda_iff_and_resolvent_eq {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) (η : ℝ → ℝ) (σ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hη : 0 ≤ η ε) {lam : ℝ} (hlam : 0 < lam) :
    let H_ε := scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε
    let T_ε := (1 : L2R3 →L[ℂ] L2R3) + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
      birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)
    (-(lam : ℂ) ∈ H_ε.resolventSet ↔ IsUnit T_ε) ∧
    (IsUnit T_ε →
      (-H_ε.resolvent (-(lam : ℂ))) - (-freeNegLaplacian.resolvent (-(lam : ℂ))) =
        -(opAeps V hV_int lam hlam ε).comp
          ((opFeps η σ V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε))) := by
  intro H_ε T_ε
  set hVPε := memRollnikPlusLInfty_scaledPotential hV.memRollnikPlusLInfty η σ hε
  set q_lam := MagneticSchrodinger.shiftedForm h1ToL2 freeDirichletForm lam
  have hq_herm := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm lam
  have hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
    freeDirichletForm_shift_coercive hlam
  obtain ⟨hz_var, hz_l2, hz_bs, hC_eq⟩ := konnoKuroda_aux hV hV_int hlam hε
  set zMap : L2R3 →L[ℂ] H1R3 :=
    hq_coer.solutionOfFunctional.comp
      (ContinuousLinearMap.toSesqForm (scaledPullSqrtCLM V hV ε hε))
  have hrp_mul : (ε ^ (3 - σ) * η ε) * ε⁻¹ = ε ^ (2 - σ) * η ε := by
    rw [mul_right_comm, ← Real.rpow_neg_one ε, ← Real.rpow_add hε]; congr 2; ring
  have hm_ε : max ε 0 = ε := max_eq_left hε.le
  have hformInv_l2 (g : L2R3) :
      h1ToL2 (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer g) =
        (-freeNegLaplacian.resolvent (-(lam : ℂ))) g := by
    rw [freeNegLaplacian_eq_formOperator,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg,
      MagneticSchrodinger.formInv_apply]
  have hunit_of_res (hres : -(lam : ℂ) ∈ H_ε.resolventSet) : IsUnit T_ε := by
    refine isUnit_one_add_of_isCompactOperator
      (show IsCompactOperator (((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
          ⇑(birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity))) from
        (isCompactOperator_birmanSchwingerOp hV (by positivity)).smul _)
      fun φ hφ ↦ ?_
    rcases hη.eq_or_lt with hη0 | _
    · simpa [T_ε, ← hη0] using hφ
    · have hvar0 (w : H1R3) : schrodingerForm (scaledPotential η σ V ε) hVPε w (zMap φ) =
          ⟪h1ToL2 w, (-(lam : ℂ)) • h1ToL2 (zMap φ)⟫_ℂ := by
        have hsum : q_lam w (zMap φ) +
            potentialForm (scaledPotential η σ V ε) hVPε w (zMap φ) = 0 := by
          rw [hz_var φ w, potentialForm_scaledPotential_eq_inner hV η σ hε hη w (zMap φ),
            hz_bs φ, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, hrp_mul,
            ← inner_smul_right, ← inner_add_right]
          have hφ' : φ + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
              birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) φ = 0 := by
            simpa [T_ε] using hφ
          rw [hφ', inner_zero_right]
        rw [MagneticSchrodinger.shiftedForm_apply] at hsum
        rw [schrodingerForm_apply, inner_smul_right]
        linear_combination hsum
      have hdom : h1ToL2 (zMap φ) ∈ H_ε.domain := ⟨zMap φ, rfl, _, hvar0⟩
      have hact : H_ε ⟨h1ToL2 (zMap φ), hdom⟩ = (-(lam : ℂ)) • h1ToL2 (zMap φ) :=
        MagneticSchrodinger.formOperator_apply_eq h1ToL2_injective denseRange_h1ToL2
          ⟨h1ToL2 (zMap φ), hdom⟩ rfl hvar0
      have hsub0 : (-(lam : ℂ)) • h1ToL2 (zMap φ) - H_ε ⟨h1ToL2 (zMap φ), hdom⟩ = 0 := by
        rw [hact, sub_self]
      have hz0_l2 : h1ToL2 (zMap φ) = 0 := by
        have h := congrArg (H_ε.resolvent (-(lam : ℂ))) hsub0
        rwa [LinearPMap.resolvent_smul_sub_apply hres ⟨h1ToL2 (zMap φ), hdom⟩, map_zero] at h
      have hz0 : zMap φ = 0 := h1ToL2_injective (by simpa using hz0_l2)
      have hbs0 : birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) φ = 0 := by
        have h := hz_bs φ; rw [hz0, map_zero] at h
        exact (smul_eq_zero.mp h.symm).resolve_left
          (Complex.ofReal_ne_zero.mpr (inv_ne_zero hε.ne'))
      have hφ' : φ + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
          birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) φ = 0 := by simpa [T_ε] using hφ
      simpa [hbs0] using hφ'
  have hres_of_unit (hunit : IsUnit T_ε) :
      LinearPMap.IsResolventAt H_ε (-(lam : ℂ))
        (-((-freeNegLaplacian.resolvent (-(lam : ℂ))) -
            (opAeps V hV_int lam hlam ε).comp
              ((opFeps η σ V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε)))) := by
    set Rpos : L2R3 →L[ℂ] L2R3 := (-freeNegLaplacian.resolvent (-(lam : ℂ))) -
      (opAeps V hV_int lam hlam ε).comp
        ((opFeps η σ V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε))
    have hT_inv : T_ε * Ring.inverse T_ε = 1 ∧ Ring.inverse T_ε * T_ε = 1 :=
      ⟨Ring.mul_inverse_cancel _ hunit, Ring.inverse_mul_cancel _ hunit⟩
    have hF_prop (C : L2R3) : T_ε (opFeps η σ V hV lam hlam.le ε C) =
        ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • C := by
      rw [opFeps]; simp only [hm_ε]
      change (T_ε * (((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • Ring.inverse T_ε)) C = _
      rw [mul_smul_comm, hT_inv.1, _root_.smul_apply, one_apply_eq_self]
    have hu_var (F : L2R3) :
        let ψ := opFeps η σ V hV lam hlam.le ε (opCeps V hV_int lam hlam ε F)
        let u := MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer F - zMap ψ
        h1ToL2 u = Rpos F ∧
          ∀ w : H1R3, schrodingerForm (scaledPotential η σ V ε) hVPε w u =
            ⟪h1ToL2 w, F - (lam : ℂ) • Rpos F⟫_ℂ := by
      intro ψ u
      have hu_l2 : h1ToL2 u = Rpos F := by
        dsimp only [u, Rpos]; rw [map_sub, hz_l2 ψ, hformInv_l2 F]; rfl
      refine ⟨hu_l2, fun w ↦ ?_⟩
      have hq1 : q_lam w u = ⟪h1ToL2 w, F⟫_ℂ - ⟪scaledPullSqrtCLM V hV ε hε w, ψ⟫_ℂ := by
        dsimp only [u]
        rw [map_sub, MagneticSchrodinger.apply_formInvV hq_herm hq_coer F w, hz_var ψ w]
      have hp1 : potentialForm (scaledPotential η σ V ε) hVPε w u =
          ⟪scaledPullSqrtCLM V hV ε hε w, ψ⟫_ℂ := by
        dsimp only [u]
        rw [potentialForm_scaledPotential_eq_inner hV η σ hε hη w, map_sub, hC_eq F, hz_bs ψ,
          inner_sub_right, inner_smul_right, mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hrp_mul,
          ← inner_smul_right, ← inner_smul_right, ← inner_sub_right]
        congr 1
        have hfp := hF_prop (opCeps V hV_int lam hlam ε F)
        change (1 + ((ε ^ (2 - σ) * η ε : ℝ) : ℂ) •
          birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity)) ψ = _ at hfp
        rw [add_apply, one_apply_eq_self, _root_.smul_apply] at hfp
        rw [← hfp]; abel
      have htot : q_lam w u + potentialForm (scaledPotential η σ V ε) hVPε w u =
          ⟪h1ToL2 w, F⟫_ℂ := by rw [hq1, hp1, sub_add_cancel]
      rw [MagneticSchrodinger.shiftedForm_apply, hu_l2] at htot
      rw [schrodingerForm_apply, inner_sub_right, inner_smul_right]
      linear_combination htot
    refine ⟨fun F ↦ by
        rw [neg_apply, ← map_neg, ← (hu_var (-F)).1]
        exact ⟨_, rfl, _, (hu_var (-F)).2⟩,
      fun F ↦ ?_,
      fun u₀ ↦ ?_⟩
    · set x := (-Rpos) F
      have hx : x = h1ToL2 (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer (-F) -
          zMap (opFeps η σ V hV lam hlam.le ε (opCeps V hV_int lam hlam ε (-F)))) := by
        dsimp only [x]; rw [neg_apply, ← map_neg, ← (hu_var (-F)).1]
      have hdom : x ∈ H_ε.domain := by rw [hx]; exact ⟨_, rfl, _, (hu_var (-F)).2⟩
      have hact : H_ε ⟨x, hdom⟩ = (-F) - (lam : ℂ) • Rpos (-F) :=
        MagneticSchrodinger.formOperator_apply_eq h1ToL2_injective denseRange_h1ToL2 ⟨x, hdom⟩
          hx.symm (hu_var (-F)).2
      change (-(lam : ℂ)) • x - H_ε ⟨x, hdom⟩ = F
      rw [hact, show Rpos (-F) = x by dsimp [x]; rw [map_neg, neg_apply]]
      rw [neg_smul]; abel
    · obtain ⟨x, hx, hfx⟩ := MagneticSchrodinger.exists_preimage_formOperator
        h1ToL2_injective denseRange_h1ToL2 u₀
      set F' : L2R3 := (lam : ℂ) • (u₀ : L2R3) + H_ε u₀
      set φ' : L2R3 := ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • scaledPullSignedSqrtCLM V hV ε hε x
      have hxz : x + zMap φ' = MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer F' := by
        refine hq_coer.eq_solutionOfFunctional fun w ↦ ?_
        have h1 : q_lam w (x + zMap φ') = ⟪h1ToL2 w, F'⟫_ℂ := by
          rw [map_add, MagneticSchrodinger.shiftedForm_apply, hz_var φ' w,
            inner_smul_right, ← potentialForm_scaledPotential_eq_inner hV η σ hε hη w x]
          have hw : schrodingerForm (scaledPotential η σ V ε) hVPε w x = ⟪h1ToL2 w, H_ε u₀⟫_ℂ :=
            hfx w
          rw [schrodingerForm_apply] at hw
          dsimp only [F']; rw [hx, inner_add_right, inner_smul_right]
          linear_combination hw
        change q_lam (x + zMap φ') w = ⟪F', h1ToL2 w⟫_ℂ
        rw [← hq_herm, h1, inner_conj_symm]
      have hTφ : T_ε φ' = ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • opCeps V hV_int lam hlam ε F' := by
        have happ := congrArg (fun v : H1R3 ↦
          ((ε ^ (3 - σ) * η ε : ℝ) : ℂ) • scaledPullSignedSqrtCLM V hV ε hε v) hxz
        rw [map_add, smul_add, hz_bs φ', smul_smul, ← Complex.ofReal_mul, hrp_mul, hC_eq F'] at happ
        simpa only [T_ε, φ', add_apply, one_apply_eq_self, _root_.smul_apply] using happ
      have hφ'_eq : φ' = opFeps η σ V hV lam hlam.le ε (opCeps V hV_int lam hlam ε F') := by
        have h := congrArg (fun v : L2R3 ↦ Ring.inverse T_ε v) hTφ
        have hlhs : Ring.inverse T_ε (T_ε φ') = φ' := by
          change (Ring.inverse T_ε * T_ε) φ' = φ'
          rw [hT_inv.2, one_apply_eq_self]
        rw [hlhs, map_smul] at h
        rw [opFeps]; simp only [hm_ε]; exact h
      have hu_eq : (u₀ : L2R3) = Rpos F' := by
        have hl2 := congrArg h1ToL2 hxz
        rw [map_add, hx, hz_l2 φ', hformInv_l2 F', hφ'_eq] at hl2
        dsimp only [Rpos]
        rw [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← hl2, add_sub_cancel_right]
      have hnegF : (-(lam : ℂ)) • (u₀ : L2R3) - H_ε u₀ = -F' := by
        dsimp only [F']; rw [neg_smul]; abel
      rw [hnegF, neg_apply, map_neg, neg_neg, hu_eq]
  refine ⟨⟨hunit_of_res, fun hu ↦ (hres_of_unit hu).mem_resolventSet⟩, fun hu ↦ ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt (hres_of_unit hu), neg_neg]
  abel

/-- **Proposition 3.2**: direct Konno–Kuroda resolvent identity under
`-(lam : ℂ) ∈ H_ε.resolventSet`. -/
theorem prop_AFC {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) (η : ℝ → ℝ) {σ : ℝ} (_hσ : 0 ≤ σ)
    (hη : IsScalingDistortion η) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {lam : ℝ} (hlam : 0 < lam)
    (hres : -(lam : ℂ) ∈
      (scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε).resolventSet) :
    (-(scaledSchrodingerOp η σ V hV.memRollnikPlusLInfty ε hε).resolvent (-(lam : ℂ))) -
      (-freeNegLaplacian.resolvent (-(lam : ℂ))) =
      -(opAeps V hV_int lam hlam ε).comp
        ((opFeps η σ V hV lam hlam.le ε).comp (opCeps V hV_int lam hlam ε)) := by
  have hη_nn := ((isScalingDistortion_iff η).mp hη).2.1 ε ⟨hε.le, hε1⟩
  have h := konnoKuroda_iff_and_resolvent_eq hV hV_int η σ hε hη_nn hlam
  exact h.2 (h.1.mp hres)

end Papers.arxiv_2209_07207
